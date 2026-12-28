//! Checks the signatures of one block on several processor cores.
//!
//! The rules of [`core_types::spend`] run on one thread, transaction by transaction, and take the
//! signature check as an argument. [`on_cores`] gives them one that passes a signature on to
//! another thread and answers "valid" at once. The block counts as valid only if every signature
//! passed on turns out to be valid.
//!
//! **The answer is the same as on one core.** The rules ask for signatures one by one and refuse
//! the block at the first invalid one.
//! - If all those asked for are valid, each answer was right, so the rules did what they do on one
//!   core.
//! - If one is invalid, the rules did the same as on one core up to the first invalid one, and there
//!   they refuse the block. So it is refused here too, whatever the rules said after that point.
//!
//! Neither case depends on which check ends first. This is an argument and not a machine-checked
//! proof (`docs/rust-rule-coverage.md`). One thing can differ, and it is no verdict: until the
//! invalid signature is noticed, the rules may look up more coins than on one core. If the disk
//! fails in one of those reads, the store reports that failure and not that the block is invalid.
//!
//! **A hostile block gains nothing.** Without a free thread the calling one checks the signature
//! itself, so nothing piles up: at any time there are copies of at most two signatures for each
//! helping thread and one more, 8 kB each. Once an invalid one is noticed, no new check starts.

use crate::spending::Verify;
use core_types::codec::{InputWitness, SchemeId, SIGNATURE_BYTES};
use core_types::Hash32;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{sync_channel, Receiver, TrySendError};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::thread;

/// More cores than this are left alone. With 8, today's worst block should take about 0.05 s
/// `[estimate]`, and starting more threads for every block would bring little.
const MOST_CORES: usize = 8;

/// The cores that this program may use, at most [`MOST_CORES`], or 1 if that is not known.
fn cores() -> usize {
    static CORES: OnceLock<usize> = OnceLock::new();
    *CORES.get_or_init(|| {
        let available = thread::available_parallelism().map_or(1, NonZeroUsize::get);
        available.min(MOST_CORES)
    })
}

/// How many threads help with a block of `block_bytes`. None helps with a block that has room for
/// only one signature, so a nearly empty block starts no thread.
pub(crate) fn helpers(cores_for_tests: Option<NonZeroUsize>, block_bytes: usize) -> usize {
    let cores = cores_for_tests.map_or_else(cores, NonZeroUsize::get);
    cores.min(block_bytes / SIGNATURE_BYTES).saturating_sub(1)
}

/// A signature to check.
struct Check {
    witness: InputWitness,
    message: Hash32,
}

impl Check {
    fn is_valid(&self, verify: Verify) -> bool {
        let InputWitness {
            scheme,
            pubkey,
            signature,
        } = &self.witness;
        verify(*scheme, pubkey, &self.message, signature)
    }
}

/// Checks what arrives, until no more can come. After an invalid signature the rest is only taken
/// from the queue.
fn help(queue: &Mutex<Receiver<Check>>, invalid: &AtomicBool, verify: Verify) {
    loop {
        // The lock is free again before the check starts.
        let next = queue.lock().unwrap_or_else(PoisonError::into_inner).recv();
        let Ok(check) = next else { return };
        if !invalid.load(Ordering::Relaxed) && !check.is_valid(verify) {
            invalid.store(true, Ordering::Relaxed);
        }
    }
}

/// Asks `rules` whether a block is valid, on this thread, and checks the signatures that they ask
/// for on this one and on `helpers` more. The answer is the one that `rules` would give with
/// `verify` itself.
///
/// `rules` must refuse the block when the check that they get returns false. If the system starts
/// fewer threads, or none, this only takes longer.
pub(crate) fn on_cores<E>(
    helpers: usize,
    verify: Verify,
    rules: impl FnOnce(
        &dyn Fn(SchemeId, &[u8; 32], &Hash32, &[u8; SIGNATURE_BYTES]) -> bool,
    ) -> Result<bool, E>,
) -> Result<bool, E> {
    let invalid = AtomicBool::new(false);
    let (pass_on, queue) = sync_channel(helpers);
    let queue = Mutex::new(queue);
    let answer = thread::scope(|scope| {
        for _ in 0..helpers {
            let started = thread::Builder::new()
                .name("signatures".into())
                .spawn_scoped(scope, || help(&queue, &invalid, verify));
            if started.is_err() {
                break;
            }
        }
        let answer = rules(&|scheme, pubkey, message, signature| {
            if invalid.load(Ordering::Relaxed) {
                return false;
            }
            let check = Check {
                witness: InputWitness {
                    scheme,
                    pubkey: *pubkey,
                    signature: Box::new(*signature),
                },
                message: *message,
            };
            match pass_on.try_send(check) {
                Ok(()) => true,
                Err(TrySendError::Full(check) | TrySendError::Disconnected(check)) => {
                    let valid = check.is_valid(verify);
                    if !valid {
                        invalid.store(true, Ordering::Relaxed);
                    }
                    valid
                }
            }
        });
        // No more comes. This thread helps with the rest, so nothing stays unchecked even if no
        // other thread could start. The scope waits for the others and passes on their panics.
        drop(pass_on);
        help(&queue, &invalid, verify);
        answer
    });
    if invalid.into_inner() {
        return Ok(false);
    }
    answer
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::sync::atomic::AtomicUsize;
    use std::sync::Condvar;
    use std::time::Duration;

    const WAIT: Duration = Duration::from_secs(20);

    fn is_helper() -> bool {
        thread::current().name() == Some("signatures")
    }

    /// Valid if the first byte is 1. The second is how long to take, in units of 20 µs.
    fn slow(_: SchemeId, _: &[u8; 32], _: &Hash32, signature: &[u8; SIGNATURE_BYTES]) -> bool {
        thread::sleep(Duration::from_micros(20) * u32::from(signature[1]));
        signature[0] == 1
    }

    /// Rules that ask for these signatures and then give `end`, or refuse at the first invalid one.
    fn ask(
        helpers: usize,
        verify: Verify,
        signatures: &[[u8; 2]],
        end: Result<bool, &'static str>,
    ) -> Result<bool, &'static str> {
        on_cores(helpers, verify, |check| {
            for start in signatures {
                let mut signature = [0; SIGNATURE_BYTES];
                signature[..2].copy_from_slice(start);
                if !check(SchemeId::Shake128s, &[1; 32], &[2; 32], &signature) {
                    return Ok(false);
                }
            }
            end
        })
    }

    #[test]
    fn the_answer_does_not_depend_on_the_cores() {
        let ends = [Ok(true), Ok(false), Err("the disk")];
        // Which of the twelve signatures are invalid. The invalid one ends last, or first.
        let cases: [&[usize]; 7] = [&[], &[0], &[5], &[11], &[0, 11], &[3, 4], &[10, 11]];
        for (invalid, end, helpers) in cases
            .iter()
            .flat_map(|case| ends.map(|end| (case, end)))
            .flat_map(|(case, end)| [0, 1, 2, 3, 7, 20].map(|helpers| (case, end, helpers)))
        {
            for (slow_valid, slow_invalid) in [(0, 0), (0, 100), (50, 0)] {
                let signatures: Vec<_> = (0..12)
                    .map(|i| match invalid.contains(&i) {
                        true => [0, slow_invalid],
                        false => [1, slow_valid],
                    })
                    .collect();
                let want = if invalid.is_empty() { end } else { Ok(false) };
                let got = ask(helpers, slow, &signatures, end);
                assert_eq!(
                    got, want,
                    "{invalid:?} {helpers} {slow_valid} {slow_invalid}"
                );
            }
        }
    }

    #[test]
    fn each_check_gets_what_the_rules_ask_for() {
        fn exact(
            scheme: SchemeId,
            pubkey: &[u8; 32],
            message: &Hash32,
            signature: &[u8; SIGNATURE_BYTES],
        ) -> bool {
            let last = signature[SIGNATURE_BYTES - 1];
            let want = if last.is_multiple_of(2) {
                SchemeId::Sha2_128s
            } else {
                SchemeId::Shake128s
            };
            scheme == want && pubkey == &[last + 1; 32] && message == &[last + 2; 32]
        }
        for helpers in [0, 3] {
            let ask = |wrong: Option<u8>| {
                on_cores::<()>(helpers, exact, |check| {
                    Ok((0..40).all(|i| {
                        let mut signature = [9; SIGNATURE_BYTES];
                        signature[SIGNATURE_BYTES - 1] = i;
                        let scheme = [SchemeId::Sha2_128s, SchemeId::Shake128s][usize::from(i % 2)];
                        let message = [i + if wrong == Some(i) { 3 } else { 2 }; 32];
                        check(scheme, &[i + 1; 32], &message, &signature)
                    }))
                })
            };
            assert_eq!(ask(None), Ok(true));
            assert_eq!(ask(Some(39)), Ok(false));
        }
    }

    /// None of three checks ends before the other two have begun. That takes three threads.
    #[test]
    fn checks_run_at_the_same_time() {
        static BEGUN: Mutex<usize> = Mutex::new(0);
        static CHANGED: Condvar = Condvar::new();
        fn meet(_: SchemeId, _: &[u8; 32], _: &Hash32, _: &[u8; SIGNATURE_BYTES]) -> bool {
            let mut begun = BEGUN.lock().unwrap();
            *begun += 1;
            CHANGED.notify_all();
            let (begun, _) = CHANGED.wait_timeout_while(begun, WAIT, |n| *n < 3).unwrap();
            *begun >= 3
        }
        assert_eq!(ask(2, meet, &[[1, 0]; 5], Ok(true)), Ok(true));
    }

    /// The rules never wait for the threads, and only a few signatures wait for them.
    #[test]
    fn few_signatures_wait() {
        static FREE: Mutex<bool> = Mutex::new(false);
        static CHANGED: Condvar = Condvar::new();
        static HERE: AtomicUsize = AtomicUsize::new(0);
        fn stuck(_: SchemeId, _: &[u8; 32], _: &Hash32, _: &[u8; SIGNATURE_BYTES]) -> bool {
            if !is_helper() {
                HERE.fetch_add(1, Ordering::Relaxed);
                return true;
            }
            let free = FREE.lock().unwrap();
            let (free, _) = CHANGED.wait_timeout_while(free, WAIT, |f| !*f).unwrap();
            *free
        }
        let answer = on_cores::<()>(2, stuck, |check| {
            let all = (0..50).all(|_| check(SchemeId::Sha2_128s, &[0; 32], &[0; 32], &[0; 7856]));
            // Two with the threads and two in the queue.
            assert!(HERE.load(Ordering::Relaxed) >= 46);
            *FREE.lock().unwrap() = true;
            CHANGED.notify_all();
            Ok(all)
        });
        assert_eq!(answer, Ok(true));
    }

    #[test]
    fn nothing_is_checked_after_an_invalid_signature() {
        static CHECKED: AtomicUsize = AtomicUsize::new(0);
        fn invalid(_: SchemeId, _: &[u8; 32], _: &Hash32, _: &[u8; SIGNATURE_BYTES]) -> bool {
            CHECKED.fetch_add(1, Ordering::Relaxed);
            false
        }
        for helpers in [0, 1, 3] {
            CHECKED.store(0, Ordering::Relaxed);
            assert_eq!(ask(helpers, invalid, &[[0; 2]; 500], Ok(true)), Ok(false));
            // One for each thread, if all began before the first one ended.
            assert!(CHECKED.load(Ordering::Relaxed) <= helpers + 1);
        }
    }

    /// The rules hear of it even if this thread never sees an invalid signature.
    #[test]
    fn the_rules_stop_when_another_thread_finds_an_invalid_signature() {
        fn invalid_there(_: SchemeId, _: &[u8; 32], _: &Hash32, _: &[u8; SIGNATURE_BYTES]) -> bool {
            !is_helper()
        }
        let answer = on_cores::<()>(1, invalid_there, |check| {
            let start = std::time::Instant::now();
            while check(SchemeId::Sha2_128s, &[0; 32], &[0; 32], &[0; 7856]) {
                assert!(start.elapsed() < WAIT);
            }
            Ok(false)
        });
        assert_eq!(answer, Ok(false));
    }

    /// The first signature keeps the other thread busy, the second waits, and the third is invalid.
    #[test]
    fn a_waiting_signature_is_dropped_after_an_invalid_one() {
        /// How many checks have begun, and whether the first may end.
        static STATE: Mutex<(usize, bool)> = Mutex::new((0, false));
        static CHANGED: Condvar = Condvar::new();
        fn first_waits(_: SchemeId, _: &[u8; 32], _: &Hash32, s: &[u8; SIGNATURE_BYTES]) -> bool {
            let mut state = STATE.lock().unwrap();
            state.0 += 1;
            CHANGED.notify_all();
            if s[0] == 0 {
                drop(CHANGED.wait_timeout_while(state, WAIT, |s| !s.1).unwrap());
            }
            s[0] != 2
        }
        let answer = on_cores::<()>(1, first_waits, |check| {
            let ask = |n| check(SchemeId::Sha2_128s, &[0; 32], &[0; 32], &[n; 7856]);
            assert!(ask(0));
            let state = STATE.lock().unwrap();
            drop(
                CHANGED
                    .wait_timeout_while(state, WAIT, |s| s.0 < 1)
                    .unwrap(),
            );
            assert!(ask(1));
            assert!(!ask(2));
            STATE.lock().unwrap().1 = true;
            CHANGED.notify_all();
            Ok(false)
        });
        assert_eq!((answer, STATE.lock().unwrap().0), (Ok(false), 2));
    }

    /// A bug in the check stops the node as it does on one core. It is no verdict, and nothing
    /// waits for a thread that is gone.
    #[test]
    fn a_panic_in_a_thread_is_passed_on() {
        fn broken(_: SchemeId, _: &[u8; 32], _: &Hash32, _: &[u8; SIGNATURE_BYTES]) -> bool {
            assert!(!is_helper(), "planted by a test");
            true
        }
        let ended = Cell::new(false);
        let answer = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            on_cores::<()>(2, broken, |check| {
                let ask = |_| {
                    thread::sleep(Duration::from_micros(100));
                    check(SchemeId::Sha2_128s, &[0; 32], &[0; 32], &[0; 7856])
                };
                assert!((0..100).all(ask));
                ended.set(true);
                Ok(true)
            })
        }));
        assert!(answer.is_err() && ended.get());
    }

    /// If the system starts no thread, this one checks every signature. Here every start fails,
    /// because a new thread asks for a stack larger than any memory.
    #[test]
    fn every_signature_is_checked_if_no_thread_starts() {
        const NAME: &str = "signatures::tests::every_signature_is_checked_if_no_thread_starts";
        const STACK: &str = "RUST_MIN_STACK";
        let huge = (1_u64 << 60).to_string();
        if std::env::var(STACK).as_ref() != Ok(&huge) {
            // One test runs on the first thread of its process.
            let again = std::process::Command::new(std::env::current_exe().unwrap())
                .args([NAME, "--exact", "--test-threads=1"])
                .env(STACK, huge)
                .output()
                .unwrap();
            let said = String::from_utf8_lossy(&again.stdout);
            assert!(
                again.status.success() && said.contains("1 passed"),
                "{said}"
            );
            return;
        }
        assert!(thread::Builder::new().spawn(|| ()).is_err());
        for (n, helpers) in (1..=9).flat_map(|n| [1, 3, 7].map(|helpers| (n, helpers))) {
            let mut signatures = [[1, 0]].repeat(n);
            assert_eq!(ask(helpers, slow, &signatures, Ok(true)), Ok(true));
            for i in 0..n {
                signatures[i] = [0, 0];
                assert_eq!(ask(helpers, slow, &signatures, Ok(true)), Ok(false));
                signatures[i] = [1, 0];
            }
        }
    }

    #[test]
    fn small_blocks_start_no_threads() {
        let on = |cores, bytes| helpers(NonZeroUsize::new(cores), bytes);
        assert_eq!([0, 7855, 7856, 15_711].map(|bytes| on(8, bytes)), [0; 4]);
        assert_eq!([15_712, 23_568].map(|bytes| on(8, bytes)), [1, 2]);
        assert_eq!([1, 2, 4, 8].map(|cores| on(cores, 2 << 20)), [0, 1, 3, 7]);
        // On this computer.
        assert!(helpers(None, 2 << 20) < MOST_CORES);
    }
}
