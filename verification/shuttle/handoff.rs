//! Shuttle test of the engine's handoff. check.py supplies the selected routines.
use shuttle::scheduler::{DfsScheduler, RandomScheduler};
use shuttle::sync::{
    mpsc, Arc, Condvar, LockResult, Mutex, MutexGuard, PoisonError, WaitTimeoutResult,
};
use shuttle::{thread, Runner};
use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Duration;

type Hash32 = [u8; 32];
struct Work {
    header: char,
    parent: Hash32,
    pool: Option<()>,
}

#[derive(Default)]
struct State {
    work: Option<Arc<Work>>,
    without: Instant,
    clock: Clock,
    waits: Duration,
    reason: Option<String>,
    solved: Option<Hash32>,
    left: Option<Hash32>,
    blocks: VecDeque<(Arc<Work>, Hash32)>,
    shares: VecDeque<Found>,
    load: u8,
    paused: bool,
    stop: bool,
    done: bool,
    searching: bool,
    hashes: u64,
    // The driver advances logical time under the same lock that protects the queue.
    now: Duration,
}
struct Shared {
    state: Mutex<State>,
    changed: Wake,
}

// The only elapsed() observer is serve_node. It sees time advance on waking.
// The pool's accounting clock has no role in solo delivery.
shuttle::thread_local! {
    static OBSERVED: Cell<Duration> = Cell::new(Duration::ZERO);
}
#[derive(Default)]
struct Instant(Duration);
impl Instant {
    fn now() -> Self {
        Self(OBSERVED.with(Cell::get))
    }
    fn elapsed(&self) -> Duration {
        Self::now().0 - self.0
    }
}
#[derive(Default)]
struct Clock {
    pools: Duration,
}
impl Clock {
    fn now(&self) -> &Self {
        self
    }
    fn solved(&self, _waiting: bool) {}
}

struct Wake {
    cv: Condvar,
    armed: mpsc::Sender<Duration>,
}
impl Wake {
    fn notify_all(&self) {
        self.cv.notify_all();
    }
    fn wait_timeout<'a>(
        &self,
        state: MutexGuard<'a, State>,
        time: Duration,
    ) -> LockResult<(MutexGuard<'a, State>, WaitTimeoutResult)> {
        // Shuttle's wait_timeout never expires. Announce the requested delay with
        // the lock held. The driver must acquire it before updating now and waking us.
        self.armed.send(time).unwrap();
        let pair = self.cv.wait_timeout(state, time)?;
        OBSERVED.with(|clock| clock.set(pair.0.now));
        Ok(pair)
    }
}

struct Settings<'a> {
    node: &'a Mutex<Vec<Duration>>,
    sent: Mutex<Vec<(char, Hash32, bool)>>,
}
struct ChainInfo {
    tip: (Hash32,),
}
struct Event;
macro_rules! json {
    ({}) => {
        ()
    };
}
fn call(node: &Mutex<Vec<Duration>>, method: &str, _: ()) -> Result<ChainInfo, ()> {
    assert_eq!(method, "getchaininfo");
    node.lock().unwrap().push(Instant::now().0);
    Err(()) // The poll supplies no tip update.
}
fn send_block(
    shared: &Shared,
    settings: &Settings,
    work: &Work,
    nonce: &Hash32,
    _: &(dyn Fn(Event) + Sync),
) {
    let done = shared.lock().done;
    settings
        .sent
        .lock()
        .unwrap()
        .push((work.header, *nonce, done));
}

include!("engine_items.rs");

const P: Hash32 = [1; 32];
const Q: Hash32 = [2; 32];
const TOKEN: Hash32 = [7; 32];
const SEED: u64 = 42;
const SAMPLES: usize = 1024;

fn handoff(deliver: bool, same_parent: bool) -> (bool, bool) {
    let (armed, delays) = mpsc::channel();
    let shared = Arc::new(Shared {
        state: Mutex::new(State {
            load: 100,
            ..State::default()
        }),
        changed: Wake {
            cv: Condvar::new(),
            armed,
        },
    });
    shared.change(|s| {
        s.take_work(Work {
            header: 'A',
            parent: P,
            pool: None,
        })
    });
    let a = next_work(&shared).unwrap();
    assert_eq!((a.header, a.parent), ('A', P));
    let done = Done(&shared);

    let polls = Arc::new(Mutex::new(Vec::new()));
    let node = deliver.then(|| {
        let reader = shared.clone();
        let log = polls.clone();
        let node = thread::spawn(move || {
            let settings = Settings {
                node: &log,
                sent: Mutex::new(Vec::new()),
            };
            serve_node(&reader, &settings, &|_| {});
            settings.sent.into_inner().unwrap()
        });
        let ms = Duration::from_millis;
        // First a notification just short of the deadline, then the deadline itself.
        assert_eq!(delays.recv().unwrap(), ms(250));
        shared.change(|s| s.now = ms(249));
        let residual = delays.recv().unwrap();
        assert!(polls.lock().unwrap().is_empty(), "early poll");
        assert_eq!(residual, ms(1));
        shared.change(|s| s.now = ms(250));
        assert_eq!(delays.recv().unwrap(), ms(250));
        assert_eq!(*polls.lock().unwrap(), [ms(250)], "deadline missed");
        node
    });

    // A is in flight. Race the source's reply B against completion of A.
    let writer = shared.clone();
    let source = thread::spawn(move || {
        let mut first = false;
        writer.change(|s| {
            first = s.solved.is_none();
            s.take_work(Work {
                header: 'B',
                parent: if same_parent { P } else { Q },
                pool: None,
            });
        });
        first
    });
    keep(&shared, &a, vec![(TOKEN, true)], 1);
    drop(done);
    let first = source.join().unwrap();
    let sent = node.map(|n| n.join().unwrap());

    let state = shared.lock();
    assert!(state.done && !state.searching);
    assert_eq!(state.solved, Some(P));
    assert!(state.shares.is_empty());
    assert_eq!(
        state.work.as_ref().map(|w| (w.header, w.parent)),
        if same_parent { None } else { Some(('B', Q)) },
        "wrong replacement after A, source_first={first}"
    );
    if let Some(sent) = sent {
        assert_eq!(
            sent.len(),
            1,
            "lost or duplicate delivery, queued={}",
            state.blocks.len()
        );
        let (job, nonce, after_done) = sent[0];
        assert_eq!((job, nonce), ('A', TOKEN));
        assert!(state.blocks.is_empty());
        assert_eq!(*polls.lock().unwrap(), [Duration::from_millis(250)]);
        (first, after_done)
    } else {
        assert_eq!(state.blocks.len(), 1);
        let (job, nonce) = &state.blocks[0];
        assert!(Arc::ptr_eq(job, &a) && *nonce == TOKEN);
        (first, false)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    assert!(
        matches!(args.len(), 3 | 4),
        "expected mode, parent and optional replay schedule"
    );
    let deliver = match args[1].as_str() {
        "dfs" => false,
        "random" => true,
        _ => panic!("expected dfs or random"),
    };
    let same_parent = match args[2].as_str() {
        "same" => true,
        "different" => false,
        _ => panic!("expected same or different"),
    };
    // The counters only summarize completed executions and never affect a schedule.
    let counts = Arc::new([AtomicUsize::new(0), AtomicUsize::new(0)]);
    let totals = counts.clone();
    let case = move || {
        let (first, late) = handoff(deliver, same_parent);
        totals[0].fetch_add(usize::from(first), Relaxed);
        totals[1].fetch_add(usize::from(late), Relaxed);
    };
    if let Some(schedule) = args.get(3) {
        shuttle::replay(case, schedule);
        return;
    }
    let n = if deliver {
        Runner::new(
            RandomScheduler::new_from_seed(SEED, SAMPLES),
            Default::default(),
        )
        .run(case)
    } else {
        Runner::new(DfsScheduler::new(None, false), Default::default()).run(case)
    };
    let first = counts[0].load(Relaxed);
    let late = counts[1].load(Relaxed);
    assert!(first > 0 && first < n);
    print!(
        "{} parent={} executions={n} B_before_keep={first} B_after_keep={}",
        args[1],
        args[2],
        n - first
    );
    if deliver {
        assert_eq!(n, SAMPLES);
        assert!(late > 0 && late < n);
        print!(" seed={SEED} poll_at_250ms={n} send_observed_done={late}");
    }
    println!();
}
