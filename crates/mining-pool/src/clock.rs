//! The time that a miner can hold against a pool.
//!
//! It stands still while no pool could be of use: in a pause, and while the miner's own node is away or
//! has not yet taken a solved block. Nobody has to subtract such a time later, so it cannot be left out,
//! counted twice or taken off a wait that it was not a part of.

use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// Since the clock was made.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Time {
    /// The time in which the miner could work.
    pub run: Duration,
    /// The part of `run` in which the miner did not wait for an answer of its own node. All waiting that a
    /// pool can be blamed for is measured with this.
    pub pools: Duration,
}

/// All copies are the same clock. One thread asks the node, another one can pause the miner.
#[derive(Debug, Clone)]
pub struct Clock(Arc<Mutex<State>>);

#[derive(Debug)]
struct State {
    /// When `time` was right.
    at: Instant,
    time: Time,
    paused: bool,
    /// The miner's own node does not have a solved block yet.
    solved: bool,
    /// The miner's own node could not be used the last time.
    away: bool,
    /// The miner's own node is asked just now.
    asking: bool,
    stops: u32,
}

impl State {
    fn pass(&mut self, time: Duration) {
        if self.paused || self.solved || self.away {
            return;
        }
        self.time.run += time;
        if !self.asking {
            self.time.pools += time;
        }
    }
}

impl Default for Clock {
    fn default() -> Self {
        Clock(Arc::new(Mutex::new(State {
            at: Instant::now(),
            time: Time::default(),
            paused: false,
            solved: false,
            away: false,
            asking: false,
            stops: 0,
        })))
    }
}

impl Clock {
    /// The state until now. What is changed in it counts from now on.
    fn state(&self) -> MutexGuard<'_, State> {
        let mut state = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let now = Instant::now();
        let time = now.saturating_duration_since(state.at);
        state.pass(time);
        state.at = now;
        state
    }

    pub fn now(&self) -> Time {
        self.state().time
    }

    /// Whether the miner was told not to work.
    pub fn pause(&self, paused: bool) {
        let mut state = self.state();
        state.stops += u32::from(paused != state.paused);
        state.paused = paused;
    }

    /// Whether there is a solved block that the miner's own node does not have yet. No pool can give a job
    /// that this node accepts before it has the block.
    pub fn solved(&self, solved: bool) {
        self.state().solved = solved;
    }

    /// Whether the miner's own node could not be used the last time.
    pub fn away(&self) -> bool {
        self.state().away
    }

    pub fn set_away(&self, away: bool) {
        let mut state = self.state();
        state.stops += u32::from(away && !state.away);
        state.away = away;
    }

    /// Changes when a pause begins or ends, and when the miner's own node is away.
    pub fn stops(&self) -> u32 {
        self.state().stops
    }

    /// For a call to the miner's own node.
    pub fn ask<T>(&self, call: impl FnOnce() -> T) -> T {
        self.state().asking = true;
        let answer = call();
        self.state().asking = false;
        answer
    }

    /// As if so much more time had passed. For tests.
    #[doc(hidden)]
    pub fn pass(&self, time: Duration) {
        self.state().pass(time);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_stands_still_while_no_pool_can_be_of_use() {
        let clock = Clock::default();
        let seconds = |of: fn(Time) -> Duration| of(clock.now()).as_secs();
        let pass = || clock.pass(Duration::from_secs(10));
        let times = || (seconds(|t| t.run), seconds(|t| t.pools));
        pass();
        assert_eq!(times(), (10, 10));
        // The answer of the own node takes ten seconds, and five more in a pause.
        clock.ask(|| {
            pass();
            clock.pause(true);
            clock.pass(Duration::from_secs(5));
            clock.pause(false);
        });
        assert_eq!(times(), (20, 10));
        let states: [fn(&Clock, bool); 3] = [Clock::pause, Clock::solved, Clock::set_away];
        for state in states {
            state(&clock, true);
            pass();
            state(&clock, false);
        }
        // The end of one of them does not end the others.
        clock.pause(true);
        clock.solved(true);
        clock.solved(false);
        pass();
        assert_eq!(times(), (20, 10));
        clock.pause(false);
        pass();
        assert_eq!(times(), (30, 20));
    }

    #[test]
    fn it_goes_by_itself_and_all_copies_are_one() {
        let clock = Clock::default();
        let copy = clock.clone();
        std::thread::sleep(Duration::from_millis(20));
        assert!(copy.now().pools >= Duration::from_millis(20));
        copy.pause(true);
        let before = clock.now();
        std::thread::sleep(Duration::from_millis(5));
        assert_eq!(clock.now(), before);
    }
}
