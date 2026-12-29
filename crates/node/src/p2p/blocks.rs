//! Block sync (`docs/p2p-wire.md` §8): which blocks to request from which peer, when to ask somebody
//! else, and in which order to check them (limits G6, G7, G9 and G28, and the stall rule).
//!
//! [`HeaderSync`] knows the chains, and this requests the blocks of those with more work than the
//! validated one. While the node is behind, it takes them in height order from up to ten peers. Once
//! it has caught up, it asks one peer for each new block, and another one if that takes too long.
//!
//! Nothing here opens a socket or a file or reads a clock. Each call returns the [`Action`]s that
//! the caller has to take, and [`BlockSync::go_on`] must be called about once a second too.

use super::finder::Now;
use super::frame::deadline;
use super::headers::{HeaderRules, Missing};
use super::message::{GetBlock, Message, FULL_HISTORY, RECENT_BLOCKS, RECENT_SERVED};
use super::peers::PeerId;
use super::session::{MAX_BLOCKS_ASKED, PUSH_GRACE};
use super::storage::Body;
use super::sync::{HeaderSync, Supplier};
use crate::archive::MAX_BLOCK_BYTES;
use crate::chain::Added;
use core_types::Hash32;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

/// How far beyond the last block in the store the node requests blocks (G7).
pub const WINDOW: usize = 1_024;
/// Blocks requested and not yet received, of all peers (G6).
pub const MAX_ASKED: usize = 160;
/// Peers asked at once while the node is behind.
pub const MAX_AT_ONCE: usize = 10;
/// How many places must be free before a peer gets another request during the first sync. Each
/// request costs one of the peer's frames (C7), which limits how fast small blocks arrive.
pub const BATCH: usize = MAX_BLOCKS_ASKED / 2;
/// A node that has caught up counts as behind again once it lacks more blocks than this.
pub const NEAR: usize = 16;
/// How long a peer may stay silent about a new block before the node also asks another one.
pub const ASK_AGAIN: Duration = Duration::from_secs(20);
/// The same if only inbound peers were asked, and an outbound one has the block. An attacker could
/// otherwise announce every block first and delay each by 20 s.
pub const ASK_OUTBOUND: Duration = Duration::from_secs(2);
/// Peers asked for one block within [`ASK_AGAIN`] and still silent, and how many of them may be
/// inbound (G9).
pub const MAX_SILENT: usize = 3;
pub const MAX_SILENT_INBOUND: usize = 2;
/// The stall time: the least, the most, and the least when nothing is left to request.
pub const STALL_LEAST: Duration = Duration::from_secs(2);
pub const STALL_MOST: Duration = Duration::from_secs(64);
pub const STALL_AT_END: Duration = Duration::from_secs(20);
/// How long a peer may deliver no block while others need its place: the time that C3 gives a full
/// block, and 10 s for the request to get there. That is so for every peer while the node asks fewer
/// than [`MAX_AT_ONCE`], and for an inbound one while it keeps an outbound one waiting.
pub const SILENT_FOR: Duration = Duration::from_secs(104);
/// A block that takes longer than this is slow: half of the time that C3 gives a full one.
pub const SLOW_BLOCK: Duration = Duration::from_secs(47);
/// How long a peer that did not have a block is not asked for it and later ones again, unless it
/// shows a better chain.
pub const LACKS_FOR: Duration = Duration::from_secs(600);
/// How long fewer than [`KEEP_OLD`] outbound peers may have the old blocks that the node needs next,
/// before one that keeps only recent ones makes room for another, and the time from one to the next.
pub const LOOK_FOR_OLD: Duration = Duration::from_secs(60);
/// With only one such peer, a slow one could hold up the node for as long as it likes. With this many,
/// the time from one to the next is [`KEEP_FOR`].
pub const KEEP_OLD: usize = 3;
/// With this many, no other one has to go. Otherwise all places would end up with peers that offer all
/// blocks, and hostile ones cost nothing more than others.
pub const ENOUGH_OLD: usize = 6;
/// Pause after a failure of this node's own disk.
pub const PAUSE: Duration = Duration::from_secs(10);
/// How many blocks before the height of its `hello` a peer may lack although it promised to have
/// every one. It may have changed to another branch since.
const RECENT: u64 = 10;
/// Peers selected to push compact blocks (G10). At least one of them is outbound.
pub const MAX_PUSHERS: usize = 3;
/// How long a peer is not selected after a push of it was of no use.
pub const NO_PUSH_FOR: Duration = Duration::from_secs(600);
/// Blocks remembered as pushed, for each peer.
const PUSHES_KEPT: usize = 10;
/// How long the node tries to ask fewer peers before it compares the speeds, and how long it does not
/// try again if the peers were the slow part.
const TRY_FOR: Duration = Duration::from_secs(60);
pub const KEEP_FOR: Duration = Duration::from_secs(600);
/// Blocks on side branches whose sender is remembered, in case they turn out to be invalid.
const MAX_SENDERS: usize = 1_024;

/// What the caller has to do, in this order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    /// If this is a `getblock` that cannot be sent, [`BlockSync::unsent`] has to follow.
    Send(PeerId, Message),
    /// The peer broke a rule or holds up the sync.
    Disconnect(PeerId),
    /// The peer does not have an old block that the node needs. Disconnect it if there is another
    /// address to try.
    Replace(PeerId),
    /// The peer delivered a new block of the best chain.
    WasUseful(PeerId),
    /// Give this block to the store, and its answer to [`BlockSync::added`]. There is at most one at
    /// a time.
    Add(Hash32, Body),
    /// The block is not needed any more.
    Remove(Body),
    /// Whether the node has caught up.
    AtTip(bool),
    /// Every block of the best known chain is connected. This ends the first sync, if enough seeds
    /// have shown what they know ([`super::finder::Finder::has_heard_enough`]). It comes each time
    /// until [`HeaderSync::first_sync_done`] is called.
    MayEndFirstSync,
}

/// What the store made of a block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Outcome {
    pub added: Added,
    /// The last block of the active chain.
    pub tip: Hash32,
    /// If the block was refused, the earliest invalid one of its chain, which can be itself.
    pub invalid: Option<Hash32>,
}

#[derive(Debug, Clone, Copy)]
struct Owed {
    id: Hash32,
    since: Duration,
    /// Somebody else has delivered it, so it does not count in G6 any more.
    arrived: bool,
    /// Whether the peer pushed it.
    is_push: bool,
}

struct Peer {
    outbound: bool,
    /// What its `hello` said.
    services: u64,
    height: u64,
    /// The blocks it was asked for, from the oldest.
    owes: Vec<Owed>,
    /// When its last [`Trial`] ended.
    tried: Option<Duration>,
    /// It showed that the line can carry more.
    is_fast: bool,
    /// It did not have the block at this height, and until when that counts.
    lacks: Option<(u64, Duration)>,
    /// Blocks that it has sent, while the caller checks them and puts them on disk. A compact one can
    /// be among them while the next full one comes.
    checking: Vec<Hash32>,
    /// It held up the sync, so it gets nothing new until it has delivered all it owes.
    one_at_a_time: bool,
    /// It let a new block wait. It is asked last until it delivers one.
    is_late: bool,
    last_block: Duration,
    /// How long it had owed blocks since its last one when it last sent a `notfound`, and when that
    /// was.
    waited: (Duration, Duration),
    /// How long its last block took.
    took: Option<Duration>,
    /// The node is about to disconnect it.
    is_leaving: bool,
    /// The last blocks it pushed, from the oldest.
    pushed: VecDeque<Hash32>,
    /// Until when it is not selected to push blocks.
    no_push_until: Duration,
    /// Until when it is asked for full blocks only, because a push may still arrive.
    full_until: Duration,
}

impl Peer {
    /// How long it has owed blocks since it delivered one. A `notfound` does not start this again, or
    /// a peer could keep its place for ever.
    fn waits(&self, now: Now) -> Duration {
        let (before, at) = self.waited;
        let since = self.owes.first().map(|o| o.since.max(at));
        before + since.map_or(Duration::ZERO, |since| now.mono.saturating_sub(since))
    }
}

/// What has held up the first missing block so far (§8).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pressure {
    Watch,  // An idle peer can wait before we ask for a second copy.
    Backup, // An idle peer can help now.
    End,    // Nothing more can be requested on this chain.
    Window, // G7 prevents the next request.
}

impl Pressure {
    fn blocked(self) -> bool {
        matches!(self, Self::End | Self::Window)
    }
}

/// The timer on the first missing block.
struct Stall {
    pressure: Pressure,
    block: Hash32,
    /// Who was asked for it first.
    peer: PeerId,
    /// When this peer has to deliver something, or it is disconnected.
    until: Duration,
}

struct Waiting {
    body: Body,
    from: PeerId,
    /// Whether the peer pushed it. It may do so before it has checked the block (§8.1), so it is not
    /// to blame if the block is invalid.
    is_push: bool,
}

/// One chain with missing blocks, and how many of them each peer has.
struct Path {
    missing: Missing,
    can: Vec<(Supplier, usize)>,
    /// The peers that no longer keep the first missing block.
    too_old_for: Vec<Supplier>,
    /// The peers that have said they lack it, if it is an old one.
    lack_it: Vec<Supplier>,
}

/// Bytes and the time they took.
#[derive(Default, Clone, Copy)]
struct Rate {
    bytes: u64,
    time: Duration,
}

impl Rate {
    fn add(&mut self, bytes: u64, time: Duration) {
        self.bytes += bytes;
        self.time += time;
        // So that it follows the line.
        if self.time > 2 * TRY_FOR {
            self.time /= 2;
            self.bytes /= 2;
        }
    }

    fn is_known(&self) -> bool {
        self.time >= Duration::from_secs(1) && self.bytes > 0
    }
}

/// The download speed of the whole node while it waits for blocks.
struct Speed {
    /// All bytes that peers have sent, and how many there were at the last look.
    received: Arc<AtomicU64>,
    seen: u64,
    at: Duration,
    /// While no peer holds up the sync.
    free: Rate,
    /// While one does. The line may be faster than this, so it counts only if nothing else is
    /// known, as in a short sync.
    stalled: Rate,
}

impl Speed {
    fn new(received: Arc<AtomicU64>, now: Duration) -> Self {
        Speed {
            seen: received.load(Ordering::Relaxed),
            received,
            at: now,
            free: Rate::default(),
            stalled: Rate::default(),
        }
    }

    fn pass(&mut self, is_asking: bool, is_stalled: bool, now: Duration) {
        let received = self.received.load(Ordering::Relaxed);
        if is_asking {
            let bytes = received.saturating_sub(self.seen);
            let time = now.saturating_sub(self.at);
            if is_stalled {
                self.stalled.add(bytes, time);
            } else {
                self.free.add(bytes, time);
            }
        }
        self.seen = received;
        self.at = now;
    }

    fn best(&self) -> Rate {
        if self.free.is_known() {
            self.free
        } else {
            self.stalled
        }
    }

    /// Bytes in this time, once it is known.
    fn bytes_in(&self, time: Duration) -> Option<u64> {
        let rate = Some(self.best()).filter(Rate::is_known)?;
        let bytes = u128::from(rate.bytes) * time.as_millis() / rate.time.as_millis();
        Some(u64::try_from(bytes).unwrap_or(u64::MAX))
    }

    fn start_trial(&self, peer: PeerId, now: Duration) -> Trial {
        Trial {
            peer,
            since: now,
            seen: self.received.load(Ordering::Relaxed),
            before: self.best(),
        }
    }

    /// The bytes and the time since the trial began.
    fn during(&self, trial: &Trial, now: Duration) -> Rate {
        let received = self.received.load(Ordering::Relaxed);
        Rate {
            bytes: received.saturating_sub(trial.seen),
            time: now.saturating_sub(trial.since),
        }
    }

    /// Whether at least half as many bytes again arrived in each second as before the trial.
    fn is_faster(&self, trial: &Trial, now: Duration) -> bool {
        let (new, old) = (self.during(trial, now), trial.before);
        // A block that arrives within a moment says little about the line.
        let time = new.time.max(Duration::from_secs(1));
        let new = u128::from(new.bytes) * old.time.as_millis();
        new * 2 >= u128::from(old.bytes) * time.as_millis() * 3
    }

    /// Whether the line has carried a full block since the trial began, or had a minute for it.
    fn is_over(&self, trial: &Trial, now: Duration) -> bool {
        let new = self.during(trial, now);
        new.bytes >= MAX_BLOCK_BYTES as u64 || new.time >= TRY_FOR
    }

    /// The time that a full block needs if this many peers send one at once.
    fn block_time(&self, peers: usize) -> Option<Duration> {
        let per_second = self.bytes_in(Duration::from_secs(1))?.max(1);
        let bytes = (MAX_BLOCK_BYTES * peers) as u64;
        Some(Duration::from_millis(
            bytes.saturating_mul(1_000) / per_second,
        ))
    }
}

/// A peer without a place gets blocks to send although `at_once` is used up, one after another. If the
/// line then carries much more than before, it was not the line that was slow. One block may be too
/// small to show that.
struct Trial {
    peer: PeerId,
    since: Duration,
    /// The bytes received before it, and the speed.
    seen: u64,
    before: Rate,
}

/// The blocks that a node requests.
pub struct BlockSync {
    peers: BTreeMap<PeerId, Peer>,
    /// Blocks that have arrived and are not in the store.
    waiting: HashMap<Hash32, Waiting>,
    /// The one that the store is checking.
    adding: Option<Hash32>,
    /// Who sent the blocks in the store that no active chain has checked yet.
    senders: HashMap<Hash32, PeerId>,
    /// Whether the node has caught up.
    synced: bool,
    /// The next one replaces it, so a peer is not to blame if another one brings the block in time.
    stall: Option<Stall>,
    stall_time: Duration,
    speed: Speed,
    /// How many peers to ask at once.
    at_once: usize,
    /// `at_once` has fallen. If fewer bytes than this arrive per minute, it was wrong.
    expected: Option<u64>,
    /// Until when it must not fall.
    keep_until: Duration,
    trial: Option<Trial>,
    /// A peer that owed blocks has gone during the trial.
    has_cost: bool,
    /// Before this time there is no trial.
    no_trial_until: Duration,
    paused_until: Duration,
    /// Since when too few outbound peers keep the old blocks that the node needs next, or since the last
    /// one had to make room.
    lacks_old: Option<Duration>,
    /// Nobody at all has them.
    needs_old: bool,
    /// Which peer is asked first.
    turn: usize,
    /// Whether to ask for new blocks in compact form.
    uses_compact: bool,
    /// Who shall push compact blocks, from the one that last delivered a new block.
    selected: Vec<PeerId>,
    /// Who was told so.
    told: BTreeSet<PeerId>,
    out: Vec<Action>,
}

impl BlockSync {
    /// `received` counts all bytes that arrive from peers.
    pub fn new(received: Arc<AtomicU64>, now: Now) -> Self {
        BlockSync {
            peers: BTreeMap::new(),
            waiting: HashMap::new(),
            adding: None,
            senders: HashMap::new(),
            synced: false,
            stall: None,
            stall_time: STALL_LEAST,
            speed: Speed::new(received, now.mono),
            at_once: MAX_AT_ONCE,
            expected: None,
            keep_until: Duration::ZERO,
            trial: None,
            has_cost: false,
            no_trial_until: Duration::ZERO,
            paused_until: Duration::ZERO,
            lacks_old: None,
            needs_old: false,
            turn: 0,
            uses_compact: false,
            selected: Vec::new(),
            told: BTreeSet::new(),
            out: Vec::new(),
        }
    }

    /// Asks for new blocks in compact form from now on. That saves nothing without a mempool.
    pub fn use_compact(&mut self) {
        self.uses_compact = true;
    }

    /// Whether the node has caught up.
    pub fn is_synced(&self) -> bool {
        self.synced
    }

    /// Whether the node needs old blocks that none of its peers keeps.
    pub fn needs_old_blocks(&self) -> bool {
        self.needs_old
    }

    /// Blocks that have arrived and are not in the store.
    pub fn waiting(&self) -> usize {
        self.waiting.len()
    }

    /// Requests for blocks that have not arrived from anybody.
    pub fn asked(&self) -> usize {
        self.owed().filter(|o| !o.arrived).count()
    }

    // ------------------------------------------------------------ what happens

    /// A handshake is done.
    pub fn connected(&mut self, id: PeerId, outbound: bool, services: u64, height: u64, now: Now) {
        let peer = Peer {
            outbound,
            services,
            height,
            owes: Vec::new(),
            tried: None,
            is_fast: false,
            lacks: None,
            checking: Vec::new(),
            one_at_a_time: false,
            is_late: false,
            last_block: now.mono,
            waited: (Duration::ZERO, now.mono),
            took: None,
            is_leaving: false,
            pushed: VecDeque::new(),
            no_push_until: Duration::ZERO,
            full_until: Duration::ZERO,
        };
        self.peers.insert(id, peer);
    }

    pub fn closed(&mut self, id: PeerId) {
        self.no_stall(id);
        let peer = self.peers.remove(&id);
        let owed = peer.is_some_and(|p| !p.owes.is_empty());
        self.has_cost |= owed && self.trial.is_some();
        self.told.remove(&id);
    }

    fn no_stall(&mut self, id: PeerId) {
        self.stall.take_if(|s| s.peer == id);
    }

    /// A `getblock` could not be sent.
    pub fn unsent(&mut self, id: PeerId, ids: &[Hash32]) {
        if let Some(peer) = self.peers.get_mut(&id) {
            peer.owes.retain(|o| !ids.contains(&o.id));
            peer.one_at_a_time &= !peer.owes.is_empty();
            self.stall.take_if(|s| s.peer == id);
        }
    }

    /// Whether a block that has just arrived from this peer is of use. If so, nobody else is asked
    /// for it while the caller checks that its body belongs to the header and puts it on disk. After
    /// that, it calls [`BlockSync::arrived`] or [`BlockSync::not_written`], or disconnects the peer.
    pub fn wants<R: HeaderRules>(
        &mut self,
        headers: &HeaderSync<R>,
        id: PeerId,
        block: &Hash32,
    ) -> bool {
        let is_wanted = self.is_missing(headers, block);
        if let Some(peer) = self.peers.get_mut(&id).filter(|_| is_wanted) {
            peer.checking.push(*block);
        }
        is_wanted
    }

    /// Whether the node knows the header and does not have the block.
    pub fn is_missing<R: HeaderRules>(&self, headers: &HeaderSync<R>, block: &Hash32) -> bool {
        let tree = headers.tree();
        tree.contains(block) && !tree.has_block(block) && !self.waiting.contains_key(block)
    }

    /// The peer has answered a request with this block, whether it is of use or not.
    pub fn answered(&mut self, id: PeerId, block: &Hash32, now: Now) {
        self.pass_time(now);

        self.no_stall(id);
        let Some(peer) = self.peers.get_mut(&id) else {
            return;
        };
        if let Some(at) = peer.owes.iter().position(|o| o.id == *block) {
            let owed = peer.owes.remove(at);
            let since = owed.since.max(peer.last_block);
            peer.took = Some(now.mono.saturating_sub(since));
        }
        peer.last_block = now.mono;
        peer.waited = (Duration::ZERO, now.mono);
        peer.is_late = false;
        peer.one_at_a_time &= !peer.owes.is_empty();
        if let Some(trial) = self.trial.as_ref().filter(|t| t.peer == id) {
            let is_faster = self.speed.is_faster(trial, now.mono);
            if is_faster || self.speed.is_over(trial, now.mono) {
                self.end_trial(now);
            }
            if is_faster {
                // One more place, beside those of all that owe blocks.
                let busy = self.peers.values().filter(|p| !p.owes.is_empty()).count();
                self.at_once = (self.at_once.max(busy) + 1).min(MAX_AT_ONCE);
                self.keep_until = now.mono + KEEP_FOR;
                if let Some(peer) = self.peers.get_mut(&id) {
                    peer.is_fast = true;
                }
            }
        }
    }

    fn end_trial(&mut self, now: Now) {
        let trial = self.trial.take();
        if let Some(peer) = trial.and_then(|t| self.peers.get_mut(&t.peer)) {
            peer.tried = Some(now.mono);
        }
    }

    /// A block that [`BlockSync::wants`] is on disk.
    pub fn arrived<R: HeaderRules>(
        &mut self,
        headers: &HeaderSync<R>,
        id: PeerId,
        block: Hash32,
        body: Body,
        is_push: bool,
    ) {
        self.is_checked(id, &block);
        // Another peer may have been faster.
        if self.is_missing(headers, &block) {
            let waiting = Waiting {
                body,
                from: id,
                is_push,
            };
            self.waiting.insert(block, waiting);
            let owed = self.peers.values_mut().flat_map(|p| &mut p.owes);
            owed.filter(|o| o.id == block)
                .for_each(|o| o.arrived = true);
        } else {
            self.out.push(Action::Remove(body));
        }
    }

    /// A block that [`BlockSync::wants`] could not be put on disk.
    pub fn not_written(&mut self, id: PeerId, block: &Hash32, now: Now) {
        self.is_checked(id, block);
        self.failed(now);
    }

    fn is_checked(&mut self, id: PeerId, block: &Hash32) {
        if let Some(peer) = self.peers.get_mut(&id) {
            peer.checking.retain(|c| c != block);
        }
    }

    /// The peer has sent the header of this stored block, so it has it by now, and those before it.
    pub fn shown<R: HeaderRules>(&mut self, headers: &HeaderSync<R>, id: PeerId, block: &Hash32) {
        let height = headers.tree().height(block);
        if let (Some(height), Some(peer)) = (height, self.peers.get_mut(&id)) {
            peer.lacks.take_if(|(lacks, _)| height >= *lacks);
        }
    }

    /// The peer does not have these blocks.
    pub fn not_found<R: HeaderRules>(
        &mut self,
        headers: &HeaderSync<R>,
        id: PeerId,
        ids: &[Hash32],
        now: Now,
    ) {
        self.pass_time(now);
        let suppliers = headers.suppliers();
        let supplier = suppliers.iter().find(|s| s.id == id);
        let heights = ids.iter().filter_map(|id| headers.tree().height(id));
        let lowest = heights.min();
        // Whoever promised the block and does not give it has probably reached its limit (G25).
        let has_promised = supplier.zip(lowest).is_some_and(|(supplier, height)| {
            let shown = headers.tree().height(&supplier.has).unwrap_or(0);
            let services = self.peers.get(&id).map_or(0, |peer| peer.services);
            services & (FULL_HISTORY | RECENT_BLOCKS) != 0 && self.keeps(id, shown, height)
        });
        let Some(peer) = self.peers.get_mut(&id) else {
            return;
        };
        peer.waited = (peer.waits(now), now.mono);
        peer.owes.retain(|o| !ids.contains(&o.id));
        // That was an answer.
        self.stall.take_if(|s| s.peer == id);
        peer.one_at_a_time &= !peer.owes.is_empty();
        if let (Some(supplier), Some(height)) = (supplier, lowest) {
            let before = peer.lacks.filter(|(_, until)| now.mono < *until);
            let height = before.map_or(height, |(before, _)| before.min(height));
            peer.lacks = Some((height, now.mono + LACKS_FOR));
            if supplier.outbound && has_promised && height + RECENT <= peer.height {
                self.out.push(Action::Replace(id));
            }
        }
    }

    /// The disk of this node failed. Peers are not to blame, so the node only waits.
    pub fn failed(&mut self, now: Now) {
        self.paused_until = now.mono + PAUSE;
    }

    /// The answer to [`Action::Add`]. `None` stands for a failure of this node. The block is tried
    /// again later, unless it `is_lost` from the disk.
    pub fn added<R: HeaderRules>(
        &mut self,
        headers: &mut HeaderSync<R>,
        block: Hash32,
        outcome: Option<Outcome>,
        is_lost: bool,
        now: Now,
    ) {
        self.adding = None;
        let Some(outcome) = outcome else {
            self.failed(now);
            if is_lost {
                self.forget(&block);
            }
            return;
        };
        self.stored(headers, block, outcome, now);
    }

    /// The store got this block from [`Action::Add`] or from this node itself.
    pub fn stored<R: HeaderRules>(
        &mut self,
        headers: &mut HeaderSync<R>,
        block: Hash32,
        outcome: Outcome,
        now: Now,
    ) {
        match outcome.added {
            Added::Active | Added::SideBranch => {
                headers.block_is_stored(&block);
                self.stall_time = (self.stall_time * 85 / 100).max(STALL_LEAST);
                // A program on this computer has sent the same block, and the store may be about to
                // read the body of this one. It stays until [`BlockSync::added`].
                let is_read = self.adding == Some(block);
                let waiting = (!is_read).then(|| self.forget(&block)).flatten();
                if let Some(Waiting { from, is_push, .. }) = waiting {
                    if outcome.added == Added::Active {
                        self.out.push(Action::WasUseful(from));
                        self.select(from, now);
                    } else if !is_push && self.senders.len() < MAX_SENDERS {
                        self.senders.insert(block, from);
                    }
                }
            }
            Added::Invalid => self.refuse(headers, outcome.invalid.unwrap_or(block)),
            Added::UnknownParent => {
                // The store must have lost it.
                let parent = headers.tree().header(&block).map(|h| h.prev_hash);
                parent.inspect(|parent| headers.block_is_gone(parent));
                self.failed(now);
            }
        }
        if outcome.tip != headers.tree().active() && headers.connect(outcome.tip).is_some() {
            let tree = headers.tree();
            self.senders.retain(|id, _| !tree.is_active(id));
            // While the node catches up, the others have these blocks already.
            if self.synced || tree.active() == tree.best() {
                headers.announce();
            }
        }
    }

    /// The block is invalid, so everything that builds on it goes.
    fn refuse<R: HeaderRules>(&mut self, headers: &mut HeaderSync<R>, block: Hash32) {
        let waiting = self.waiting.get(&block).filter(|w| !w.is_push);
        let waiting = waiting.map(|w| w.from);
        let sender = waiting.or_else(|| self.senders.get(&block).copied());
        let known: Vec<_> = self
            .waiting
            .keys()
            .chain(self.senders.keys())
            .copied()
            .collect();
        for id in headers.mark_invalid(block, known) {
            self.forget(&id);
            self.senders.remove(&id);
        }
        if let Some(id) = sender {
            self.disconnect(id);
        }
    }

    /// Removes a block that waits.
    fn forget(&mut self, block: &Hash32) -> Option<Waiting> {
        let waiting = self.waiting.remove(block)?;
        self.out.push(Action::Remove(waiting.body));
        Some(waiting)
    }

    fn disconnect(&mut self, id: PeerId) {
        if let Some(peer) = self.peers.get_mut(&id).filter(|p| !p.is_leaving) {
            peer.is_leaving = true;
            peer.owes.clear();
            self.out.push(Action::Disconnect(id));
            self.no_stall(id);
        }
    }

    // ------------------------------------------------------------ compact blocks

    /// A peer pushed a compact block, whose header has been handled. Returns whether to rebuild it.
    /// The peer then counts as asked for it. Any other push counts as data nobody asked for (C6).
    pub fn pushed<R: HeaderRules>(
        &mut self,
        headers: &HeaderSync<R>,
        id: PeerId,
        block: Hash32,
        now: Now,
    ) -> bool {
        let holders = self.holders(&block);
        let recent = holders.iter().filter(|(_, at)| now.mono < *at + ASK_AGAIN);
        let recent: Vec<_> = recent.map(|(id, _)| self.is_outbound(*id)).collect();
        let inbound = recent.iter().filter(|outbound| !**outbound).count();
        let is_wanted = self.is_missing(headers, &block);
        let is_outbound = self.is_outbound(id);
        let has_room = self.has_room(id);
        let Some(peer) = self.peers.get_mut(&id) else {
            return false;
        };
        if peer.pushed.contains(&block) {
            return false;
        }
        peer.pushed.push_back(block);
        if peer.pushed.len() > PUSHES_KEPT {
            peer.pushed.pop_front();
        }
        // An unknown one may be deferred, or header sync asks for what is before it.
        if !is_wanted || !headers.is_better(&block, &headers.tree().active()) {
            return false;
        }
        let is_owed = holders.iter().any(|(holder, _)| *holder == id);
        let is_allowed = recent.len() < MAX_SILENT && (is_outbound || inbound < MAX_SILENT_INBOUND);
        if !self.synced || is_owed || !is_allowed || !has_room {
            return false;
        }
        peer.owes.push(Owed {
            id: block,
            since: now.mono,
            arrived: false,
            is_push: true,
        });
        true
    }

    /// Whether this peer was asked for the block, and nobody has delivered it yet.
    pub fn is_owed(&self, id: PeerId, block: &Hash32) -> bool {
        let peer = self.peers.get(&id);
        peer.is_some_and(|p| p.owes.iter().any(|o| o.id == *block && !o.arrived))
    }

    /// What the peer sent did not become the block, or it lacks the transactions. Asks it for the
    /// full block. The 20 s of §8 go on, or a peer could hold a block back for twice as long.
    pub fn not_rebuilt(&mut self, id: PeerId, block: Hash32, now: Now) {
        self.deselect(id, now);
        if !self.is_owed(id, &block) {
            return self.unsent(id, &[block]);
        }
        let message = Message::GetBlock(GetBlock::Full(vec![block]));
        self.out.push(Action::Send(id, message));
    }

    /// The session did not allow a request for a compact block, because the peer may still push.
    pub fn compact_unsent(&mut self, id: PeerId, block: Hash32, now: Now) {
        self.unsent(id, &[block]);
        if let Some(peer) = self.peers.get_mut(&id) {
            peer.full_until = now.mono + PUSH_GRACE;
        }
    }

    /// A `setrelay` with mode `1` could not be sent. The next useful block selects the peer again.
    pub fn relay_unsent(&mut self, id: PeerId) {
        self.told.remove(&id);
        self.selected.retain(|other| *other != id);
    }

    /// Who shall push compact blocks.
    pub fn selected(&self) -> &[PeerId] {
        &self.selected
    }

    /// The peer has delivered a new block, so it comes first. Without a mempool nobody is selected,
    /// because each push would then bring nearly the whole block once more.
    fn select(&mut self, id: PeerId, now: Now) {
        let may_push = |p: &Peer| !p.is_leaving && now.mono >= p.no_push_until;
        if !self.uses_compact || !self.synced || !self.peers.get(&id).is_some_and(may_push) {
            return;
        }
        self.selected.retain(|other| *other != id);
        self.selected.insert(0, id);
        if self.selected.len() > MAX_PUSHERS {
            // The last one goes, unless no other is outbound.
            let outbound = self.selected.iter().filter(|id| self.is_outbound(**id));
            let is_only = outbound.count() == 1;
            let can_go = |id: &PeerId| !(is_only && self.is_outbound(*id));
            let last = self.selected.iter().rposition(can_go);
            last.map(|at| self.selected.remove(at));
        }
    }

    fn deselect(&mut self, id: PeerId, now: Now) {
        self.selected.retain(|other| *other != id);
        if let Some(peer) = self.peers.get_mut(&id) {
            peer.no_push_until = now.mono + NO_PUSH_FOR;
        }
    }

    /// Whether the peer has let the node wait for 20 s. If it pushed the block, that counts even if
    /// somebody else has delivered it by now.
    fn is_too_slow(&self, id: PeerId, now: Now) -> bool {
        self.peers.get(&id).is_some_and(|p| {
            let mut late = p.owes.iter().filter(|o| now.mono >= o.since + ASK_AGAIN);
            late.any(|o| !o.arrived || o.is_push)
        })
    }

    /// Tells the peers who shall push compact blocks and who no longer.
    fn tell<R: HeaderRules>(&mut self, headers: &HeaderSync<R>, now: Now) {
        for id in self.selected.clone() {
            if self.is_too_slow(id, now) {
                self.deselect(id, now);
            }
        }
        let (peers, synced) = (&self.peers, self.synced);
        let can = |id: &PeerId| peers.get(id).is_some_and(|p| !p.is_leaving);
        self.selected.retain(|id| synced && can(id));
        if !self.selected.is_empty() && !self.selected.iter().any(|id| self.is_outbound(*id)) {
            // Inbound peers alone could all hold a block back.
            let tip = headers.tree().active();
            let others = headers.suppliers().into_iter().filter(|s| {
                let peer = self.peers.get(&s.id);
                s.outbound && peer.is_some_and(|p| !p.is_leaving && now.mono >= p.no_push_until)
            });
            match others.min_by_key(|s| (s.has != tip, s.id)) {
                Some(other) => {
                    self.selected.truncate(MAX_PUSHERS - 1);
                    self.selected.push(other.id);
                }
                None => self.selected.clear(),
            }
        }
        for id in self.told.clone() {
            if !self.selected.contains(&id) {
                self.told.remove(&id);
                if let Some(peer) = self.peers.get_mut(&id) {
                    peer.full_until = now.mono + PUSH_GRACE;
                }
                self.out.push(Action::Send(id, Message::SetRelay(false)));
            }
        }
        for id in &self.selected {
            if self.told.insert(*id) {
                self.out.push(Action::Send(*id, Message::SetRelay(true)));
            }
        }
    }

    fn is_outbound(&self, id: PeerId) -> bool {
        self.peers.get(&id).is_some_and(|p| p.outbound)
    }

    // ------------------------------------------------------------ what to do

    /// Starts whatever can start now. Call it after each of the other calls, after anything that
    /// happens to the headers, and once a second.
    pub fn go_on<R: HeaderRules>(&mut self, headers: &mut HeaderSync<R>, now: Now) -> Vec<Action> {
        self.pass_time(now);
        // After a failure of their disk, the headers look as if no block were missing.
        if headers.is_ready() && headers.failure().is_none() {
            self.plan(headers, now);
        }
        let announcements = headers.take_out().into_iter();
        let sent = announcements.map(|(id, message)| Action::Send(id, message));
        self.out.extend(sent);
        std::mem::take(&mut self.out)
    }

    fn pass_time(&mut self, now: Now) {
        let asking = self.peers.values().any(|p| !p.owes.is_empty());
        let blocked = self.stall.as_ref().is_some_and(|s| s.pressure.blocked());
        self.speed.pass(asking, blocked, now.mono);
    }

    fn plan<R: HeaderRules>(&mut self, headers: &mut HeaderSync<R>, now: Now) {
        if !self.synced {
            self.expire(now);
        }
        let paths = self.paths(headers, now);
        self.look_for_old(paths.first(), now);
        // Nobody may have the blocks of the best chain. It must not keep the node from another one.
        let lead = paths.iter().position(|p| self.is_alive(p));
        let was_synced = self.synced;
        match lead.and_then(|at| paths.get(at)) {
            None => self.synced = !self.needs_old,
            Some(path) if path.missing.ids.len() > NEAR => self.synced = false,
            Some(_) => {}
        }
        if self.synced != was_synced {
            self.out.push(Action::AtTip(self.synced));
            self.stall = None;
            for peer in self.peers.values_mut() {
                peer.one_at_a_time = false;
            }
            if self.synced {
                headers.announce();
            }
        }
        if headers.is_first_sync() && headers.tree().active() == headers.tree().best() {
            self.out.push(Action::MayEndFirstSync);
        }
        self.tidy(headers, &paths, lead);
        self.tell(headers, now);
        if now.mono < self.paused_until {
            return;
        }
        if self.adding.is_none() {
            let first = paths.iter().filter_map(|p| p.missing.ids.first());
            let mut ready = first.filter_map(|id| Some((*id, self.waiting.get(id)?.body)));
            if let Some((id, body)) = ready.next() {
                self.adding = Some(id);
                self.out.push(Action::Add(id, body));
            }
        }
        let mut requests = Requests::new();
        if self.synced {
            for path in &paths {
                self.ask_for_new(headers, path, &mut requests, now);
            }
        } else if let Some(path) = lead.and_then(|at| paths.get(at)) {
            self.adapt(now);
            self.download(path, &mut requests, now);
        }
        for (id, ids) in requests.into_iter().filter(|(_, ids)| !ids.is_empty()) {
            let message = Message::GetBlock(GetBlock::Full(ids));
            self.out.push(Action::Send(id, message));
        }
    }

    /// The chains with more work than the validated one that miss blocks, the best first.
    fn paths<R: HeaderRules>(&self, headers: &HeaderSync<R>, now: Now) -> Vec<Path> {
        let tree = headers.tree();
        let (active, best) = (tree.active(), tree.best());
        let suppliers = headers.suppliers();
        let mut tips = vec![best];
        for supplier in &suppliers {
            // The best chain includes this one.
            if tree.is_before(&supplier.has, &best) {
                continue;
            }
            if !tips.contains(&supplier.has) {
                tips.push(supplier.has);
            }
        }
        tips.retain(|tip| headers.is_better(tip, &active));
        tips.sort_by(|a, b| {
            // The best one stays first among equals, because the sort is stable.
            let (a_wins, b_wins) = (headers.is_better(a, b), headers.is_better(b, a));
            b_wins.cmp(&a_wins)
        });
        let path = |tip: &Hash32| {
            let missing = tree.missing(tip, WINDOW)?;
            // This can walk over thousands of headers, and most peers have the same last block.
            let mut shared = HashMap::new();
            let can = suppliers.iter().map(|s| {
                let shared = shared.entry(s.has);
                let shared = *shared.or_insert_with(|| tree.shared(&missing, &s.has));
                (*s, shared.min(self.has_up_to(s.id, missing.from, now)))
            });
            let can: Vec<_> = can.filter(|(_, count)| *count > 0).collect();
            let keeps = |(s, _): &(Supplier, usize)| {
                self.keeps(s.id, tree.height(&s.has).unwrap_or(0), missing.from)
            };
            let (can, too_old): (_, Vec<_>) = can.into_iter().partition(keeps);
            // A new block may only not have reached them yet.
            let is_old = tree
                .height(tip)
                .is_some_and(|tip| missing.from + RECENT <= tip);
            let is_there = |s: &&Supplier| self.peers.get(&s.id).is_some_and(|p| !p.is_leaving);
            let lack_it = suppliers.iter().filter(|s| is_old && is_there(s));
            let lack_it = lack_it.filter(|s| self.has_up_to(s.id, missing.from, now) == 0);
            Some(Path {
                lack_it: lack_it.copied().collect(),
                missing,
                can,
                too_old_for: too_old.into_iter().map(|(s, _)| s).collect(),
            })
        };
        let mut paths = Vec::new();
        for path in tips.iter().filter_map(path) {
            // A node that is behind works on one chain only.
            let is_last = !self.synced && self.is_alive(&path);
            paths.push(path);
            if is_last {
                break;
            }
        }
        paths
    }

    /// How many blocks from height `from` on the peer may have, as far as it has not said that it
    /// lacks them.
    fn has_up_to(&self, id: PeerId, from: u64, now: Now) -> usize {
        match self.peers.get(&id) {
            None => 0,
            Some(peer) if peer.is_leaving => 0,
            Some(peer) => match peer.lacks {
                Some((height, until)) if now.mono < until => {
                    usize::try_from(height.saturating_sub(from)).unwrap_or(usize::MAX)
                }
                _ => usize::MAX,
            },
        }
    }

    /// Whether the peer still has the block at this height, by what it promised, and all later ones.
    /// It has shown a chain up to `shown`. The height in its `hello` does not count, because it needs no
    /// work: a peer could otherwise show one new block, claim to have dropped it, and make the node
    /// count as behind.
    fn keeps(&self, id: PeerId, shown: u64, height: u64) -> bool {
        self.peers.get(&id).is_some_and(|peer| {
            // One that promises nothing may have it.
            let only_recent = peer.services & (FULL_HISTORY | RECENT_BLOCKS) == RECENT_BLOCKS;
            !only_recent || height.saturating_add(RECENT_SERVED) > shown
        })
    }

    /// Outbound peers that do not keep the next block of the best chain make room for other addresses,
    /// one from time to time, and more often while fewer than [`KEEP_OLD`] keep it. Otherwise a new
    /// node whose peers all keep only recent blocks would never get the old ones.
    fn look_for_old(&mut self, best: Option<&Path>, now: Now) {
        self.needs_old =
            best.is_some_and(|path| !path.too_old_for.is_empty() && !self.is_alive(path));
        let keep_it = |path: &Path| path.can.iter().filter(|(s, _)| s.outbound).count();
        let pause = match best {
            Some(path) if keep_it(path) >= KEEP_OLD => KEEP_FOR,
            _ => LOOK_FOR_OLD,
        };
        let of_no_use = best.filter(|path| keep_it(path) < ENOUGH_OLD);
        let of_no_use = of_no_use
            .into_iter()
            .flat_map(|path| path.too_old_for.iter().chain(&path.lack_it));
        // The newest, so that the first ones stay, which are the seeds at first.
        let newest = of_no_use.filter(|s| s.outbound).map(|s| s.id).max();
        let Some(newest) = newest else {
            self.lacks_old = None;
            return;
        };
        if now.mono >= *self.lacks_old.get_or_insert(now.mono) + pause {
            self.lacks_old = Some(now.mono);
            self.out.push(Action::Replace(newest));
        }
    }

    /// Whether the first missing block has arrived, or was requested, or can be.
    fn is_alive(&self, path: &Path) -> bool {
        let first = path.missing.ids.first();
        !path.can.is_empty() || first.is_some_and(|id| self.is_here(id) || self.is_asked(id))
    }

    /// The blocks that have arrived and are not on disk yet.
    fn checking(&self) -> impl Iterator<Item = &Hash32> {
        self.peers.values().flat_map(|p| &p.checking)
    }

    /// Whether the block has arrived.
    fn is_here(&self, id: &Hash32) -> bool {
        self.waiting.contains_key(id) || self.checking().any(|c| c == id)
    }

    /// The blocks that have arrived and those that were requested, for G7 and G28.
    fn expected_blocks(&self) -> usize {
        self.waiting.len() + self.checking().count() + self.asked()
    }

    fn is_asked(&self, id: &Hash32) -> bool {
        self.owed().any(|o| o.id == *id)
    }

    /// Tells header sync which chain has arrived as a whole, and drops blocks that no chain needs.
    fn tidy<R: HeaderRules>(
        &mut self,
        headers: &mut HeaderSync<R>,
        paths: &[Path],
        lead: Option<usize>,
    ) {
        let mut received = headers.tree().active();
        for path in paths {
            let here = path.missing.ids.iter();
            let last = here.take_while(|id| self.waiting.contains_key(*id)).last();
            if let Some(id) = last.filter(|id| headers.is_better(id, &received)) {
                received = *id;
            }
        }
        headers.set_received(received);
        // While the node is behind, the best chain can change, and change back. So blocks stay until
        // the place is needed (G28).
        let is_full = self.expected_blocks() >= WINDOW;
        if self.synced || is_full {
            let paths = paths.iter().enumerate();
            let paths = paths.filter(|(n, _)| !is_full || Some(*n) == lead);
            let needed: HashSet<_> = paths.flat_map(|(_, p)| &p.missing.ids).collect();
            let unused = self.waiting.keys().filter(|id| {
                !needed.contains(id) && self.adding != Some(**id) // the store may be reading it
            });
            for id in unused.copied().collect::<Vec<_>>() {
                self.forget(&id);
            }
        }
    }

    // ------------------------------------------------------------ while behind

    /// Asks for the blocks of one chain in height order (§8, "First sync").
    fn download(&mut self, path: &Path, requests: &mut Requests, now: Now) {
        let ids = &path.missing.ids;
        let asked = self.owed().map(|o| &o.id).chain(self.checking());
        let asked: HashSet<_> = asked.collect();
        // What nobody was asked for, as places in `ids`.
        let is_open =
            |(_, id): &(usize, &Hash32)| !asked.contains(id) && !self.waiting.contains_key(*id);
        let mut open: BTreeSet<usize> = ids
            .iter()
            .enumerate()
            .filter(is_open)
            .map(|(n, _)| n)
            .collect();
        let most = |outbound: bool| {
            let can = path.can.iter().filter(|(s, _)| !outbound || s.outbound);
            can.map(|(_, count)| *count).max().unwrap_or(0)
        };
        // Inbound peers get only requests that no outbound one can answer.
        let (of_outbound, of_all) = (most(true), most(false));
        let part = |s: &Supplier, count| {
            if s.outbound {
                0..count
            } else {
                of_outbound..count
            }
        };

        let mut able: Vec<_> = path
            .can
            .iter()
            .map(|(s, count)| (*s, part(s, *count)))
            .collect();
        able.retain(|(s, part)| self.is_busy(s.id) || first_in(&open, part).is_some());
        // Those that owe blocks keep their places.
        let is_fast = |id| self.peers.get(&id).is_some_and(|p| p.is_fast);
        able.sort_by_key(|(s, _)| (!s.outbound, !self.is_busy(s.id), !is_fast(s.id), s.id));
        let without_place = able.split_off(self.at_once.min(able.len()));
        self.go_on_trying(&without_place, &mut open, ids, requests, now);
        self.turn = self.turn.wrapping_add(1);
        let first = self.turn % able.len().max(1);
        able.rotate_left(first);
        let (mut asked, mut expected) = (self.asked(), self.expected_blocks());
        // While the store works, more places in the window become free by themselves.
        if WINDOW.saturating_sub(expected) < BATCH && ids.first().is_some_and(|id| self.is_here(id))
        {
            return;
        }
        let mut waits = false;
        for (supplier, part) in able {
            let owes = self.peers.get(&supplier.id).map_or(0, |p| p.owes.len());
            waits |= supplier.outbound && owes == 0 && asked >= MAX_ASKED;
            if owes > MAX_BLOCKS_ASKED - BATCH {
                continue;
            }
            while asked < MAX_ASKED && expected < WINDOW {
                let next = first_in(&open, &part).filter(|_| self.has_room(supplier.id));
                let Some((at, id)) = next.and_then(|at| Some((at, ids.get(at)?))) else {
                    break;
                };
                self.request(supplier.id, *id, requests, now);
                open.remove(&at);
                asked += 1;
                expected += 1;
            }
        }
        // Inbound peers that came first may hold all of G6, so that the end of the window stays out of
        // reach and the stall rule does not start.
        if waits {
            self.drop_silent(|p| !p.outbound, now);
        }
        // A second request for the first block can use the last place in G7
        // while one distinct block in the window is still open.
        let no_more = first_in(&open, &(0..of_all)).is_none();
        let full = expected >= WINDOW && ids.first().is_some_and(|id| self.holders(id).len() > 1);
        if no_more || full {
            let at_end = !path.missing.more || of_all < ids.len();
            let why = if at_end {
                Pressure::End
            } else {
                Pressure::Window
            };
            self.press(path, why, requests, now);
        } else if let Some(why) = self.idle_pressure(path, &open, of_outbound, now) {
            self.press(path, why, requests, now);
        }
    }

    /// A peer that owes nothing can help when only others have the remaining work.
    /// Ask it at once if it has delivered a block and none of those others has.
    fn idle_pressure(
        &self,
        path: &Path,
        open: &BTreeSet<usize>,
        of_outbound: usize,
        now: Now,
    ) -> Option<Pressure> {
        let mut idle = false;
        let mut idle_delivered = false;
        let mut offers = 0;
        let mut recent = false;
        let mut delivered = false;
        for (s, count) in &path.can {
            // An inbound peer is idle in a healthy sync with outbound suppliers.
            if !s.outbound && of_outbound != 0 {
                continue;
            }
            let Some(p) = self.peers.get(&s.id) else {
                continue;
            };
            if first_in(open, &(0..*count)).is_some() {
                offers += 1;
                recent |= !p.owes.is_empty() && p.waits(now) < SLOW_BLOCK;
                delivered |= p.took.is_some();
            } else if p.owes.is_empty() {
                idle = true;
                idle_delivered |= p.took.is_some();
            }
        }
        if !idle {
            None
        } else if offers >= 2 && recent && (delivered || !idle_delivered) {
            Some(Pressure::Watch)
        } else {
            Some(Pressure::Backup)
        }
    }

    /// Asks one outbound peer that has no place for one block. Otherwise a few slow peers that came first
    /// could make the node believe that its line is slow, and a fast one would have nothing to do for
    /// as long as they stay.
    fn go_on_trying(
        &mut self,
        without_place: &[(Supplier, Range<usize>)],
        open: &mut BTreeSet<usize>,
        ids: &[Hash32],
        requests: &mut Requests,
        now: Now,
    ) {
        if self.has_cost {
            // The line may be too slow for one more block at once.
            self.end_trial(now);
            self.has_cost = false;
            self.no_trial_until = now.mono + KEEP_FOR;
        }
        if let Some(trial) = &self.trial {
            if self.is_busy(trial.peer) {
                return;
            }
            let is_here = self.peers.contains_key(&trial.peer);
            if !is_here || self.at_once >= MAX_AT_ONCE || self.speed.is_over(trial, now.mono) {
                self.end_trial(now);
            }
        }
        // While the node measures the speed after `at_once` has fallen, a trial would falsify it.
        let is_settled = self.expected.is_none() && self.speed.best().is_known();
        let has_room = self.asked() < MAX_ASKED && self.expected_blocks() < WINDOW;
        let is_time = now.mono >= self.no_trial_until;
        if self.at_once >= MAX_AT_ONCE || !is_settled || !has_room || !is_time {
            return;
        }
        let current = self.trial.as_ref().map(|t| t.peer);
        let tried = |id| self.peers.get(&id).and_then(|p| p.tried);
        // On a slow line each trial costs time, so second ones are rare.
        let last = self.peers.values().filter_map(|p| p.tried).max();
        let may_repeat = last.is_none_or(|last| now.mono >= last + KEEP_FOR);
        let can = without_place.iter().filter(|(s, _)| {
            let is_due = may_repeat || tried(s.id).is_none();
            let is_free = s.outbound && !self.is_busy(s.id);
            is_free && current.map_or(is_due, |id| id == s.id)
        });
        // Whoever had none, and then whoever had it longest ago.
        let next = can.min_by_key(|(s, _)| (tried(s.id), s.id));
        let next = next.and_then(|(s, part)| Some((s.id, first_in(open, part)?)));
        if let Some((id, at, block)) = next.and_then(|(id, at)| Some((id, at, ids.get(at)?))) {
            if self.trial.is_none() {
                self.trial = Some(self.speed.start_trial(id, now.mono));
            }
            self.request(id, *block, requests, now);
            open.remove(&at);
        }
    }

    /// Start the clock once. Delaying a second request never extends this deadline.
    fn press(&mut self, path: &Path, why: Pressure, requests: &mut Requests, now: Now) {
        let Some(id) = path.missing.ids.first() else {
            return;
        };
        if self.is_here(id) {
            return; // the store is the slow one
        }
        let holders = self.holders(id);
        let Some((first, _)) = holders.first() else {
            return;
        };
        // Start with the full grace. Keep the original target when the
        // second request has the same timestamp and a smaller peer id.
        self.stall.take_if(|s| s.block != *id);
        let stall = self.stall.get_or_insert_with(|| Stall {
            pressure: Pressure::Watch,
            block: *id,
            peer: *first,
            until: now.mono + deadline(MAX_BLOCK_BYTES as u64),
        });
        let was = stall.pressure;
        if was == Pressure::Watch {
            if why == Pressure::Watch {
                return;
            }
            if let Some(peer) = self.peers.get_mut(&stall.peer) {
                peer.one_at_a_time = true;
            }
            stall.pressure = why;
        }
        if why.blocked() && !was.blocked() {
            stall.pressure = why;
            // Filling a short chain just after an immediate backup should
            // still allow a slow first answer. A full window can wait less.
            if was == Pressure::Watch || why == Pressure::Window {
                let busy = self.peers.values().filter(|p| !p.owes.is_empty()).count();
                if let Some(block) = self.speed.block_time(busy) {
                    let floor = if why == Pressure::End {
                        STALL_AT_END
                    } else {
                        STALL_LEAST
                    };
                    let time = self
                        .stall_time
                        .max(floor)
                        .max(2 * block)
                        .min(deadline(MAX_BLOCK_BYTES as u64));
                    stall.until = stall.until.min(now.mono + time);
                }
            }
        }
        if holders.len() == 1 {
            let others = path.can.iter().map(|(s, _)| s).filter(|s| s.id != *first);
            let others = others.filter(|s| self.has_room(s.id) && !self.is_slow(s.id));
            let owes = |id| self.peers.get(&id).map_or(0, |p| p.owes.len());
            let other = others.min_by_key(|s| (!s.outbound, owes(s.id), s.id));
            // This may exceed G6 by one.
            if let Some(other) = other.map(|s| s.id) {
                self.request(other, *id, requests, now);
            }
        }
    }

    /// Disconnects a peer that held up the sync for too long.
    fn expire(&mut self, now: Now) {
        // Silent peers keep their places when the node asks fewer. On a slow line they would soon
        // have all of them, because C3 ends only the others. The limit for a silent peer with
        // 16 blocks (C13) is 18 minutes.
        if self.at_once < MAX_AT_ONCE {
            self.drop_silent(|_| true, now);
        }
        if let Some(stall) = self.stall.take_if(|s| now.mono >= s.until) {
            self.disconnect(stall.peer);
            self.stall_time = (self.stall_time * 2).min(STALL_MOST);
        }
    }

    /// Disconnects those of these peers that owe blocks and have delivered none for too long.
    fn drop_silent(&mut self, of: impl Fn(&Peer) -> bool, now: Now) {
        let is_silent = |p: &Peer| !p.owes.is_empty() && p.waits(now) >= SILENT_FOR;
        let silent = self.peers.iter().filter(|(_, p)| of(p) && is_silent(p));
        for id in silent.map(|(id, _)| *id).collect::<Vec<_>>() {
            self.disconnect(id);
        }
    }

    /// Chooses how many peers to ask at once, so that a slow line does not make them all miss their
    /// deadlines.
    fn adapt(&mut self, now: Now) {
        let Some(speed) = self.speed.bytes_in(TRY_FOR) else {
            return;
        };
        if let Some(limit) = self.expected {
            if self.speed.best().time < TRY_FOR {
                return;
            }
            self.expected = None;
            if speed < limit {
                // The line is not what makes the peers slow.
                self.at_once = MAX_AT_ONCE;
                self.keep_until = now.mono + KEEP_FOR;
                return;
            }
        }
        // As many as can each send a full block in time.
        let bytes = self.speed.bytes_in(SLOW_BLOCK).unwrap_or(0);
        let fits = usize::try_from(bytes / MAX_BLOCK_BYTES as u64).unwrap_or(usize::MAX);
        let fits = fits.clamp(1, MAX_AT_ONCE);
        let busy: Vec<_> = self.peers.values().filter(|p| !p.owes.is_empty()).collect();
        let is_slow = |p: &&&Peer| {
            let since = p.owes.first().map(|o| o.since.max(p.last_block));
            let waits = since.map(|since| now.mono.saturating_sub(since));
            waits.max(p.took).is_some_and(|time| time > SLOW_BLOCK)
        };
        let slow = busy.iter().filter(is_slow).count();
        let used = busy.len().min(self.at_once);
        if fits < used && slow * 2 > busy.len() && now.mono >= self.keep_until {
            // If the peers are what is slow, the speed falls with their number, and if it is the
            // line, not at all. This is halfway between.
            self.expected = Some(speed.saturating_mul((used + fits) as u64) / (2 * used as u64));
            self.at_once = fits;
            self.speed = Speed::new(self.speed.received.clone(), now.mono);
            for peer in self.peers.values_mut() {
                peer.took = None;
            }
        } else if self.speed.best().time >= TRY_FOR {
            self.at_once = self.at_once.max(fits);
        }
    }

    // ------------------------------------------------------------ after that

    /// Asks one peer for each missing block of a chain, and another one if that takes too long (§8,
    /// "New blocks").
    fn ask_for_new<R: HeaderRules>(
        &mut self,
        headers: &HeaderSync<R>,
        path: &Path,
        requests: &mut Requests,
        now: Now,
    ) {
        for (at, id) in path.missing.ids.iter().enumerate() {
            if self.asked() >= MAX_ASKED || self.expected_blocks() >= WINDOW {
                return;
            }
            if self.is_here(id) {
                continue;
            }
            let holders = self.holders(id);
            let is_outbound = |id: &PeerId| self.is_outbound(*id);
            let recent = holders.iter().filter(|(_, at)| now.mono < *at + ASK_AGAIN);
            let recent: Vec<_> = recent.map(|(id, at)| (is_outbound(id), *at)).collect();
            let inbound = recent.iter().filter(|(outbound, _)| !outbound).count();
            let last = recent.iter().map(|(_, at)| *at).max();
            let only_inbound =
                !holders.is_empty() && !holders.iter().any(|(id, _)| is_outbound(id));
            let soon = only_inbound && last.is_some_and(|at| now.mono >= at + ASK_OUTBOUND);

            let can = path
                .can
                .iter()
                .filter(|(_, count)| *count > at)
                .map(|(s, _)| s);
            let can = can.filter(|s| {
                let is_due = last.is_none() || soon && s.outbound;
                let is_allowed =
                    recent.len() < MAX_SILENT && (s.outbound || inbound < MAX_SILENT_INBOUND);
                let is_new = holders.iter().all(|(id, _)| *id != s.id);
                is_due && is_allowed && is_new && self.has_room(s.id)
            });
            let rank = |s: &&Supplier| {
                let peer = self.peers.get(&s.id);
                let is_late = peer.is_some_and(|p| p.is_late);
                let owes = peer.map_or(0, |p| p.owes.len());
                (
                    !s.outbound,
                    is_late,
                    owes,
                    Reverse(peer.map(|p| p.last_block)),
                )
            };
            let next = can.min_by_key(rank).copied();
            for (id, at) in &holders {
                if let Some(peer) = self
                    .peers
                    .get_mut(id)
                    .filter(|_| now.mono >= *at + ASK_AGAIN)
                {
                    peer.is_late = true;
                }
            }
            if let Some(next) = next {
                self.request(next.id, *id, requests, now);
                // Only the block after the validated ones, because the mempool fits no other.
                let parent = headers.tree().header(id).map(|h| h.prev_hash);
                let is_next = parent == Some(headers.tree().active());
                let full_until = self.peers.get(&next.id).map(|p| p.full_until);
                let may_ask = full_until.is_some_and(|until| now.mono >= until);
                if self.uses_compact && is_next && may_ask && !self.told.contains(&next.id) {
                    if let Some(ids) = requests.get_mut(&next.id) {
                        ids.retain(|other| other != id);
                    }
                    let message = Message::GetBlock(GetBlock::Compact(*id));
                    self.out.push(Action::Send(next.id, message));
                }
            }
        }
    }

    // ------------------------------------------------------------ helpers

    fn owed(&self) -> impl Iterator<Item = &Owed> {
        self.peers.values().flat_map(|p| &p.owes)
    }

    /// Who was asked for a block and when, from the first.
    fn holders(&self, id: &Hash32) -> Vec<(PeerId, Duration)> {
        let owed = |p: &Peer| p.owes.iter().find(|o| o.id == *id).map(|o| o.since);
        let holders = self.peers.iter();
        let mut holders: Vec<_> = holders
            .filter_map(|(id, p)| Some((*id, owed(p)?)))
            .collect();
        holders.sort_by_key(|(id, since)| (*since, *id));
        holders
    }

    fn is_busy(&self, id: PeerId) -> bool {
        self.peers.get(&id).is_some_and(|p| !p.owes.is_empty())
    }

    fn is_slow(&self, id: PeerId) -> bool {
        self.peers.get(&id).is_some_and(|p| p.one_at_a_time)
    }

    /// Whether the peer may be asked for one more block (C12).
    fn has_room(&self, id: PeerId) -> bool {
        self.peers.get(&id).is_some_and(|p| {
            let most = if p.one_at_a_time { 1 } else { MAX_BLOCKS_ASKED };
            !p.is_leaving && p.owes.len() < most
        })
    }

    fn request(&mut self, id: PeerId, block: Hash32, requests: &mut Requests, now: Now) {
        if let Some(peer) = self.peers.get_mut(&id) {
            peer.owes.push(Owed {
                id: block,
                since: now.mono,
                arrived: false,
                is_push: false,
            });
            requests.entry(id).or_default().push(block);
        }
    }
}

type Requests = BTreeMap<PeerId, Vec<Hash32>>;

fn first_in(open: &BTreeSet<usize>, part: &Range<usize>) -> Option<usize> {
    if part.is_empty() {
        return None; // `range` panics if it ends before it begins
    }
    open.range(part.clone()).next().copied()
}
