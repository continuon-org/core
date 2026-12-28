//! A miner for graphics cards (#95). `docs/gpu-miner.md` says how to use it.
//!
//! | Module | What it does |
//! | --- | --- |
//! | [`source`] | Where the work comes from: the miner's own node, or a pool |
//! | [`engine`] | Searches, and sends what it finds |
//! | [`hasher`] | What the engine needs of a card, and the checks of its answers |
//! | [`event`] | What the program says, for people and for other programs |
//!
//! Nothing here decides consensus: the miner's node checks every block.
#![forbid(unsafe_code)]

pub mod engine;
pub mod event;
pub mod hasher;
pub mod source;
