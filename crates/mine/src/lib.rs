//! One command that mines within limits set by the owner of the computer (item T13 of the testnet
//! work list). `SKILL.md` says how to use it.
//!
//! The program hashes nothing itself, apart from the [`practice`] miner of the local test network.
//! It checks the owner's permission, starts a node and a miner, and stops the miner when a limit
//! is reached or the permission is gone.
//!
//! **What this cannot do:** a program that runs as the same user can change every file here. The
//! checks keep honest agents within what the owner allowed. They do not stop malware.
#![forbid(unsafe_code)]

pub mod allow;
pub mod computer;
pub mod files;
pub mod network;
pub mod permit;
pub mod practice;
pub mod run;
pub mod status;
pub mod usage;

use std::fmt;

/// Why something was not done. Programs read the code, people the message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    pub code: &'static str,
    pub message: String,
}

impl Failure {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        let message = message.into();
        Failure { code, message }
    }

    /// Whether only the owner can change it.
    pub fn needs_owner(&self) -> bool {
        matches!(
            self.code,
            "permission_missing" | "permission_unusable" | "owner_needed"
        )
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({})", self.message, self.code)
    }
}

impl std::error::Error for Failure {}

pub type Result<T> = std::result::Result<T, Failure>;
