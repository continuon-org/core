//! Found blocks that the node has not answered for.
//!
//! The log has only their headers, so a pool that stopped before its node answered could not build them
//! again. Each is a file until then. Its name is a digest of its content, so a half-written one is not
//! taken for a block.

use crate::share::TAG_BLOCK;
use node::rules::sha3;
use node_rpc::hex;
use std::fs::File;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// The name of the folder in the pool's directory.
pub const UNSENT_NAME: &str = "unsent-blocks";

pub struct Unsent {
    folder: PathBuf,
    blocks: Vec<Vec<u8>>,
}

fn sync(folder: &Path) -> io::Result<()> {
    File::open(folder)?.sync_all()
}

impl Unsent {
    /// Reads what an earlier run left in the pool's directory.
    pub fn open(directory: &Path) -> io::Result<Unsent> {
        let folder = directory.join(UNSENT_NAME);
        std::fs::create_dir_all(&folder)?;
        sync(directory)?;
        let mut unsent = Unsent {
            folder,
            blocks: Vec::new(),
        };
        for entry in std::fs::read_dir(&unsent.folder)? {
            let entry = entry?;
            let hash = |name: &str| hex::decode(name).is_some_and(|hash| hash.len() == 32);
            if !entry.file_name().to_str().is_some_and(hash) {
                // Not from the pool.
                continue;
            }
            let path = entry.path();
            let failed = |e| io::Error::other(format!("{}: {e}", path.display()));
            let block = std::fs::read(&path).map_err(failed)?;
            if path == unsent.path(&block) {
                unsent.blocks.push(block);
            } else {
                // The pool stopped while it wrote this one, so its share is not in the log either.
                std::fs::remove_file(&path).map_err(failed)?;
            }
        }
        Ok(unsent)
    }

    fn path(&self, block: &[u8]) -> PathBuf {
        self.folder.join(hex::encode(&sha3(TAG_BLOCK, block)))
    }

    /// Afterwards, not even a loss of power takes the block away. After an error there is no file, so that
    /// the log has the room.
    pub fn save(&self, block: &[u8]) -> io::Result<()> {
        let path = self.path(block);
        let write = || {
            let mut file = File::create(&path)?;
            file.write_all(block)?;
            file.sync_all()?;
            sync(&self.folder)
        };
        write().inspect_err(|_| {
            let _ = std::fs::remove_file(&path);
        })
    }

    pub fn push(&mut self, block: Vec<u8>) {
        self.blocks.push(block);
    }

    pub fn blocks(&self) -> &[Vec<u8>] {
        &self.blocks
    }

    /// This run does not send the block again, but the next one does.
    pub fn put_off(&mut self, block: &[u8]) {
        self.blocks.retain(|unsent| unsent != block);
    }

    /// Nobody sends the block again.
    pub fn done(&mut self, block: &[u8]) {
        self.put_off(block);
        // If the file stays, the next start sends the block again. The node knows it by then.
        let _ = std::fs::remove_file(self.path(block));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_whole_blocks_without_an_answer_come_back() {
        let name = format!("mining-pool-unsent-{}", std::process::id());
        let place = std::env::temp_dir().join(name);
        std::fs::create_dir(&place).unwrap();
        let mut unsent = Unsent::open(&place).unwrap();
        for block in [b"judged", b"orphan", b"never.", b"halved"] {
            unsent.save(block).unwrap();
            unsent.push(block.to_vec());
        }
        unsent.done(b"judged");
        unsent.put_off(b"orphan");
        assert_eq!(unsent.blocks, [b"never.", b"halved"]);
        let halved = unsent.path(b"halved");
        std::fs::write(&halved, b"hal").unwrap();
        // Somebody else's.
        std::fs::create_dir(unsent.folder.join("copies")).unwrap();
        std::fs::write(unsent.folder.join("notes"), b"mine").unwrap();

        // Opening it does not take them away.
        for _ in 0..2 {
            let mut unsent = Unsent::open(&place).unwrap();
            unsent.blocks.sort();
            assert_eq!(unsent.blocks, [b"never.", b"orphan"]);
        }
        assert!(!halved.exists() && place.join(UNSENT_NAME).join("notes").exists());
        std::fs::remove_dir_all(&place).unwrap();
    }
}
