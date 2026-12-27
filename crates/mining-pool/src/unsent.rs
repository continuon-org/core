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
            let path = entry?.path();
            let block = std::fs::read(&path)?;
            if path == unsent.path(&block) {
                unsent.blocks.push(block);
            }
        }
        Ok(unsent)
    }

    fn path(&self, block: &[u8]) -> PathBuf {
        self.folder.join(hex::encode(&sha3(TAG_BLOCK, block)))
    }

    /// Afterwards, not even a loss of power takes the block away.
    pub fn save(&self, block: &[u8]) -> io::Result<()> {
        let mut file = File::create(self.path(block))?;
        file.write_all(block)?;
        file.sync_all()?;
        sync(&self.folder)
    }

    pub fn push(&mut self, block: Vec<u8>) {
        self.blocks.push(block);
    }

    pub fn first(&self) -> Option<&Vec<u8>> {
        self.blocks.first()
    }

    /// This run does not send the block again. If `judged`, a later one does not either.
    pub fn answered(&mut self, block: &[u8], judged: bool) {
        self.blocks.retain(|unsent| unsent != block);
        if judged {
            // If the file stays, the next start sends the block again. The node knows it by then.
            let _ = std::fs::remove_file(self.path(block));
        }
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
        for block in [b"judged", b"early.", b"never.", b"halved"] {
            unsent.save(block).unwrap();
            unsent.push(block.to_vec());
        }
        unsent.answered(b"judged", true);
        unsent.answered(b"early.", false);
        assert_eq!(unsent.blocks, [b"never.", b"halved"]);
        std::fs::write(unsent.path(b"halved"), b"hal").unwrap();

        let mut unsent = Unsent::open(&place).unwrap();
        unsent.blocks.sort();
        assert_eq!(unsent.blocks, [b"early.", b"never."]);
        std::fs::remove_dir_all(&place).unwrap();
    }
}
