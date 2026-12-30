//! `seeds <dir>` writes the initial corpus of each target to `<dir>/<target>/seed-NNN`
//! and an AFL++ dictionary to `<dir>/dictionary`.
//!
//! `check <target> <file>...` replays one or more inputs against a target harness.
#![forbid(unsafe_code)]

#[path = "../harness/mod.rs"]
mod harness;

use harness::{seeds, Target};
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["seeds", dir] => write_seeds(Path::new(dir)),
        ["check", target, files @ ..] if !files.is_empty() => {
            let target = Target::from_name(target).ok_or("unknown target")?;
            for file in files {
                println!("{file}");
                harness::run(target, &fs::read(file)?);
            }
            Ok(())
        }
        _ => Err("usage: seeds <dir> | check <target> <file>...".into()),
    }
}

fn write_seeds(dir: &Path) -> Result<(), Box<dyn Error>> {
    for (name, target) in Target::ALL {
        let target_dir = dir.join(name);
        fs::create_dir_all(&target_dir)?;
        for (i, data) in seeds::inputs(target).iter().enumerate() {
            fs::write(target_dir.join(format!("seed-{i:03}")), data)?;
        }
    }
    let mut dictionary = String::new();
    for token in seeds::dictionary() {
        dictionary.push('"');
        for b in token {
            let _ = write!(dictionary, "\\x{b:02x}");
        }
        dictionary.push_str("\"\n");
    }
    fs::write(dir.join("dictionary"), dictionary)?;
    Ok(())
}
