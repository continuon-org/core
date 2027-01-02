//! `aegis-fuzz-afl <target>`: coverage-guided AFL++ 4.40c fuzzing entry point.
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "../harness/mod.rs"]
mod harness;

fn main() -> Result<(), &'static str> {
    let name = std::env::args().nth(1).unwrap_or_default();
    let target =
        harness::Target::from_name(&name).ok_or("usage: aegis-fuzz-afl <qr|psbt|tx|address>")?;
    afl::fuzz!(|data: &[u8]| harness::run(target, data));
    Ok(())
}
