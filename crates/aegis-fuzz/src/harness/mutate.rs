//! Repeatable deterministic mutations over seed corpora for unit tests (`cargo test`).

/// SplitMix64 (Steele, Lea and Flood, 2014).
#[derive(Clone, Debug)]
pub struct Random(pub u64);

impl Random {
    pub fn number(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            return 0;
        }
        (self.number() % n as u64) as usize
    }
}

/// Choose one seed from `inputs` and apply zero to four deterministic byte/slice mutations.
pub fn mutated(random: &mut Random, inputs: &[Vec<u8>]) -> Vec<u8> {
    let Some(base) = inputs.get(random.below(inputs.len())) else {
        return Vec::new();
    };
    let mut data = base.clone();
    let edits = random.below(5);
    for _ in 0..edits {
        let at = match random.below(8) {
            0 => data.len().saturating_sub(random.below(5)),
            _ => random.below(data.len().saturating_add(1)),
        };
        let end = at.saturating_add(1 + random.below(32)).min(data.len());
        match random.below(8) {
            0 => {
                if let Some(byte) = data.get_mut(at) {
                    *byte ^= 1 << random.below(8);
                }
            }
            1 => {
                if let Some(byte) = data.get_mut(at) {
                    *byte = random.number() as u8;
                }
            }
            2 | 3 => {
                let widths = [1usize, 2, 4, 8];
                let width = widths[random.below(widths.len())];
                if let Some(field) = data.get_mut(at..at.saturating_add(width)) {
                    let mut wide = [0u8; 8];
                    wide[..width].copy_from_slice(field);
                    let steps = [1u64, u64::MAX, 0xfd, 0x1_0000];
                    let step = steps[random.below(steps.len())];
                    let value = u64::from_le_bytes(wide).wrapping_add(step);
                    field.copy_from_slice(&value.to_le_bytes()[..width]);
                }
            }
            4 => {
                let widths = [1usize, 2, 20, 32];
                let width = widths[random.below(widths.len())];
                if at.saturating_add(2 * width) <= data.len() {
                    data.copy_within(at..at + width, at + width);
                }
            }
            5 => {
                if at <= end && end <= data.len() {
                    data.drain(at..end);
                }
            }
            6 => {
                if let Some(slice) = data.get(at..end) {
                    let part = slice.to_vec();
                    data.splice(at..at, part);
                }
            }
            _ => {
                if let Some(other) = inputs.get(random.below(inputs.len())) {
                    data.truncate(at.min(data.len()));
                    let tail_start = at.min(other.len());
                    if let Some(tail) = other.get(tail_start..) {
                        data.extend_from_slice(tail);
                    }
                }
            }
        }
    }
    data
}
