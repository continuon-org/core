//! Reading what the owner gives for a payee (`aegis/phone-verifier.md` §4.2):
//! the one address reader and the one rule for names. The app, the scanner and
//! the command line tool all use these, and show what they return, never the
//! text they were given.

use alloc::format;
use alloc::string::String;

use unicode_normalization::UnicodeNormalization;

use crate::address::{address, decode_address, grouped, Network};
use crate::rules::Bytes;

/// An address read once: the script that is enrolled and the address that is
/// shown come from the same reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Destination {
    script: Bytes,
    address: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressError {
    /// A Bech32 address in both upper and lower case.
    MixedCase,
    /// Anything else that is not an address of this network.
    Invalid,
}

impl Destination {
    /// Read a bare address. Spaces around it are dropped and an upper-case
    /// Bech32 address is taken in lower case; anything else beside the address
    /// is refused, a `bitcoin:` link too.
    pub fn read(network: Network, text: &str) -> Result<Self, AddressError> {
        let text = text.trim();
        let script = decode_address(network, text).ok_or_else(|| {
            let lower = text.to_ascii_lowercase();
            match text != lower && decode_address(network, &lower).is_some() {
                true => AddressError::MixedCase,
                false => AddressError::Invalid,
            }
        })?;
        match address(network, &script) {
            Some(a) if a == text || a == text.to_ascii_lowercase() => {
                Ok(Self { script, address: a })
            }
            _ => Err(AddressError::Invalid),
        }
    }

    pub fn script(&self) -> &[u8] {
        &self.script
    }

    /// The whole address, written from the script.
    pub fn address(&self) -> &str {
        &self.address
    }

    /// The whole address in groups of four.
    pub fn grouped(&self) -> String {
        grouped(&self.address)
    }

    /// The first and the last eight characters, to compare with the payee.
    pub fn ends(&self) -> (&str, &str) {
        // Every address is ASCII and longer than 16 characters.
        let a = self.address.as_str();
        (
            a.get(..8).unwrap_or(a),
            a.get(a.len().saturating_sub(8)..).unwrap_or(a),
        )
    }
}

/// The longest payee name, in characters.
pub const MAX_NAME: usize = 40;

/// A payee name the owner can tell from the app's own words. Only
/// [`PayeeName::read`] makes one, and only one of these can be enrolled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayeeName(String);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameError {
    /// Nothing in it is a letter or a digit.
    Empty,
    /// Longer than [`MAX_NAME`].
    TooLong,
    /// This character breaks a line, is invisible, changes the direction of
    /// text, is a symbol, a bar, or a colon, which the app puts after a name.
    Character(char),
    /// It reads like one of the app's own labels, such as "To yourself".
    Label,
}

/// The app's words for outputs and amounts that are not a payee, as [`folded`].
const LABELS: [&str; 9] = [
    "change",
    "fee",
    "total",
    "totalleavlngthewallet",
    "network",
    "lnputs",
    "unknown",
    "aegls",
    "noaddress",
];
/// Words no name may hold anywhere, as [`folded`].
const PHRASES: [&str; 4] = [
    "yourself",
    "yourwallet",
    "unknownreclplent",
    "recelveaddress",
];
/// How no name may begin, as [`folded`]: "Change address 5" is a line of the
/// app, and "Exchange address" is not.
const CHANGE_ADDRESS: &str = "changeaddress";

impl PayeeName {
    /// Spaces around the name are dropped. An accented letter can be written
    /// ready-made or as a letter and its accent: both give the same name (NFC).
    pub fn read(text: &str) -> Result<Self, NameError> {
        let text = text.trim_matches(' ');
        // No letter is written with more than four characters.
        if text.chars().count() > 4 * MAX_NAME {
            return Err(NameError::TooLong);
        }
        if let Some(c) = text.chars().find(|c| !allowed(*c)) {
            return Err(NameError::Character(c));
        }
        let name: String = text.nfc().collect();
        if name.chars().count() > MAX_NAME {
            return Err(NameError::TooLong);
        }
        let mut marks = 0;
        for (i, c) in name.nfd().enumerate() {
            // One letter may carry two accents, and an accent needs a letter.
            marks = if is_accent(c) { marks + 1 } else { 0 };
            if marks > 2 || (i == 0 && is_accent(c)) {
                return Err(NameError::Character(c));
            }
        }
        let f = folded(&name, 'n');
        if f.is_empty() {
            return Err(NameError::Empty);
        }
        // An accent does not make the app's words another name.
        let bare: String = f.chars().filter(|c| !is_accent(*c)).collect();
        if LABELS.contains(&bare.as_str())
            || PHRASES.iter().any(|p| bare.contains(p))
            || bare.starts_with(CHANGE_ADDRESS)
        {
            return Err(NameError::Label);
        }
        Ok(Self(name))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Whether the two would look alike in a list: equal but for upper and
    /// lower case, spaces, punctuation and letters that share a shape.
    pub fn looks_like(&self, other: &str) -> bool {
        // A Greek capital nu looks like an N, its small letter like a v.
        ['n', 'v'].map(|nu| folded(&self.0, nu) == folded(other, nu)) != [false; 2]
    }
}

impl From<PayeeName> for String {
    fn from(n: PayeeName) -> String {
        n.0
    }
}

/// A stored name as text to show. One that [`PayeeName::read`] would refuse,
/// from before that rule, is quoted with its hidden characters written out, so
/// it cannot pass for the app's own words. A right-to-left name is isolated, so
/// it does not reorder the amount beside it. A long one is cut, so it cannot
/// push the amount out of sight.
pub fn shown(name: &str) -> String {
    match PayeeName::read(name) {
        Ok(n) => {
            let text = match n.0.chars().any(is_right_to_left) {
                true => format!("\u{2068}{}\u{2069}", n.0),
                false => n.0.clone(),
            };
            match n.0 == name {
                true => text,
                false => format!("Payee \"{text}\""),
            }
        }
        Err(_) => {
            let mut s = String::from("Payee \"");
            for c in name.chars() {
                if s.chars().count() > 2 * MAX_NAME {
                    s.push('…');
                    break;
                }
                match allowed(c) && !is_right_to_left(c) || matches!(c, ':' | '|') {
                    true => s.push(c),
                    false => s.extend(c.escape_unicode()),
                }
            }
            s + "\""
        }
    }
}

fn is_accent(c: char) -> bool {
    matches!(c, '\u{0300}'..='\u{036F}')
}

fn is_right_to_left(c: char) -> bool {
    matches!(c, '\u{0590}'..='\u{08FF}')
}

/// Letters and digits of living scripts, the marks their words need, and plain
/// punctuation.
fn allowed(c: char) -> bool {
    match c {
        // The app puts a colon after a name, and a bar passes for an l.
        ':' | '|' => false,
        ' '..='~' => true,
        '’' | '‘' | '–' | '—' | '·' | '・' => true,
        // Fillers that are letters by class and draw nothing.
        '\u{115F}' | '\u{1160}' | '\u{3164}' | '\u{17B4}' | '\u{17B5}' | '\u{034F}' => false,
        // Letters that draw a bar or a colon, and phonetic small capitals.
        '\u{01C0}'..='\u{01C3}' | '\u{02D0}' | '\u{1D00}'..='\u{1DBF}' => false,
        '\u{0262}' | '\u{026A}' | '\u{0274}' | '\u{0276}' | '\u{0280}' | '\u{028F}' => false,
        '\u{0299}' | '\u{029C}' | '\u{029F}' | '\u{A730}' | '\u{A731}' | '\u{A7AE}' => false,
        // An l turned on its head, and the long I of old inscriptions.
        '\u{A780}' | '\u{A781}' | '\u{A7FE}' => false,
        // Accents, and the vowel and tone marks of Hebrew, Arabic, the scripts
        // of India, Thai, Lao, Burmese, Khmer and Japanese.
        '\u{0300}'..='\u{036F}'
        | '\u{05B0}'..='\u{05BD}'
        | '\u{064B}'..='\u{065F}'
        | '\u{0900}'..='\u{0DFF}'
        | '\u{0E00}'..='\u{0EFF}'
        | '\u{1000}'..='\u{109F}'
        | '\u{1780}'..='\u{17D3}'
        | '\u{3099}'
        | '\u{309A}' => true,
        // Letters dressed up as symbols, and forms kept for old encodings.
        '\u{2000}'..='\u{2BFF}' | '\u{FB00}'..='\u{FFFF}' => false,
        '\u{10000}'..='\u{1FFFF}' => false,
        c => c.is_alphanumeric(),
    }
}

/// The name reduced to the shapes of its letters and digits, each with the
/// accents of its ready-made letter, and a Greek capital nu as `nu`. An accent
/// that makes no ready-made letter can be hard to see (a dot on an i), so it is
/// left out. Marks of other scripts stay in their letter: the kana ga is not ka.
fn folded(name: &str, nu: char) -> String {
    let mut out = String::new();
    for c in name.nfc().filter(|c| !is_accent(*c)) {
        let mut parts = core::iter::once(c).nfd();
        let letter = parts.next().unwrap_or(c);
        let accents: String = parts.collect();
        let (letter, accents) = match accents.chars().all(is_accent) {
            true => (letter, accents.as_str()),
            false => (c, ""),
        };
        out.extend(shape(if letter == '\u{39D}' { nu } else { letter }));
        // The small letter of a capital i with a dot is an i.
        if !(accents == "\u{307}" && out.ends_with('l')) {
            out += accents;
        }
    }
    out
}

fn shape(c: char) -> impl Iterator<Item = char> {
    c.to_lowercase()
        .filter(|c| c.is_alphanumeric())
        .map(|c| match c {
            'i' | '1' | 'ı' | 'і' | 'ι' | 'ӏ' | 'ɩ' => 'l',
            '0' | 'о' | 'ο' => 'o',
            'а' | 'α' | 'ɑ' => 'a',
            'в' | 'β' => 'b',
            'с' | 'ϲ' => 'c',
            'ԁ' => 'd',
            'е' | 'ε' => 'e',
            'ԍ' | 'ɡ' => 'g',
            'н' | 'һ' | 'η' => 'h',
            'ј' | 'ϳ' => 'j',
            'к' | 'κ' => 'k',
            'м' | 'μ' | 'µ' => 'm',
            'р' | 'ρ' => 'p',
            'ѕ' => 's',
            'т' | 'τ' => 't',
            'ν' | 'ѵ' => 'v',
            'ԛ' => 'q',
            'ԝ' => 'w',
            'х' | 'χ' => 'x',
            'у' | 'υ' | 'ү' => 'y',
            'ζ' => 'z',
            c => c,
        })
}
