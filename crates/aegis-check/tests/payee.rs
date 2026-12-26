//! Payee addresses and names (`aegis/phone-verifier.md` §4.2). Addresses are the
//! examples of BIP 173 and BIP 350; names are written by hand from the rule.

use aegis_check::address::Network;
use aegis_check::payee::{shown, AddressError, Destination, NameError, PayeeName, MAX_NAME};

const P2WPKH: &str = "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4";

#[test]
fn an_address_is_shown_as_its_script_writes_it() {
    let read = |t: &str| Destination::read(Network::Mainnet, t);
    for text in [
        P2WPKH.to_string(),
        P2WPKH.to_uppercase(),
        format!(" {P2WPKH}\n"),
    ] {
        let d = read(&text).unwrap();
        assert_eq!(d.address(), P2WPKH);
        assert_eq!(d.ends(), ("bc1qw508", "7kv8f3t4"));
        assert_eq!(d.script()[..2], [0x00, 0x14]);
    }
    let d = read("1BvBMSEYstWetqTFn5Au4m4GFg7xJaNVN2").unwrap();
    assert_eq!(d.ends(), ("1BvBMSEY", "7xJaNVN2"));
    assert_eq!(
        read("bc1qW508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4"),
        Err(AddressError::MixedCase)
    );
    for bad in [
        "",
        "bc1q",
        "tb1qw508d6qejxtdg4y5r3zarvary0c5xw7kxpjzsx",
        "1BvBMSEYstWetqTFn5Au4m4GFg7xJaNVN3",
        "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4?x=12345678",
        "bitcoin:bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4",
        "bc1qw508d6qej xtdg4y5r3zarvary0c5xw7kv8f3t4",
        "\u{200b}bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4",
    ] {
        assert_eq!(read(bad), Err(AddressError::Invalid), "{bad:?}");
    }
}

#[test]
fn ordinary_names_are_taken_as_they_are() {
    for name in [
        "Alice",
        "O'Neill & Sons, Ltd.",
        "René’s café – Zürich",
        "Nguyễn Thị Huế",
        "Changelly",
        "Coffee",
        "bitcoin",
        "Shop #12 (new)",
        "Ромашка",
        "Αθήνα",
        "हिन्दी",
        "ร้านกาแฟ",
        "日本コーヒー",
        "서울",
        "محمد",
        "דוד",
    ] {
        assert_eq!(PayeeName::read(name).unwrap().as_str(), name);
    }
    // The two ways to write an accented letter give one name.
    assert_eq!(
        PayeeName::read("Rene\u{301}").unwrap().as_str(),
        "Ren\u{e9}"
    );
    assert_eq!(PayeeName::read("  Alice ").unwrap().as_str(), "Alice");
    assert_eq!(shown("Alice"), "Alice");
    // Right-to-left names keep to themselves, so the amount beside them stays put.
    assert_eq!(shown("דוד"), "\u{2068}דוד\u{2069}");
}

/// What is stored is a name the rule takes, unchanged, and shows without quotes.
#[test]
fn a_name_read_again_stays_the_same() {
    for c in '\0'..=char::MAX {
        for text in [format!("Al{c}"), format!("Al{c}{c}")] {
            if let Ok(n) = PayeeName::read(&text) {
                assert_eq!(PayeeName::read(n.as_str()).as_ref(), Ok(&n), "{c:?}");
                assert!(!shown(n.as_str()).starts_with("Payee"), "{c:?}");
            }
        }
    }
}

#[test]
fn a_name_holds_nothing_hidden_and_no_line_break() {
    for c in [
        '\n',
        '\r',
        '\t',
        '\0',
        '\u{1b}',
        '\u{7f}',
        '\u{85}',
        '\u{a0}',
        '\u{ad}',
        '\u{34f}',
        '\u{61c}',
        '\u{115f}',
        '\u{1160}',
        '\u{17b4}',
        '\u{180e}',
        '\u{2003}',
        '\u{200b}',
        '\u{200d}',
        '\u{200e}',
        '\u{2028}',
        '\u{2029}',
        '\u{202e}',
        '\u{2060}',
        '\u{2066}',
        '\u{2069}',
        '\u{2800}',
        '\u{3000}',
        '\u{3164}',
        '\u{fe0f}',
        '\u{feff}',
        '\u{ffa0}',
        '\u{fff9}',
        '\u{fffd}',
        '\u{e000}',
        '\u{e0041}',
        '\u{e0100}',
        ':',
        '：',
        'Ａ',
        '𝐀',
        'Ⓐ',
        '₿',
        '→',
        '😀',
    ] {
        let name = format!("Al{c}ice");
        assert_eq!(
            PayeeName::read(&name),
            Err(NameError::Character(c)),
            "{c:?}"
        );
        // At either end too, where only plain spaces are dropped.
        for name in [format!("{c}Alice"), format!("Alice{c}")] {
            assert_eq!(PayeeName::read(&name), Err(NameError::Character(c)));
        }
        // Stored before the rule: quoted, on one line, nothing hidden.
        let s = shown(&name);
        assert!(s.starts_with("Payee \"Al") && s.ends_with("ice\""), "{s}");
        assert!(c == ':' || !s.contains(c), "{s:?}");
    }
    assert_eq!(
        PayeeName::read("\u{301}A"),
        Err(NameError::Character('\u{301}'))
    );
    let stacked = "A\u{301}\u{301}\u{301}";
    assert_eq!(
        PayeeName::read(stacked),
        Err(NameError::Character('\u{301}'))
    );
    for empty in ["", "  ", "...", "-"] {
        assert_eq!(PayeeName::read(empty), Err(NameError::Empty), "{empty:?}");
    }
    assert!(PayeeName::read(&"é".repeat(MAX_NAME)).is_ok());
    assert_eq!(
        PayeeName::read(&"e\u{301}".repeat(MAX_NAME))
            .unwrap()
            .as_str(),
        "\u{e9}".repeat(MAX_NAME)
    );
    assert_eq!(
        PayeeName::read(&"é".repeat(MAX_NAME + 1)),
        Err(NameError::TooLong)
    );
}

#[test]
fn a_name_does_not_read_like_the_apps_own_words() {
    for name in [
        "To yourself",
        "To yourself, receive address 0",
        "TO  YOUR-SELF",
        "To y\u{43e}urself",
        "Change",
        "change.",
        "Fee",
        "UNKNOWN RECIPIENT",
        "Unknown",
        "Your wallet",
        "Aegis",
        "Aeg1s",
        "(no address)",
    ] {
        assert_eq!(PayeeName::read(name), Err(NameError::Label), "{name}");
        assert_eq!(
            shown(name),
            format!(
                "Payee \"{}\"",
                shown(name)
                    .trim_start_matches("Payee \"")
                    .trim_end_matches('"')
            )
        );
        assert!(shown(name).starts_with("Payee \""));
    }
}

#[test]
fn names_that_look_the_same_are_found() {
    let like = |a: &str, b: &str| PayeeName::read(a).unwrap().looks_like(b);
    for (a, b) in [
        ("Alice", "alice"),
        ("Alice", "Alice\u{200b}"),
        ("Alice", "\u{410}lice"),
        ("Bill", "Biil"),
        ("Bob 10", "Bob lO"),
        ("Bob Ltd", "Bob Ltd."),
        ("ABC", "\u{410}\u{412}\u{421}"),
        // One spelling with a ready-made letter, one with its parts.
        ("Ren\u{e9}", "Rene\u{301}"),
        ("Rene\u{301}", "Ren\u{e9}"),
        ("\u{ac00}", "\u{1100}\u{1161}"),
        ("\u{9cb}", "\u{9c7}\u{9be}"),
        ("\u{f900}", "\u{8c48}"),
        // Greek: a capital nu, a yot. Cyrillic: yo, a straight U, izhitsa, qa.
        ("Nina", "\u{39d}ina"),
        ("Zo\u{eb}", "Zo\u{451}"),
        ("jan", "\u{3f3}an"),
        ("Yes", "\u{4ae}es"),
        ("Vera", "\u{474}era"),
        ("Quinn", "\u{51a}uinn"),
        ("\u{3bc}", "\u{b5}"),
        // The same Greek name in small letters, and i with a dot of its own.
        (
            "\u{39d}\u{3af}\u{3ba}\u{3bf}\u{3c2}",
            "\u{3bd}\u{3af}\u{3ba}\u{3bf}\u{3c2}",
        ),
        ("Alice", "Ali\u{307}ce"),
        ("\u{130}pek", "ipek"),
        // An accent that makes no letter.
        ("Bob", "Bob\u{332}"),
        ("Bob", "Bob\u{363}"),
    ] {
        assert!(like(a, b), "{a} {b}");
    }
    for (a, b) in [
        ("Alice", "Alicia"),
        ("Bob 1", "Bob 2"),
        ("Rene", "René"),
        ("André", "Андре"),
        // Kana with and without the voicing mark, and i with a breve.
        ("\u{30d1}\u{30d1}", "\u{30d0}\u{30d0}"),
        ("\u{304c}", "\u{304b}"),
        ("\u{439}", "\u{438}"),
    ] {
        assert!(!like(a, b), "{a} {b}");
    }
}

#[test]
fn a_line_of_the_summary_is_no_name() {
    for n in [
        "Total leaving the wallet",
        "U\u{39d}KNOWN RECIPIENT",
        "To yourse|f",
        "Unknown reci\u{307}pient",
        "To yourse\u{320}lf",
        "Ch\u{e1}nge",
    ] {
        assert!(PayeeName::read(n).is_err(), "{n}");
    }
}

#[test]
fn an_old_right_to_left_name_is_isolated() {
    // The vowel before the dagesh, as typed. The stored form has them the other way.
    let old = "\u{5d3}\u{5bc}\u{5b8}\u{5d5}\u{5d3}";
    let name: String = PayeeName::read(old).unwrap().into();
    assert_ne!(name, old);
    assert_eq!(shown(old), format!("Payee \"\u{2068}{name}\u{2069}\""));
}
