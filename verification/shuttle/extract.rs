//! Read engine.rs from stdin. Select whole items by syntax, then emit their original bytes.
use proc_macro2::Span;
use std::collections::BTreeMap;
use std::io;
use syn::{spanned::Spanned, ImplItem, Item, Type};

const REQUIRED: &[&str] = &[
    "const TIP_POLL",
    "const STATUS_TIME",
    "struct Found",
    "struct Done",
    "Drop for Done",
    "fn next_work",
    "fn keep",
    "fn serve_node",
    "Shared::lock",
    "Shared::wait",
    "Shared::change",
    "State::take_work",
    "State::drop_work",
    "State::leave",
    "State::look_at_blocks",
    "State::has",
];

fn main() {
    let source = io::read_to_string(io::stdin()).unwrap();
    let file = syn::parse_file(&source).expect("cannot parse engine.rs");
    let mut pieces = BTreeMap::new();
    let mut keep = |name: String, span: Span| {
        if REQUIRED.contains(&name.as_str()) {
            let text = &source[span.byte_range()];
            assert!(
                pieces.insert(name.clone(), text).is_none(),
                "ambiguous {name}"
            );
        }
    };

    for item in &file.items {
        match item {
            Item::Const(c) => keep(format!("const {}", c.ident), c.span()),
            Item::Struct(s) => keep(format!("struct {}", s.ident), s.span()),
            Item::Fn(f) => keep(format!("fn {}", f.sig.ident), f.span()),
            Item::Impl(block) => {
                let Type::Path(ty) = &*block.self_ty else {
                    continue;
                };
                if ty.qself.is_some() || ty.path.segments.len() != 1 {
                    continue;
                }
                let owner = &ty.path.segments[0].ident;
                if let Some((_, path, _)) = &block.trait_ {
                    if path.is_ident("Drop") {
                        keep(format!("Drop for {owner}"), block.span());
                    }
                    continue;
                }
                for method in &block.items {
                    if let ImplItem::Fn(f) = method {
                        keep(format!("{owner}::{}", f.sig.ident), f.span());
                    }
                }
            }
            _ => {}
        }
    }
    for &name in REQUIRED {
        let text = pieces.get(name).unwrap_or_else(|| panic!("missing {name}"));
        if let Some((owner, _)) = name.split_once("::") {
            println!("impl {owner} {{\n{text}\n}}");
        } else {
            if name == "struct Found" {
                println!("#[allow(dead_code)]"); // Solo work has no pool share consumer.
            }
            println!("{text}");
        }
    }
}
