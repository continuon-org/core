//! A payee's address as it reaches the phone (`aegis/phone-verifier.md` §4.2):
//! scanned, bare or in a `bitcoin:` link, or typed, bare only.

use aegis_check::address::Network;
use aegis_check::payee::{AddressError, Destination};
use aegis_check::state::Method;

use crate::bip21::{is_bip21, parse_bip21, Bip21Error};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequestError {
    Address(AddressError),
    Link(Bip21Error),
    /// A link of another kind than `bitcoin:`.
    OtherLink,
    /// A typed address must be bare, so that all the owner reads is the address.
    TypedLink,
}

/// Where a scanned request asks to be paid, and the amount it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub to: Destination,
    pub sats: Option<u64>,
}

/// Read a scanned `bitcoin:` link or bare address.
pub fn read_request(network: Network, text: &str) -> Result<Request, RequestError> {
    let text = text.trim();
    let (addr, sats) = if is_bip21(text) {
        let r = parse_bip21(text).map_err(RequestError::Link)?;
        (r.address, r.amount_sats)
    } else if text.contains(':') {
        return Err(RequestError::OtherLink);
    } else {
        (text.into(), None)
    };
    let to = Destination::read(network, &addr).map_err(RequestError::Address)?;
    Ok(Request { to, sats })
}

/// Read an address to enroll, the way it was given.
pub fn read_payee(
    network: Network,
    text: &str,
    method: Method,
) -> Result<Destination, RequestError> {
    match method {
        Method::Scanned => Ok(read_request(network, text)?.to),
        Method::TypedAndConfirmed if text.contains(':') => Err(RequestError::TypedLink),
        Method::TypedAndConfirmed => {
            Destination::read(network, text).map_err(RequestError::Address)
        }
    }
}
