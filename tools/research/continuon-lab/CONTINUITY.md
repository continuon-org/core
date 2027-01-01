# Generational continuity: a local turnover drill

Run `python3 continuity.py` from this directory, then
`python3 -m unittest -v test_continuity`. All state lives in temporary directories.
No network, assets, keys, consensus rules, or production migration.

**Question:** Can six absent owners later exercise their existing rights without
renewing a receipt, even when none of the original archive operators remain?

The founder records six unspent rights and a spent seventh right. Each owner
retains the original JSON receipt (schema, right ID, version). The snapshot
contains the ownership and spent state. A trusted checkpoint carries its byte
length and SHA-256 digest, not a copy of its contents. For each byte column of
six equal zero-padded blocks, the founder evaluates the polynomial through
positions 0..5 over the integers modulo 257 at positions 6..17. Each host gets
three distinct evaluations. Budgets count whole evaluations, not JSON bytes.

Each step removes the fullest host(s) and their files before reading any
survivors, then fills the least populated host first. The two-step loss pattern
repeats twice. With three then six replacement pieces, exactly six survive
every loss and the last hosts are G,H,I,J. With two then seven, the first repair
leaves 1,1,3,3. The next loss leaves five. Seven later repairs arrive too late
for this decoder. This is an observed schedule, not a general impossibility proof.

The standalone successor uses Lagrange interpolation, not the founder's forward
differences. A test launches a new interpreter with only the successor code and
six pieces on I,J, checkpoint and receipts. The full drill checks all 64 joint
choices of local vs successor destination in **separate hypothetical histories**.
One SQLite database per history serializes all exercises; a second exercise
cannot change a recorded destination, even on reopening. Tests also race two
choices, reject an out-of-date version and detect damaged or duplicate pieces.

The shared-domain test groups G,H,I,J into all 15 possible partitions.
Each host belongs to exactly one group. Withhold one group's files at a
time: 32 of 37 cases restore and allow the first owner's choice exactly
once. In the other five, three or four hosts share the failed group, so
the reader refuses to create a ledger. These are separate hypothetical
histories, not outage probabilities. The test assumes the grouping is
known; it cannot detect a common provider or overlapping dependencies.

**Boundary:** Operator loss is directory deletion, not independent infrastructure.
The fixture assumes an authentic, current checkpoint, correct caller identity,
one active ledger and no changes during the handoff. Receipt IDs are not
authentication. A fresh database from an obsolete checkpoint could replay spent
rights. Real integration needs authoritative checkpoint selection, retirement
of old writers, durable history after handoff and independently implemented
client interoperability. Destinations are recorded choices, not transfers.
