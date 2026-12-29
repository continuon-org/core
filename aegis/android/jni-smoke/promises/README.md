# The promise machine

It tests promises 1 to 10 of [promises.md](../../../promises.md) over long random histories: payments, payees, limits, restarts, failed saves, moved clocks, older files and a lying server, all in one history. After every step, and after every call to the app that changes something, it compares the app with its own model of what the owner did, written from the promises.

**What is real:** the app's `Aegis.kt`, `Vault.kt`, `ChainSync.kt`, `ElectrumLink.kt`, `SealedFile.kt` and `Native.kt`, the Rust library behind them, and the connection to the server. Only the one line that reads the clock is replaced.

**What stands in:** the phone's storage and Keystore (`Phone.kt`, `AndroidStorage.kt`, `AndroidSystem.kt`), where every step can fail, or the process can die or lose power. `World.kt` holds the blocks, the signer and the server. `Coins.kt` holds its own keys, addresses, signatures and transactions, so an expected value never comes from the code under test.

## Running it

[run.sh](../run.sh) builds and runs it, in CI too, with the same 120 histories every time. Afterwards, `machine.sh` runs it by itself:

```bash
promises/machine.sh breaks         # the known breaks
promises/machine.sh recovery       # the way back after a failure
promises/machine.sh run 1000 300   # 300 other histories, about 2 to 3 seconds each
promises/machine.sh show 1012      # one history, step by step
```

When a history breaks a promise, the machine leaves out steps for as long as the same promise still breaks, and prints what remains.

## Known breaks

`Breaks.kt` holds each known break as one short history that **must still break**, with the promise and the reason it names. So CI stays green while a break is open, and turns red as soon as it is fixed, or when the history breaks for another reason. The random histories keep out of the way of the open breaks, so whatever they find is new.

**Whoever fixes a break** puts `null` in place of its reason in `Breaks.kt`, and takes its text out of the table in promises.md. The entry stays, and from then on its history must keep every promise. The random histories also go there again, but they seldom hit just those steps, so without the entry the break could come back unseen.

An entry is a debt, not an excuse: add one only for a break that is reported in an issue or in the pull request that adds it.

## The way back after a failure

`Recovery.kt` runs the app's own `Reminders.kt` and `CameraScanner.kt`, which the random histories do not use. Android's alarms, notifications, camera and views (the other `Android*.kt` files) and the QR decoder (`Zxing*.kt`) are stand-ins here. A failure must not take away the owner's way on: the hourly alarm goes on, a reminder comes later, a failed cancel leaves its button, and **Start again** opens a camera that stopped. Storage fails at every step in turn.

## What it does not cover

- The screens and reports, and in the random histories also notifications, reminders and alarms. The machine makes the hourly save itself, in some histories and not in others. For promise 6 it compares only the summary's data, before a screen draws it.
- `MainActivity.kt`. The machine repeats the order of its calls (sync, check, unlock, act) by hand.
- Taproot accounts: the account here is a P2WPKH one, on regtest.
- The Trezor path, promise 11, a real phone, a real Keystore and the fingerprint prompt.
- Moving coins, payment requests, reorganisations of the chain, files of an older app version and server data padded to the size limit (#695).
- The check that the newest block is recent. It is off on regtest.
- Blocks from the future in random histories. They need real proof of work outside regtest. `Breaks.kt` has them.
- A history that keeps every promise proves nothing about the others.
