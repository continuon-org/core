# Files from rust-pq

The four files in `Spec/` are copies, not our work. They come from [`lean/Spec`](https://github.com/danrobinson/rust-pq/tree/456f18534a42e640d5fbaac691557e3d33ecbcb3/lean/Spec) of `danrobinson/rust-pq` at commit `456f18534a42e640d5fbaac691557e3d33ecbcb3`, under the MIT licence in [`LICENSE-MIT`](./LICENSE-MIT) (rust-pq offers MIT or Apache-2.0).

**Do not edit them.** The proof is only worth something while this is their text. `../check.sh` compares the files with `SHA256SUMS`, which was made from these copies: it finds an edit made here, not a difference from GitHub. To check them against the source:

```bash
git clone https://github.com/danrobinson/rust-pq /tmp/rust-pq
git -C /tmp/rust-pq checkout 456f18534a42e640d5fbaac691557e3d33ecbcb3
diff -r /tmp/rust-pq/lean/Spec Spec   # may list files that only rust-pq has
```
