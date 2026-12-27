# Published packages

Builds the `continuon` packages for crates.io and PyPI from the files of this repository, so that no copy is kept here. It publishes nothing.

```sh
python3 tools/packages/build_packages.py /tmp/packages    # a new folder
(cd /tmp/packages/rust && cargo publish --dry-run)
(export SOURCE_DATE_EPOCH=$(git log -1 --format=%ct); cd /tmp/packages/python && uv build)    # the same file on every build
```

| Package | What it is | Made from |
| --- | --- | --- |
| crates.io `continuon` | The consensus rules as a library | `crates/core-types/src` |
| PyPI `continuon` | The claim checker, with the files it reads | `tools/claim-check` |

**Publishing needs the owner's yes each time.** A version can never be replaced on either site. Build from a clean checkout of `main`: `build_packages.py` refuses files that are not committed, and each package names its commit. Raise `VERSION` in `build_packages.py` first.

The Python package holds copies of repository files, so check them for names that the project no longer uses before you publish it. A published version keeps them for good.
