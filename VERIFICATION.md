# Reproducing the checks

Run commands from the repository root. The toolchain is Lean 4.35.0. The [Lake manifest](lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## 1. Inspect the source comparison

```sh
python3 tools/count.py
```

The [counter](tools/count.py) reconstructs the upstream source in a temporary folder. It checks the relative paths and file contents of the two source trees. It counts physical lines in all Lean files under `src/` and classifies only the three files that differ. Comments on a line with code count as code. A whitespace-only line counts as blank, even inside a block comment. The hashes intentionally refer to this snapshot. Editing the proof will change them.

## 2. Check the substitutions

```sh
lean --run tools/Beta.lean
```

[Beta.lean](tools/Beta.lean) repeats the substitutions using Lean's own expression operations. The [trace](verification/beta.trace) represents unchanged closed subterms as atoms. This checks the handling of bound variables. The type check of the full proof happens separately.

## 3. Reconstruct and check the export

Use 64-bit little-endian Linux with GNU g++ supporting C++20, Python 3.9+, zstd, curl, GNU coreutils, cmp and Lean 4.35.0. Allow at least 13 GB of free disk space in addition to the installed toolchain. The original checker run used seven workers.

```sh
bash reproduce.sh
```

[The script](reproduce.sh) downloads the 664 MB [compact solution export](https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst) into the ignored `replay/` directory. It reuses the local download if present. The script verifies the decompressed input before processing it. All numeric IDs below refer to that exact input or to the intermediate proof before renumbering.

1. [Index the expressions](tools/idx.cpp) by byte offset.
2. [Specialise the proof](tools/specialize.py) by substituting the modulus, its nonzero instance and the trivial character. The original uses occur at expression IDs 6357017 and 6356930.
3. [Recreate the trace](tools/trace.py), compare it with the saved trace and run the Lean substitution check.
4. [Trace dependencies](tools/slice.cpp) from the ordinary RH theorem, preserving inductive declaration blocks. Four declaration records in the prefix become redundant. Thirteen additional records follow the original RH endpoint and are omitted. The [reachability report](verification/reachability.log) gives the four excluded IDs.
5. Check the output hash and compare the first 351,098,073 bytes of both exports through the definition of Mathlib's RH. Then run the Lean toolchain's con-ron with `--verified`.

The [checker log](verification/con-ron.log) ends with `con-ron: accepted 204566 declarations (--verified)`. The [selected records](verification/audit.txt) identify the axioms and the type of the final theorem. In the output, type expression 93308009 points to the constant named `RiemannHypothesis`.

| Uncompressed file | Bytes | SHA-256 |
|---|---:|---|
| MIT compact export | 5,172,274,528 | `ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b` |
| Specialised export | 5,172,009,330 | `cf637d39b8c992bb278bd1ba803c74dacaa967daae133f53509ca87c25842577` |

The [optional codec](tools/codec.cpp) packs application nodes for distribution. It plays no role in the proof or the replay from the MIT input. The independent [upstream report](https://math.mit.edu/~drew/shortgrh/) covers the published editions. This repository's adaptation has its own checker log.

## 4. Build the editable Lean source

```sh
lake exe cache get
lake build Main
lake env lean Audit.lean
```

The source keeps an abstract modulus inside a local expression so the arithmetic tactics can operate on it. The final application supplies the trivial character modulo one. In the checked export the substitution has already happened.

The compact upstream project estimates one to two hours on 12 cores with 24 GB RAM. A complete build of the edited source has not been recorded. [Audit.lean](Audit.lean) checks the type and prints the axioms after a successful build. The expected set is `propext`, `Classical.choice` and `Quot.sound`.
