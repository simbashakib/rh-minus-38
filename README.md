# RH − 38

Alpöge and Claude wrote 17,374,215 lines of Lean. Sernau and collaborators got the same five results into 112,827.

I asked GPT to keep just the Riemann hypothesis. We saved **38 lines**.

Eleven of them were blank.

## The receipts

| Project | Results in scope | Lines under `src/` |
|---|---|---:|
| [Alpöge and Claude](https://alpo.ge/remark.pdf) | RH and GRH for Dirichlet L-functions | 17,374,215 |
| [Sernau and collaborators, compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) | Same five results | 112,827 |
| [This adaptation](src/Main.lean) | RH only | 112,789 |

These are physical lines in Lean source files, including comments and blanks. [Andrew Sutherland's verification report](https://math.mit.edu/~drew/shortgrh/) gives the two upstream counts. The [complete source diff](verification/changes.diff) shows what changed in three files. The other 791 files are identical.

| Net reduction | Lines |
|---|---:|
| Code | 17 |
| Comments | 10 |
| Blank | 11 |
| **Total** | **38** |

Check the arithmetic offline with Python 3.9+ and Git. The counter reverses the patch in a temporary directory and checks both source trees against their recorded hashes.

```sh
python3 tools/count.py
```

To compare directly with an independent checkout of [commit 72fead10](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207), run `python3 tools/count.py --upstream ../grh-lean/grh-compact/src`.

## What changed mathematically?

The final step of the compact proof uses nonvanishing of Dirichlet L-functions to the right of the critical line. The zeta argument calls that theorem twice, at $s$ and $1-s$. Both calls use the trivial character modulo one, whose L-function is the Riemann zeta function.

This project substitutes that case directly into the exported proof. The functional equation then rules out nontrivial zeros on the other side of the line. The target is Mathlib's [existing definition of the Riemann hypothesis](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L185).

Why so few lines? The [one-sided estimate for primes](src/New/Main.lean) still uses auxiliary Dirichlet characters. Even when the initial modulus is one, the proof passes to modulus 18,480. Most of the work sits upstream of the specialisation.

## What passed verification?

**The transformed Lean proof export passed con-ron in verified mode.** The [recorded run](verification/con-ron.log) accepted 204,566 declaration records, down from 204,583. The [audit](verification/audit.txt) shows the target and the three axioms `propext`, `Classical.choice` and `Quot.sound`.

The editable [Lean source](src/Main.lean) is a separate adaptation. Its full Lake build remains unverified. The line counts describe the source. The checker result describes the transformed proof export. Neither measurement establishes minimality.

| To check | Run from the repository root |
|---|---|
| Source counts and the diff | `python3 tools/count.py` |
| Both substitutions on a small trace | `lean --run tools/Beta.lean` |
| Full export from the MIT input | `bash reproduce.sh` |
| Editable source | `lake exe cache get`, then `lake build Main` and `lake env lean Audit.lean` |

See [Verification](VERIFICATION.md) for requirements, checksums and the distinction between the two builds. The large proof export is reproducible from the pinned input and is excluded from Git.

## Credits

The proof is due to Levent Alpöge with Claude. Luke Sernau, colleagues at Anthropic and Claude produced the compact rewrite. Andrew Sutherland published the verification materials used here. This repository is a GPT-assisted specialisation of their work. It makes no claim to a new proof of RH.

[Apache 2.0](LICENSE) · [Notices](NOTICE) · [Mathlib attribution](ATTRIBUTION.md) · [Upstream bibliography](REFERENCES.md)
