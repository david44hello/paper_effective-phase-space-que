# Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/AJELY.DCZDR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25561991  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25315623  
**Hexagon:** https://hexagonmath.org/2612.03264  

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/`) for *Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space*.

## Summary

We extend the unconditional logarithmic rate for arithmetic quantum unique ergodicity on the modular surface to the full three-dimensional unit tangent bundle. For every compactly supported smooth observable and every level-one Hecke–Maass representation of spectral parameter `t`, the multiplication operator compressed to that representation lies within `O((log t)^(-10^(-41)))` of its Liouville average in operator norm, uniformly over all `K`-types and their superpositions. Across level-one holomorphic and antiholomorphic discrete series of weight `2ℓ`, we obtain the same operator-norm rate `(log ℓ)^(-10^(-41))`, and we deduce effective equidistribution for Wigner distributions and shrinking phase-space balls.

## Repository Contents

- `paper/effective_phase_space_que_v2.pdf` — Frozen `v2` manuscript PDF (29 pages).
- `paper/effective_phase_space_que_v2.tex` — Standalone public LaTeX source for `v2`.
- [`lean/`](lean/README.md) — Lean 4 formalization (`EffectiveQUE`, pinned at tag [`v2.01`](https://github.com/david44hello/paper_effective-phase-space-que/tree/v2.01/lean), Apache License 2.0) with self-contained `lake comparator` challenge (`RegistryChallenge.lean`).
- Earlier release: tag [`v1.35`](https://github.com/david44hello/paper_effective-phase-space-que/tree/v1.35).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_effective-phase-space-que/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; also mirrored at `main/lean`). All 4 checked statements (Theorems 1.1, 1.2, and 1.4 and Corollary 1.3) are proved on the concrete modular phase space `X = PSL(2, ℤ) \ PSL(2, ℝ)` from published external automorphic and geometric results (`PublishedAutomorphicInputs`) passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms). Two short deductions of this paper's own proof remain outside Lean inside `PublishedAutomorphicInputs`: the eight-line strong-approximation translation from Nelson's adelic eq. (9) to the level-one form of Lemma 2.1 (eq. (2.2)), and the short Jensen-and-Mertens reduction from Thorner's Proposition 3.4 prime sum to the normalized `G(x_N)` bound in Proposition 6.2 (Appendix C); see [`lean/README.md`](lean/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:56:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
