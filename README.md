# Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/AJELY.DCZDR  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25648357  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25315623  
**Hexagon Math:** https://hexagonmath.org/2612.03264

## Abstract

Quantum unique ergodicity asks whether high-energy eigenfunctions on the modular surface equidistribute in phase space, in both position and direction. Lindenstrauss and Soundararajan proved this qualitatively with no rate. Effective phase-space rates were known before only under triple-product subconvexity, while unconditional rates were known only on the base surface. Here we extend the base-surface logarithmic rate of Thorner and collaborators to the full three-dimensional unit tangent bundle. For every compactly supported smooth observable and every level-one Hecke–Maass representation of spectral parameter t, we prove that the multiplication operator compressed to that representation lies within O((log t)^{-10^{-41}}) of its Liouville average in operator norm, uniformly over all K-types and their superpositions. Across level-one holomorphic and antiholomorphic discrete series of weight 2ℓ, we prove the same operator-norm rate (log ℓ)^{-10^{-41}}, and we deduce effective equidistribution for Wigner distributions and shrinking phase-space balls.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_effective-phase-space-que/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; also mirrored at `main/lean`). All 4 checked statements (Theorems 1.1, 1.2, and 1.4 and Corollary 1.3) are proved on the concrete modular phase space `X = PSL(2, ℤ) \ PSL(2, ℝ)` from published external automorphic and geometric results (`PublishedAutomorphicInputs`) passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms). Two short deductions of this paper's own proof remain outside Lean inside `PublishedAutomorphicInputs`: the eight-line strong-approximation translation from Nelson's adelic eq. (9) to the level-one forms of Lemma 2.1 (eq. (2.2)) and Section 9.1 (`nelson_levelOne_maass`, `nelson_levelOne_holo`), and the short Jensen-and-Mertens reduction from Thorner's Proposition 3.4 prime sum to the normalized `G(x_N)` bound in Proposition 6.2 (Appendix C); see [`lean/README.md`](lean/README.md).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_effective-phase-space-que/

## Contents

- `paper/effective_phase_space_que_v3.pdf`: the paper (v3, 30 pages).
- `paper/effective_phase_space_que_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_effective-phase-space-que/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_effective-phase-space-que/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:56:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_effective-phase-space-que/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_effective-phase-space-que/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:40:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981662** (`2026-12-26 08:00:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
