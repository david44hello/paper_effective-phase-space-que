# Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/AJELY.DCZDR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25561991  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25315623  
**Hexagon:** https://hexagonmath.org/2612.03264  

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/`, `comparator/`, and `notes/`) for *Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space*.

## Summary

We extend the unconditional logarithmic rate for arithmetic quantum unique ergodicity on the modular surface to the full three-dimensional unit tangent bundle. For every compactly supported smooth observable and every level-one Hecke–Maass representation of spectral parameter `t`, the multiplication operator compressed to that representation lies within `O((log t)^(-10^(-41)))` of its Liouville average in operator norm, uniformly over all `K`-types and their superpositions. Across level-one holomorphic and antiholomorphic discrete series of weight `2ℓ`, we obtain the same operator-norm rate `(log ℓ)^(-10^(-41))`, and we deduce effective equidistribution for Wigner distributions and shrinking phase-space balls.

## Repository Contents

- `paper/effective_phase_space_que_v2.pdf` — Frozen `v2` manuscript PDF (29 pages).
- `paper/effective_phase_space_que_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/`, `notes/` — Pure-Mathlib Lean 4 formalization (`EffectiveQUE`) and `lake comparator` challenge harness (pinned at tag [`v1.35`](https://github.com/david44hello/paper_effective-phase-space-que/tree/v1.35/lean), Apache License 2.0).
- Earlier release: tag [`v1.35`](https://github.com/david44hello/paper_effective-phase-space-que/tree/v1.35).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_effective-phase-space-que/tree/v1.35/lean (checked with `lake comparator` using `nanoda` 0.4.32). 6 of 8 checked statements are proved unconditionally (six standalone structural engines covering Casimir three-term recurrence identities and uniform large K-type decay of Lemma 3.1, Proposition 3.2, Corollary 3.3, and Section 9.1, unipotent divergence unfolding of Proposition 4.1 Steps 1–2, Kirillov–Whittaker strip bounds of Lemma 5.1 parts 1 and 3 and Lemma 5.2 parts 1–2, the elementary smooth-pair Selberg upper sieve and exponent balance of Lemma 6.1, Propositions 6.2 and 7.3, Section 9.3, and Appendix A, exact generalized Laguerre moments and Markov tails of Section 9.2 and Appendix A Table 2, and two-sided analytic conductor bounds and weighted-shift operator norms of Lemma 2.1, Proposition 2.2, and Sections 1, 8.2, 9.1, and 9.4), and 2 (the end-to-end phase-space QUE assemblies for Theorems 1.1–1.2 and Corollary 1.3 on Hecke–Maass representations and Theorem 1.4 on holomorphic and antiholomorphic discrete series) are proved from two explicit uniform automorphic family interfaces, shown to be satisfiable separately outside the eight compared targets, encoding cited L-function lower bounds, triple-product, weak-subconvexity, shifted-convolution, and weighted spectral Parseval inputs together with unformalized automorphic period identifications, spectral expansions into Casimir-recurrence periods, and smooth radial cutoff constructions of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional automorphic statements of Theorems 1.1–1.2, Corollary 1.3, and Theorem 1.4, the instantiation of the two family interfaces for actual level-one Hecke–Maass and holomorphic discrete-series representations on the modular unit tangent bundle, and the cited L-function, triple-product, shifted-convolution, and geometric cutoff proofs are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, notes, and repository documentation (`lean/`, `comparator/`, `notes/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:56:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
