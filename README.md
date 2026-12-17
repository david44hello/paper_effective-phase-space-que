# Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.35` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25315623](https://doi.org/10.5281/zenodo.25315623)  
**Hexagon:** [hexagon:2612.03264](https://hexagonmath.org/2612.03264)

This repository contains the frozen manuscript (`v1.35`), public LaTeX source, and Lean 4 formalization companion (`lean/`, `comparator/`, and `notes/`) for *Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space*.

## Summary

We extend the unconditional logarithmic rate for arithmetic quantum unique ergodicity on the modular surface to the full three-dimensional unit tangent bundle. For every compactly supported smooth observable and every level-one Hecke–Maass representation of spectral parameter `t`, the multiplication operator compressed to that representation lies within `O((log t)^(-10^(-41)))` of its Liouville average in operator norm, uniformly over all `K`-types and their superpositions. Across level-one holomorphic and antiholomorphic discrete series of weight `2ℓ`, we obtain the same operator-norm rate `(log ℓ)^(-10^(-41))`, and we deduce effective equidistribution for Wigner distributions and shrinking phase-space balls.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/effective_phase_space_que_v1.35.pdf` | Frozen `v1.35` manuscript PDF (29 pages) |
| `paper/effective_phase_space_que.tex` | Public LaTeX source for `v1.35` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (`EffectiveQUE` library and `PrintAxioms.lean`, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file and configuration (`nanoda 0.4.32`) |
| `notes/` | Theorem-by-theorem claim map (`CLAIM_MAP.tsv`), reading guide (`WHAT_TO_READ.md`), and frozen statement checksums (`FROZEN_STATEMENTS_SHA256SUMS`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Unconditional structural engines (Targets 1–6 + supporting `Kirillov.high_frequency_tail`):** Proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Mathlib `v4.35.0` alone — covering Casimir three-term recurrence decay, unipotent divergence unfolding, Kirillov Whittaker strip bounds and high-frequency Fourier tail, Selberg smooth-pair sieve, Laguerre exact moments, and Hilbert weighted-shift and conductor operator-norm bounds.
- **Conditional end-to-end assemblies (Targets 7–8) & non-vacuity witnesses:** Deduce Theorems 1.1–1.2, Corollary 1.3, and Theorem 1.4 from two explicit uniform automorphic family interfaces (`MaassPhaseSpaceFamily` and `HoloDiscreteSeriesFamily`, both constructively shown non-empty), genuinely wired through Targets 1, 4, and 6; checked with `lake comparator` using `nanoda 0.4.32`.
- **Scope boundary:** The proved automorphic `L`-function lower bounds, triple-product and weak-subconvexity inputs, shifted-convolution inputs, spectral expansions into Casimir-recurrence periods, and smooth radial cutoff constructions remain in the paper.

| Target | Module | Paper results | Scope |
| --- | --- | --- | --- |
| `target1_casimir_recurrence_decay` | `EffectiveQUE.CasimirRecurrence` | Lemma 3.1, Proposition 3.2, Section 9.1 | Unconditional (three standard axioms alone) |
| `target2_unipotent_divergence_unfolding` | `EffectiveQUE.UnipotentUnfolding` | Proposition 4.1 (Steps 1–2) | Unconditional (three standard axioms alone) |
| `target3_kirillov_whittaker_strip_bounds` | `EffectiveQUE.KirillovWhittaker` | Lemma 5.1(1),(3), Lemma 5.2(1),(2) | Unconditional (three standard axioms alone) |
| `Kirillov.high_frequency_tail` (supporting) | `EffectiveQUE.KirillovHigh` | Lemma 5.2(1) Fourier `L²` tail | Unconditional (three standard axioms alone) |
| `target4_selberg_smooth_pair_sieve` | `EffectiveQUE.SelbergSieve` | Lemma 6.1, Propositions 6.2 & 7.3, Section 9.3, Appendix A | Unconditional (three standard axioms alone) |
| `target5_laguerre_exact_moments` | `EffectiveQUE.LaguerreMoments` | Section 9.2, Appendix A Table 2 | Unconditional (three standard axioms alone) |
| `target6_hilbert_weighted_shift_and_conductors` | `EffectiveQUE.HilbertShiftConductors` | Sections 1, 2, 8.2, 9.1, 9.4 | Unconditional (three standard axioms alone) |
| `target7_maass_phase_space_que_assembly` | `EffectiveQUE.MaassAssembly` | Theorems 1.1 & 1.2, Corollary 1.3 | Conditional on `MaassPhaseSpaceFamily` (witnessed non-empty) |
| `target8_holo_discrete_series_que_assembly` | `EffectiveQUE.HoloAssembly` | Theorem 1.4 | Conditional on `HoloDiscreteSeriesFamily` (witnessed non-empty) |

See [`notes/WHAT_TO_READ.md`](notes/WHAT_TO_READ.md) and [`notes/CLAIM_MAP.tsv`](notes/CLAIM_MAP.tsv) for full scope details and theorem-by-theorem mappings.

## How to Verify

From `lean/` with Lean `v4.35.0` and pinned Mathlib `v4.35.0`:

```bash
cd lean
lake build EffectiveQUE
lake env lean PrintAxioms.lean
```

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, notes, and repository documentation (`lean/`, `comparator/`, `notes/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
