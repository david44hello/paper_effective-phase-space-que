<!-- LIVE-LINKS-START -->
**Verified with Lean 4, lake comparator, and nanoda 0.4.32.**

All 4 main theorems of this paper (Theorems 1.1, 1.2, and 1.4 and Corollary 1.3) are formally proved on the concrete modular phase space `X = PSL(2, ℤ) \ PSL(2, ℝ)` from published external automorphic and geometric results (`PublishedAutomorphicInputs`) passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms). Two short deductions of this paper's own proof remain outside Lean inside `PublishedAutomorphicInputs`: (1) the eight-line strong-approximation translation from Nelson's adelic eq. (9) to the level-one forms of Lemma 2.1 (eq. (2.2)) and Section 9.1 (`nelson_levelOne_maass`, `nelson_levelOne_holo`), and (2) the short Jensen-and-Mertens reduction from Thorner's Proposition 3.4 prime sum `∑_{p ≤ z} G(|λ_φ(p)|²)/p` to the normalized `G(x_N)` bound used in Proposition 6.2 (Appendix C) and `RealUnfoldingBridge.lean`; classical Riemannian normal-coordinate charts and smooth pullbacks (`normal_coords`) are also taken as a cited geometric input, while the Section 8.2 radial shell cutoff `C^32` bounds, weight-shifted Selberg Weyl-law tail, base-weight and raised Maass and holomorphic Fourier normalizations, cusp-decay triple-product integrability and Casimir integration by parts, and spectral Parseval expansions are all proved inside Lean from `PublishedAutomorphicInputs`.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every theorem in the library typechecks in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) with zero custom axioms and zero open proofs (`sorry`). | Pass |
| lake comparator | Every proved main theorem matches the exact Lean declaration in `RegistryChallenge.lean` with no extra axioms. | Pass |
| nanoda 0.4.32 | Independent kernel re-check of the exported proof terms against `RegistryChallenge.lean`. | Pass |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_effective-phase-space-que/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Effective Arithmetic Quantum Unique Ergodicity Across the Full Modular Phase Space

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_effective-phase-space-que).

Lean 4 source: https://github.com/david44hello/paper_effective-phase-space-que/tree/main/lean (checked with lake comparator using nanoda 0.4.32). All 4 checked statements (Theorem 1.1, Theorem 1.2, Corollary 1.3, and Theorem 1.4) are proved on the concrete modular phase space `X = PSL(2, ℤ) \ PSL(2, ℝ)` with its Liouville probability measure `m`, `L²(X, m)`, `C_c^∞(X)`, Hecke–Maass and holomorphic Hecke cusp forms, Wigner distribution, and piecewise-`C¹` Riemannian geodesic balls from published external theorems (`PublishedAutomorphicInputs`: Nelson's triple-product bound in the level-one forms of Lemma 2.1 and Section 9.1, Soundararajan–Thorner weak subconvexity and Gelbart–Jacquet cuspidality, Hoffstein–Lockhart / Goldfeld–Hoffstein–Lieman `L(1, ad)` lower bounds, weighted spectral Parseval identity, classical Maass/holomorphic/Eisenstein Weyl counts, cusp-form rapid decay and spectral polynomial growth, Deligne's Ramanujan bound, Holowinsky–Soundararajan and Thorner shifted-convolution and prime-sum inputs, Kim–Sarnak bound, Petersson lowest-weight holomorphic and classical Maass Fourier expansions, and classical Riemannian normal-coordinate charts) passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms). Inside Lean, given `PublishedAutomorphicInputs`, the library proves the weight-shifted Selberg Weyl-law tail (`RealSpectral.lean`), base-weight and raised Maass and holomorphic Fourier normalizations via the Basset integral (`RealBaseFourier.lean`, `RealFourierExpansions.lean`), cusp-decay triple-product integrability and Casimir integration by parts (`RealCuspIBP.lean`, `RealHaarMeasure.lean`), spectral Parseval expansions for Maass and holomorphic matrix coefficients (`RealParsevalBridge.lean`), the Section 8.2 radial shell cutoff `C^32` bounds (`RealBalls.lean`), and the unfolded shifted-convolution bridge (`RealUnfoldingBridge.lean`). Two short assumed deductions of our paper remain outside Lean inside `PublishedAutomorphicInputs`: (1) the eight-line strong-approximation translation from Nelson's adelic eq. (9) to the level-one forms of Lemma 2.1 (eq. (2.2)) and Section 9.1 (`nelson_levelOne_maass`, `nelson_levelOne_holo`), and (2) the short Jensen-and-Mertens reduction from Thorner's Proposition 3.4 prime sum `∑_{p ≤ z} G(|λ_φ(p)|²)/p` to the normalized `G(x_N)` bound used in Proposition 6.2 (Appendix C) and `RealUnfoldingBridge.lean`. The non-vacuity witnesses in `ConsistencyWitnesses.lean` instantiate the two abstract family structures (`MaassPhaseSpaceFamily` and `HoloDiscreteSeriesFamily`) only and do not instantiate `PublishedAutomorphicInputs`.

The comments and headings summarize the results. For the full hypotheses, read the Lean declarations and the definitions of the statements they use. All four compared theorems in `EffectiveQUE/RealAssembly.lean` take `PublishedAutomorphicInputs`, even where the heading or comment omits that condition.

## Compared Main Theorems

| Paper result | Lean declaration (`EffectiveQUE.RealObjects.*`) | Status |
| --- | --- | --- |
| Theorem 1.1 (eqs. (1.1)–(1.2)) | `theorem_1_1_maass_phase_space_que` | Proved given `PublishedAutomorphicInputs` |
| Theorem 1.2 (eqs. (1.3)–(1.4)) | `theorem_1_2_microlocal_lifts_and_wigner` | Proved given `PublishedAutomorphicInputs` |
| Corollary 1.3 (eq. (1.5)) | `corollary_1_3_shrinking_balls` | Proved given `PublishedAutomorphicInputs` |
| Theorem 1.4 (eqs. (1.6)–(1.7)) | `theorem_1_4_holo_discrete_series_que` | Proved given `PublishedAutomorphicInputs` |

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md) for the library map and proof architecture, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full theorem-by-theorem mapping (separating the unconditional structural engines and concrete phase-space facts proved without `PublishedAutomorphicInputs` from the concrete deductions proved given `PublishedAutomorphicInputs`). `RegistryChallenge.lean` is the self-contained Mathlib-only challenge file used for independent checking with `lake comparator`.

## How to Verify

Install Lean 4 (`v4.35.0`) with `elan` and run from this folder:

```bash
lake build EffectiveQUE
lake env lean PrintAxioms.lean
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see `../LICENSE`.
