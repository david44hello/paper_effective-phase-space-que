# Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Paper Release:** `v1.35` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25315623](https://doi.org/10.5281/zenodo.25315623)  
**Hexagon:** [hexagon:2612.03264](https://hexagonmath.org/2612.03264)

This repository contains the Lean 4 formalization (`lean/`) for *Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space*.

## Summary

We extend the unconditional logarithmic rate for arithmetic quantum unique ergodicity on the modular surface to the full three-dimensional unit tangent bundle. For every compactly supported smooth observable and every level-one Hecke–Maass representation of spectral parameter `t`, the multiplication operator compressed to that representation lies within `O((log t)^(-10^(-41)))` of its Liouville average in operator norm, uniformly over all `K`-types and their superpositions. Across level-one holomorphic and antiholomorphic discrete series of weight `2ℓ`, we obtain the same operator-norm rate `(log ℓ)^(-10^(-41))`, and we deduce effective equidistribution for Wigner distributions and shrinking phase-space balls.

## Repository Contents

| Path | Description |
| --- | --- |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (`EffectiveQUE`, `RegistryChallenge.lean`, `PrintAxioms.lean`, `comparator.json`, and `formalization.yaml`) |
| `LICENSE` | Apache License, Version 2.0 |
| `NOTICE` | Third-party attribution notices |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_effective-phase-space-que/tree/main/lean (checked with lake comparator using nanoda 0.4.32). All 4 checked statements (Theorem 1.1, Theorem 1.2, Corollary 1.3, and Theorem 1.4) are proved on the concrete modular phase space `X = PSL(2, ℤ) \ PSL(2, ℝ)` with its Liouville probability measure, `L²(X, m)`, `C_c^∞(X)`, Hecke–Maass and holomorphic Hecke cusp forms, Wigner distribution, and Riemannian geodesic balls from published external automorphic and geometric theorems (`PublishedAutomorphicInputs`) passed as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms). Inside Lean, given `PublishedAutomorphicInputs`, the library proves the weight-shifted Selberg Weyl-law tail (`RealSpectral.lean`), base-weight and raised Maass and holomorphic Fourier normalizations via the Basset integral (`RealBaseFourier.lean`, `RealFourierExpansions.lean`), cusp-decay triple-product integrability and Casimir integration by parts (`RealCuspIBP.lean`, `RealHaarMeasure.lean`), spectral Parseval expansions for Maass and holomorphic matrix coefficients (`RealParsevalBridge.lean`), the Section 8.2 radial shell cutoff `C^32` bounds (`RealBalls.lean`), and the unfolded shifted-convolution bridge (`RealUnfoldingBridge.lean`). Two short deductions of this paper's own proof remain outside Lean inside `PublishedAutomorphicInputs`: (1) the eight-line strong-approximation translation from Nelson's adelic eq. (9) to the level-one form of Lemma 2.1 (eq. (2.2)), and (2) the short Jensen-and-Mertens reduction from Thorner's Proposition 3.4 prime sum `∑_{p ≤ z} G(|λ_φ(p)|²)/p` to the normalized `G(x_N)` bound used in Proposition 6.2 (Appendix C) and `RealUnfoldingBridge.lean`. The six underlying analytical, algebraic, and sieve engines of the paper — along with unconditional concrete phase-space facts such as geodesic-ball openness (`isOpen_geodesicBall`), right-`G` invariance of normalized Liouville measure, and global unfolded Poincaré lifting (`prop_4_1_lift`) — are proved unconditionally without `PublishedAutomorphicInputs`.

The guide in the [`lean` folder](lean/README.md) explains the formalization scope, theorem map, external input record, and verification commands.

## How to Verify

From `lean/` with Lean `v4.35.0` and pinned Mathlib `v4.35.0`:

```bash
cd lean
lake build EffectiveQUE
lake env lean PrintAxioms.lean
lake comparator --config comparator.json
```

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
