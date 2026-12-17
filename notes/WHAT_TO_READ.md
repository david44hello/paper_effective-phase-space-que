# What to Read – `EffectiveQUE`

## Overview

This repository formalizes the analytical, algebraic, number-theoretic, and operator-theoretic engines of *Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space* in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode), with zero custom axioms. Every theorem in `EffectiveQUE` depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope split

| Category | Declarations | Status & Assumptions |
|---|---|---|
| Unconditional structural engines (Targets 1–6) | `target1_casimir_recurrence_decay` through `target6_hilbert_weighted_shift_and_conductors` | Proved unconditionally from Lean's three standard axioms and Mathlib alone |
| Unconditional supporting Fourier tail | `Kirillov.high_frequency_tail` (`KirillovHigh.lean`) | Proved unconditionally from Lean's three standard axioms and Mathlib alone (Lemma 5.2(1) `L²` Fourier tail on `\|v\| ≥ V`) |
| Conditional end-to-end assemblies (Targets 7–8) | `target7_maass_phase_space_que_assembly`, `target8_holo_discrete_series_que_assembly` | Proved given uniform family interfaces `MaassPhaseSpaceFamily` and `HoloDiscreteSeriesFamily`, genuinely wired through Targets 1, 4, and 6 |
| Non-vacuity witnesses | `nonempty_maass_phase_space_family`, `nonempty_holo_discrete_series_family` | Constructively proved for every spectral parameter `t ≥ 3` and every weight `2ℓ ≥ 12` |

## External analytic inputs encapsulated in the family interfaces

The structures `MaassPhaseSpaceFamily` / `MaassRepData` and `HoloDiscreteSeriesFamily` / `HoloRepData` in `lean/EffectiveQUE/Core.lean` state the external automorphic and geometric inputs explicitly as named fields, with uniform constants independent of the spectral parameter `t`, weight `ℓ`, and adjoint value `L`:

- Hoffstein–Lockhart and Goldfeld–Hoffstein–Lieman lower bounds on `L(1, ad φ)` and Holowinsky–Soundararajan lower bounds on `L(1, ad f)`.
- Nelson's uniform triple-product bound paired with Soundararajan–Thorner weak subconvexity and weighted spectral Parseval decomposition of `L²(PSL₂(ℤ)\PSL₂(ℝ), m)` (Bisain–Humphries–Mandelshtam–Walsh–Wang; Wu).
- Automorphic identification of Hecke–Maass and holomorphic discrete-series periods satisfying the exact Casimir three-term recurrences (whose uniform large-`K`-type decay is proved unconditionally in Target 1).
- Shifted-convolution bounds on `[t^{1/5}, t^3]` (Thorner; Deligne; Holowinsky–Soundararajan) and unfolded Poincaré/Kirillov/Laguerre strip estimates (whose underlying divergence unfolding, Kirillov stationary-phase bounds, Selberg smooth-pair sieve, and Laguerre moment bounds are proved unconditionally in Targets 2–5).
- Smooth radial cutoff families on geodesic balls in compactly supported normal coordinate charts (whose operator-norm sandwich and exponent balance are proved unconditionally in Target 6).

## Route notes

- In Target 1 (`CasimirRecurrence.lean`), Case 1 (`μ ≥ 1/4`) uses an explicit positive-definite quadratic Lyapunov energy `Q(I, W) = μ |I|² + |I/2 + W|²` whose one-step discrete contraction directly delivers the exact `(t / |k|)^{1/8}` decay (and `(ℓ / k)^{1/8}` in the holomorphic case) stated in Proposition 3.2 and Section 9.1.
- In Target 4 (`SelbergSieve.lean`), the Rankin truncation and error comparison in Lemma 6.1 use Legendre's factorial formula and an elementary telescoping product, keeping the entire Selberg smooth-pair upper sieve self-contained inside Mathlib.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
