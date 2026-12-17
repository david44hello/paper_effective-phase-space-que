-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions and Interfaces for Effective Phase-Space Arithmetic QUE

Definitions and structured interfaces for
*Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full Modular Phase Space*:

1. Explicit exponent ledger (`deltaZero`, `etaParam`, `queExp`, `ballExp`, derivative orders);
2. Section 3 and Section 9.1 exact Casimir three-term recurrences (`maassA`, `maassB`, `holoA`, `holoB`);
3. Section 4 Chevalley basis of `sl_2(ℝ)`, Weyl matrix `w`, and marginal-splitting primitives;
4. Section 5 Kirillov–Whittaker test functions `kirillovG`, phase `kirillovPhase`, and `L²` lift `kirillovGL2`;
5. Section 6 smooth-pair counting (`largestSmoothDivisor`, `smoothPairCount`, sieve parameters);
6. Section 9.2 generalized Laguerre polynomials `genLaguerre`, norms, and probability densities `laguerreDensity`;
7. Structured external-input interfaces `MaassPhaseSpaceInput` and `HoloDiscreteSeriesInput` for the
   end-to-end assembly of Theorems 1.1, 1.2, 1.4 and Corollary 1.3.
-/

@[expose] public section

namespace EffectiveQUE

open scoped BigOperators ComplexInnerProductSpace
open MeasureTheory

/-! ### 1. Explicit Exponent Ledger (Appendix A) -/

/-- Weak-subconvexity exponent `δ₀ = (432 · 10¹⁷)⁻¹` from Lemma 2.1. -/
noncomputable def deltaZero : ℝ := 1 / (432 * (10 : ℝ) ^ (17 : ℕ))

/-- Adjoint-value split threshold exponent `η = 10⁻²⁰` from Proposition 2.2. -/
noncomputable def etaParam : ℝ := (10 : ℝ) ^ (-20 : ℤ)

/-- Main logarithmic QUE saving exponent `c = 10⁻⁴¹` from Theorems 1.1, 1.2, and 1.4. -/
noncomputable def queExp : ℝ := (10 : ℝ) ^ (-41 : ℤ)

/-- Shrinking geodesic-ball exponent `b = c / (2J + 4) = 10⁻⁴¹ / 68` from Corollary 1.3 and Theorem 1.4. -/
noncomputable def ballExp : ℝ := queExp / 68

/-- Derivative order `M₀ = 30` in Theorem 1.1. -/
def maassDerivOrder : ℕ := 30

/-- Derivative order `J = M₀ + 2 = 32` in Theorems 1.2 and 1.4 and Corollary 1.3. -/
def wignerDerivOrder : ℕ := 32

/-! ### 2. Casimir Three-Term Recurrences (Section 3 and Section 9.1) -/

/-- Principal-series raising/lowering coefficient `a_k = √((k + 1/2)² + t²)`. -/
noncomputable def maassA (t : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2)

/-- Principal-series Casimir recurrence weight `b_k = a_k a_{k+d}`. -/
noncomputable def maassB (t : ℝ) (d k : ℤ) : ℝ :=
  maassA t k * maassA t (k + d)

/-- Principal-series Laplacian eigenvalue `λ = 1/4 + t²`. -/
noncomputable def maassLambda (t : ℝ) : ℝ :=
  1 / 4 + t ^ 2

/-- Principal-series Casimir second-difference defect `e_k = b_k + b_{k-1} - 2k(k+d) - 2λ`. -/
noncomputable def maassDefect (t : ℝ) (d k : ℤ) : ℝ :=
  maassB t d k + maassB t d (k - 1) - 2 * (k : ℝ) * ((k : ℝ) + (d : ℝ)) - 2 * maassLambda t

/-- Exact Casimir three-term recurrence for principal-series periods `I_k = ⟨ψ_k \bar{ψ_{k+d}}, σ⟩` (Lemma 3.1). -/
def SatisfiesMaassCasimirRec (t : ℝ) (d : ℤ) (μ : ℝ) (I : ℤ → ℂ) : Prop :=
  ∀ k : ℤ,
    (maassB t d k : ℂ) * I (k + 1) + (maassB t d (k - 1) : ℂ) * I (k - 1) =
      (((2 : ℝ) * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * maassLambda t - μ : ℝ) : ℂ) * I k

/-- Discrete-series raising/lowering coefficient `a_k = √((k + ℓ)(k - ℓ + 1))` for weight `2ℓ`. -/
noncomputable def holoA (ℓ : ℕ) (k : ℤ) : ℝ :=
  Real.sqrt (((k : ℝ) + (ℓ : ℝ)) * ((k : ℝ) - (ℓ : ℝ) + 1))

/-- Discrete-series Casimir recurrence weight `b_k = a_k a_{k+d}`. -/
noncomputable def holoB (ℓ : ℕ) (d k : ℤ) : ℝ :=
  holoA ℓ k * holoA ℓ (k + d)

/-- Discrete-series Casimir eigenvalue `λ = ℓ(1 - ℓ)`. -/
noncomputable def holoLambda (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * (1 - (ℓ : ℝ))

/-- Exact Casimir three-term recurrence for holomorphic discrete-series periods `I_k` (`k, k + d > ℓ`, Section 9.1). -/
def SatisfiesHoloCasimirRec (ℓ : ℕ) (d : ℤ) (μ : ℝ) (I : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, (ℓ : ℤ) < k → (ℓ : ℤ) < k + d →
    (holoB ℓ d k : ℂ) * I (k + 1) + (holoB ℓ d (k - 1) : ℂ) * I (k - 1) =
      (((2 : ℝ) * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * holoLambda ℓ - μ : ℝ) : ℂ) * I k

/-! ### 3. Unipotent-Frame Lie Algebra and Marginal Splitting (Section 4) -/

/-- Chevalley raising nilpotent element `E = [[0, 1], [0, 0]] ∈ sl_2(ℝ)`. -/
def chevalleyE : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Chevalley lowering nilpotent element `F_- = [[0, 0], [1, 0]] ∈ sl_2(ℝ)`. -/
def chevalleyFMinus : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Chevalley Cartan element `H = [[1, 0], [0, -1]] ∈ sl_2(ℝ)`. -/
def chevalleyH : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Weyl element `w = [[0, -1], [1, 0]] ∈ SL_2(ℤ)`. -/
def weylW : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Upper unipotent matrix `n(x) = [[1, x], [0, 1]] ∈ SL_2(ℝ)`. -/
def unipotentN (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, x; 0, 1]

/-- First marginal `m₁(y, θ) = ∫_{-R}^R q(u, y, θ) du` (Section 4 Step 1). -/
noncomputable def marginalM1 (q : ℝ → ℝ → ℝ → ℝ) (R y θ : ℝ) : ℝ :=
  ∫ u in (-R)..R, q u y θ

/-- First divergence potential `A₁(x, y, θ) = ∫_{-R}^x (q(u, y, θ) - η₁(u) m₁(y, θ)) du`. -/
noncomputable def marginalA1 (q : ℝ → ℝ → ℝ → ℝ) (η₁ : ℝ → ℝ) (R x y θ : ℝ) : ℝ :=
  ∫ u in (-R)..x, (q u y θ - η₁ u * marginalM1 q R y θ)

/-- Second marginal `m₂(θ) = ∫_{c₁}^{c₂} m₁(v, θ) dv`. -/
noncomputable def marginalM2 (q : ℝ → ℝ → ℝ → ℝ) (R c₁ c₂ θ : ℝ) : ℝ :=
  ∫ v in c₁..c₂, marginalM1 q R v θ

/-- Second divergence potential `A₂(x, y, θ) = η₁(x) ∫_{c₁}^y (m₁(v, θ) - η₂(v) m₂(θ)) dv`. -/
noncomputable def marginalA2 (q : ℝ → ℝ → ℝ → ℝ) (η₁ η₂ : ℝ → ℝ) (R c₁ c₂ x y θ : ℝ) : ℝ :=
  η₁ x * ∫ v in c₁..y, (marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ)

/-- Periodic angular primitive `M₂(θ) = ∫_0^θ m₂(ϑ) dϑ`. -/
noncomputable def marginalM2Prim (q : ℝ → ℝ → ℝ → ℝ) (R c₁ c₂ θ : ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..θ, marginalM2 q R c₁ c₂ ϑ

/-- Third divergence potential `A₃(x, y, θ) = η₁(x) η₂(y) M₂(θ)`. -/
noncomputable def marginalA3 (q : ℝ → ℝ → ℝ → ℝ) (η₁ η₂ : ℝ → ℝ) (R c₁ c₂ x y θ : ℝ) : ℝ :=
  η₁ x * η₂ y * marginalM2Prim q R c₁ c₂ θ

/-! ### 4. Kirillov–Whittaker Model Functions (Section 5) -/

/-- Kirillov test function `g_k(x) = (1 + x²)^{-1/2 - it} ((x - i)/(x + i))^k` (Lemma 5.1). -/
noncomputable def kirillovG (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) *
    Complex.exp (-((t * Real.log (1 + x ^ 2) : ℝ) : ℂ) * Complex.I) *
    (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) ^ k

/-- Oscillatory phase `Φ_v(x) = 2k arctan(x) - t log(1 + x²) - 2π v x` (Lemma 5.2). -/
noncomputable def kirillovPhase (t : ℝ) (k : ℤ) (v x : ℝ) : ℝ :=
  2 * (k : ℝ) * Real.arctan x - t * Real.log (1 + x ^ 2) - 2 * Real.pi * v * x

/-- Pointwise modulus identity `‖kirillovG t k x‖ = (√(1 + x²))⁻¹`. -/
theorem norm_kirillovG (t : ℝ) (k : ℤ) (x : ℝ) :
    ‖kirillovG t k x‖ = (Real.sqrt (1 + x ^ 2))⁻¹ := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have hexp : ‖Complex.exp (-((t * Real.log (1 + x ^ 2) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    have hre : (-((t * Real.log (1 + x ^ 2) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hrat : ‖((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)‖ = 1 := by
    rw [norm_div]
    have h1 : ‖(x : ℂ) - Complex.I‖ ^ 2 = x ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖(x : ℂ) + Complex.I‖ ^ 2 = x ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hne : ‖(x : ℂ) + Complex.I‖ ≠ 0 := by
      intro hz
      have : x ^ 2 + 1 = 0 := by rw [← h2, hz]; norm_num
      linarith [sq_nonneg x]
    have heq : ‖(x : ℂ) - Complex.I‖ = ‖(x : ℂ) + Complex.I‖ := by
      nlinarith [norm_nonneg ((x : ℂ) - Complex.I), norm_nonneg ((x : ℂ) + Complex.I)]
    rw [heq, div_self hne]
  simp only [kirillovG, norm_mul, norm_zpow, hexp, hrat, one_zpow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr hsq)]

/-- Continuity of `kirillovG t k`. -/
theorem continuous_kirillovG (t : ℝ) (k : ℤ) : Continuous (kirillovG t k) := by
  unfold kirillovG
  have hpos : ∀ x : ℝ, (1 : ℝ) + x ^ 2 ≠ 0 := fun x => ne_of_gt (by positivity)
  have hne : ∀ x : ℝ, ((x : ℂ) + Complex.I) ≠ 0 := by
    intro x hx
    have him := congr_arg Complex.im hx
    simp at him
  have hne_rat : ∀ x : ℝ, ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) ≠ 0 := by
    intro x
    apply div_ne_zero _ (hne x)
    intro hx
    have him := congr_arg Complex.im hx
    simp at him
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · exact Complex.continuous_ofReal.comp
      (continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
        (fun x => ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
  · exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.add (continuous_pow 2)).log hpos))).neg.mul
        continuous_const)
  · exact Continuous.zpow₀
      ((Complex.continuous_ofReal.sub continuous_const).div
        (Complex.continuous_ofReal.add continuous_const) hne)
      k (fun x => Or.inl (hne_rat x))

/-- Square-integrability `kirillovG t k ∈ L²(ℝ)` for all `t : ℝ` and `k : ℤ`. -/
theorem kirillovG_memLp (t : ℝ) (k : ℤ) :
    MemLp (kirillovG t k) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_kirillovG t k).aestronglyMeasurable]
  have hfun : (fun x : ℝ => ‖kirillovG t k x‖ ^ 2) = (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
    funext x
    rw [norm_kirillovG, inv_pow, Real.sq_sqrt (by positivity)]
  rw [hfun]
  exact integrable_inv_one_add_sq

/-- Canonical `L²(ℝ)` element representing `kirillovG t k`. -/
noncomputable def kirillovGL2 (t : ℝ) (k : ℤ) : Lp (α := ℝ) ℂ 2 :=
  (kirillovG_memLp t k).toLp (kirillovG t k)

/-! ### 5. Elementary Smooth-Pair Selberg Sieve (Section 6) -/

/-- A positive natural number `m` is `z`-smooth if every prime factor `p ∣ m` satisfies `p ≤ z`. -/
def IsSmooth (z : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, (p : ℝ) ≤ z

/-- Largest `z`-smooth divisor `a(m)` of a natural number `m`. -/
noncomputable def largestSmoothDivisor (z : ℝ) (m : ℕ) : ℕ :=
  letI := Classical.decPred (fun p : ℕ => (p : ℝ) ≤ z)
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (m.factorization p)

/-- Smooth-pair count `C_z(a, c) = #{N < n ≤ 2N : n + h > 0, a(n) = a, a(n + h) = c}` (Lemma 6.1). -/
noncomputable def smoothPairCount (N : ℕ) (h : ℤ) (z : ℝ) (a c : ℕ) : ℕ :=
  letI := Classical.decPred (fun n : ℕ =>
    0 < (n : ℤ) + h ∧ largestSmoothDivisor z n = a ∧
      largestSmoothDivisor z ((n : ℤ) + h).toNat = c)
  ((Finset.Ioc N (2 * N)).filter (fun n : ℕ =>
    0 < (n : ℤ) + h ∧ largestSmoothDivisor z n = a ∧
      largestSmoothDivisor z ((n : ℤ) + h).toNat = c)).card

/-- Sieve parameter `J_N = log log N` (Section 6). -/
noncomputable def sieveJ (N : ℕ) : ℝ := Real.log (Real.log (N : ℝ))

/-- Sieve parameter `R_N = 128 J_N / log J_N` (Section 6). -/
noncomputable def sieveR (N : ℕ) : ℝ := 128 * sieveJ N / Real.log (sieveJ N)

/-- Smoothness cutoff `z = N^{1 / R_N}` (Section 6). -/
noncomputable def sieveZ (N : ℕ) : ℝ := (N : ℝ) ^ (1 / sieveR N)

/-- Convex shifted-convolution exponent function `G(x) = x - (4/3) x^{3/4} + 1/3` (Proposition 6.2). -/
noncomputable def sieveG (x : ℝ) : ℝ := x - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4) + 1 / 3

/-! ### 6. Generalized Laguerre Polynomials and Densities (Section 9.2 and Appendix A) -/

/-- Degree-`j` generalized Laguerre polynomial `L_j^α(x) = ∑_{i=0}^j C(j+α, j-i) (-x)^i / i!`. -/
noncomputable def genLaguerre (α j : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (Nat.choose (j + α) (j - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ)

/-- Squared `L²(x^α e^{-x} dx)` norm `h_j^α = (j + α)! / j!`. -/
noncomputable def laguerreNorm (α j : ℕ) : ℝ :=
  (Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ)

/-- Generalized Laguerre probability density `dν_j/dx = x^α e^{-x} (L_j^α(x))² / h_j^α` on `(0, ∞)`. -/
noncomputable def laguerreDensity (α j : ℕ) (x : ℝ) : ℝ :=
  x ^ α * Real.exp (-x) * (genLaguerre α j x) ^ 2 / laguerreNorm α j

/-! ### 7. Structured End-to-End Assembly Interfaces (Sections 1, 2, 7, 8, 9) -/

/-- Uniform structural constants depending only on the compact support `K₀ ⊂ X` and external
    universal constants (independent of the spectral parameter `t ≥ 3`, adjoint value `L`, and
    representation `π`) for the Hecke–Maass phase-space QUE assembly (Theorems 1.1, 1.2,
    Corollary 1.3). -/
structure MaassPhaseSpaceFamily where
  /-- Space of compactly supported smooth observables supported in `K₀ ⊂ X`. -/
  Obs : Type
  /-- Smooth `C^r(K₀)` seminorms. -/
  normC : ℕ → Obs → ℝ
  normC_nonneg : ∀ r F, 0 ≤ normC r F
  normC_mono : ∀ {r₁ r₂} F, r₁ ≤ r₂ → normC r₁ F ≤ normC r₂ F
  /-- Haar integral `m(F)`. -/
  mF : Obs → ℂ
  mF_bound : ∀ F, ‖mF F‖ ≤ normC 0 F
  /-- Compact set of geodesic-ball centers `K₀ ⊂ X`, injectivity radius `r₀ ≤ 1/4`, and ball volumes. -/
  Center : Type
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ 1 / 4
  mBall : Center → ℝ → ℝ
  c_vol : ℝ
  hc_vol : 0 < c_vol
  mBall_lower : ∀ x r, 0 < r → r ≤ r₀ → c_vol * r ^ 3 ≤ mBall x r
  /-- Uniform constants for Hoffstein–Lockhart, trivial mode decay, spectral Parseval,
      Casimir periods, shifted-convolution sieve, unfolding, anchor telescoping, and cutoffs. -/
  C_HL : ℝ
  hC_HL : 0 < C_HL
  C_triv : ℝ
  hC_triv : 0 < C_triv
  C_spec : ℝ
  hC_spec : 0 < C_spec
  C_I : ℝ
  hC_I : 0 < C_I
  C_parseval : ℝ
  hC_parseval : 0 < C_parseval
  T₀ : ℝ
  hT₀ : 3 ≤ T₀
  C_Z : ℝ
  hC_Z : 0 < C_Z
  C_unf : ℝ
  hC_unf : 0 < C_unf
  C_anc : ℝ
  hC_anc : 0 < C_anc
  C_cut : ℝ
  hC_cut : 0 < C_cut

/-- An individual level-one Hecke–Maass cuspidal representation `π` of spectral parameter `t ≥ 3`
    and adjoint value `L = L(1, ad φ) > 0` inside a uniform family `fam : MaassPhaseSpaceFamily`.

    Every external analytic input enters transparently as a named field:
    - Hoffstein–Lockhart / Goldfeld–Hoffstein–Lieman lower bound on `L`;
    - Nelson's triple-product bound paired with Soundararajan–Thorner weak subconvexity and
      weighted spectral Parseval decomposition (Section 2, Regime 1);
    - Spectral Parseval expansion into eigenfunctions satisfying `SatisfiesMaassCasimirRec`
      (Section 3, Regime 2, bounded via Target 1);
    - Unfolded Poincaré lifting, Kirillov shifted sums, shifted-convolution bound on `[t^{1/5}, t^3]`,
      and dyadic anchor telescoping (Sections 4–7, Regime 3, optimized via Target 4);
    - Smooth radial cutoff sandwich around geodesic balls `B(x, r)` (Section 8.2, Corollary 1.3). -/
structure MaassRepData (fam : MaassPhaseSpaceFamily) where
  /-- Representation Hilbert space `π ⊂ L²(X, m)`. -/
  H : Type
  [instNormed : NormedAddCommGroup H]
  [instInner : InnerProductSpace ℂ H]
  [instComplete : CompleteSpace H]
  /-- Real-phased orthonormal `K`-type basis `{ψ_k}_{k ∈ ℤ}` of `π`. -/
  ψ : HilbertBasis ℤ ℂ H
  /-- Canonical unit-modulus rephasing `c_k` (`c_0 = 1`, `|c_k| = 1`, `ψ_k = c_k φ_k`). -/
  phase : ℤ → ℂ
  phase_zero : phase 0 = 1
  phase_norm : ∀ k : ℤ, ‖phase k‖ = 1
  /-- Spectral parameter `t ≥ 3` and adjoint value `L = L(1, ad φ) > 0`. -/
  t : ℝ
  ht : 3 ≤ t
  L : ℝ
  hL_pos : 0 < L
  hL_lower : L⁻¹ ≤ fam.C_HL * Real.log t
  /-- Matrix coefficients `⟨F_d ψ_k, ψ_{k+d}⟩`. -/
  coeff : fam.Obs → ℤ → ℤ → ℂ
  /-- Centered mode shift operators `T_d(F) = P_π (M_{F_d} - δ_{d,0} m(F)) P_π`. -/
  modeOp : fam.Obs → ℤ → (H →L[ℂ] H)
  modeOp_basis : ∀ F d k,
    modeOp F d (ψ k) = (coeff F d k - if d = 0 then fam.mF F else 0) • ψ (k + d)
  /-- Full centered compression `P_π M_F P_π - m(F) P_π = ∑_{d ∈ ℤ} T_d(F)`. -/
  fullOp : fam.Obs → (H →L[ℂ] H)
  fullOp_hasSum : ∀ F, HasSum (modeOp F) (fullOp F)
  /-- Modewise trivial bound covering bounded initial `t ≥ 3`. -/
  coeff_trivial : ∀ F d k,
    ‖coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
      fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 2 F
  /-- Regime 1 spectral bound (Section 2: Nelson + Soundararajan–Thorner + Parseval). -/
  regime1_spectral : ∀ F d k,
    ‖coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
      fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F * L⁻¹ * (Real.log t) ^ (-deltaZero)
  /-- Regime 2 spectral test expansion into Casimir-recurrence eigenfunctions (Section 3),
      unified over discrete cusp spectra and continuous Eisenstein spectrum via `specMeas`. -/
  SpecIdx : Type
  [instSpecMeas : MeasurableSpace SpecIdx]
  specMeas : Measure SpecIdx
  specMu : SpecIdx → ℝ
  specMu_range : ∀ σ, 1 / 4 ≤ specMu σ ∨ specMu σ ≤ -30
  specI : ℤ → SpecIdx → ℤ → ℂ
  specI_rec : ∀ d σ, SatisfiesMaassCasimirRec t d (specMu σ) (specI d σ)
  specI_bound : ∀ d σ k,
    ‖specI d σ k‖ ≤ fam.C_I * (2 + |specMu σ| + |(d : ℝ)|) ^ 2 * Real.log t
  specWeight : fam.Obs → ℤ → SpecIdx → ℝ
  specWeight_nonneg : ∀ F d σ, 0 ≤ specWeight F d σ
  specWeight_bound : ∀ F d,
    (∫⁻ σ, ENNReal.ofReal (specWeight F d σ * (2 + |specMu σ| + |(d : ℝ)|) ^ 5) ∂specMeas) ≤
      ENNReal.ofReal (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F)
  regime2_parseval : ∀ F d k,
    ENNReal.ofReal ‖coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
      ∫⁻ σ, ENNReal.ofReal (specWeight F d σ * ‖specI d σ k‖) ∂specMeas
  /-- Regime 3 maximal shifted-convolution sum `Z` and anchor `α_k` (Sections 4–7). -/
  Z : ℝ
  hZ_nonneg : 0 ≤ Z
  shifted_conv_bound :
    fam.T₀ ≤ t → ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 3 →
      Z ≤ fam.C_Z * (L ^ κ * (Real.log t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
        (Real.log t) ^ (-2 : ℤ))
  α : ℤ → ℝ
  unfolded_small_k :
    fam.T₀ ≤ t → ∀ (F : fam.Obs) (d k : ℤ), |(k : ℝ)| ≤ t ^ 2 →
      ‖coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
        fam.C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F * (Z + (Real.log t) ^ (-2 : ℤ)) +
          (if d = 0 then ‖fam.mF F‖ * |1 - α k| else 0)
  anchor_telescoping :
    fam.T₀ ≤ t → ∀ k : ℤ, |(k : ℝ)| ≤ t ^ 2 →
      |1 - α k| ≤ fam.C_anc * (Real.log t) ^ (etaParam ^ 2 / 80) * (Z + (Real.log t) ^ (-(1 : ℝ) / 2))
  /-- Self-adjoint centered ball compression `P_π M_{1_B} P_π - m(B) P_π` and radial cutoffs (Section 8.2). -/
  ballOp : fam.Center → ℝ → (H →L[ℂ] H)
  ballOp_selfAdjoint : ∀ x r, IsSelfAdjoint (ballOp x r)
  radial_cutoff : ∀ (x : fam.Center) (r ε : ℝ), 0 < r → r ≤ fam.r₀ → 0 < ε → ε ≤ 1 / 4 →
    ∃ F_minus F_plus : fam.Obs,
      IsSelfAdjoint (fullOp F_minus) ∧
      IsSelfAdjoint (fullOp F_plus) ∧
      (∀ u : H,
        (⟪(fullOp F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ H) u, u⟫).re ≤
          (⟪(ballOp x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re ∧
        (⟪(ballOp x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re ≤
          (⟪(fullOp F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ H) u, u⟫).re) ∧
      (fam.mF F_minus).im = 0 ∧
      (fam.mF F_plus).im = 0 ∧
      (fam.mF F_minus).re ≤ fam.mBall x r ∧
      fam.mBall x r ≤ (fam.mF F_plus).re ∧
      (fam.mF F_plus).re - (fam.mF F_minus).re ≤ fam.C_cut * ε * r ^ 3 ∧
      fam.normC 32 F_minus ≤ fam.C_cut * (ε * r) ^ (-32 : ℤ) ∧
      fam.normC 32 F_plus ≤ fam.C_cut * (ε * r) ^ (-32 : ℤ)

attribute [instance] MaassRepData.instNormed
attribute [instance] MaassRepData.instInner
attribute [instance] MaassRepData.instComplete
attribute [instance] MaassRepData.instSpecMeas

/-- Uniform structural constants depending only on the compact support `K₀ ⊂ X` and external
    universal constants (independent of the weight `2ℓ ≥ 12`, adjoint value `L`, and form `f`)
    for the holomorphic and antiholomorphic discrete-series QUE assembly (Theorem 1.4). -/
structure HoloDiscreteSeriesFamily where
  /-- Space of compactly supported smooth observables supported in `K₀ ⊂ X`. -/
  Obs : Type
  normC : ℕ → Obs → ℝ
  normC_nonneg : ∀ r F, 0 ≤ normC r F
  normC_mono : ∀ {r₁ r₂} F, r₁ ≤ r₂ → normC r₁ F ≤ normC r₂ F
  mF : Obs → ℂ
  mF_bound : ∀ F, ‖mF F‖ ≤ normC 0 F
  /-- Pointwise complex conjugation `F ↦ \bar{F}` on smooth observables. -/
  conjObs : Obs → Obs
  normC_conjObs : ∀ r F, normC r (conjObs F) ≤ normC r F
  mF_conjObs : ∀ F, mF (conjObs F) = star (mF F)
  /-- Compact set of geodesic-ball centers `K₀ ⊂ X`, injectivity radius `r₀ ≤ 1/4`, and ball volumes. -/
  Center : Type
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ 1 / 4
  mBall : Center → ℝ → ℝ
  c_vol : ℝ
  hc_vol : 0 < c_vol
  mBall_lower : ∀ x r, 0 < r → r ≤ r₀ → c_vol * r ^ 3 ≤ mBall x r
  /-- Uniform external constants across all level-one holomorphic cusp forms of weight `2ℓ ≥ 12`. -/
  C_HS : ℝ
  hC_HS : 0 < C_HS
  C_cross : ℝ
  hC_cross : 0 < C_cross
  C_triv : ℝ
  hC_triv : 0 < C_triv
  C_spec : ℝ
  hC_spec : 0 < C_spec
  C_I : ℝ
  hC_I : 0 < C_I
  C_parseval : ℝ
  hC_parseval : 0 < C_parseval
  L₀ : ℕ
  hL₀ : 6 ≤ L₀
  C_holo_small : ℝ
  hC_holo_small : 0 < C_holo_small
  C_cut : ℝ
  hC_cut : 0 < C_cut

/-- An individual level-one holomorphic Hecke cusp form `f` of even weight `2ℓ` (`ℓ ≥ 6`)
    generating `π_ℓ^+`, `π_ℓ^-`, and `π_ℓ^+ ⊕ π_ℓ^-` inside a uniform family `fam`. -/
structure HoloRepData (fam : HoloDiscreteSeriesFamily) where
  H_plus : Type
  [instNormedPlus : NormedAddCommGroup H_plus]
  [instInnerPlus : InnerProductSpace ℂ H_plus]
  [instCompletePlus : CompleteSpace H_plus]
  H_minus : Type
  [instNormedMinus : NormedAddCommGroup H_minus]
  [instInnerMinus : InnerProductSpace ℂ H_minus]
  [instCompleteMinus : CompleteSpace H_minus]
  /-- Orthonormal weight-`2k` basis of `π_ℓ^+` (`k = ℓ + j`, `j ∈ ℕ`). -/
  ψPlus : HilbertBasis ℕ ℂ H_plus
  /-- Orthonormal weight-`2k` basis of `π_ℓ^-` (`k = -(ℓ + j)`, `j ∈ ℕ`). -/
  ψMinus : HilbertBasis ℕ ℂ H_minus
  /-- Weight parameter `ℓ ≥ 6` and adjoint value `L = L(1, ad f) > 0`. -/
  ℓ : ℕ
  hℓ : 6 ≤ ℓ
  L : ℝ
  hL_pos : 0 < L
  hL_lower : L⁻¹ ≤ fam.C_HS * Real.log (ℓ : ℝ) * (Real.log (Real.log (ℓ : ℝ))) ^ 3
  /-- Matrix coefficients in `π_ℓ^+` and `π_ℓ^-`. -/
  coeffPlus : fam.Obs → ℤ → ℕ → ℂ
  coeffMinus : fam.Obs → ℤ → ℕ → ℂ
  /-- Centered mode operators on `π_ℓ^+` and `π_ℓ^-`. -/
  modeOpPlus : fam.Obs → ℤ → (H_plus →L[ℂ] H_plus)
  modeOpPlus_basis : ∀ F d j,
    modeOpPlus F d (ψPlus j) =
      if (0 : ℤ) ≤ (j : ℤ) + d then
        (coeffPlus F d j - if d = 0 then fam.mF F else 0) • ψPlus ((j : ℤ) + d).toNat
      else 0
  modeOpMinus : fam.Obs → ℤ → (H_minus →L[ℂ] H_minus)
  modeOpMinus_basis : ∀ F d j,
    modeOpMinus F d (ψMinus j) =
      if (0 : ℤ) ≤ (j : ℤ) - d then
        (coeffMinus F d j - if d = 0 then fam.mF F else 0) • ψMinus ((j : ℤ) - d).toNat
      else 0
  /-- Centered full compressions and cross-sign blocks. -/
  fullOpPlus : fam.Obs → (H_plus →L[ℂ] H_plus)
  fullOpPlus_hasSum : ∀ F, HasSum (modeOpPlus F) (fullOpPlus F)
  fullOpMinus : fam.Obs → (H_minus →L[ℂ] H_minus)
  fullOpMinus_hasSum : ∀ F, HasSum (modeOpMinus F) (fullOpMinus F)
  crossPM : fam.Obs → (H_plus →L[ℂ] H_minus)
  crossMP : fam.Obs → (H_minus →L[ℂ] H_plus)
  crossModePM : fam.Obs → ℤ → (H_plus →L[ℂ] H_minus)
  crossModeMP : fam.Obs → ℤ → (H_minus →L[ℂ] H_plus)
  crossPM_hasSum : ∀ F, HasSum (crossModePM F) (crossPM F)
  crossMP_hasSum : ∀ F, HasSum (crossModeMP F) (crossMP F)
  crossModePM_vanish : ∀ (F : fam.Obs) (d : ℤ), |(d : ℝ)| < 2 * (ℓ : ℝ) → crossModePM F d = 0
  crossModeMP_vanish : ∀ (F : fam.Obs) (d : ℤ), |(d : ℝ)| < 2 * (ℓ : ℝ) → crossModeMP F d = 0
  crossModePM_bound : ∀ (F : fam.Obs) (d : ℤ),
    ‖crossModePM F d‖ ≤ fam.C_cross * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 2 F
  crossModeMP_bound : ∀ (F : fam.Obs) (d : ℤ),
    ‖crossModeMP F d‖ ≤ fam.C_cross * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 2 F
  /-- Conjugation symmetry between `π_ℓ^+` and `π_ℓ^-` (`F ↦ \bar{F}`, `d ↦ -d`). -/
  coeff_conj_symm : ∀ F d j,
    ‖coeffMinus F d j - if d = 0 then fam.mF F else 0‖ ≤
      ‖coeffPlus (fam.conjObs F) (-d) j - if -d = 0 then fam.mF (fam.conjObs F) else 0‖
  /-- Trivial modewise bound covering bounded initial `ℓ ≥ 6`. -/
  coeffPlus_trivial : ∀ F d j,
    ‖coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
      fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 2 F
  /-- Regime 1 spectral bound for `π_ℓ^+` (Section 9.1). -/
  regime1_spectral : ∀ F d j,
    ‖coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
      fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F * L⁻¹ *
        (Real.log (ℓ : ℝ)) ^ (-(2 * etaParam))
  /-- Regime 2 spectral Parseval expansion into holomorphic Casimir-recurrence eigenfunctions,
      unified over discrete cusp spectra and continuous Eisenstein spectrum via `specMeas`. -/
  SpecIdx : Type
  [instSpecMeas : MeasurableSpace SpecIdx]
  specMeas : Measure SpecIdx
  specMu : SpecIdx → ℝ
  specMu_range : ∀ σ, 1 / 4 ≤ specMu σ ∨ specMu σ ≤ -30
  specI : ℤ → SpecIdx → ℤ → ℂ
  specI_rec : ∀ d σ, SatisfiesHoloCasimirRec ℓ d (specMu σ) (specI d σ)
  specI_bound : ∀ d σ k, (ℓ : ℤ) ≤ k → (ℓ : ℤ) ≤ k + d →
    ‖specI d σ k‖ ≤
      fam.C_I * (2 + |specMu σ| + |(d : ℝ)|) ^ 2 * Real.log (ℓ : ℝ) *
        (Real.log (Real.log (ℓ : ℝ))) ^ 3
  specWeight : fam.Obs → ℤ → SpecIdx → ℝ
  specWeight_nonneg : ∀ F d σ, 0 ≤ specWeight F d σ
  specWeight_bound : ∀ F d,
    (∫⁻ σ, ENNReal.ofReal (specWeight F d σ * (2 + |specMu σ| + |(d : ℝ)|) ^ 5) ∂specMeas) ≤
      ENNReal.ofReal (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F)
  regime2_parseval : ∀ (F : fam.Obs) (d : ℤ) (j : ℕ), (0 : ℤ) ≤ (j : ℤ) + d →
    ENNReal.ofReal ‖coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
      ∫⁻ σ, ENNReal.ofReal (specWeight F d σ * ‖specI d σ ((ℓ : ℤ) + (j : ℤ))‖) ∂specMeas
  /-- Regime 3 discrete-series shifted-convolution + Laguerre unfolding bound (Sections 9.2–9.4). -/
  regime3_small_L :
    fam.L₀ ≤ ℓ → L < (Real.log (ℓ : ℝ)) ^ (-etaParam) → ∀ (F : fam.Obs) (d : ℤ) (j : ℕ),
      ((ℓ + j : ℕ) : ℝ) ≤ ((ℓ : ℝ) ^ 2) → (0 : ℤ) ≤ (j : ℤ) + d →
      ‖coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
        fam.C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F *
          (L ^ (etaParam / 2) * (Real.log (ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
            (Real.log (ℓ : ℝ)) ^ (-(1 : ℝ) / 3))
  /-- Self-adjoint ball compressions on `π_ℓ^+`, `π_ℓ^-`, and `π_ℓ^+ ⊕ π_ℓ^-` + radial cutoffs. -/
  ballOpPlus : fam.Center → ℝ → (H_plus →L[ℂ] H_plus)
  ballOpMinus : fam.Center → ℝ → (H_minus →L[ℂ] H_minus)
  ballOpSum : fam.Center → ℝ → (WithLp 2 (H_plus × H_minus) →L[ℂ] WithLp 2 (H_plus × H_minus))
  ballOpPlus_selfAdjoint : ∀ x r, IsSelfAdjoint (ballOpPlus x r)
  ballOpMinus_selfAdjoint : ∀ x r, IsSelfAdjoint (ballOpMinus x r)
  ballOpSum_selfAdjoint : ∀ x r, IsSelfAdjoint (ballOpSum x r)
  radial_cutoff : ∀ (x : fam.Center) (r ε : ℝ), 0 < r → r ≤ fam.r₀ → 0 < ε → ε ≤ 1 / 4 →
    ∃ F_minus F_plus : fam.Obs,
      IsSelfAdjoint (fullOpPlus F_minus) ∧ IsSelfAdjoint (fullOpPlus F_plus) ∧
      IsSelfAdjoint (fullOpMinus F_minus) ∧ IsSelfAdjoint (fullOpMinus F_plus) ∧
      crossMP F_minus = ContinuousLinearMap.adjoint (crossPM F_minus) ∧
      crossMP F_plus = ContinuousLinearMap.adjoint (crossPM F_plus) ∧
      (∀ u : H_plus,
        (⟪(fullOpPlus F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ H_plus) u, u⟫).re ≤
          (⟪(ballOpPlus x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H_plus) u, u⟫).re ∧
        (⟪(ballOpPlus x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H_plus) u, u⟫).re ≤
          (⟪(fullOpPlus F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ H_plus) u, u⟫).re) ∧
      (∀ u : H_minus,
        (⟪(fullOpMinus F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ H_minus) u, u⟫).re ≤
          (⟪(ballOpMinus x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H_minus) u, u⟫).re ∧
        (⟪(ballOpMinus x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H_minus) u, u⟫).re ≤
          (⟪(fullOpMinus F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ H_minus) u, u⟫).re) ∧
      (∀ (opSum : fam.Obs → (WithLp 2 (H_plus × H_minus) →L[ℂ] WithLp 2 (H_plus × H_minus))),
        (∀ F v,
          (opSum F v).ofLp.1 = fullOpPlus F v.ofLp.1 + crossMP F v.ofLp.2 ∧
          (opSum F v).ofLp.2 = crossPM F v.ofLp.1 + fullOpMinus F v.ofLp.2) →
        IsSelfAdjoint (opSum F_minus) → IsSelfAdjoint (opSum F_plus) →
        ∀ u : WithLp 2 (H_plus × H_minus),
          (⟪(opSum F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ (WithLp 2 (H_plus × H_minus))) u, u⟫).re ≤
            (⟪(ballOpSum x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (WithLp 2 (H_plus × H_minus))) u, u⟫).re ∧
          (⟪(ballOpSum x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (WithLp 2 (H_plus × H_minus))) u, u⟫).re ≤
            (⟪(opSum F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ (WithLp 2 (H_plus × H_minus))) u, u⟫).re) ∧
      (fam.mF F_minus).im = 0 ∧
      (fam.mF F_plus).im = 0 ∧
      (fam.mF F_minus).re ≤ fam.mBall x r ∧
      fam.mBall x r ≤ (fam.mF F_plus).re ∧
      (fam.mF F_plus).re - (fam.mF F_minus).re ≤ fam.C_cut * ε * r ^ 3 ∧
      fam.normC 32 F_minus ≤ fam.C_cut * (ε * r) ^ (-32 : ℤ) ∧
      fam.normC 32 F_plus ≤ fam.C_cut * (ε * r) ^ (-32 : ℤ)

attribute [instance] HoloRepData.instNormedPlus
attribute [instance] HoloRepData.instInnerPlus
attribute [instance] HoloRepData.instCompletePlus
attribute [instance] HoloRepData.instNormedMinus
attribute [instance] HoloRepData.instInnerMinus
attribute [instance] HoloRepData.instCompleteMinus
attribute [instance] HoloRepData.instSpecMeas

/-- Canonical block operator `P_{π_ℓ^+ ⊕ π_ℓ^-} (M_F - m(F)) P_{π_ℓ^+ ⊕ π_ℓ^-}` built from
    diagonal compressions and cross-sign blocks on `WithLp 2 (H_plus × H_minus)`. -/
noncomputable def HoloRepData.fullOpSum {fam : HoloDiscreteSeriesFamily}
    (rep : HoloRepData fam) (F : fam.Obs) :
    WithLp 2 (rep.H_plus × rep.H_minus) →L[ℂ] WithLp 2 (rep.H_plus × rep.H_minus) :=
  let p1 : WithLp 2 (rep.H_plus × rep.H_minus) →L[ℂ] rep.H_plus :=
    (ContinuousLinearMap.fst ℂ rep.H_plus rep.H_minus).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ rep.H_plus rep.H_minus).toContinuousLinearMap
  let p2 : WithLp 2 (rep.H_plus × rep.H_minus) →L[ℂ] rep.H_minus :=
    (ContinuousLinearMap.snd ℂ rep.H_plus rep.H_minus).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ rep.H_plus rep.H_minus).toContinuousLinearMap
  let i1 : rep.H_plus →L[ℂ] WithLp 2 (rep.H_plus × rep.H_minus) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ rep.H_plus rep.H_minus).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ rep.H_plus rep.H_minus)
  let i2 : rep.H_minus →L[ℂ] WithLp 2 (rep.H_plus × rep.H_minus) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ rep.H_plus rep.H_minus).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ rep.H_plus rep.H_minus)
  i1.comp ((rep.fullOpPlus F).comp p1 + (rep.crossMP F).comp p2) +
    i2.comp ((rep.crossPM F).comp p1 + (rep.fullOpMinus F).comp p2)

end EffectiveQUE
