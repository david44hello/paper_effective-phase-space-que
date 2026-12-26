-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.KirillovWhittaker
public import EffectiveQUE.KirillovHigh
public import EffectiveQUE.MaassSieveEngine
import EffectiveQUE.KirillovPhase
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 5 & 7: Kirillov–Whittaker Bridge, Unfolded Shifted-Sum Estimate, and Cusp Escape

Wires `kirillovHat` / `kirillovJ` (`RealDefs.lean`) directly to `target3_kirillov_whittaker_strip_bounds`
(`KirillovWhittaker.lean` / `KirillovHigh.lean`) and `MaassSieveEngine.lemma_7_1_euler_bound`:

1. `kirillovHat_ae_eq_fourier`: proves `kirillovHat t k =ᵐ[volume] 𝓕(kirillovGL2 t k)`.
2. **Lemma 5.1(3) (`kirillovJ_plancherel`)**: exact `k`-independent Plancherel identity
   `∫ v : ℝ, ‖kirillovJ t k v‖ ^ 2 / |v| = Real.pi`.
3. **Lemma 5.2(1)–(2) (`kirillovJ_high_freq`, `kirillovJ_low_freq`)**: high- and low-frequency
   strip bounds on `kirillovJ t k` in measure `dv / |v|`.
4. **Lemma 5.1(1) (`kirillovJ_shift`)**: raising and lowering differential identities
   `(v ∂_v - 2π v + k) J_k(v) = (s + k) J_{k+1}(v)` and `(v ∂_v + 2π v - k) J_k(v) = (s - k) J_{k-1}(v)`.
5. **Proposition 5.3 core (`maass_unfolded_shifted_sum_bound`, eq. (B.20))**: 3-range dyadic
   shifted-sum estimate over `n ∈ ℤ \ {0, -h}` uniformly for `|k| ≤ t²` and
   `Y ∈ [(log t)^{-3/2}, (log t)^{3/2}]`.
6. **Lemma 7.1 core (`maass_cusp_escape_sum_bound`, eq. (C.5))**: uniform cusp escape bound
   with exact `L`-cancellation via `MaassSieveEngine.lemma_7_1_euler_bound`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealKirillovBridge

open scoped BigOperators ComplexInnerProductSpace SchwartzMap ContDiff
open MeasureTheory EffectiveQUE Filter

/-! ### Private helpers: rational logarithmic derivatives of `kirillovG` -/

private noncomputable def coeffMinus (t : ℝ) (k : ℤ) : ℂ :=
  -(1 / 2 + (t : ℂ) * Complex.I) + (k : ℂ)

private noncomputable def coeffPlus (t : ℝ) (k : ℤ) : ℂ :=
  -(1 / 2 + (t : ℂ) * Complex.I) - (k : ℂ)

private noncomputable def kirillovR0 (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  coeffMinus t k * ((x : ℂ) - Complex.I)⁻¹ + coeffPlus t k * ((x : ℂ) + Complex.I)⁻¹

private noncomputable def kirillovR1 (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  -(coeffMinus t k * (((x : ℂ) - Complex.I) ^ 2)⁻¹ +
    coeffPlus t k * (((x : ℂ) + Complex.I) ^ 2)⁻¹)

private noncomputable def kirillovR2 (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  2 * (coeffMinus t k * (((x : ℂ) - Complex.I) ^ 3)⁻¹ +
    coeffPlus t k * (((x : ℂ) + Complex.I) ^ 3)⁻¹)

private lemma sub_I_ne_zero (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  norm_num at him

private lemma add_I_ne_zero (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  norm_num at him

private lemma norm_sub_I (x : ℝ) : ‖(x : ℂ) - Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

private lemma norm_add_I (x : ℝ) : ‖(x : ℂ) + Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

private lemma kirillovR0_eq (t : ℝ) (k : ℤ) (x : ℝ) :
    kirillovR0 t k x =
      (-(x : ℂ) + 2 * Complex.I * ((k : ℂ) - (t : ℂ) * (x : ℂ))) / (1 + (x : ℂ) ^ 2) := by
  have hprod : ((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) = 1 + (x : ℂ) ^ 2 := by
    linear_combination -Complex.I_sq
  have h1 := sub_I_ne_zero x
  have h2 := add_I_ne_zero x
  rw [← hprod]
  unfold kirillovR0 coeffMinus coeffPlus
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_kirillovG_R0 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovG t k) (kirillovR0 t k x * kirillovG t k x) x := by
  rw [kirillovR0_eq]
  exact EffectiveQUE.Kirillov.profile_deriv t k x

private noncomputable def kirillovD1 (t : ℝ) (k : ℤ) : ℝ → ℂ :=
  deriv (kirillovG t k)

private noncomputable def kirillovD2 (t : ℝ) (k : ℤ) : ℝ → ℂ :=
  deriv (kirillovD1 t k)

private noncomputable def kirillovD3 (t : ℝ) (k : ℤ) : ℝ → ℂ :=
  deriv (kirillovD2 t k)

private lemma kirillovD1_eq (t : ℝ) (k : ℤ) (x : ℝ) :
    kirillovD1 t k x = kirillovR0 t k x * kirillovG t k x :=
  (hasDerivAt_kirillovG_R0 t k x).deriv

private lemma hasDerivAt_kirillovG_D1 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovG t k) (kirillovD1 t k x) x := by
  rw [kirillovD1_eq]
  exact hasDerivAt_kirillovG_R0 t k x

private lemma hasDerivAt_inv_add_const (α : ℂ) (x : ℝ) (hα : (x : ℂ) + α ≠ 0) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) + α)⁻¹) (-((((x : ℂ) + α) ^ 2)⁻¹)) x := by
  have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) + α) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const α
  convert hlin.fun_inv hα using 1
  ring

private lemma hasDerivAt_inv_sq_add_const (α : ℂ) (x : ℝ) (hα : (x : ℂ) + α ≠ 0) :
    HasDerivAt (fun y : ℝ => (((y : ℂ) + α) ^ 2)⁻¹) (-2 * ((((x : ℂ) + α) ^ 3)⁻¹)) x := by
  have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) + α) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const α
  convert (hlin.fun_pow 2).fun_inv (pow_ne_zero 2 hα) using 1
  field_simp [hα]
  ring

private lemma hasDerivAt_kirillovR0 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovR0 t k) (kirillovR1 t k x) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((y : ℂ) - Complex.I)⁻¹)
      (-((((x : ℂ) - Complex.I) ^ 2)⁻¹)) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_inv_add_const (-Complex.I) x
      (by simpa [sub_eq_add_neg] using sub_I_ne_zero x)
  have h2 : HasDerivAt (fun y : ℝ => ((y : ℂ) + Complex.I)⁻¹)
      (-((((x : ℂ) + Complex.I) ^ 2)⁻¹)) x :=
    hasDerivAt_inv_add_const Complex.I x (add_I_ne_zero x)
  unfold kirillovR0 kirillovR1
  convert (h1.const_mul (coeffMinus t k)).add (h2.const_mul (coeffPlus t k)) using 1
  ring

private lemma hasDerivAt_kirillovR1 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovR1 t k) (kirillovR2 t k x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (((y : ℂ) - Complex.I) ^ 2)⁻¹)
      (-2 * ((((x : ℂ) - Complex.I) ^ 3)⁻¹)) x := by
    simpa [sub_eq_add_neg] using hasDerivAt_inv_sq_add_const (-Complex.I) x
      (by simpa [sub_eq_add_neg] using sub_I_ne_zero x)
  have h2 : HasDerivAt (fun y : ℝ => (((y : ℂ) + Complex.I) ^ 2)⁻¹)
      (-2 * ((((x : ℂ) + Complex.I) ^ 3)⁻¹)) x :=
    hasDerivAt_inv_sq_add_const Complex.I x (add_I_ne_zero x)
  unfold kirillovR1 kirillovR2
  convert ((h1.const_mul (coeffMinus t k)).add (h2.const_mul (coeffPlus t k))).neg using 1
  ring

private lemma hasDerivAt_kirillovD1 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovD1 t k)
      ((kirillovR1 t k x + kirillovR0 t k x ^ 2) * kirillovG t k x) x := by
  have heq : kirillovD1 t k = fun y => kirillovR0 t k y * kirillovG t k y :=
    funext (kirillovD1_eq t k)
  rw [heq]
  convert (hasDerivAt_kirillovR0 t k x).mul (hasDerivAt_kirillovG_R0 t k x) using 1
  ring

private lemma kirillovD2_eq (t : ℝ) (k : ℤ) (x : ℝ) :
    kirillovD2 t k x = (kirillovR1 t k x + kirillovR0 t k x ^ 2) * kirillovG t k x :=
  (hasDerivAt_kirillovD1 t k x).deriv

private lemma hasDerivAt_kirillovD1_D2 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovD1 t k) (kirillovD2 t k x) x := by
  rw [kirillovD2_eq]
  exact hasDerivAt_kirillovD1 t k x

private lemma hasDerivAt_kirillovD2 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovD2 t k)
      ((kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x + kirillovR0 t k x ^ 3) *
        kirillovG t k x) x := by
  have heq : kirillovD2 t k =
      fun y => (kirillovR1 t k y + kirillovR0 t k y ^ 2) * kirillovG t k y :=
    funext (kirillovD2_eq t k)
  rw [heq]
  have hsq : HasDerivAt (fun y => kirillovR0 t k y ^ 2)
      (2 * kirillovR0 t k x * kirillovR1 t k x) x := by
    convert (hasDerivAt_kirillovR0 t k x).fun_pow 2 using 1
    ring
  convert ((hasDerivAt_kirillovR1 t k x).add hsq).mul (hasDerivAt_kirillovG_R0 t k x) using 1
  dsimp only [Pi.add_apply]
  ring

private lemma kirillovD3_eq (t : ℝ) (k : ℤ) (x : ℝ) :
    kirillovD3 t k x =
      (kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x + kirillovR0 t k x ^ 3) *
        kirillovG t k x :=
  (hasDerivAt_kirillovD2 t k x).deriv

private lemma hasDerivAt_kirillovD2_D3 (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovD2 t k) (kirillovD3 t k x) x := by
  rw [kirillovD3_eq]
  exact hasDerivAt_kirillovD2 t k x

private lemma kirillovD1_differentiable (t : ℝ) (k : ℤ) :
    Differentiable ℝ (kirillovD1 t k) :=
  fun x => (hasDerivAt_kirillovD1_D2 t k x).differentiableAt

private lemma kirillovD2_differentiable (t : ℝ) (k : ℤ) :
    Differentiable ℝ (kirillovD2 t k) :=
  fun x => (hasDerivAt_kirillovD2_D3 t k x).differentiableAt

private lemma continuous_kirillovR0 (t : ℝ) (k : ℤ) : Continuous (kirillovR0 t k) := by
  unfold kirillovR0
  have h1 : Continuous (fun x : ℝ => (x : ℂ) - Complex.I) := by fun_prop
  have h2 : Continuous (fun x : ℝ => (x : ℂ) + Complex.I) := by fun_prop
  exact (continuous_const.mul (h1.inv₀ sub_I_ne_zero)).add
    (continuous_const.mul (h2.inv₀ add_I_ne_zero))

private lemma continuous_kirillovR1 (t : ℝ) (k : ℤ) : Continuous (kirillovR1 t k) := by
  unfold kirillovR1
  have h1 : Continuous (fun x : ℝ => ((x : ℂ) - Complex.I) ^ 2) := by fun_prop
  have h2 : Continuous (fun x : ℝ => ((x : ℂ) + Complex.I) ^ 2) := by fun_prop
  exact ((continuous_const.mul (h1.inv₀ (fun x => pow_ne_zero 2 (sub_I_ne_zero x)))).add
    (continuous_const.mul (h2.inv₀ (fun x => pow_ne_zero 2 (add_I_ne_zero x))))).neg

private lemma continuous_kirillovR2 (t : ℝ) (k : ℤ) : Continuous (kirillovR2 t k) := by
  unfold kirillovR2
  have h1 : Continuous (fun x : ℝ => ((x : ℂ) - Complex.I) ^ 3) := by fun_prop
  have h2 : Continuous (fun x : ℝ => ((x : ℂ) + Complex.I) ^ 3) := by fun_prop
  exact continuous_const.mul
    ((continuous_const.mul (h1.inv₀ (fun x => pow_ne_zero 3 (sub_I_ne_zero x)))).add
      (continuous_const.mul (h2.inv₀ (fun x => pow_ne_zero 3 (add_I_ne_zero x)))))

private lemma continuous_kirillovD3 (t : ℝ) (k : ℤ) : Continuous (kirillovD3 t k) := by
  have heq : kirillovD3 t k =
      fun x => (kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x +
        kirillovR0 t k x ^ 3) * kirillovG t k x :=
    funext (kirillovD3_eq t k)
  rw [heq]
  exact (((continuous_kirillovR2 t k).add
    ((continuous_const.mul (continuous_kirillovR0 t k)).mul (continuous_kirillovR1 t k))).add
    ((continuous_kirillovR0 t k).pow 3)).mul (continuous_kirillovG t k)

private lemma norm_kirillovR0_le (t : ℝ) (k : ℤ) (x : ℝ) :
    ‖kirillovR0 t k x‖ ≤
      (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (Real.sqrt (1 + x ^ 2))⁻¹ := by
  unfold kirillovR0
  calc ‖coeffMinus t k * ((x : ℂ) - Complex.I)⁻¹ + coeffPlus t k * ((x : ℂ) + Complex.I)⁻¹‖
      ≤ ‖coeffMinus t k * ((x : ℂ) - Complex.I)⁻¹‖ +
          ‖coeffPlus t k * ((x : ℂ) + Complex.I)⁻¹‖ := norm_add_le _ _
    _ = (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (Real.sqrt (1 + x ^ 2))⁻¹ := by
        simp only [norm_mul, norm_inv, norm_sub_I, norm_add_I]
        ring

private lemma norm_kirillovR1_le (t : ℝ) (k : ℤ) (x : ℝ) :
    ‖kirillovR1 t k x‖ ≤ (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (1 + x ^ 2)⁻¹ := by
  unfold kirillovR1
  rw [norm_neg]
  calc ‖coeffMinus t k * (((x : ℂ) - Complex.I) ^ 2)⁻¹ +
          coeffPlus t k * (((x : ℂ) + Complex.I) ^ 2)⁻¹‖
      ≤ ‖coeffMinus t k * (((x : ℂ) - Complex.I) ^ 2)⁻¹‖ +
          ‖coeffPlus t k * (((x : ℂ) + Complex.I) ^ 2)⁻¹‖ := norm_add_le _ _
    _ = (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * ((Real.sqrt (1 + x ^ 2)) ^ 2)⁻¹ := by
        simp only [norm_mul, norm_inv, norm_pow, norm_sub_I, norm_add_I]
        ring
    _ = (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (1 + x ^ 2)⁻¹ := by
        rw [Real.sq_sqrt (by positivity)]

private lemma norm_kirillovR2_le (t : ℝ) (k : ℤ) (x : ℝ) :
    ‖kirillovR2 t k x‖ ≤
      2 * (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ := by
  unfold kirillovR2
  rw [norm_mul, Complex.norm_ofNat]
  calc 2 * ‖coeffMinus t k * (((x : ℂ) - Complex.I) ^ 3)⁻¹ +
          coeffPlus t k * (((x : ℂ) + Complex.I) ^ 3)⁻¹‖
      ≤ 2 * (‖coeffMinus t k * (((x : ℂ) - Complex.I) ^ 3)⁻¹‖ +
          ‖coeffPlus t k * (((x : ℂ) + Complex.I) ^ 3)⁻¹‖) := by
        gcongr
        exact norm_add_le _ _
    _ = 2 * (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * ((Real.sqrt (1 + x ^ 2)) ^ 3)⁻¹ := by
        simp only [norm_mul, norm_inv, norm_pow, norm_sub_I, norm_add_I]
        ring

private lemma one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) := by
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])

private lemma inv_sqrt_one_add_sq_le_one (x : ℝ) : (Real.sqrt (1 + x ^ 2))⁻¹ ≤ 1 := by
  have hs := one_le_sqrt_one_add_sq x
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  linarith

private lemma inv_one_add_sq_le_one (x : ℝ) : (1 + x ^ 2)⁻¹ ≤ 1 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg x]

private lemma norm_kirillovD1_le (t : ℝ) (k : ℤ) (x : ℝ) :
    ‖kirillovD1 t k x‖ ≤ (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (1 + x ^ 2)⁻¹ := by
  rw [kirillovD1_eq, norm_mul, norm_kirillovG]
  calc ‖kirillovR0 t k x‖ * (Real.sqrt (1 + x ^ 2))⁻¹
      ≤ ((‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (Real.sqrt (1 + x ^ 2))⁻¹) *
          (Real.sqrt (1 + x ^ 2))⁻¹ := by
        gcongr
        exact norm_kirillovR0_le t k x
    _ = (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * ((Real.sqrt (1 + x ^ 2)) ^ 2)⁻¹ := by
        rw [mul_assoc, ← mul_inv, ← sq]
    _ = (‖coeffMinus t k‖ + ‖coeffPlus t k‖) * (1 + x ^ 2)⁻¹ := by
        rw [Real.sq_sqrt (by positivity)]

private lemma kirillovD1_integrable (t : ℝ) (k : ℤ) : Integrable (kirillovD1 t k) := by
  refine (integrable_inv_one_add_sq.const_mul (‖coeffMinus t k‖ + ‖coeffPlus t k‖)).mono'
    (kirillovD1_differentiable t k).continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall (norm_kirillovD1_le t k)

private lemma kirillovD1_memLp (t : ℝ) (k : ℤ) : MemLp (kirillovD1 t k) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (kirillovD1_differentiable t k).continuous.aestronglyMeasurable]
  let M := ‖coeffMinus t k‖ + ‖coeffPlus t k‖
  refine (integrable_inv_one_add_sq.const_mul (M ^ 2)).mono'
    ((kirillovD1_differentiable t k).continuous.norm.pow 2).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_kirillovD1_le t k x
  have h2 := inv_one_add_sq_le_one x
  have h3 : ‖kirillovD1 t k x‖ ^ 2 ≤ (M * (1 + x ^ 2)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖kirillovD1 t k x‖ ^ 2
      ≤ M ^ 2 * ((1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by
        calc ‖kirillovD1 t k x‖ ^ 2 ≤ (M * (1 + x ^ 2)⁻¹) ^ 2 := h3
          _ = M ^ 2 * ((1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by ring
    _ ≤ M ^ 2 * ((1 + x ^ 2)⁻¹ * 1) := by
        gcongr
    _ = M ^ 2 * (1 + x ^ 2)⁻¹ := by ring

private lemma kirillovD2_integrable (t : ℝ) (k : ℤ) : Integrable (kirillovD2 t k) := by
  let M := ‖coeffMinus t k‖ + ‖coeffPlus t k‖
  refine (integrable_inv_one_add_sq.const_mul (M + M ^ 2)).mono'
    (kirillovD2_differentiable t k).continuous.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [kirillovD2_eq, norm_mul, norm_kirillovG]
  have hR0 := norm_kirillovR0_le t k x
  have hR1 := norm_kirillovR1_le t k x
  have hsq : ‖kirillovR0 t k x‖ ^ 2 ≤ M ^ 2 * (1 + x ^ 2)⁻¹ := by
    calc ‖kirillovR0 t k x‖ ^ 2 ≤ (M * (Real.sqrt (1 + x ^ 2))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hR0 2
      _ = M ^ 2 * ((Real.sqrt (1 + x ^ 2)) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
      _ = M ^ 2 * (1 + x ^ 2)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
  have hsum : ‖kirillovR1 t k x + kirillovR0 t k x ^ 2‖ ≤ (M + M ^ 2) * (1 + x ^ 2)⁻¹ := by
    calc ‖kirillovR1 t k x + kirillovR0 t k x ^ 2‖
        ≤ ‖kirillovR1 t k x‖ + ‖kirillovR0 t k x‖ ^ 2 := by
          rw [← norm_pow]
          exact norm_add_le (kirillovR1 t k x) (kirillovR0 t k x ^ 2)
      _ ≤ M * (1 + x ^ 2)⁻¹ + M ^ 2 * (1 + x ^ 2)⁻¹ := add_le_add hR1 hsq
      _ = (M + M ^ 2) * (1 + x ^ 2)⁻¹ := by ring
  have hs1 := inv_sqrt_one_add_sq_le_one x
  have hMnn : 0 ≤ M + M ^ 2 := by positivity
  calc ‖kirillovR1 t k x + kirillovR0 t k x ^ 2‖ * (Real.sqrt (1 + x ^ 2))⁻¹
      ≤ ((M + M ^ 2) * (1 + x ^ 2)⁻¹) * 1 :=
        mul_le_mul hsum hs1 (by positivity) (by positivity)
    _ = (M + M ^ 2) * (1 + x ^ 2)⁻¹ := by ring

private lemma norm_kirillovD3_le (t : ℝ) (k : ℤ) (x : ℝ) :
    let M := ‖coeffMinus t k‖ + ‖coeffPlus t k‖
    ‖kirillovD3 t k x‖ ≤ (2 * M + 3 * M ^ 2 + M ^ 3) * ((1 + x ^ 2)⁻¹) ^ 2 := by
  intro M
  rw [kirillovD3_eq, norm_mul, norm_kirillovG]
  have hR0 := norm_kirillovR0_le t k x
  have hR1 := norm_kirillovR1_le t k x
  have hR2 := norm_kirillovR2_le t k x
  let s := Real.sqrt (1 + x ^ 2)
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : ‖kirillovR2 t k x‖ ≤ 2 * M * (s ^ 3)⁻¹ := hR2
  have h2 : ‖3 * kirillovR0 t k x * kirillovR1 t k x‖ ≤ 3 * M ^ 2 * (s ^ 3)⁻¹ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc 3 * ‖kirillovR0 t k x‖ * ‖kirillovR1 t k x‖
        ≤ 3 * (M * s⁻¹) * (M * (1 + x ^ 2)⁻¹) := by
          gcongr
      _ = 3 * M ^ 2 * (s⁻¹ * (s ^ 2)⁻¹) := by rw [← hs2]; ring
      _ = 3 * M ^ 2 * (s ^ 3)⁻¹ := by rw [← mul_inv]; congr 2; ring
  have h3 : ‖kirillovR0 t k x ^ 3‖ ≤ M ^ 3 * (s ^ 3)⁻¹ := by
    rw [norm_pow]
    calc ‖kirillovR0 t k x‖ ^ 3 ≤ (M * s⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hR0 3
      _ = M ^ 3 * (s ^ 3)⁻¹ := by rw [mul_pow, inv_pow]
  have hsum : ‖kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x +
        kirillovR0 t k x ^ 3‖ ≤ (2 * M + 3 * M ^ 2 + M ^ 3) * (s ^ 3)⁻¹ := by
    calc ‖kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x + kirillovR0 t k x ^ 3‖
        ≤ ‖kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x‖ +
            ‖kirillovR0 t k x ^ 3‖ := norm_add_le _ _
      _ ≤ ‖kirillovR2 t k x‖ + ‖3 * kirillovR0 t k x * kirillovR1 t k x‖ +
            ‖kirillovR0 t k x ^ 3‖ := by
          linarith [norm_add_le (kirillovR2 t k x) (3 * kirillovR0 t k x * kirillovR1 t k x)]
      _ ≤ 2 * M * (s ^ 3)⁻¹ + 3 * M ^ 2 * (s ^ 3)⁻¹ + M ^ 3 * (s ^ 3)⁻¹ := by linarith
      _ = (2 * M + 3 * M ^ 2 + M ^ 3) * (s ^ 3)⁻¹ := by ring
  calc ‖kirillovR2 t k x + 3 * kirillovR0 t k x * kirillovR1 t k x + kirillovR0 t k x ^ 3‖ * s⁻¹
      ≤ ((2 * M + 3 * M ^ 2 + M ^ 3) * (s ^ 3)⁻¹) * s⁻¹ := by
        gcongr
    _ = (2 * M + 3 * M ^ 2 + M ^ 3) * ((s ^ 2) ^ 2)⁻¹ := by
        rw [mul_assoc, ← mul_inv]
        congr 2
        ring
    _ = (2 * M + 3 * M ^ 2 + M ^ 3) * ((1 + x ^ 2)⁻¹) ^ 2 := by
        rw [hs2, inv_pow]

private lemma kirillovD3_integrable (t : ℝ) (k : ℤ) : Integrable (kirillovD3 t k) := by
  let M := ‖coeffMinus t k‖ + ‖coeffPlus t k‖
  let K := 2 * M + 3 * M ^ 2 + M ^ 3
  refine (integrable_inv_one_add_sq.const_mul K).mono'
    (continuous_kirillovD3 t k).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have h1 : ‖kirillovD3 t k x‖ ≤ K * ((1 + x ^ 2)⁻¹) ^ 2 := norm_kirillovD3_le t k x
  have h2 := inv_one_add_sq_le_one x
  have hK : 0 ≤ K := by dsimp [K, M]; positivity
  calc ‖kirillovD3 t k x‖
      ≤ K * ((1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by simpa only [sq] using h1
    _ ≤ K * ((1 + x ^ 2)⁻¹ * 1) := by gcongr
    _ = K * (1 + x ^ 2)⁻¹ := by ring

private lemma smul_kirillovD3_integrable (t : ℝ) (k : ℤ) :
    Integrable (fun x : ℝ => x • kirillovD3 t k x) := by
  let M := ‖coeffMinus t k‖ + ‖coeffPlus t k‖
  let K := 2 * M + 3 * M ^ 2 + M ^ 3
  refine (integrable_inv_one_add_sq.const_mul K).mono'
    (continuous_id.smul (continuous_kirillovD3 t k)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖kirillovD3 t k x‖ ≤ K * ((1 + x ^ 2)⁻¹) ^ 2 := norm_kirillovD3_le t k x
  have hx : |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]
  have hK : 0 ≤ K := by dsimp [K, M]; positivity
  calc |x| * ‖kirillovD3 t k x‖
      ≤ (1 + x ^ 2) * (K * ((1 + x ^ 2)⁻¹) ^ 2) :=
        mul_le_mul hx h1 (norm_nonneg _) (by positivity)
    _ = K * ((1 + x ^ 2) * (1 + x ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by ring
    _ = K * (1 + x ^ 2)⁻¹ := by
        have hne : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
        rw [mul_inv_cancel₀ hne, one_mul]

/-! ### Private helpers: `L²` Fourier pairing and Theorem 1 -/

private lemma fourier_add_apply {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    FourierTransform.fourier (fun x => f x + g x) v =
      FourierTransform.fourier f v + FourierTransform.fourier g v := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff v).mpr hf)
    ((Real.fourierIntegral_convergent_iff v).mpr hg)

private lemma fourier_sub_apply {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    FourierTransform.fourier (fun x => f x - g x) v =
      FourierTransform.fourier f v - FourierTransform.fourier g v := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff v).mpr hf)
    ((Real.fourierIntegral_convergent_iff v).mpr hg)

private lemma fourier_const_mul_apply (c : ℂ) (f : ℝ → ℂ) (v : ℝ) :
    FourierTransform.fourier (fun x => c * f x) v = c * FourierTransform.fourier f v := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  simp_rw [mul_left_comm _ c _]
  exact integral_const_mul c _

private lemma l2_fourier_pairing {f : ℝ → ℂ} (hf : MemLp f 2 volume) (g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, g x * (FourierTransform.fourier (hf.toLp f) : Lp (α := ℝ) ℂ 2) x) =
      ∫ x : ℝ, (FourierTransform.fourier g) x * f x := by
  have h := congr_arg (fun T : 𝓢'(ℝ, ℂ) => T g)
    (Lp.fourier_toTemperedDistribution_eq (hf.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private lemma fourier_toLp_ae_eq {h : ℝ → ℂ} (h1 : Integrable h) (h2 : MemLp h 2 volume) :
    (FourierTransform.fourier (h2.toLp h) : ℝ → ℂ) =ᵐ[volume] FourierTransform.fourier h := by
  have hloc1 : LocallyIntegrable (FourierTransform.fourier (h2.toLp h) : ℝ → ℂ) volume :=
    (Lp.memLp (FourierTransform.fourier (h2.toLp h))).locallyIntegrable one_le_two
  have hcont2 : Continuous (FourierTransform.fourier h) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h1)]
    exact BoundedContinuousFunction.continuous _
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hcont2.locallyIntegrable ?_
  intro φ hφ_smooth hφ_cpt
  have hg_cpt : HasCompactSupport (fun v : ℝ => (φ v : ℂ)) :=
    hφ_cpt.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hg_smooth : ContDiff ℝ ∞ (fun v : ℝ => (φ v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ_smooth
  let g : 𝓢(ℝ, ℂ) := hg_cpt.toSchwartzMap hg_smooth
  have hg_eq : ∀ v : ℝ, g v = (φ v : ℂ) := fun _ => rfl
  have h_lhs : (∫ v : ℝ, φ v • (FourierTransform.fourier (h2.toLp h) : ℝ → ℂ) v) =
      ∫ x : ℝ, (FourierTransform.fourier g) x * h x := by
    simp_rw [Complex.real_smul, ← hg_eq]
    exact l2_fourier_pairing h2 g
  have h_rhs : (∫ v : ℝ, φ v • FourierTransform.fourier h v) =
      ∫ x : ℝ, (FourierTransform.fourier g) x * h x := by
    simp_rw [Complex.real_smul, ← hg_eq]
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner h1 (g.integrable (μ := volume))
    rw [flip_innerₗ] at hflip
    change (∫ ξ : ℝ, FourierTransform.fourier h ξ • g ξ) =
      ∫ x : ℝ, h x • FourierTransform.fourier (g : ℝ → ℂ) x at hflip
    simp only [smul_eq_mul] at hflip
    simp_rw [SchwartzMap.fourier_coe, mul_comm (g _),
      mul_comm (FourierTransform.fourier (g : ℝ → ℂ) _)]
    exact hflip
  rw [h_lhs, h_rhs]

private lemma derivative_fourier_ae {f d : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hd : MemLp d 2 volume) (hderiv : ∀ x : ℝ, HasDerivAt f (d x) x) :
    ∀ᵐ v : ℝ, (FourierTransform.fourier (hd.toLp d) : Lp (α := ℝ) ℂ 2) v =
      (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) *
        (FourierTransform.fourier (hf.toLp f) : Lp (α := ℝ) ℂ 2) v := by
  have hloc1 : LocallyIntegrable (FourierTransform.fourier (hd.toLp d) : ℝ → ℂ) volume :=
    (Lp.memLp (FourierTransform.fourier (hd.toLp d))).locallyIntegrable one_le_two
  have hloc2 : LocallyIntegrable
      (fun v : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) *
        (FourierTransform.fourier (hf.toLp f) : ℝ → ℂ) v) volume :=
    LocallyIntegrable.continuous_mul (by fun_prop)
      ((Lp.memLp (FourierTransform.fourier (hf.toLp f))).locallyIntegrable one_le_two)
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 ?_
  intro φ hφ_smooth hφ_cpt
  have hg_cpt : HasCompactSupport (fun v : ℝ => (φ v : ℂ)) :=
    hφ_cpt.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hg_smooth : ContDiff ℝ ∞ (fun v : ℝ => (φ v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ_smooth
  let g : 𝓢(ℝ, ℂ) := hg_cpt.toSchwartzMap hg_smooth
  have hg1_cpt : HasCompactSupport
      (fun v : ℝ => (φ v : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) :=
    hg_cpt.mul_right
  have hg1_smooth : ContDiff ℝ ∞
      (fun v : ℝ => (φ v : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) :=
    hg_smooth.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)
  let g1 : 𝓢(ℝ, ℂ) := hg1_cpt.toSchwartzMap hg1_smooth
  have hg_eq : ∀ v : ℝ, g v = (φ v : ℂ) := fun _ => rfl
  have hg1_eq : ∀ v : ℝ, g1 v = (φ v : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) :=
    fun _ => rfl
  have h_lhs : (∫ v : ℝ, φ v • (FourierTransform.fourier (hd.toLp d) : ℝ → ℂ) v) =
      ∫ x : ℝ, (FourierTransform.fourier g) x * d x := by
    simp_rw [Complex.real_smul, ← hg_eq]
    exact l2_fourier_pairing hd g
  have h_rhs : (∫ v : ℝ, φ v • ((2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) *
        (FourierTransform.fourier (hf.toLp f) : ℝ → ℂ) v)) =
      ∫ x : ℝ, (FourierTransform.fourier g1) x * f x := by
    have hfun : (fun v : ℝ => φ v • ((2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) *
          (FourierTransform.fourier (hf.toLp f) : ℝ → ℂ) v)) =
        fun v : ℝ => g1 v * (FourierTransform.fourier (hf.toLp f) : ℝ → ℂ) v := by
      ext v
      simp only [Complex.real_smul, hg1_eq]
      ring
    rw [hfun]
    exact l2_fourier_pairing hf g1
  rw [h_lhs, h_rhs]
  have hvg_int : Integrable (fun v : ℝ => v • (g : ℝ → ℂ) v) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_id.smul g.continuous) ?_
    have hfun : (fun v : ℝ => v • (g : ℝ → ℂ) v) = fun v : ℝ => (φ v : ℂ) * (v : ℂ) := by
      ext v
      simp [hg_eq, Complex.real_smul, mul_comm]
    rw [hfun]
    exact hg_cpt.mul_right
  have h_u_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => (FourierTransform.fourier g) y)
        (-((FourierTransform.fourier g1) x)) x := by
    intro x
    have hd_four := Real.hasDerivAt_fourier g.integrable hvg_int x
    have h_eq : FourierTransform.fourier
          (fun v : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) • (g : ℝ → ℂ) v) x =
        -((FourierTransform.fourier g1) x) := by
      have hfun : (fun v : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) • (g : ℝ → ℂ) v) =
          fun v : ℝ => (-1 : ℂ) * (g1 : ℝ → ℂ) v := by
        ext v
        simp only [hg_eq, hg1_eq, smul_eq_mul]
        ring
      rw [SchwartzMap.fourier_coe, hfun, fourier_const_mul_apply]
      ring
    rwa [h_eq] at hd_four
  have hint_uv' : Integrable ((fun x : ℝ => (FourierTransform.fourier g) x) * d) :=
    ((FourierTransform.fourier g).memLp 2 volume).integrable_mul hd
  have hint_u'v : Integrable ((fun x : ℝ => -((FourierTransform.fourier g1) x)) * f) := by
    have h0 := (((FourierTransform.fourier g1).memLp 2 volume).integrable_mul hf).neg
    convert h0 using 1
    ext x
    simp
  have hint_uv : Integrable ((fun x : ℝ => (FourierTransform.fourier g) x) * f) :=
    ((FourierTransform.fourier g).memLp 2 volume).integrable_mul hf
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (FourierTransform.fourier g) x)
    (u' := fun x : ℝ => -((FourierTransform.fourier g1) x))
    (v := f) (v' := d)
    (fun x _ => h_u_deriv x)
    (fun x _ => hderiv x)
    hint_uv' hint_u'v hint_uv
  rw [hibp]
  simp_rw [neg_mul, integral_neg, neg_neg]

private lemma kirillovHat_eq_fourier_D1 (t : ℝ) (k : ℤ) {v : ℝ} (hv : v ≠ 0) :
    kirillovHat t k v =
      (2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I)⁻¹ *
        FourierTransform.fourier (kirillovD1 t k) v := by
  unfold kirillovHat kirillovD1
  rw [if_neg hv, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The explicit IBP Kirillov Fourier transform `kirillovHat t k` agrees almost everywhere with
    the `L²` Fourier transform `FourierTransform.fourier (kirillovGL2 t k)`. -/
theorem kirillovHat_ae_eq_fourier (t : ℝ) (k : ℤ) (ht : 3 ≤ t) :
    kirillovHat t k =ᵐ[volume] (FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) := by
  have _ := ht
  have hd1 := kirillovD1_integrable t k
  have hd2 := kirillovD1_memLp t k
  have hae1 := fourier_toLp_ae_eq hd1 hd2
  have hae2 := derivative_fourier_ae (kirillovG_memLp t k) hd2 (hasDerivAt_kirillovG_D1 t k)
  have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae1, hae2, hne0] with v hv1 hv2 hv0
  rw [kirillovHat_eq_fourier_D1 t k hv0, ← hv1, hv2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hmul : 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hvc) hI
  change (2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I)⁻¹ *
      ((2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) *
        (FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v) =
    (FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v
  have hcomm : 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) =
      2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I := by ring
  rw [hcomm, inv_mul_cancel_left₀ hmul]

/-! ### Private helpers: Plancherel and frequency bands for `kirillovJ` -/

private lemma kirillovJ_norm_sq_div_abs_of_ne_zero (t : ℝ) (k : ℤ) {v : ℝ} (hv : v ≠ 0) :
    ‖kirillovJ t k v‖ ^ 2 / |v| = ‖kirillovHat t k v‖ ^ 2 := by
  unfold kirillovJ
  rw [if_neg hv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg |v|)]
  have hexp : ‖Complex.exp (-(t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    have heq : -(t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I =
        ((-(t * Real.log |v|) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, mul_pow, Real.sq_sqrt (abs_nonneg v)]
  have habs : |v| ≠ 0 := abs_ne_zero.mpr hv
  exact mul_div_cancel_left₀ _ habs

private lemma kirillovJ_sq_div_abs_ae (t : ℝ) (k : ℤ) (ht : 3 ≤ t) :
    (fun v : ℝ => ‖kirillovJ t k v‖ ^ 2 / |v|) =ᵐ[volume]
      (fun v : ℝ => ‖(FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v‖ ^ 2) := by
  have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [kirillovHat_ae_eq_fourier t k ht, hne0] with v hhat hv0
  rw [kirillovJ_norm_sq_div_abs_of_ne_zero t k hv0, hhat]

private lemma l2_integral_norm_sq (u : Lp (α := ℝ) ℂ 2 volume) :
    ∫ v : ℝ, ‖u v‖ ^ 2 = ‖u‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = RCLike.re (⟪u, u⟫) :=
    InnerProductSpace.norm_sq_eq_re_inner u
  rw [h1, L2.inner_def]
  have hfun : (fun v : ℝ => ⟪u v, u v⟫) = fun v : ℝ => (RCLike.ofReal (K := ℂ) (‖u v‖ ^ 2)) := by
    ext v
    simp [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  rw [hfun, integral_ofReal]
  simp

private lemma kirillovJ_sq_div_abs_integrable (t : ℝ) (k : ℤ) (ht : 3 ≤ t) :
    Integrable (fun v : ℝ => ‖kirillovJ t k v‖ ^ 2 / |v|) volume := by
  have hint : Integrable
      (fun v : ℝ => ‖(FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (FourierTransform.fourier (kirillovGL2 t k)))).mp
      (Lp.memLp (FourierTransform.fourier (kirillovGL2 t k)))
  exact hint.congr (kirillovJ_sq_div_abs_ae t k ht).symm

/-- **Lemma 5.1(3) (Exact `k`-independent Plancherel norm of `kirillovJ`):**
    `∫ v : ℝ, ‖kirillovJ t k v‖ ^ 2 / |v| = Real.pi` for all `t ≥ 3` and `k ∈ ℤ`. -/
theorem kirillovJ_plancherel (t : ℝ) (k : ℤ) (ht : 3 ≤ t) :
    ∫ v : ℝ, ‖kirillovJ t k v‖ ^ 2 / |v| = Real.pi := by
  rw [integral_congr_ae (kirillovJ_sq_div_abs_ae t k ht), l2_integral_norm_sq]
  exact (target3_kirillov_whittaker_strip_bounds.1 t k).2

/-- **Lemma 5.2(1) (High-frequency tail of `kirillovJ`):**
    For every `j ≥ 1`, `∫_{|v| ≥ V} ‖kirillovJ t k v‖ ^ 2 / |v| ≤ C_j ((1 + t + |k|) / V)^{2j}`. -/
theorem kirillovJ_high_freq (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V →
      ∫ v in {v : ℝ | V ≤ |v|}, ‖kirillovJ t k v‖ ^ 2 / |v| ≤
        C * ((1 + t + |(k : ℝ)|) / V) ^ (2 * j) := by
  have _ := hj
  rcases EffectiveQUE.Kirillov.high_frequency_tail j with ⟨C₀, hC₀, htail⟩
  refine ⟨C₀ / (2 * Real.pi) ^ (2 * j), by positivity, fun t k V ht hV => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (kirillovJ_sq_div_abs_ae t k ht))]
  calc ∫ v in {v : ℝ | V ≤ |v|},
          ‖(FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v‖ ^ 2
      ≤ C₀ * ((1 + t + |(k : ℝ)|) / (2 * Real.pi * V)) ^ (2 * j) := htail t k V ht hV
    _ = (C₀ / (2 * Real.pi) ^ (2 * j)) * ((1 + t + |(k : ℝ)|) / V) ^ (2 * j) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hV0 : V ≠ 0 := hV.ne'
        rw [div_pow, div_pow, mul_pow]
        field_simp [hpi, hV0]

/-- **Lemma 5.2(2) (Low-frequency bound of `kirillovJ`):**
    For `0 < V ≤ t + |k|`, `∫_{|v| ≤ V} ‖kirillovJ t k v‖ ^ 2 / |v| ≤ C (max 1 V / (t + |k|))^{1/6}`. -/
theorem kirillovJ_low_freq :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V → V ≤ t + |(k : ℝ)| →
      ∫ v in Set.Icc (-V) V, ‖kirillovJ t k v‖ ^ 2 / |v| ≤
        C * (max 1 V / (t + |(k : ℝ)|)) ^ ((1 : ℝ) / 6) := by
  rcases target3_kirillov_whittaker_strip_bounds.2.2.2.2.2 with ⟨C, hC, hlow⟩
  refine ⟨C, hC, fun t k V ht hV hVT => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (kirillovJ_sq_div_abs_ae t k ht))]
  exact hlow t k V ht hV hVT

/-! ### Private helpers: higher Fourier derivatives and Lemma 5.1(1) (`kirillovJ_shift`) -/

private lemma fourier_kirillovD2_eq (t : ℝ) (k : ℤ) {v : ℝ} (hv : v ≠ 0) :
    FourierTransform.fourier (kirillovD2 t k) v =
      (2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I) ^ 2 * kirillovHat t k v := by
  have hd := congr_fun (Real.fourier_deriv (kirillovD1_integrable t k)
    (kirillovD1_differentiable t k) (kirillovD2_integrable t k)) v
  change FourierTransform.fourier (kirillovD2 t k) v =
    (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) • FourierTransform.fourier (kirillovD1 t k) v at hd
  rw [hd, smul_eq_mul]
  have h1 := kirillovHat_eq_fourier_D1 t k hv
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hmul : 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hvc) Complex.I_ne_zero
  have hD1 : FourierTransform.fourier (kirillovD1 t k) v =
      (2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I) * kirillovHat t k v := by
    rw [h1, mul_inv_cancel_left₀ hmul]
  rw [hD1]
  ring

private lemma fourier_kirillovD3_eq (t : ℝ) (k : ℤ) {v : ℝ} (hv : v ≠ 0) :
    FourierTransform.fourier (kirillovD3 t k) v =
      (2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I) ^ 3 * kirillovHat t k v := by
  have hd := congr_fun (Real.fourier_deriv (kirillovD2_integrable t k)
    (kirillovD2_differentiable t k) (kirillovD3_integrable t k)) v
  change FourierTransform.fourier (kirillovD3 t k) v =
    (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) • FourierTransform.fourier (kirillovD2 t k) v at hd
  rw [hd, smul_eq_mul, fourier_kirillovD2_eq t k hv]
  ring

private lemma kirillovHat_eq_fourier_D3 (t : ℝ) (k : ℤ) {v : ℝ} (hv : v ≠ 0) :
    kirillovHat t k v =
      ((2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I) ^ 3)⁻¹ *
        FourierTransform.fourier (kirillovD3 t k) v := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hmul : 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hvc) Complex.I_ne_zero
  rw [fourier_kirillovD3_eq t k hv, inv_mul_cancel_left₀ (pow_ne_zero 3 hmul)]

private lemma hasDerivAt_kirillovHat (t : ℝ) (k : ℤ) {v : ℝ} (hv : v ≠ 0) :
    let W : ℂ := 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I
    HasDerivAt (kirillovHat t k)
      ((-3 / (v : ℂ)) * kirillovHat t k v -
        (1 / ((v : ℂ) * W ^ 2)) *
          FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v) v := by
  intro W
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hW : W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hvc) Complex.I_ne_zero
  have hWv : 2 * (Real.pi : ℂ) * Complex.I = W / (v : ℂ) := by
    dsimp [W]
    field_simp [hvc]
  let wfn : ℝ → ℂ := fun w => 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I
  have hwfn_deriv : HasDerivAt wfn (W / (v : ℂ)) v := by
    rw [← hWv]
    have h1 : HasDerivAt (fun w : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * (w : ℂ))
        ((2 * (Real.pi : ℂ) * Complex.I) * 1) v :=
      (hasDerivAt_id v).ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)
    have hfun : wfn = fun w : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * (w : ℂ) := by
      ext w; dsimp [wfn]; ring
    rw [hfun]
    simpa only [mul_one] using h1
  have hwfn_inv3 : HasDerivAt (fun w => (wfn w ^ 3)⁻¹) (-3 / ((v : ℂ) * W ^ 3)) v := by
    have hpow := (hwfn_deriv.fun_pow 3).fun_inv (show wfn v ^ 3 ≠ 0 from pow_ne_zero 3 hW)
    convert hpow using 1
    change -3 / ((v : ℂ) * W ^ 3) = -(3 * W ^ (3 - 1) * (W / (v : ℂ))) / (W ^ 3) ^ 2
    field_simp [hvc, hW]
  have hdf := Real.hasDerivAt_fourier (kirillovD3_integrable t k)
    (smul_kirillovD3_integrable t k) v
  have hdf_eq : FourierTransform.fourier
        (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • kirillovD3 t k x) v =
      (-(W / (v : ℂ))) *
        FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v := by
    have hfun : (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • kirillovD3 t k x) =
        fun x : ℝ => (-(W / (v : ℂ))) * ((x : ℂ) * kirillovD3 t k x) := by
      ext x
      rw [smul_eq_mul, ← hWv]
      ring
    rw [hfun, fourier_const_mul_apply]
  rw [hdf_eq] at hdf
  have hprod := hwfn_inv3.mul hdf
  have hev : kirillovHat t k =ᶠ[nhds v]
      fun w : ℝ => (wfn w ^ 3)⁻¹ * FourierTransform.fourier (kirillovD3 t k) w := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact kirillovHat_eq_fourier_D3 t k hw
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  change (-3 / ((v : ℂ) * W ^ 3)) * FourierTransform.fourier (kirillovD3 t k) v +
      (W ^ 3)⁻¹ * (-(W / (v : ℂ)) *
        FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v) = _
  rw [fourier_kirillovD3_eq t k hv]
  change (-3 / ((v : ℂ) * W ^ 3)) * (W ^ 3 * kirillovHat t k v) +
      (W ^ 3)⁻¹ * (-(W / (v : ℂ)) *
        FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v) = _
  field_simp [hvc, hW]
  ring

private lemma deriv3_linear_mul_kirillovG (t : ℝ) (k : ℤ) (α : ℂ) (x : ℝ) :
    deriv (deriv (deriv (fun y : ℝ => ((y : ℂ) + α) * kirillovG t k y))) x =
      3 * kirillovD2 t k x + ((x : ℂ) + α) * kirillovD3 t k x := by
  let H : ℝ → ℂ := fun y => ((y : ℂ) + α) * kirillovG t k y
  have hH1 : ∀ y : ℝ, HasDerivAt H (kirillovG t k y + ((y : ℂ) + α) * kirillovD1 t k y) y := by
    intro y
    have hlin : HasDerivAt (fun z : ℝ => (z : ℂ) + α) 1 y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).add_const α
    convert hlin.mul (hasDerivAt_kirillovG_D1 t k y) using 1
    ring
  have hd1 : deriv H = fun y => kirillovG t k y + ((y : ℂ) + α) * kirillovD1 t k y :=
    funext fun y => (hH1 y).deriv
  have hH2 : ∀ y : ℝ,
      HasDerivAt (deriv H) (2 * kirillovD1 t k y + ((y : ℂ) + α) * kirillovD2 t k y) y := by
    intro y
    rw [hd1]
    have hlin : HasDerivAt (fun z : ℝ => (z : ℂ) + α) 1 y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).add_const α
    convert (hasDerivAt_kirillovG_D1 t k y).add
      (hlin.mul (hasDerivAt_kirillovD1_D2 t k y)) using 1
    ring
  have hd2 : deriv (deriv H) =
      fun y => 2 * kirillovD1 t k y + ((y : ℂ) + α) * kirillovD2 t k y :=
    funext fun y => (hH2 y).deriv
  have hH3 : HasDerivAt (deriv (deriv H))
      (3 * kirillovD2 t k x + ((x : ℂ) + α) * kirillovD3 t k x) x := by
    rw [hd2]
    have hlin : HasDerivAt (fun z : ℝ => (z : ℂ) + α) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const α
    convert ((hasDerivAt_kirillovD1_D2 t k x).const_mul 2).add
      (hlin.mul (hasDerivAt_kirillovD2_D3 t k x)) using 1
    ring
  exact hH3.deriv

private noncomputable def kirillovPrefactor (t : ℝ) (w : ℝ) : ℂ :=
  ((Real.sqrt |w| : ℝ) : ℂ) *
    Complex.exp (-(t : ℂ) * ((Real.log |w| : ℝ) : ℂ) * Complex.I)

private lemma hasDerivAt_kirillovPrefactor (t : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (kirillovPrefactor t)
      ((((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / (v : ℂ)) * kirillovPrefactor t v) v := by
  have hsqrt_real : HasDerivAt (fun w : ℝ => Real.sqrt |w|) (Real.sqrt |v| / (2 * v)) v := by
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
      have hpos : 0 < -v := neg_pos.mpr hlt
      have h1 := (Real.hasDerivAt_sqrt hnv).comp v (hasDerivAt_neg v)
      have hev : (fun w : ℝ => Real.sqrt |w|) =ᶠ[nhds v] fun w : ℝ => Real.sqrt (-w) := by
        filter_upwards [Iio_mem_nhds hlt] with w (hw : w < 0)
        simp [abs_of_neg hw]
      refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hlt]
      have hspos : Real.sqrt (-v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hv, hspos]
      nlinarith [Real.mul_self_sqrt hpos.le]
    · have h1 := Real.hasDerivAt_sqrt hv
      have hev : (fun w : ℝ => Real.sqrt |w|) =ᶠ[nhds v] Real.sqrt := by
        filter_upwards [Ioi_mem_nhds hgt] with w (hw : 0 < w)
        simp [abs_of_pos hw]
      refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hgt]
      have hspos : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
      field_simp [hv, hspos]
      nlinarith [Real.mul_self_sqrt hgt.le]
  have hsqrt : HasDerivAt (fun w : ℝ => ((Real.sqrt |w| : ℝ) : ℂ))
      (((Real.sqrt |v| / (2 * v) : ℝ) : ℂ)) v :=
    hsqrt_real.ofReal_comp
  have harg : HasDerivAt
      (fun w : ℝ => -(t : ℂ) * ((Real.log |w| : ℝ) : ℂ) * Complex.I)
      (-(t : ℂ) * ((v⁻¹ : ℝ) : ℂ) * Complex.I) v := by
    have hlog : HasDerivAt (fun w : ℝ => ((Real.log |w| : ℝ) : ℂ)) ((v⁻¹ : ℝ) : ℂ) v := by
      simp_rw [Real.log_abs]
      exact (Real.hasDerivAt_log hv).ofReal_comp
    convert (hlog.const_mul (-(t : ℂ))).mul_const Complex.I using 1
  have hprod := hsqrt.mul harg.cexp
  unfold kirillovPrefactor
  refine hprod.congr_deriv ?_
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  push_cast
  field_simp [hvc]
  ring

/-- **Lemma 5.1(1) (Raising and lowering differential shift identities for `kirillovJ`):**
    For `t ≥ 3`, `k ∈ ℤ`, and `v ≠ 0`, `kirillovJ t k` satisfies
    `(v ∂_v - 2π v + k) J_k(v) = (1/2 + it + k) J_{k+1}(v)` and
    `(v ∂_v + 2π v - k) J_k(v) = (1/2 + it - k) J_{k-1}(v)`. -/
theorem kirillovJ_shift (t : ℝ) (k : ℤ) (v : ℝ) (ht : 3 ≤ t) (hv : v ≠ 0) :
    HasDerivAt (kirillovJ t k)
      ((((1 / 2 : ℂ) + (t : ℂ) * Complex.I + (k : ℂ)) * kirillovJ t (k + 1) v +
        (2 * Real.pi * (v : ℂ) - (k : ℂ)) * kirillovJ t k v) / (v : ℂ)) v ∧
    HasDerivAt (kirillovJ t k)
      ((((1 / 2 : ℂ) + (t : ℂ) * Complex.I - (k : ℂ)) * kirillovJ t (k - 1) v -
        (2 * Real.pi * (v : ℂ) - (k : ℂ)) * kirillovJ t k v) / (v : ℂ)) v := by
  have _ := ht
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let W : ℂ := 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hW : W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hvc) Complex.I_ne_zero
  have hIW : Complex.I * W = -2 * (Real.pi : ℂ) * (v : ℂ) := by
    dsimp [W]
    linear_combination 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I_sq
  have hhat_deriv := hasDerivAt_kirillovHat t k hv
  have hpre_deriv := hasDerivAt_kirillovPrefactor t hv
  have hevJ : kirillovJ t k =ᶠ[nhds v]
      fun w : ℝ => kirillovPrefactor t w * kirillovHat t k w := by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    unfold kirillovJ kirillovPrefactor
    rw [if_neg hw]
  have hJk_eq : ∀ k' : ℤ, kirillovPrefactor t v * kirillovHat t k' v = kirillovJ t k' v := by
    intro k'
    unfold kirillovJ kirillovPrefactor
    rw [if_neg hv]
  have hbase : HasDerivAt (kirillovJ t k)
      (((((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / (v : ℂ)) * kirillovPrefactor t v) *
          kirillovHat t k v +
        kirillovPrefactor t v *
          ((-3 / (v : ℂ)) * kirillovHat t k v -
            (1 / ((v : ℂ) * W ^ 2)) *
              FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v)) v :=
    (hpre_deriv.mul hhat_deriv).congr_of_eventuallyEq hevJ
  constructor
  · have hxd3_up : (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) =
        fun x : ℝ => (Complex.I * kirillovD3 t k x + ((k : ℂ) - 2 - s) * kirillovD2 t k x) -
          ((k : ℂ) + s) * kirillovD2 t (k + 1) x := by
      ext x
      have hL := deriv3_linear_mul_kirillovG t k (-Complex.I) x
      have hfun_sub : (fun y : ℝ => ((y : ℂ) + -Complex.I) * kirillovG t k y) =
          fun y : ℝ => ((y : ℂ) - Complex.I) * kirillovG t k y := by
        ext y; ring
      rw [hfun_sub] at hL
      have hR1 : deriv (fun y : ℝ => ((y : ℂ) - Complex.I) * kirillovG t k y) =
          fun y : ℝ => ((k : ℂ) + 1 - s) * kirillovG t k y -
            ((k : ℂ) + s) * kirillovG t (k + 1) y :=
        funext fun y => ((target3_kirillov_whittaker_strip_bounds.2.1 t k y).1).deriv
      have hR2 : deriv (deriv (fun y : ℝ => ((y : ℂ) - Complex.I) * kirillovG t k y)) =
          fun y : ℝ => ((k : ℂ) + 1 - s) * kirillovD1 t k y -
            ((k : ℂ) + s) * kirillovD1 t (k + 1) y := by
        rw [hR1]
        exact funext fun y => (((hasDerivAt_kirillovG_D1 t k y).const_mul ((k : ℂ) + 1 - s)).sub
          ((hasDerivAt_kirillovG_D1 t (k + 1) y).const_mul ((k : ℂ) + s))).deriv
      have hR3 : deriv (deriv (deriv (fun y : ℝ => ((y : ℂ) - Complex.I) * kirillovG t k y))) x =
          ((k : ℂ) + 1 - s) * kirillovD2 t k x - ((k : ℂ) + s) * kirillovD2 t (k + 1) x := by
        rw [hR2]
        exact (((hasDerivAt_kirillovD1_D2 t k x).const_mul ((k : ℂ) + 1 - s)).sub
          ((hasDerivAt_kirillovD1_D2 t (k + 1) x).const_mul ((k : ℂ) + s))).deriv
      rw [hR3] at hL
      linear_combination -hL
    have hfour_up : FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v =
        W ^ 2 * ((-2 * (Real.pi : ℂ) * (v : ℂ) + (k : ℂ) - 2 - s) * kirillovHat t k v -
          ((k : ℂ) + s) * kirillovHat t (k + 1) v) := by
      have hint_a : Integrable (fun x : ℝ => Complex.I * kirillovD3 t k x) :=
        (kirillovD3_integrable t k).const_mul Complex.I
      have hint_b : Integrable (fun x : ℝ => ((k : ℂ) - 2 - s) * kirillovD2 t k x) :=
        (kirillovD2_integrable t k).const_mul ((k : ℂ) - 2 - s)
      have hint_ab : Integrable (fun x : ℝ => Complex.I * kirillovD3 t k x +
          ((k : ℂ) - 2 - s) * kirillovD2 t k x) := hint_a.add hint_b
      have hint_c : Integrable (fun x : ℝ => ((k : ℂ) + s) * kirillovD2 t (k + 1) x) :=
        (kirillovD2_integrable t (k + 1)).const_mul ((k : ℂ) + s)
      rw [hxd3_up, fourier_sub_apply hint_ab hint_c, fourier_add_apply hint_a hint_b,
        fourier_const_mul_apply, fourier_const_mul_apply, fourier_const_mul_apply,
        fourier_kirillovD3_eq t k hv, fourier_kirillovD2_eq t k hv,
        fourier_kirillovD2_eq t (k + 1) hv]
      change Complex.I * (W ^ 3 * kirillovHat t k v) +
          ((k : ℂ) - 2 - s) * (W ^ 2 * kirillovHat t k v) -
          ((k : ℂ) + s) * (W ^ 2 * kirillovHat t (k + 1) v) = _
      have hcube : Complex.I * (W ^ 3 * kirillovHat t k v) =
          W ^ 2 * ((Complex.I * W) * kirillovHat t k v) := by ring
      rw [hcube, hIW]
      ring
    refine hbase.congr_deriv ?_
    rw [hfour_up]
    have hP0 := hJk_eq k
    have hP1 := hJk_eq (k + 1)
    rw [← hP0, ← hP1]
    dsimp [s]
    field_simp [hvc, hW]
    ring
  · have hxd3_dn : (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) =
        fun x : ℝ => ((-Complex.I) * kirillovD3 t k x + (-2 - s - (k : ℂ)) * kirillovD2 t k x) +
          ((k : ℂ) - s) * kirillovD2 t (k - 1) x := by
      ext x
      have hL := deriv3_linear_mul_kirillovG t k Complex.I x
      have hR1 : deriv (fun y : ℝ => ((y : ℂ) + Complex.I) * kirillovG t k y) =
          fun y : ℝ => ((k : ℂ) - s) * kirillovG t (k - 1) y +
            (1 - s - (k : ℂ)) * kirillovG t k y :=
        funext fun y => ((target3_kirillov_whittaker_strip_bounds.2.1 t k y).2).deriv
      have hR2 : deriv (deriv (fun y : ℝ => ((y : ℂ) + Complex.I) * kirillovG t k y)) =
          fun y : ℝ => ((k : ℂ) - s) * kirillovD1 t (k - 1) y +
            (1 - s - (k : ℂ)) * kirillovD1 t k y := by
        rw [hR1]
        exact funext fun y => (((hasDerivAt_kirillovG_D1 t (k - 1) y).const_mul ((k : ℂ) - s)).add
          ((hasDerivAt_kirillovG_D1 t k y).const_mul (1 - s - (k : ℂ)))).deriv
      have hR3 : deriv (deriv (deriv (fun y : ℝ => ((y : ℂ) + Complex.I) * kirillovG t k y))) x =
          ((k : ℂ) - s) * kirillovD2 t (k - 1) x + (1 - s - (k : ℂ)) * kirillovD2 t k x := by
        rw [hR2]
        exact (((hasDerivAt_kirillovD1_D2 t (k - 1) x).const_mul ((k : ℂ) - s)).add
          ((hasDerivAt_kirillovD1_D2 t k x).const_mul (1 - s - (k : ℂ)))).deriv
      rw [hR3] at hL
      linear_combination -hL
    have hfour_dn : FourierTransform.fourier (fun x : ℝ => (x : ℂ) * kirillovD3 t k x) v =
        W ^ 2 * ((2 * (Real.pi : ℂ) * (v : ℂ) - 2 - s - (k : ℂ)) * kirillovHat t k v +
          ((k : ℂ) - s) * kirillovHat t (k - 1) v) := by
      have hint_a : Integrable (fun x : ℝ => (-Complex.I) * kirillovD3 t k x) :=
        (kirillovD3_integrable t k).const_mul (-Complex.I)
      have hint_b : Integrable (fun x : ℝ => (-2 - s - (k : ℂ)) * kirillovD2 t k x) :=
        (kirillovD2_integrable t k).const_mul (-2 - s - (k : ℂ))
      have hint_ab : Integrable (fun x : ℝ => (-Complex.I) * kirillovD3 t k x +
          (-2 - s - (k : ℂ)) * kirillovD2 t k x) := hint_a.add hint_b
      have hint_c : Integrable (fun x : ℝ => ((k : ℂ) - s) * kirillovD2 t (k - 1) x) :=
        (kirillovD2_integrable t (k - 1)).const_mul ((k : ℂ) - s)
      rw [hxd3_dn, fourier_add_apply hint_ab hint_c, fourier_add_apply hint_a hint_b,
        fourier_const_mul_apply, fourier_const_mul_apply, fourier_const_mul_apply,
        fourier_kirillovD3_eq t k hv, fourier_kirillovD2_eq t k hv,
        fourier_kirillovD2_eq t (k - 1) hv]
      change (-Complex.I) * (W ^ 3 * kirillovHat t k v) +
          (-2 - s - (k : ℂ)) * (W ^ 2 * kirillovHat t k v) +
          ((k : ℂ) - s) * (W ^ 2 * kirillovHat t (k - 1) v) = _
      have hcube : (-Complex.I) * (W ^ 3 * kirillovHat t k v) =
          W ^ 2 * (-(Complex.I * W) * kirillovHat t k v) := by ring
      rw [hcube, hIW]
      ring
    refine hbase.congr_deriv ?_
    rw [hfour_dn]
    have hP0 := hJk_eq k
    have hPm1 := hJk_eq (k - 1)
    rw [← hP0, ← hPm1]
    dsimp [s]
    field_simp [hvc, hW]
    ring

/-! ### Private helpers: elementary summation, telescoping, and Cauchy–Schwarz band bounds -/

private lemma log_le_inv_mul_rpow {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    Real.log t ≤ (1 / α) * t ^ α := by
  have hpos : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have h1 : Real.log (t ^ α) ≤ t ^ α - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow ht α] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]
  linarith

private lemma one_le_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have he : Real.exp 1 ≤ t := le_trans Real.exp_one_lt_d9.le (by linarith)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he

private lemma sum_Icc_neg_to_pos (f : ℤ → ℝ) (hf0 : f 0 = 0) (K : ℕ) :
    ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n =
      (∑ r ∈ Finset.Icc 1 K, f (r : ℤ)) + (∑ r ∈ Finset.Icc 1 K, f (-(r : ℤ))) := by
  induction K with
  | zero => simp [hf0]
  | succ K ih =>
    have hIccZ : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ))
          (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnot1 : (-((K + 1 : ℕ) : ℤ)) ∉
        insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hnot2 : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hIccN : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotN : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIccZ, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hIccN,
      Finset.sum_insert hnotN, Finset.sum_insert hnotN]
    ring

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s ∪ t, g x ≤ (∑ x ∈ s, g x) + (∑ x ∈ t, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_union, Finset.sum_insert ha]
    by_cases hmem : a ∈ s ∪ t
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg a, ih]
    · rw [Finset.sum_insert hmem]
      linarith [ih]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hg).trans (by linarith [ih])

private lemma sum_Ioc_inv_pred_mul_le_one (X K : ℕ) (hX : 1 ≤ X) :
    ∑ r ∈ Finset.Ioc X K, (1 : ℝ) / (((r - 1 : ℕ) : ℝ) * (r : ℝ)) ≤ 1 := by
  suffices h : ∑ r ∈ Finset.Ioc X K, (1 : ℝ) / (((r - 1 : ℕ) : ℝ) * (r : ℝ)) ≤
      1 / (X : ℝ) - if X ≤ K then 1 / (K : ℝ) else 1 / (X : ℝ) by
    split_ifs at h with hXK
    · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have h1 : 1 / (X : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hXpos, one_mul]
        exact hX1
      have h2 : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
      linarith
    · linarith
  induction K with
  | zero =>
    have hnot : ¬ (X ≤ 0) := by omega
    simp [hnot]
  | succ K ih =>
    by_cases hXK : X ≤ K
    · have hIoc : Finset.Ioc X (K + 1) = insert (K + 1) (Finset.Ioc X K) := by
        ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : K + 1 ∉ Finset.Ioc X K := by simp
      rw [hIoc, Finset.sum_insert hnotmem]
      simp only [hXK, ↓reduceIte] at ih
      have hXK' : X ≤ K + 1 := by omega
      simp only [hXK', ↓reduceIte, Nat.add_sub_cancel]
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hsplit : (1 : ℝ) / ((K : ℝ) * ((K + 1 : ℕ) : ℝ)) =
          1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
        field_simp [hKpos.ne', hK1pos.ne']
        push_cast
        ring
      linarith
    · have hempty : Finset.Ioc X (K + 1) = ∅ := by
        ext r; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]
      split_ifs with h1
      · have heq : X = K + 1 := by omega
        subst heq; linarith
      · linarith

private lemma sum_Icc_inv_sqrt_le (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot]
    let s₁ := Real.sqrt ((M + 1 : ℕ) : ℝ)
    let s₀ := Real.sqrt (M : ℝ)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs₀_le : s₀ ≤ s₁ := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)
    have hs₁_sq : s₁ ^ 2 = (M : ℝ) + 1 := by
      dsimp [s₁]
      rw [Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hs₀_sq : s₀ ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
    have hstep : 1 / s₁ ≤ 2 * (s₁ - s₀) := by
      rw [div_le_iff₀ hs₁_pos]
      nlinarith [sq_nonneg (s₁ - s₀), hs₁_sq, hs₀_sq, hs₀_le]
    linarith

private lemma continuousOn_kirillovJ (t : ℝ) (k : ℤ) :
    ContinuousOn (kirillovJ t k) ({0}ᶜ) := by
  have hcont_fd : Continuous (FourierTransform.fourier (kirillovD1 t k)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr (kirillovD1_integrable t k))]
    exact BoundedContinuousFunction.continuous _
  have hcont_denom : ContinuousOn (fun v : ℝ => 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I) ({0}ᶜ) :=
    (by fun_prop : Continuous (fun v : ℝ => 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I)).continuousOn
  have hne_denom : ∀ v ∈ ({0}ᶜ : Set ℝ), 2 * (Real.pi : ℂ) * (v : ℂ) * Complex.I ≠ 0 := by
    intro v hv
    have hv0 : v ≠ 0 := hv
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hv0)) Complex.I_ne_zero
  have hcont_hat : ContinuousOn (kirillovHat t k) ({0}ᶜ) :=
    ((hcont_denom.inv₀ hne_denom).mul hcont_fd.continuousOn).congr
      (fun v hv => kirillovHat_eq_fourier_D1 t k hv)
  have hcont_sqrt : ContinuousOn (fun v : ℝ => ((Real.sqrt |v| : ℝ) : ℂ)) ({0}ᶜ) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_abs)).continuousOn
  have hcont_log : ContinuousOn (fun v : ℝ => ((Real.log v : ℝ) : ℂ)) ({0}ᶜ) :=
    Complex.continuous_ofReal.comp_continuousOn Real.continuousOn_log
  have hcont_exp : ContinuousOn
      (fun v : ℝ => Complex.exp (-(t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I)) ({0}ᶜ) := by
    simp_rw [Real.log_abs]
    exact Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hcont_log).mul continuousOn_const)
  exact ((hcont_sqrt.mul hcont_exp).mul hcont_hat).congr fun v hv => by
    unfold kirillovJ
    exact if_neg hv

private def absBand (A B : ℝ) : Set ℝ :=
  {v : ℝ | A ≤ |v| ∧ |v| ≤ B}

private lemma measurableSet_absBand (A B : ℝ) : MeasurableSet (absBand A B) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

private lemma single_kirillovJ_L2_band_le
    {t a b Y R : ℝ} (k : ℤ) (ht : 3 ≤ t) (ha : 0 < a) (hab : a < b) (hY : 0 < Y) (hR : R ≠ 0) :
    let I := Set.Icc (a * Y) (b * Y)
    let F : ℝ → ℝ := fun y => ‖kirillovJ t k (R * y)‖ / Real.sqrt y
    MemLp F 2 (volume.restrict I) ∧
      ∫ y in I, F y ^ 2 ≤
        ∫ v in absBand (|R| * a * Y) (|R| * b * Y), ‖kirillovJ t k v‖ ^ 2 / |v| := by
  intro I F
  have haY : 0 < a * Y := mul_pos ha hY
  have hcont_F : ContinuousOn F I := by
    have hmul_cont : ContinuousOn (fun y : ℝ => R * y) I :=
      (continuous_const.mul continuous_id).continuousOn
    have hmaps : Set.MapsTo (fun y : ℝ => R * y) I ({0}ᶜ) := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le haY hy.1
      exact mul_ne_zero hR hy_pos.ne'
    have hJ : ContinuousOn (fun y : ℝ => ‖kirillovJ t k (R * y)‖) I :=
      ((continuousOn_kirillovJ t k).comp hmul_cont hmaps).norm
    exact hJ.div Real.continuous_sqrt.continuousOn fun y hy =>
      (Real.sqrt_pos.mpr (lt_of_lt_of_le haY hy.1)).ne'
  have hmem : MemLp F 2 (volume.restrict I) :=
    (memLp_two_iff_integrable_sq (hcont_F.aestronglyMeasurable measurableSet_Icc)).mpr
      (hcont_F.pow 2).integrableOn_Icc
  refine ⟨hmem, ?_⟩
  let S := absBand (|R| * a * Y) (|R| * b * Y)
  let g : ℝ → ℝ := fun v => ‖kirillovJ t k v‖ ^ 2 / |v|
  have hS_meas : MeasurableSet S := measurableSet_absBand _ _
  have hg_int : Integrable g volume := kirillovJ_sq_div_abs_integrable t k ht
  have hS_int : Integrable (S.indicator g) volume := hg_int.indicator hS_meas
  have hcomp_int : Integrable (fun y : ℝ => S.indicator g (R * y)) volume :=
    hS_int.comp_mul_left' hR
  have h_eq_on : ∀ y ∈ I, F y ^ 2 = |R| * S.indicator g (R * y) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le haY hy.1
    have hRy_mem : R * y ∈ S := by
      dsimp [S, absBand]
      rw [abs_mul, abs_of_pos hy_pos]
      have hR_pos : 0 ≤ |R| := abs_nonneg R
      constructor
      · calc |R| * a * Y = |R| * (a * Y) := by ring
          _ ≤ |R| * y := mul_le_mul_of_nonneg_left hy.1 hR_pos
      · calc |R| * y ≤ |R| * (b * Y) := mul_le_mul_of_nonneg_left hy.2 hR_pos
          _ = |R| * b * Y := by ring
    rw [Set.indicator_of_mem hRy_mem]
    dsimp [F, g]
    rw [div_pow, Real.sq_sqrt hy_pos.le, abs_mul, abs_of_pos hy_pos]
    have hR_abs : |R| ≠ 0 := abs_ne_zero.mpr hR
    field_simp [hR_abs, hy_pos.ne']
  calc ∫ y in I, F y ^ 2
      = ∫ y in I, |R| * S.indicator g (R * y) :=
        setIntegral_congr_fun measurableSet_Icc h_eq_on
    _ = |R| * ∫ y in I, S.indicator g (R * y) := integral_const_mul _ _
    _ ≤ |R| * ∫ y : ℝ, S.indicator g (R * y) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_le_integral hcomp_int ?_) (abs_nonneg R)
        exact Eventually.of_forall fun y =>
          Set.indicator_nonneg (fun v _ => by positivity) (R * y)
    _ = |R| * (|R⁻¹| * ∫ v : ℝ, S.indicator g v) := by
        rw [Measure.integral_comp_mul_left, smul_eq_mul]
    _ = ∫ v : ℝ, S.indicator g v := by
        rw [← mul_assoc, ← abs_mul, mul_inv_cancel₀ hR, abs_one, one_mul]
    _ = ∫ v in S, g v := integral_indicator hS_meas

private lemma single_shifted_integral_le
    {t L a b Y R₁ R₂ : ℝ} (k₁ k₂ : ℤ) (ht : 3 ≤ t) (hL : 0 < L)
    (ha : 0 < a) (hab : a < b) (hY : 0 < Y) (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) :
    ∫ y in Set.Icc (a * Y) (b * Y),
      (Real.pi / (6 * L)) * ‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖ / y ^ 2 ≤
      (Real.pi / (6 * a * Y * L)) *
        Real.sqrt (∫ v in absBand (|R₁| * a * Y) (|R₁| * b * Y), ‖kirillovJ t k₁ v‖ ^ 2 / |v|) *
        Real.sqrt (∫ v in absBand (|R₂| * a * Y) (|R₂| * b * Y), ‖kirillovJ t k₂ v‖ ^ 2 / |v|) := by
  let I := Set.Icc (a * Y) (b * Y)
  let F₁ : ℝ → ℝ := fun y => ‖kirillovJ t k₁ (R₁ * y)‖ / Real.sqrt y
  let F₂ : ℝ → ℝ := fun y => ‖kirillovJ t k₂ (R₂ * y)‖ / Real.sqrt y
  have haY : 0 < a * Y := mul_pos ha hY
  rcases single_kirillovJ_L2_band_le k₁ ht ha hab hY hR₁ with ⟨hmem₁, hband₁⟩
  rcases single_kirillovJ_L2_band_le k₂ ht ha hab hY hR₂ with ⟨hmem₂, hband₂⟩
  have hcont₁ : ContinuousOn F₁ I := by
    have hmaps : Set.MapsTo (fun y : ℝ => R₁ * y) I ({0}ᶜ) := fun y hy =>
      mul_ne_zero hR₁ (lt_of_lt_of_le haY hy.1).ne'
    exact (((continuousOn_kirillovJ t k₁).comp (continuous_const.mul continuous_id).continuousOn
      hmaps).norm).div Real.continuous_sqrt.continuousOn fun y hy =>
        (Real.sqrt_pos.mpr (lt_of_lt_of_le haY hy.1)).ne'
  have hcont₂ : ContinuousOn F₂ I := by
    have hmaps : Set.MapsTo (fun y : ℝ => R₂ * y) I ({0}ᶜ) := fun y hy =>
      mul_ne_zero hR₂ (lt_of_lt_of_le haY hy.1).ne'
    exact (((continuousOn_kirillovJ t k₂).comp (continuous_const.mul continuous_id).continuousOn
      hmaps).norm).div Real.continuous_sqrt.continuousOn fun y hy =>
        (Real.sqrt_pos.mpr (lt_of_lt_of_le haY hy.1)).ne'
  have hcont_lhs : ContinuousOn
      (fun y : ℝ => (Real.pi / (6 * L)) * ‖kirillovJ t k₁ (R₁ * y)‖ *
        ‖kirillovJ t k₂ (R₂ * y)‖ / y ^ 2) I := by
    have hmaps₁ : Set.MapsTo (fun y : ℝ => R₁ * y) I ({0}ᶜ) := fun y hy =>
      mul_ne_zero hR₁ (lt_of_lt_of_le haY hy.1).ne'
    have hmaps₂ : Set.MapsTo (fun y : ℝ => R₂ * y) I ({0}ᶜ) := fun y hy =>
      mul_ne_zero hR₂ (lt_of_lt_of_le haY hy.1).ne'
    exact (((continuousOn_const.mul
      (((continuousOn_kirillovJ t k₁).comp (continuous_const.mul continuous_id).continuousOn
        hmaps₁).norm)).mul
      (((continuousOn_kirillovJ t k₂).comp (continuous_const.mul continuous_id).continuousOn
        hmaps₂).norm))).div (continuousOn_id.pow 2) fun y hy =>
          pow_ne_zero 2 (lt_of_lt_of_le haY hy.1).ne'
  have hcont_rhs : ContinuousOn
      (fun y : ℝ => (Real.pi / (6 * a * Y * L)) * (F₁ y * F₂ y)) I :=
    continuousOn_const.mul (hcont₁.mul hcont₂)
  have hpt : ∀ y ∈ I,
      (Real.pi / (6 * L)) * ‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖ / y ^ 2 ≤
        (Real.pi / (6 * a * Y * L)) * (F₁ y * F₂ y) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le haY hy.1
    dsimp [F₁, F₂]
    have hprod_F : (‖kirillovJ t k₁ (R₁ * y)‖ / Real.sqrt y) *
          (‖kirillovJ t k₂ (R₂ * y)‖ / Real.sqrt y) =
        (‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖) / y := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hy_pos.le]
    rw [hprod_F]
    have hinv : 1 / y ≤ 1 / (a * Y) :=
      one_div_le_one_div_of_le haY hy.1
    have hnum_nn : 0 ≤ (Real.pi / (6 * L)) *
        (‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖) / y := by positivity
    calc (Real.pi / (6 * L)) * ‖kirillovJ t k₁ (R₁ * y)‖ *
            ‖kirillovJ t k₂ (R₂ * y)‖ / y ^ 2
        = ((Real.pi / (6 * L)) *
            (‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖) / y) * (1 / y) := by ring
      _ ≤ ((Real.pi / (6 * L)) *
            (‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖) / y) * (1 / (a * Y)) :=
          mul_le_mul_of_nonneg_left hinv hnum_nn
      _ = (Real.pi / (6 * a * Y * L)) *
            ((‖kirillovJ t k₁ (R₁ * y)‖ * ‖kirillovJ t k₂ (R₂ * y)‖) / y) := by
          field_simp [ha.ne', hY.ne', hL.ne', hy_pos.ne']
  have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict I) (f := F₁) (g := F₂)
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun y => by dsimp [F₁]; positivity)
    (Eventually.of_forall fun y => by dsimp [F₂]; positivity)
    (by rw [hof2]; exact hmem₁) (by rw [hof2]; exact hmem₂)
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  calc ∫ y in I, (Real.pi / (6 * L)) * ‖kirillovJ t k₁ (R₁ * y)‖ *
          ‖kirillovJ t k₂ (R₂ * y)‖ / y ^ 2
      ≤ ∫ y in I, (Real.pi / (6 * a * Y * L)) * (F₁ y * F₂ y) :=
        setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc
          measurableSet_Icc hpt
    _ = (Real.pi / (6 * a * Y * L)) * ∫ y in I, F₁ y * F₂ y := integral_const_mul _ _
    _ ≤ (Real.pi / (6 * a * Y * L)) *
          (Real.sqrt (∫ y in I, F₁ y ^ 2) * Real.sqrt (∫ y in I, F₂ y ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (Real.pi / (6 * a * Y * L)) *
          (Real.sqrt (∫ v in absBand (|R₁| * a * Y) (|R₁| * b * Y), ‖kirillovJ t k₁ v‖ ^ 2 / |v|) *
           Real.sqrt (∫ v in absBand (|R₂| * a * Y) (|R₂| * b * Y), ‖kirillovJ t k₂ v‖ ^ 2 / |v|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (Real.sqrt_le_sqrt hband₁) (Real.sqrt_le_sqrt hband₂)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

private lemma dyadic_band_overlap_sum
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ v, 0 ≤ g v) (s : Finset ℕ) :
    ∑ m ∈ s, ∫ v in absBand (((2 ^ m : ℕ) : ℝ) * α) (((2 ^ m : ℕ) : ℝ) * β), g v ≤
      (β / α) * ∫ v : ℝ, g v := by
  classical
  let S : ℕ → Set ℝ := fun m => absBand (((2 ^ m : ℕ) : ℝ) * α) (((2 ^ m : ℕ) : ℝ) * β)
  have hS_meas : ∀ m, MeasurableSet (S m) := fun _ => measurableSet_absBand _ _
  have h_ind : ∀ m, ∫ v in S m, g v = ∫ v : ℝ, (S m).indicator g v :=
    fun m => (integral_indicator (hS_meas m)).symm
  change ∑ m ∈ s, ∫ v in S m, g v ≤ _
  simp_rw [h_ind]
  rw [← integral_finset_sum s (fun m _ => hg_int.indicator (hS_meas m)), ← integral_const_mul]
  refine integral_mono (integrable_finset_sum s (fun m _ => hg_int.indicator (hS_meas m)))
    (hg_int.const_mul (β / α)) fun v => ?_
  have hsum_card : ∑ m ∈ s, (S m).indicator g v =
      (((s.filter (fun m => v ∈ S m)).card : ℕ) : ℝ) * g v := by
    simp_rw [Set.indicator]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_card]
  refine mul_le_mul_of_nonneg_right ?_ (hg_nn v)
  let F := s.filter (fun m => v ∈ S m)
  by_cases hF : F.Nonempty
  · let m₀ := F.min' hF
    let m₁ := F.max' hF
    have hm₀_mem : m₀ ∈ F := F.min'_mem hF
    have hm₁_mem : m₁ ∈ F := F.max'_mem hF
    have hm₀₁ : m₀ ≤ m₁ := F.min'_le_max' hF
    have hsub : F ⊆ Finset.Icc m₀ m₁ := fun m hm =>
      Finset.mem_Icc.mpr ⟨F.min'_le m hm, F.le_max' m hm⟩
    have hcard : F.card ≤ (m₁ - m₀) + 1 := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    have hv₀ : |v| ≤ ((2 ^ m₀ : ℕ) : ℝ) * β := (Finset.mem_filter.mp hm₀_mem).2.2
    have hv₁ : ((2 ^ m₁ : ℕ) : ℝ) * α ≤ |v| := (Finset.mem_filter.mp hm₁_mem).2.1
    have hineq : ((2 ^ m₁ : ℕ) : ℝ) * α ≤ ((2 ^ m₀ : ℕ) : ℝ) * β := hv₁.trans hv₀
    have hpow_split : ((2 ^ m₁ : ℕ) : ℝ) = ((2 ^ m₀ : ℕ) : ℝ) * ((2 ^ (m₁ - m₀) : ℕ) : ℝ) := by
      have hm_eq : m₁ = m₀ + (m₁ - m₀) := (Nat.add_sub_of_le hm₀₁).symm
      conv_lhs => rw [hm_eq, pow_add]
      push_cast
      rfl
    rw [hpow_split] at hineq
    have hp₀_pos : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
    have hpow_le : ((2 ^ (m₁ - m₀) : ℕ) : ℝ) ≤ β / α := by
      rw [le_div_iff₀ hα]
      nlinarith
    have hd_lt : (m₁ - m₀) + 1 ≤ 2 ^ (m₁ - m₀) := (m₁ - m₀).lt_two_pow_self
    calc (F.card : ℝ) ≤ (((m₁ - m₀) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ ((2 ^ (m₁ - m₀) : ℕ) : ℝ) := by exact_mod_cast hd_lt
      _ ≤ β / α := hpow_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    change (F.card : ℝ) ≤ β / α
    rw [hF, Finset.card_empty, Nat.cast_zero]
    have hβ : 0 < β := lt_of_lt_of_le hα hαβ
    positivity

set_option maxHeartbeats 600000 in
private lemma maass_positive_r_shifted_sum_bound
    (inp : PublishedAutomorphicInputs) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {C_low C_hf8 : ℝ} (_hC_low : 0 < C_low) (_hC_hf8 : 0 < C_hf8)
    (h_low : ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V → V ≤ t + |(k : ℝ)| →
      ∫ v in Set.Icc (-V) V, ‖kirillovJ t k v‖ ^ 2 / |v| ≤
        C_low * (max 1 V / (t + |(k : ℝ)|)) ^ ((1 : ℝ) / 6))
    (h_hf8 : ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V →
      ∫ v in {v : ℝ | V ≤ |v|}, ‖kirillovJ t k v‖ ^ 2 / |v| ≤
        C_hf8 * ((1 + t + |(k : ℝ)|) / V) ^ 16)
    (φ : HeckeMaassForm) (Y Z : ℝ) (k d h' : ℤ) (K : ℕ)
    (hT_b : (10200 * b + 1) ^ 2 ≤ φ.t) (hT_800 : (800 : ℝ) ^ 10 ≤ φ.t)
    (hZ : 0 ≤ Z)
    (hY_lo : (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ Y)
    (hY_hi : Y ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2))
    (hk : |(k : ℝ)| ≤ φ.t ^ 2)
    (hh'_lo : 1 ≤ |h'|)
    (hh'_hi : (|h'| : ℝ) ≤ (Real.log φ.t) ^ 2)
    (hZ_hyp : ∀ (m : ℕ),
      let N : ℕ := 2 ^ m
      φ.t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ φ.t ^ 3 →
      (1 / ((N : ℝ) * inp.L_ad_maass φ)) *
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h'),
          |φ.heckeEig n * φ.heckeEig ((n : ℤ) + h').toNat| ≤ Z) :
    let C₁ := (Real.pi / (6 * a)) * inp.C_HL * C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) *
      (6 * Real.sqrt 102 * inp.C_tho ^ 2) * (150 : ℝ) ^ 5
    let C₂ := (Real.sqrt 2 * Real.pi / (6 * a)) * ((8 * b / a) * Real.pi)
    let C₃ := (Real.pi / (6 * a)) * inp.C_HL * inp.C_tho ^ 2 * Real.sqrt Real.pi *
      Real.sqrt C_hf8 * (768 / a) ^ 8 * 256
    ∑ r ∈ Finset.Icc 1 K,
      (if (r : ℤ) + h' = 0 then (0 : ℝ) else
        (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').natAbs| /
          Real.sqrt ((r : ℝ) * (((r : ℤ) + h').natAbs : ℝ))) *
        (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
        Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
          ‖kirillovJ φ.t k v‖ ^ 2 / |v|) *
        Real.sqrt (∫ v in absBand ((((r : ℤ) + h').natAbs : ℝ) * a * Y)
            ((((r : ℤ) + h').natAbs : ℝ) * b * Y),
          ‖kirillovJ φ.t (k + d) v‖ ^ 2 / |v|)) ≤
      (C₂ * Z + (C₁ + C₃) * (Real.log φ.t) ^ (-3 : ℤ)) / Y := by
  have _ := hh'_lo
  intro C₁ C₂ C₃
  let t := φ.t
  let L := inp.L_ad_maass φ
  have ht : 3 ≤ t := φ.ht
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hL : 0 < L := inp.L_ad_maass_pos φ
  have hb : 0 < b := ha.trans hab
  have hlog1 : 1 ≤ Real.log t := one_le_log_of_three_le ht
  have hlog_pos : 0 < Real.log t := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog_pos _) hY_lo
  have hY_le_sq : Y ≤ (Real.log t) ^ 2 := by
    calc Y ≤ (Real.log t) ^ ((3 : ℝ) / 2) := hY_hi
      _ ≤ (Real.log t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
      _ = (Real.log t) ^ 2 := Real.rpow_two _
  have hinvY_le_sq : 1 / Y ≤ (Real.log t) ^ 2 := by
    have hlo2 : ((Real.log t) ^ 2)⁻¹ ≤ Y := by
      calc ((Real.log t) ^ 2)⁻¹ = (Real.log t) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
        _ ≤ (Real.log t) ^ (-(3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ ≤ Y := hY_lo
    rw [div_le_iff₀ hY_pos]
    have hsq_pos : (0 : ℝ) < (Real.log t) ^ 2 := by positivity
    calc (1 : ℝ) = ((Real.log t) ^ 2) * ((Real.log t) ^ 2)⁻¹ :=
          (mul_inv_cancel₀ hsq_pos.ne').symm
      _ ≤ (Real.log t) ^ 2 * Y := mul_le_mul_of_nonneg_left hlo2 hsq_pos.le
  have hlog_sq_100 : (Real.log t) ^ 2 ≤ 100 * t ^ ((1 : ℝ) / 5) := by
    have hl10 : Real.log t ≤ 10 * t ^ ((1 : ℝ) / 10) := by
      simpa using log_le_inv_mul_rpow ht_pos (by norm_num : (0 : ℝ) < 1 / 10)
    calc (Real.log t) ^ 2 ≤ (10 * t ^ ((1 : ℝ) / 10)) ^ 2 :=
          pow_le_pow_left₀ hlog_pos.le hl10 2
      _ = 100 * (t ^ ((1 : ℝ) / 10)) ^ (2 : ℝ) := by
          rw [mul_pow, Real.rpow_two]; norm_num
      _ = 100 * t ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_mul ht_pos.le]; norm_num
  have hlog_sq_half : (Real.log t) ^ 2 ≤ (1 / 2) * t ^ ((1 : ℝ) / 5) := by
    have hl20 : Real.log t ≤ 20 * t ^ ((1 : ℝ) / 20) := by
      simpa using log_le_inv_mul_rpow ht_pos (by norm_num : (0 : ℝ) < 1 / 20)
    have h800 : (800 : ℝ) ≤ t ^ ((1 : ℝ) / 10) := by
      have h1 := Real.rpow_le_rpow (by positivity) hT_800 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have h2 : ((800 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 800 := by
        rw [← Real.rpow_natCast 800 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 800)]
        norm_num
      rwa [h2] at h1
    calc (Real.log t) ^ 2 ≤ (20 * t ^ ((1 : ℝ) / 20)) ^ 2 :=
          pow_le_pow_left₀ hlog_pos.le hl20 2
      _ = 400 * (t ^ ((1 : ℝ) / 20)) ^ (2 : ℝ) := by
          rw [mul_pow, Real.rpow_two]; norm_num
      _ = 400 * t ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_mul ht_pos.le]; norm_num
      _ ≤ (1 / 2) * (t ^ ((1 : ℝ) / 10) * t ^ ((1 : ℝ) / 10)) := by
          have hp : 0 < t ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos ht_pos _
          nlinarith only [h800, hp]
      _ = (1 / 2) * t ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_add ht_pos]; norm_num
  let g : ℕ → ℝ := fun r =>
    if (r : ℤ) + h' = 0 then (0 : ℝ) else
      (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').natAbs| /
        Real.sqrt ((r : ℝ) * (((r : ℤ) + h').natAbs : ℝ))) *
      (Real.pi / (6 * a * Y * L)) *
      Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
        ‖kirillovJ t k v‖ ^ 2 / |v|) *
      Real.sqrt (∫ v in absBand ((((r : ℤ) + h').natAbs : ℝ) * a * Y)
          ((((r : ℤ) + h').natAbs : ℝ) * b * Y),
        ‖kirillovJ t (k + d) v‖ ^ 2 / |v|)
  have hg_nn : ∀ r : ℕ, 0 ≤ g r := by
    intro r
    dsimp [g]
    split_ifs
    · exact le_rfl
    · positivity
  let R_low : ℕ := ⌊2 * t ^ ((1 : ℝ) / 5)⌋₊
  let X : ℕ := ⌊t ^ 3⌋₊
  have hX1 : 1 ≤ X := Nat.le_floor (by push_cast; nlinarith [ht, sq_nonneg t])
  let pMid : ℕ → Prop := fun m =>
    t ^ ((1 : ℝ) / 5) ≤ ((2 ^ m : ℕ) : ℝ) ∧ ((2 ^ m : ℕ) : ℝ) ≤ t ^ 3
  letI : DecidablePred pMid := Classical.decPred pMid
  let MidM : Finset ℕ := (Finset.range (X + 1)).filter pMid
  have hcover : Finset.Icc 1 K ⊆
      Finset.Icc 1 R_low ∪ MidM.biUnion (fun m => Finset.Ioc (2 ^ m) (2 * 2 ^ m)) ∪
        Finset.Ioc X K := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr2
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_Icc]
      refine ⟨le_rfl, Nat.le_floor ?_⟩
      have h1 : (1 : ℝ) ≤ t ^ ((1 : ℝ) / 5) := Real.one_le_rpow ht1 (by norm_num)
      linarith
    · let m := Nat.log 2 (r - 1)
      have hm_lo : 2 ^ m < r := by
        have h1 : 2 ^ m ≤ r - 1 := Nat.pow_log_le_self 2 (by omega : r - 1 ≠ 0)
        omega
      have hm_hi : r ≤ 2 * 2 ^ m := by
        have h1 : r - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (r - 1)
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      by_cases hA : ((2 ^ m : ℕ) : ℝ) < t ^ ((1 : ℝ) / 5)
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        rw [Finset.mem_Icc]
        refine ⟨hr.1, Nat.le_floor ?_⟩
        have hr_le : (r : ℝ) ≤ ((2 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm_hi
        push_cast at hA hr_le ⊢
        linarith
      · push_neg at hA
        by_cases hB : ((2 ^ m : ℕ) : ℝ) ≤ t ^ 3
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨hA, hB⟩⟩,
            Finset.mem_Ioc.mpr ⟨hm_lo, hm_hi⟩⟩
          have h2m_le : 2 ^ m ≤ X := Nat.le_floor hB
          have hm_lt : m < 2 ^ m := m.lt_two_pow_self
          omega
        · push_neg at hB
          apply Finset.mem_union_right
          rw [Finset.mem_Ioc]
          refine ⟨?_, hr.2⟩
          by_contra! hle
          have h1 : (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
          have h2 : (X : ℝ) ≤ t ^ 3 := Nat.floor_le (by positivity)
          have h3 : ((2 ^ m : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hm_lo
          linarith
  have hsplit_all : ∑ r ∈ Finset.Icc 1 K, g r ≤
      (∑ r ∈ Finset.Icc 1 R_low, g r) +
      (∑ m ∈ MidM, ∑ r ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), g r) +
      (∑ r ∈ Finset.Ioc X K, g r) := by
    calc ∑ r ∈ Finset.Icc 1 K, g r
        ≤ ∑ r ∈ Finset.Icc 1 R_low ∪ MidM.biUnion (fun m => Finset.Ioc (2 ^ m) (2 * 2 ^ m)) ∪
            Finset.Ioc X K, g r :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun r _ _ => hg_nn r)
      _ ≤ (∑ r ∈ Finset.Icc 1 R_low ∪ MidM.biUnion (fun m => Finset.Ioc (2 ^ m) (2 * 2 ^ m)),
            g r) + (∑ r ∈ Finset.Ioc X K, g r) :=
          sum_union_le_of_nonneg hg_nn
      _ ≤ (∑ r ∈ Finset.Icc 1 R_low, g r) +
            (∑ r ∈ MidM.biUnion (fun m => Finset.Ioc (2 ^ m) (2 * 2 ^ m)), g r) +
            (∑ r ∈ Finset.Ioc X K, g r) := by
          linarith [sum_union_le_of_nonneg (s := Finset.Icc 1 R_low)
            (t := MidM.biUnion (fun m => Finset.Ioc (2 ^ m) (2 * 2 ^ m))) hg_nn]
      _ ≤ (∑ r ∈ Finset.Icc 1 R_low, g r) +
            (∑ m ∈ MidM, ∑ r ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), g r) +
            (∑ r ∈ Finset.Ioc X K, g r) := by
          linarith [sum_biUnion_le_of_nonneg (s := MidM)
            (t := fun m => Finset.Ioc (2 ^ m) (2 * 2 ^ m)) hg_nn]
  -- Range 1 bound
  have hRange1 : ∑ r ∈ Finset.Icc 1 R_low, g r ≤ C₁ * (Real.log t) ^ (-3 : ℤ) / Y := by
    let V₁ : ℝ := 102 * b * t ^ ((1 : ℝ) / 5) * Y
    have hV₁_pos : 0 < V₁ := by positivity
    have hV₁_le_t : V₁ ≤ t := by
      have h1 : V₁ ≤ 10200 * b * t ^ ((2 : ℝ) / 5) := by
        calc V₁ = 102 * b * t ^ ((1 : ℝ) / 5) * Y := rfl
          _ ≤ 102 * b * t ^ ((1 : ℝ) / 5) * (100 * t ^ ((1 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left (hY_le_sq.trans hlog_sq_100) (by positivity)
          _ = 10200 * b * (t ^ ((1 : ℝ) / 5) * t ^ ((1 : ℝ) / 5)) := by ring
          _ = 10200 * b * t ^ ((2 : ℝ) / 5) := by
              rw [← Real.rpow_add ht_pos]; norm_num
      have h2 : 10200 * b ≤ t ^ ((3 : ℝ) / 5) := by
        calc 10200 * b ≤ 10200 * b + 1 := by linarith
          _ = Real.sqrt ((10200 * b + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hT_b
          _ = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
          _ ≤ t ^ ((3 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      calc V₁ ≤ 10200 * b * t ^ ((2 : ℝ) / 5) := h1
        _ ≤ t ^ ((3 : ℝ) / 5) * t ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = t := by rw [← Real.rpow_add ht_pos]; norm_num
    have hlow_k : ∫ v in Set.Icc (-V₁) V₁, ‖kirillovJ t k v‖ ^ 2 / |v| ≤
        C_low * (max 1 V₁ / t) ^ ((1 : ℝ) / 6) := by
      have h1 := h_low t k V₁ ht hV₁_pos (by linarith [abs_nonneg (k : ℝ)])
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ _hC_low.le)
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact div_le_div_of_nonneg_left (by positivity) ht_pos (by linarith [abs_nonneg (k : ℝ)])
    have hlow_kd : ∫ v in Set.Icc (-V₁) V₁, ‖kirillovJ t (k + d) v‖ ^ 2 / |v| ≤
        C_low * (max 1 V₁ / t) ^ ((1 : ℝ) / 6) := by
      have h1 := h_low t (k + d) V₁ ht hV₁_pos (by linarith [abs_nonneg ((k + d : ℤ) : ℝ)])
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ _hC_low.le)
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact div_le_div_of_nonneg_left (by positivity) ht_pos
        (by linarith [abs_nonneg ((k + d : ℤ) : ℝ)])
    let B_low := C_low * (max 1 V₁ / t) ^ ((1 : ℝ) / 6)
    have hB_low_nn : 0 ≤ B_low := by dsimp [B_low]; positivity
    have hRlow_le : (R_low : ℝ) ≤ 2 * t ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    have hh'_abs_le : (h'.natAbs : ℝ) ≤ (Real.log t) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hh'_hi
    have hterm1 : ∀ r ∈ Finset.Icc 1 R_low,
        g r ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * B_low) *
          ((1 / Real.sqrt (r : ℝ)) +
            (if (r : ℤ) + h' = 0 then 0 else 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ))) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      dsimp [g]
      split_ifs with h0
      · positivity
      · let s := ((r : ℤ) + h').natAbs
        have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h0)
        have hr_le_102 : (r : ℝ) ≤ 102 * t ^ ((1 : ℝ) / 5) := by
          have hr_le_R : (r : ℝ) ≤ (R_low : ℝ) := by exact_mod_cast hr.2
          have hp : 0 < t ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos ht_pos _
          linarith
        have hs_le_102 : (s : ℝ) ≤ 102 * t ^ ((1 : ℝ) / 5) := by
          have hs_eq : (s : ℝ) = |(r : ℝ) + (h' : ℝ)| := by
            dsimp [s]
            rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_natCast]
          have hh_abs : |(h' : ℝ)| ≤ (Real.log t) ^ 2 := hh'_hi
          have hr_le_R : (r : ℝ) ≤ (R_low : ℝ) := by exact_mod_cast hr.2
          calc (s : ℝ) = |(r : ℝ) + (h' : ℝ)| := hs_eq
            _ ≤ |(r : ℝ)| + |(h' : ℝ)| := abs_add_le _ _
            _ = (r : ℝ) + |(h' : ℝ)| := by rw [abs_of_nonneg (by positivity)]
            _ ≤ 2 * t ^ ((1 : ℝ) / 5) + 100 * t ^ ((1 : ℝ) / 5) :=
                add_le_add (hr_le_R.trans hRlow_le) (hh_abs.trans hlog_sq_100)
            _ = 102 * t ^ ((1 : ℝ) / 5) := by ring
        have hband_r : ∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
            ‖kirillovJ t k v‖ ^ 2 / |v| ≤ B_low := by
          have hsub : absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y) ⊆ Set.Icc (-V₁) V₁ := by
            intro v hv
            have hv2 : |v| ≤ V₁ := hv.2.trans (by
              dsimp [V₁]
              calc (r : ℝ) * b * Y ≤ (102 * t ^ ((1 : ℝ) / 5)) * b * Y := by
                    gcongr
                _ = 102 * b * t ^ ((1 : ℝ) / 5) * Y := by ring)
            exact abs_le.mp hv2
          exact (setIntegral_mono_set
            (kirillovJ_sq_div_abs_integrable t k ht).integrableOn
            (Eventually.of_forall fun v => by positivity)
            hsub.eventuallyLE).trans hlow_k
        have hband_s : ∫ v in absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y),
            ‖kirillovJ t (k + d) v‖ ^ 2 / |v| ≤ B_low := by
          have hsub : absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y) ⊆ Set.Icc (-V₁) V₁ := by
            intro v hv
            have hv2 : |v| ≤ V₁ := hv.2.trans (by
              dsimp [V₁]
              calc (s : ℝ) * b * Y ≤ (102 * t ^ ((1 : ℝ) / 5)) * b * Y := by
                    gcongr
                _ = 102 * b * t ^ ((1 : ℝ) / 5) * Y := by ring)
            exact abs_le.mp hv2
          exact (setIntegral_mono_set
            (kirillovJ_sq_div_abs_integrable t (k + d) ht).integrableOn
            (Eventually.of_forall fun v => by positivity)
            hsub.eventuallyLE).trans hlow_kd
        have hsqrt_prod :
            Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
              ‖kirillovJ t k v‖ ^ 2 / |v|) *
            Real.sqrt (∫ v in absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y),
              ‖kirillovJ t (k + d) v‖ ^ 2 / |v|) ≤ B_low := by
          calc _ ≤ Real.sqrt B_low * Real.sqrt B_low :=
                mul_le_mul (Real.sqrt_le_sqrt hband_r) (Real.sqrt_le_sqrt hband_s)
                  (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = B_low := Real.mul_self_sqrt hB_low_nn
        have hks_aux : ∀ m : ℕ, 1 ≤ m →
            |φ.heckeEig m| / Real.sqrt (m : ℝ) ≤ inp.C_tho * (1 / (m : ℝ) ^ ((1 : ℝ) / 4)) := by
          intro m hm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have h1 := inp.kim_sarnak φ m hm
          have h2 : (m : ℝ) ^ ((1 : ℝ) / 8) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
          have hsq : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (m : ℝ) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hm_pos.le, Real.sqrt_eq_rpow]
            norm_num
          calc |φ.heckeEig m| / Real.sqrt (m : ℝ)
              ≤ (inp.C_tho * (m : ℝ) ^ ((1 : ℝ) / 4)) / ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
                rw [hsq]
                exact div_le_div_of_nonneg_right (h1.trans
                  (mul_le_mul_of_nonneg_left h2 inp.hC_tho.le)) (Real.sqrt_nonneg _)
            _ = inp.C_tho * (1 / (m : ℝ) ^ ((1 : ℝ) / 4)) := by
                have hne : (m : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 :=
                  (Real.rpow_pos_of_pos hm_pos _).ne'
                field_simp [hne]
        have heig : |φ.heckeEig r * φ.heckeEig s| / Real.sqrt ((r : ℝ) * (s : ℝ)) ≤
            inp.C_tho ^ 2 * (1 / Real.sqrt (r : ℝ) + 1 / Real.sqrt (s : ℝ)) := by
          rw [abs_mul, Real.sqrt_mul (by positivity), ← div_mul_div_comm]
          let ur := 1 / (r : ℝ) ^ ((1 : ℝ) / 4)
          let us := 1 / (s : ℝ) ^ ((1 : ℝ) / 4)
          have hur_sq : ur ^ 2 = 1 / Real.sqrt (r : ℝ) := by
            dsimp [ur]
            rw [div_pow, one_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
              Real.sqrt_eq_rpow]
            norm_num
          have hus_sq : us ^ 2 = 1 / Real.sqrt (s : ℝ) := by
            dsimp [us]
            rw [div_pow, one_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
              Real.sqrt_eq_rpow]
            norm_num
          calc (|φ.heckeEig r| / Real.sqrt (r : ℝ)) * (|φ.heckeEig s| / Real.sqrt (s : ℝ))
              ≤ (inp.C_tho * ur) * (inp.C_tho * us) :=
                mul_le_mul (hks_aux r hr.1) (hks_aux s hs1) (by positivity)
                  (by have := inp.hC_tho; dsimp [ur]; positivity)
            _ = inp.C_tho ^ 2 * (ur * us) := by ring
            _ ≤ inp.C_tho ^ 2 * (ur ^ 2 + us ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                nlinarith only [sq_nonneg (ur - us)]
            _ = inp.C_tho ^ 2 * (1 / Real.sqrt (r : ℝ) + 1 / Real.sqrt (s : ℝ)) := by
                rw [hur_sq, hus_sq]
        calc (|φ.heckeEig r * φ.heckeEig s| / Real.sqrt ((r : ℝ) * (s : ℝ))) *
              (Real.pi / (6 * a * Y * L)) *
              Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                ‖kirillovJ t k v‖ ^ 2 / |v|) *
              Real.sqrt (∫ v in absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y),
                ‖kirillovJ t (k + d) v‖ ^ 2 / |v|)
            = (|φ.heckeEig r * φ.heckeEig s| / Real.sqrt ((r : ℝ) * (s : ℝ))) *
                (Real.pi / (6 * a * Y * L)) *
                (Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                  ‖kirillovJ t k v‖ ^ 2 / |v|) *
                Real.sqrt (∫ v in absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y),
                  ‖kirillovJ t (k + d) v‖ ^ 2 / |v|)) := by ring
          _ ≤ (inp.C_tho ^ 2 * (1 / Real.sqrt (r : ℝ) + 1 / Real.sqrt (s : ℝ))) *
                (Real.pi / (6 * a * Y * L)) * B_low :=
              mul_le_mul (mul_le_mul_of_nonneg_right heig (by positivity)) hsqrt_prod
                (by positivity) (by positivity)
          _ = (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * B_low) *
                (1 / Real.sqrt (r : ℝ) + 1 / Real.sqrt (s : ℝ)) := by ring
    let S_max := R_low + h'.natAbs
    have hshift_sum : ∑ r ∈ Finset.Icc 1 R_low,
        (if (r : ℤ) + h' = 0 then (0 : ℝ) else 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ)) ≤
        4 * Real.sqrt (S_max : ℝ) := by
      let P_pos := (Finset.Icc 1 R_low).filter (fun r : ℕ => 0 < (r : ℤ) + h')
      let P_neg := (Finset.Icc 1 R_low).filter (fun r : ℕ => (r : ℤ) + h' < 0)
      have hpt_split : ∀ r ∈ Finset.Icc 1 R_low,
          (if (r : ℤ) + h' = 0 then (0 : ℝ) else 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ)) =
          (if 0 < (r : ℤ) + h' then 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ) else 0) +
          (if (r : ℤ) + h' < 0 then 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ) else 0) := by
        intro r _
        rcases lt_trichotomy ((r : ℤ) + h') 0 with hlt | heq | hgt
        · have h1 : ¬ ((r : ℤ) + h' = 0) := by omega
          have h2 : ¬ (0 < (r : ℤ) + h') := by omega
          simp [hlt, h1, h2]
        · simp [heq]
        · have h1 : ¬ ((r : ℤ) + h' = 0) := by omega
          have h2 : ¬ ((r : ℤ) + h' < 0) := by omega
          simp [hgt, h1, h2]
      rw [Finset.sum_congr rfl hpt_split, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter]
      have hpos_le : ∑ r ∈ P_pos, (1 : ℝ) / Real.sqrt (((r : ℤ) + h').natAbs : ℝ) ≤
          2 * Real.sqrt (S_max : ℝ) := by
        have hinj : ∀ x ∈ P_pos, ∀ y ∈ P_pos,
            ((x : ℤ) + h').natAbs = ((y : ℤ) + h').natAbs → x = y := by
          intro x hx y hy hxy
          have hx0 : 0 < (x : ℤ) + h' := (Finset.mem_filter.mp hx).2
          have hy0 : 0 < (y : ℤ) + h' := (Finset.mem_filter.mp hy).2
          omega
        have hsub : P_pos.image (fun r : ℕ => ((r : ℤ) + h').natAbs) ⊆ Finset.Icc 1 S_max := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
          rcases Finset.mem_filter.mp hr with ⟨hrI, hr0⟩
          rw [Finset.mem_Icc] at hrI ⊢
          dsimp [S_max]
          omega
        rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / Real.sqrt (m : ℝ)) hinj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans
          (sum_Icc_inv_sqrt_le S_max)
      have hneg_le : ∑ r ∈ P_neg, (1 : ℝ) / Real.sqrt (((r : ℤ) + h').natAbs : ℝ) ≤
          2 * Real.sqrt (S_max : ℝ) := by
        have hinj : ∀ x ∈ P_neg, ∀ y ∈ P_neg,
            ((x : ℤ) + h').natAbs = ((y : ℤ) + h').natAbs → x = y := by
          intro x hx y hy hxy
          have hx0 : (x : ℤ) + h' < 0 := (Finset.mem_filter.mp hx).2
          have hy0 : (y : ℤ) + h' < 0 := (Finset.mem_filter.mp hy).2
          omega
        have hsub : P_neg.image (fun r : ℕ => ((r : ℤ) + h').natAbs) ⊆ Finset.Icc 1 S_max := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
          rcases Finset.mem_filter.mp hr with ⟨hrI, hr0⟩
          rw [Finset.mem_Icc] at hrI ⊢
          dsimp [S_max]
          omega
        rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / Real.sqrt (m : ℝ)) hinj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans
          (sum_Icc_inv_sqrt_le S_max)
      linarith
    have hsqrt_sum : (∑ r ∈ Finset.Icc 1 R_low, (1 : ℝ) / Real.sqrt (r : ℝ)) +
        (∑ r ∈ Finset.Icc 1 R_low,
          (if (r : ℤ) + h' = 0 then (0 : ℝ) else 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ))) ≤
        6 * Real.sqrt 102 * t ^ ((1 : ℝ) / 10) := by
      have hSmax_le : (S_max : ℝ) ≤ 102 * t ^ ((1 : ℝ) / 5) := by
        dsimp [S_max]
        push_cast
        linarith [hRlow_le, hh'_abs_le, hlog_sq_100]
      have hRlow_102 : (R_low : ℝ) ≤ 102 * t ^ ((1 : ℝ) / 5) := by
        have hp : 0 < t ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos ht_pos _
        linarith [hRlow_le]
      have hsq_eq : Real.sqrt (102 * t ^ ((1 : ℝ) / 5)) = Real.sqrt 102 * t ^ ((1 : ℝ) / 10) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (t ^ ((1 : ℝ) / 5)),
          ← Real.rpow_mul ht_pos.le]
        norm_num
      calc _ ≤ 2 * Real.sqrt (R_low : ℝ) + 4 * Real.sqrt (S_max : ℝ) :=
            add_le_add (sum_Icc_inv_sqrt_le R_low) hshift_sum
        _ ≤ 2 * Real.sqrt (102 * t ^ ((1 : ℝ) / 5)) +
              4 * Real.sqrt (102 * t ^ ((1 : ℝ) / 5)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRlow_102) (by norm_num))
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSmax_le) (by norm_num))
        _ = 6 * Real.sqrt 102 * t ^ ((1 : ℝ) / 10) := by rw [hsq_eq]; ring
    have hBlow_le : B_low ≤ C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) *
        t ^ (-(2 : ℝ) / 15) * Real.log t := by
      have hlog6 : (Real.log t) ^ 2 ≤ (Real.log t) ^ 6 :=
        pow_le_pow_right₀ hlog1 (by norm_num)
      have hmax_le : max 1 V₁ ≤ (1 + 102 * b) * t ^ ((1 : ℝ) / 5) * (Real.log t) ^ 6 := by
        refine max_le ?_ ?_
        · have ht5 : 1 ≤ t ^ ((1 : ℝ) / 5) := Real.one_le_rpow ht1 (by norm_num)
          have hl6 : 1 ≤ (Real.log t) ^ 6 := one_le_pow₀ hlog1
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ (1 + 102 * b) * t ^ ((1 : ℝ) / 5) * (Real.log t) ^ 6 := by
                refine mul_le_mul (mul_le_mul (by linarith) ht5 zero_le_one (by positivity))
                  hl6 zero_le_one (by positivity)
        · dsimp [V₁]
          refine mul_le_mul ?_ (hY_le_sq.trans hlog6) hY_pos.le (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hdiv_le : max 1 V₁ / t ≤ (1 + 102 * b) * t ^ (-(4 : ℝ) / 5) * (Real.log t) ^ 6 := by
        have hstep1 : max 1 V₁ / t ≤
            ((1 + 102 * b) * t ^ ((1 : ℝ) / 5) * (Real.log t) ^ 6) / t :=
          div_le_div_of_nonneg_right hmax_le ht_pos.le
        calc max 1 V₁ / t
            ≤ ((1 + 102 * b) * t ^ ((1 : ℝ) / 5) * (Real.log t) ^ 6) / t := hstep1
          _ = (1 + 102 * b) * (t ^ ((1 : ℝ) / 5) * t ^ (-1 : ℝ)) * (Real.log t) ^ 6 := by
              rw [Real.rpow_neg ht_pos.le, Real.rpow_one]
              ring
          _ = (1 + 102 * b) * t ^ (-(4 : ℝ) / 5) * (Real.log t) ^ 6 := by
              rw [← Real.rpow_add ht_pos]; norm_num
      dsimp [B_low]
      calc C_low * (max 1 V₁ / t) ^ ((1 : ℝ) / 6)
          ≤ C_low * ((1 + 102 * b) * t ^ (-(4 : ℝ) / 5) * (Real.log t) ^ 6) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)) _hC_low.le
        _ = C_low * ((1 + 102 * b) ^ ((1 : ℝ) / 6) *
              (t ^ (-(4 : ℝ) / 5)) ^ ((1 : ℝ) / 6) *
              ((Real.log t) ^ 6) ^ ((1 : ℝ) / 6)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) * t ^ (-(2 : ℝ) / 15) * Real.log t := by
            rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast (Real.log t) 6,
              ← Real.rpow_mul hlog_pos.le]
            norm_num
            ring
    have hL_inv : 1 / L ≤ inp.C_HL * Real.log t := by
      simpa only [one_div] using inp.hl94_maass φ
    have hlog5 : (Real.log t) ^ 2 * t ^ (-(1 : ℝ) / 30) ≤
        (150 : ℝ) ^ 5 * (Real.log t) ^ (-3 : ℤ) := by
      have hl150 : Real.log t ≤ 150 * t ^ ((1 : ℝ) / 150) := by
        simpa using log_le_inv_mul_rpow ht_pos (by norm_num : (0 : ℝ) < 1 / 150)
      have hp5 : (Real.log t) ^ 5 ≤ (150 : ℝ) ^ 5 * t ^ ((1 : ℝ) / 30) := by
        calc (Real.log t) ^ 5 ≤ (150 * t ^ ((1 : ℝ) / 150)) ^ 5 :=
              pow_le_pow_left₀ hlog_pos.le hl150 5
          _ = (150 : ℝ) ^ 5 * (t ^ ((1 : ℝ) / 150)) ^ (5 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast _ 5]; norm_num
          _ = (150 : ℝ) ^ 5 * t ^ ((1 : ℝ) / 30) := by
              rw [← Real.rpow_mul ht_pos.le]; norm_num
      have hne_l3 : (Real.log t) ^ 3 ≠ 0 := pow_ne_zero 3 hlog_pos.ne'
      have ht30_pos : 0 < t ^ ((1 : ℝ) / 30) := Real.rpow_pos_of_pos ht_pos _
      rw [zpow_neg, zpow_ofNat, neg_div, Real.rpow_neg ht_pos.le]
      calc (Real.log t) ^ 2 * (t ^ ((1 : ℝ) / 30))⁻¹
          = ((Real.log t) ^ 5 * ((Real.log t) ^ 3)⁻¹) * (t ^ ((1 : ℝ) / 30))⁻¹ := by
            field_simp [hne_l3]
        _ ≤ (((150 : ℝ) ^ 5 * t ^ ((1 : ℝ) / 30)) * ((Real.log t) ^ 3)⁻¹) *
              (t ^ ((1 : ℝ) / 30))⁻¹ := by
            gcongr
        _ = (150 : ℝ) ^ 5 * ((Real.log t) ^ 3)⁻¹ := by
            field_simp [ht30_pos.ne']
    calc ∑ r ∈ Finset.Icc 1 R_low, g r
        ≤ ∑ r ∈ Finset.Icc 1 R_low,
            (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * B_low) *
              ((1 / Real.sqrt (r : ℝ)) +
                (if (r : ℤ) + h' = 0 then 0 else 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ))) :=
          Finset.sum_le_sum hterm1
      _ = (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * (1 / L) * B_low) *
            ((∑ r ∈ Finset.Icc 1 R_low, (1 : ℝ) / Real.sqrt (r : ℝ)) +
             (∑ r ∈ Finset.Icc 1 R_low,
               (if (r : ℤ) + h' = 0 then 0 else
                 1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          ring
      _ ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * (inp.C_HL * Real.log t) *
            (C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) * t ^ (-(2 : ℝ) / 15) * Real.log t)) *
            (6 * Real.sqrt 102 * t ^ ((1 : ℝ) / 10)) := by
          have h1_nn : 0 ≤ inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) := by positivity
          have h2_nn : 0 ≤ inp.C_HL * Real.log t := mul_nonneg inp.hC_HL.le hlog_pos.le
          have h3_nn : 0 ≤ C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) * t ^ (-(2 : ℝ) / 15) * Real.log t :=
            mul_nonneg (mul_nonneg (mul_nonneg _hC_low.le (Real.rpow_nonneg (by linarith) _))
              (Real.rpow_nonneg ht_pos.le _)) hlog_pos.le
          have hsum_nn : 0 ≤ (∑ r ∈ Finset.Icc 1 R_low, (1 : ℝ) / Real.sqrt (r : ℝ)) +
              (∑ r ∈ Finset.Icc 1 R_low,
                (if (r : ℤ) + h' = 0 then 0 else
                  1 / Real.sqrt (((r : ℤ) + h').natAbs : ℝ))) :=
            add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          refine mul_le_mul ?_ hsqrt_sum hsum_nn (mul_nonneg (mul_nonneg h1_nn h2_nn) h3_nn)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hL_inv h1_nn) hBlow_le hB_low_nn
            (mul_nonneg h1_nn h2_nn)
      _ = ((Real.pi / (6 * a)) * inp.C_HL * C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) *
            (6 * Real.sqrt 102 * inp.C_tho ^ 2) / Y) *
            ((Real.log t) ^ 2 * (t ^ ((1 : ℝ) / 10) * t ^ (-(2 : ℝ) / 15))) := by
          field_simp [ha.ne', hY_pos.ne']
      _ = ((Real.pi / (6 * a)) * inp.C_HL * C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) *
            (6 * Real.sqrt 102 * inp.C_tho ^ 2) / Y) *
            ((Real.log t) ^ 2 * t ^ (-(1 : ℝ) / 30)) := by
          rw [← Real.rpow_add ht_pos]; norm_num
      _ ≤ ((Real.pi / (6 * a)) * inp.C_HL * C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) *
            (6 * Real.sqrt 102 * inp.C_tho ^ 2) / Y) *
            ((150 : ℝ) ^ 5 * (Real.log t) ^ (-3 : ℤ)) := by
          have := inp.hC_HL
          exact mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ = C₁ * (Real.log t) ^ (-3 : ℤ) / Y := by
          dsimp [C₁]; ring
  -- Range 2 bound
  have hRange2 : ∑ m ∈ MidM, ∑ r ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), g r ≤ C₂ * Z / Y := by
    let W₁ : ℕ → ℝ := fun m =>
      ∫ v in absBand (((2 ^ m : ℕ) : ℝ) * (a * Y)) (((2 ^ m : ℕ) : ℝ) * (2 * b * Y)),
        ‖kirillovJ t k v‖ ^ 2 / |v|
    let W₂ : ℕ → ℝ := fun m =>
      ∫ v in absBand (((2 ^ m : ℕ) : ℝ) * ((a / 2) * Y)) (((2 ^ m : ℕ) : ℝ) * (3 * b * Y)),
        ‖kirillovJ t (k + d) v‖ ^ 2 / |v|
    have hblock : ∀ m ∈ MidM,
        ∑ r ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), g r ≤
          (Real.sqrt 2 * Real.pi / (6 * a * Y)) * Z * (W₁ m + W₂ m) := by
      intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨hm_lo, hm_hi⟩
      let N := 2 ^ m
      have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
      have hh'_N : |(h' : ℝ)| ≤ (N : ℝ) / 2 := by
        have hh_abs : |(h' : ℝ)| ≤ (Real.log t) ^ 2 := hh'_hi
        linarith [hlog_sq_half, hm_lo]
      have hW₁_nn : 0 ≤ W₁ m := integral_nonneg fun v => by positivity
      have hW₂_nn : 0 ≤ W₂ m := integral_nonneg fun v => by positivity
      have hr_bound : ∀ r ∈ Finset.Ioc N (2 * N),
          g r ≤ |φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat| *
            ((Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L)) *
              Real.sqrt (W₁ m) * Real.sqrt (W₂ m)) := by
        intro r hr
        rw [Finset.mem_Ioc] at hr
        have hr_gt : (N : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
        have hr_le : (r : ℝ) ≤ 2 * (N : ℝ) := by
          have h1 : (r : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hr.2
          simpa using h1
        have hsum_ge : (N : ℝ) / 2 ≤ (r : ℝ) + (h' : ℝ) := by
          have hneg := (abs_le.mp hh'_N).1
          linarith
        have hsum_le : (r : ℝ) + (h' : ℝ) ≤ 3 * (N : ℝ) := by
          have hpos := (abs_le.mp hh'_N).2
          linarith
        have hpos_int : 0 < (r : ℤ) + h' := by
          have hpos_real : (0 : ℝ) < (((r : ℤ) + h' : ℤ) : ℝ) := by
            push_cast
            linarith
          exact_mod_cast hpos_real
        have hne0 : (r : ℤ) + h' ≠ 0 := hpos_int.ne'
        have hnat_eq : ((r : ℤ) + h').natAbs = ((r : ℤ) + h').toNat := by omega
        have hs_cast : (((r : ℤ) + h').natAbs : ℝ) = (r : ℝ) + (h' : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_natCast,
            abs_of_pos (by linarith)]
        have hden : 1 / Real.sqrt ((r : ℝ) * (((r : ℤ) + h').natAbs : ℝ)) ≤
            Real.sqrt 2 / (N : ℝ) := by
          have hprod_ge : ((N : ℝ) / Real.sqrt 2) ^ 2 ≤
              (r : ℝ) * (((r : ℤ) + h').natAbs : ℝ) := by
            rw [div_pow, Real.sq_sqrt (by norm_num), hs_cast]
            calc (N : ℝ) ^ 2 / 2 = (N : ℝ) * ((N : ℝ) / 2) := by ring
              _ ≤ (r : ℝ) * ((r : ℝ) + (h' : ℝ)) :=
                  mul_le_mul hr_gt.le hsum_ge (by positivity) (by positivity)
          have hsq_ge : (N : ℝ) / Real.sqrt 2 ≤
              Real.sqrt ((r : ℝ) * (((r : ℤ) + h').natAbs : ℝ)) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ (N : ℝ) / Real.sqrt 2)]
            exact Real.sqrt_le_sqrt hprod_ge
          have h1 := one_div_le_one_div_of_le (by positivity) hsq_ge
          simpa only [one_div_div] using h1
        have hband1 : ∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
            ‖kirillovJ t k v‖ ^ 2 / |v| ≤ W₁ m := by
          have hsub : absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y) ⊆
              absBand (((2 ^ m : ℕ) : ℝ) * (a * Y)) (((2 ^ m : ℕ) : ℝ) * (2 * b * Y)) := by
            intro v hv
            refine ⟨?_, ?_⟩
            · calc ((N : ℝ) * (a * Y)) ≤ (r : ℝ) * (a * Y) :=
                    mul_le_mul_of_nonneg_right hr_gt.le (by positivity)
                _ = (r : ℝ) * a * Y := by ring
                _ ≤ |v| := hv.1
            · calc |v| ≤ (r : ℝ) * b * Y := hv.2
                _ = (r : ℝ) * (b * Y) := by ring
                _ ≤ (2 * (N : ℝ)) * (b * Y) :=
                    mul_le_mul_of_nonneg_right hr_le (by positivity)
                _ = (N : ℝ) * (2 * b * Y) := by ring
          exact setIntegral_mono_set
            (kirillovJ_sq_div_abs_integrable t k ht).integrableOn
            (Eventually.of_forall fun v => by positivity)
            hsub.eventuallyLE
        have hband2 : ∫ v in absBand ((((r : ℤ) + h').natAbs : ℝ) * a * Y)
            ((((r : ℤ) + h').natAbs : ℝ) * b * Y),
            ‖kirillovJ t (k + d) v‖ ^ 2 / |v| ≤ W₂ m := by
          have hsub : absBand ((((r : ℤ) + h').natAbs : ℝ) * a * Y)
                ((((r : ℤ) + h').natAbs : ℝ) * b * Y) ⊆
              absBand (((2 ^ m : ℕ) : ℝ) * ((a / 2) * Y)) (((2 ^ m : ℕ) : ℝ) * (3 * b * Y)) := by
            intro v hv
            refine ⟨?_, ?_⟩
            · calc ((N : ℝ) * ((a / 2) * Y)) = ((N : ℝ) / 2) * (a * Y) := by ring
                _ ≤ ((r : ℝ) + (h' : ℝ)) * (a * Y) :=
                    mul_le_mul_of_nonneg_right hsum_ge (by positivity)
                _ = (((r : ℤ) + h').natAbs : ℝ) * a * Y := by rw [hs_cast]; ring
                _ ≤ |v| := hv.1
            · calc |v| ≤ (((r : ℤ) + h').natAbs : ℝ) * b * Y := hv.2
                _ = ((r : ℝ) + (h' : ℝ)) * (b * Y) := by rw [hs_cast]; ring
                _ ≤ (3 * (N : ℝ)) * (b * Y) :=
                    mul_le_mul_of_nonneg_right hsum_le (by positivity)
                _ = (N : ℝ) * (3 * b * Y) := by ring
          exact setIntegral_mono_set
            (kirillovJ_sq_div_abs_integrable t (k + d) ht).integrableOn
            (Eventually.of_forall fun v => by positivity)
            hsub.eventuallyLE
        dsimp [g]
        rw [if_neg hne0, hnat_eq]
        rw [div_eq_mul_one_div |φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat|]
        calc (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat| *
                (1 / Real.sqrt ((r : ℝ) * (((r : ℤ) + h').toNat : ℝ)))) *
              (Real.pi / (6 * a * Y * L)) *
              Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                ‖kirillovJ t k v‖ ^ 2 / |v|) *
              Real.sqrt (∫ v in absBand ((((r : ℤ) + h').toNat : ℝ) * a * Y)
                  ((((r : ℤ) + h').toNat : ℝ) * b * Y),
                ‖kirillovJ t (k + d) v‖ ^ 2 / |v|)
            = |φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat| *
                ((1 / Real.sqrt ((r : ℝ) * (((r : ℤ) + h').toNat : ℝ))) *
                  (Real.pi / (6 * a * Y * L)) *
                  Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                    ‖kirillovJ t k v‖ ^ 2 / |v|) *
                  Real.sqrt (∫ v in absBand ((((r : ℤ) + h').toNat : ℝ) * a * Y)
                      ((((r : ℤ) + h').toNat : ℝ) * b * Y),
                    ‖kirillovJ t (k + d) v‖ ^ 2 / |v|)) := by ring
          _ ≤ |φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat| *
                ((Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L)) *
                  Real.sqrt (W₁ m) * Real.sqrt (W₂ m)) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [← hnat_eq]
              exact mul_le_mul
                (mul_le_mul
                  (mul_le_mul_of_nonneg_right hden (by positivity))
                  (Real.sqrt_le_sqrt hband1) (Real.sqrt_nonneg _) (by positivity))
                (Real.sqrt_le_sqrt hband2) (Real.sqrt_nonneg _) (by positivity)
      have hfilter_eq : (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h') =
          Finset.Ioc N (2 * N) := by
        refine Finset.filter_true_of_mem fun r hr => ?_
        rw [Finset.mem_Ioc] at hr
        have hr_gt : (N : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
        have hneg := (abs_le.mp hh'_N).1
        have hpos_real : (0 : ℝ) < (((r : ℤ) + h' : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hpos_real
      have hsum_Z : ∑ r ∈ Finset.Ioc N (2 * N),
          |φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat| ≤ (N : ℝ) * L * Z := by
        have hz0 := hZ_hyp m hm_lo hm_hi
        rw [hfilter_eq, one_div, inv_mul_le_iff₀ (mul_pos hN_pos hL)] at hz0
        linarith only [hz0]
      have hamgm : Real.sqrt (W₁ m) * Real.sqrt (W₂ m) ≤ W₁ m + W₂ m := by
        nlinarith only [sq_nonneg (Real.sqrt (W₁ m) - Real.sqrt (W₂ m)),
          Real.sq_sqrt hW₁_nn, Real.sq_sqrt hW₂_nn]
      calc ∑ r ∈ Finset.Ioc N (2 * N), g r
          ≤ (∑ r ∈ Finset.Ioc N (2 * N),
              |φ.heckeEig r * φ.heckeEig ((r : ℤ) + h').toNat|) *
            ((Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L)) *
              Real.sqrt (W₁ m) * Real.sqrt (W₂ m)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum hr_bound
        _ ≤ ((N : ℝ) * L * Z) *
              ((Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L)) *
                (W₁ m + W₂ m)) := by
            refine mul_le_mul hsum_Z ?_ (by positivity) (by positivity)
            calc (Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L)) *
                  Real.sqrt (W₁ m) * Real.sqrt (W₂ m)
                = ((Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L))) *
                    (Real.sqrt (W₁ m) * Real.sqrt (W₂ m)) := by ring
              _ ≤ ((Real.sqrt 2 / (N : ℝ)) * (Real.pi / (6 * a * Y * L))) * (W₁ m + W₂ m) :=
                  mul_le_mul_of_nonneg_left hamgm (by positivity)
        _ = (Real.sqrt 2 * Real.pi / (6 * a * Y)) * Z * (W₁ m + W₂ m) := by
            field_simp [hN_pos.ne', hL.ne', ha.ne', hY_pos.ne']
    have hov1 : ∑ m ∈ MidM, W₁ m ≤ (2 * b / a) * Real.pi := by
      have h1 := dyadic_band_overlap_sum (mul_pos ha hY_pos)
        (mul_le_mul_of_nonneg_right (by linarith only [ha, hab]) hY_pos.le : a * Y ≤ 2 * b * Y)
        (kirillovJ_sq_div_abs_integrable t k ht) (fun v => by positivity) MidM
      rw [kirillovJ_plancherel t k ht] at h1
      have hrat : (2 * b * Y) / (a * Y) = 2 * b / a := by field_simp [ha.ne', hY_pos.ne']
      rwa [hrat] at h1
    have hov2 : ∑ m ∈ MidM, W₂ m ≤ (6 * b / a) * Real.pi := by
      have h1 := dyadic_band_overlap_sum (by positivity : 0 < (a / 2) * Y)
        (mul_le_mul_of_nonneg_right (by linarith only [ha, hab]) hY_pos.le : (a / 2) * Y ≤ 3 * b * Y)
        (kirillovJ_sq_div_abs_integrable t (k + d) ht) (fun v => by positivity) MidM
      rw [kirillovJ_plancherel t (k + d) ht] at h1
      have hrat : (3 * b * Y) / ((a / 2) * Y) = 6 * b / a := by
        field_simp [ha.ne', hY_pos.ne']
        ring
      rwa [hrat] at h1
    calc ∑ m ∈ MidM, ∑ r ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), g r
        ≤ ∑ m ∈ MidM, (Real.sqrt 2 * Real.pi / (6 * a * Y)) * Z * (W₁ m + W₂ m) :=
          Finset.sum_le_sum hblock
      _ = (Real.sqrt 2 * Real.pi / (6 * a * Y)) * Z * ((∑ m ∈ MidM, W₁ m) + (∑ m ∈ MidM, W₂ m)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (Real.sqrt 2 * Real.pi / (6 * a * Y)) * Z *
            ((2 * b / a) * Real.pi + (6 * b / a) * Real.pi) :=
          mul_le_mul_of_nonneg_left (add_le_add hov1 hov2) (by positivity)
      _ = C₂ * Z / Y := by
          dsimp [C₂]; field_simp [ha.ne', hY_pos.ne']; ring
  -- Range 3 bound
  have hRange3 : ∑ r ∈ Finset.Ioc X K, g r ≤ C₃ * (Real.log t) ^ (-3 : ℤ) / Y := by
    have hlog_sq_256 : (Real.log t) ^ 2 ≤ 256 * t ^ ((1 : ℝ) / 8) := by
      have hl16 : Real.log t ≤ 16 * t ^ ((1 : ℝ) / 16) := by
        simpa using log_le_inv_mul_rpow ht_pos (by norm_num : (0 : ℝ) < 1 / 16)
      calc (Real.log t) ^ 2 ≤ (16 * t ^ ((1 : ℝ) / 16)) ^ 2 :=
            pow_le_pow_left₀ hlog_pos.le hl16 2
        _ = 256 * (t ^ ((1 : ℝ) / 16)) ^ (2 : ℝ) := by
            rw [mul_pow, Real.rpow_two]; norm_num
        _ = 256 * t ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hterm3 : ∀ r ∈ Finset.Ioc X K,
        g r ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * Real.sqrt Real.pi *
          Real.sqrt C_hf8 * (768 / a) ^ 8 * (1 / t)) *
          ((1 : ℝ) / (((r - 1 : ℕ) : ℝ) * (r : ℝ))) := by
      intro r hr
      rw [Finset.mem_Ioc] at hr
      dsimp [g]
      split_ifs with h0
      · positivity
      · let s := ((r : ℤ) + h').natAbs
        have hr1 : 1 ≤ r := by omega
        have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h0)
        have htr : t ^ 3 < (r : ℝ) := by
          by_contra! hle
          exact absurd (Nat.le_floor hle) (not_le.mpr hr.1)
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have heig_bdd : ∀ m : ℕ, 1 ≤ m → |φ.heckeEig m| / Real.sqrt (m : ℝ) ≤ inp.C_tho := by
          intro m hm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h1 := inp.kim_sarnak φ m hm
          have h2 : (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
          have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
          rw [div_le_iff₀ hs_pos]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 inp.hC_tho.le)
        have heig : |φ.heckeEig r * φ.heckeEig s| / Real.sqrt ((r : ℝ) * (s : ℝ)) ≤
            inp.C_tho ^ 2 := by
          rw [abs_mul, Real.sqrt_mul (by positivity), ← div_mul_div_comm, sq]
          exact mul_le_mul (heig_bdd r hr1) (heig_bdd s hs1) (by positivity) inp.hC_tho.le
        have hplanch_s : Real.sqrt (∫ v in absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y),
            ‖kirillovJ t (k + d) v‖ ^ 2 / |v|) ≤ Real.sqrt Real.pi := by
          refine Real.sqrt_le_sqrt ?_
          rw [← kirillovJ_plancherel t (k + d) ht]
          exact setIntegral_le_integral (kirillovJ_sq_div_abs_integrable t (k + d) ht)
            (Eventually.of_forall fun v => by positivity)
        let V := (r : ℝ) * a * Y
        have hV_pos : 0 < V := by dsimp [V]; positivity
        have hhigh_r : Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
            ‖kirillovJ t k v‖ ^ 2 / |v|) ≤
            Real.sqrt C_hf8 * ((768 / a) ^ 8 * t ^ 17 / (r : ℝ) ^ 8) := by
          have hsub : absBand V ((r : ℝ) * b * Y) ⊆ {v : ℝ | V ≤ |v|} := fun v hv => hv.1
          have h1 := (setIntegral_mono_set
            (kirillovJ_sq_div_abs_integrable t k ht).integrableOn
            (Eventually.of_forall fun v => by positivity)
            hsub.eventuallyLE).trans (h_hf8 t k V ht hV_pos)
          have hsq16 : Real.sqrt (C_hf8 * ((1 + t + |(k : ℝ)|) / V) ^ 16) =
              Real.sqrt C_hf8 * ((1 + t + |(k : ℝ)|) / V) ^ 8 := by
            rw [Real.sqrt_mul _hC_hf8.le,
              show ((1 + t + |(k : ℝ)|) / V) ^ 16 = (((1 + t + |(k : ℝ)|) / V) ^ 8) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
          have htk : 1 + t + |(k : ℝ)| ≤ 3 * t ^ 2 := by
            nlinarith only [ht, hk]
          have hquot : (1 + t + |(k : ℝ)|) / V ≤ (768 / a) * t ^ 2 * t ^ ((1 : ℝ) / 8) / (r : ℝ) := by
            dsimp [V]
            calc (1 + t + |(k : ℝ)|) / ((r : ℝ) * a * Y)
                = ((1 + t + |(k : ℝ)|) / (a * (r : ℝ))) * (1 / Y) := by
                  field_simp [ha.ne', hr_pos.ne', hY_pos.ne']
              _ ≤ ((3 * t ^ 2) / (a * (r : ℝ))) * (256 * t ^ ((1 : ℝ) / 8)) :=
                  mul_le_mul (div_le_div_of_nonneg_right htk (by positivity))
                    (hinvY_le_sq.trans hlog_sq_256) (by positivity) (by positivity)
              _ = (768 / a) * t ^ 2 * t ^ ((1 : ℝ) / 8) / (r : ℝ) := by
                  field_simp [ha.ne', hr_pos.ne']; ring
          have hpow8 : ((1 + t + |(k : ℝ)|) / V) ^ 8 ≤ (768 / a) ^ 8 * t ^ 17 / (r : ℝ) ^ 8 := by
            calc ((1 + t + |(k : ℝ)|) / V) ^ 8
                ≤ ((768 / a) * t ^ 2 * t ^ ((1 : ℝ) / 8) / (r : ℝ)) ^ 8 :=
                  pow_le_pow_left₀ (by positivity) hquot 8
              _ = (768 / a) ^ 8 * t ^ 16 * ((t ^ ((1 : ℝ) / 8)) ^ (8 : ℝ)) / (r : ℝ) ^ 8 := by
                  rw [div_pow, mul_pow, mul_pow, Real.rpow_ofNat]
                  ring
              _ = (768 / a) ^ 8 * t ^ 17 / (r : ℝ) ^ 8 := by
                  rw [← Real.rpow_mul ht_pos.le]
                  norm_num
                  ring
          exact (Real.sqrt_le_sqrt h1).trans (by
            rw [hsq16]
            exact mul_le_mul_of_nonneg_left hpow8 (Real.sqrt_nonneg _))
        have hr_decay : t ^ 17 / (r : ℝ) ^ 8 ≤
            (1 / t) * (1 / (((r - 1 : ℕ) : ℝ) * (r : ℝ))) := by
          have hr2 : 2 ≤ r := by omega
          have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < r - 1)
          have hr6 : t ^ 18 ≤ (r : ℝ) ^ 6 := by
            calc t ^ 18 = (t ^ 3) ^ 6 := by ring
              _ ≤ (r : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) htr.le 6
          have hr_pred : ((r - 1 : ℕ) : ℝ) * (r : ℝ) ≤ (r : ℝ) ^ 2 := by
            have hle : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
            nlinarith only [hle, hr_pos]
          rw [one_div_mul_one_div, div_le_div_iff₀ (pow_pos hr_pos 8)
            (mul_pos ht_pos (mul_pos hr1_pos hr_pos))]
          calc t ^ 17 * (t * (((r - 1 : ℕ) : ℝ) * (r : ℝ)))
              = t ^ 18 * (((r - 1 : ℕ) : ℝ) * (r : ℝ)) := by ring
            _ ≤ (r : ℝ) ^ 6 * (r : ℝ) ^ 2 :=
                mul_le_mul hr6 hr_pred (by positivity) (by positivity)
            _ = 1 * (r : ℝ) ^ 8 := by ring
        calc (|φ.heckeEig r * φ.heckeEig s| / Real.sqrt ((r : ℝ) * (s : ℝ))) *
              (Real.pi / (6 * a * Y * L)) *
              Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                ‖kirillovJ t k v‖ ^ 2 / |v|) *
              Real.sqrt (∫ v in absBand ((s : ℝ) * a * Y) ((s : ℝ) * b * Y),
                ‖kirillovJ t (k + d) v‖ ^ 2 / |v|)
            ≤ inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) *
                (Real.sqrt C_hf8 * ((768 / a) ^ 8 * t ^ 17 / (r : ℝ) ^ 8)) *
                Real.sqrt Real.pi := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_right heig (by positivity))
                  hhigh_r (Real.sqrt_nonneg _) (by positivity))
                hplanch_s (Real.sqrt_nonneg _) (by positivity)
          _ = (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * Real.sqrt Real.pi *
                Real.sqrt C_hf8 * (768 / a) ^ 8) * (t ^ 17 / (r : ℝ) ^ 8) := by ring
          _ ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * Real.sqrt Real.pi *
                Real.sqrt C_hf8 * (768 / a) ^ 8) *
                ((1 / t) * (1 / (((r - 1 : ℕ) : ℝ) * (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left hr_decay (by positivity)
          _ = _ := by ring
    have hL_inv : 1 / L ≤ inp.C_HL * Real.log t := by
      simpa only [one_div] using inp.hl94_maass φ
    have hlog_div_t : Real.log t * (1 / t) ≤ 256 * (Real.log t) ^ (-3 : ℤ) := by
      have hl4 : Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
        simpa using log_le_inv_mul_rpow ht_pos (by norm_num : (0 : ℝ) < 1 / 4)
      have hp4 : (Real.log t) ^ 4 ≤ 256 * t := by
        calc (Real.log t) ^ 4 ≤ (4 * t ^ ((1 : ℝ) / 4)) ^ 4 :=
              pow_le_pow_left₀ hlog_pos.le hl4 4
          _ = 256 * (t ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast _ 4]; norm_num
          _ = 256 * t := by
              rw [← Real.rpow_mul ht_pos.le]; norm_num
      have hne_l3 : (Real.log t) ^ 3 ≠ 0 := pow_ne_zero 3 hlog_pos.ne'
      rw [zpow_neg, zpow_ofNat, one_div]
      calc Real.log t * t⁻¹
          = ((Real.log t) ^ 4 * ((Real.log t) ^ 3)⁻¹) * t⁻¹ := by
            field_simp [hne_l3]
        _ ≤ ((256 * t) * ((Real.log t) ^ 3)⁻¹) * t⁻¹ := by gcongr
        _ = 256 * ((Real.log t) ^ 3)⁻¹ := by field_simp [ht_pos.ne']
    calc ∑ r ∈ Finset.Ioc X K, g r
        ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * Real.sqrt Real.pi *
            Real.sqrt C_hf8 * (768 / a) ^ 8 * (1 / t)) *
            ∑ r ∈ Finset.Ioc X K, (1 : ℝ) / (((r - 1 : ℕ) : ℝ) * (r : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hterm3
      _ ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * Real.sqrt Real.pi *
            Real.sqrt C_hf8 * (768 / a) ^ 8) * ((1 / L) * (1 / t)) * 1 := by
          have h1 := sum_Ioc_inv_pred_mul_le_one X K hX1
          have hcoeff : inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * L)) * Real.sqrt Real.pi *
              Real.sqrt C_hf8 * (768 / a) ^ 8 * (1 / t) =
            (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * Real.sqrt Real.pi *
              Real.sqrt C_hf8 * (768 / a) ^ 8) * ((1 / L) * (1 / t)) := by ring
          rw [hcoeff]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * Real.sqrt Real.pi *
            Real.sqrt C_hf8 * (768 / a) ^ 8) * ((inp.C_HL * Real.log t) * (1 / t)) := by
          rw [mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hL_inv (by positivity)
      _ ≤ (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * Real.sqrt Real.pi *
            Real.sqrt C_hf8 * (768 / a) ^ 8 * inp.C_HL) *
            (256 * (Real.log t) ^ (-3 : ℤ)) := by
          have hassoc : (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * Real.sqrt Real.pi *
              Real.sqrt C_hf8 * (768 / a) ^ 8) * ((inp.C_HL * Real.log t) * (1 / t)) =
            (inp.C_tho ^ 2 * (Real.pi / (6 * a * Y)) * Real.sqrt Real.pi *
              Real.sqrt C_hf8 * (768 / a) ^ 8 * inp.C_HL) * (Real.log t * (1 / t)) := by ring
          rw [hassoc]
          have := inp.hC_HL
          exact mul_le_mul_of_nonneg_left hlog_div_t (by positivity)
      _ = C₃ * (Real.log t) ^ (-3 : ℤ) / Y := by
          dsimp [C₃]; field_simp [ha.ne', hY_pos.ne']
  calc ∑ r ∈ Finset.Icc 1 K, g r
      ≤ C₁ * (Real.log t) ^ (-3 : ℤ) / Y + C₂ * Z / Y + C₃ * (Real.log t) ^ (-3 : ℤ) / Y :=
        hsplit_all.trans (add_le_add (add_le_add hRange1 hRange2) hRange3)
    _ = (C₂ * Z + (C₁ + C₃) * (Real.log t) ^ (-3 : ℤ)) / Y := by ring

/-- **Proposition 5.3 core (`eq. (B.20)`, 3-range dyadic unfolded shifted-sum bound):**
    Splits `n ∈ ℤ \ {0, -h}` into Range 1 (`|n| ≤ 2 t^{1/5}`), Range 2 (dyadic `t^{1/5} ≤ N ≤ t^3`
    bounded by `Z` with finite Plancherel band overlap), and Range 3 (`N > t^3` via `kirillovJ_high_freq`
    at `j = 4`) uniformly for `|k| ≤ t²`, `d ∈ ℤ`, `Y ∈ [(log t)^{-3/2}, (log t)^{3/2}]`, and
    `1 ≤ |h| ≤ (log t)²`. -/
theorem maass_unfolded_shifted_sum_bound (inp : PublishedAutomorphicInputs)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (T₁ C : ℝ), inp.T₀_tho ≤ T₁ ∧ 0 < C ∧
      ∀ (φ : HeckeMaassForm) (Y Z : ℝ) (k d h : ℤ),
        T₁ ≤ φ.t →
        0 ≤ Z →
        (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ Y →
        Y ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) →
        |(k : ℝ)| ≤ φ.t ^ 2 →
        1 ≤ |h| →
        (|h| : ℝ) ≤ (Real.log φ.t) ^ 2 →
        (∀ (m : ℕ) (h' : ℤ),
          let N : ℕ := 2 ^ m
          φ.t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ φ.t ^ 3 →
          1 ≤ |h'| → (|h'| : ℝ) ≤ (Real.log φ.t) ^ 2 →
          (1 / ((N : ℝ) * inp.L_ad_maass φ)) *
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h'),
              |φ.heckeEig n * φ.heckeEig ((n : ℤ) + h').toNat| ≤ Z) →
        (∑' n : ℤ,
          if n = 0 ∨ n + h = 0 then (0 : ℝ) else
            (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
              Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi / (6 * inp.L_ad_maass φ)) *
                ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2) ≤
          C * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y := by
  have hb : 0 < b := ha.trans hab
  rcases kirillovJ_low_freq with ⟨C_low, hC_low, h_low⟩
  rcases kirillovJ_high_freq 8 (by norm_num) with ⟨C_hf8, hC_hf8, h_hf8⟩
  let T₁ : ℝ := max inp.T₀_tho (max ((10200 * b + 1) ^ 2) ((800 : ℝ) ^ 10))
  let C₁ : ℝ := (Real.pi / (6 * a)) * inp.C_HL * C_low * (1 + 102 * b) ^ ((1 : ℝ) / 6) *
    (6 * Real.sqrt 102 * inp.C_tho ^ 2) * (150 : ℝ) ^ 5
  let C₂ : ℝ := (Real.sqrt 2 * Real.pi / (6 * a)) * ((8 * b / a) * Real.pi)
  let C₃ : ℝ := (Real.pi / (6 * a)) * inp.C_HL * inp.C_tho ^ 2 * Real.sqrt Real.pi *
    Real.sqrt C_hf8 * (768 / a) ^ 8 * 256
  let C : ℝ := 2 * (C₁ + C₂ + C₃)
  have hC₁_pos : 0 < C₁ := by
    have := inp.hC_HL; have := inp.hC_tho
    dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₃_pos : 0 < C₃ := by
    have := inp.hC_HL; have := inp.hC_tho
    dsimp [C₃]; positivity
  refine ⟨T₁, C, le_max_left _ _, by dsimp [C]; positivity, ?_⟩
  intro φ Y Z k d h hT₁ hZ hY_lo hY_hi hk hh_lo hh_hi hZ_all
  have hT_b : (10200 * b + 1) ^ 2 ≤ φ.t :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT₁)
  have hT_800 : (800 : ℝ) ^ 10 ≤ φ.t :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT₁)
  have hlog1 : 1 ≤ Real.log φ.t := one_le_log_of_three_le φ.ht
  have hlog_pos : 0 < Real.log φ.t := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog_pos _) hY_lo
  let term : ℤ → ℝ := fun n =>
    if n = 0 ∨ n + h = 0 then (0 : ℝ) else
      (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
        Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
      ∫ y in Set.Icc (a * Y) (b * Y),
        (Real.pi / (6 * inp.L_ad_maass φ)) *
          ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
          ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2
  have hterm_nn : 0 ≤ term := by
    intro n
    dsimp [term]
    split_ifs
    · exact le_rfl
    · refine mul_nonneg (by positivity) (integral_nonneg fun y => ?_)
      have := inp.L_ad_maass_pos φ
      positivity
  refine Real.tsum_le_of_sum_le hterm_nn fun u => ?_
  let K : ℕ := u.sup Int.natAbs + 1
  have hu_sub : u ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro n hn
    have hsup : n.natAbs ≤ u.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn
    rw [Finset.mem_Icc]
    dsimp [K]
    omega
  have hterm0 : term 0 = 0 := by simp [term]
  have hpos_sum : ∑ r ∈ Finset.Icc 1 K, term (r : ℤ) ≤
      (C₂ * Z + (C₁ + C₃) * (Real.log φ.t) ^ (-3 : ℤ)) / Y := by
    refine (Finset.sum_le_sum fun r hr => ?_).trans
      (maass_positive_r_shifted_sum_bound inp ha hab hC_low hC_hf8 h_low
        (by simpa using h_hf8) φ Y Z k d h K hT_b hT_800 hZ hY_lo hY_hi hk hh_lo hh_hi
        (fun m hm1 hm2 => hZ_all m h hm1 hm2 hh_lo hh_hi))
    rw [Finset.mem_Icc] at hr
    have hr_ne : ((r : ℤ) : ℤ) ≠ 0 := by omega
    dsimp [term]
    by_cases h0 : (r : ℤ) + h = 0
    · simp [h0]
    · have hnot : ¬ ((r : ℤ) = 0 ∨ (r : ℤ) + h = 0) := by tauto
      rw [if_neg hnot, if_neg h0]
      have hR1 : ((r : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hr_ne
      have hR2 : (((r : ℤ) + h : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0
      have hint := single_shifted_integral_le k (k + d) φ.ht (inp.L_ad_maass_pos φ)
        ha hab hY_pos hR1 hR2
      have habs1 : |((r : ℤ) : ℝ)| = (r : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      have habs2 : |(((r : ℤ) + h : ℤ) : ℝ)| = (((r : ℤ) + h).natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [habs1, habs2] at hint
      calc (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + h).natAbs| /
              Real.sqrt ((r : ℝ) * (((r : ℤ) + h).natAbs : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi / (6 * inp.L_ad_maass φ)) *
                ‖kirillovJ φ.t k (((r : ℤ) : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) ((((r : ℤ) + h : ℤ) : ℝ) * y)‖ / y ^ 2
          ≤ (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + h).natAbs| /
              Real.sqrt ((r : ℝ) * (((r : ℤ) + h).natAbs : ℝ))) *
            ((Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
              Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                ‖kirillovJ φ.t k v‖ ^ 2 / |v|) *
              Real.sqrt (∫ v in absBand ((((r : ℤ) + h).natAbs : ℝ) * a * Y)
                  ((((r : ℤ) + h).natAbs : ℝ) * b * Y),
                ‖kirillovJ φ.t (k + d) v‖ ^ 2 / |v|)) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = _ := by ring
  have hneg_sum : ∑ r ∈ Finset.Icc 1 K, term (-(r : ℤ)) ≤
      (C₂ * Z + (C₁ + C₃) * (Real.log φ.t) ^ (-3 : ℤ)) / Y := by
    have hnh_lo : 1 ≤ |-h| := by simpa only [abs_neg] using hh_lo
    have hnh_hi : |((-h : ℤ) : ℝ)| ≤ (Real.log φ.t) ^ 2 := by
      simpa only [Int.cast_neg, abs_neg] using hh_hi
    refine (Finset.sum_le_sum fun r hr => ?_).trans
      (maass_positive_r_shifted_sum_bound inp ha hab hC_low hC_hf8 h_low
        (by simpa using h_hf8) φ Y Z k d (-h) K hT_b hT_800 hZ hY_lo hY_hi hk hnh_lo hnh_hi
        (fun m hm1 hm2 => hZ_all m (-h) hm1 hm2 hnh_lo hnh_hi))
    rw [Finset.mem_Icc] at hr
    have hr_ne : (-(r : ℤ) : ℤ) ≠ 0 := by omega
    dsimp [term]
    by_cases h0 : (r : ℤ) + (-h) = 0
    · have h0' : -(r : ℤ) + h = 0 := by omega
      simp [h0, h0']
    · have h0' : -(r : ℤ) + h ≠ 0 := by omega
      have hnot : ¬ (-(r : ℤ) = 0 ∨ -(r : ℤ) + h = 0) := by tauto
      rw [if_neg hnot, if_neg h0]
      have hR1 : ((-(r : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hr_ne
      have hR2 : (((-(r : ℤ) + h : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast h0'
      have hint := single_shifted_integral_le k (k + d) φ.ht (inp.L_ad_maass_pos φ)
        ha hab hY_pos hR1 hR2
      have habs1 : |((-(r : ℤ) : ℤ) : ℝ)| = (r : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity)]
      have hnat_shift : (-(r : ℤ) + h).natAbs = ((r : ℤ) + (-h)).natAbs := by
        have hneg_eq : -(r : ℤ) + h = -((r : ℤ) + (-h)) := by ring
        rw [hneg_eq, Int.natAbs_neg]
      have habs2 : |(((-(r : ℤ) + h : ℤ)) : ℝ)| = (((r : ℤ) + (-h)).natAbs : ℝ) := by
        rw [← hnat_shift, Nat.cast_natAbs, Int.cast_abs]
      have hnat_r : (-(r : ℤ)).natAbs = r := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [habs1, habs2] at hint
      rw [hnat_r, hnat_shift]
      calc (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + (-h)).natAbs| /
              Real.sqrt ((r : ℝ) * (((r : ℤ) + (-h)).natAbs : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi / (6 * inp.L_ad_maass φ)) *
                ‖kirillovJ φ.t k (((-(r : ℤ) : ℤ) : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) (((-(r : ℤ) + h : ℤ) : ℝ) * y)‖ / y ^ 2
          ≤ (|φ.heckeEig r * φ.heckeEig ((r : ℤ) + (-h)).natAbs| /
              Real.sqrt ((r : ℝ) * (((r : ℤ) + (-h)).natAbs : ℝ))) *
            ((Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
              Real.sqrt (∫ v in absBand ((r : ℝ) * a * Y) ((r : ℝ) * b * Y),
                ‖kirillovJ φ.t k v‖ ^ 2 / |v|) *
              Real.sqrt (∫ v in absBand ((((r : ℤ) + (-h)).natAbs : ℝ) * a * Y)
                  ((((r : ℤ) + (-h)).natAbs : ℝ) * b * Y),
                ‖kirillovJ φ.t (k + d) v‖ ^ 2 / |v|)) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = _ := by ring
  calc ∑ n ∈ u, term n
      ≤ ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term n :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub (fun n _ _ => hterm_nn n)
    _ = (∑ r ∈ Finset.Icc 1 K, term (r : ℤ)) + (∑ r ∈ Finset.Icc 1 K, term (-(r : ℤ))) :=
        sum_Icc_neg_to_pos term hterm0 K
    _ ≤ (C₂ * Z + (C₁ + C₃) * (Real.log φ.t) ^ (-3 : ℤ)) / Y +
          (C₂ * Z + (C₁ + C₃) * (Real.log φ.t) ^ (-3 : ℤ)) / Y :=
        add_le_add hpos_sum hneg_sum
    _ ≤ C * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y := by
        have hlog_nn : 0 ≤ (Real.log φ.t) ^ (-3 : ℤ) := by positivity
        dsimp [C]
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hY_pos.le
        nlinarith [hC₁_pos, hC₂_pos, hC₃_pos, hZ, hlog_nn]

/-- **Lemma 7.1 core (`eq. (C.5)`, Maass cusp escape bound with exact `L`-cancellation):**
    Combines `MaassSieveEngine.lemma_7_1_euler_bound` + `inp.tho26_eq219_large` on `1 ≤ |n| ≤ t³`
    with `kirillovJ_high_freq` (`j = 4`) on `|n| > t³` to obtain `O(log t)` uniformly in `|k| ≤ t²`
    and `D ≥ 1`. -/
theorem maass_cusp_escape_sum_bound (inp : PublishedAutomorphicInputs) :
    ∃ (T₁ C : ℝ), inp.T₀_tho ≤ T₁ ∧ 0 < C ∧
      ∀ (φ : HeckeMaassForm) (k : ℤ) (D : ℝ),
        T₁ ≤ φ.t → |(k : ℝ)| ≤ φ.t ^ 2 → 1 ≤ D →
        (∑' n : ℤ,
          if n = 0 then (0 : ℝ) else
            (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
            ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
              (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|) ≤
          C * Real.log φ.t := by
  rcases kirillovJ_high_freq 5 (by norm_num) with ⟨C_hf, hC_hf, h_hf⟩
  let C_head : ℝ := (Real.pi ^ 2 / 6) * Real.exp (12 * inp.C_tho ^ 2 + inp.C_tho)
  let C_tail : ℝ := (Real.pi / 6) * inp.C_HL * C_hf * (3 ^ 10 * inp.C_tho ^ 2)
  let C : ℝ := 2 * (C_head + C_tail)
  have hC_pos : 0 < C := by
    have := inp.hC_HL; have := inp.hC_tho
    dsimp [C, C_head, C_tail]; positivity
  refine ⟨inp.T₀_tho, C, le_rfl, hC_pos, ?_⟩
  intro φ k D hT₁ hk hD
  let t := φ.t
  let L := inp.L_ad_maass φ
  have ht : 3 ≤ t := φ.ht
  have ht_pos : 0 < t := by linarith
  have hL : 0 < L := inp.L_ad_maass_pos φ
  have hlog1 : 1 ≤ Real.log t := one_le_log_of_three_le ht
  let termN : ℕ → ℝ := fun r =>
    if r = 0 then 0 else
      (φ.heckeEig r ^ 2 / (r : ℝ)) *
      ∫ v in {v : ℝ | 2 * (r : ℝ) * D ≤ |v|},
        (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v|
  let termZ : ℤ → ℝ := fun n =>
    if n = 0 then (0 : ℝ) else
      (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
      ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
        (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v|
  have hZN : ∀ n : ℤ, termZ n = termN n.natAbs := by
    intro n
    dsimp [termZ, termN]
    by_cases hn : n = 0
    · simp [hn]
    · have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
      simp [hn, hna]
  have htermN_nn : ∀ r : ℕ, 0 ≤ termN r := by
    intro r
    dsimp [termN]
    split_ifs
    · exact le_rfl
    · refine mul_nonneg (by positivity) (integral_nonneg fun v => by positivity)
  have htermZ_nn : 0 ≤ termZ := fun n => by rw [hZN]; exact htermN_nn _
  refine Real.tsum_le_of_sum_le htermZ_nn fun u => ?_
  let X : ℕ := ⌊t ^ 3⌋₊
  have hX1 : 1 ≤ X := Nat.le_floor (by push_cast; nlinarith [ht, sq_nonneg t])
  let K : ℕ := max X (u.sup Int.natAbs + 1)
  have hXK : X ≤ K := le_max_left _ _
  have hu_sub : u ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    intro n hn
    have hsup : n.natAbs ≤ u.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hn
    have hsupK : u.sup Int.natAbs + 1 ≤ K := le_max_right _ _
    rw [Finset.mem_Icc]
    omega
  have hhead : ∑ r ∈ Finset.Icc 1 X, termN r ≤ C_head * Real.log t := by
    have hpt : ∀ r ∈ Finset.Icc 1 X,
        termN r ≤ (Real.pi ^ 2 / (6 * L)) * (φ.heckeEig r ^ 2 / (r : ℝ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr0 : r ≠ 0 := by omega
      dsimp [termN]
      rw [if_neg hr0]
      have hint_le : ∫ v in {v : ℝ | 2 * (r : ℝ) * D ≤ |v|},
          (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v| ≤ Real.pi ^ 2 / (6 * L) := by
        have hpull : (fun v : ℝ => (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v|) =
            fun v : ℝ => (Real.pi / (6 * L)) * (‖kirillovJ t k v‖ ^ 2 / |v|) := by
          ext v; ring
        rw [hpull, integral_const_mul]
        calc (Real.pi / (6 * L)) *
              ∫ v in {v : ℝ | 2 * (r : ℝ) * D ≤ |v|}, ‖kirillovJ t k v‖ ^ 2 / |v|
            ≤ (Real.pi / (6 * L)) * ∫ v : ℝ, ‖kirillovJ t k v‖ ^ 2 / |v| :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral (kirillovJ_sq_div_abs_integrable t k ht)
                  (Eventually.of_forall fun v => by positivity))
                (by positivity)
          _ = Real.pi ^ 2 / (6 * L) := by
              rw [kirillovJ_plancherel t k ht]; ring
      calc (φ.heckeEig r ^ 2 / (r : ℝ)) *
            ∫ v in {v : ℝ | 2 * (r : ℝ) * D ≤ |v|},
              (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v|
          ≤ (φ.heckeEig r ^ 2 / (r : ℝ)) * (Real.pi ^ 2 / (6 * L)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (Real.pi ^ 2 / (6 * L)) * (φ.heckeEig r ^ 2 / (r : ℝ)) := by ring
    have hprime : (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, φ.heckeEig p ^ 2 / (p : ℝ)) ≤
        Real.log (Real.log t) + Real.log L + inp.C_tho := by
      have hv_lo : t ^ ((1 : ℝ) / 6) ≤ t ^ 3 := by
        rw [← Real.rpow_natCast t 3]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hv_hi : t ^ 3 ≤ 3 * t ^ 3 := by nlinarith [pow_pos ht_pos 3]
      exact inp.tho26_eq219_large φ (t ^ 3) hT₁ hv_lo hv_hi
    have heuler := MaassSieveEngine.lemma_7_1_euler_bound
      φ.heckeEig φ.heckeEig_one φ.heckeEig_mul inp.hC_tho.le ht hL X
      (inp.kim_sarnak φ) hprime
    calc ∑ r ∈ Finset.Icc 1 X, termN r
        ≤ (Real.pi ^ 2 / (6 * L)) * ∑ r ∈ Finset.Icc 1 X, φ.heckeEig r ^ 2 / (r : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hpt
      _ ≤ (Real.pi ^ 2 / (6 * L)) *
            (Real.exp (12 * inp.C_tho ^ 2 + inp.C_tho) * L * Real.log t) :=
          mul_le_mul_of_nonneg_left heuler (by positivity)
      _ = C_head * Real.log t := by
          dsimp [C_head]
          field_simp [hL.ne']
  have htail : ∑ r ∈ Finset.Ioc X K, termN r ≤ C_tail * Real.log t := by
    have hL_inv : 1 / L ≤ inp.C_HL * Real.log t := by
      simpa only [one_div] using inp.hl94_maass φ
    have hpt : ∀ r ∈ Finset.Ioc X K,
        termN r ≤ (C_tail * Real.log t) * ((1 : ℝ) / (((r - 1 : ℕ) : ℝ) * (r : ℝ))) := by
      intro r hr
      rw [Finset.mem_Ioc] at hr
      have hr2 : 2 ≤ r := by omega
      have hr0 : r ≠ 0 := by omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have htr : t ^ 3 < (r : ℝ) := by
        by_contra! hle
        exact absurd (Nat.le_floor hle) (not_le.mpr hr.1)
      dsimp [termN]
      rw [if_neg hr0]
      let V := 2 * (r : ℝ) * D
      have hV_ge : (r : ℝ) ≤ V := by dsimp [V]; nlinarith [hr1, hD]
      have hV_pos : 0 < V := lt_of_lt_of_le hr_pos hV_ge
      have htk : 1 + t + |(k : ℝ)| ≤ 3 * t ^ 2 := by nlinarith [ht, hk]
      have hint_le : ∫ v in {v : ℝ | V ≤ |v|},
          (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v| ≤
          (Real.pi / 6) * (inp.C_HL * Real.log t) *
            (C_hf * (3 ^ 10 * t ^ 20 / (r : ℝ) ^ 10)) := by
        have hpull : (fun v : ℝ => (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v|) =
            fun v : ℝ => (Real.pi / (6 * L)) * (‖kirillovJ t k v‖ ^ 2 / |v|) := by
          ext v; ring
        rw [hpull, integral_const_mul]
        have h1 := h_hf t k V ht hV_pos
        have hquot : ((1 + t + |(k : ℝ)|) / V) ^ (2 * 5) ≤ 3 ^ 10 * t ^ 20 / (r : ℝ) ^ 10 := by
          have hq1 : (1 + t + |(k : ℝ)|) / V ≤ (3 * t ^ 2) / (r : ℝ) :=
            div_le_div₀ (by positivity) htk hr_pos hV_ge
          calc ((1 + t + |(k : ℝ)|) / V) ^ 10
              ≤ ((3 * t ^ 2) / (r : ℝ)) ^ 10 := pow_le_pow_left₀ (by positivity) hq1 10
            _ = 3 ^ 10 * t ^ 20 / (r : ℝ) ^ 10 := by rw [div_pow, mul_pow]; ring
        have hconst : Real.pi / (6 * L) ≤ (Real.pi / 6) * (inp.C_HL * Real.log t) := by
          calc Real.pi / (6 * L) = (Real.pi / 6) * (1 / L) := by ring
            _ ≤ (Real.pi / 6) * (inp.C_HL * Real.log t) :=
                mul_le_mul_of_nonneg_left hL_inv (by positivity)
        exact mul_le_mul hconst (h1.trans (mul_le_mul_of_nonneg_left hquot hC_hf.le))
          (integral_nonneg fun v => by positivity) (by
            have := inp.hC_HL
            have : 0 ≤ Real.log t := by linarith
            positivity)
      have heig : φ.heckeEig r ^ 2 / (r : ℝ) ≤ inp.C_tho ^ 2 * (r : ℝ) := by
        have hks := inp.kim_sarnak φ r (by omega)
        have hrpow : (r : ℝ) ^ ((1 : ℝ) / 8) ≤ (r : ℝ) := by
          calc (r : ℝ) ^ ((1 : ℝ) / 8) ≤ (r : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
            _ = (r : ℝ) := Real.rpow_one _
        have hks' : |φ.heckeEig r| ≤ inp.C_tho * (r : ℝ) :=
          hks.trans (mul_le_mul_of_nonneg_left hrpow inp.hC_tho.le)
        calc φ.heckeEig r ^ 2 / (r : ℝ) = |φ.heckeEig r| ^ 2 / (r : ℝ) := by rw [sq_abs]
          _ ≤ (inp.C_tho * (r : ℝ)) ^ 2 / (r : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hks' 2) hr_pos.le
          _ = inp.C_tho ^ 2 * (r : ℝ) := by field_simp [hr_pos.ne']
      have hr_decay : (r : ℝ) * (t ^ 20 / (r : ℝ) ^ 10) ≤
          1 / (((r - 1 : ℕ) : ℝ) * (r : ℝ)) := by
        have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < r - 1)
        have ht20 : t ^ 20 ≤ (r : ℝ) ^ 7 := by
          have ht1 : 1 ≤ t := by linarith
          calc t ^ 20 ≤ t ^ 21 := pow_le_pow_right₀ ht1 (by norm_num)
            _ = (t ^ 3) ^ 7 := by ring
            _ ≤ (r : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) htr.le 7
        have hr_pred : ((r - 1 : ℕ) : ℝ) * (r : ℝ) ≤ (r : ℝ) ^ 2 := by
          have hle : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
          nlinarith
        have hsimp : (r : ℝ) * (t ^ 20 / (r : ℝ) ^ 10) = t ^ 20 / (r : ℝ) ^ 9 := by
          field_simp [hr_pos.ne']
        rw [hsimp, div_le_div_iff₀ (pow_pos hr_pos 9) (mul_pos hr1_pos hr_pos)]
        calc t ^ 20 * (((r - 1 : ℕ) : ℝ) * (r : ℝ))
            ≤ (r : ℝ) ^ 7 * (r : ℝ) ^ 2 :=
              mul_le_mul ht20 hr_pred (by positivity) (by positivity)
          _ = 1 * (r : ℝ) ^ 9 := by ring
      calc (φ.heckeEig r ^ 2 / (r : ℝ)) *
            ∫ v in {v : ℝ | V ≤ |v|}, (Real.pi / (6 * L)) * ‖kirillovJ t k v‖ ^ 2 / |v|
          ≤ (inp.C_tho ^ 2 * (r : ℝ)) *
              ((Real.pi / 6) * (inp.C_HL * Real.log t) *
                (C_hf * (3 ^ 10 * t ^ 20 / (r : ℝ) ^ 10))) :=
            mul_le_mul heig hint_le (integral_nonneg fun v => by positivity) (by positivity)
        _ = (C_tail * Real.log t) * ((r : ℝ) * (t ^ 20 / (r : ℝ) ^ 10)) := by
            dsimp [C_tail]; ring
        _ ≤ (C_tail * Real.log t) * (1 / (((r - 1 : ℕ) : ℝ) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hr_decay (by dsimp [C_tail]; have := inp.hC_HL; positivity)
    calc ∑ r ∈ Finset.Ioc X K, termN r
        ≤ (C_tail * Real.log t) *
            ∑ r ∈ Finset.Ioc X K, (1 : ℝ) / (((r - 1 : ℕ) : ℝ) * (r : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hpt
      _ ≤ (C_tail * Real.log t) * 1 :=
          mul_le_mul_of_nonneg_left (sum_Ioc_inv_pred_mul_le_one X K hX1)
            (by dsimp [C_tail]; have := inp.hC_HL; positivity)
      _ = C_tail * Real.log t := mul_one _
  have hsplitK : Finset.Icc 1 K = Finset.Icc 1 X ∪ Finset.Ioc X K := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisjK : Disjoint (Finset.Icc 1 X) (Finset.Ioc X K) := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hy
    omega
  have htermZ0 : termZ 0 = 0 := by simp [termZ]
  have hsymm : ∀ r : ℕ, termZ (r : ℤ) = termN r ∧ termZ (-(r : ℤ)) = termN r := by
    intro r
    rw [hZN, hZN, Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨rfl, rfl⟩
  calc ∑ n ∈ u, termZ n
      ≤ ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), termZ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hu_sub (fun n _ _ => htermZ_nn n)
    _ = (∑ r ∈ Finset.Icc 1 K, termZ (r : ℤ)) + (∑ r ∈ Finset.Icc 1 K, termZ (-(r : ℤ))) :=
        sum_Icc_neg_to_pos termZ htermZ0 K
    _ = 2 * ∑ r ∈ Finset.Icc 1 K, termN r := by
        simp_rw [(hsymm _).1, (hsymm _).2]
        ring
    _ = 2 * ((∑ r ∈ Finset.Icc 1 X, termN r) + (∑ r ∈ Finset.Ioc X K, termN r)) := by
        rw [hsplitK, Finset.sum_union hdisjK]
    _ ≤ 2 * (C_head * Real.log t + C_tail * Real.log t) := by
        linarith [hhead, htail]
    _ = C * Real.log t := by dsimp [C]; ring

end EffectiveQUE.RealObjects.RealKirillovBridge
