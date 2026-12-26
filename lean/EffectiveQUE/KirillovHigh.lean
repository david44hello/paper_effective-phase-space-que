-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.KirillovWhittaker
import EffectiveQUE.KirillovPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# High-frequency tails

Pass the derivative bounds to Fourier space. For each order the profile
derivative belongs to L². The derivative multiplier formula is proved
against smooth compactly supported tests, so no L¹ assumption on the
original profile is needed.
-/
noncomputable section
namespace EffectiveQUE.Kirillov
open MeasureTheory Set Filter FourierTransform Complex
open scoped SchwartzMap ContDiff

private abbrev Ltwo := Lp (α := ℝ) ℂ 2 volume

private theorem pairing {f : ℝ → ℂ} (hf : MemLp f 2 volume) (g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, g x * (𝓕 (hf.toLp f) : Ltwo) x) = ∫ x : ℝ, (𝓕 g) x * f x := by
  calc
    _ = Lp.toTemperedDistribution (𝓕 (hf.toLp f) : Ltwo) g := by
      rw [Lp.toTemperedDistribution_apply]; rfl
    _ = Lp.toTemperedDistribution (hf.toLp f) (𝓕 g) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = _ := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]

private theorem derivative_ae {f d : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hd : MemLp d 2 volume) (he : ∀ x, HasDerivAt f (d x) x) :
    ∀ᵐ v : ℝ, (𝓕 (hd.toLp d) : Ltwo) v =
      (2*Real.pi*I*(v:ℂ)) * (𝓕 (hf.toLp f) : Ltwo) v := by
  have hF := (Lp.memLp (𝓕 (hf.toLp f) : Ltwo)).locallyIntegrable (by norm_num)
  have hD := (Lp.memLp (𝓕 (hd.toLp d) : Ltwo)).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hD
    (hF.continuous_mul (by fun_prop : Continuous fun v : ℝ => 2*Real.pi*I*(v:ℂ)))
  intro g hg hc
  have hg₁ : HasCompactSupport (ofRealCLM ∘ g) := hc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (ofRealCLM ∘ g) := by fun_prop
  let G := hg₁.toSchwartzMap hg₂
  let H := fun v : ℝ => (-2*Real.pi*I*ofRealCLM v) • G v
  have hcH : HasCompactSupport H :=
    HasCompactSupport.smul_left (f := fun v : ℝ => -2*Real.pi*I*(v:ℂ)) hg₁
  have hdH : ContDiff ℝ ∞ H := by unfold H; fun_prop
  let W := hcH.toSchwartzMap hdH
  have hi : Integrable (fun x : ℝ => x • G x) :=
    (show Continuous (fun x : ℝ => x • G x) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_left (f := id) hg₁)
  have hw (x : ℝ) : HasDerivAt (⇑(𝓕 G : 𝓢(ℝ, ℂ))) ((𝓕 W) x) x := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact Real.hasDerivAt_fourier G.integrable hi x
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u' := ⇑(𝓕 W : 𝓢(ℝ, ℂ))) (v' := d)
    (fun x _ => hw x) (fun x _ => he x)
    (((𝓕 G).memLp 2 volume).integrable_mul hd) (((𝓕 W).memLp 2 volume).integrable_mul hf)
    (((𝓕 G).memLp 2 volume).integrable_mul hf)
  calc
    _ = ∫ x : ℝ, (𝓕 G) x * d x := by simpa [G] using pairing hd G
    _ = -∫ x : ℝ, (𝓕 W) x * f x := ibp
    _ = _ := by
      rw [← pairing hf W, ← integral_neg]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change -((-2*Real.pi*I*(x:ℂ))*((g x:ℝ):ℂ) * (𝓕 (hf.toLp f) : Ltwo) x) =
        g x • (2*Real.pi*I*(x:ℂ) * (𝓕 (hf.toLp f) : Ltwo) x)
      rw [Complex.real_smul]
      ring

private theorem smooth (t : ℝ) (k : ℤ) : ContDiff ℝ ∞ (kirillovG t k) := by
  have eq (y : ℝ) : kirillovG t k y =
      (-1:ℂ)^k * ((1 / Real.sqrt (1+y^2) : ℝ):ℂ) *
        exp (I * (kirillovPhase t k 0 y : ℂ)) := by simpa using phase_formula t k 0 y
  rw [show kirillovG t k = _ from funext eq]
  change ContDiff ℝ ∞ (fun x : ℝ => (-1:ℂ)^k * ofRealCLM (1/Real.sqrt (1+x^2)) *
    exp (I * ofRealCLM (kirillovPhase t k 0 x)))
  have hφ : ContDiff ℝ ∞ (kirillovPhase t k 0) := by
    have h : ContDiff ℝ ∞ Real.arctan := Real.contDiff_arctan
    unfold kirillovPhase
    fun_prop (disch := intros; positivity)
  have ha : ContDiff ℝ ∞ (fun x : ℝ => 1/Real.sqrt (1+x^2)) := by
    fun_prop (disch := intros; positivity)
  exact (contDiff_const.mul (ofRealCLM.contDiff.comp ha)).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp hφ)))

private theorem memD {t : ℝ} (ht : 3 ≤ t) (k : ℤ) (j : ℕ) :
    MemLp (iteratedDeriv j (kirillovG t k)) 2 volume := by
  have hc := (smooth t k).continuous_iteratedDeriv j (by simp)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  obtain ⟨C,_,hh⟩ := high j
  apply (integrable_inv_one_add_sq.const_mul ((C * (1+t+|(k:ℝ)|)^j)^2)).mono'
    (by fun_prop)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((hh t k ht).1 x) 2).trans
  rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]


private theorem iter_multiplier {t : ℝ} (ht : 3 ≤ t) (k : ℤ) (j : ℕ) :
    ∀ᵐ v : ℝ, (𝓕 ((memD ht k j).toLp _) : Ltwo) v =
      (2*Real.pi*I*(v:ℂ))^j * (𝓕 (kirillovGL2 t k) : Ltwo) v := by
  induction j with
  | zero =>
    have e : (memD ht k 0).toLp _ = kirillovGL2 t k := by
      simp only [iteratedDeriv_zero, kirillovGL2]
    rw [e]
    simp
  | succ j ih =>
    have h (x : ℝ) : HasDerivAt (iteratedDeriv j (kirillovG t k))
        (iteratedDeriv (j+1) (kirillovG t k) x) x := by
      rw [iteratedDeriv_succ]
      exact ((smooth t k).differentiable_iteratedDeriv j
        ((Nat.cast_lt.mpr (Nat.lt_succ_self j)).trans_le (by simp)) x).hasDerivAt
    filter_upwards [derivative_ae (memD ht k j) (memD ht k (j+1)) h, ih] with v he hv
    rw [he,hv,pow_succ]
    ring

private theorem spectral_mass {d : ℝ → ℂ} (hd : MemLp d 2 volume) :
    ∫ v : ℝ, ‖(𝓕 (hd.toLp _) : Ltwo) v‖^2 = ∫ x : ℝ, ‖d x‖^2 := by
  have eq (f : Ltwo) : ∫ x : ℝ, ‖f x‖^2 = ‖f‖^2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have h := L2.inner_def (𝕜 := ℂ) f f
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
    simp only [Complex.ofReal_pow]
    exact h.symm
  rw [eq, Lp.norm_fourier_eq, ← eq]
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp] with x hx
  rw [hx]

/-- Fourier tail estimate of order j. This version retains the 2π multiplier
and precedes the scalar normalization of the Whittaker function. -/
public theorem high_frequency_tail (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V →
      ∫ v in {v : ℝ | V ≤ |v|}, ‖(FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v‖^2 ≤
        C * ((1+t+|(k:ℝ)|)/(2*Real.pi*V))^(2*j) := by
  obtain ⟨C,hc,hh⟩ := high j
  refine ⟨C^2*Real.pi,by positivity,?_⟩
  intro t k V ht hv
  let s := {v : ℝ | V ≤ |v|}
  let G := (𝓕 (kirillovGL2 t k) : Ltwo)
  let D := (𝓕 ((memD ht k j).toLp _) : Ltwo)
  have hs : MeasurableSet s := (isClosed_le continuous_const continuous_abs).measurableSet
  have hi : Integrable fun v => ‖D v‖^2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp D).aestronglyMeasurable).mp (Lp.memLp D)
  have ub : (∫ v in s, (2*Real.pi*V)^(2*j)*‖G v‖^2) ≤ ∫ v : ℝ, ‖D v‖^2 := by
    apply le_trans _ (setIntegral_le_integral (s := s) hi (ae_of_all _ fun v => sq_nonneg _))
    apply integral_mono_of_nonneg (ae_of_all _ fun v => by dsimp; positivity) hi.integrableOn
    filter_upwards [ae_restrict_of_ae (iter_multiplier ht k j), ae_restrict_mem hs] with v he hs'
    change D v = (2*Real.pi*I*(v:ℂ))^j * G v at he
    rw [he, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_pow _ _ 2, ← pow_mul,
      Nat.mul_comm j 2]
    norm_num
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs' (by positivity)) _)
      (sq_nonneg _)
  unfold D at ub
  rw [integral_const_mul, spectral_mass (memD ht k j)] at ub
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact ub.trans (hh t k ht).2

end EffectiveQUE.Kirillov
