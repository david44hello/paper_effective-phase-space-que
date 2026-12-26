-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.HilbertShiftConductors
public import EffectiveQUE.CasimirRecurrence
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sections 2, 3, and 9.1: Uniform Spectral Bounds (Lemma 2.1, §9.1 eq. (9.3))

Proves this paper's own spectral triple-product deductions from `PublishedAutomorphicInputs` +
`target6_hilbert_weighted_shift_and_conductors`:
1. **Lemma 2.1 (`eq. (2.3)`):** Uniform triple-product bound
   `‖I_k(σ)‖ ≤ C (1 + |μ|)² L⁻¹ (log t)^{-δ₀}` across all three test spectra (a) Maass,
   (b) holomorphic/antiholomorphic, (c) Eisenstein (`r ≠ 0` and `r = 0`).
2. **Section 9.1 (`eq. (9.3)`):** Holomorphic/antiholomorphic uniform triple-product bound
   `‖I_k(σ)‖ ≤ C (1 + |μ|)² L⁻¹ (log ℓ)^{-2η}` across all three test spectra (including `h ≈ 2ℓ`).
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealSpectral

open scoped BigOperators ComplexInnerProductSpace
open MeasureTheory

/-- Real Maass triple-product period `I_k(σ) = ∫_X ψ_k \bar{ψ_{k+d}} \bar{σ} dm` (eq. (2.1)). -/
noncomputable def maassPeriod (inp : PublishedAutomorphicInputs) (φ : HeckeMaassForm)
    (d : ℤ) (σ : inp.SpecIdx d) (k : ℤ) : ℂ :=
  ∫ x, φ.psiFun k x * star (φ.psiFun (k + d) x) * star (inp.specFun d σ x) ∂liouvilleMeasure

/-- Real holomorphic discrete-series triple-product period `I_{ℓ+j}(σ)` (§9.1). -/
noncomputable def holoPeriod (inp : PublishedAutomorphicInputs) (f : HoloHeckeCuspForm)
    (d : ℤ) (σ : inp.SpecIdx d) (k : ℤ) : ℂ :=
  if _h : (f.ℓ : ℤ) ≤ k ∧ (f.ℓ : ℤ) ≤ k + d then
    ∫ x, f.psiPlusFun (k - (f.ℓ : ℤ)).toNat x *
      star (f.psiPlusFun (k + d - (f.ℓ : ℤ)).toNat x) *
      star (inp.specFun d σ x) ∂liouvilleMeasure
  else 0

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h1 : Real.exp 1 ≤ x := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private lemma self_le_pow_four {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ (4 : ℕ) := by
  have hx1 : (1 : ℝ) ≤ x ^ (3 : ℕ) := one_le_pow₀ hx
  have hx0 : 0 ≤ x := by linarith
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hx1 hx0
    _ = x ^ (4 : ℕ) := by ring

private lemma self_le_pow_two {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ (2 : ℕ) := by
  nlinarith

private lemma log_div_le_of_three_le {A B α : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) (hα : 0 ≤ α) :
    1 / (Real.log B) ^ α ≤ 1 / (Real.log A) ^ α := by
  have hlogA : 1 ≤ Real.log A := one_le_log_of_three_le hA
  have hlog_le : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB
  have hpow : (Real.log A) ^ α ≤ (Real.log B) ^ α :=
    Real.rpow_le_rpow (by linarith) hlog_le hα
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) hpow

/-- Helper for degree-6 weak subconvexity reduction (`C_cond ≤ K * T^4 * U^3`, `K ≤ 64`). -/
private lemma deg6_st_bound {L_val C_ST C_cond K T U : ℝ}
    (hC_ST : 0 < C_ST) (hT : 3 ≤ T) (hU : 1 ≤ U)
    (hK_pos : 0 < K) (hK_le : K ≤ 64)
    (hlo : T ^ (4 : ℕ) ≤ C_cond) (hhi : C_cond ≤ K * T ^ (4 : ℕ) * U ^ (3 : ℕ))
    (hst : L_val ≤ C_ST * C_cond ^ ((1 : ℝ) / 4) / (Real.log C_cond) ^ (2 * deltaZero)) :
    L_val ≤ 4 * C_ST * T * U ^ ((3 : ℝ) / 4) * (Real.log T) ^ (-(2 * deltaZero)) := by
  have hT_pos : 0 < T := by linarith
  have hU_pos : 0 < U := by linarith
  have hlog_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hT)
  have hC_ge_T : T ≤ C_cond := (self_le_pow_four (by linarith)).trans hlo
  have hC_pos : 0 < C_cond := lt_of_lt_of_le hT_pos hC_ge_T
  have hδ_pos : 0 < deltaZero := by unfold deltaZero; positivity
  have hlog_inv : 1 / (Real.log C_cond) ^ (2 * deltaZero) ≤
      (Real.log T) ^ (-(2 * deltaZero)) := by
    rw [Real.rpow_neg hlog_pos.le, ← one_div]
    exact log_div_le_of_three_le hT hC_ge_T (by positivity)
  have hK4 : K ^ ((1 : ℝ) / 4) ≤ 4 := by
    have hK_le4 : K ≤ (4 : ℝ) ^ (4 : ℕ) := by linarith
    have h1 := Real.rpow_le_rpow hK_pos.le hK_le4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h4 : ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hC_rpow : C_cond ^ ((1 : ℝ) / 4) ≤ 4 * T * U ^ ((3 : ℝ) / 4) := by
    have h1 : C_cond ^ ((1 : ℝ) / 4) ≤ (K * T ^ (4 : ℕ) * U ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hC_pos.le hhi (by norm_num)
    have h2 : (K * T ^ (4 : ℕ) * U ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) =
        K ^ ((1 : ℝ) / 4) * (T ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) * (U ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hK_pos.le (by positivity)]
    have hT4 : (T ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have hU3 : (U ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) = U ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU_pos.le]; norm_num
    rw [h2, hT4, hU3] at h1
    have hTU_nn : 0 ≤ T * U ^ ((3 : ℝ) / 4) := by positivity
    calc C_cond ^ ((1 : ℝ) / 4)
        ≤ K ^ ((1 : ℝ) / 4) * (T * U ^ ((3 : ℝ) / 4)) := by linarith
      _ ≤ 4 * (T * U ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_right hK4 hTU_nn
      _ = 4 * T * U ^ ((3 : ℝ) / 4) := by ring
  have hlogC_pos : 0 < Real.log C_cond := lt_of_lt_of_le hlog_pos (Real.log_le_log hT_pos hC_ge_T)
  have h1 : C_ST * C_cond ^ ((1 : ℝ) / 4) ≤ C_ST * (4 * T * U ^ ((3 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hC_rpow hC_ST.le
  calc L_val
      ≤ C_ST * C_cond ^ ((1 : ℝ) / 4) * (1 / (Real.log C_cond) ^ (2 * deltaZero)) := by
        simpa [div_eq_mul_inv, one_div, mul_assoc] using hst
    _ ≤ C_ST * (4 * T * U ^ ((3 : ℝ) / 4)) * (Real.log T) ^ (-(2 * deltaZero)) :=
        mul_le_mul h1 hlog_inv (by positivity) (by positivity)
    _ = 4 * C_ST * T * U ^ ((3 : ℝ) / 4) * (Real.log T) ^ (-(2 * deltaZero)) := by ring

/-- Helper for Eisenstein degree-3 weak subconvexity reduction (`C_cond ≤ K * T^2 * U^{3/2}`, `K ≤ 8`). -/
private lemma deg3_st_bound {L_val C_ST C_cond K T U : ℝ}
    (hC_ST : 0 < C_ST) (hT : 3 ≤ T) (hU : 1 ≤ U)
    (hK_pos : 0 < K) (hK_le : K ≤ 8)
    (hlo : T ^ (2 : ℕ) ≤ C_cond) (hhi : C_cond ≤ K * T ^ (2 : ℕ) * U ^ ((3 : ℝ) / 2))
    (hst : L_val ≤ C_ST * C_cond ^ ((1 : ℝ) / 2) / (Real.log C_cond) ^ (2 * deltaZero)) :
    L_val ≤ 4 * C_ST * T * U ^ ((3 : ℝ) / 4) * (Real.log T) ^ (-(2 * deltaZero)) := by
  have hT_pos : 0 < T := by linarith
  have hU_pos : 0 < U := by linarith
  have hlog_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hT)
  have hC_ge_T : T ≤ C_cond := (self_le_pow_two (by linarith)).trans hlo
  have hC_pos : 0 < C_cond := lt_of_lt_of_le hT_pos hC_ge_T
  have hδ_pos : 0 < deltaZero := by unfold deltaZero; positivity
  have hlog_inv : 1 / (Real.log C_cond) ^ (2 * deltaZero) ≤
      (Real.log T) ^ (-(2 * deltaZero)) := by
    rw [Real.rpow_neg hlog_pos.le, ← one_div]
    exact log_div_le_of_three_le hT hC_ge_T (by positivity)
  have hK2 : K ^ ((1 : ℝ) / 2) ≤ 4 := by
    have hK_le4 : K ≤ (4 : ℝ) ^ (2 : ℕ) := by linarith
    have h1 := Real.rpow_le_rpow hK_pos.le hK_le4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h4 : ((4 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hC_rpow : C_cond ^ ((1 : ℝ) / 2) ≤ 4 * T * U ^ ((3 : ℝ) / 4) := by
    have h1 : C_cond ^ ((1 : ℝ) / 2) ≤ (K * T ^ (2 : ℕ) * U ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hC_pos.le hhi (by norm_num)
    have h2 : (K * T ^ (2 : ℕ) * U ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 2) =
        K ^ ((1 : ℝ) / 2) * (T ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) *
          (U ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hK_pos.le (by positivity)]
    have hT2 : (T ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    have hU3 : (U ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 2) = U ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_mul hU_pos.le]; norm_num
    rw [h2, hT2, hU3] at h1
    have hTU_nn : 0 ≤ T * U ^ ((3 : ℝ) / 4) := by positivity
    calc C_cond ^ ((1 : ℝ) / 2)
        ≤ K ^ ((1 : ℝ) / 2) * (T * U ^ ((3 : ℝ) / 4)) := by linarith
      _ ≤ 4 * (T * U ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_right hK2 hTU_nn
      _ = 4 * T * U ^ ((3 : ℝ) / 4) := by ring
  have hlogC_pos : 0 < Real.log C_cond := lt_of_lt_of_le hlog_pos (Real.log_le_log hT_pos hC_ge_T)
  have h1 : C_ST * C_cond ^ ((1 : ℝ) / 2) ≤ C_ST * (4 * T * U ^ ((3 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hC_rpow hC_ST.le
  calc L_val
      ≤ C_ST * C_cond ^ ((1 : ℝ) / 2) * (1 / (Real.log C_cond) ^ (2 * deltaZero)) := by
        simpa [div_eq_mul_inv, one_div, mul_assoc] using hst
    _ ≤ C_ST * (4 * T * U ^ ((3 : ℝ) / 4)) * (Real.log T) ^ (-(2 * deltaZero)) :=
        mul_le_mul h1 hlog_inv (by positivity) (by positivity)
    _ = 4 * C_ST * T * U ^ ((3 : ℝ) / 4) * (Real.log T) ^ (-(2 * deltaZero)) := by ring

/-- **Lemma 2.1 (Uniform spectral triple-product bound across all `k ∈ ℤ`, eq. (2.3)):**
    Proved from `PublishedAutomorphicInputs` (`nelson_levelOne_maass`, `st19_maass_*`,
    `L_std_convexity`, `hl94_test`) and `target6`'s conductor bounds for all `σ` with
    `inp.specKind d σ ≠ .eisenstein 0` (which holds `a.e.` by `eisenstein_zero_ae`). -/
theorem lemma_2_1_maass_triple_bound (inp : PublishedAutomorphicInputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : HeckeMaassForm) (d k : ℤ) (σ : inp.SpecIdx d),
      inp.specKind d σ ≠ .eisenstein 0 →
      ‖maassPeriod inp φ d σ k‖ ≤
        C * (1 + |(inp.specKind d σ).mu|) ^ 2 * (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero) := by
  let C_sq : ℝ := 4 * inp.C_Nel * inp.C_ST ^ 2 * inp.C_HL
  let C : ℝ := Real.sqrt C_sq
  have hC_sq_pos : 0 < C_sq := by
    have := inp.hC_Nel; have := inp.hC_ST; have := inp.hC_HL; dsimp [C_sq]; positivity
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hC_sq_pos
  refine ⟨C, hC_pos, fun φ d k σ heis0 => ?_⟩
  have ht3 : 3 ≤ φ.t := φ.ht
  have ht_pos : 0 < φ.t := by linarith
  have hlog_ge : 1 ≤ Real.log φ.t := one_le_log_of_three_le ht3
  have hlog_pos : 0 < Real.log φ.t := by linarith
  have hL_pos : 0 < inp.L_ad_maass φ := inp.L_ad_maass_pos φ
  set μ := (inp.specKind d σ).mu
  have hU_ge : 1 ≤ 1 + |μ| := by linarith [abs_nonneg μ]
  have hU_pos : 0 < 1 + |μ| := by linarith
  have hrhs_nn : 0 ≤ C * (1 + |μ|) ^ 2 * (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero) := by
    positivity
  have hsq : ‖maassPeriod inp φ d σ k‖ ^ 2 ≤
      (C * (1 + |μ|) ^ 2 * (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero)) ^ 2 := by
    have hnel := inp.nelson_levelOne_maass φ d k σ heis0
    have hres_pos : 0 < inp.L_ad_res d σ := inp.L_ad_res_pos d σ heis0
    have hres_inv := inp.hl94_test d σ heis0
    obtain ⟨hstd_nn, hstd_le⟩ := inp.L_std_convexity d σ
    have hST_unified :
        inp.L_ad_maass_test φ d σ ≤
          4 * inp.C_ST * φ.t * (1 + |μ|) ^ ((3 : ℝ) / 4) * (Real.log φ.t) ^ (-(2 * deltaZero)) := by
      have hcond_M := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.2.1
      have hcond_H := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.2.2.1
      have hcond_E := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.2.2.2.1
      cases hkind : inp.specKind d σ with
      | maass r hr =>
        have hμ : μ = 1 / 4 + r ^ 2 := by simp [μ, hkind, TestSpectrumKind.mu]
        obtain ⟨hlo, hhi⟩ := hcond_M φ.t r ht3 hr
        exact deg6_st_bound inp.hC_ST ht3 hU_ge (by norm_num : (0 : ℝ) < 64) le_rfl
          hlo (by rwa [hμ]) (inp.st19_maass_cusp_maass φ d σ r hr hkind)
      | holo h hh =>
        have hμ : μ = (h : ℝ) * (1 - (h : ℝ)) := by simp [μ, hkind, TestSpectrumKind.mu]
        obtain ⟨hlo, hhi⟩ := hcond_H φ.t h ht3 hh
        exact deg6_st_bound inp.hC_ST ht3 hU_ge (by norm_num : (0 : ℝ) < 16) (by norm_num)
          hlo (by rwa [hμ]) (inp.st19_maass_cusp_holo φ d σ h hh hkind)
      | eisenstein r =>
        have hr0 : r ≠ 0 := fun hr => heis0 (by rw [hkind, hr])
        have hμ : μ = 1 / 4 + r ^ 2 := by simp [μ, hkind, TestSpectrumKind.mu]
        obtain ⟨hlo, hhi⟩ := hcond_E φ.t r ht3
        exact deg3_st_bound inp.hC_ST ht3 hU_ge (by norm_num : (0 : ℝ) < 8) le_rfl
          hlo (by rwa [hμ]) (inp.st19_maass_eisenstein φ d σ r hkind hr0)
    have hU_pow : (1 + |μ|) ^ ((1 : ℝ) / 2) * (1 + |μ|) ^ ((3 : ℝ) / 4) * (1 + |μ|) ^ ((1 : ℝ) / 4) ≤
        (1 + |μ|) ^ (4 : ℕ) := by
      rw [← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hU_ge
      norm_num
    have hlog_sq : ((Real.log φ.t) ^ (-deltaZero)) ^ 2 = (Real.log φ.t) ^ (-(2 * deltaZero)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
      congr 1; push_cast; ring
    have hC_sq_eq : C ^ 2 = C_sq := Real.sq_sqrt hC_sq_pos.le
    calc ‖maassPeriod inp φ d σ k‖ ^ 2
        ≤ inp.C_Nel * (inp.L_std d σ * inp.L_ad_maass_test φ d σ) /
            (φ.t * inp.L_ad_maass φ ^ 2 * inp.L_ad_res d σ) := by
          unfold maassPeriod; rwa [← inp.L_factor_maass]
      _ = inp.C_Nel * (inp.L_std d σ * inp.L_ad_maass_test φ d σ * (inp.L_ad_res d σ)⁻¹) *
            (φ.t⁻¹ * ((inp.L_ad_maass φ)⁻¹) ^ 2) := by
          field_simp
      _ ≤ inp.C_Nel * ((inp.C_ST * (1 + |μ|) ^ ((1 : ℝ) / 2)) *
            (4 * inp.C_ST * φ.t * (1 + |μ|) ^ ((3 : ℝ) / 4) * (Real.log φ.t) ^ (-(2 * deltaZero))) *
            (inp.C_HL * (1 + |μ|) ^ ((1 : ℝ) / 4))) * (φ.t⁻¹ * ((inp.L_ad_maass φ)⁻¹) ^ 2) := by
          have hC_Nel := inp.hC_Nel; have hC_ST := inp.hC_ST; have hC_HL := inp.hC_HL
          have hmid1 := (mul_le_mul_of_nonneg_left hST_unified hstd_nn).trans
            (mul_le_mul_of_nonneg_right hstd_le (by positivity))
          have hmid2 := (mul_le_mul_of_nonneg_right hmid1 (inv_nonneg.mpr hres_pos.le)).trans
            (mul_le_mul_of_nonneg_left hres_inv (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid2 hC_Nel.le) (by positivity)
      _ = C_sq * ((1 + |μ|) ^ ((1 : ℝ) / 2) * (1 + |μ|) ^ ((3 : ℝ) / 4) * (1 + |μ|) ^ ((1 : ℝ) / 4)) *
            ((inp.L_ad_maass φ)⁻¹) ^ 2 * (Real.log φ.t) ^ (-(2 * deltaZero)) := by
          have ht_ne : φ.t ≠ 0 := ht_pos.ne'
          dsimp [C_sq]; field_simp
      _ ≤ C_sq * (1 + |μ|) ^ (4 : ℕ) * ((inp.L_ad_maass φ)⁻¹) ^ 2 * (Real.log φ.t) ^ (-(2 * deltaZero)) := by
          gcongr
      _ = (C * (1 + |μ|) ^ 2 * (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hC_sq_eq, hlog_sq]; ring
  nlinarith [norm_nonneg (maassPeriod inp φ d σ k)]

/-- **Section 9.1 (`eq. (9.3)`) Uniform spectral triple-product bound for holomorphic discrete series:**
    Proved from `PublishedAutomorphicInputs` (`nelson_levelOne_holo`, `st19_holo_*`,
    `L_std_convexity`, `hl94_test`) and `target6`'s holomorphic conductor bounds (including
    the near-`h ≈ 2ℓ` collision) for all `σ` with `inp.specKind d σ ≠ .eisenstein 0`. -/
theorem sec9_1_holo_triple_bound (inp : PublishedAutomorphicInputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HoloHeckeCuspForm) (d : ℤ) (k : ℤ) (σ : inp.SpecIdx d),
      (f.ℓ : ℤ) ≤ k → (f.ℓ : ℤ) ≤ k + d → inp.specKind d σ ≠ .eisenstein 0 →
      ‖holoPeriod inp f d σ k‖ ≤
        C * (1 + |(inp.specKind d σ).mu|) ^ 2 * (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) := by
  let C_sq : ℝ := 4 * inp.C_Nel * inp.C_ST ^ 2 * inp.C_HL
  let C : ℝ := Real.sqrt C_sq
  have hC_sq_pos : 0 < C_sq := by
    have := inp.hC_Nel; have := inp.hC_ST; have := inp.hC_HL; dsimp [C_sq]; positivity
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hC_sq_pos
  refine ⟨C, hC_pos, fun f d k σ hk hkd heis0 => ?_⟩
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hℓ3 : (3 : ℝ) ≤ (f.ℓ : ℝ) := by linarith
  have hℓ_pos : (0 : ℝ) < (f.ℓ : ℝ) := by linarith
  have hlog_ge : 1 ≤ Real.log (f.ℓ : ℝ) := one_le_log_of_three_le hℓ3
  have hlog_pos : 0 < Real.log (f.ℓ : ℝ) := by linarith
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  set μ := (inp.specKind d σ).mu
  have hU_ge : 1 ≤ 1 + |μ| := by linarith [abs_nonneg μ]
  have hU_pos : 0 < 1 + |μ| := by linarith
  have hrhs_nn : 0 ≤ C * (1 + |μ|) ^ 2 * (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) := by
    positivity
  set j : ℕ := (k - (f.ℓ : ℤ)).toNat
  have hjd : (0 : ℤ) ≤ (j : ℤ) + d := by dsimp [j]; omega
  have hkd_nat : ((j : ℤ) + d).toNat = (k + d - (f.ℓ : ℤ)).toNat := by dsimp [j]; omega
  have hper_eq : holoPeriod inp f d σ k =
      ∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
        star (inp.specFun d σ x) ∂liouvilleMeasure := by
    simp only [holoPeriod, hk, hkd, and_self, ↓reduceDIte, j, hkd_nat]
  have hsq : ‖holoPeriod inp f d σ k‖ ^ 2 ≤
      (C * (1 + |μ|) ^ 2 * (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam))) ^ 2 := by
    have hnel := inp.nelson_levelOne_holo f d j σ hjd heis0
    have hres_pos : 0 < inp.L_ad_res d σ := inp.L_ad_res_pos d σ heis0
    have hres_inv := inp.hl94_test d σ heis0
    obtain ⟨hstd_nn, hstd_le⟩ := inp.L_std_convexity d σ
    have hST_unified :
        inp.L_ad_holo_test f d σ ≤
          4 * inp.C_ST * (f.ℓ : ℝ) * (1 + |μ|) ^ ((3 : ℝ) / 4) *
            (Real.log (f.ℓ : ℝ)) ^ (-(2 * deltaZero)) := by
      have hcond_E := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.2.2.2.2.1
      have hcond_M := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.2.2.2.2.2.1
      have hcond_H := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.2.2.2.2.2.2
      cases hkind : inp.specKind d σ with
      | maass r hr =>
        have hμ : μ = 1 / 4 + r ^ 2 := by simp [μ, hkind, TestSpectrumKind.mu]
        obtain ⟨hlo, hhi⟩ := hcond_M f.ℓ r f.hℓ hr
        exact deg6_st_bound inp.hC_ST hℓ3 hU_ge (by norm_num : (0 : ℝ) < 16) (by norm_num)
          hlo (by rwa [hμ]) (inp.st19_holo_cusp_maass f d σ r hr hkind)
      | holo h hh =>
        have hμ : μ = (h : ℝ) * (1 - (h : ℝ)) := by simp [μ, hkind, TestSpectrumKind.mu]
        obtain ⟨hlo, hhi⟩ := hcond_H f.ℓ h f.hℓ hh
        exact deg6_st_bound inp.hC_ST hℓ3 hU_ge (by norm_num : (0 : ℝ) < 8) (by norm_num)
          hlo (by rwa [hμ]) (inp.st19_holo_cusp_holo f d σ h hh hkind)
      | eisenstein r =>
        have hr0 : r ≠ 0 := fun hr => heis0 (by rw [hkind, hr])
        have hμ : μ = 1 / 4 + r ^ 2 := by simp [μ, hkind, TestSpectrumKind.mu]
        obtain ⟨hlo, hhi⟩ := hcond_E f.ℓ r f.hℓ
        exact deg3_st_bound inp.hC_ST hℓ3 hU_ge (by norm_num : (0 : ℝ) < 4) (by norm_num)
          hlo (by rwa [hμ]) (inp.st19_holo_eisenstein f d σ r hkind hr0)
    have hU_pow : (1 + |μ|) ^ ((1 : ℝ) / 2) * (1 + |μ|) ^ ((3 : ℝ) / 4) * (1 + |μ|) ^ ((1 : ℝ) / 4) ≤
        (1 + |μ|) ^ (4 : ℕ) := by
      rw [← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hU_ge
      norm_num
    have hlog_downgrade : (Real.log (f.ℓ : ℝ)) ^ (-(2 * deltaZero)) ≤
        ((Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le hlog_ge
      unfold deltaZero etaParam; push_cast; norm_num
    have hC_sq_eq : C ^ 2 = C_sq := Real.sq_sqrt hC_sq_pos.le
    calc ‖holoPeriod inp f d σ k‖ ^ 2
        ≤ inp.C_Nel * (inp.L_std d σ * inp.L_ad_holo_test f d σ) /
            ((f.ℓ : ℝ) * inp.L_ad_holo f ^ 2 * inp.L_ad_res d σ) := by
          rw [hper_eq]; rwa [← inp.L_factor_holo]
      _ = inp.C_Nel * (inp.L_std d σ * inp.L_ad_holo_test f d σ * (inp.L_ad_res d σ)⁻¹) *
            ((f.ℓ : ℝ)⁻¹ * ((inp.L_ad_holo f)⁻¹) ^ 2) := by
          field_simp
      _ ≤ inp.C_Nel * ((inp.C_ST * (1 + |μ|) ^ ((1 : ℝ) / 2)) *
            (4 * inp.C_ST * (f.ℓ : ℝ) * (1 + |μ|) ^ ((3 : ℝ) / 4) *
              (Real.log (f.ℓ : ℝ)) ^ (-(2 * deltaZero))) *
            (inp.C_HL * (1 + |μ|) ^ ((1 : ℝ) / 4))) * ((f.ℓ : ℝ)⁻¹ * ((inp.L_ad_holo f)⁻¹) ^ 2) := by
          have hC_Nel := inp.hC_Nel; have hC_ST := inp.hC_ST; have hC_HL := inp.hC_HL
          have hmid1 := (mul_le_mul_of_nonneg_left hST_unified hstd_nn).trans
            (mul_le_mul_of_nonneg_right hstd_le (by positivity))
          have hmid2 := (mul_le_mul_of_nonneg_right hmid1 (inv_nonneg.mpr hres_pos.le)).trans
            (mul_le_mul_of_nonneg_left hres_inv (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid2 hC_Nel.le) (by positivity)
      _ = C_sq * ((1 + |μ|) ^ ((1 : ℝ) / 2) * (1 + |μ|) ^ ((3 : ℝ) / 4) * (1 + |μ|) ^ ((1 : ℝ) / 4)) *
            ((inp.L_ad_holo f)⁻¹) ^ 2 * (Real.log (f.ℓ : ℝ)) ^ (-(2 * deltaZero)) := by
          have hℓ_ne : (f.ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
          dsimp [C_sq]; field_simp
      _ ≤ C_sq * (1 + |μ|) ^ (4 : ℕ) * ((inp.L_ad_holo f)⁻¹) ^ 2 *
            ((Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam))) ^ 2 := by
          gcongr
      _ = (C * (1 + |μ|) ^ 2 * (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hC_sq_eq]; ring
  nlinarith [norm_nonneg (holoPeriod inp f d σ k)]

private lemma zpow_neg_four_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-4 : ℤ) ≤ a ^ (-4 : ℤ) := by
  rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos ha 4) (pow_le_pow_left₀ ha.le hab 4)

private lemma lintegral_finset_biUnion_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset β) (t : β → Set α) (f : α → ENNReal) :
    ∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le f (t a) (⋃ i ∈ s, t i)).trans (add_le_add_right ih _)

private lemma sum_Icc_tele_le (N : ℕ) :
    ∑ ℓ ∈ Finset.Icc 6 N, (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1)) ≤ 1 / 6 := by
  by_cases hN : 6 ≤ N
  · have haux : ∀ k : ℕ, 6 ≤ k →
        ∑ ℓ ∈ Finset.Icc 6 k, (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1)) = 1 / 6 - 1 / ((k : ℝ) + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
      | succ m hm ihm =>
        rw [Finset.sum_Icc_succ_top (by omega), ihm]
        push_cast; ring
    rw [haux N hN]
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hN, Finset.sum_empty]; norm_num

/-- The single continuous spectral point `r = 0` (`TestSpectrumKind.eisenstein 0`) has measure zero
    under `inp.specMeas d`, proved directly from the continuous Plancherel measure `(1/(4π)) dr`. -/
theorem eisenstein_zero_ae (inp : PublishedAutomorphicInputs) (d : ℤ) :
    ∀ᵐ σ ∂(inp.specMeas d), inp.specKind d σ ≠ .eisenstein 0 := by
  rw [ae_iff]
  let S : Set (inp.SpecIdx d) := {σ | ¬ inp.specKind d σ ≠ .eisenstein 0}
  let E : Set (inp.SpecIdx d) := {σ | ∃ r : ℝ, inp.specKind d σ = .eisenstein r}
  have hS_eq : S = {σ | inp.specKind d σ = .eisenstein 0} := by ext σ; simp [S]
  have hS_meas : MeasurableSet S := hS_eq ▸ (inp.specEis_measurable d).2
  have hSE : S ⊆ E := fun σ hσ => ⟨0, not_not.mp hσ⟩
  let g : ℝ → ENNReal := Set.indicator ({0} : Set ℝ) 1
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_singleton 0)
  have heis := inp.weyl_eisenstein_meas d g hg_meas
  have hrhs : ENNReal.ofReal (1 / (4 * Real.pi)) * ∫⁻ r : ℝ, g r = 0 := by
    have hint : ∫⁻ r : ℝ, g r = 0 := by
      change ∫⁻ r : ℝ, ({0} : Set ℝ).indicator 1 r = 0
      rw [lintegral_indicator_one (measurableSet_singleton (0 : ℝ))]
      simp
    rw [hint, mul_zero]
  rw [hrhs] at heis
  have hle : inp.specMeas d S ≤ 0 := by
    calc inp.specMeas d S
        = ∫⁻ _ in S, (1 : ENNReal) ∂(inp.specMeas d) := (setLIntegral_one S).symm
      _ ≤ ∫⁻ σ in S, g (match inp.specKind d σ with | .eisenstein r => r | _ => 0) ∂(inp.specMeas d) := by
          refine setLIntegral_mono' hS_meas fun σ hσ => ?_
          have h0 : inp.specKind d σ = .eisenstein 0 := not_not.mp hσ
          simp [g, h0]
      _ ≤ ∫⁻ σ in E, g (match inp.specKind d σ with | .eisenstein r => r | _ => 0) ∂(inp.specMeas d) :=
          lintegral_mono_set hSE
      _ = 0 := heis
  exact nonpos_iff_eq_zero.mp hle

/-- Uniform spectral Weyl tail constant `5 * C_Weyl + 1/4` derived from the cited Weyl counting
    bounds (`weyl_maass_count`, `weyl_holo_count`) and Eisenstein Plancherel measure
    (`weyl_eisenstein_meas`). -/
noncomputable def weylTailConst (inp : PublishedAutomorphicInputs) : ℝ :=
  5 * inp.C_Weyl + 1 / 4

lemma weylTailConst_pos (inp : PublishedAutomorphicInputs) : 0 < weylTailConst inp := by
  have := inp.hC_Weyl; unfold weylTailConst; positivity

/-- **Uniform weight-shifted Weyl spectral tail bound (`Appendix B`, Proof of Prop. 2.2 & Cor. 3.3):**
    Proved from the cited Maass Weyl law (`weyl_maass_count`), holomorphic dimension bound
    (`weyl_holo_count`), and Eisenstein Plancherel measure (`weyl_eisenstein_meas`) by dyadic
    summation on Maass shells, direct summation over `6 ≤ ℓ`, and `∫ (1 + r²)⁻¹ dr = π`. -/
theorem weyl_tail_proved (inp : PublishedAutomorphicInputs) (d : ℤ) :
    (∫⁻ σ, ENNReal.ofReal ((2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-4 : ℤ)) ∂(inp.specMeas d)) ≤
      ENNReal.ofReal (weylTailConst inp) := by
  let F : inp.SpecIdx d → ENNReal :=
    fun σ => ENNReal.ofReal ((2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-4 : ℤ))
  let M_set : Set (inp.SpecIdx d) := {σ | ∃ r hr, inp.specKind d σ = .maass r hr}
  let H_set : Set (inp.SpecIdx d) := {σ | ∃ ℓ hℓ, inp.specKind d σ = .holo ℓ hℓ}
  let E_set : Set (inp.SpecIdx d) := {σ | ∃ r : ℝ, inp.specKind d σ = .eisenstein r}
  have huniv : (Set.univ : Set (inp.SpecIdx d)) = (M_set ∪ H_set) ∪ E_set := by
    ext σ; simp only [Set.mem_univ, Set.mem_union, M_set, H_set, E_set, true_iff]
    cases h : inp.specKind d σ with
    | maass r hr => exact Or.inl (Or.inl ⟨r, hr, h⟩)
    | holo ℓ hℓ => exact Or.inl (Or.inr ⟨ℓ, hℓ, h⟩)
    | eisenstein r => exact Or.inr ⟨r, h⟩
  have hsplit : ∫⁻ σ, F σ ∂(inp.specMeas d) ≤
      (∫⁻ σ in M_set, F σ ∂(inp.specMeas d)) +
      (∫⁻ σ in H_set, F σ ∂(inp.specMeas d)) +
      (∫⁻ σ in E_set, F σ ∂(inp.specMeas d)) := by
    calc ∫⁻ σ, F σ ∂(inp.specMeas d)
        = ∫⁻ σ in Set.univ, F σ ∂(inp.specMeas d) := by rw [Measure.restrict_univ]
      _ = ∫⁻ σ in (M_set ∪ H_set) ∪ E_set, F σ ∂(inp.specMeas d) := by rw [huniv]
      _ ≤ (∫⁻ σ in M_set ∪ H_set, F σ ∂(inp.specMeas d)) +
            (∫⁻ σ in E_set, F σ ∂(inp.specMeas d)) := lintegral_union_le F _ _
      _ ≤ ((∫⁻ σ in M_set, F σ ∂(inp.specMeas d)) + (∫⁻ σ in H_set, F σ ∂(inp.specMeas d))) +
            (∫⁻ σ in E_set, F σ ∂(inp.specMeas d)) := by
          gcongr; exact lintegral_union_le F M_set H_set
  -- (1) Maass dyadic shells: S_0 = {μ ≤ 1}, S_{n+1} = {2^n < μ ≤ 2^(n+1)}
  have hM_bound : ∫⁻ σ in M_set, F σ ∂(inp.specMeas d) ≤ ENNReal.ofReal (3 * inp.C_Weyl) := by
    let S : ℕ → Set (inp.SpecIdx d)
      | 0 => {σ | (∃ r hr, inp.specKind d σ = .maass r hr) ∧ (inp.specKind d σ).mu ≤ 1}
      | n + 1 => {σ | (∃ r hr, inp.specKind d σ = .maass r hr) ∧
          (2 : ℝ) ^ n < (inp.specKind d σ).mu ∧ (inp.specKind d σ).mu ≤ (2 : ℝ) ^ (n + 1)}
    have hM_sub : M_set ⊆ ⋃ n : ℕ, S n := by
      intro σ hσ
      rw [Set.mem_iUnion]
      by_cases h1 : (inp.specKind d σ).mu ≤ 1
      · exact ⟨0, hσ, h1⟩
      · have hgt : 1 < (inp.specKind d σ).mu := lt_of_not_ge h1
        have hex : ∃ n : ℕ, (inp.specKind d σ).mu ≤ (2 : ℝ) ^ n := by
          obtain ⟨n, hn⟩ := exists_nat_gt (inp.specKind d σ).mu
          refine ⟨n, hn.le.trans ?_⟩
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        classical
        let m := Nat.find hex
        have hm : (inp.specKind d σ).mu ≤ (2 : ℝ) ^ m := Nat.find_spec hex
        have hm0 : m ≠ 0 := by
          intro h0; rw [h0, pow_zero] at hm; linarith
        obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hlt : ¬ (inp.specKind d σ).mu ≤ (2 : ℝ) ^ n :=
          Nat.find_min hex (by omega : n < m)
        rw [hn_eq] at hm
        exact ⟨n + 1, hσ, lt_of_not_ge hlt, hm⟩
    have hshell0 : ∫⁻ σ in S 0, F σ ∂(inp.specMeas d) ≤ ENNReal.ofReal (inp.C_Weyl / 16) := by
      have hpt : ∀ σ ∈ S 0, F σ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-4 : ℤ)) := fun σ _ => by
        apply ENNReal.ofReal_le_ofReal
        have hbase : (2 : ℝ) ≤ 2 + |(inp.specKind d σ).mu| + |(d : ℝ)| := by
          linarith [abs_nonneg (inp.specKind d σ).mu, abs_nonneg (d : ℝ)]
        exact zpow_neg_four_anti (by norm_num) hbase
      calc ∫⁻ σ in S 0, F σ ∂(inp.specMeas d)
          ≤ ∫⁻ _ in S 0, ENNReal.ofReal ((2 : ℝ) ^ (-4 : ℤ)) ∂(inp.specMeas d) :=
            setLIntegral_mono measurable_const hpt
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-4 : ℤ)) * inp.specMeas d (S 0) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-4 : ℤ)) * ENNReal.ofReal (inp.C_Weyl * 1) := by
            gcongr; exact inp.weyl_maass_count d 1 le_rfl
        _ = ENNReal.ofReal (inp.C_Weyl / 16) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num; ring
    have hshellS : ∀ n : ℕ, ∫⁻ σ in S (n + 1), F σ ∂(inp.specMeas d) ≤
        ENNReal.ofReal (2 * inp.C_Weyl * ((1 / 8 : ℝ) ^ n)) := fun n => by
      have hpt : ∀ σ ∈ S (n + 1), F σ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-4 : ℤ)) := fun σ hσ => by
        apply ENNReal.ofReal_le_ofReal
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hbase : (2 : ℝ) ^ n ≤ 2 + |(inp.specKind d σ).mu| + |(d : ℝ)| := by
          have hμ_pos : 0 < (inp.specKind d σ).mu := lt_trans hpos hσ.2.1
          rw [abs_of_pos hμ_pos]
          linarith [hσ.2.1, abs_nonneg (d : ℝ)]
        exact zpow_neg_four_anti hpos hbase
      have hsub_n : S (n + 1) ⊆
          {σ : inp.SpecIdx d | (∃ r hr, inp.specKind d σ = .maass r hr) ∧
            (inp.specKind d σ).mu ≤ (2 : ℝ) ^ (n + 1)} :=
        fun σ hσ => ⟨hσ.1, hσ.2.2⟩
      have hmeas_le : inp.specMeas d (S (n + 1)) ≤ ENNReal.ofReal (inp.C_Weyl * (2 : ℝ) ^ (n + 1)) :=
        (measure_mono hsub_n).trans
          (inp.weyl_maass_count d ((2 : ℝ) ^ (n + 1)) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      calc ∫⁻ σ in S (n + 1), F σ ∂(inp.specMeas d)
          ≤ ∫⁻ _ in S (n + 1), ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-4 : ℤ)) ∂(inp.specMeas d) :=
            setLIntegral_mono measurable_const hpt
        _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-4 : ℤ)) * inp.specMeas d (S (n + 1)) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-4 : ℤ)) * ENNReal.ofReal (inp.C_Weyl * (2 : ℝ) ^ (n + 1)) := by
            gcongr
        _ = ENNReal.ofReal (2 * inp.C_Weyl * ((1 / 8 : ℝ) ^ n)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h2n : ((2 : ℝ) ^ n) ^ (-4 : ℤ) = ((1 / 16 : ℝ) ^ n) := by
              rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, ← pow_mul,
                mul_comm n 4, pow_mul, ← inv_pow]
              norm_num
            rw [h2n, pow_succ]
            have hmul : ((1 / 16 : ℝ) ^ n) * ((2 : ℝ) ^ n) = (1 / 8 : ℝ) ^ n := by
              rw [← mul_pow]; norm_num
            calc (1 / 16 : ℝ) ^ n * (inp.C_Weyl * ((2 : ℝ) ^ n * 2))
                = 2 * inp.C_Weyl * ((1 / 16 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
              _ = 2 * inp.C_Weyl * (1 / 8 : ℝ) ^ n := by rw [hmul]
    have htsum_geom : ∑' n : ℕ, ENNReal.ofReal (2 * inp.C_Weyl * ((1 / 8 : ℝ) ^ n)) =
        ENNReal.ofReal (16 / 7 * inp.C_Weyl) := by
      have hsumm : Summable (fun n : ℕ => 2 * inp.C_Weyl * ((1 / 8 : ℝ) ^ n)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := inp.hC_Weyl; positivity) hsumm]
      congr 1
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hsplit_tsum : (∑' n : ℕ, ∫⁻ σ in S n, F σ ∂(inp.specMeas d)) ≤
        (∫⁻ σ in S 0, F σ ∂(inp.specMeas d)) +
          ∑' n : ℕ, ∫⁻ σ in S (n + 1), F σ ∂(inp.specMeas d) := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      cases N with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ', add_comm]
        gcongr
        exact ENNReal.sum_le_tsum (Finset.range k)
    calc ∫⁻ σ in M_set, F σ ∂(inp.specMeas d)
        ≤ ∫⁻ σ in ⋃ n : ℕ, S n, F σ ∂(inp.specMeas d) := lintegral_mono_set hM_sub
      _ ≤ ∑' n : ℕ, ∫⁻ σ in S n, F σ ∂(inp.specMeas d) := lintegral_iUnion_le S F
      _ ≤ (∫⁻ σ in S 0, F σ ∂(inp.specMeas d)) +
            ∑' n : ℕ, ∫⁻ σ in S (n + 1), F σ ∂(inp.specMeas d) := hsplit_tsum
      _ ≤ ENNReal.ofReal (inp.C_Weyl / 16) +
            ∑' n : ℕ, ENNReal.ofReal (2 * inp.C_Weyl * ((1 / 8 : ℝ) ^ n)) :=
          add_le_add hshell0 (ENNReal.tsum_le_tsum hshellS)
      _ = ENNReal.ofReal (inp.C_Weyl / 16) + ENNReal.ofReal (16 / 7 * inp.C_Weyl) := by
          rw [htsum_geom]
      _ = ENNReal.ofReal (inp.C_Weyl / 16 + 16 / 7 * inp.C_Weyl) :=
          (ENNReal.ofReal_add (by have := inp.hC_Weyl; positivity)
            (by have := inp.hC_Weyl; positivity)).symm
      _ ≤ ENNReal.ofReal (3 * inp.C_Weyl) := by
          apply ENNReal.ofReal_le_ofReal; linarith [inp.hC_Weyl]
  -- (2) Holomorphic discrete series shells: H_ℓ = {specKind = .holo ℓ _} for 6 ≤ ℓ ≤ |d|
  have hH_bound : ∫⁻ σ in H_set, F σ ∂(inp.specMeas d) ≤ ENNReal.ofReal (2 * inp.C_Weyl) := by
    let N : ℕ := d.natAbs
    let H : ℕ → Set (inp.SpecIdx d) := fun ℓ =>
      if hℓ : 6 ≤ ℓ then {σ | inp.specKind d σ = .holo ℓ hℓ} else ∅
    have hH_sub : H_set ⊆ ⋃ ℓ ∈ Finset.Icc 6 N, H ℓ := by
      rintro σ ⟨ℓ, hℓ, hkind⟩
      rw [Set.mem_iUnion₂]
      have hle_d : (ℓ : ℤ) ≤ |d| := inp.specKind_holo_le d σ ℓ hℓ hkind
      have hle_N : ℓ ≤ N := by
        have : (ℓ : ℤ) ≤ (N : ℤ) := by simpa [N, Int.natCast_natAbs] using hle_d
        omega
      exact ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ, hle_N⟩, by simp [H, hℓ, hkind]⟩
    have hshellH : ∀ ℓ ∈ Finset.Icc 6 N, ∫⁻ σ in H ℓ, F σ ∂(inp.specMeas d) ≤
        ENNReal.ofReal (inp.C_Weyl * (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1))) := fun ℓ hmem => by
      have hℓ : 6 ≤ ℓ := (Finset.mem_Icc.mp hmem).1
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have hpt : ∀ σ ∈ H ℓ, F σ ≤ ENNReal.ofReal (((ℓ : ℝ)) ^ (-4 : ℤ)) := fun σ hσ => by
        have hkind : inp.specKind d σ = .holo ℓ hℓ := by simpa [H, hℓ] using hσ
        apply ENNReal.ofReal_le_ofReal
        have hμ_abs : |(inp.specKind d σ).mu| = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
          rw [hkind, TestSpectrumKind.mu]
          have h6 : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
          rw [abs_of_nonpos (by nlinarith)]; ring
        have hbase : (ℓ : ℝ) ≤ 2 + |(inp.specKind d σ).mu| + |(d : ℝ)| := by
          rw [hμ_abs]
          have h6 : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
          nlinarith [abs_nonneg (d : ℝ)]
        exact zpow_neg_four_anti hℓ_pos hbase
      have hmeas_le : inp.specMeas d (H ℓ) ≤ ENNReal.ofReal (inp.C_Weyl * (ℓ : ℝ)) := by
        simpa [H, hℓ] using inp.weyl_holo_count d ℓ hℓ
      have htele : (ℓ : ℝ) ^ (-4 : ℤ) * (ℓ : ℝ) ≤ 1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1) := by
        have h6 : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        have h1 : (ℓ : ℝ) ^ (-4 : ℤ) * (ℓ : ℝ) = 1 / ((ℓ : ℝ) ^ 3) := by
          rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
          field_simp
        have h2 : 1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1) = 1 / ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) := by
          field_simp; ring
        rw [h1, h2]
        apply one_div_le_one_div_of_le (by positivity)
        have hcube : (ℓ : ℝ) ^ 3 = (ℓ : ℝ) * ((ℓ : ℝ) * (ℓ : ℝ)) := by ring
        nlinarith
      calc ∫⁻ σ in H ℓ, F σ ∂(inp.specMeas d)
          ≤ ∫⁻ _ in H ℓ, ENNReal.ofReal (((ℓ : ℝ)) ^ (-4 : ℤ)) ∂(inp.specMeas d) :=
            setLIntegral_mono measurable_const hpt
        _ = ENNReal.ofReal (((ℓ : ℝ)) ^ (-4 : ℤ)) * inp.specMeas d (H ℓ) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((ℓ : ℝ)) ^ (-4 : ℤ)) * ENNReal.ofReal (inp.C_Weyl * (ℓ : ℝ)) := by gcongr
        _ = ENNReal.ofReal (inp.C_Weyl * ((ℓ : ℝ) ^ (-4 : ℤ) * (ℓ : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ENNReal.ofReal (inp.C_Weyl * (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1))) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_left htele inp.hC_Weyl.le
    have htele_sum : ∑ ℓ ∈ Finset.Icc 6 N, (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1)) ≤ 2 := by
      linarith [sum_Icc_tele_le N]
    calc ∫⁻ σ in H_set, F σ ∂(inp.specMeas d)
        ≤ ∫⁻ σ in ⋃ ℓ ∈ Finset.Icc 6 N, H ℓ, F σ ∂(inp.specMeas d) := lintegral_mono_set hH_sub
      _ ≤ ∑ ℓ ∈ Finset.Icc 6 N, ∫⁻ σ in H ℓ, F σ ∂(inp.specMeas d) :=
          lintegral_finset_biUnion_le _ _ _ _
      _ ≤ ∑ ℓ ∈ Finset.Icc 6 N, ENNReal.ofReal (inp.C_Weyl * (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1))) :=
          Finset.sum_le_sum hshellH
      _ = ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 6 N, inp.C_Weyl * (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro ℓ hmem
          have hℓ : 6 ≤ ℓ := (Finset.mem_Icc.mp hmem).1
          have hC := inp.hC_Weyl
          have hdiff : 0 ≤ 1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1) := by
            have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hℓpos (by linarith))
          exact mul_nonneg hC.le hdiff
      _ = ENNReal.ofReal (inp.C_Weyl * ∑ ℓ ∈ Finset.Icc 6 N, (1 / (ℓ : ℝ) - 1 / ((ℓ : ℝ) + 1))) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (2 * inp.C_Weyl) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [inp.hC_Weyl, htele_sum]
  -- (3) Continuous Eisenstein spectrum: (1/(4π)) ∫ (1 + r²)⁻¹ dr = 1/4
  have hE_bound : ∫⁻ σ in E_set, F σ ∂(inp.specMeas d) ≤ ENNReal.ofReal (1 / 4) := by
    let g : ℝ → ENNReal := fun r => ENNReal.ofReal ((1 + r ^ 2)⁻¹)
    have hg_meas : Measurable g :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_id.pow_const 2)).inv)
    have hpt : ∀ σ ∈ E_set,
        F σ ≤ g (match inp.specKind d σ with | .eisenstein r => r | _ => 0) := by
      rintro σ ⟨r, hr⟩
      dsimp only [F, g]
      rw [hr]
      apply ENNReal.ofReal_le_ofReal
      have h1 : (1 : ℝ) ≤ 1 + r ^ 2 := by nlinarith
      have h2 : 1 + r ^ 2 ≤ 2 + |(TestSpectrumKind.eisenstein r).mu| + |(d : ℝ)| := by
        simp only [TestSpectrumKind.mu]
        rw [abs_of_nonneg (by positivity)]
        linarith [abs_nonneg (d : ℝ)]
      calc (2 + |(TestSpectrumKind.eisenstein r).mu| + |(d : ℝ)|) ^ (-4 : ℤ)
          ≤ (1 + r ^ 2) ^ (-4 : ℤ) := zpow_neg_four_anti (by positivity) h2
        _ ≤ (1 + r ^ 2) ^ (-1 : ℤ) := zpow_le_zpow_right₀ h1 (by norm_num)
        _ = (1 + r ^ 2)⁻¹ := zpow_neg_one _
    have hint_r : ∫⁻ r : ℝ, g r = ENNReal.ofReal Real.pi := by
      have hint : Integrable (fun r : ℝ => (1 + r ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun r => by positivity)]
      rw [integral_univ_inv_one_add_sq]
    calc ∫⁻ σ in E_set, F σ ∂(inp.specMeas d)
        ≤ ∫⁻ σ in E_set, g (match inp.specKind d σ with | .eisenstein r => r | _ => 0) ∂(inp.specMeas d) :=
          setLIntegral_mono' (inp.specEis_measurable d).1 hpt
      _ = ENNReal.ofReal (1 / (4 * Real.pi)) * ∫⁻ r : ℝ, g r := inp.weyl_eisenstein_meas d g hg_meas
      _ = ENNReal.ofReal (1 / (4 * Real.pi)) * ENNReal.ofReal Real.pi := by rw [hint_r]
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  calc ∫⁻ σ, F σ ∂(inp.specMeas d)
      ≤ (∫⁻ σ in M_set, F σ ∂(inp.specMeas d)) +
          (∫⁻ σ in H_set, F σ ∂(inp.specMeas d)) +
          (∫⁻ σ in E_set, F σ ∂(inp.specMeas d)) := hsplit
    _ ≤ ENNReal.ofReal (3 * inp.C_Weyl) + ENNReal.ofReal (2 * inp.C_Weyl) + ENNReal.ofReal (1 / 4) :=
        add_le_add (add_le_add hM_bound hH_bound) hE_bound
    _ = ENNReal.ofReal (weylTailConst inp) := by
        have hC := inp.hC_Weyl
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; unfold weylTailConst; ring

end EffectiveQUE.RealObjects.RealSpectral
