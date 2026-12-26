-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Constructive Non-Vacuity Witnesses for Structured External Family Interfaces

Constructively witnesses `MaassPhaseSpaceFamily` (with a valid `MaassRepData` at every spectral
parameter `t ≥ 3`) and `HoloDiscreteSeriesFamily` (with a valid `HoloRepData` at every weight
`2ℓ ≥ 12`), guaranteeing that Targets 7 and 8 are non-vacuous across the full spectral range.
-/

@[expose] public section

namespace EffectiveQUE

open scoped ComplexInnerProductSpace

private lemma one_le_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have he : Real.exp 1 ≤ t := by
    have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he

private lemma log_ge_three_halves_of_six_le {x : ℝ} (hx : 6 ≤ x) :
    (3 / 2 : ℝ) ≤ Real.log x := by
  have hexp : Real.exp (3 / 2 : ℝ) ≤ 6 := by
    have h1 : Real.exp 1 ≤ (2.72 : ℝ) := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have h3 : Real.exp (3 : ℝ) ≤ 36 := by
      have he3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he3]
      calc
        (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
        _ ≤ 36 := by norm_num
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp (3 : ℝ) := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  calc
    (3 / 2 : ℝ) = Real.log (Real.exp (3 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 6 := Real.log_le_log (Real.exp_pos _) hexp
    _ ≤ Real.log x := Real.log_le_log (by norm_num) hx

private lemma log_log_ge_one_third_of_six_le {x : ℝ} (hx : 6 ≤ x) :
    (1 / 3 : ℝ) ≤ Real.log (Real.log x) := by
  have hlog : (3 / 2 : ℝ) ≤ Real.log x := log_ge_three_halves_of_six_le hx
  have hexp : Real.exp (1 / 3 : ℝ) ≤ (3 / 2 : ℝ) := by
    have h1 : Real.exp 1 ≤ (2.72 : ℝ) := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hcube : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    by_contra hgt
    push Not at hgt
    have : (3 / 2 : ℝ) ^ 3 < (Real.exp (1 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    rw [hcube] at this
    linarith [show (2.72 : ℝ) < (3 / 2 : ℝ) ^ 3 by norm_num]
  calc
    (1 / 3 : ℝ) = Real.log (Real.exp (1 / 3 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log (3 / 2 : ℝ) := Real.log_le_log (Real.exp_pos _) hexp
    _ ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) hlog

private lemma cube_le_inv_pow32 {r ε : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    r ^ 3 ≤ (ε * r) ^ (-32 : ℤ) := by
  have hprod_pos : 0 < ε * r := mul_pos hε0 hr0
  have hprod_le : ε * r ≤ 1 := by nlinarith
  have hpow_le : (ε * r) ^ (32 : ℕ) ≤ 1 := pow_le_one₀ hprod_pos.le hprod_le
  have hinv : (1 : ℝ) ≤ ((ε * r) ^ (32 : ℕ))⁻¹ :=
    one_le_inv₀ (pow_pos hprod_pos 32) |>.mpr hpow_le
  have hcube : r ^ 3 ≤ 1 := pow_le_one₀ hr0.le (by linarith)
  rw [zpow_neg]
  norm_cast
  linarith

private lemma zero_isSelfAdjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : IsSelfAdjoint (0 : H →L[ℂ] H) := by
  change ContinuousLinearMap.adjoint (0 : H →L[ℂ] H) = 0
  exact map_zero _

/-- Constructive non-vacuity witness for `MaassPhaseSpaceFamily` at every spectral parameter `t ≥ 3`. -/
theorem nonempty_maass_phase_space_family :
    ∃ fam : MaassPhaseSpaceFamily, ∀ t : ℝ, 3 ≤ t → ∃ rep : MaassRepData fam, rep.t = t := by
  let fam : MaassPhaseSpaceFamily := {
    Obs := ℝ
    normC := fun _ F => |F|
    normC_nonneg := fun _ F => abs_nonneg F
    normC_mono := fun _ _ => le_rfl
    mF := fun F => (F : ℂ)
    mF_bound := fun F => by simp
    Center := Unit
    r₀ := 1 / 4
    hr₀_pos := by norm_num
    hr₀_le := le_rfl
    mBall := fun _ r => r ^ 3
    c_vol := 1
    hc_vol := by norm_num
    mBall_lower := fun _ r _ _ => by simp
    C_HL := 1
    hC_HL := by norm_num
    C_triv := 1
    hC_triv := by norm_num
    C_spec := 1
    hC_spec := by norm_num
    C_I := 1
    hC_I := by norm_num
    C_parseval := 1
    hC_parseval := by norm_num
    T₀ := 3
    hT₀ := le_rfl
    C_Z := 1
    hC_Z := by norm_num
    C_unf := 1
    hC_unf := by norm_num
    C_anc := 1
    hC_anc := by norm_num
    C_cut := 1
    hC_cut := by norm_num
  }
  refine ⟨fam, fun t ht => ?_⟩
  have hlog : 1 ≤ Real.log t := one_le_log_of_three_le ht
  have hlog_pos : 0 < Real.log t := by linarith
  let rep : MaassRepData fam := {
    H := lp (fun _ : ℤ => ℂ) 2
    ψ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℤ => ℂ) 2))
    phase := fun _ => 1
    phase_zero := rfl
    phase_norm := fun _ => norm_one
    t := t
    ht := ht
    L := 1
    hL_pos := by norm_num
    hL_lower := by simpa [fam] using hlog
    coeff := fun F d _ => if d = 0 then (F : ℂ) else 0
    modeOp := fun _ _ => 0
    modeOp_basis := fun F d k => by
      by_cases hd : d = 0 <;> simp [fam, hd]
    fullOp := fun _ => 0
    fullOp_hasSum := fun _ => hasSum_zero
    coeff_trivial := fun F d _ => by
      by_cases hd : d = 0
      · simp [fam, hd]
      · simp only [fam, hd, ↓reduceIte, sub_zero, norm_zero]; positivity
    regime1_spectral := fun F d _ => by
      by_cases hd : d = 0
      · simp only [fam, hd, ↓reduceIte, sub_self, norm_zero]; positivity
      · simp only [fam, hd, ↓reduceIte, sub_zero, norm_zero]; positivity
    SpecIdx := Empty
    instSpecMeas := ⊤
    specMeas := 0
    specMu := Empty.elim
    specMu_range := fun σ => Empty.elim σ
    specI := fun _ σ => Empty.elim σ
    specI_rec := fun _ σ => Empty.elim σ
    specI_bound := fun _ σ => Empty.elim σ
    specWeight := fun _ _ σ => Empty.elim σ
    specWeight_nonneg := fun _ _ σ => Empty.elim σ
    specWeight_bound := fun F d => by simp
    regime2_parseval := fun F d _ => by
      by_cases hd : d = 0 <;> simp [fam, hd]
    Z := 0
    hZ_nonneg := le_rfl
    shifted_conv_bound := fun _ κ _ _ => by
      change 0 ≤ (1 : ℝ) * ((1 : ℝ) ^ κ *
        (Real.log t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
        (Real.log t) ^ (-2 : ℤ))
      positivity
    α := fun _ => 1
    unfolded_small_k := fun _ F d _ _ => by
      have hnonneg : 0 ≤ (1 : ℝ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * |F| *
          (0 + (Real.log t) ^ (-2 : ℤ)) := by positivity
      by_cases hd : d = 0 <;> simpa [fam, hd] using hnonneg
    anchor_telescoping := fun _ _ _ => by
      change |(1 : ℝ) - 1| ≤ (1 : ℝ) * (Real.log t) ^ (etaParam ^ 2 / 80) *
        (0 + (Real.log t) ^ (-(1 : ℝ) / 2))
      rw [sub_self, abs_zero]
      positivity
    ballOp := fun _ _ => 0
    ballOp_selfAdjoint := fun _ _ => zero_isSelfAdjoint
    radial_cutoff := fun _ r ε hr0 hr hε0 hε => by
      refine ⟨r ^ 3, r ^ 3, zero_isSelfAdjoint, zero_isSelfAdjoint, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u; simp [fam]
      · exact Complex.ofReal_im _
      · exact Complex.ofReal_im _
      · exact (Complex.ofReal_re _).le
      · exact (Complex.ofReal_re _).ge
      · simp only [fam, Complex.ofReal_re, sub_self]
        positivity
      · simp only [fam, one_mul, abs_of_pos (pow_pos hr0 3)]
        exact cube_le_inv_pow32 hr0 hr hε0 hε
      · simp only [fam, one_mul, abs_of_pos (pow_pos hr0 3)]
        exact cube_le_inv_pow32 hr0 hr hε0 hε
  }
  exact ⟨rep, rfl⟩

/-- Constructive non-vacuity witness for `HoloDiscreteSeriesFamily` at every weight `2ℓ ≥ 12`. -/
theorem nonempty_holo_discrete_series_family :
    ∃ fam : HoloDiscreteSeriesFamily, ∀ ℓ : ℕ, 6 ≤ ℓ → ∃ rep : HoloRepData fam, rep.ℓ = ℓ := by
  let fam : HoloDiscreteSeriesFamily := {
    Obs := ℝ
    normC := fun _ F => |F|
    normC_nonneg := fun _ F => abs_nonneg F
    normC_mono := fun _ _ => le_rfl
    mF := fun F => (F : ℂ)
    mF_bound := fun F => by simp
    conjObs := fun F => F
    normC_conjObs := fun _ _ => le_rfl
    mF_conjObs := fun F => by simp
    Center := Unit
    r₀ := 1 / 4
    hr₀_pos := by norm_num
    hr₀_le := le_rfl
    mBall := fun _ r => r ^ 3
    c_vol := 1
    hc_vol := by norm_num
    mBall_lower := fun _ r _ _ => by simp
    C_HS := 100
    hC_HS := by norm_num
    C_cross := 1
    hC_cross := by norm_num
    C_triv := 1
    hC_triv := by norm_num
    C_spec := 1
    hC_spec := by norm_num
    C_I := 1
    hC_I := by norm_num
    C_parseval := 1
    hC_parseval := by norm_num
    L₀ := 6
    hL₀ := le_rfl
    C_holo_small := 1
    hC_holo_small := by norm_num
    C_cut := 1
    hC_cut := by norm_num
  }
  refine ⟨fam, fun ℓ hℓ => ?_⟩
  have hℓR : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog : (3 / 2 : ℝ) ≤ Real.log (ℓ : ℝ) := log_ge_three_halves_of_six_le hℓR
  have hlog_pos : 0 < Real.log (ℓ : ℝ) := by linarith
  have hll : (1 / 3 : ℝ) ≤ Real.log (Real.log (ℓ : ℝ)) := log_log_ge_one_third_of_six_le hℓR
  have hHS : (1 : ℝ)⁻¹ ≤ (100 : ℝ) * Real.log (ℓ : ℝ) * (Real.log (Real.log (ℓ : ℝ))) ^ 3 := by
    have hcube : (1 / 27 : ℝ) ≤ (Real.log (Real.log (ℓ : ℝ))) ^ 3 := by
      have : ((1 / 3 : ℝ)) ^ 3 ≤ (Real.log (Real.log (ℓ : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hll 3
      linarith [show ((1 / 3 : ℝ)) ^ 3 = 1 / 27 by norm_num]
    nlinarith
  let rep : HoloRepData fam := {
    H_plus := lp (fun _ : ℕ => ℂ) 2
    H_minus := lp (fun _ : ℕ => ℂ) 2
    ψPlus := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ => ℂ) 2))
    ψMinus := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ => ℂ) 2))
    ℓ := ℓ
    hℓ := hℓ
    L := 1
    hL_pos := by norm_num
    hL_lower := by simpa [fam] using hHS
    coeffPlus := fun F d _ => if d = 0 then (F : ℂ) else 0
    coeffMinus := fun F d _ => if d = 0 then (F : ℂ) else 0
    modeOpPlus := fun _ _ => 0
    modeOpPlus_basis := fun F d j => by
      by_cases hd : d = 0 <;> simp [fam, hd]
    modeOpMinus := fun _ _ => 0
    modeOpMinus_basis := fun F d j => by
      by_cases hd : d = 0 <;> simp [fam, hd]
    fullOpPlus := fun _ => 0
    fullOpPlus_hasSum := fun _ => hasSum_zero
    fullOpMinus := fun _ => 0
    fullOpMinus_hasSum := fun _ => hasSum_zero
    crossPM := fun _ => 0
    crossMP := fun _ => 0
    crossModePM := fun _ _ => 0
    crossModeMP := fun _ _ => 0
    crossPM_hasSum := fun _ => hasSum_zero
    crossMP_hasSum := fun _ => hasSum_zero
    crossModePM_vanish := fun _ _ _ => rfl
    crossModeMP_vanish := fun _ _ _ => rfl
    crossModePM_bound := fun F d => by
      change ‖(0 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)‖ ≤
        (1 : ℝ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * |F|
      rw [norm_zero]
      positivity
    crossModeMP_bound := fun F d => by
      change ‖(0 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)‖ ≤
        (1 : ℝ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * |F|
      rw [norm_zero]
      positivity
    coeff_conj_symm := fun F d _ => by
      by_cases hd : d = 0 <;> simp [fam, hd]
    coeffPlus_trivial := fun F d _ => by
      by_cases hd : d = 0
      · simp [fam, hd]
      · simp only [fam, hd, ↓reduceIte, sub_zero, norm_zero]; positivity
    regime1_spectral := fun F d _ => by
      by_cases hd : d = 0
      · simp only [fam, hd, ↓reduceIte, sub_self, norm_zero]; positivity
      · simp only [fam, hd, ↓reduceIte, sub_zero, norm_zero]; positivity
    SpecIdx := Empty
    instSpecMeas := ⊤
    specMeas := 0
    specMu := Empty.elim
    specMu_range := fun σ => Empty.elim σ
    specI := fun _ σ => Empty.elim σ
    specI_rec := fun _ σ => Empty.elim σ
    specI_bound := fun _ σ => Empty.elim σ
    specWeight := fun _ _ σ => Empty.elim σ
    specWeight_nonneg := fun _ _ σ => Empty.elim σ
    specWeight_bound := fun F d => by simp
    regime2_parseval := fun F d _ _ => by
      by_cases hd : d = 0 <;> simp [fam, hd]
    regime3_small_L := fun _ _ F d _ _ _ => by
      have hnonneg : 0 ≤ (1 : ℝ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * |F| *
          ((1 : ℝ) ^ (etaParam / 2) *
            (Real.log (ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
            (Real.log (ℓ : ℝ)) ^ (-(1 : ℝ) / 3)) := by positivity
      by_cases hd : d = 0 <;> simpa [fam, hd] using hnonneg
    ballOpPlus := fun _ _ => 0
    ballOpMinus := fun _ _ => 0
    ballOpSum := fun _ _ => 0
    ballOpPlus_selfAdjoint := fun _ _ => zero_isSelfAdjoint
    ballOpMinus_selfAdjoint := fun _ _ => zero_isSelfAdjoint
    ballOpSum_selfAdjoint := fun _ _ => zero_isSelfAdjoint
    radial_cutoff := fun _ r ε hr0 hr hε0 hε => by
      refine ⟨r ^ 3, r ^ 3,
        zero_isSelfAdjoint, zero_isSelfAdjoint,
        zero_isSelfAdjoint, zero_isSelfAdjoint,
        by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u; simp [fam]
      · intro u; simp [fam]
      · intro opSum hopSum _ _ u
        have hzero : opSum (r ^ 3) u = 0 := by
          have ⟨h1, h2⟩ := hopSum (r ^ 3) u
          apply (WithLp.equiv 2 _).injective
          apply Prod.ext
          · simpa using h1
          · simpa using h2
        simp [fam, hzero]
      · exact Complex.ofReal_im _
      · exact Complex.ofReal_im _
      · exact (Complex.ofReal_re _).le
      · exact (Complex.ofReal_re _).ge
      · simp only [fam, Complex.ofReal_re, sub_self]
        positivity
      · simp only [fam, one_mul, abs_of_pos (pow_pos hr0 3)]
        exact cube_le_inv_pow32 hr0 hr hε0 hε
      · simp only [fam, one_mul, abs_of_pos (pow_pos hr0 3)]
        exact cube_le_inv_pow32 hr0 hr hε0 hε
  }
  exact ⟨rep, rfl⟩

end EffectiveQUE
