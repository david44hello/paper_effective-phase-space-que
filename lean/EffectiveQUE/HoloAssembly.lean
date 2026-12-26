-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import EffectiveQUE.CasimirRecurrence
import EffectiveQUE.SelbergSieve
import EffectiveQUE.HilbertShiftConductors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target 8 — End-to-End Holomorphic, Antiholomorphic, and Direct-Sum Discrete-Series QUE Assembly (Theorem 1.4)

Assembles Theorem 1.4 uniformly across every representation `rep : HoloRepData fam` inside a
`HoloDiscreteSeriesFamily`, genuinely wired through Targets 1, 4, and 6.
-/

@[expose] public section

namespace EffectiveQUE

open scoped ComplexInnerProductSpace BigOperators
open MeasureTheory

private lemma one_le_log_of_three_le_holo {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

private lemma log_cube_loglog_mul_rpow_neg_eighth_le {x : ℝ} (hx : 6 ≤ x) :
    Real.log x * (Real.log (Real.log x)) ^ 3 * x ^ (-(1 : ℝ) / 8) ≤
      (40 : ℝ) ^ 5 * (Real.log x) ^ (-queExp) := by
  have hx_pos : 0 < x := by linarith
  have hlog_ge : 1 ≤ Real.log x := one_le_log_of_three_le_holo (by linarith)
  have hlog_pos : 0 < Real.log x := by linarith
  have hll_nonneg : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog_ge
  have hll_le : Real.log (Real.log x) ≤ Real.log x :=
    le_trans (Real.log_le_sub_one_of_pos hlog_pos) (by linarith)
  have hlog40 : Real.log x ≤ 40 * x ^ ((1 : ℝ) / 40) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 40)) ≤ x ^ ((1 : ℝ) / 40) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)) (by linarith)
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlog5 : (Real.log x) ^ 5 ≤ (40 : ℝ) ^ 5 * x ^ ((1 : ℝ) / 8) := by
    have hpow := pow_le_pow_left₀ hlog_pos.le hlog40 5
    have hrpow : (x ^ ((1 : ℝ) / 40)) ^ 5 = x ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    calc
      (Real.log x) ^ 5 ≤ (40 * x ^ ((1 : ℝ) / 40)) ^ 5 := hpow
      _ = (40 : ℝ) ^ 5 * (x ^ ((1 : ℝ) / 40)) ^ 5 := by ring
      _ = (40 : ℝ) ^ 5 * x ^ ((1 : ℝ) / 8) := by rw [hrpow]
  have hque_le1 : queExp ≤ 1 := by unfold queExp; norm_num
  have hpow_que : (Real.log x) ^ queExp ≤ Real.log x := by
    conv_rhs => rw [← Real.rpow_one (Real.log x)]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge hque_le1
  have hprod : Real.log x * (Real.log (Real.log x)) ^ 3 * (Real.log x) ^ queExp ≤
      (40 : ℝ) ^ 5 * x ^ ((1 : ℝ) / 8) := by
    have hcube : (Real.log (Real.log x)) ^ 3 ≤ (Real.log x) ^ 3 :=
      pow_le_pow_left₀ hll_nonneg hll_le 3
    calc
      Real.log x * (Real.log (Real.log x)) ^ 3 * (Real.log x) ^ queExp
          ≤ Real.log x * (Real.log x) ^ 3 * Real.log x := by
            have h1 : Real.log x * (Real.log (Real.log x)) ^ 3 ≤ Real.log x * (Real.log x) ^ 3 :=
              mul_le_mul_of_nonneg_left hcube hlog_pos.le
            exact mul_le_mul h1 hpow_que (by positivity) (by positivity)
      _ = (Real.log x) ^ 5 := by ring
      _ ≤ (40 : ℝ) ^ 5 * x ^ ((1 : ℝ) / 8) := hlog5
  have hx_inv : x ^ (-(1 : ℝ) / 8) = (x ^ ((1 : ℝ) / 8))⁻¹ := by
    rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hx_pos.le]
  have hlog_inv : (Real.log x) ^ (-queExp) = ((Real.log x) ^ queExp)⁻¹ :=
    Real.rpow_neg hlog_pos.le queExp
  rw [hx_inv, hlog_inv]
  have hpos1 : 0 < x ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hx_pos _
  have hpos2 : 0 < (Real.log x) ^ queExp := Real.rpow_pos_of_pos hlog_pos _
  calc
    Real.log x * (Real.log (Real.log x)) ^ 3 * (x ^ ((1 : ℝ) / 8))⁻¹
        = (Real.log x * (Real.log (Real.log x)) ^ 3 * (Real.log x) ^ queExp) *
            ((Real.log x) ^ queExp)⁻¹ * (x ^ ((1 : ℝ) / 8))⁻¹ := by field_simp
    _ ≤ ((40 : ℝ) ^ 5 * x ^ ((1 : ℝ) / 8)) *
            ((Real.log x) ^ queExp)⁻¹ * (x ^ ((1 : ℝ) / 8))⁻¹ := by gcongr
    _ = (40 : ℝ) ^ 5 * ((Real.log x) ^ queExp)⁻¹ := by field_simp

private lemma inv_le_log_rpow_neg_queExp {x : ℝ} (hx : 3 ≤ x) :
    x⁻¹ ≤ (Real.log x) ^ (-queExp) := by
  have hx_pos : 0 < x := by linarith
  have hlog_ge : 1 ≤ Real.log x := one_le_log_of_three_le_holo hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog_le_x : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos hx_pos) (by linarith)
  have hque_le1 : queExp ≤ 1 := by unfold queExp; norm_num
  have hpow : (Real.log x) ^ queExp ≤ x := by
    calc
      (Real.log x) ^ queExp ≤ (Real.log x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog_ge hque_le1
      _ = Real.log x := Real.rpow_one _
      _ ≤ x := hlog_le_x
  rw [Real.rpow_neg hlog_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hpow

private lemma summable_int_inv_one_add_abs_sq_holo :
    Summable (fun d : ℤ => (1 + |(d : ℝ)|) ^ (-2 : ℤ)) := by
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact (summable_nat_add_iff 1).mpr h1 |>.congr (fun n => by push_cast; ring)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · exact hnat.congr (fun n => by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast])
  · exact hnat.congr (fun n => by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast])

private lemma tsum_int_inv_one_add_abs_sq_le_five_holo :
    (∑' d : ℤ, (1 + |(d : ℝ)|) ^ (-2 : ℤ)) ≤ 5 := by
  have hsum := summable_int_inv_one_add_abs_sq_holo
  have htail := target6_hilbert_weighted_shift_and_conductors.2.2.1 1 le_rfl
  let g : ℤ → ℝ := fun d => if |(d : ℝ)| < 2 * ((1 : ℕ) : ℝ) then 0 else (1 + |(d : ℝ)|) ^ (-2 : ℤ)
  let h : ℤ → ℝ := fun d => if |(d : ℝ)| < 2 * ((1 : ℕ) : ℝ) then (1 + |(d : ℝ)|) ^ (-2 : ℤ) else 0
  have hsplit : (fun d : ℤ => (1 + |(d : ℝ)|) ^ (-2 : ℤ)) = fun d => h d + g d := by
    funext d; dsimp only [g, h]; split_ifs <;> ring
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun d => by dsimp [g]; split_ifs <;> positivity)
      (fun d => by dsimp [g]; split_ifs <;> [positivity; exact le_rfl]) hsum
  have hh_sum : Summable h := by
    refine Summable.of_nonneg_of_le (fun d => by dsimp [h]; split_ifs <;> positivity)
      (fun d => by dsimp [h]; split_ifs <;> [exact le_rfl; positivity]) hsum
  have hh_le : (∑' d : ℤ, h d) ≤ 3 := by
    have hsupp : ∀ d : ℤ, d ∉ ({-1, 0, 1} : Finset ℤ) → h d = 0 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      dsimp only [h]
      have hge : ¬ |(d : ℝ)| < 2 * ((1 : ℕ) : ℝ) := by
        have h2 : (2 : ℤ) ≤ |d| := by
          rcases le_or_gt 0 d with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        have h2R : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h2
        push_cast; linarith
      simp only [hge, ↓reduceIte]
    rw [tsum_eq_sum hsupp]
    simp [h]
    norm_num
  rw [hsplit, hh_sum.tsum_add hg_sum]
  have htail' : (∑' d : ℤ, g d) ≤ 2 := by simpa [g] using htail
  linarith

private lemma selfAdjoint_add_real_smul_holo
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (c : ℂ) (hc : c.im = 0) :
    IsSelfAdjoint (A + c • ContinuousLinearMap.id ℂ H) := by
  have hsmul : IsSelfAdjoint (c • ContinuousLinearMap.id ℂ H) := by
    change ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℂ H) =
      c • ContinuousLinearMap.id ℂ H
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply, Complex.star_def,
      Complex.conj_eq_iff_im.mpr hc]
  exact hA.add hsmul

private lemma fullOpSum_coords {fam : HoloDiscreteSeriesFamily} (rep : HoloRepData fam)
    (F : fam.Obs) (v : WithLp 2 (rep.H_plus × rep.H_minus)) :
    (rep.fullOpSum F v).ofLp.1 = rep.fullOpPlus F v.ofLp.1 + rep.crossMP F v.ofLp.2 ∧
    (rep.fullOpSum F v).ofLp.2 = rep.crossPM F v.ofLp.1 + rep.fullOpMinus F v.ofLp.2 := by
  unfold HoloRepData.fullOpSum
  simp

private lemma fullOpSum_norm_le {fam : HoloDiscreteSeriesFamily} (rep : HoloRepData fam)
    (F : fam.Obs) :
    ‖rep.fullOpSum F‖ ≤
      ‖rep.fullOpPlus F‖ + ‖rep.crossMP F‖ + ‖rep.crossPM F‖ + ‖rep.fullOpMinus F‖ := by
  have hnn : 0 ≤ ‖rep.fullOpPlus F‖ + ‖rep.crossMP F‖ + ‖rep.crossPM F‖ + ‖rep.fullOpMinus F‖ := by
    positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hnn
  intro v
  have ⟨h1, h2⟩ := fullOpSum_coords rep F v
  have hv1 : ‖v.ofLp.1‖ ≤ ‖v‖ := by
    have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
      have := WithLp.prod_norm_sq_eq_of_L2 v
      simpa using this
    nlinarith [norm_nonneg v, norm_nonneg v.ofLp.1, sq_nonneg ‖v.ofLp.2‖]
  have hv2 : ‖v.ofLp.2‖ ≤ ‖v‖ := by
    have hsq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
      have := WithLp.prod_norm_sq_eq_of_L2 v
      simpa using this
    nlinarith [norm_nonneg v, norm_nonneg v.ofLp.2, sq_nonneg ‖v.ofLp.1‖]
  have hsum_sq : ‖rep.fullOpSum F v‖ ^ 2 =
      ‖(rep.fullOpSum F v).ofLp.1‖ ^ 2 + ‖(rep.fullOpSum F v).ofLp.2‖ ^ 2 := by
    have := WithLp.prod_norm_sq_eq_of_L2 (rep.fullOpSum F v)
    simpa using this
  have hle_sum : ‖rep.fullOpSum F v‖ ≤ ‖(rep.fullOpSum F v).ofLp.1‖ + ‖(rep.fullOpSum F v).ofLp.2‖ := by
    nlinarith [norm_nonneg (rep.fullOpSum F v), norm_nonneg (rep.fullOpSum F v).ofLp.1,
      norm_nonneg (rep.fullOpSum F v).ofLp.2]
  have hc1 : ‖(rep.fullOpSum F v).ofLp.1‖ ≤ (‖rep.fullOpPlus F‖ + ‖rep.crossMP F‖) * ‖v‖ := by
    rw [h1]
    calc
      ‖rep.fullOpPlus F v.ofLp.1 + rep.crossMP F v.ofLp.2‖
          ≤ ‖rep.fullOpPlus F v.ofLp.1‖ + ‖rep.crossMP F v.ofLp.2‖ := norm_add_le _ _
      _ ≤ ‖rep.fullOpPlus F‖ * ‖v.ofLp.1‖ + ‖rep.crossMP F‖ * ‖v.ofLp.2‖ :=
            add_le_add ((rep.fullOpPlus F).le_opNorm _) ((rep.crossMP F).le_opNorm _)
      _ ≤ ‖rep.fullOpPlus F‖ * ‖v‖ + ‖rep.crossMP F‖ * ‖v‖ := by gcongr
      _ = (‖rep.fullOpPlus F‖ + ‖rep.crossMP F‖) * ‖v‖ := by ring
  have hc2 : ‖(rep.fullOpSum F v).ofLp.2‖ ≤ (‖rep.crossPM F‖ + ‖rep.fullOpMinus F‖) * ‖v‖ := by
    rw [h2]
    calc
      ‖rep.crossPM F v.ofLp.1 + rep.fullOpMinus F v.ofLp.2‖
          ≤ ‖rep.crossPM F v.ofLp.1‖ + ‖rep.fullOpMinus F v.ofLp.2‖ := norm_add_le _ _
      _ ≤ ‖rep.crossPM F‖ * ‖v.ofLp.1‖ + ‖rep.fullOpMinus F‖ * ‖v.ofLp.2‖ :=
            add_le_add ((rep.crossPM F).le_opNorm _) ((rep.fullOpMinus F).le_opNorm _)
      _ ≤ ‖rep.crossPM F‖ * ‖v‖ + ‖rep.fullOpMinus F‖ * ‖v‖ := by gcongr
      _ = (‖rep.crossPM F‖ + ‖rep.fullOpMinus F‖) * ‖v‖ := by ring
  linarith

private lemma fullOpSum_isSelfAdjoint {fam : HoloDiscreteSeriesFamily} (rep : HoloRepData fam)
    (F : fam.Obs)
    (hSp : IsSelfAdjoint (rep.fullOpPlus F)) (hSm : IsSelfAdjoint (rep.fullOpMinus F))
    (hcross : rep.crossMP F = ContinuousLinearMap.adjoint (rep.crossPM F)) :
    IsSelfAdjoint (rep.fullOpSum F) := by
  change ContinuousLinearMap.adjoint (rep.fullOpSum F) = rep.fullOpSum F
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  have ⟨hu1, hu2⟩ := fullOpSum_coords rep F u
  have ⟨hv1, hv2⟩ := fullOpSum_coords rep F v
  have hinner : ∀ x y : WithLp 2 (rep.H_plus × rep.H_minus),
      ⟪x, y⟫ = ⟪x.ofLp.1, y.ofLp.1⟫ + ⟪x.ofLp.2, y.ofLp.2⟫ := by
    intro x y; exact WithLp.prod_inner_apply x y
  rw [hinner, hinner, hu1, hu2, hv1, hv2]
  have h11 : ⟪rep.fullOpPlus F u.ofLp.1, v.ofLp.1⟫ = ⟪u.ofLp.1, rep.fullOpPlus F v.ofLp.1⟫ := by
    have hadj : ContinuousLinearMap.adjoint (rep.fullOpPlus F) = rep.fullOpPlus F := hSp
    calc
      ⟪rep.fullOpPlus F u.ofLp.1, v.ofLp.1⟫
          = ⟪u.ofLp.1, ContinuousLinearMap.adjoint (rep.fullOpPlus F) v.ofLp.1⟫ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪u.ofLp.1, rep.fullOpPlus F v.ofLp.1⟫ := by rw [hadj]
  have h22 : ⟪rep.fullOpMinus F u.ofLp.2, v.ofLp.2⟫ = ⟪u.ofLp.2, rep.fullOpMinus F v.ofLp.2⟫ := by
    have hadj : ContinuousLinearMap.adjoint (rep.fullOpMinus F) = rep.fullOpMinus F := hSm
    calc
      ⟪rep.fullOpMinus F u.ofLp.2, v.ofLp.2⟫
          = ⟪u.ofLp.2, ContinuousLinearMap.adjoint (rep.fullOpMinus F) v.ofLp.2⟫ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪u.ofLp.2, rep.fullOpMinus F v.ofLp.2⟫ := by rw [hadj]
  have h12 : ⟪rep.crossMP F u.ofLp.2, v.ofLp.1⟫ = ⟪u.ofLp.2, rep.crossPM F v.ofLp.1⟫ := by
    rw [hcross, ContinuousLinearMap.adjoint_inner_left]
  have h21 : ⟪rep.crossPM F u.ofLp.1, v.ofLp.2⟫ = ⟪u.ofLp.1, rep.crossMP F v.ofLp.2⟫ := by
    rw [hcross, ContinuousLinearMap.adjoint_inner_right]
  simp only [inner_add_left, inner_add_right, h11, h22, h12, h21]
  ring

theorem target8_holo_discrete_series_que_assembly (fam : HoloDiscreteSeriesFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ rep : HoloRepData fam,
      (∀ F : fam.Obs,
        ‖rep.fullOpPlus F‖ ≤
          C * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) ∧
        ‖rep.fullOpMinus F‖ ≤
          C * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) ∧
        ‖rep.fullOpSum F‖ ≤
          C * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) ∧
        ‖rep.crossPM F‖ ≤ C * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F ∧
        ‖rep.crossMP F‖ ≤ C * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F) ∧
      (∀ (x : fam.Center) (r : ℝ),
        (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) ≤ r → r ≤ fam.r₀ →
        ‖rep.ballOpPlus x r‖ ≤ C * fam.mBall x r * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) ∧
        ‖rep.ballOpMinus x r‖ ≤ C * fam.mBall x r * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) ∧
        ‖rep.ballOpSum x r‖ ≤ C * fam.mBall x r * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp)) := by
  -- Extract unconditional engines from Targets 1, 4, and 6
  obtain ⟨C₁, hC₁, hHoloCasimir⟩ := target1_casimir_recurrence_decay.2.2.2.2.2
  have hExpLedger := target4_selberg_smooth_pair_sieve.2.2.2
  have hCrossTail := target6_hilbert_weighted_shift_and_conductors.2.2.1
  have hBallBal := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.1
  -- Family-level constants (strictly independent of `rep`, `ℓ`, `L`)
  have hL0R : (3 : ℝ) ≤ (fam.L₀ : ℝ) := by
    have : 3 ≤ fam.L₀ := le_trans (by norm_num) fam.hL₀
    exact_mod_cast this
  have hlogL₀_ge : 1 ≤ Real.log (fam.L₀ : ℝ) := one_le_log_of_three_le_holo hL0R
  let A₀ : ℝ := fam.C_triv * (Real.log (fam.L₀ : ℝ)) ^ queExp
  let A₁ : ℝ := fam.C_spec
  let A₂ : ℝ := (40 : ℝ) ^ 5 * C₁ * fam.C_I * fam.C_parseval
  let A₃ : ℝ := 2 * fam.C_holo_small
  let A : ℝ := max (max A₀ A₁) (max A₂ A₃)
  have hA₀_pos : 0 < A₀ := by
    have : 0 < Real.log (fam.L₀ : ℝ) := by linarith
    dsimp [A₀]; have := fam.hC_triv; positivity
  have hA_pos : 0 < A := lt_of_lt_of_le hA₀_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Uniform modewise bound on `coeffPlus`
  have hmodePlus : ∀ (rep : HoloRepData fam) (F : fam.Obs) (d : ℤ) (j : ℕ),
      (0 : ℤ) ≤ (j : ℤ) + d →
      ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
    intro rep F d j hjd
    have hℓ6 : (6 : ℝ) ≤ (rep.ℓ : ℝ) := by exact_mod_cast rep.hℓ
    have hℓ3 : (3 : ℝ) ≤ (rep.ℓ : ℝ) := by linarith
    have hlog_ge : 1 ≤ Real.log (rep.ℓ : ℝ) := one_le_log_of_three_le_holo hℓ3
    have hlog_pos : 0 < Real.log (rep.ℓ : ℝ) := by linarith
    have hnorm2 : fam.normC 2 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm6 : fam.normC 6 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm10 : fam.normC 10 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm30_nn : 0 ≤ fam.normC 30 F := fam.normC_nonneg 30 F
    have hd_pos : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by positivity
    have hque_pos : 0 < queExp := by unfold queExp; positivity
    -- Case 1: Large adjoint value `L ≥ (log ℓ)^(-η)` (Regime 1)
    by_cases hL : (Real.log (rep.ℓ : ℝ)) ^ (-etaParam) ≤ rep.L
    · have hspec := rep.regime1_spectral F d j
      have hLinv : rep.L⁻¹ ≤ (Real.log (rep.ℓ : ℝ)) ^ etaParam := by
        have h1 : ((Real.log (rep.ℓ : ℝ)) ^ (-etaParam))⁻¹ = (Real.log (rep.ℓ : ℝ)) ^ etaParam := by
          rw [Real.rpow_neg hlog_pos.le, inv_inv]
        rw [← h1]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hL
      have hexp_le : (Real.log (rep.ℓ : ℝ)) ^ etaParam * (Real.log (rep.ℓ : ℝ)) ^ (-(2 * etaParam)) ≤
          (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
        rw [← Real.rpow_add hlog_pos]
        apply Real.rpow_le_rpow_of_exponent_le hlog_ge
        unfold queExp etaParam; norm_num
      have hA1_le : A₁ ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
      calc
        ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖
            ≤ fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F * rep.L⁻¹ *
                (Real.log (rep.ℓ : ℝ)) ^ (-(2 * etaParam)) := hspec
        _ ≤ fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
              ((Real.log (rep.ℓ : ℝ)) ^ etaParam * (Real.log (rep.ℓ : ℝ)) ^ (-(2 * etaParam))) := by
              have h1 : fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F ≤
                  fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                have := fam.hC_spec; gcongr
              have h2 : rep.L⁻¹ * (Real.log (rep.ℓ : ℝ)) ^ (-(2 * etaParam)) ≤
                  (Real.log (rep.ℓ : ℝ)) ^ etaParam * (Real.log (rep.ℓ : ℝ)) ^ (-(2 * etaParam)) :=
                mul_le_mul_of_nonneg_right hLinv (Real.rpow_nonneg hlog_pos.le _)
              rw [mul_assoc (fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F)]
              exact mul_le_mul h1 h2
                (mul_nonneg (inv_nonneg.mpr rep.hL_pos.le) (Real.rpow_nonneg hlog_pos.le _))
                (by have := fam.hC_spec; positivity)
        _ ≤ A₁ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
              have : 0 ≤ fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                have := fam.hC_spec; positivity
              exact mul_le_mul_of_nonneg_left hexp_le this
        _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
              gcongr
    · push Not at hL
      -- Case 2: High weight `ℓ + j > ℓ²` (Regime 2, powered by Target 1 holomorphic part!)
      by_cases hk : (rep.ℓ : ℝ) ^ 2 < ((rep.ℓ + j : ℕ) : ℝ)
      · set k : ℤ := (rep.ℓ : ℤ) + (j : ℤ)
        have hk_ge : (rep.ℓ : ℤ) ≤ k := by dsimp [k]; omega
        have hkd_ge : (rep.ℓ : ℤ) ≤ k + d := by dsimp [k]; omega
        have hkR : (k : ℝ) = ((rep.ℓ + j : ℕ) : ℝ) := by dsimp [k]; push_cast; ring
        have hℓk : ((rep.ℓ : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 8) ≤ (rep.ℓ : ℝ) ^ (-(1 : ℝ) / 8) := by
          have hℓ_pos : (0 : ℝ) < (rep.ℓ : ℝ) := by linarith
          have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [hkR]; nlinarith
          have h1 : (rep.ℓ : ℝ) / (k : ℝ) ≤ (rep.ℓ : ℝ)⁻¹ := by
            rw [div_le_iff₀ hk_pos]
            have hmul : (rep.ℓ : ℝ)⁻¹ * (k : ℝ) > (rep.ℓ : ℝ)⁻¹ * (rep.ℓ : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_left (by rwa [← hkR] at hk) (inv_pos.mpr hℓ_pos)
            have hsimp : (rep.ℓ : ℝ)⁻¹ * (rep.ℓ : ℝ) ^ 2 = (rep.ℓ : ℝ) := by field_simp
            linarith
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          have h3 : ((rep.ℓ : ℝ)⁻¹) ^ ((1 : ℝ) / 8) = (rep.ℓ : ℝ) ^ (-(1 : ℝ) / 8) := by
            rw [Real.inv_rpow hℓ_pos.le, show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring,
              Real.rpow_neg hℓ_pos.le]
          rwa [← h3]
        have hll_nn : 0 ≤ Real.log (Real.log (rep.ℓ : ℝ)) := Real.log_nonneg hlog_ge
        let fac : ℝ := C₁ * fam.C_I *
          (Real.log (rep.ℓ : ℝ) * (Real.log (Real.log (rep.ℓ : ℝ))) ^ 3 * (rep.ℓ : ℝ) ^ (-(1 : ℝ) / 8))
        have hfac_nn : 0 ≤ fac := by
          have hℓ_pos : (0 : ℝ) < (rep.ℓ : ℝ) := by linarith
          exact mul_nonneg (mul_nonneg hC₁.le fam.hC_I.le)
            (mul_nonneg (mul_nonneg hlog_pos.le (pow_nonneg hll_nn 3))
              (Real.rpow_nonneg hℓ_pos.le _))
        have hspec_pt : ∀ σ : rep.SpecIdx,
            ENNReal.ofReal (rep.specWeight F d σ * ‖rep.specI d σ k‖) ≤
              ENNReal.ofReal fac *
                ENNReal.ofReal (rep.specWeight F d σ * (2 + |rep.specMu σ| + |(d : ℝ)|) ^ 5) := by
          intro σ
          rw [← ENNReal.ofReal_mul hfac_nn]
          apply ENNReal.ofReal_le_ofReal
          set U : ℝ := 2 + |rep.specMu σ| + |(d : ℝ)|
          have hU_nn : 0 ≤ U := by dsimp [U]; positivity
          set M : ℝ := fam.C_I * U ^ 2 * Real.log (rep.ℓ : ℝ) * (Real.log (Real.log (rep.ℓ : ℝ))) ^ 3
          have hM_nn : 0 ≤ M := by have := fam.hC_I; dsimp [M]; positivity
          have hdec := hHoloCasimir rep.ℓ d (rep.specMu σ) M (rep.specI d σ) rep.hℓ
            (rep.specMu_range σ) hM_nn (rep.specI_rec d σ) (rep.specI_bound d σ) k hk_ge hkd_ge
          have hI_le : ‖rep.specI d σ k‖ ≤ fac * U ^ 5 := by
            calc
              ‖rep.specI d σ k‖
                  ≤ C₁ * U ^ 3 * M * ((rep.ℓ : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 8) := hdec
              _ ≤ C₁ * U ^ 3 * M * (rep.ℓ : ℝ) ^ (-(1 : ℝ) / 8) := by
                    have : 0 ≤ C₁ * U ^ 3 * M := by positivity
                    exact mul_le_mul_of_nonneg_left hℓk this
              _ = fac * U ^ 5 := by dsimp [fac, M]; ring
          have hw_nn : 0 ≤ rep.specWeight F d σ := rep.specWeight_nonneg F d σ
          calc
            rep.specWeight F d σ * ‖rep.specI d σ k‖
                ≤ rep.specWeight F d σ * (fac * U ^ 5) := mul_le_mul_of_nonneg_left hI_le hw_nn
            _ = fac * (rep.specWeight F d σ * U ^ 5) := by ring
        have hlint : ENNReal.ofReal ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
            ENNReal.ofReal (fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F)) := by
          calc
            ENNReal.ofReal ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖
                ≤ ∫⁻ σ, ENNReal.ofReal (rep.specWeight F d σ * ‖rep.specI d σ k‖) ∂rep.specMeas :=
                  rep.regime2_parseval F d j hjd
            _ ≤ ∫⁻ σ, ENNReal.ofReal fac *
                  ENNReal.ofReal (rep.specWeight F d σ * (2 + |rep.specMu σ| + |(d : ℝ)|) ^ 5)
                  ∂rep.specMeas := lintegral_mono hspec_pt
            _ = ENNReal.ofReal fac *
                  ∫⁻ σ, ENNReal.ofReal (rep.specWeight F d σ * (2 + |rep.specMu σ| + |(d : ℝ)|) ^ 5)
                  ∂rep.specMeas := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal fac *
                  ENNReal.ofReal (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) := by
                  gcongr
                  exact rep.specWeight_bound F d
            _ = ENNReal.ofReal (fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F)) :=
                  (ENNReal.ofReal_mul hfac_nn).symm
        have hreal : ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖ ≤
            fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) :=
          (ENNReal.ofReal_le_ofReal_iff (by have := fam.hC_parseval; positivity)).mp hlint
        have hlogl := log_cube_loglog_mul_rpow_neg_eighth_le hℓ6
        have hA2_le : A₂ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
        calc
          ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖
              ≤ fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) := hreal
          _ = C₁ * fam.C_I * fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                (Real.log (rep.ℓ : ℝ) * (Real.log (Real.log (rep.ℓ : ℝ))) ^ 3 *
                  (rep.ℓ : ℝ) ^ (-(1 : ℝ) / 8)) := by dsimp [fac]; ring
          _ ≤ C₁ * fam.C_I * fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                ((40 : ℝ) ^ 5 * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) := by
                have : 0 ≤ C₁ * fam.C_I * fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                  have := fam.hC_I; have := fam.hC_parseval; positivity
                exact mul_le_mul_of_nonneg_left hlogl this
          _ = A₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                dsimp [A₂]; ring
          _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                gcongr
      · push Not at hk
        -- Case 3a: Bounded initial range `6 ≤ ℓ < L₀`
        by_cases hl0 : rep.ℓ < fam.L₀
        · have htriv := rep.coeffPlus_trivial F d j
          have hlog_le : Real.log (rep.ℓ : ℝ) ≤ Real.log (fam.L₀ : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast hl0.le)
          have h1 : 1 ≤ (Real.log (fam.L₀ : ℝ)) ^ queExp * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
            have hpow := Real.rpow_le_rpow hlog_pos.le hlog_le hque_pos.le
            rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv,
              one_le_div (Real.rpow_pos_of_pos hlog_pos _)]
            exact hpow
          have hA0_le : A₀ ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
          calc
            ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖
                ≤ fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 2 F := htriv
            _ ≤ fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                  have := fam.hC_triv; gcongr
            _ ≤ (fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) *
                  ((Real.log (fam.L₀ : ℝ)) ^ queExp * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) := by
                  have hnn : 0 ≤ fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                    have := fam.hC_triv; positivity
                  nlinarith
            _ = A₀ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                  dsimp [A₀]; ring
            _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                  gcongr
        · -- Case 3b: Small `L`, moderate `ℓ + j ≤ ℓ²`, `ℓ ≥ L₀` (Regime 3, powered by Target 4!)
          push Not at hl0
          have hreg3 := rep.regime3_small_L hl0 hL F d j hk hjd
          have hκ_pos : 0 < etaParam / 2 := by unfold etaParam; positivity
          have hLpow : rep.L ^ (etaParam / 2) ≤ (Real.log (rep.ℓ : ℝ)) ^ (-etaParam * (etaParam / 2)) := by
            have h1 := Real.rpow_le_rpow rep.hL_pos.le hL.le hκ_pos.le
            rwa [← Real.rpow_mul hlog_pos.le] at h1
          have hterm1 : rep.L ^ (etaParam / 2) *
              (Real.log (rep.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) ≤
              (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
            calc
              rep.L ^ (etaParam / 2) *
                  (Real.log (rep.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20)
                  ≤ (Real.log (rep.ℓ : ℝ)) ^ (-etaParam * (etaParam / 2)) *
                      (Real.log (rep.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) :=
                    mul_le_mul_of_nonneg_right hLpow (by positivity)
              _ = (Real.log (rep.ℓ : ℝ)) ^
                    (-etaParam * (etaParam / 2) + (etaParam / 2) ^ 2 + etaParam ^ 2 / 20) := by
                    rw [← Real.rpow_add hlog_pos]; congr 1; ring
              _ ≤ (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                    apply Real.rpow_le_rpow_of_exponent_le hlog_ge
                    have hbal := hExpLedger.2.2.1
                    have hqe : queExp ≤ etaParam ^ 2 / 5 := by unfold queExp etaParam; norm_num
                    linarith
          have hterm2 : (Real.log (rep.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) ≤
              (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
            apply Real.rpow_le_rpow_of_exponent_le hlog_ge
            unfold queExp; norm_num
          have hA3_le : A₃ ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
          calc
            ‖rep.coeffPlus F d j - if d = 0 then fam.mF F else 0‖
                ≤ fam.C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F *
                    (rep.L ^ (etaParam / 2) *
                      (Real.log (rep.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
                      (Real.log (rep.ℓ : ℝ)) ^ (-(1 : ℝ) / 3)) := hreg3
            _ ≤ fam.C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                  (2 * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) := by
                  have h1 : fam.C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F ≤
                      fam.C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                    have := fam.hC_holo_small; gcongr
                  have hnn_rhs : 0 ≤ rep.L ^ (etaParam / 2) *
                      (Real.log (rep.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
                      (Real.log (rep.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) :=
                    add_nonneg
                      (mul_nonneg (Real.rpow_nonneg rep.hL_pos.le _) (Real.rpow_nonneg hlog_pos.le _))
                      (Real.rpow_nonneg hlog_pos.le _)
                  exact mul_le_mul h1 (by linarith) hnn_rhs
                    (by have := fam.hC_holo_small; positivity)
            _ = A₃ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                  dsimp [A₃]; ring
            _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                  gcongr
  -- Define final uniform constant `C` for Theorem 1.4
  let C_diag : ℝ := 5 * A
  let C_cross_op : ℝ := 2 * fam.C_cross
  let C_sum_op : ℝ := 2 * C_diag + 2 * C_cross_op
  let C_ball : ℝ := 2 * (fam.C_cut / fam.c_vol) * (1 + C_sum_op)
  let C : ℝ := max (max C_sum_op C_cross_op) C_ball
  have hC_diag_pos : 0 < C_diag := by dsimp [C_diag]; linarith
  have hC_cross_pos : 0 < C_cross_op := by dsimp [C_cross_op]; linarith [fam.hC_cross]
  have hC_sum_pos : 0 < C_sum_op := by dsimp [C_sum_op]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hC_sum_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun rep => ?_⟩
  have hℓ6 : (6 : ℝ) ≤ (rep.ℓ : ℝ) := by exact_mod_cast rep.hℓ
  have hℓ3 : (3 : ℝ) ≤ (rep.ℓ : ℝ) := by linarith
  have hℓ1 : 1 ≤ rep.ℓ := le_trans (by norm_num) rep.hℓ
  have hlog_ge : 1 ≤ Real.log (rep.ℓ : ℝ) := one_le_log_of_three_le_holo hℓ3
  have hlog_pos : 0 < Real.log (rep.ℓ : ℝ) := by linarith
  -- Operator-norm bound on `π_ℓ^+` (via Target 6 unilateral shift!)
  have hPlus_op : ∀ F : fam.Obs,
      ‖rep.fullOpPlus F‖ ≤ C_diag * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
    intro F
    have hmode_norm : ∀ d : ℤ,
        ‖rep.modeOpPlus F d‖ ≤
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
      intro d
      have hnn : 0 ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
        have := fam.normC_nonneg 30 F; positivity
      exact target6_hilbert_weighted_shift_and_conductors.2.1 rep.ψPlus d
        (fun j => rep.coeffPlus F d j - if d = 0 then fam.mF F else 0)
        _ (rep.modeOpPlus F d) hnn (fun j hjd => hmodePlus rep F d j hjd) (rep.modeOpPlus_basis F d)
    have hsum_maj : Summable (fun d : ℤ =>
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) := by
      have hrew : (fun d : ℤ =>
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) =
          fun d : ℤ => (A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
        funext d; ring
      rw [hrew]
      exact summable_int_inv_one_add_abs_sq_holo.mul_left _
    have hsum_norm : Summable (fun d : ℤ => ‖rep.modeOpPlus F d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hmode_norm hsum_maj
    have hnorm30_32 : fam.normC 30 F ≤ fam.normC wignerDerivOrder F :=
      fam.normC_mono F (by unfold wignerDerivOrder; norm_num)
    calc
      ‖rep.fullOpPlus F‖ ≤ ∑' d : ℤ, ‖rep.modeOpPlus F d‖ := by
            rw [← (rep.fullOpPlus_hasSum F).tsum_eq]
            exact norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' d : ℤ, A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) :=
            hsum_norm.tsum_le_tsum hmode_norm hsum_maj
      _ = (A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) *
            (∑' d : ℤ, (1 + |(d : ℝ)|) ^ (-2 : ℤ)) := by
            rw [← tsum_mul_left]; congr 1; funext d; ring
      _ ≤ (A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) * 5 := by
            have : 0 ≤ A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
              have := fam.normC_nonneg 30 F; positivity
            exact mul_le_mul_of_nonneg_left tsum_int_inv_one_add_abs_sq_le_five_holo this
      _ = C_diag * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by dsimp [C_diag]; ring
      _ ≤ C_diag * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by gcongr
  -- Operator-norm bound on `π_ℓ^-` via `conjObs` + Target 6 unilateral shift
  have hMinus_op : ∀ F : fam.Obs,
      ‖rep.fullOpMinus F‖ ≤ C_diag * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
    intro F
    have hmode_norm : ∀ d : ℤ,
        ‖rep.modeOpMinus F d‖ ≤
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
      intro d
      have hnn : 0 ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
        have := fam.normC_nonneg 30 F; positivity
      have hbasis_rew : ∀ j : ℕ, rep.modeOpMinus F d (rep.ψMinus j) =
          if (0 : ℤ) ≤ (j : ℤ) + (-d) then
            (rep.coeffMinus F d j - if d = 0 then fam.mF F else 0) •
              rep.ψMinus ((j : ℤ) + (-d)).toNat
          else 0 := by
        intro j
        simpa [sub_eq_add_neg] using rep.modeOpMinus_basis F d j
      refine target6_hilbert_weighted_shift_and_conductors.2.1 rep.ψMinus (-d)
        (fun j => rep.coeffMinus F d j - if d = 0 then fam.mF F else 0)
        _ (rep.modeOpMinus F d) hnn ?_ hbasis_rew
      intro j hjd
      have hconj := rep.coeff_conj_symm F d j
      have hplus := hmodePlus rep (fam.conjObs F) (-d) j hjd
      have hnorm_conj : fam.normC 30 (fam.conjObs F) ≤ fam.normC 30 F := fam.normC_conjObs 30 F
      have habs_neg : |((-d : ℤ) : ℝ)| = |(d : ℝ)| := by simp
      calc
        ‖rep.coeffMinus F d j - if d = 0 then fam.mF F else 0‖
            ≤ ‖rep.coeffPlus (fam.conjObs F) (-d) j - if -d = 0 then fam.mF (fam.conjObs F) else 0‖ := hconj
        _ ≤ A * (1 + |((-d : ℤ) : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 (fam.conjObs F) *
              (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := hplus
        _ = A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 (fam.conjObs F) *
              (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by rw [habs_neg]
        _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
              (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by gcongr
    have hsum_maj : Summable (fun d : ℤ =>
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) := by
      have hrew : (fun d : ℤ =>
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) =
          fun d : ℤ => (A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
        funext d; ring
      rw [hrew]
      exact summable_int_inv_one_add_abs_sq_holo.mul_left _
    have hsum_norm : Summable (fun d : ℤ => ‖rep.modeOpMinus F d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hmode_norm hsum_maj
    have hnorm30_32 : fam.normC 30 F ≤ fam.normC wignerDerivOrder F :=
      fam.normC_mono F (by unfold wignerDerivOrder; norm_num)
    calc
      ‖rep.fullOpMinus F‖ ≤ ∑' d : ℤ, ‖rep.modeOpMinus F d‖ := by
            rw [← (rep.fullOpMinus_hasSum F).tsum_eq]
            exact norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' d : ℤ, A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) :=
            hsum_norm.tsum_le_tsum hmode_norm hsum_maj
      _ = (A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) *
            (∑' d : ℤ, (1 + |(d : ℝ)|) ^ (-2 : ℤ)) := by
            rw [← tsum_mul_left]; congr 1; funext d; ring
      _ ≤ (A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)) * 5 := by
            have : 0 ≤ A * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
              have := fam.normC_nonneg 30 F; positivity
            exact mul_le_mul_of_nonneg_left tsum_int_inv_one_add_abs_sq_le_five_holo this
      _ = C_diag * fam.normC 30 F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by dsimp [C_diag]; ring
      _ ≤ C_diag * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by gcongr
  -- Cross-sign `|d| ≥ 2ℓ` compression bounds (via Target 6 cross-sign tail!)
  have hCrossPM_op : ∀ F : fam.Obs, ‖rep.crossPM F‖ ≤ C_cross_op * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F := by
    intro F
    let maj : ℤ → ℝ := fun d =>
      (fam.C_cross * fam.normC 2 F) *
        (if |(d : ℝ)| < 2 * (rep.ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ))
    have hpt : ∀ d : ℤ, ‖rep.crossModePM F d‖ ≤ maj d := by
      intro d
      dsimp only [maj]
      by_cases hd : |(d : ℝ)| < 2 * (rep.ℓ : ℝ)
      · simp only [rep.crossModePM_vanish F d hd, norm_zero, hd, ↓reduceIte, mul_zero, le_refl]
      · simp only [hd, ↓reduceIte]
        have := rep.crossModePM_bound F d
        linarith
    have hmaj_sum : Summable maj := by
      have htail_sum : Summable (fun d : ℤ =>
          if |(d : ℝ)| < 2 * (rep.ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ)) :=
        Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
          (fun d => by split_ifs <;> [positivity; exact le_rfl])
          summable_int_inv_one_add_abs_sq_holo
      exact htail_sum.mul_left _
    have hnorm_sum : Summable (fun d : ℤ => ‖rep.crossModePM F d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hpt hmaj_sum
    have htail_le := hCrossTail rep.ℓ hℓ1
    calc
      ‖rep.crossPM F‖ ≤ ∑' d : ℤ, ‖rep.crossModePM F d‖ := by
            rw [← (rep.crossPM_hasSum F).tsum_eq]
            exact norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' d : ℤ, maj d := hnorm_sum.tsum_le_tsum hpt hmaj_sum
      _ = (fam.C_cross * fam.normC 2 F) *
            ∑' d : ℤ, (if |(d : ℝ)| < 2 * (rep.ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ)) :=
            tsum_mul_left
      _ ≤ (fam.C_cross * fam.normC 2 F) * (2 / (rep.ℓ : ℝ)) := by
            have : 0 ≤ fam.C_cross * fam.normC 2 F := by
              have := fam.hC_cross; have := fam.normC_nonneg 2 F; positivity
            exact mul_le_mul_of_nonneg_left htail_le this
      _ = C_cross_op * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F := by dsimp [C_cross_op]; ring
  have hCrossMP_op : ∀ F : fam.Obs, ‖rep.crossMP F‖ ≤ C_cross_op * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F := by
    intro F
    let maj : ℤ → ℝ := fun d =>
      (fam.C_cross * fam.normC 2 F) *
        (if |(d : ℝ)| < 2 * (rep.ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ))
    have hpt : ∀ d : ℤ, ‖rep.crossModeMP F d‖ ≤ maj d := by
      intro d
      dsimp only [maj]
      by_cases hd : |(d : ℝ)| < 2 * (rep.ℓ : ℝ)
      · simp only [rep.crossModeMP_vanish F d hd, norm_zero, hd, ↓reduceIte, mul_zero, le_refl]
      · simp only [hd, ↓reduceIte]
        have := rep.crossModeMP_bound F d
        linarith
    have hmaj_sum : Summable maj := by
      have htail_sum : Summable (fun d : ℤ =>
          if |(d : ℝ)| < 2 * (rep.ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ)) :=
        Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
          (fun d => by split_ifs <;> [positivity; exact le_rfl])
          summable_int_inv_one_add_abs_sq_holo
      exact htail_sum.mul_left _
    have hnorm_sum : Summable (fun d : ℤ => ‖rep.crossModeMP F d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hpt hmaj_sum
    have htail_le := hCrossTail rep.ℓ hℓ1
    calc
      ‖rep.crossMP F‖ ≤ ∑' d : ℤ, ‖rep.crossModeMP F d‖ := by
            rw [← (rep.crossMP_hasSum F).tsum_eq]
            exact norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' d : ℤ, maj d := hnorm_sum.tsum_le_tsum hpt hmaj_sum
      _ = (fam.C_cross * fam.normC 2 F) *
            ∑' d : ℤ, (if |(d : ℝ)| < 2 * (rep.ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ)) :=
            tsum_mul_left
      _ ≤ (fam.C_cross * fam.normC 2 F) * (2 / (rep.ℓ : ℝ)) := by
            have : 0 ≤ fam.C_cross * fam.normC 2 F := by
              have := fam.hC_cross; have := fam.normC_nonneg 2 F; positivity
            exact mul_le_mul_of_nonneg_left htail_le this
      _ = C_cross_op * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F := by dsimp [C_cross_op]; ring
  -- Full direct-sum operator bound `‖rep.fullOpSum F‖ ≤ C_sum_op * normC 32 F * (log ℓ)^(-queExp)`
  have hSum_op : ∀ F : fam.Obs,
      ‖rep.fullOpSum F‖ ≤ C_sum_op * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
    intro F
    have hnorm2_32 : fam.normC 2 F ≤ fam.normC wignerDerivOrder F :=
      fam.normC_mono F (by unfold wignerDerivOrder; norm_num)
    have hinv_le : (rep.ℓ : ℝ)⁻¹ ≤ (Real.log (rep.ℓ : ℝ)) ^ (-queExp) :=
      inv_le_log_rpow_neg_queExp hℓ3
    have hpm_q : ‖rep.crossPM F‖ ≤ C_cross_op * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
      calc
        ‖rep.crossPM F‖ ≤ C_cross_op * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F := hCrossPM_op F
        _ = C_cross_op * fam.normC 2 F * (rep.ℓ : ℝ)⁻¹ := by ring
        _ ≤ C_cross_op * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
              have h2 := fam.normC_nonneg 2 F
              have h32 := fam.normC_nonneg wignerDerivOrder F
              gcongr
    have hmp_q : ‖rep.crossMP F‖ ≤ C_cross_op * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
      calc
        ‖rep.crossMP F‖ ≤ C_cross_op * (rep.ℓ : ℝ)⁻¹ * fam.normC 2 F := hCrossMP_op F
        _ = C_cross_op * fam.normC 2 F * (rep.ℓ : ℝ)⁻¹ := by ring
        _ ≤ C_cross_op * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
              have h2 := fam.normC_nonneg 2 F
              have h32 := fam.normC_nonneg wignerDerivOrder F
              gcongr
    calc
      ‖rep.fullOpSum F‖ ≤ ‖rep.fullOpPlus F‖ + ‖rep.crossMP F‖ + ‖rep.crossPM F‖ + ‖rep.fullOpMinus F‖ :=
        fullOpSum_norm_le rep F
      _ ≤ (C_diag + C_cross_op + C_cross_op + C_diag) *
            fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
            linarith [hPlus_op F, hMinus_op F, hpm_q, hmp_q]
      _ = C_sum_op * fam.normC wignerDerivOrder F * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
            dsimp [C_sum_op]; ring
  refine ⟨?_, ?_⟩
  · -- Part 1: Operator-norm bounds on `π_ℓ^+`, `π_ℓ^-`, `π_ℓ^+ ⊕ π_ℓ^-`, and cross-sign blocks
    intro F
    have hC_sum_le : C_sum_op ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    have hC_diag_le : C_diag ≤ C := le_trans (by dsimp [C_sum_op]; linarith) hC_sum_le
    have hC_cross_le : C_cross_op ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have h32_nn : 0 ≤ fam.normC wignerDerivOrder F := fam.normC_nonneg _ F
    have h2_nn : 0 ≤ fam.normC 2 F := fam.normC_nonneg 2 F
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hPlus_op F).trans (by gcongr)
    · exact (hMinus_op F).trans (by gcongr)
    · exact (hSum_op F).trans (by gcongr)
    · exact (hCrossPM_op F).trans (by gcongr)
    · exact (hCrossMP_op F).trans (by gcongr)
  · -- Part 2: Shrinking geodesic balls across `π_ℓ^+`, `π_ℓ^-`, and `π_ℓ^+ ⊕ π_ℓ^-`
    intro x r hr_lo hr_hi
    set ε : ℝ := (Real.log (rep.ℓ : ℝ)) ^ (-ballExp)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hlog_pos _
    have hr_pos : 0 < r := lt_of_lt_of_le hε_pos hr_lo
    have hε_le : ε ≤ 1 / 4 := le_trans hr_lo (hr_hi.trans fam.hr₀_le)
    obtain ⟨F_minus, F_plus, hSp_m, hSp_p, hSm_m, hSm_p, hcr_m, hcr_p,
      hsandP, hsandM, hsandS, him_m, him_p, hm_lo, hm_hi, hdiff, hnorm_m, hnorm_p⟩ :=
      rep.radial_cutoff x r ε hr_pos hr_hi hε_pos hε_le
    have hbal := hBallBal (rep.ℓ : ℝ) fam.r₀ r hℓ3 fam.hr₀_pos fam.hr₀_le hr_lo hr_hi
    have hvol := fam.mBall_lower x r hr_pos hr_hi
    have hvol_pos : 0 < fam.c_vol * r ^ 3 := mul_pos fam.hc_vol (pow_pos hr_pos 3)
    have hmF_eq_re : ∀ F : fam.Obs, (fam.mF F).im = 0 → fam.mF F = (((fam.mF F).re : ℝ) : ℂ) := by
      intro F him; apply Complex.ext <;> simp [him]
    -- Unified ball-bound helper for any of the three projections
    have hball_of_sandwich :
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (opF : fam.Obs → (H →L[ℂ] H)) (opB : H →L[ℂ] H),
          IsSelfAdjoint (opF F_minus) → IsSelfAdjoint (opF F_plus) → IsSelfAdjoint opB →
          (∀ u : H,
            (⟪(opF F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ H) u, u⟫).re ≤
              (⟪(opB + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re ∧
            (⟪(opB + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re ≤
              (⟪(opF F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ H) u, u⟫).re) →
          ‖opF F_minus‖ ≤ C_sum_op * fam.normC wignerDerivOrder F_minus * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) →
          ‖opF F_plus‖ ≤ C_sum_op * fam.normC wignerDerivOrder F_plus * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) →
          ‖opB‖ ≤ C * fam.mBall x r * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) := by
      intro H _ _ _ opF opB hSFm hSFp hSB hsand hOm hOp
      let A_m : H →L[ℂ] H := opF F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ H
      let A_b : H →L[ℂ] H := opB + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H
      let A_p : H →L[ℂ] H := opF F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ H
      have hS_Am : IsSelfAdjoint A_m := selfAdjoint_add_real_smul_holo _ hSFm _ him_m
      have hS_Ab : IsSelfAdjoint A_b :=
        selfAdjoint_add_real_smul_holo _ hSB _ (Complex.ofReal_im (fam.mBall x r))
      have hS_Ap : IsSelfAdjoint A_p := selfAdjoint_add_real_smul_holo _ hSFp _ him_p
      have hsub_m : A_m - (((fam.mF F_minus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H = opF F_minus := by
        have hA : A_m = opF F_minus +
            (((fam.mF F_minus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H :=
          congrArg (opF F_minus + · • ContinuousLinearMap.id ℂ H) (hmF_eq_re F_minus him_m)
        rw [hA, add_sub_cancel_right]
      have hsub_p : A_p - (((fam.mF F_plus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H = opF F_plus := by
        have hA : A_p = opF F_plus +
            (((fam.mF F_plus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H :=
          congrArg (opF F_plus + · • ContinuousLinearMap.id ℂ H) (hmF_eq_re F_plus him_p)
        rw [hA, add_sub_cancel_right]
      have hsub_b : A_b - ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H = opB := by
        dsimp [A_b]; rw [add_sub_cancel_right]
      let E : ℝ := C_sum_op * fam.C_cut * (ε * r) ^ (-32 : ℤ) * (Real.log (rep.ℓ : ℝ)) ^ (-queExp)
      have hEm : ‖A_m - (((fam.mF F_minus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ E := by
        rw [hsub_m]
        calc
          ‖opF F_minus‖ ≤ C_sum_op * fam.normC wignerDerivOrder F_minus * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := hOm
          _ ≤ C_sum_op * (fam.C_cut * (ε * r) ^ (-32 : ℤ)) * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                have : fam.normC wignerDerivOrder F_minus ≤ fam.C_cut * (ε * r) ^ (-32 : ℤ) := hnorm_m
                gcongr
          _ = E := by dsimp [E]; ring
      have hEp : ‖A_p - (((fam.mF F_plus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ E := by
        rw [hsub_p]
        calc
          ‖opF F_plus‖ ≤ C_sum_op * fam.normC wignerDerivOrder F_plus * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := hOp
          _ ≤ C_sum_op * (fam.C_cut * (ε * r) ^ (-32 : ℤ)) * (Real.log (rep.ℓ : ℝ)) ^ (-queExp) := by
                have : fam.normC wignerDerivOrder F_plus ≤ fam.C_cut * (ε * r) ^ (-32 : ℤ) := hnorm_p
                gcongr
          _ = E := by dsimp [E]; ring
      have hraw : ‖opB‖ ≤ ((fam.mF F_plus).re - (fam.mF F_minus).re) + E := by
        rw [← hsub_b]
        exact target6_hilbert_weighted_shift_and_conductors.2.2.2.1
          A_m A_b A_p (fam.mF F_minus).re (fam.mBall x r) (fam.mF F_plus).re E
          hS_Am hS_Ab hS_Ap hsand hm_lo hm_hi hEm hEp
      have hεr_split : (ε * r) ^ (-32 : ℤ) / r ^ 3 = ε ^ (-32 : ℤ) * r ^ (-35 : ℤ) := by
        rw [mul_zpow, div_eq_mul_inv]
        have hr3 : (r ^ (3 : ℕ))⁻¹ = r ^ (-3 : ℤ) := by rw [zpow_neg]; norm_cast
        have hadd : (-32 : ℤ) + (-3 : ℤ) = (-35 : ℤ) := by norm_num
        rw [mul_assoc, hr3, ← zpow_add₀ hr_pos.ne', hadd]
      have hE_eq : E = fam.C_cut * C_sum_op * r ^ 3 *
          ((Real.log (rep.ℓ : ℝ)) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)) := by
        dsimp [E]
        have hr3_ne : r ^ 3 ≠ 0 := (pow_pos hr_pos 3).ne'
        have h1 : (ε * r) ^ (-32 : ℤ) = r ^ 3 * (ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)) := by
          rw [← hεr_split]; field_simp
        rw [h1]; ring
      have hcomb : ((fam.mF F_plus).re - (fam.mF F_minus).re) + E ≤
          fam.C_cut * (1 + C_sum_op) * r ^ 3 * (2 * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp)) := by
        set X : ℝ := (Real.log (rep.ℓ : ℝ)) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)
        have hX_nn : 0 ≤ X := by
          dsimp [X]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (zpow_nonneg hε_pos.le _))
            (zpow_nonneg hr_pos.le _)
        have hcr_nn : 0 ≤ fam.C_cut * r ^ 3 := mul_nonneg fam.hC_cut.le (pow_nonneg hr_pos.le 3)
        have hstep1 : fam.C_cut * ε * r ^ 3 ≤ fam.C_cut * (1 + C_sum_op) * r ^ 3 * ε := by
          have : fam.C_cut * (1 + C_sum_op) * r ^ 3 * ε - fam.C_cut * ε * r ^ 3 =
              fam.C_cut * r ^ 3 * (C_sum_op * ε) := by ring
          have hpos : 0 ≤ fam.C_cut * r ^ 3 * (C_sum_op * ε) :=
            mul_nonneg hcr_nn (mul_nonneg hC_sum_pos.le hε_pos.le)
          linarith
        have hstep2 : fam.C_cut * C_sum_op * r ^ 3 * X ≤ fam.C_cut * (1 + C_sum_op) * r ^ 3 * X := by
          have : fam.C_cut * (1 + C_sum_op) * r ^ 3 * X - fam.C_cut * C_sum_op * r ^ 3 * X =
              fam.C_cut * r ^ 3 * X := by ring
          have hpos : 0 ≤ fam.C_cut * r ^ 3 * X := mul_nonneg hcr_nn hX_nn
          linarith
        have hbal' : ε + X ≤ 2 * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) := hbal
        calc
          ((fam.mF F_plus).re - (fam.mF F_minus).re) + E
              ≤ fam.C_cut * ε * r ^ 3 + fam.C_cut * C_sum_op * r ^ 3 * X := by
                rw [← hE_eq]; linarith
          _ ≤ fam.C_cut * (1 + C_sum_op) * r ^ 3 * (ε + X) := by
                have : fam.C_cut * (1 + C_sum_op) * r ^ 3 * (ε + X) =
                    fam.C_cut * (1 + C_sum_op) * r ^ 3 * ε + fam.C_cut * (1 + C_sum_op) * r ^ 3 * X := by ring
                linarith
          _ ≤ fam.C_cut * (1 + C_sum_op) * r ^ 3 * (2 * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp)) := by
                have : 0 ≤ fam.C_cut * (1 + C_sum_op) * r ^ 3 :=
                  mul_nonneg (mul_nonneg fam.hC_cut.le (by linarith)) (pow_nonneg hr_pos.le 3)
                exact mul_le_mul_of_nonneg_left hbal' this
      have hr3_le : r ^ 3 ≤ fam.mBall x r / fam.c_vol := by
        rw [le_div_iff₀ fam.hc_vol]; linarith
      have hC_ge : C_ball ≤ C := le_max_right _ _
      calc
        ‖opB‖ ≤ ((fam.mF F_plus).re - (fam.mF F_minus).re) + E := hraw
        _ ≤ fam.C_cut * (1 + C_sum_op) * r ^ 3 * (2 * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp)) := hcomb
        _ ≤ fam.C_cut * (1 + C_sum_op) * (fam.mBall x r / fam.c_vol) *
              (2 * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp)) := by
              have := fam.hC_cut; gcongr
        _ = C_ball * fam.mBall x r * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) := by
              dsimp [C_ball]; ring
        _ ≤ C * fam.mBall x r * (Real.log (rep.ℓ : ℝ)) ^ (-ballExp) := by
              have hmB_nn : 0 ≤ fam.mBall x r := le_trans hvol_pos.le hvol
              gcongr
    have hC_diag_le_sum : C_diag ≤ C_sum_op := by dsimp [C_sum_op]; linarith
    have hSsum_m : IsSelfAdjoint (rep.fullOpSum F_minus) :=
      fullOpSum_isSelfAdjoint rep F_minus hSp_m hSm_m hcr_m
    have hSsum_p : IsSelfAdjoint (rep.fullOpSum F_plus) :=
      fullOpSum_isSelfAdjoint rep F_plus hSp_p hSm_p hcr_p
    refine ⟨?_, ?_, ?_⟩
    · exact hball_of_sandwich rep.fullOpPlus (rep.ballOpPlus x r) hSp_m hSp_p
        (rep.ballOpPlus_selfAdjoint x r) hsandP
        ((hPlus_op F_minus).trans (by have := fam.normC_nonneg wignerDerivOrder F_minus; gcongr))
        ((hPlus_op F_plus).trans (by have := fam.normC_nonneg wignerDerivOrder F_plus; gcongr))
    · exact hball_of_sandwich rep.fullOpMinus (rep.ballOpMinus x r) hSm_m hSm_p
        (rep.ballOpMinus_selfAdjoint x r) hsandM
        ((hMinus_op F_minus).trans (by have := fam.normC_nonneg wignerDerivOrder F_minus; gcongr))
        ((hMinus_op F_plus).trans (by have := fam.normC_nonneg wignerDerivOrder F_plus; gcongr))
    · exact hball_of_sandwich rep.fullOpSum (rep.ballOpSum x r) hSsum_m hSsum_p
        (rep.ballOpSum_selfAdjoint x r)
        (hsandS rep.fullOpSum (fullOpSum_coords rep) hSsum_m hSsum_p)
        (hSum_op F_minus) (hSum_op F_plus)

end EffectiveQUE
