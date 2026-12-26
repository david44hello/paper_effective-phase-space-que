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
# Target 7 — End-to-End Hecke–Maass Phase-Space QUE Assembly (Theorems 1.1, 1.2, Corollary 1.3)

Assembles Theorems 1.1 and 1.2 and Corollary 1.3 uniformly across every representation
`rep : MaassRepData fam` inside a `MaassPhaseSpaceFamily`, genuinely wired through Targets 1, 4,
and 6.
-/

@[expose] public section

namespace EffectiveQUE

open scoped ComplexInnerProductSpace BigOperators
open MeasureTheory

private lemma one_le_log_of_three_le_maass {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have he : Real.exp 1 ≤ t := by
    have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he

private lemma log_mul_rpow_neg_eighth_le {t : ℝ} (ht : 3 ≤ t) :
    Real.log t * t ^ (-(1 : ℝ) / 8) ≤ 256 * (Real.log t) ^ (-queExp) := by
  have ht_pos : 0 < t := by linarith
  have hlog_ge : 1 ≤ Real.log t := one_le_log_of_three_le_maass ht
  have hlog_pos : 0 < Real.log t := by linarith
  have hlog16 : Real.log t ≤ 16 * t ^ ((1 : ℝ) / 16) := by
    have h1 : Real.log (t ^ ((1 : ℝ) / 16)) ≤ t ^ ((1 : ℝ) / 16) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos _)) (by linarith)
    rw [Real.log_rpow ht_pos] at h1
    linarith
  have hlog_sq : (Real.log t) ^ 2 ≤ 256 * t ^ ((1 : ℝ) / 8) := by
    have hsq := pow_le_pow_left₀ hlog_pos.le hlog16 2
    have hrpow : (t ^ ((1 : ℝ) / 16)) ^ 2 = t ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
    calc
      (Real.log t) ^ 2 ≤ (16 * t ^ ((1 : ℝ) / 16)) ^ 2 := hsq
      _ = 256 * (t ^ ((1 : ℝ) / 16)) ^ 2 := by ring
      _ = 256 * t ^ ((1 : ℝ) / 8) := by rw [hrpow]
  have hque_le1 : queExp ≤ 1 := by unfold queExp; norm_num
  have hlog_pow : (Real.log t) ^ (1 + queExp) ≤ (Real.log t) ^ 2 := by
    have h2 : (Real.log t) ^ (2 : ℝ) = (Real.log t) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    rw [← h2]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith)
  have hcomb : Real.log t * (Real.log t) ^ queExp ≤ 256 * t ^ ((1 : ℝ) / 8) := by
    have hmul : Real.log t * (Real.log t) ^ queExp = (Real.log t) ^ (1 + queExp) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
    rw [hmul]
    exact hlog_pow.trans hlog_sq
  have ht_inv : t ^ (-(1 : ℝ) / 8) = (t ^ ((1 : ℝ) / 8))⁻¹ := by
    rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg ht_pos.le]
  have hlog_inv : (Real.log t) ^ (-queExp) = ((Real.log t) ^ queExp)⁻¹ :=
    Real.rpow_neg hlog_pos.le queExp
  rw [ht_inv, hlog_inv]
  have hpos1 : 0 < t ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos ht_pos _
  have hpos2 : 0 < (Real.log t) ^ queExp := Real.rpow_pos_of_pos hlog_pos _
  calc
    Real.log t * (t ^ ((1 : ℝ) / 8))⁻¹
        = (Real.log t * (Real.log t) ^ queExp) * ((Real.log t) ^ queExp)⁻¹ * (t ^ ((1 : ℝ) / 8))⁻¹ := by
          field_simp
    _ ≤ (256 * t ^ ((1 : ℝ) / 8)) * ((Real.log t) ^ queExp)⁻¹ * (t ^ ((1 : ℝ) / 8))⁻¹ := by
          gcongr
    _ = 256 * ((Real.log t) ^ queExp)⁻¹ := by field_simp

private lemma summable_int_inv_one_add_abs_sq :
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

private lemma tsum_int_inv_one_add_abs_sq_le_five :
    (∑' d : ℤ, (1 + |(d : ℝ)|) ^ (-2 : ℤ)) ≤ 5 := by
  have hsum := summable_int_inv_one_add_abs_sq
  -- Split `d = 0`, `|d| = 1`, and `|d| ≥ 2` (using Target 6 cross-sign tail at `ℓ = 1`!)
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

private lemma selfAdjoint_add_real_smul
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (c : ℂ) (hc : c.im = 0) :
    IsSelfAdjoint (A + c • ContinuousLinearMap.id ℂ H) := by
  have hsmul : IsSelfAdjoint (c • ContinuousLinearMap.id ℂ H) := by
    change ContinuousLinearMap.adjoint (c • ContinuousLinearMap.id ℂ H) =
      c • ContinuousLinearMap.id ℂ H
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply, Complex.star_def,
      Complex.conj_eq_iff_im.mpr hc]
  exact hA.add hsmul

private lemma maass_mode_bound (fam : MaassPhaseSpaceFamily) :
    ∃ A : ℝ, 0 < A ∧ ∀ (rep : MaassRepData fam) (F : fam.Obs) (d k : ℤ),
      ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
  -- Extract unconditional engines from Targets 1 and 4
  obtain ⟨C₁, hC₁, hCasimir⟩ := target1_casimir_recurrence_decay.2.2.2.1
  have hSieveIneq := target4_selberg_smooth_pair_sieve.2.2.1
  have hExpLedger := target4_selberg_smooth_pair_sieve.2.2.2
  -- Define uniform family-level constant `A` (independent of `rep`, `t`, `L`)
  have hlogT₀_ge : 1 ≤ Real.log fam.T₀ := one_le_log_of_three_le_maass fam.hT₀
  let A₀ : ℝ := fam.C_triv * (Real.log fam.T₀) ^ queExp
  let A₁ : ℝ := fam.C_spec
  let A₂ : ℝ := 256 * C₁ * fam.C_I * fam.C_parseval
  let A₃ : ℝ := (fam.C_unf + fam.C_anc) * (2 * fam.C_Z + 1)
  let A : ℝ := max (max A₀ A₁) (max A₂ A₃)
  have hA₀_pos : 0 < A₀ := by
    have : 0 < Real.log fam.T₀ := by linarith
    dsimp [A₀]; have := fam.hC_triv; positivity
  have hA_pos : 0 < A := lt_of_lt_of_le hA₀_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨A, hA_pos, ?_⟩
  · intro rep F d k
    have hlog_ge : 1 ≤ Real.log rep.t := one_le_log_of_three_le_maass rep.ht
    have hlog_pos : 0 < Real.log rep.t := by linarith
    have hnorm2 : fam.normC 2 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm6 : fam.normC 6 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm10 : fam.normC 10 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm0 : fam.normC 0 F ≤ fam.normC 30 F := fam.normC_mono F (by norm_num)
    have hnorm30_nn : 0 ≤ fam.normC 30 F := fam.normC_nonneg 30 F
    have hd_pos : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by positivity
    have hque_pos : 0 < queExp := by unfold queExp; positivity
    -- Case 1: Large adjoint value `L ≥ (log t)^(-η)` (Regime 1)
    by_cases hL : (Real.log rep.t) ^ (-etaParam) ≤ rep.L
    · have hspec := rep.regime1_spectral F d k
      have hLinv : rep.L⁻¹ ≤ (Real.log rep.t) ^ etaParam := by
        have h1 : ((Real.log rep.t) ^ (-etaParam))⁻¹ = (Real.log rep.t) ^ etaParam := by
          rw [Real.rpow_neg hlog_pos.le, inv_inv]
        rw [← h1]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hL
      have hexp_le : (Real.log rep.t) ^ etaParam * (Real.log rep.t) ^ (-deltaZero) ≤
          (Real.log rep.t) ^ (-queExp) := by
        rw [← Real.rpow_add hlog_pos]
        apply Real.rpow_le_rpow_of_exponent_le hlog_ge
        have h2eta : 2 * etaParam < deltaZero := hExpLedger.1
        have hqe : queExp ≤ etaParam := by unfold queExp etaParam; norm_num
        linarith
      have hA1_le : A₁ ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
      calc
        ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖
            ≤ fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F * rep.L⁻¹ *
                (Real.log rep.t) ^ (-deltaZero) := hspec
        _ ≤ fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
              ((Real.log rep.t) ^ etaParam * (Real.log rep.t) ^ (-deltaZero)) := by
              have h1 : fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F ≤
                  fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                have := fam.hC_spec; gcongr
              have h2 : rep.L⁻¹ * (Real.log rep.t) ^ (-deltaZero) ≤
                  (Real.log rep.t) ^ etaParam * (Real.log rep.t) ^ (-deltaZero) := by
                have : 0 ≤ (Real.log rep.t) ^ (-deltaZero) := Real.rpow_nonneg hlog_pos.le _
                exact mul_le_mul_of_nonneg_right hLinv this
              rw [mul_assoc (fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 10 F)]
              exact mul_le_mul h1 h2
                (mul_nonneg (inv_nonneg.mpr rep.hL_pos.le) (Real.rpow_nonneg hlog_pos.le _))
                (by have := fam.hC_spec; positivity)
        _ ≤ A₁ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
              have : 0 ≤ fam.C_spec * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                have := fam.hC_spec; positivity
              exact mul_le_mul_of_nonneg_left hexp_le this
        _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
              gcongr
    · push Not at hL
      -- Case 2: Large `K`-types `|k| > t²` (Regime 2, powered by Target 1!)
      by_cases hk : rep.t ^ 2 < |(k : ℝ)|
      · have hk_ne : k ≠ 0 := by
          intro hz; subst hz; simp at hk; nlinarith [rep.ht]
        have htk : (rep.t / |(k : ℝ)|) ^ ((1 : ℝ) / 8) ≤ rep.t ^ (-(1 : ℝ) / 8) := by
          have ht_pos : 0 < rep.t := by linarith [rep.ht]
          have h1 : rep.t / |(k : ℝ)| ≤ rep.t⁻¹ := by
            rw [div_le_iff₀ (by positivity : 0 < |(k : ℝ)|)]
            have hmul : rep.t⁻¹ * |(k : ℝ)| > rep.t⁻¹ * rep.t ^ 2 :=
              mul_lt_mul_of_pos_left hk (inv_pos.mpr ht_pos)
            have hsimp : rep.t⁻¹ * rep.t ^ 2 = rep.t := by field_simp
            linarith
          have h2 : (rep.t / |(k : ℝ)|) ^ ((1 : ℝ) / 8) ≤ (rep.t⁻¹) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          have h3 : (rep.t⁻¹) ^ ((1 : ℝ) / 8) = rep.t ^ (-(1 : ℝ) / 8) := by
            rw [Real.inv_rpow ht_pos.le, show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring,
              Real.rpow_neg ht_pos.le]
          rwa [← h3]
        -- Pointwise Casimir bound on every spectral test vector `σ` via Target 1
        let fac : ℝ := C₁ * fam.C_I * (Real.log rep.t * rep.t ^ (-(1 : ℝ) / 8))
        have hfac_nn : 0 ≤ fac := by
          have ht_pos : 0 < rep.t := by linarith [rep.ht]
          exact mul_nonneg (mul_nonneg hC₁.le fam.hC_I.le)
            (mul_nonneg hlog_pos.le (Real.rpow_nonneg ht_pos.le _))
        have hspec_pt : ∀ σ : rep.SpecIdx,
            ENNReal.ofReal (rep.specWeight F d σ * ‖rep.specI d σ k‖) ≤
              ENNReal.ofReal fac *
                ENNReal.ofReal (rep.specWeight F d σ * (2 + |rep.specMu σ| + |(d : ℝ)|) ^ 5) := by
          intro σ
          rw [← ENNReal.ofReal_mul hfac_nn]
          apply ENNReal.ofReal_le_ofReal
          set U : ℝ := 2 + |rep.specMu σ| + |(d : ℝ)|
          have hU_nn : 0 ≤ U := by dsimp [U]; positivity
          set M : ℝ := fam.C_I * U ^ 2 * Real.log rep.t
          have hM_nn : 0 ≤ M := by have := fam.hC_I; dsimp [M]; positivity
          have hdec := hCasimir rep.t d (rep.specMu σ) M (rep.specI d σ) rep.ht
            (rep.specMu_range σ) hM_nn (rep.specI_rec d σ) (rep.specI_bound d σ) k hk_ne
          have hI_le : ‖rep.specI d σ k‖ ≤ fac * U ^ 5 := by
            calc
              ‖rep.specI d σ k‖
                  ≤ C₁ * U ^ 3 * M * (rep.t / |(k : ℝ)|) ^ ((1 : ℝ) / 8) := hdec
              _ ≤ C₁ * U ^ 3 * M * rep.t ^ (-(1 : ℝ) / 8) := by
                    have : 0 ≤ C₁ * U ^ 3 * M := by positivity
                    exact mul_le_mul_of_nonneg_left htk this
              _ = fac * U ^ 5 := by dsimp [fac, M]; ring
          have hw_nn : 0 ≤ rep.specWeight F d σ := rep.specWeight_nonneg F d σ
          calc
            rep.specWeight F d σ * ‖rep.specI d σ k‖
                ≤ rep.specWeight F d σ * (fac * U ^ 5) := mul_le_mul_of_nonneg_left hI_le hw_nn
            _ = fac * (rep.specWeight F d σ * U ^ 5) := by ring
        have hlint : ENNReal.ofReal ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
            ENNReal.ofReal (fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F)) := by
          calc
            ENNReal.ofReal ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖
                ≤ ∫⁻ σ, ENNReal.ofReal (rep.specWeight F d σ * ‖rep.specI d σ k‖) ∂rep.specMeas :=
                  rep.regime2_parseval F d k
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
        have hreal : ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖ ≤
            fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) :=
          (ENNReal.ofReal_le_ofReal_iff (by have := fam.hC_parseval; positivity)).mp hlint
        have hlogt := log_mul_rpow_neg_eighth_le rep.ht
        have hA2_le : A₂ ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
        calc
          ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖
              ≤ fac * (fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) := hreal
          _ = C₁ * fam.C_I * fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                (Real.log rep.t * rep.t ^ (-(1 : ℝ) / 8)) := by dsimp [fac]; ring
          _ ≤ C₁ * fam.C_I * fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                (256 * (Real.log rep.t) ^ (-queExp)) := by
                have : 0 ≤ C₁ * fam.C_I * fam.C_parseval * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                  have := fam.hC_I; have := fam.hC_parseval; positivity
                exact mul_le_mul_of_nonneg_left hlogt this
          _ = A₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                dsimp [A₂]; ring
          _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                gcongr
      · push Not at hk
        -- Case 3a: Bounded initial range `3 ≤ t < T₀`
        by_cases ht0 : rep.t < fam.T₀
        · have htriv := rep.coeff_trivial F d k
          have hlog_le : Real.log rep.t ≤ Real.log fam.T₀ :=
            Real.log_le_log (by linarith [rep.ht]) ht0.le
          have h1 : 1 ≤ (Real.log fam.T₀) ^ queExp * (Real.log rep.t) ^ (-queExp) := by
            have hpow : (Real.log rep.t) ^ queExp ≤ (Real.log fam.T₀) ^ queExp :=
              Real.rpow_le_rpow hlog_pos.le hlog_le hque_pos.le
            rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv,
              one_le_div (Real.rpow_pos_of_pos hlog_pos _)]
            exact hpow
          have hA0_le : A₀ ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
          calc
            ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖
                ≤ fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 2 F := htriv
            _ ≤ fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                  have := fam.hC_triv; gcongr
            _ ≤ (fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F) *
                  ((Real.log fam.T₀) ^ queExp * (Real.log rep.t) ^ (-queExp)) := by
                  have hnn : 0 ≤ fam.C_triv * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
                    have := fam.hC_triv; positivity
                  nlinarith
            _ = A₀ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                  dsimp [A₀]; ring
            _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                  gcongr
        · -- Case 3b: Small `L`, moderate `|k| ≤ t²`, `t ≥ T₀` (Regime 3, powered by Target 4!)
          push Not at ht0
          let κ : ℝ := etaParam / 4
          have hκ_pos : 0 < κ := by dsimp [κ]; unfold etaParam; positivity
          have hκ_le : κ ≤ 1 / 3 := by dsimp [κ]; unfold etaParam; norm_num
          have hZ := rep.shifted_conv_bound ht0 κ hκ_pos hκ_le
          have hquad : κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 < 2 * κ ^ 2 :=
            (hSieveIneq 0 κ le_rfl hκ_pos).2.1
          have hLκ : rep.L ^ κ ≤ (Real.log rep.t) ^ (-etaParam * κ) := by
            have h1 : rep.L ^ κ ≤ ((Real.log rep.t) ^ (-etaParam)) ^ κ :=
              Real.rpow_le_rpow rep.hL_pos.le hL.le hκ_pos.le
            rwa [← Real.rpow_mul hlog_pos.le] at h1
          have hZ_le : rep.Z ≤ 2 * fam.C_Z * (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80) := by
            have hterm1 : rep.L ^ κ *
                (Real.log rep.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) ≤
                (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80) := by
              calc
                rep.L ^ κ * (Real.log rep.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80)
                    ≤ (Real.log rep.t) ^ (-etaParam * κ) *
                        (Real.log rep.t) ^ (2 * κ ^ 2 + etaParam ^ 2 / 80) := by
                        have hpow_le : (Real.log rep.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) ≤
                            (Real.log rep.t) ^ (2 * κ ^ 2 + etaParam ^ 2 / 80) :=
                          Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith)
                        exact mul_le_mul hLκ hpow_le (by positivity) (by positivity)
                _ = (Real.log rep.t) ^ (-etaParam * κ + 2 * κ ^ 2 + etaParam ^ 2 / 80) := by
                      rw [← Real.rpow_add hlog_pos]; congr 1; ring
                _ = (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80) := by
                      congr 1
                      have hbal := hExpLedger.2.1
                      dsimp [κ]
                      linarith
            have hterm2 : (Real.log rep.t) ^ (-2 : ℤ) ≤
                (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80) := by
              rw [← Real.rpow_intCast]
              apply Real.rpow_le_rpow_of_exponent_le hlog_ge
              unfold queExp etaParam; norm_num
            have hCZ := fam.hC_Z
            nlinarith
          have hZ_que : rep.Z + (Real.log rep.t) ^ (-2 : ℤ) ≤
              (2 * fam.C_Z + 1) * (Real.log rep.t) ^ (-queExp) := by
            have h1 : (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80) ≤ (Real.log rep.t) ^ (-queExp) := by
              apply Real.rpow_le_rpow_of_exponent_le hlog_ge
              have : 0 ≤ etaParam ^ 2 / 80 := by positivity
              linarith
            have h2 : (Real.log rep.t) ^ (-2 : ℤ) ≤ (Real.log rep.t) ^ (-queExp) := by
              rw [← Real.rpow_intCast]
              apply Real.rpow_le_rpow_of_exponent_le hlog_ge
              unfold queExp; norm_num
            have hCZ := fam.hC_Z
            nlinarith
          have hanc_le : |1 - rep.α k| ≤
              fam.C_anc * (2 * fam.C_Z + 1) * (Real.log rep.t) ^ (-queExp) := by
            have hanc := rep.anchor_telescoping ht0 k hk
            have hmul1 : (Real.log rep.t) ^ (etaParam ^ 2 / 80) * rep.Z ≤
                2 * fam.C_Z * (Real.log rep.t) ^ (-queExp) := by
              calc
                (Real.log rep.t) ^ (etaParam ^ 2 / 80) * rep.Z
                    ≤ (Real.log rep.t) ^ (etaParam ^ 2 / 80) *
                        (2 * fam.C_Z * (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80)) :=
                      mul_le_mul_of_nonneg_left hZ_le (by positivity)
                _ = 2 * fam.C_Z * ((Real.log rep.t) ^ (etaParam ^ 2 / 80) *
                      (Real.log rep.t) ^ (-queExp - etaParam ^ 2 / 80)) := by ring
                _ = 2 * fam.C_Z * (Real.log rep.t) ^ (-queExp) := by
                      rw [← Real.rpow_add hlog_pos]; congr 2; ring
            have hmul2 : (Real.log rep.t) ^ (etaParam ^ 2 / 80) *
                (Real.log rep.t) ^ (-(1 : ℝ) / 2) ≤ (Real.log rep.t) ^ (-queExp) := by
              rw [← Real.rpow_add hlog_pos]
              apply Real.rpow_le_rpow_of_exponent_le hlog_ge
              unfold etaParam queExp; norm_num
            have hCanc := fam.hC_anc
            calc
              |1 - rep.α k|
                  ≤ fam.C_anc * ((Real.log rep.t) ^ (etaParam ^ 2 / 80) * rep.Z +
                      (Real.log rep.t) ^ (etaParam ^ 2 / 80) * (Real.log rep.t) ^ (-(1 : ℝ) / 2)) := by
                    linarith
              _ ≤ fam.C_anc * (2 * fam.C_Z * (Real.log rep.t) ^ (-queExp) +
                    (Real.log rep.t) ^ (-queExp)) := by nlinarith
              _ = fam.C_anc * (2 * fam.C_Z + 1) * (Real.log rep.t) ^ (-queExp) := by ring
          have hunf := rep.unfolded_small_k ht0 F d k hk
          have hdiag_term : (if d = 0 then ‖fam.mF F‖ * |1 - rep.α k| else 0) ≤
              fam.C_anc * (2 * fam.C_Z + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                (Real.log rep.t) ^ (-queExp) := by
            by_cases hd0 : d = 0
            · subst hd0
              simp only [↓reduceIte, Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
              have hmF_le : ‖fam.mF F‖ ≤ fam.normC 30 F := (fam.mF_bound F).trans hnorm0
              calc
                ‖fam.mF F‖ * |1 - rep.α k|
                    ≤ fam.normC 30 F * (fam.C_anc * (2 * fam.C_Z + 1) * (Real.log rep.t) ^ (-queExp)) :=
                      mul_le_mul hmF_le hanc_le (abs_nonneg _) hnorm30_nn
                _ = fam.C_anc * (2 * fam.C_Z + 1) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                      ring
            · simp only [hd0, ↓reduceIte]
              have := fam.hC_anc; have := fam.hC_Z; positivity
          have hA3_le : A₃ ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
          have hfirst : fam.C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F *
              (rep.Z + (Real.log rep.t) ^ (-2 : ℤ)) ≤
              fam.C_unf * (2 * fam.C_Z + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                (Real.log rep.t) ^ (-queExp) := by
            have h1 : fam.C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F ≤
                fam.C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F := by
              have := fam.hC_unf; gcongr
            calc
              fam.C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 6 F * (rep.Z + (Real.log rep.t) ^ (-2 : ℤ))
                  ≤ fam.C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                      ((2 * fam.C_Z + 1) * (Real.log rep.t) ^ (-queExp)) :=
                    mul_le_mul h1 hZ_que (by have := rep.hZ_nonneg; positivity)
                      (by have := fam.hC_unf; positivity)
              _ = fam.C_unf * (2 * fam.C_Z + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                    (Real.log rep.t) ^ (-queExp) := by ring
          calc
            ‖rep.coeff F d k - if d = 0 then fam.mF F else 0‖
                ≤ fam.C_unf * (2 * fam.C_Z + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                    (Real.log rep.t) ^ (-queExp) +
                  fam.C_anc * (2 * fam.C_Z + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F *
                    (Real.log rep.t) ^ (-queExp) := hunf.trans (add_le_add hfirst hdiag_term)
            _ = A₃ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                  dsimp [A₃]; ring
            _ ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
                  gcongr

theorem target7_maass_phase_space_que_assembly (fam : MaassPhaseSpaceFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ rep : MaassRepData fam,
      (∀ F : fam.Obs,
        ‖rep.fullOp F‖ ≤ C * fam.normC maassDerivOrder F * (Real.log rep.t) ^ (-queExp) ∧
        ∀ u v : rep.H, ‖u‖ = 1 → ‖v‖ = 1 →
          ‖⟪rep.fullOp F u, v⟫‖ ≤
            C * fam.normC maassDerivOrder F * (Real.log rep.t) ^ (-queExp)) ∧
      (∀ (F : fam.Obs) (m₀ : ℤ) (ξ : ℤ → ℂ), (∀ d : ℤ, ‖ξ d‖ ≤ 1) →
        Summable (fun d : ℤ =>
          ξ d * (star (rep.phase m₀) * rep.phase (m₀ + d) * rep.coeff F d m₀)) ∧
        ‖(∑' d : ℤ, ξ d * (star (rep.phase m₀) * rep.phase (m₀ + d) * rep.coeff F d m₀)) -
            ξ 0 * fam.mF F‖ ≤
          C * fam.normC wignerDerivOrder F * (Real.log rep.t) ^ (-queExp)) ∧
      (∀ F : fam.Obs,
        ‖(∑' d : ℤ, rep.phase d * rep.coeff F d 0) - fam.mF F‖ ≤
          C * fam.normC wignerDerivOrder F * (Real.log rep.t) ^ (-queExp)) ∧
      (∀ (x : fam.Center) (r : ℝ),
        (Real.log rep.t) ^ (-ballExp) ≤ r → r ≤ fam.r₀ →
        ‖rep.ballOp x r‖ ≤ C * fam.mBall x r * (Real.log rep.t) ^ (-ballExp) ∧
        ∀ u : rep.H, ‖u‖ = 1 →
          |(⟪rep.ballOp x r u, u⟫).re| ≤
            C * fam.mBall x r * (Real.log rep.t) ^ (-ballExp)) := by
  obtain ⟨A, hA_pos, hmode⟩ := maass_mode_bound fam
  have hBallBal := target6_hilbert_weighted_shift_and_conductors.2.2.2.2.1
  -- Assemble final uniform constant `C` covering Theorems 1.1, 1.2, and Corollary 1.3
  let C_op : ℝ := 5 * A
  let C_ball : ℝ := 2 * (fam.C_cut / fam.c_vol) * (1 + C_op)
  let C : ℝ := max C_op C_ball
  have hC_op_pos : 0 < C_op := by dsimp [C_op]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hC_op_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun rep => ?_⟩
  have hlog_ge : 1 ≤ Real.log rep.t := one_le_log_of_three_le_maass rep.ht
  have hlog_pos : 0 < Real.log rep.t := by linarith
  -- Theorem 1.1 operator-norm bound with `C_op` (via Target 6 bilateral weighted shift!)
  have hfull_op : ∀ F : fam.Obs,
      ‖rep.fullOp F‖ ≤ C_op * fam.normC maassDerivOrder F * (Real.log rep.t) ^ (-queExp) := by
    intro F
    have hmode_norm : ∀ d : ℤ,
        ‖rep.modeOp F d‖ ≤
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
      intro d
      have hnn : 0 ≤ A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
        have := fam.normC_nonneg 30 F; positivity
      exact (target6_hilbert_weighted_shift_and_conductors.1 rep.ψ d
        (fun k => rep.coeff F d k - if d = 0 then fam.mF F else 0)
        _ (rep.modeOp F d) hnn (fun k => hmode rep F d k) (rep.modeOp_basis F d)).1
    have hsum_bound : Summable (fun d : ℤ =>
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) := by
      have hrew : (fun d : ℤ =>
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) =
          fun d : ℤ => (A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
        funext d; ring
      rw [hrew]
      exact summable_int_inv_one_add_abs_sq.mul_left _
    have hsum_norm : Summable (fun d : ℤ => ‖rep.modeOp F d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hmode_norm hsum_bound
    have htsum_le : ‖rep.fullOp F‖ ≤ ∑' d : ℤ, ‖rep.modeOp F d‖ := by
      rw [← (rep.fullOp_hasSum F).tsum_eq]
      exact norm_tsum_le_tsum_norm hsum_norm
    calc
      ‖rep.fullOp F‖ ≤ ∑' d : ℤ, ‖rep.modeOp F d‖ := htsum_le
      _ ≤ ∑' d : ℤ, A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) :=
            hsum_norm.tsum_le_tsum hmode_norm hsum_bound
      _ = (A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) *
            (∑' d : ℤ, (1 + |(d : ℝ)|) ^ (-2 : ℤ)) := by
            rw [← tsum_mul_left]; congr 1; funext d; ring
      _ ≤ (A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) * 5 := by
            have : 0 ≤ A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
              have := fam.normC_nonneg 30 F; positivity
            exact mul_le_mul_of_nonneg_left tsum_int_inv_one_add_abs_sq_le_five this
      _ = C_op * fam.normC maassDerivOrder F * (Real.log rep.t) ^ (-queExp) := by
            dsimp [C_op, maassDerivOrder]; ring
  -- Theorem 1.2 microlocal lifts
  have hwigner_gen : ∀ (F : fam.Obs) (m₀ : ℤ) (ξ : ℤ → ℂ), (∀ d : ℤ, ‖ξ d‖ ≤ 1) →
      Summable (fun d : ℤ =>
        ξ d * (star (rep.phase m₀) * rep.phase (m₀ + d) * rep.coeff F d m₀)) ∧
      ‖(∑' d : ℤ, ξ d * (star (rep.phase m₀) * rep.phase (m₀ + d) * rep.coeff F d m₀)) -
          ξ 0 * fam.mF F‖ ≤
        C * fam.normC wignerDerivOrder F * (Real.log rep.t) ^ (-queExp) := by
    intro F m₀ ξ hξ
    have hphase_self : star (rep.phase m₀) * rep.phase m₀ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', rep.phase_norm m₀]
      simp
    let g : ℤ → ℂ := fun d =>
      ξ d * (star (rep.phase m₀) * rep.phase (m₀ + d) *
        (rep.coeff F d m₀ - if d = 0 then fam.mF F else 0))
    let pt : ℤ → ℂ := fun d => if d = 0 then ξ 0 * fam.mF F else 0
    have hdecomp : (fun d : ℤ =>
        ξ d * (star (rep.phase m₀) * rep.phase (m₀ + d) * rep.coeff F d m₀)) =
        fun d => g d + pt d := by
      funext d
      dsimp only [g, pt]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte, add_zero]
        calc
          ξ 0 * (star (rep.phase m₀) * rep.phase m₀ * rep.coeff F 0 m₀)
              = ξ 0 * (1 * rep.coeff F 0 m₀) := by rw [hphase_self]
          _ = ξ 0 * (1 * (rep.coeff F 0 m₀ - fam.mF F)) + ξ 0 * fam.mF F := by ring
          _ = ξ 0 * (star (rep.phase m₀) * rep.phase m₀ * (rep.coeff F 0 m₀ - fam.mF F)) +
                ξ 0 * fam.mF F := by rw [hphase_self]
      · simp [hd]
    have hg_bound : ∀ d : ℤ, ‖g d‖ ≤
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
      intro d
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_mul, norm_star, rep.phase_norm m₀, rep.phase_norm (m₀ + d),
        one_mul, one_mul]
      calc
        ‖ξ d‖ * ‖rep.coeff F d m₀ - if d = 0 then fam.mF F else 0‖
            ≤ 1 * (A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) :=
              mul_le_mul (hξ d) (hmode rep F d m₀) (norm_nonneg _) zero_le_one
        _ = A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := one_mul _
    have hsum_maj : Summable (fun d : ℤ =>
        A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) := by
      have hrew : (fun d : ℤ =>
          A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) =
          fun d : ℤ => (A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
        funext d; ring
      rw [hrew]
      exact summable_int_inv_one_add_abs_sq.mul_left _
    have hg_norm_sum : Summable (fun d : ℤ => ‖g d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) hg_bound hsum_maj
    have hg_sum : Summable g := hg_norm_sum.of_norm
    have hpt_sum : Summable pt := summable_of_ne_finset_zero (s := {0}) (fun d hd => by
      simp only [Finset.mem_singleton] at hd; simp [pt, hd])
    refine ⟨by rw [hdecomp]; exact hg_sum.add hpt_sum, ?_⟩
    have hpt_tsum : ∑' d : ℤ, pt d = ξ 0 * fam.mF F := by
      dsimp only [pt]; rw [tsum_ite_eq]
    rw [hdecomp, hg_sum.tsum_add hpt_sum, hpt_tsum, add_sub_cancel_right]
    have hnorm30_32 : fam.normC 30 F ≤ fam.normC wignerDerivOrder F :=
      fam.normC_mono F (by unfold wignerDerivOrder; norm_num)
    calc
      ‖∑' d : ℤ, g d‖ ≤ ∑' d : ℤ, ‖g d‖ := norm_tsum_le_tsum_norm hg_norm_sum
      _ ≤ ∑' d : ℤ, A * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) :=
            hg_norm_sum.tsum_le_tsum hg_bound hsum_maj
      _ = (A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) *
            (∑' d : ℤ, (1 + |(d : ℝ)|) ^ (-2 : ℤ)) := by
            rw [← tsum_mul_left]; congr 1; funext d; ring
      _ ≤ (A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp)) * 5 := by
            have : 0 ≤ A * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by
              have := fam.normC_nonneg 30 F; positivity
            exact mul_le_mul_of_nonneg_left tsum_int_inv_one_add_abs_sq_le_five this
      _ = C_op * fam.normC 30 F * (Real.log rep.t) ^ (-queExp) := by dsimp [C_op]; ring
      _ ≤ C * fam.normC wignerDerivOrder F * (Real.log rep.t) ^ (-queExp) := by
            have hC_ge : C_op ≤ C := le_max_left _ _
            have h30_nn : 0 ≤ fam.normC 30 F := fam.normC_nonneg 30 F
            gcongr
  refine ⟨?_, hwigner_gen, ?_, ?_⟩
  · -- Theorem 1.1(a) and (b)
    intro F
    have h1 : ‖rep.fullOp F‖ ≤ C * fam.normC maassDerivOrder F * (Real.log rep.t) ^ (-queExp) := by
      have hC_ge : C_op ≤ C := le_max_left _ _
      have h30_nn : 0 ≤ fam.normC maassDerivOrder F := fam.normC_nonneg _ F
      exact (hfull_op F).trans (by gcongr)
    refine ⟨h1, fun u v hu hv => ?_⟩
    calc
      ‖⟪rep.fullOp F u, v⟫‖ ≤ ‖rep.fullOp F u‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (‖rep.fullOp F‖ * ‖u‖) * ‖v‖ := by gcongr; exact (rep.fullOp F).le_opNorm u
      _ = ‖rep.fullOp F‖ := by rw [hu, hv, mul_one, mul_one]
      _ ≤ C * fam.normC maassDerivOrder F * (Real.log rep.t) ^ (-queExp) := h1
  · -- Theorem 1.2(b) Wigner distribution (`m₀ = 0`, `ξ ≡ 1`)
    intro F
    have h := (hwigner_gen F 0 (fun _ => 1) (fun _ => by simp)).2
    simpa [rep.phase_zero] using h
  · -- Corollary 1.3 shrinking geodesic balls (via Target 6 self-adjoint sandwich + exponent balance!)
    intro x r hr_lo hr_hi
    set ε : ℝ := (Real.log rep.t) ^ (-ballExp)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hlog_pos _
    have hr_pos : 0 < r := lt_of_lt_of_le hε_pos hr_lo
    have hε_le : ε ≤ 1 / 4 := le_trans hr_lo (hr_hi.trans fam.hr₀_le)
    obtain ⟨F_minus, F_plus, hSm, hSp, hsand, him_m, him_p, hm_lo, hm_hi, hdiff, hnorm_m, hnorm_p⟩ :=
      rep.radial_cutoff x r ε hr_pos hr_hi hε_pos hε_le
    let A_minus : rep.H →L[ℂ] rep.H := rep.fullOp F_minus + fam.mF F_minus • ContinuousLinearMap.id ℂ rep.H
    let A_ball : rep.H →L[ℂ] rep.H := rep.ballOp x r + ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H
    let A_plus : rep.H →L[ℂ] rep.H := rep.fullOp F_plus + fam.mF F_plus • ContinuousLinearMap.id ℂ rep.H
    have hS_Am : IsSelfAdjoint A_minus := selfAdjoint_add_real_smul _ hSm _ him_m
    have hS_Ab : IsSelfAdjoint A_ball :=
      selfAdjoint_add_real_smul _ (rep.ballOp_selfAdjoint x r) _ (Complex.ofReal_im _)
    have hS_Ap : IsSelfAdjoint A_plus := selfAdjoint_add_real_smul _ hSp _ him_p
    have hmF_eq_re : ∀ F : fam.Obs, (fam.mF F).im = 0 → fam.mF F = (((fam.mF F).re : ℝ) : ℂ) := by
      intro F him; apply Complex.ext <;> simp [him]
    have hsub_m : A_minus - (((fam.mF F_minus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H =
        rep.fullOp F_minus := by
      have hA : A_minus = rep.fullOp F_minus +
          (((fam.mF F_minus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H :=
        congrArg (rep.fullOp F_minus + · • ContinuousLinearMap.id ℂ rep.H) (hmF_eq_re F_minus him_m)
      rw [hA, add_sub_cancel_right]
    have hsub_p : A_plus - (((fam.mF F_plus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H =
        rep.fullOp F_plus := by
      have hA : A_plus = rep.fullOp F_plus +
          (((fam.mF F_plus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H :=
        congrArg (rep.fullOp F_plus + · • ContinuousLinearMap.id ℂ rep.H) (hmF_eq_re F_plus him_p)
      rw [hA, add_sub_cancel_right]
    have hsub_b : A_ball - ((fam.mBall x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H =
        rep.ballOp x r := by
      dsimp [A_ball]; rw [add_sub_cancel_right]
    let E : ℝ := C_op * fam.C_cut * (ε * r) ^ (-32 : ℤ) * (Real.log rep.t) ^ (-queExp)
    have hEm : ‖A_minus - (((fam.mF F_minus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H‖ ≤ E := by
      rw [hsub_m]
      have h30_32 : fam.normC maassDerivOrder F_minus ≤ fam.normC 32 F_minus :=
        fam.normC_mono F_minus (by unfold maassDerivOrder; norm_num)
      calc
        ‖rep.fullOp F_minus‖ ≤ C_op * fam.normC maassDerivOrder F_minus * (Real.log rep.t) ^ (-queExp) :=
          hfull_op F_minus
        _ ≤ C_op * (fam.C_cut * (ε * r) ^ (-32 : ℤ)) * (Real.log rep.t) ^ (-queExp) := by
          have := h30_32.trans hnorm_m; gcongr
        _ = E := by dsimp [E]; ring
    have hEp : ‖A_plus - (((fam.mF F_plus).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ rep.H‖ ≤ E := by
      rw [hsub_p]
      have h30_32 : fam.normC maassDerivOrder F_plus ≤ fam.normC 32 F_plus :=
        fam.normC_mono F_plus (by unfold maassDerivOrder; norm_num)
      calc
        ‖rep.fullOp F_plus‖ ≤ C_op * fam.normC maassDerivOrder F_plus * (Real.log rep.t) ^ (-queExp) :=
          hfull_op F_plus
        _ ≤ C_op * (fam.C_cut * (ε * r) ^ (-32 : ℤ)) * (Real.log rep.t) ^ (-queExp) := by
          have := h30_32.trans hnorm_p; gcongr
        _ = E := by dsimp [E]; ring
    have hball_raw : ‖rep.ballOp x r‖ ≤ ((fam.mF F_plus).re - (fam.mF F_minus).re) + E := by
      rw [← hsub_b]
      exact target6_hilbert_weighted_shift_and_conductors.2.2.2.1
        A_minus A_ball A_plus (fam.mF F_minus).re (fam.mBall x r) (fam.mF F_plus).re E
        hS_Am hS_Ab hS_Ap hsand hm_lo hm_hi hEm hEp
    have hbal := hBallBal rep.t fam.r₀ r rep.ht fam.hr₀_pos fam.hr₀_le hr_lo hr_hi
    have hvol := fam.mBall_lower x r hr_pos hr_hi
    have hvol_pos : 0 < fam.c_vol * r ^ 3 := mul_pos fam.hc_vol (pow_pos hr_pos 3)
    have hball_le : ‖rep.ballOp x r‖ ≤ C * fam.mBall x r * (Real.log rep.t) ^ (-ballExp) := by
      have hεr_split : (ε * r) ^ (-32 : ℤ) / r ^ 3 = ε ^ (-32 : ℤ) * r ^ (-35 : ℤ) := by
        rw [mul_zpow, div_eq_mul_inv]
        have hr3 : (r ^ (3 : ℕ))⁻¹ = r ^ (-3 : ℤ) := by rw [zpow_neg]; norm_cast
        have hadd : (-32 : ℤ) + (-3 : ℤ) = (-35 : ℤ) := by norm_num
        rw [mul_assoc, hr3, ← zpow_add₀ hr_pos.ne', hadd]
      have hE_eq : E = fam.C_cut * C_op * r ^ 3 *
          ((Real.log rep.t) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)) := by
        dsimp [E]
        have hr3_ne : r ^ 3 ≠ 0 := (pow_pos hr_pos 3).ne'
        have h1 : (ε * r) ^ (-32 : ℤ) = r ^ 3 * (ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)) := by
          rw [← hεr_split]; field_simp
        rw [h1]; ring
      have hcomb : ((fam.mF F_plus).re - (fam.mF F_minus).re) + E ≤
          fam.C_cut * (1 + C_op) * r ^ 3 * (2 * (Real.log rep.t) ^ (-ballExp)) := by
        set X : ℝ := (Real.log rep.t) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)
        have hX_nn : 0 ≤ X := by
          dsimp [X]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog_pos.le _) (zpow_nonneg hε_pos.le _))
            (zpow_nonneg hr_pos.le _)
        have hcr_nn : 0 ≤ fam.C_cut * r ^ 3 := mul_nonneg fam.hC_cut.le (pow_nonneg hr_pos.le 3)
        have hstep1 : fam.C_cut * ε * r ^ 3 ≤ fam.C_cut * (1 + C_op) * r ^ 3 * ε := by
          have : fam.C_cut * (1 + C_op) * r ^ 3 * ε - fam.C_cut * ε * r ^ 3 =
              fam.C_cut * r ^ 3 * (C_op * ε) := by ring
          have hpos : 0 ≤ fam.C_cut * r ^ 3 * (C_op * ε) :=
            mul_nonneg hcr_nn (mul_nonneg hC_op_pos.le hε_pos.le)
          linarith
        have hstep2 : fam.C_cut * C_op * r ^ 3 * X ≤ fam.C_cut * (1 + C_op) * r ^ 3 * X := by
          have : fam.C_cut * (1 + C_op) * r ^ 3 * X - fam.C_cut * C_op * r ^ 3 * X =
              fam.C_cut * r ^ 3 * X := by ring
          have hpos : 0 ≤ fam.C_cut * r ^ 3 * X := mul_nonneg hcr_nn hX_nn
          linarith
        have hbal' : ε + X ≤ 2 * (Real.log rep.t) ^ (-ballExp) := hbal
        calc
          ((fam.mF F_plus).re - (fam.mF F_minus).re) + E
              ≤ fam.C_cut * ε * r ^ 3 + fam.C_cut * C_op * r ^ 3 * X := by
                rw [← hE_eq]; linarith
          _ ≤ fam.C_cut * (1 + C_op) * r ^ 3 * (ε + X) := by
                have : fam.C_cut * (1 + C_op) * r ^ 3 * (ε + X) =
                    fam.C_cut * (1 + C_op) * r ^ 3 * ε + fam.C_cut * (1 + C_op) * r ^ 3 * X := by ring
                linarith
          _ ≤ fam.C_cut * (1 + C_op) * r ^ 3 * (2 * (Real.log rep.t) ^ (-ballExp)) := by
                have : 0 ≤ fam.C_cut * (1 + C_op) * r ^ 3 :=
                  mul_nonneg (mul_nonneg fam.hC_cut.le (by linarith)) (pow_nonneg hr_pos.le 3)
                exact mul_le_mul_of_nonneg_left hbal' this
      have hr3_le : r ^ 3 ≤ fam.mBall x r / fam.c_vol := by
        rw [le_div_iff₀ fam.hc_vol]; linarith
      have hC_ge : C_ball ≤ C := le_max_right _ _
      calc
        ‖rep.ballOp x r‖ ≤ ((fam.mF F_plus).re - (fam.mF F_minus).re) + E := hball_raw
        _ ≤ fam.C_cut * (1 + C_op) * r ^ 3 * (2 * (Real.log rep.t) ^ (-ballExp)) := hcomb
        _ ≤ fam.C_cut * (1 + C_op) * (fam.mBall x r / fam.c_vol) *
              (2 * (Real.log rep.t) ^ (-ballExp)) := by
              have := fam.hC_cut; gcongr
        _ = C_ball * fam.mBall x r * (Real.log rep.t) ^ (-ballExp) := by
              dsimp [C_ball]; ring
        _ ≤ C * fam.mBall x r * (Real.log rep.t) ^ (-ballExp) := by
              have hmB_nn : 0 ≤ fam.mBall x r := le_trans hvol_pos.le hvol
              gcongr
    refine ⟨hball_le, fun u hu => ?_⟩
    calc
      |(⟪rep.ballOp x r u, u⟫).re| ≤ ‖⟪rep.ballOp x r u, u⟫‖ := Complex.abs_re_le_norm _
      _ ≤ ‖rep.ballOp x r u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (‖rep.ballOp x r‖ * ‖u‖) * ‖u‖ := by gcongr; exact (rep.ballOp x r).le_opNorm u
      _ = ‖rep.ballOp x r‖ := by rw [hu, mul_one, mul_one]
      _ ≤ C * fam.mBall x r * (Real.log rep.t) ^ (-ballExp) := hball_le

end EffectiveQUE
