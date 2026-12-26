-- Copyright (C) the author 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.RealSpectral
public import EffectiveQUE.RealCuspIBP
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie-Algebra Casimir Recurrence, Liouville Normalization, and Right-`K` Fourier Decay

Proves from first principles over `X = PSL(2, ℤ) \ PSL(2, ℝ)` (`RealDefs.lean`):
1. `volume_fdo_eq` & `isProbabilityMeasure_liouvilleMeasure`: exact hyperbolic area `π / 3` of
   `ModularGroup.fdo` and `IsProbabilityMeasure liouvilleMeasure`, yielding `‖mF F‖ ≤ normC K₀ 0 F`.
2. `derivLeft_sub_eq_rot_deriv`: the `SO(2)` infinitesimal generator `∂_θ = D_E - D_{E_-}` on
   smooth functions `IsSmoothOnX f`.
3. `fourierMode_hasWeight` & `fourierMode_norm_decay`: `fourierMode d F.toFun` has weight `2d` and
   obeys `‖fourierMode d F.toFun x‖ ≤ C_m (1 + |d|)^{-m} normC K₀ m F` via `θ`-integration by parts.
4. **Lemma 3.1 (`maassPeriod_casimir_rec`)** and **Section 9.1 (`holoPeriod_casimir_rec`)**:
   exact pointwise Casimir Leibniz rule on `ψ_k \bar{ψ_{k+d}}` paired with `casimir_ibp_maass` /
   `casimir_ibp_holo` to prove `SatisfiesMaassCasimirRec` and `SatisfiesHoloCasimirRec`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealCasimirBridge

open scoped BigOperators MatrixGroups UpperHalfPlane ContDiff
open MeasureTheory EffectiveQUE

/-! ### 1. Exact Volume of `𝒟ᵒ`, Liouville Probability Measure, and `C^r` Seminorm Bounds -/

/-- Exact hyperbolic area `volume ModularGroup.fdo = ENNReal.ofReal (Real.pi / 3)`. -/
theorem volume_fdo_eq : (volume : Measure ℍ) ModularGroup.fdo = ENNReal.ofReal (Real.pi / 3) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < (1 : ℝ) / 2 ∧ Real.sqrt (1 - p.1 ^ 2) < p.2}
  have hS_open : IsOpen S := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    · exact isOpen_lt (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2)))
        continuous_snd
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have h_img : Complex.measurableEquivRealProd '' (((↑) : ℍ → ℂ) '' ModularGroup.fdo) = S := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, ModularGroup.fdo, Set.mem_ofPred_eq,
      Complex.measurableEquivRealProd_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨c, ⟨z, ⟨hnorm, hre⟩, rfl⟩, hx_eq, hy_eq⟩
      rw [← hx_eq, ← hy_eq]
      have hy : 0 < (z : ℂ).im := z.coe_im_pos
      have hsq : 1 < (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im := by
        simpa [Complex.normSq_apply] using hnorm
      refine ⟨by simpa using hre, ?_⟩
      rw [Real.sqrt_lt' hy]
      nlinarith [hsq]
    · rintro ⟨hx, hy_sqrt⟩
      have hy : 0 < y := lt_of_le_of_lt (Real.sqrt_nonneg _) hy_sqrt
      have hsq : 1 - x ^ 2 < y ^ 2 := (Real.sqrt_lt' hy).mp hy_sqrt
      let z : ℍ := ⟨⟨x, y⟩, hy⟩
      refine ⟨(z : ℂ), ⟨z, ⟨?_, ?_⟩, rfl⟩, rfl, rfl⟩
      · change 1 < Complex.normSq (⟨x, y⟩ : ℂ)
        simp only [Complex.normSq_apply]
        nlinarith [hsq]
      · change |x| < 1 / 2
        exact hx
  rw [UpperHalfPlane.volume_eq_lintegral]
  have h_emb : ∫⁻ z : ℂ in ((↑) : ℍ → ℂ) '' ModularGroup.fdo,
      ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) =
    ∫⁻ p : ℝ × ℝ in Complex.measurableEquivRealProd '' (((↑) : ℍ → ℂ) '' ModularGroup.fdo),
      ↑((1 / ‖p.2‖₊) ^ 2 : NNReal) := by
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => ↑((1 / ‖p.2‖₊) ^ 2 : NNReal))
      (((↑) : ℍ → ℂ) '' ModularGroup.fdo)
  rw [h_emb, h_img]
  let w : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal ((1 / ‖p.2‖) ^ 2)
  have hw_eq : ∀ p : ℝ × ℝ, (↑((1 / ‖p.2‖₊) ^ 2 : NNReal) : ENNReal) = w p := by
    intro p
    rw [ENNReal.coe_nnreal_eq]
    congr 1
  simp_rw [hw_eq]
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_snd.norm).pow_const 2)
  rw [← lintegral_indicator hS_meas w, Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ (hw_meas.indicator hS_meas).aemeasurable]
  have h_inner : ∀ x : ℝ,
      (∫⁻ y : ℝ, S.indicator w (x, y)) =
        (Set.Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun u => ENNReal.ofReal (1 / Real.sqrt (1 - u ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx]
      have hx_abs : |x| < (1 : ℝ) / 2 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      let c : ℝ := Real.sqrt (1 - x ^ 2)
      have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have h_ind : (fun y : ℝ => S.indicator w (x, y)) =
          (Set.Ioi c).indicator (fun y => ENNReal.ofReal (y ^ (-2 : ℝ))) := by
        ext y
        by_cases hy : y ∈ Set.Ioi c
        · have hy_lt : c < y := hy
          have hmem : (x, y) ∈ S := ⟨hx_abs, hy_lt⟩
          have hy_pos : 0 < y := lt_trans hc hy_lt
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
          dsimp only [w]
          congr 1
          rw [Real.norm_of_nonneg hy_pos.le, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hy_pos.le, Real.rpow_natCast, one_div, inv_pow]
        · have hnmem : (x, y) ∉ S := fun h => hy h.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hy]
      rw [h_ind, lintegral_indicator measurableSet_Ioi]
      have hint : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi c) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] (fun y : ℝ => y ^ (-2 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact Real.rpow_nonneg (lt_trans hc hy).le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc]
      congr 1
      have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [h1, Real.rpow_neg_one]
      ring
    · rw [Set.indicator_of_notMem hx]
      have hx_nabs : ¬ (|x| < (1 : ℝ) / 2) := by
        intro h
        rw [abs_lt] at h
        exact hx ⟨by linarith [h.1], h.2⟩
      have h_zero : ∀ y : ℝ, S.indicator w (x, y) = 0 := fun y =>
        Set.indicator_of_notMem (fun h => hx_nabs h.1) _
      simp_rw [h_zero, lintegral_zero]
  simp_rw [h_inner]
  rw [lintegral_indicator measurableSet_Ioo]
  let g : ℝ → ℝ := fun u => 1 / Real.sqrt (1 - u ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine continuousOn_const.div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_id.pow 2)))
      fun u hu => ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2]))
  have hg_int_Ioo : IntegrableOn g (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))] g :=
    Filter.Eventually.of_forall fun u => by dsimp only [g]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int_Ioo hg_nn,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hg_ivl : IntervalIntegrable g volume (-1 / 2 : ℝ) (1 / 2) :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
  have h_ftc : (∫ u in (-1 / 2 : ℝ)..(1 / 2), g u) =
      Real.arcsin (1 / 2) - Real.arcsin (-1 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) hg_ivl
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
    exact Real.hasDerivAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
  have harcsin_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harcsin_neg : Real.arcsin (-1 / 2 : ℝ) = -(Real.pi / 6) := by
    rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by ring, Real.arcsin_neg, harcsin_half]
  rw [h_ftc, harcsin_half, harcsin_neg]
  congr 1
  ring

/-- The normalized Liouville measure `liouvilleMeasure` on `X = PSL(2, ℤ) \ PSL(2, ℝ)` is a
    probability measure (`liouvilleMeasure Set.univ = 1`). -/
theorem isProbabilityMeasure_liouvilleMeasure : IsProbabilityMeasure liouvilleMeasure := by
  haveI : IsProbabilityMeasure baseMeasureY := by
    refine ⟨?_⟩
    unfold baseMeasureY
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_fdo_eq]
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 / Real.pi)]
    have hmul : (3 / Real.pi) * (Real.pi / 3) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hmul, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure fdMeasure := by
    unfold fdMeasure
    infer_instance
  unfold liouvilleMeasure
  infer_instance

private def wordsOfLength : ℕ → Finset (List ChevalleyDir)
  | 0 => {[]}
  | n + 1 =>
    (wordsOfLength n).biUnion fun w =>
      ({ChevalleyDir.E :: w, ChevalleyDir.EMinus :: w, ChevalleyDir.H :: w} :
        Finset (List ChevalleyDir))

private lemma mem_wordsOfLength : ∀ (w : List ChevalleyDir), w ∈ wordsOfLength w.length
  | [] => by simp [wordsOfLength]
  | z :: rest => by
    simp only [List.length_cons, wordsOfLength, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨rest, mem_wordsOfLength rest, ?_⟩
    cases z <;> simp

private def wordsLe (r : ℕ) : Finset (List ChevalleyDir) :=
  (Finset.range (r + 1)).biUnion wordsOfLength

private lemma mem_wordsLe {w : List ChevalleyDir} {r : ℕ} (hw : w.length ≤ r) :
    w ∈ wordsLe r := by
  simp only [wordsLe, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨w.length, Nat.lt_succ_of_le hw, mem_wordsOfLength w⟩

private lemma nil_mem_wordsLe (r : ℕ) : ([] : List ChevalleyDir) ∈ wordsLe r :=
  mem_wordsLe (Nat.zero_le r)

private lemma normC_set_bddAbove {K₀ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₀) :
    BddAbove {v : ℝ | ∃ w : List ChevalleyDir, w.length ≤ r ∧
      ∃ x : PhaseSpaceX, v = ‖iterDerivLeft w F.toFun x‖} := by
  let b : List ChevalleyDir → ℝ := fun w => Classical.choose (F.derivs_bdd w)
  have hb : ∀ (w : List ChevalleyDir) (x : PhaseSpaceX), ‖iterDerivLeft w F.toFun x‖ ≤ b w :=
    fun w x => Classical.choose_spec (F.derivs_bdd w) ⟨x, rfl⟩
  refine ⟨(wordsLe r).sup' ⟨[], nil_mem_wordsLe r⟩ b, ?_⟩
  rintro v ⟨w, hw, x, rfl⟩
  exact (hb w x).trans (Finset.le_sup' b (mem_wordsLe hw))

private lemma norm_iterDerivLeft_le_normC {K₀ : Set PhaseSpaceX} {r : ℕ}
    (F : SmoothCompactObs K₀) {w : List ChevalleyDir} (hw : w.length ≤ r) (x : PhaseSpaceX) :
    ‖iterDerivLeft w F.toFun x‖ ≤ normC K₀ r F :=
  le_csSup (normC_set_bddAbove r F) ⟨w, hw, x, rfl⟩

private lemma normC_nonneg {K₀ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₀) :
    0 ≤ normC K₀ r F :=
  le_trans (norm_nonneg _) (norm_iterDerivLeft_le_normC F (w := []) (Nat.zero_le r) (projX 1))

private lemma normC_mono {K₀ : Set PhaseSpaceX} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (F : SmoothCompactObs K₀) : normC K₀ r₁ F ≤ normC K₀ r₂ F := by
  refine csSup_le_csSup (normC_set_bddAbove r₂ F) ⟨‖F.toFun (projX 1)‖, [], Nat.zero_le r₁,
    projX 1, rfl⟩ ?_
  rintro v ⟨w, hw, x, rfl⟩
  exact ⟨w, hw.trans hr, x, rfl⟩

/-- Haar integral bound `‖mF F‖ ≤ normC K₀ 0 F` from `IsProbabilityMeasure liouvilleMeasure`. -/
theorem mF_norm_le_normC_zero {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    ‖mF F‖ ≤ normC K₀ 0 F := by
  haveI : IsProbabilityMeasure liouvilleMeasure := isProbabilityMeasure_liouvilleMeasure
  unfold mF
  calc ‖∫ x, F.toFun x ∂liouvilleMeasure‖
      ≤ ∫ x, ‖F.toFun x‖ ∂liouvilleMeasure := norm_integral_le_integral_norm F.toFun
    _ ≤ ∫ _ : PhaseSpaceX, normC K₀ 0 F ∂liouvilleMeasure := by
        refine integral_mono (RealPhaseSpace.smoothObs_integrable F).norm
          (integrable_const _) fun x => ?_
        simpa [iterDerivLeft] using norm_iterDerivLeft_le_normC F (w := []) le_rfl x
    _ = normC K₀ 0 F := by simp

/-! ### 2. Smooth Local Iwasawa Chart on `SL(2, ℝ)` and Left-Invariant Lie-Algebra Calculus -/

private lemma exists_sl2_rep (x : PhaseSpaceX) : ∃ A : SL(2, ℝ), x = projX (toG A) := by
  rcases Quot.exists_rep x with ⟨g, rfl⟩
  rcases QuotientGroup.mk_surjective g with ⟨A, rfl⟩
  exact ⟨A, rfl⟩

private lemma rightMulX_projX_toG (A B : SL(2, ℝ)) :
    rightMulX (projX (toG A)) (toG B) = projX (toG (A * B)) := by
  change projX (toG A * toG B) = projX (toG (A * B))
  unfold toG
  rw [← QuotientGroup.mk_mul]

private lemma rightMulX_mul (x : PhaseSpaceX) (g₁ g₂ : GroupG) :
    rightMulX (rightMulX x g₁) g₂ = rightMulX x (g₁ * g₂) := by
  rcases Quot.exists_rep x with ⟨g₀, rfl⟩
  change projX ((g₀ * g₁) * g₂) = projX (g₀ * (g₁ * g₂))
  rw [mul_assoc]

private lemma rightMulX_one (x : PhaseSpaceX) : rightMulX x 1 = x := by
  rcases Quot.exists_rep x with ⟨g₀, rfl⟩
  change projX (g₀ * 1) = projX g₀
  rw [mul_one]

private lemma slN_zero : slN 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slN]

private lemma slExpEMinus_zero : slExpEMinus 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slExpEMinus]

private lemma slExpH_zero : slExpH 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slExpH]

private lemma slK_zero : slK 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slK]

private lemma slA_one : slA 1 zero_lt_one = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slA]

private lemma sl2_coe_inj {A B : SL(2, ℝ)}
    (h : (A : Matrix (Fin 2) (Fin 2) ℝ) = (B : Matrix (Fin 2) (Fin 2) ℝ)) : A = B :=
  Subtype.val_injective h

@[simp] private lemma coe_sl2_mk (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M.det = 1) :
    ((⟨M, h⟩ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = M := rfl

@[simp] private lemma coe_slN (x : ℝ) :
    ((slN x : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

@[simp] private lemma coe_slA (y : ℝ) (hy : 0 < y) :
    ((slA y hy : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt y, 0; 0, (Real.sqrt y)⁻¹] := rfl

@[simp] private lemma coe_slK (θ : ℝ) :
    ((slK θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl

@[simp] private lemma coe_slExpEMinus (s : ℝ) :
    ((slExpEMinus s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; s, 1] := rfl

@[simp] private lemma coe_slExpH (s : ℝ) :
    ((slExpH s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp s, 0; 0, Real.exp (-s)] := rfl

private lemma slK_add (α β : ℝ) : slK (α + β) = slK α * slK β := by
  apply sl2_coe_inj
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma rotKG_add (α β : ℝ) : rotKG (α + β) = rotKG α * rotKG β := by
  unfold rotKG toG
  rw [slK_add, QuotientGroup.mk_mul]

private lemma rotKG_add_pi (θ : ℝ) : rotKG (θ + Real.pi) = rotKG θ := by
  have hraw : ∀ t : ℝ, iwasawaRaw ⟨⟨0, 1⟩, zero_lt_one⟩ t = rotKG t := by
    intro t
    unfold iwasawaRaw rotKG
    change toG (slN 0 * slA 1 zero_lt_one * slK t) = toG (slK t)
    rw [slN_zero, slA_one, one_mul, one_mul]
  have h := iwasawaRaw_add_zmul_pi ⟨⟨0, 1⟩, zero_lt_one⟩ θ 1
  simpa only [Int.cast_one, one_mul, hraw] using h

private noncomputable def expMat (Z : ChevalleyDir) (s : ℝ) : SL(2, ℝ) :=
  match Z with
  | .E => slN s
  | .EMinus => slExpEMinus s
  | .H => slExpH s

private lemma toG_expMat (Z : ChevalleyDir) (s : ℝ) : toG (expMat Z s) = expDirG Z s := by
  cases Z <;> rfl

private lemma expMat_zero (Z : ChevalleyDir) : expMat Z 0 = 1 := by
  cases Z
  · exact slN_zero
  · exact slExpEMinus_zero
  · exact slExpH_zero

private lemma expDirG_zero (Z : ChevalleyDir) : expDirG Z 0 = 1 := by
  rw [← toG_expMat, expMat_zero]; rfl

private abbrev E4 : Type := (ℝ × ℝ) × (ℝ × ℝ)

private def matToE4 (M : Matrix (Fin 2) (Fin 2) ℝ) : E4 :=
  ((M 0 0, M 0 1), (M 1 0, M 1 1))

private noncomputable def chartD (θ₀ : ℝ) (q : E4) : ℝ :=
  -q.2.1 * Real.sin θ₀ + q.2.2 * Real.cos θ₀

private noncomputable def chartC (θ₀ : ℝ) (q : E4) : ℝ :=
  q.2.1 * Real.cos θ₀ + q.2.2 * Real.sin θ₀

private noncomputable def localChart (θ₀ : ℝ) (q : E4) : ℝ × ℝ × ℝ :=
  let a := q.1.1
  let b := q.1.2
  let c := q.2.1
  let d := q.2.2
  let r2 := c ^ 2 + d ^ 2
  ((a * c + b * d) / r2, r2⁻¹, Real.arctan (-chartC θ₀ q / chartD θ₀ q) + θ₀)

private lemma chartC_sq_add_chartD_sq (θ₀ : ℝ) (q : E4) :
    chartC θ₀ q ^ 2 + chartD θ₀ q ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ₀
  unfold chartC chartD
  linear_combination (q.2.1 ^ 2 + q.2.2 ^ 2) * h

private lemma exists_chartD_pos (A : SL(2, ℝ)) :
    ∃ θ₀ : ℝ, 0 < chartD θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ)
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  rcases lt_trichotomy (M 1 1) 0 with hd | hd | hd
  · refine ⟨Real.pi, ?_⟩
    simp [chartD, matToE4, M]
    linarith
  · have hc_ne : M 1 0 ≠ 0 := by
      intro hc
      rw [hd, hc] at hdet
      norm_num at hdet
    rcases lt_or_gt_of_ne hc_ne with hc | hc
    · refine ⟨Real.pi / 2, ?_⟩
      simp [chartD, matToE4, M]
      linarith
    · refine ⟨-(Real.pi / 2), ?_⟩
      simp [chartD, matToE4, M]
      linarith
  · refine ⟨0, ?_⟩
    simp [chartD, matToE4, M]
    linarith

private lemma contDiffAt_localChart (θ₀ : ℝ) {q₀ : E4} (hq₀ : 0 < chartD θ₀ q₀) :
    ContDiffAt ℝ ∞ (localChart θ₀) q₀ := by
  have hr2_pos : 0 < q₀.2.1 ^ 2 + q₀.2.2 ^ 2 := by
    have h := chartC_sq_add_chartD_sq θ₀ q₀
    nlinarith [sq_nonneg (chartC θ₀ q₀), h]
  have ha : ContDiffAt ℝ ∞ (fun q : E4 => q.1.1) q₀ := contDiffAt_fst.comp q₀ contDiffAt_fst
  have hb : ContDiffAt ℝ ∞ (fun q : E4 => q.1.2) q₀ := contDiffAt_snd.comp q₀ contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ (fun q : E4 => q.2.1) q₀ := contDiffAt_fst.comp q₀ contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun q : E4 => q.2.2) q₀ := contDiffAt_snd.comp q₀ contDiffAt_snd
  have hr2 : ContDiffAt ℝ ∞ (fun q : E4 => q.2.1 ^ 2 + q.2.2 ^ 2) q₀ := by
    have h_eq : (fun q : E4 => q.2.1 ^ 2 + q.2.2 ^ 2) =
        fun q : E4 => q.2.1 * q.2.1 + q.2.2 * q.2.2 := by
      ext q; ring
    rw [h_eq]
    exact (hc.mul hc).add (hd.mul hd)
  have hC : ContDiffAt ℝ ∞ (chartC θ₀) q₀ :=
    (hc.mul contDiffAt_const).add (hd.mul contDiffAt_const)
  have hD : ContDiffAt ℝ ∞ (chartD θ₀) q₀ :=
    (hc.neg.mul contDiffAt_const).add (hd.mul contDiffAt_const)
  have hu : ContDiffAt ℝ ∞ (fun q : E4 => (q.1.1 * q.2.1 + q.1.2 * q.2.2) /
      (q.2.1 ^ 2 + q.2.2 ^ 2)) q₀ :=
    ((ha.mul hc).add (hb.mul hd)).div hr2 hr2_pos.ne'
  have hv : ContDiffAt ℝ ∞ (fun q : E4 => (q.2.1 ^ 2 + q.2.2 ^ 2)⁻¹) q₀ :=
    hr2.inv hr2_pos.ne'
  have hθ : ContDiffAt ℝ ∞ (fun q : E4 =>
      Real.arctan (-chartC θ₀ q / chartD θ₀ q) + θ₀) q₀ :=
    (Real.contDiff_arctan.contDiffAt.comp q₀ (hC.neg.div hD hq₀.ne')).add contDiffAt_const
  exact hu.prodMk (hv.prodMk hθ)

private lemma iwasawaPullback_localChart_eq (f : PhaseSpaceX → ℂ) (θ₀ : ℝ)
    (A : SL(2, ℝ)) (hA : 0 < chartD θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ))) :
    iwasawaPullback f (localChart θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ))) =
      f (projX (toG A)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ)
  let q : E4 := matToE4 M
  let a : ℝ := M 0 0
  let b : ℝ := M 0 1
  let c : ℝ := M 1 0
  let d : ℝ := M 1 1
  let c' : ℝ := chartC θ₀ q
  let d' : ℝ := chartD θ₀ q
  have hd'_pos : 0 < d' := hA
  let r2 : ℝ := c ^ 2 + d ^ 2
  have h_r2_eq : c' ^ 2 + d' ^ 2 = r2 := chartC_sq_add_chartD_sq θ₀ q
  have hr2_pos : 0 < r2 := by nlinarith [sq_nonneg c', h_r2_eq, hd'_pos]
  have hv : 0 < r2⁻¹ := inv_pos.mpr hr2_pos
  let r : ℝ := Real.sqrt r2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have hd'_ne : d' ≠ 0 := hd'_pos.ne'
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  let φ : ℝ := Real.arctan (-c' / d')
  have h_one_add : 1 + (-c' / d') ^ 2 = (r / d') ^ 2 := by
    have hd2_ne : d' ^ 2 ≠ 0 := pow_ne_zero 2 hd'_ne
    rw [div_pow, div_pow, hr_sq, ← h_r2_eq, neg_sq, add_div, div_self hd2_ne, add_comm]
  have h_sqrt_one_add : Real.sqrt (1 + (-c' / d') ^ 2) = r / d' := by
    have h_ratio_nonneg : 0 ≤ r / d' := div_nonneg hr_pos.le hd'_pos.le
    rw [h_one_add, Real.sqrt_sq h_ratio_nonneg]
  have hcos_φ : Real.cos φ = d' / r := by
    dsimp only [φ]
    rw [Real.cos_arctan, h_sqrt_one_add, one_div_div]
  have hsin_φ : Real.sin φ = -c' / r := by
    dsimp only [φ]
    rw [Real.sin_arctan, h_sqrt_one_add, div_div_div_cancel_right₀ hd'_ne]
  have h_trig := Real.sin_sq_add_cos_sq θ₀
  have hcos_θ : Real.cos (φ + θ₀) = d / r := by
    rw [Real.cos_add, hcos_φ, hsin_φ]
    dsimp only [c', d', chartC, chartD, q, matToE4, c, d]
    field_simp [hr_ne]
    linear_combination M 1 1 * h_trig
  have hsin_θ : Real.sin (φ + θ₀) = -(c / r) := by
    rw [Real.sin_add, hcos_φ, hsin_φ]
    dsimp only [c', d', chartC, chartD, q, matToE4, c, d]
    field_simp [hr_ne]
    linear_combination -(M 1 0) * h_trig
  have hdet : a * d - b * c = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  have h00_val : r⁻¹ * (d / r) + ((a * c + b * d) / r2 * r) * (c / r) = a := by
    have h1 : d + (a * c + b * d) * c = a * r2 := by
      dsimp only [r2]
      linear_combination -d * hdet
    have h2 : r⁻¹ * (d / r) = d / r2 := by
      rw [← hr_sq, sq, inv_eq_one_div, div_mul_div_comm, one_mul]
    have h3 : ((a * c + b * d) / r2 * r) * (c / r) = ((a * c + b * d) * c) / r2 := by
      rw [mul_assoc, mul_div_cancel₀ _ hr_ne, div_mul_eq_mul_div]
    rw [h2, h3, ← add_div, h1, mul_div_cancel_right₀ a hr2_ne]
  have h01_val : r⁻¹ * -(c / r) + ((a * c + b * d) / r2 * r) * (d / r) = b := by
    have h1 : -c + (a * c + b * d) * d = b * r2 := by
      dsimp only [r2]
      linear_combination c * hdet
    have h2 : r⁻¹ * -(c / r) = -c / r2 := by
      rw [← hr_sq, sq, inv_eq_one_div, mul_neg, div_mul_div_comm, one_mul, neg_div]
    have h3 : ((a * c + b * d) / r2 * r) * (d / r) = ((a * c + b * d) * d) / r2 := by
      rw [mul_assoc, mul_div_cancel₀ _ hr_ne, div_mul_eq_mul_div]
    rw [h2, h3, ← add_div, h1, mul_div_cancel_right₀ b hr2_ne]
  have h_sl2 : slN ((a * c + b * d) / r2) * slA r2⁻¹ hv * slK (φ + θ₀) = A := by
    have hsqrt_inv : Real.sqrt r2⁻¹ = r⁻¹ := Real.sqrt_inv r2
    apply sl2_coe_inj
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hsqrt_inv, hcos_θ, hsin_θ]
    · change _ = a
      linear_combination h00_val
    · change _ = b
      linear_combination h01_val
    · change _ = c
      exact mul_div_cancel₀ c hr_ne
    · change _ = d
      exact mul_div_cancel₀ d hr_ne
  unfold iwasawaPullback localChart
  dsimp only [M, q, matToE4, a, b, c, d, r2, c', d', φ] at h_sl2 hv ⊢
  simp only [hv, ↓reduceDIte]
  unfold iwasawaRaw
  simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]
  rw [h_sl2]

private lemma contDiffAt_pullback_comp_localChart {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (θ₀ : ℝ) {q₀ : E4} (hq₀ : 0 < chartD θ₀ q₀) :
    ContDiffAt ℝ ∞ ((iwasawaPullback f) ∘ (localChart θ₀)) q₀ := by
  have hr2_pos : 0 < q₀.2.1 ^ 2 + q₀.2.2 ^ 2 := by
    have h := chartC_sq_add_chartD_sq θ₀ q₀
    nlinarith [sq_nonneg (chartC θ₀ q₀), h]
  have hU_open : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h_mem : localChart θ₀ q₀ ∈ {p : ℝ × ℝ × ℝ | 0 < p.2.1} := inv_pos.mpr hr2_pos
  have hf_at : ContDiffAt ℝ ∞ (iwasawaPullback f) (localChart θ₀ q₀) :=
    hf.contDiffAt (hU_open.mem_nhds h_mem)
  exact hf_at.comp q₀ (contDiffAt_localChart θ₀ hq₀)

private def vecDir : ChevalleyDir → E4 → E4
  | .E, q => ((0, q.1.1), (0, q.2.1))
  | .EMinus, q => ((q.1.2, 0), (q.2.2, 0))
  | .H, q => ((q.1.1, -q.1.2), (q.2.1, -q.2.2))

private def vecRot (q : E4) : E4 :=
  ((-q.1.2, q.1.1), (-q.2.2, q.2.1))

private lemma vecDir_sub_eq_vecRot (q : E4) :
    vecDir .E q - vecDir .EMinus q = vecRot q := by
  ext <;> simp [vecDir, vecRot]

private lemma contDiff_vecDir (Z : ChevalleyDir) : ContDiff ℝ ∞ (vecDir Z) := by
  have h11 : ContDiff ℝ ∞ (fun q : E4 => q.1.1) := contDiff_fst.comp contDiff_fst
  have h12 : ContDiff ℝ ∞ (fun q : E4 => q.1.2) := contDiff_snd.comp contDiff_fst
  have h21 : ContDiff ℝ ∞ (fun q : E4 => q.2.1) := contDiff_fst.comp contDiff_snd
  have h22 : ContDiff ℝ ∞ (fun q : E4 => q.2.2) := contDiff_snd.comp contDiff_snd
  cases Z
  · exact (contDiff_const.prodMk h11).prodMk (contDiff_const.prodMk h21)
  · exact (h12.prodMk contDiff_const).prodMk (h22.prodMk contDiff_const)
  · exact (h11.prodMk h12.neg).prodMk (h21.prodMk h22.neg)

private lemma hasDerivAt_matToE4_expMat (A : SL(2, ℝ)) (Z : ChevalleyDir) :
    HasDerivAt (fun s : ℝ => matToE4 ((A * expMat Z s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      (vecDir Z (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ))) 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ)
  cases Z
  · have heq : (fun s : ℝ => matToE4 ((A * expMat .E s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun s : ℝ => ((M 0 0, M 0 0 * s + M 0 1), (M 1 0, M 1 0 * s + M 1 1)) := by
      ext s <;> simp [M, expMat, matToE4, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    have h01 : HasDerivAt (fun s : ℝ => M 0 0 * s + M 0 1) (M 0 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (M 0 0)).add_const (M 0 1)
    have h11 : HasDerivAt (fun s : ℝ => M 1 0 * s + M 1 1) (M 1 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (M 1 0)).add_const (M 1 1)
    exact ((hasDerivAt_const (0 : ℝ) (M 0 0)).prodMk h01).prodMk
      ((hasDerivAt_const (0 : ℝ) (M 1 0)).prodMk h11)
  · have heq : (fun s : ℝ =>
        matToE4 ((A * expMat .EMinus s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun s : ℝ => ((M 0 0 + M 0 1 * s, M 0 1), (M 1 0 + M 1 1 * s, M 1 1)) := by
      ext s <;> simp [M, expMat, matToE4, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    have h00 : HasDerivAt (fun s : ℝ => M 0 0 + M 0 1 * s) (M 0 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (M 0 1)).const_add (M 0 0)
    have h10 : HasDerivAt (fun s : ℝ => M 1 0 + M 1 1 * s) (M 1 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (M 1 1)).const_add (M 1 0)
    exact (h00.prodMk (hasDerivAt_const (0 : ℝ) (M 0 1))).prodMk
      (h10.prodMk (hasDerivAt_const (0 : ℝ) (M 1 1)))
  · have heq : (fun s : ℝ => matToE4 ((A * expMat .H s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun s : ℝ => ((M 0 0 * Real.exp s, M 0 1 * Real.exp (-s)),
          (M 1 0 * Real.exp s, M 1 1 * Real.exp (-s))) := by
      ext s <;> simp [M, expMat, matToE4, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    have hexp_pos : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c * Real.exp s) c 0 := by
      intro c
      simpa using (Real.hasDerivAt_exp 0).const_mul c
    have hexp_neg : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c * Real.exp (-s)) (-c) 0 := by
      intro c
      simpa using ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg' (0 : ℝ))).const_mul c
    exact ((hexp_pos (M 0 0)).prodMk (hexp_neg (M 0 1))).prodMk
      ((hexp_pos (M 1 0)).prodMk (hexp_neg (M 1 1)))

private lemma hasDerivAt_matToE4_slK (A : SL(2, ℝ)) :
    HasDerivAt (fun s : ℝ => matToE4 ((A * slK s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      (vecRot (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ))) 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ)
  have heq : (fun s : ℝ => matToE4 ((A * slK s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun s : ℝ =>
        ((M 0 0 * Real.cos s - M 0 1 * Real.sin s, M 0 0 * Real.sin s + M 0 1 * Real.cos s),
         (M 1 0 * Real.cos s - M 1 1 * Real.sin s, M 1 0 * Real.sin s + M 1 1 * Real.cos s)) := by
    ext s <;> simp [M, matToE4, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [heq]
  have h_sub : ∀ p q : ℝ, HasDerivAt (fun s : ℝ => p * Real.cos s - q * Real.sin s) (-q) 0 := by
    intro p q
    exact (((Real.hasDerivAt_cos 0).const_mul p).sub ((Real.hasDerivAt_sin 0).const_mul q)).congr_deriv (by simp)
  have h_add : ∀ p q : ℝ, HasDerivAt (fun s : ℝ => p * Real.sin s + q * Real.cos s) p 0 := by
    intro p q
    exact (((Real.hasDerivAt_sin 0).const_mul p).add ((Real.hasDerivAt_cos 0).const_mul q)).congr_deriv (by simp)
  exact ((h_sub (M 0 0) (M 0 1)).prodMk (h_add (M 0 0) (M 0 1))).prodMk
    ((h_sub (M 1 0) (M 1 1)).prodMk (h_add (M 1 0) (M 1 1)))

private lemma hasDerivAt_sl2_curve {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (θ₀ : ℝ) (A : SL(2, ℝ)) (hA : 0 < chartD θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
    (γ : ℝ → SL(2, ℝ)) (hγ0 : γ 0 = A) (V : E4)
    (hγ' : HasDerivAt (fun s : ℝ => matToE4 ((γ s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) V 0) :
    HasDerivAt (fun s : ℝ => f (projX (toG (γ s))))
      ((fderiv ℝ ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ))) V) 0 := by
  let q₀ : E4 := matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)
  have hg_smooth : ContDiffAt ℝ ∞ ((iwasawaPullback f) ∘ (localChart θ₀)) q₀ :=
    contDiffAt_pullback_comp_localChart hf θ₀ hA
  have hg_diff : DifferentiableAt ℝ ((iwasawaPullback f) ∘ (localChart θ₀)) q₀ :=
    (contDiffAt_infty.1 hg_smooth 1).differentiableAt_one
  have h_comp : HasDerivAt
      (fun s : ℝ => ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 ((γ s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)))
      ((fderiv ℝ ((iwasawaPullback f) ∘ (localChart θ₀)) q₀) V) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg_diff.hasFDerivAt hγ' (by simp [q₀, hγ0])
  have h_open : IsOpen {q : E4 | 0 < chartD θ₀ q} := by
    unfold chartD
    exact isOpen_lt continuous_const
      (((continuous_fst.comp continuous_snd).neg.mul continuous_const).add
        ((continuous_snd.comp continuous_snd).mul continuous_const))
  have h_ev_mem : {s : ℝ | matToE4 ((γ s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈
      {q : E4 | 0 < chartD θ₀ q}} ∈ nhds (0 : ℝ) :=
    hγ'.continuousAt.preimage_mem_nhds (h_open.mem_nhds (by simpa [q₀, hγ0] using hA))
  have h_ev_eq : (fun s : ℝ => f (projX (toG (γ s)))) =ᶠ[nhds (0 : ℝ)]
      (fun s : ℝ => ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 ((γ s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))) := by
    filter_upwards [h_ev_mem] with s hs
    exact (iwasawaPullback_localChart_eq f θ₀ (γ s) hs).symm
  exact h_comp.congr_of_eventuallyEq h_ev_eq

private lemma hasDerivAt_expDirG_chart {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (θ₀ : ℝ) (A : SL(2, ℝ)) (hA : 0 < chartD θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
    (Z : ChevalleyDir) :
    HasDerivAt (fun s : ℝ => f (rightMulX (projX (toG A)) (expDirG Z s)))
      ((fderiv ℝ ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
        (vecDir Z (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))) 0 := by
  have h := hasDerivAt_sl2_curve hf θ₀ A hA (fun s => A * expMat Z s)
    (by rw [expMat_zero, mul_one])
    (vecDir Z (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
    (hasDerivAt_matToE4_expMat A Z)
  have heq : (fun s : ℝ => f (rightMulX (projX (toG A)) (expDirG Z s))) =
      fun s : ℝ => f (projX (toG (A * expMat Z s))) := by
    ext s
    rw [← toG_expMat, rightMulX_projX_toG]
  rw [heq]
  exact h

private lemma derivLeft_eq_fderiv_localChart {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (θ₀ : ℝ) (A : SL(2, ℝ)) (hA : 0 < chartD θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
    (Z : ChevalleyDir) :
    derivLeft Z f (projX (toG A)) =
      (fderiv ℝ ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
        (vecDir Z (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ))) :=
  (hasDerivAt_expDirG_chart hf θ₀ A hA Z).deriv

private lemma hasDerivAt_rotKG_zero {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) (x : PhaseSpaceX) :
    HasDerivAt (fun θ : ℝ => f (rightMulX x (rotKG θ)))
      (derivLeft .E f x - derivLeft .EMinus f x) 0 := by
  rcases exists_sl2_rep x with ⟨A, rfl⟩
  rcases exists_chartD_pos A with ⟨θ₀, hA⟩
  have hK := hasDerivAt_sl2_curve hf θ₀ A hA (fun s => A * slK s)
    (by rw [slK_zero, mul_one])
    (vecRot (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
    (hasDerivAt_matToE4_slK A)
  have hK' : HasDerivAt (fun θ : ℝ => f (rightMulX (projX (toG A)) (rotKG θ)))
      ((fderiv ℝ ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
        (vecRot (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))) 0 := by
    have heq : (fun θ : ℝ => f (rightMulX (projX (toG A)) (rotKG θ))) =
        fun s : ℝ => f (projX (toG (A * slK s))) := by
      ext s
      rw [rotKG, rightMulX_projX_toG]
    rw [heq]
    exact hK
  rw [derivLeft_eq_fderiv_localChart hf θ₀ A hA .E,
    derivLeft_eq_fderiv_localChart hf θ₀ A hA .EMinus,
    ← ContinuousLinearMap.map_sub, vecDir_sub_eq_vecRot]
  exact hK'

/-- On every smooth function `f : X → ℂ`, the right-`K` infinitesimal rotation derivative equals
    `derivLeft .E f x - derivLeft .EMinus f x` (since `d/dθ|_{θ=0} k(θ) = E - E_-`). -/
theorem derivLeft_sub_eq_rot_deriv (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f) (x : PhaseSpaceX) :
    derivLeft .E f x - derivLeft .EMinus f x =
      deriv (fun θ : ℝ => f (rightMulX x (rotKG θ))) 0 :=
  (hasDerivAt_rotKG_zero hf x).deriv.symm

private lemma hasDerivAt_rotKG {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x : PhaseSpaceX) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (rightMulX x (rotKG t)))
      (derivLeft .E f (rightMulX x (rotKG θ)) - derivLeft .EMinus f (rightMulX x (rotKG θ))) θ := by
  have h0 : HasDerivAt (fun s : ℝ => f (rightMulX (rightMulX x (rotKG θ)) (rotKG s)))
      (derivLeft .E f (rightMulX x (rotKG θ)) -
        derivLeft .EMinus f (rightMulX x (rotKG θ))) (θ - θ) := by
    simpa only [sub_self] using hasDerivAt_rotKG_zero hf (rightMulX x (rotKG θ))
  have h1 := h0.comp_sub_const θ θ
  convert h1 using 1
  ext t
  rw [rightMulX_mul, ← rotKG_add, add_sub_cancel]

private lemma differentiableAt_expDirG {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (Z : ChevalleyDir) (x : PhaseSpaceX) :
    DifferentiableAt ℝ (fun s : ℝ => f (rightMulX x (expDirG Z s))) 0 := by
  rcases exists_sl2_rep x with ⟨A, rfl⟩
  rcases exists_chartD_pos A with ⟨θ₀, hA⟩
  exact (hasDerivAt_expDirG_chart hf θ₀ A hA Z).differentiableAt

private lemma isSmoothOnX_derivLeft (Z : ChevalleyDir) {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    IsSmoothOnX (derivLeft Z f) := by
  intro p₀ hp₀
  have hp₀_pos : 0 < p₀.2.1 := hp₀
  let iwasawaE4 : ℝ × ℝ × ℝ → E4 := fun p =>
    let u := p.1
    let v := p.2.1
    let θ := p.2.2
    let sv := Real.sqrt v
    ((sv * Real.cos θ - u * sv⁻¹ * Real.sin θ,
      sv * Real.sin θ + u * sv⁻¹ * Real.cos θ),
     (-(sv⁻¹ * Real.sin θ),
      sv⁻¹ * Real.cos θ))
  have h_mat_eq : ∀ (p : ℝ × ℝ × ℝ) (hp : 0 < p.2.1),
      matToE4 ((slN p.1 * slA p.2.1 hp * slK p.2.2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        iwasawaE4 p := by
    intro p hp
    ext <;> simp [matToE4, iwasawaE4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hα : ContDiffAt ℝ ∞ iwasawaE4 p₀ := by
    have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) p₀ := contDiffAt_fst
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) p₀ :=
      contDiffAt_fst.comp p₀ contDiffAt_snd
    have hθ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) p₀ :=
      contDiffAt_snd.comp p₀ contDiffAt_snd
    have hsv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sqrt p.2.1) p₀ :=
      (Real.contDiffAt_sqrt hp₀_pos.ne').comp p₀ hv
    have hsv_inv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Real.sqrt p.2.1)⁻¹) p₀ :=
      hsv.inv (Real.sqrt_pos.mpr hp₀_pos).ne'
    have hcos : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos p.2.2) p₀ :=
      Real.contDiff_cos.contDiffAt.comp p₀ hθ
    have hsin : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin p.2.2) p₀ :=
      Real.contDiff_sin.contDiffAt.comp p₀ hθ
    have h00 := (hsv.mul hcos).sub ((hu.mul hsv_inv).mul hsin)
    have h01 := (hsv.mul hsin).add ((hu.mul hsv_inv).mul hcos)
    have h10 := (hsv_inv.mul hsin).neg
    have h11 := hsv_inv.mul hcos
    exact (h00.prodMk h01).prodMk (h10.prodMk h11)
  let A₀ : SL(2, ℝ) := slN p₀.1 * slA p₀.2.1 hp₀_pos * slK p₀.2.2
  rcases exists_chartD_pos A₀ with ⟨θ₀, hA₀⟩
  have hA₀' : 0 < chartD θ₀ (iwasawaE4 p₀) := by rwa [← h_mat_eq p₀ hp₀_pos]
  let g : E4 → ℂ := (iwasawaPullback f) ∘ (localChart θ₀)
  have hg : ContDiffAt ℝ ∞ g (iwasawaE4 p₀) :=
    contDiffAt_pullback_comp_localChart hf θ₀ hA₀'
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) (iwasawaE4 p₀) :=
    hg.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl)
  have hfderiv_comp : ContDiffAt ℝ ∞ (fun p => fderiv ℝ g (iwasawaE4 p)) p₀ :=
    hg'.comp p₀ hα
  have hvec_comp : ContDiffAt ℝ ∞ (fun p => vecDir Z (iwasawaE4 p)) p₀ :=
    (contDiff_vecDir Z).contDiffAt.comp p₀ hα
  have h_rhs : ContDiffAt ℝ ∞
      (fun p => (fderiv ℝ g (iwasawaE4 p)) (vecDir Z (iwasawaE4 p))) p₀ :=
    hfderiv_comp.clm_apply hvec_comp
  have h_open1 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h_open2 : IsOpen {q : E4 | 0 < chartD θ₀ q} := by
    unfold chartD
    exact isOpen_lt continuous_const
      (((continuous_fst.comp continuous_snd).neg.mul continuous_const).add
        ((continuous_snd.comp continuous_snd).mul continuous_const))
  have hα_cont : ContinuousAt iwasawaE4 p₀ := hα.continuousAt
  have h_ev1 : {p : ℝ × ℝ × ℝ | 0 < p.2.1} ∈ nhds p₀ := h_open1.mem_nhds hp₀_pos
  have h_ev2 : {p : ℝ × ℝ × ℝ | iwasawaE4 p ∈ {q : E4 | 0 < chartD θ₀ q}} ∈ nhds p₀ :=
    hα_cont.preimage_mem_nhds (h_open2.mem_nhds hA₀')
  have h_ev_eq : iwasawaPullback (derivLeft Z f) =ᶠ[nhds p₀]
      fun p => (fderiv ℝ g (iwasawaE4 p)) (vecDir Z (iwasawaE4 p)) := by
    filter_upwards [h_ev1, h_ev2] with p hp1 hp2
    have hp1' : 0 < p.2.1 := hp1
    unfold iwasawaPullback
    rw [dif_pos hp1']
    let Ap : SL(2, ℝ) := slN p.1 * slA p.2.1 hp1' * slK p.2.2
    have hAp_D : 0 < chartD θ₀ (matToE4 (Ap : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [h_mat_eq p hp1']
      exact hp2
    have h_eq := derivLeft_eq_fderiv_localChart hf θ₀ Ap hAp_D Z
    change derivLeft Z f (projX (toG Ap)) = (fderiv ℝ g (iwasawaE4 p)) (vecDir Z (iwasawaE4 p))
    rw [h_eq]
    dsimp only [Ap, g]
    rw [h_mat_eq p hp1']
  exact (h_rhs.congr_of_eventuallyEq h_ev_eq).contDiffWithinAt

private lemma isSmoothOnX_sub {f₁ f₂ : PhaseSpaceX → ℂ}
    (hf₁ : IsSmoothOnX f₁) (hf₂ : IsSmoothOnX f₂) :
    IsSmoothOnX (fun x => f₁ x - f₂ x) := by
  have heq : iwasawaPullback (fun x => f₁ x - f₂ x) =
      fun p => iwasawaPullback f₁ p - iwasawaPullback f₂ p := by
    ext p
    unfold iwasawaPullback
    split_ifs <;> simp
  unfold IsSmoothOnX
  rw [heq]
  exact hf₁.sub hf₂

private lemma isSmoothOnX_mul {f₁ f₂ : PhaseSpaceX → ℂ}
    (hf₁ : IsSmoothOnX f₁) (hf₂ : IsSmoothOnX f₂) :
    IsSmoothOnX (fun x => f₁ x * f₂ x) := by
  have heq : iwasawaPullback (fun x => f₁ x * f₂ x) =
      fun p => iwasawaPullback f₁ p * iwasawaPullback f₂ p := by
    ext p
    unfold iwasawaPullback
    split_ifs <;> simp
  unfold IsSmoothOnX
  rw [heq]
  exact hf₁.mul hf₂

private lemma isSmoothOnX_star {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    IsSmoothOnX (fun x => star (f x)) := by
  have heq : iwasawaPullback (fun x => star (f x)) =
      (Complex.conjCLE : ℂ → ℂ) ∘ iwasawaPullback f := by
    ext p
    by_cases hp : 0 < p.2.1 <;> simp [iwasawaPullback, hp, Complex.star_def]
  unfold IsSmoothOnX
  rw [heq]
  exact Complex.conjCLE.contDiff.comp_contDiffOn hf

private lemma derivLeft_add (Z : ChevalleyDir) {f₁ f₂ : PhaseSpaceX → ℂ}
    (hf₁ : IsSmoothOnX f₁) (hf₂ : IsSmoothOnX f₂) (x : PhaseSpaceX) :
    derivLeft Z (fun y => f₁ y + f₂ y) x = derivLeft Z f₁ x + derivLeft Z f₂ x :=
  deriv_fun_add (differentiableAt_expDirG hf₁ Z x) (differentiableAt_expDirG hf₂ Z x)

private lemma derivLeft_sub (Z : ChevalleyDir) {f₁ f₂ : PhaseSpaceX → ℂ}
    (hf₁ : IsSmoothOnX f₁) (hf₂ : IsSmoothOnX f₂) (x : PhaseSpaceX) :
    derivLeft Z (fun y => f₁ y - f₂ y) x = derivLeft Z f₁ x - derivLeft Z f₂ x :=
  deriv_fun_sub (differentiableAt_expDirG hf₁ Z x) (differentiableAt_expDirG hf₂ Z x)

private lemma derivLeft_mul (Z : ChevalleyDir) {f₁ f₂ : PhaseSpaceX → ℂ}
    (hf₁ : IsSmoothOnX f₁) (hf₂ : IsSmoothOnX f₂) (x : PhaseSpaceX) :
    derivLeft Z (fun y => f₁ y * f₂ y) x =
      derivLeft Z f₁ x * f₂ x + f₁ x * derivLeft Z f₂ x := by
  have h := deriv_fun_mul (differentiableAt_expDirG hf₁ Z x) (differentiableAt_expDirG hf₂ Z x)
  simpa only [derivLeft, expDirG_zero, rightMulX_one] using h

private lemma derivLeft_star (Z : ChevalleyDir) (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    derivLeft Z (fun y => star (f y)) x = star (derivLeft Z f x) :=
  deriv.star

/-! ### 3. Right-`K` Fourier Mode Weight and Rapid Decay -/

private lemma cexp_neg_two_mul_pi_I (d : ℤ) :
    Complex.exp (-(2 * (d : ℂ) * (Real.pi : ℂ) * Complex.I)) = 1 := by
  have h_eq : -(2 * (d : ℂ) * (Real.pi : ℂ) * Complex.I) =
      ((-d : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h_eq]
  exact Complex.exp_int_mul_two_pi_mul_I (-d)

/-- The `d`-th right-`K` Fourier mode `fourierMode d F` of any continuous `F : X → ℂ` transforms
    with right-`K` weight `2d`. -/
theorem fourierMode_hasWeight (d : ℤ) (F : PhaseSpaceX → ℂ) (hF : Continuous F) :
    HasWeight d (fourierMode d F) := by
  intro x φ
  have _ : ContinuousAt F x := hF.continuousAt
  let g : ℝ → ℂ := fun u =>
    F (rightMulX x (rotKG u)) * Complex.exp (-(2 * (d : ℂ) * (u : ℂ) * Complex.I))
  have hg_per : Function.Periodic g Real.pi := by
    intro u
    dsimp only [g]
    have hexp : Complex.exp (-(2 * (d : ℂ) * ((u + Real.pi : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-(2 * (d : ℂ) * (u : ℂ) * Complex.I)) := by
      have hsplit : -(2 * (d : ℂ) * ((u + Real.pi : ℝ) : ℂ) * Complex.I) =
          -(2 * (d : ℂ) * (u : ℂ) * Complex.I) +
            (-(2 * (d : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, cexp_neg_two_mul_pi_I, mul_one]
    rw [rotKG_add_pi, hexp]
  unfold fourierMode
  have h_integrand : ∀ θ : ℝ,
      F (rightMulX (rightMulX x (rotKG φ)) (rotKG θ)) *
          Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp (2 * (d : ℂ) * (φ : ℂ) * Complex.I) * g (φ + θ) := by
    intro θ
    dsimp only [g]
    rw [rightMulX_mul, ← rotKG_add]
    have hexp : -(2 * (d : ℂ) * (θ : ℂ) * Complex.I) =
        (2 * (d : ℂ) * (φ : ℂ) * Complex.I) +
          (-(2 * (d : ℂ) * ((φ + θ : ℝ) : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    ring
  simp_rw [h_integrand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left, add_zero]
  rw [hg_per.intervalIntegral_add_eq φ 0, zero_add]
  ring

private noncomputable def rotOp (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) : ℂ :=
  derivLeft .E f x - derivLeft .EMinus f x

private lemma isSmoothOnX_rotOp_iterate (m : ℕ) {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    IsSmoothOnX (rotOp^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isSmoothOnX_sub (isSmoothOnX_derivLeft .E ih) (isSmoothOnX_derivLeft .EMinus ih)

private lemma iterDerivLeft_sub (w : List ChevalleyDir) {f₁ f₂ : PhaseSpaceX → ℂ}
    (hf₁ : IsSmoothOnX f₁) (hf₂ : IsSmoothOnX f₂) :
    iterDerivLeft w (fun y => f₁ y - f₂ y) =
      fun y => iterDerivLeft w f₁ y - iterDerivLeft w f₂ y := by
  have h_smooth : ∀ (u : List ChevalleyDir) {g : PhaseSpaceX → ℂ},
      IsSmoothOnX g → IsSmoothOnX (iterDerivLeft u g) := by
    intro u
    induction u with
    | nil => intro g hg; exact hg
    | cons z rest ih => intro g hg; exact isSmoothOnX_derivLeft z (ih hg)
  induction w with
  | nil => rfl
  | cons z rest ih =>
    ext x
    simp only [iterDerivLeft]
    rw [ih]
    exact derivLeft_sub z (h_smooth rest hf₁) (h_smooth rest hf₂) x

private lemma iterDerivLeft_append_singleton (w : List ChevalleyDir) (Z : ChevalleyDir)
    (f : PhaseSpaceX → ℂ) :
    iterDerivLeft (w ++ [Z]) f = iterDerivLeft w (derivLeft Z f) := by
  induction w with
  | nil => rfl
  | cons z rest ih =>
    ext x
    simp only [List.cons_append, iterDerivLeft, ih]

private lemma norm_iterDerivLeft_rotOp_iterate {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (m : ℕ) :
    ∀ (w : List ChevalleyDir) (y : PhaseSpaceX),
      ‖iterDerivLeft w (rotOp^[m] F.toFun) y‖ ≤ (2 : ℝ) ^ m * normC K₀ (w.length + m) F := by
  induction m with
  | zero =>
    intro w y
    simpa only [Function.iterate_zero_apply, pow_zero, one_mul, Nat.add_zero] using
      norm_iterDerivLeft_le_normC F (le_refl w.length) y
  | succ m ih =>
    intro w y
    rw [Function.iterate_succ_apply']
    let g := rotOp^[m] F.toFun
    have hg : IsSmoothOnX g := isSmoothOnX_rotOp_iterate m F.smooth
    have h_sub := congrFun (iterDerivLeft_sub w
      (isSmoothOnX_derivLeft .E hg) (isSmoothOnX_derivLeft .EMinus hg)) y
    change ‖iterDerivLeft w (fun z => derivLeft .E g z - derivLeft .EMinus g z) y‖ ≤ _
    rw [h_sub, ← iterDerivLeft_append_singleton w .E g,
      ← iterDerivLeft_append_singleton w .EMinus g]
    have hlenE : (w ++ [ChevalleyDir.E]).length + m = w.length + (m + 1) := by
      simp [Nat.add_assoc, Nat.add_comm 1 m]
    have hlenM : (w ++ [ChevalleyDir.EMinus]).length + m = w.length + (m + 1) := by
      simp [Nat.add_assoc, Nat.add_comm 1 m]
    have hE : ‖iterDerivLeft (w ++ [.E]) g y‖ ≤ (2 : ℝ) ^ m * normC K₀ (w.length + (m + 1)) F := by
      dsimp only [g]
      rw [← hlenE]
      exact ih (w ++ [ChevalleyDir.E]) y
    have hM : ‖iterDerivLeft (w ++ [.EMinus]) g y‖ ≤
        (2 : ℝ) ^ m * normC K₀ (w.length + (m + 1)) F := by
      dsimp only [g]
      rw [← hlenM]
      exact ih (w ++ [ChevalleyDir.EMinus]) y
    calc ‖iterDerivLeft (w ++ [.E]) g y - iterDerivLeft (w ++ [.EMinus]) g y‖
        ≤ ‖iterDerivLeft (w ++ [.E]) g y‖ + ‖iterDerivLeft (w ++ [.EMinus]) g y‖ :=
          norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ m * normC K₀ (w.length + (m + 1)) F +
            (2 : ℝ) ^ m * normC K₀ (w.length + (m + 1)) F := add_le_add hE hM
      _ = (2 : ℝ) ^ (m + 1) * normC K₀ (w.length + (m + 1)) F := by ring

private lemma norm_fourierMode_le_of_bdd (d : ℤ) (g : PhaseSpaceX → ℂ) (M : ℝ)
    (hbdd : ∀ y : PhaseSpaceX, ‖g y‖ ≤ M) (x : PhaseSpaceX) :
    ‖fourierMode d g x‖ ≤ M := by
  unfold fourierMode
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have h_ivl : ‖∫ θ in (0 : ℝ)..Real.pi, g (rightMulX x (rotKG θ)) *
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖ ≤ M * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul]
    have hexp : -(2 * (d : ℂ) * (θ : ℂ) * Complex.I) =
        ((-(2 * (d : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hbdd _
  have hpi_abs : |Real.pi - 0| = Real.pi := by
    rw [sub_zero, abs_of_pos Real.pi_pos]
  rw [hpi_abs] at h_ivl
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, g (rightMulX x (rotKG θ)) *
        Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖
      ≤ (1 / Real.pi) * (M * Real.pi) :=
        mul_le_mul_of_nonneg_left h_ivl (by positivity)
    _ = M := by field_simp [hpi_ne]

private lemma fourierMode_rotOp {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    {d : ℤ} (hd : d ≠ 0) (x : PhaseSpaceX) :
    (2 * (d : ℂ) * Complex.I) * fourierMode d f x = fourierMode d (rotOp f) x := by
  let u : ℝ → ℂ := fun θ => f (rightMulX x (rotKG θ))
  let u' : ℝ → ℂ := fun θ => rotOp f (rightMulX x (rotKG θ))
  have hu_deriv : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := fun θ => hasDerivAt_rotKG hf x θ
  have hf_rot : IsSmoothOnX (rotOp f) :=
    isSmoothOnX_sub (isSmoothOnX_derivLeft .E hf) (isSmoothOnX_derivLeft .EMinus hf)
  have hu'_cont : Continuous u' :=
    continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_rotKG hf_rot x θ).continuousAt
  have hu'_int : IntervalIntegrable u' volume 0 Real.pi := hu'_cont.intervalIntegrable 0 Real.pi
  let α : ℂ := -(2 * (d : ℂ) * Complex.I)
  have hα : α ≠ 0 := by
    dsimp only [α]
    refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
    exact Int.cast_ne_zero.mpr hd
  let v : ℝ → ℂ := fun θ => Complex.exp (α * (θ : ℂ)) / α
  let v' : ℝ → ℂ := fun θ => Complex.exp (α * (θ : ℂ))
  have hv_deriv : ∀ θ : ℝ, HasDerivAt v (v' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => α * (t : ℂ)) (α * ((1 : ℝ) : ℂ)) θ :=
      ((hasDerivAt_id' θ).ofReal_comp).const_mul α
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (θ : ℂ)) * (α * ((1 : ℝ) : ℂ))) θ :=
      (Complex.hasDerivAt_exp (α * (θ : ℂ))).comp θ h1
    have h3 : HasDerivAt v ((Complex.exp (α * (θ : ℂ)) * (α * ((1 : ℝ) : ℂ))) / α) θ :=
      h2.div_const α
    convert h3 using 1
    simp only [v', Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hα]
  have hv'_cont : Continuous v' :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hv'_int : IntervalIntegrable v' volume 0 Real.pi := hv'_cont.intervalIntegrable 0 Real.pi
  have hu_per : u Real.pi = u 0 := by
    dsimp only [u]
    have hpi : rotKG Real.pi = rotKG 0 := by
      simpa only [zero_add] using rotKG_add_pi 0
    rw [hpi]
  have hv_per : v Real.pi = v 0 := by
    dsimp only [v, α]
    have h1 : -(2 * (d : ℂ) * Complex.I) * (Real.pi : ℂ) =
        -(2 * (d : ℂ) * (Real.pi : ℂ) * Complex.I) := by ring
    have h0 : -(2 * (d : ℂ) * Complex.I) * ((0 : ℝ) : ℂ) = 0 := by simp
    rw [h1, h0, cexp_neg_two_mul_pi_I, Complex.exp_zero]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := Real.pi)
    (fun θ _ => hu_deriv θ) (fun θ _ => hv_deriv θ) hu'_int hv'_int
  rw [hu_per, hv_per, sub_self, zero_sub] at hibp
  have h_arg : ∀ θ : ℝ, -(2 * (d : ℂ) * (θ : ℂ) * Complex.I) = α * (θ : ℂ) := by
    intro θ; dsimp only [α]; ring
  have h_rhs_pull : (∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ) =
      α⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, u' θ * v' θ := by
    have h_eq : (fun θ : ℝ => u' θ * v θ) = fun θ : ℝ => α⁻¹ * (u' θ * v' θ) := by
      ext θ; dsimp only [v, v']; ring
    rw [h_eq, intervalIntegral.integral_const_mul]
  unfold fourierMode
  simp_rw [h_arg]
  change (2 * (d : ℂ) * Complex.I) * (((1 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ) =
    ((1 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, u' θ * v' θ
  rw [hibp, h_rhs_pull]
  have hcancel : (2 * (d : ℂ) * Complex.I) * (-α⁻¹) = 1 := by
    have hneg : (2 * (d : ℂ) * Complex.I) = -α := by dsimp only [α]; ring
    rw [hneg, neg_mul_neg, mul_inv_cancel₀ hα]
  linear_combination ((1 / Real.pi : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, u' θ * v' θ) * hcancel

private lemma fourierMode_rotOp_iterate (m : ℕ) {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    {d : ℤ} (hd : d ≠ 0) (x : PhaseSpaceX) :
    (2 * (d : ℂ) * Complex.I) ^ m * fourierMode d f x = fourierMode d (rotOp^[m] f) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ih]
    exact fourierMode_rotOp (isSmoothOnX_rotOp_iterate m hf) hd x

/-- Repeated integration by parts in `θ` yields `(1 + |d|)^{-m}` decay of `fourierMode d F.toFun`
    controlled by `normC K₀ m F`. -/
theorem fourierMode_norm_decay (K₀ : Set PhaseSpaceX) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SmoothCompactObs K₀) (d : ℤ) (x : PhaseSpaceX),
      ‖fourierMode d F.toFun x‖ ≤ C * (1 + |(d : ℝ)|) ^ (-(m : ℤ)) * normC K₀ m F := by
  refine ⟨(2 : ℝ) ^ m, by positivity, ?_⟩
  intro F d x
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
    have h0 : ‖fourierMode 0 F.toFun x‖ ≤ normC K₀ 0 F :=
      norm_fourierMode_le_of_bdd 0 F.toFun (normC K₀ 0 F)
        (fun y => by simpa [iterDerivLeft] using norm_iterDerivLeft_le_normC F (w := []) le_rfl y) x
    have h1 : normC K₀ 0 F ≤ normC K₀ m F := normC_mono (Nat.zero_le m) F
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h3 : normC K₀ m F ≤ (2 : ℝ) ^ m * normC K₀ m F := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (normC_nonneg m F)
    exact (h0.trans h1).trans h3
  · have h_id := fourierMode_rotOp_iterate m F.smooth hd x
    have h_bdd_rot : ‖fourierMode d (rotOp^[m] F.toFun) x‖ ≤ (2 : ℝ) ^ m * normC K₀ m F := by
      refine norm_fourierMode_le_of_bdd d (rotOp^[m] F.toFun) ((2 : ℝ) ^ m * normC K₀ m F)
        (fun y => ?_) x
      simpa only [iterDerivLeft, List.length_nil, Nat.zero_add] using
        norm_iterDerivLeft_rotOp_iterate F m [] y
    have hnorm_fac : ‖(2 : ℂ) * (d : ℂ) * Complex.I‖ = 2 * |(d : ℝ)| := by
      have hcast : (2 : ℂ) * (d : ℂ) = ((2 * (d : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_lhs : (2 * |(d : ℝ)|) ^ m * ‖fourierMode d F.toFun x‖ ≤
        (2 : ℝ) ^ m * normC K₀ m F := by
      have h_eq := congrArg norm h_id
      rw [norm_mul, norm_pow, hnorm_fac] at h_eq
      linarith [h_eq, h_bdd_rot]
    have h_div2 : |(d : ℝ)| ^ m * ‖fourierMode d F.toFun x‖ ≤ normC K₀ m F := by
      rw [mul_pow, mul_assoc] at h_lhs
      exact le_of_mul_le_mul_left h_lhs (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
    have hd_one : (1 : ℝ) ≤ |(d : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |d| := by
        rcases lt_or_gt_of_ne hd with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|d| : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa only [Int.cast_one, Int.cast_abs] using h2
    have h_pow_cmp : (1 + |(d : ℝ)|) ^ m ≤ (2 : ℝ) ^ m * |(d : ℝ)| ^ m := by
      calc (1 + |(d : ℝ)|) ^ m
          ≤ (2 * |(d : ℝ)|) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [hd_one]) m
        _ = (2 : ℝ) ^ m * |(d : ℝ)| ^ m := mul_pow _ _ _
    have h_prod : (1 + |(d : ℝ)|) ^ m * ‖fourierMode d F.toFun x‖ ≤
        (2 : ℝ) ^ m * normC K₀ m F := by
      calc (1 + |(d : ℝ)|) ^ m * ‖fourierMode d F.toFun x‖
          ≤ ((2 : ℝ) ^ m * |(d : ℝ)| ^ m) * ‖fourierMode d F.toFun x‖ :=
            mul_le_mul_of_nonneg_right h_pow_cmp (norm_nonneg _)
        _ = (2 : ℝ) ^ m * (|(d : ℝ)| ^ m * ‖fourierMode d F.toFun x‖) := by ring
        _ ≤ (2 : ℝ) ^ m * normC K₀ m F :=
            mul_le_mul_of_nonneg_left h_div2 (by positivity)
    have hzpow : (1 + |(d : ℝ)|) ^ (-(m : ℤ)) = ((1 + |(d : ℝ)|) ^ m)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hzpow]
    have h_pos_base : 0 < (1 + |(d : ℝ)|) ^ m := by positivity
    rw [show (2 : ℝ) ^ m * ((1 + |(d : ℝ)|) ^ m)⁻¹ * normC K₀ m F =
      ((2 : ℝ) ^ m * normC K₀ m F) / (1 + |(d : ℝ)|) ^ m by ring]
    exact (le_div_iff₀' h_pos_base).mpr h_prod

/-! ### 4. Pointwise Casimir Leibniz Rule on Weighted Smooth Products -/

private lemma rotOp_of_hasWeight {q : ℤ} {f : PhaseSpaceX → ℂ}
    (hf : IsSmoothOnX f) (hw : HasWeight q f) (x : PhaseSpaceX) :
    derivLeft .E f x - derivLeft .EMinus f x = 2 * (q : ℂ) * Complex.I * f x := by
  rw [derivLeft_sub_eq_rot_deriv f hf x]
  have heq : (fun θ : ℝ => f (rightMulX x (rotKG θ))) =
      fun θ : ℝ => Complex.exp ((2 * (q : ℂ) * Complex.I) * (θ : ℂ)) * f x := by
    ext θ
    rw [hw x θ]
    congr 2
    ring
  rw [heq]
  let α : ℂ := 2 * (q : ℂ) * Complex.I
  have h1 : HasDerivAt (fun θ : ℝ => α * (θ : ℂ)) (α * ((1 : ℝ) : ℂ)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul α
  have h2 : HasDerivAt (fun θ : ℝ => Complex.exp (α * (θ : ℂ)))
      (Complex.exp (α * ((0 : ℝ) : ℂ)) * (α * ((1 : ℝ) : ℂ))) 0 :=
    (Complex.hasDerivAt_exp (α * ((0 : ℝ) : ℂ))).comp (0 : ℝ) h1
  have h3 := h2.mul_const (f x)
  rw [h3.deriv]
  simp [α]

private lemma derivLeft_derivLeft_mul (Z₁ Z₂ : ChevalleyDir) {f g : PhaseSpaceX → ℂ}
    (hf : IsSmoothOnX f) (hg : IsSmoothOnX g) (x : PhaseSpaceX) :
    derivLeft Z₁ (derivLeft Z₂ (fun y => f y * g y)) x =
      derivLeft Z₁ (derivLeft Z₂ f) x * g x +
        derivLeft Z₂ f x * derivLeft Z₁ g x +
        derivLeft Z₁ f x * derivLeft Z₂ g x +
        f x * derivLeft Z₁ (derivLeft Z₂ g) x := by
  have h1 : derivLeft Z₂ (fun y => f y * g y) =
      fun y => derivLeft Z₂ f y * g y + f y * derivLeft Z₂ g y := by
    ext y
    exact derivLeft_mul Z₂ hf hg y
  rw [h1]
  have hdf : IsSmoothOnX (derivLeft Z₂ f) := isSmoothOnX_derivLeft Z₂ hf
  have hdg : IsSmoothOnX (derivLeft Z₂ g) := isSmoothOnX_derivLeft Z₂ hg
  rw [derivLeft_add Z₁ (isSmoothOnX_mul hdf hg) (isSmoothOnX_mul hf hdg) x,
    derivLeft_mul Z₁ hdf hg x, derivLeft_mul Z₁ hf hdg x]
  ring

private lemma casimirOmega_star (h : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    casimirOmega (fun y => star (h y)) x = star (casimirOmega h x) := by
  have hHH : derivLeft .H (derivLeft .H (fun y => star (h y))) x =
      star (derivLeft .H (derivLeft .H h) x) := by
    have h1 : derivLeft .H (fun y => star (h y)) = fun y => star (derivLeft .H h y) :=
      funext (derivLeft_star .H h)
    rw [h1, derivLeft_star]
  have hEF : derivLeft .E (derivLeft .EMinus (fun y => star (h y))) x =
      star (derivLeft .E (derivLeft .EMinus h) x) := by
    have h1 : derivLeft .EMinus (fun y => star (h y)) = fun y => star (derivLeft .EMinus h y) :=
      funext (derivLeft_star .EMinus h)
    rw [h1, derivLeft_star]
  have hFE : derivLeft .EMinus (derivLeft .E (fun y => star (h y))) x =
      star (derivLeft .EMinus (derivLeft .E h) x) := by
    have h1 : derivLeft .E (fun y => star (h y)) = fun y => star (derivLeft .E h y) :=
      funext (derivLeft_star .E h)
    rw [h1, derivLeft_star]
  unfold casimirOmega
  rw [hHH, hEF, hFE]
  simp only [Complex.star_def, map_sub, map_neg, map_add, map_mul, Complex.conj_ofReal]

private lemma casimirOmega_mul_star_weighted {q₁ q₂ : ℤ} {f h : PhaseSpaceX → ℂ}
    (hf : IsSmoothOnX f) (hh : IsSmoothOnX h)
    (hwf : HasWeight q₁ f) (hwh : HasWeight q₂ h) (x : PhaseSpaceX) :
    casimirOmega (fun y => f y * star (h y)) x =
      casimirOmega f x * star (h x) + f x * star (casimirOmega h x) +
        2 * (q₁ : ℂ) * (q₂ : ℂ) * (f x * star (h x)) -
        maassR f x * star (maassR h x) - maassD f x * star (maassD h x) := by
  let g : PhaseSpaceX → ℂ := fun y => star (h y)
  have hg : IsSmoothOnX g := isSmoothOnX_star hh
  have hHH := derivLeft_derivLeft_mul .H .H hf hg x
  have hEF := derivLeft_derivLeft_mul .E .EMinus hf hg x
  have hFE := derivLeft_derivLeft_mul .EMinus .E hf hg x
  have h_leib : casimirOmega (fun y => f y * g y) x =
      casimirOmega f x * g x + f x * casimirOmega g x -
        ((1 / 2 : ℝ) : ℂ) * derivLeft .H f x * derivLeft .H g x -
        derivLeft .E f x * derivLeft .EMinus g x -
        derivLeft .EMinus f x * derivLeft .E g x := by
    unfold casimirOmega
    rw [hHH, hEF, hFE]
    push_cast
    ring
  change casimirOmega (fun y => f y * g y) x = _
  rw [h_leib]
  have hCg : casimirOmega g x = star (casimirOmega h x) := casimirOmega_star h x
  have hHg : derivLeft .H g x = star (derivLeft .H h x) := derivLeft_star .H h x
  have hEg : derivLeft .E g x = star (derivLeft .E h x) := derivLeft_star .E h x
  have hFg : derivLeft .EMinus g x = star (derivLeft .EMinus h x) := derivLeft_star .EMinus h x
  have hWf : derivLeft .E f x - derivLeft .EMinus f x = 2 * (q₁ : ℂ) * Complex.I * f x :=
    rotOp_of_hasWeight hf hwf x
  have hWh : derivLeft .E h x - derivLeft .EMinus h x = 2 * (q₂ : ℂ) * Complex.I * h x :=
    rotOp_of_hasWeight hh hwh x
  have hEf : derivLeft .E f x = derivLeft .EMinus f x + 2 * (q₁ : ℂ) * Complex.I * f x := by
    linear_combination hWf
  have hEh : derivLeft .E h x = derivLeft .EMinus h x + 2 * (q₂ : ℂ) * Complex.I * h x := by
    linear_combination hWh
  have h_rd : ∀ (H₁ A₁ H₂ A₂ : ℂ),
      (((1 / 2 : ℝ) : ℂ) * (H₁ + Complex.I * A₁)) *
          (((1 / 2 : ℝ) : ℂ) * (H₂ - Complex.I * A₂)) +
        (((1 / 2 : ℝ) : ℂ) * (H₁ - Complex.I * A₁)) *
          (((1 / 2 : ℝ) : ℂ) * (H₂ + Complex.I * A₂)) =
      ((1 / 2 : ℝ) : ℂ) * H₁ * H₂ + ((1 / 2 : ℝ) : ℂ) * A₁ * A₂ := by
    intro H₁ A₁ H₂ A₂
    push_cast
    linear_combination (-(1 / 2 : ℂ) * A₁ * A₂) * Complex.I_sq
  have h_aa : ∀ (F₁ W₁ F₂ W₂ : ℂ),
      ((1 / 2 : ℝ) : ℂ) * ((F₁ + 2 * W₁ * Complex.I) + F₁) *
          ((F₂ - 2 * W₂ * Complex.I) + F₂) =
        2 * F₁ * F₂ + 2 * W₁ * Complex.I * F₂ - 2 * F₁ * W₂ * Complex.I + 2 * W₁ * W₂ := by
    intro F₁ W₁ F₂ W₂
    push_cast
    linear_combination (-2 * W₁ * W₂) * Complex.I_sq
  have hR_star : star (maassR h x) =
      ((1 / 2 : ℝ) : ℂ) * (star (derivLeft .H h x) -
        Complex.I * (star (derivLeft .E h x) + star (derivLeft .EMinus h x))) := by
    unfold maassR
    simp only [Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hD_star : star (maassD h x) =
      ((1 / 2 : ℝ) : ℂ) * (star (derivLeft .H h x) +
        Complex.I * (star (derivLeft .E h x) + star (derivLeft .EMinus h x))) := by
    unfold maassD
    simp only [Complex.star_def, map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hRD : maassR f x * star (maassR h x) + maassD f x * star (maassD h x) =
      ((1 / 2 : ℝ) : ℂ) * derivLeft .H f x * star (derivLeft .H h x) +
        ((1 / 2 : ℝ) : ℂ) * (derivLeft .E f x + derivLeft .EMinus f x) *
          (star (derivLeft .E h x) + star (derivLeft .EMinus h x)) := by
    rw [hR_star, hD_star]
    unfold maassR maassD
    exact h_rd _ _ _ _
  have h_star_Eh : star (derivLeft .E h x) =
      star (derivLeft .EMinus h x) - 2 * ((q₂ : ℂ) * star (h x)) * Complex.I := by
    rw [hEh]
    simp only [Complex.star_def, map_add, map_mul, map_ofNat, map_intCast, Complex.conj_I]
    ring
  have h_Ef_form : derivLeft .E f x =
      derivLeft .EMinus f x + 2 * ((q₁ : ℂ) * f x) * Complex.I := by
    rw [hEf]
    ring
  have hAA : ((1 / 2 : ℝ) : ℂ) * (derivLeft .E f x + derivLeft .EMinus f x) *
      (star (derivLeft .E h x) + star (derivLeft .EMinus h x)) =
      2 * derivLeft .EMinus f x * star (derivLeft .EMinus h x) +
        2 * ((q₁ : ℂ) * f x) * Complex.I * star (derivLeft .EMinus h x) -
        2 * derivLeft .EMinus f x * ((q₂ : ℂ) * star (h x)) * Complex.I +
        2 * ((q₁ : ℂ) * f x) * ((q₂ : ℂ) * star (h x)) := by
    rw [h_Ef_form, h_star_Eh]
    exact h_aa _ _ _ _
  have hRD_AA : maassR f x * star (maassR h x) + maassD f x * star (maassD h x) =
      ((1 / 2 : ℝ) : ℂ) * derivLeft .H f x * star (derivLeft .H h x) +
        (2 * derivLeft .EMinus f x * star (derivLeft .EMinus h x) +
          2 * ((q₁ : ℂ) * f x) * Complex.I * star (derivLeft .EMinus h x) -
          2 * derivLeft .EMinus f x * ((q₂ : ℂ) * star (h x)) * Complex.I +
          2 * ((q₁ : ℂ) * f x) * ((q₂ : ℂ) * star (h x))) := by
    rw [hRD, hAA]
  rw [hCg, hHg, hEg, hFg]
  dsimp only [g]
  rw [h_Ef_form, h_star_Eh]
  linear_combination hRD_AA

/-! ### 5. Exact Casimir Three-Term Recurrences for Hecke–Maass and Holomorphic Periods -/

/-- **Lemma 3.1 (Exact Casimir three-term recurrence for Hecke–Maass periods):**
    Proved from the Lie-algebra Casimir Leibniz rule on `ψ_k \bar{ψ_{k+d}}`, the raising/lowering
    identities `psiFun_raise`/`psiFun_lower`, weight `HasWeight`, and `inp.casimir_ibp_maass`. -/
theorem maassPeriod_casimir_rec (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (d : ℤ) (σ : inp.SpecIdx d) :
    SatisfiesMaassCasimirRec φ.t d (inp.specKind d σ).mu
      (RealSpectral.maassPeriod inp φ d σ) := by
  intro k
  let c₀ : ℂ := (((2 : ℝ) * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * maassLambda φ.t : ℝ) : ℂ)
  let g_term : ℤ → PhaseSpaceX → ℂ := fun q x =>
    φ.psiFun q x * star (φ.psiFun (q + d) x) * star (inp.specFun d σ x)
  have h_pt : ∀ x : PhaseSpaceX,
      casimirOmega (fun y => φ.psiFun k y * star (φ.psiFun (k + d) y)) x *
          star (inp.specFun d σ x) =
        (c₀ * g_term k x - (maassB φ.t d k : ℂ) * g_term (k + 1) x) -
          (maassB φ.t d (k - 1) : ℂ) * g_term (k - 1) x := by
    intro x
    have h_om := casimirOmega_mul_star_weighted
      (φ.psiFun_smooth k) (φ.psiFun_smooth (k + d))
      (φ.psiFun_weight k) (φ.psiFun_weight (k + d)) x
    rw [h_om, φ.psiFun_casimir k x, φ.psiFun_casimir (k + d) x,
      φ.psiFun_raise k x, φ.psiFun_raise (k + d) x,
      φ.psiFun_lower k x, φ.psiFun_lower (k + d) x]
    have hk_p1 : k + d + 1 = k + 1 + d := by omega
    have hk_m1 : k + d - 1 = k - 1 + d := by omega
    rw [hk_p1, hk_m1]
    dsimp only [c₀, g_term, maassB]
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  have hint0 : Integrable (fun x => c₀ * g_term k x) liouvilleMeasure :=
    (RealCuspIBP.maass_triple_integrable_proved inp φ d k σ).const_mul c₀
  have hint1 : Integrable (fun x => (maassB φ.t d k : ℂ) * g_term (k + 1) x) liouvilleMeasure :=
    (RealCuspIBP.maass_triple_integrable_proved inp φ d (k + 1) σ).const_mul _
  have hint01 : Integrable
      (fun x => c₀ * g_term k x - (maassB φ.t d k : ℂ) * g_term (k + 1) x)
      liouvilleMeasure := hint0.sub hint1
  have hint2 : Integrable (fun x => (maassB φ.t d (k - 1) : ℂ) * g_term (k - 1) x)
      liouvilleMeasure :=
    (RealCuspIBP.maass_triple_integrable_proved inp φ d (k - 1) σ).const_mul _
  have h_ibp := RealCuspIBP.casimir_ibp_maass_proved inp φ d k σ
  change (∫ x, casimirOmega (fun y => φ.psiFun k y * star (φ.psiFun (k + d) y)) x *
      star (inp.specFun d σ x) ∂liouvilleMeasure) =
    (((inp.specKind d σ).mu : ℝ) : ℂ) * RealSpectral.maassPeriod inp φ d σ k at h_ibp
  simp_rw [h_pt] at h_ibp
  rw [integral_sub hint01 hint2, integral_sub hint0 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul] at h_ibp
  change (c₀ * RealSpectral.maassPeriod inp φ d σ k -
      (maassB φ.t d k : ℂ) * RealSpectral.maassPeriod inp φ d σ (k + 1)) -
      (maassB φ.t d (k - 1) : ℂ) * RealSpectral.maassPeriod inp φ d σ (k - 1) =
    (((inp.specKind d σ).mu : ℝ) : ℂ) * RealSpectral.maassPeriod inp φ d σ k at h_ibp
  have hc_sub : (((2 : ℝ) * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * maassLambda φ.t -
      (inp.specKind d σ).mu : ℝ) : ℂ) = c₀ - (((inp.specKind d σ).mu : ℝ) : ℂ) := by
    dsimp only [c₀]
    push_cast
    ring
  rw [hc_sub]
  linear_combination -h_ibp

/-- **Section 9.1 (Exact Casimir three-term recurrence for holomorphic discrete-series periods):**
    Proved from the Lie-algebra Casimir Leibniz rule on `ψ^+_j \bar{ψ^+_{j+d}}` for `k, k+d > ℓ`
    and `inp.casimir_ibp_holo`. -/
theorem holoPeriod_casimir_rec (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (d : ℤ) (σ : inp.SpecIdx d) :
    SatisfiesHoloCasimirRec f.ℓ d (inp.specKind d σ).mu
      (RealSpectral.holoPeriod inp f d σ) := by
  intro k hk hkd
  let j : ℕ := (k - (f.ℓ : ℤ)).toNat
  have hj_pos : 0 < j := by omega
  have hjd_pos : (0 : ℤ) < (j : ℤ) + d := by omega
  let j' : ℕ := ((j : ℤ) + d).toNat
  have hj'_k : (k + d - (f.ℓ : ℤ)).toNat = j' := by omega
  let m₁ : ℕ := j - 1
  let m₂ : ℕ := j' - 1
  have hm₁_succ : m₁ + 1 = j := by omega
  have hm₂_succ : m₂ + 1 = j' := by omega
  have hlj : (f.ℓ : ℤ) + (j : ℤ) = k := by omega
  have hlj' : (f.ℓ : ℤ) + (j' : ℤ) = k + d := by omega
  have hlm₁ : (f.ℓ : ℤ) + (m₁ : ℤ) = k - 1 := by omega
  have hlm₂ : (f.ℓ : ℤ) + (m₂ : ℤ) = k - 1 + d := by omega
  let g_pair : ℕ → ℕ → PhaseSpaceX → ℂ := fun a b x =>
    f.psiPlusFun a x * star (f.psiPlusFun b x) * star (inp.specFun d σ x)
  have hI_k : RealSpectral.holoPeriod inp f d σ k =
      ∫ x, g_pair j j' x ∂liouvilleMeasure := by
    unfold RealSpectral.holoPeriod
    rw [dif_pos ⟨by omega, by omega⟩, hj'_k]
  have hI_kp1 : RealSpectral.holoPeriod inp f d σ (k + 1) =
      ∫ x, g_pair (j + 1) (j' + 1) x ∂liouvilleMeasure := by
    unfold RealSpectral.holoPeriod
    rw [dif_pos ⟨by omega, by omega⟩]
    have h1 : (k + 1 - (f.ℓ : ℤ)).toNat = j + 1 := by omega
    have h2 : (k + 1 + d - (f.ℓ : ℤ)).toNat = j' + 1 := by omega
    rw [h1, h2]
  have hI_km1 : RealSpectral.holoPeriod inp f d σ (k - 1) =
      ∫ x, g_pair m₁ m₂ x ∂liouvilleMeasure := by
    unfold RealSpectral.holoPeriod
    rw [dif_pos ⟨by omega, by omega⟩]
    have h1 : (k - 1 - (f.ℓ : ℤ)).toNat = m₁ := by omega
    have h2 : (k - 1 + d - (f.ℓ : ℤ)).toNat = m₂ := by omega
    rw [h1, h2]
  let c₀ : ℂ := (((2 : ℝ) * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * holoLambda f.ℓ : ℝ) : ℂ)
  have h_pt : ∀ x : PhaseSpaceX,
      casimirOmega (fun y => f.psiPlusFun j y * star (f.psiPlusFun j' y)) x *
          star (inp.specFun d σ x) =
        (c₀ * g_pair j j' x - (holoB f.ℓ d k : ℂ) * g_pair (j + 1) (j' + 1) x) -
          (holoB f.ℓ d (k - 1) : ℂ) * g_pair m₁ m₂ x := by
    intro x
    have hwf : HasWeight k (f.psiPlusFun j) := by
      simpa only [hlj] using f.psiPlusFun_weight j
    have hwh : HasWeight (k + d) (f.psiPlusFun j') := by
      simpa only [hlj'] using f.psiPlusFun_weight j'
    have h_om := casimirOmega_mul_star_weighted
      (f.psiPlusFun_smooth j) (f.psiPlusFun_smooth j') hwf hwh x
    have hR1 : maassR (f.psiPlusFun j) x = (holoA f.ℓ k : ℂ) * f.psiPlusFun (j + 1) x := by
      simpa only [hlj] using f.psiPlusFun_raise j x
    have hR2 : maassR (f.psiPlusFun j') x = (holoA f.ℓ (k + d) : ℂ) * f.psiPlusFun (j' + 1) x := by
      simpa only [hlj'] using f.psiPlusFun_raise j' x
    have hD1 : maassD (f.psiPlusFun j) x = -(holoA f.ℓ (k - 1) : ℂ) * f.psiPlusFun m₁ x := by
      rw [← hm₁_succ, f.psiPlusFun_lower_succ m₁ x, hlm₁]
    have hD2 : maassD (f.psiPlusFun j') x = -(holoA f.ℓ (k - 1 + d) : ℂ) * f.psiPlusFun m₂ x := by
      rw [← hm₂_succ, f.psiPlusFun_lower_succ m₂ x, hlm₂]
    rw [h_om, f.psiPlusFun_casimir j x, f.psiPlusFun_casimir j' x, hR1, hR2, hD1, hD2]
    dsimp only [c₀, g_pair, holoB]
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  have hint_j : Integrable (g_pair j j') liouvilleMeasure :=
    RealCuspIBP.holo_triple_integrable_proved inp f d j σ
  have hint_jp1 : Integrable (g_pair (j + 1) (j' + 1)) liouvilleMeasure := by
    have h_idx : (((j + 1 : ℕ) : ℤ) + d).toNat = j' + 1 := by omega
    simpa only [g_pair, h_idx] using
      RealCuspIBP.holo_triple_integrable_proved inp f d (j + 1) σ
  have hint_m1 : Integrable (g_pair m₁ m₂) liouvilleMeasure := by
    have h_idx : ((m₁ : ℤ) + d).toNat = m₂ := by omega
    simpa only [g_pair, h_idx] using
      RealCuspIBP.holo_triple_integrable_proved inp f d m₁ σ
  have hint0 : Integrable (fun x => c₀ * g_pair j j' x) liouvilleMeasure := hint_j.const_mul c₀
  have hint1 : Integrable (fun x => (holoB f.ℓ d k : ℂ) * g_pair (j + 1) (j' + 1) x)
      liouvilleMeasure := hint_jp1.const_mul _
  have hint01 : Integrable
      (fun x => c₀ * g_pair j j' x - (holoB f.ℓ d k : ℂ) * g_pair (j + 1) (j' + 1) x)
      liouvilleMeasure := hint0.sub hint1
  have hint2 : Integrable (fun x => (holoB f.ℓ d (k - 1) : ℂ) * g_pair m₁ m₂ x)
      liouvilleMeasure := hint_m1.const_mul _
  have h_ibp := RealCuspIBP.casimir_ibp_holo_proved inp f d j σ
  change (∫ x, casimirOmega (fun y => f.psiPlusFun j y * star (f.psiPlusFun j' y)) x *
      star (inp.specFun d σ x) ∂liouvilleMeasure) =
    (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, g_pair j j' x ∂liouvilleMeasure at h_ibp
  simp_rw [h_pt] at h_ibp
  rw [integral_sub hint01 hint2, integral_sub hint0 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← hI_k, ← hI_kp1, ← hI_km1] at h_ibp
  have hc_sub : (((2 : ℝ) * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * holoLambda f.ℓ -
      (inp.specKind d σ).mu : ℝ) : ℂ) = c₀ - (((inp.specKind d σ).mu : ℝ) : ℂ) := by
    dsimp only [c₀]
    push_cast
    ring
  rw [hc_sub]
  linear_combination -h_ibp

end EffectiveQUE.RealObjects.RealCasimirBridge
