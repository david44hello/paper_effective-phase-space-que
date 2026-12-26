-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.RealSpectral
public import EffectiveQUE.RealOperators
public import EffectiveQUE.RealCasimirBridge
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Spectral Bridge for Sections 2, 3, and 9.1 (Regime 1 & Regime 2)

Builds the concrete Lie-algebra closure on `SmoothCompactObs K₀` and proves the weighted
spectral Parseval bounds needed by `MaassRepData` and `HoloRepData`:
1. Basic `normC` properties (`normC_nonneg`, `normC_mono`, `norm_iterDerivLeft_le_normC`).
2. Explicit Iwasawa coordinate formulas for `derivLeft Z` (`Z ∈ {E, E_-, H}`), proving
   `IsSmoothOnX.derivLeft`, `IsSmoothOnX.continuous`, and the smooth observable constructors
   `derivLeftObs`, `addObs`, `smulObs`, `casimirObs`, and `oneAddCasimirSqObs` on
   `SmoothCompactObs K₀`.
3. Right-`K` invariance of `casimirOmega` and commutation `casimirOmega (fourierMode d F) =
   fourierMode d (casimirOmega F)`.
4. Spectral Cauchy–Schwarz (`specWeight_bound_K₀`, `regime1_spectral_maass`,
   `regime1_spectral_holo`) from `PublishedAutomorphicInputs` + `RealSpectral` + `casimir_ibp_obs`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealSpectralBridge

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory EffectiveQUE

/-! ### 1. Basic `normC` Lemmas -/

private lemma normC_set_nonempty (K₀ : Set PhaseSpaceX) (r : ℕ) (F : SmoothCompactObs K₀) :
    {v : ℝ | ∃ w : List ChevalleyDir, w.length ≤ r ∧ ∃ x : PhaseSpaceX,
      v = ‖iterDerivLeft w F.toFun x‖}.Nonempty := by
  exact ⟨‖F.toFun (projX (toG 1))‖, [], by simp, projX (toG 1), rfl⟩

private lemma words_le_finite (r : ℕ) :
    {w : List ChevalleyDir | w.length ≤ r}.Finite := by
  have : Finite ChevalleyDir :=
    Finite.of_equiv (Fin 3)
      { toFun := fun i => match i with | 0 => .E | 1 => .EMinus | 2 => .H
        invFun := fun z => match z with | .E => 0 | .EMinus => 1 | .H => 2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun z => by cases z <;> rfl }
  have hlen : ∀ n : ℕ, {w : List ChevalleyDir | w.length = n}.Finite := fun n => by
    refine (Set.finite_univ.image (fun f : Fin n → ChevalleyDir => List.ofFn f)).subset ?_
    intro w hw
    have hwl : w.length = n := hw
    refine ⟨fun i => w[i.1]'(by omega), Set.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hwl]
    · intro i h1 h2
      simp
  have hunion : {w : List ChevalleyDir | w.length ≤ r} =
      ⋃ n ∈ Finset.range (r + 1), {w : List ChevalleyDir | w.length = n} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨w.length, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact Nat.lt_succ_iff.mp hn
  rw [hunion]
  exact (Finset.finite_toSet _).biUnion fun n _ => hlen n

private lemma normC_set_bddAbove (K₀ : Set PhaseSpaceX) (r : ℕ) (F : SmoothCompactObs K₀) :
    BddAbove {v : ℝ | ∃ w : List ChevalleyDir, w.length ≤ r ∧ ∃ x : PhaseSpaceX,
      v = ‖iterDerivLeft w F.toFun x‖} := by
  have hfin := words_le_finite r
  choose B hB using fun w : List ChevalleyDir => F.derivs_bdd w
  have hB' : ∀ w x, ‖iterDerivLeft w F.toFun x‖ ≤ B w := fun w x => hB w ⟨x, rfl⟩
  let S : Finset (List ChevalleyDir) := hfin.toFinset
  refine ⟨∑ w ∈ S, max 0 (B w), ?_⟩
  rintro v ⟨w, hw, x, rfl⟩
  have hwS : w ∈ S := hfin.mem_toFinset.mpr hw
  calc ‖iterDerivLeft w F.toFun x‖
      ≤ B w := hB' w x
    _ ≤ max 0 (B w) := le_max_right _ _
    _ ≤ ∑ u ∈ S, max 0 (B u) := Finset.single_le_sum (fun u _ => le_max_left _ _) hwS

lemma norm_iterDerivLeft_le_normC {K₀ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₀)
    (w : List ChevalleyDir) (hw : w.length ≤ r) (x : PhaseSpaceX) :
    ‖iterDerivLeft w F.toFun x‖ ≤ normC K₀ r F :=
  le_csSup (normC_set_bddAbove K₀ r F) ⟨w, hw, x, rfl⟩

lemma normC_nonneg (K₀ : Set PhaseSpaceX) (r : ℕ) (F : SmoothCompactObs K₀) :
    0 ≤ normC K₀ r F :=
  (norm_nonneg (F.toFun (projX (toG 1)))).trans
    (norm_iterDerivLeft_le_normC r F [] (by simp) (projX (toG 1)))

lemma normC_mono (K₀ : Set PhaseSpaceX) {r₁ r₂ : ℕ} (F : SmoothCompactObs K₀) (h : r₁ ≤ r₂) :
    normC K₀ r₁ F ≤ normC K₀ r₂ F := by
  apply csSup_le_csSup (normC_set_bddAbove K₀ r₂ F) (normC_set_nonempty K₀ r₁ F)
  rintro v ⟨w, hw, x, rfl⟩
  exact ⟨w, hw.trans h, x, rfl⟩

lemma normC_le_of_forall {K₀ : Set PhaseSpaceX} {r : ℕ} {F : SmoothCompactObs K₀} {M : ℝ}
    (h : ∀ w : List ChevalleyDir, w.length ≤ r → ∀ x : PhaseSpaceX,
      ‖iterDerivLeft w F.toFun x‖ ≤ M) :
    normC K₀ r F ≤ M :=
  csSup_le (normC_set_nonempty K₀ r F) fun _ ⟨w, hw, x, hv⟩ => hv ▸ h w hw x

lemma norm_toFun_le_normC_zero {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (x : PhaseSpaceX) :
    ‖F.toFun x‖ ≤ normC K₀ 0 F :=
  norm_iterDerivLeft_le_normC 0 F [] le_rfl x

/-! ### 2. `SL(2, ℝ)` Matrix Identities and Iwasawa Coordinate Formulas -/

private lemma sl_coe_mul (A B : SL(2, ℝ)) :
    ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) := rfl

private lemma sl_coe_one :
    ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := rfl

private lemma slN_mul_slN (x₁ x₂ : ℝ) : slN x₁ * slN x₂ = slN (x₁ + x₂) := by
  apply Subtype.ext; ext i j
  rw [sl_coe_mul]
  fin_cases i <;> fin_cases j <;> simp [slN, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma slA_mul_slA (y₁ y₂ : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    slA y₁ hy₁ * slA y₂ hy₂ = slA (y₁ * y₂) (mul_pos hy₁ hy₂) := by
  apply Subtype.ext; ext i j
  rw [sl_coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slA, Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_mul hy₁.le, mul_inv, mul_comm]

private lemma slA_mul_slN (y : ℝ) (hy : 0 < y) (u : ℝ) :
    slA y hy * slN u = slN (y * u) * slA y hy := by
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  apply Subtype.ext; ext i j
  rw [sl_coe_mul, sl_coe_mul]
  fin_cases i <;> fin_cases j <;> simp [slA, slN, Matrix.mul_apply, Fin.sum_univ_two]
  calc Real.sqrt y * u = (Real.sqrt y * Real.sqrt y) * u * (Real.sqrt y)⁻¹ := by
        field_simp [hne]
    _ = y * u * (Real.sqrt y)⁻¹ := by rw [hsq]

private lemma slK_add (φ θ : ℝ) : slK φ * slK θ = slK (φ + θ) := by
  apply Subtype.ext; ext i j
  rw [sl_coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma slK_zero : slK 0 = 1 := by
  apply Subtype.ext; ext i j
  rw [sl_coe_one]
  fin_cases i <;> fin_cases j <;> simp [slK]

private lemma slK_neg_mul_slK (θ : ℝ) : slK (-θ) * slK θ = 1 := by
  rw [slK_add, neg_add_cancel, slK_zero]

private lemma sl2_bottom_row_pos (A : SL(2, ℝ)) :
    0 < (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have := A.prop; rwa [Matrix.det_fin_two] at this
  by_contra h
  have h0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = 0 :=
    le_antisymm (not_lt.mp h) (by positivity)
  have hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by nlinarith
  have hd : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by nlinarith
  rw [hc, hd] at hdet; norm_num at hdet

private lemma sl2_iwasawa_from_trig (M : SL(2, ℝ)) (θ : ℝ)
    (hcos : Real.cos θ = (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
      Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2))
    (hsin : Real.sin θ = -(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
      Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)) :
    let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let hv : 0 < (c ^ 2 + d ^ 2)⁻¹ := inv_pos.mpr (sl2_bottom_row_pos M)
    slN ((a * c + b * d) / (c ^ 2 + d ^ 2)) * slA (c ^ 2 + d ^ 2)⁻¹ hv * slK θ = M := by
  intro a b c d hv
  have hpos : 0 < c ^ 2 + d ^ 2 := sl2_bottom_row_pos M
  have hsq : Real.sqrt (c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hpos.le
  have hdet : a * d - b * c = 1 := by
    have := M.prop; rwa [Matrix.det_fin_two] at this
  have hcos' : Real.cos θ = d / Real.sqrt (c ^ 2 + d ^ 2) := hcos
  have hsin' : Real.sin θ = -c / Real.sqrt (c ^ 2 + d ^ 2) := hsin
  apply Subtype.ext; ext i j
  rw [sl_coe_mul, sl_coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slN, slA, slK, Matrix.mul_apply, Fin.sum_univ_two,
      hcos', hsin', Real.sqrt_inv]
  · field_simp [hsq, hpos.ne']; rw [hsq2]; linear_combination -(c ^ 2 + d ^ 2) * d * hdet
  · field_simp [hsq, hpos.ne']; rw [hsq2]; linear_combination (c ^ 2 + d ^ 2) * c * hdet
  · field_simp [hsq]; simp [c]
  · field_simp [hsq]; simp [d]

private lemma sl2_iwasawa_arctan (M : SL(2, ℝ))
    (hd : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) :
    let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let hv : 0 < (c ^ 2 + d ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    slN ((a * c + b * d) / (c ^ 2 + d ^ 2)) * slA (c ^ 2 + d ^ 2)⁻¹ hv *
      slK (Real.arctan (-c / d)) = M := by
  intro a b c d hv
  have hpos : 0 < c ^ 2 + d ^ 2 := sl2_bottom_row_pos M
  have hsqrt1 : Real.sqrt (1 + (-c / d) ^ 2) = Real.sqrt (c ^ 2 + d ^ 2) / d := by
    have h1 : 1 + (-c / d) ^ 2 = (c ^ 2 + d ^ 2) / d ^ 2 := by
      rw [div_pow, neg_sq, one_add_div (pow_ne_zero 2 hd.ne')]; ring
    rw [h1, Real.sqrt_div hpos.le, Real.sqrt_sq hd.le]
  have hcos : Real.cos (Real.arctan (-c / d)) = d / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Real.cos_arctan, hsqrt1, one_div, inv_div]
  have hsin : Real.sin (Real.arctan (-c / d)) = -c / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Real.sin_arctan, hsqrt1]
    have hsq : Real.sqrt (c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdne : d ≠ 0 := hd.ne'
    field_simp [hdne, hsq]
  exact sl2_iwasawa_from_trig M (Real.arctan (-c / d)) hcos hsin

private lemma exists_iwasawa_rep_SL2 (A : SL(2, ℝ)) :
    ∃ (u v θ : ℝ) (hv : 0 < v), iwasawaRaw ⟨⟨u, v⟩, hv⟩ θ = toG A := by
  have hpos := sl2_bottom_row_pos A
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set z : ℂ := (d : ℂ) - (c : ℂ) * Complex.I
  set u := ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * c + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * d) / (c ^ 2 + d ^ 2)
  set v := (c ^ 2 + d ^ 2)⁻¹
  have hv : 0 < v := inv_pos.mpr hpos
  set θ := Complex.arg z
  have hzn : ‖z‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
      zero_mul, add_zero, zero_sub]
    ring_nf
  have hzne : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact (Real.sqrt_pos.mpr hpos).ne'
  have hcos : Real.cos θ = d / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.cos_arg hzne, hzn]; simp [z]
  have hsin : Real.sin θ = -c / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.sin_arg, hzn]; simp [z]
  refine ⟨u, v, θ, hv, ?_⟩
  unfold iwasawaRaw; congr 1
  exact sl2_iwasawa_from_trig A θ hcos hsin

private lemma exists_iwasawa_rep (x : PhaseSpaceX) :
    ∃ (u v θ : ℝ) (hv : 0 < v), x = projX (iwasawaRaw ⟨⟨u, v⟩, hv⟩ θ) := by
  obtain ⟨gx, rfl⟩ := Quot.exists_rep x
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective gx
  obtain ⟨u, v, θ, hv, hA⟩ := exists_iwasawa_rep_SL2 A
  exact ⟨u, v, θ, hv, congr_arg projX hA.symm⟩

private lemma rightMulX_iwasawaRaw_rotKG_eq (x y θ φ : ℝ) (hy : 0 < y) :
    rightMulX (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ)) (rotKG φ) =
      projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ (θ + φ)) := by
  change projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ * rotKG φ) = _
  congr 1; unfold iwasawaRaw rotKG toG
  rw [← QuotientGroup.mk_mul, mul_assoc, slK_add]

/-- Smooth 1-parameter subgroup in `SL(2, ℝ)` corresponding to `ChevalleyDir`. -/
noncomputable def expDirSL (Z : ChevalleyDir) (s : ℝ) : SL(2, ℝ) :=
  match Z with
  | .E => slN s
  | .EMinus => slExpEMinus s
  | .H => slExpH s

private lemma toG_expDirSL (Z : ChevalleyDir) (s : ℝ) : toG (expDirSL Z s) = expDirG Z s := by
  cases Z <;> rfl

/-- Explicit Iwasawa velocity `(dx, dy, dθ)` of `derivLeft Z` at `(x, y, θ)`. -/
noncomputable def chevalleyIwasawaVec (Z : ChevalleyDir) (y θ : ℝ) : ℝ × ℝ × ℝ :=
  match Z with
  | .E => (y * Real.cos (2 * θ), y * Real.sin (2 * θ), Real.sin θ ^ 2)
  | .EMinus => (y * Real.cos (2 * θ), y * Real.sin (2 * θ), -(Real.cos θ ^ 2))
  | .H => (-2 * y * Real.sin (2 * θ), 2 * y * Real.cos (2 * θ), Real.sin (2 * θ))

set_option maxHeartbeats 400000 in
/-- Exact chain-rule formula for `iwasawaPullback (derivLeft Z f)` on `{y > 0}`. -/
theorem iwasawaPullback_derivLeft (Z : ChevalleyDir) (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (x y θ : ℝ) (hy : 0 < y) :
    iwasawaPullback (derivLeft Z f) (x, y, θ) =
      fderiv ℝ (iwasawaPullback f) (x, y, θ) (chevalleyIwasawaVec Z y θ) := by
  simp only [iwasawaPullback, dif_pos hy]
  let M : ℝ → SL(2, ℝ) := fun s => slK θ * expDirSL Z s * slK (-θ)
  let a : ℝ → ℝ := fun s => (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ → ℝ := fun s => (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let c : ℝ → ℝ := fun s => (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let d : ℝ → ℝ := fun s => (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hM0 : M 0 = 1 := by
    have hE0 : expDirSL Z 0 = 1 := by
      cases Z <;> (apply Subtype.ext; ext i j; rw [sl_coe_one]; fin_cases i <;> fin_cases j <;>
        simp [expDirSL, slN, slExpEMinus, slExpH])
    dsimp [M]; rw [hE0, mul_one, slK_add, add_neg_cancel, slK_zero]
  have ha0 : a 0 = 1 := by dsimp [a]; rw [hM0, sl_coe_one]; simp
  have hb0 : b 0 = 0 := by dsimp [b]; rw [hM0, sl_coe_one]; simp
  have hc0 : c 0 = 0 := by dsimp [c]; rw [hM0, sl_coe_one]; simp
  have hd0 : d 0 = 1 := by dsimp [d]; rw [hM0, sl_coe_one]; simp
  have hM_deriv : ∃ e em h : ℝ,
      HasDerivAt a h 0 ∧ HasDerivAt b e 0 ∧ HasDerivAt c em 0 ∧ HasDerivAt d (-h) 0 ∧
      (y * (e + em), 2 * y * h, -em) = chevalleyIwasawaVec Z y θ := by
    have hmat_entry : ∀ (s : ℝ) (i j : Fin 2),
        (M s : Matrix (Fin 2) (Fin 2) ℝ) i j =
          ((slK θ : Matrix (Fin 2) (Fin 2) ℝ) * (expDirSL Z s : Matrix (Fin 2) (Fin 2) ℝ) *
            (slK (-θ) : Matrix (Fin 2) (Fin 2) ℝ)) i j := fun _ _ _ => rfl
    cases Z with
    | E =>
      refine ⟨Real.cos θ ^ 2, -(Real.sin θ ^ 2), Real.sin θ * Real.cos θ, ?_, ?_, ?_, ?_, ?_⟩
      · have heq : a = fun s => 1 + s * (Real.sin θ * Real.cos θ) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _; rw [hmat_entry]
          simp [expDirSL, slK, slN, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
          have := Real.cos_sq_add_sin_sq θ; nlinarith
        rw [heq]; exact (((hasDerivAt_id 0).mul_const _).const_add 1).congr_deriv (by ring)
      · have heq : b = fun s => s * Real.cos θ ^ 2 := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _; rw [hmat_entry]
          simp [expDirSL, slK, slN, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]; exact ((hasDerivAt_id 0).mul_const (Real.cos θ ^ 2)).congr_deriv (by ring)
      · have heq : c = fun s => s * (-(Real.sin θ ^ 2)) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _; rw [hmat_entry]
          simp [expDirSL, slK, slN, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]; exact ((hasDerivAt_id 0).mul_const (-(Real.sin θ ^ 2))).congr_deriv (by ring)
      · have heq : d = fun s => 1 + s * (-(Real.sin θ * Real.cos θ)) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _; rw [hmat_entry]
          simp [expDirSL, slK, slN, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
          have := Real.cos_sq_add_sin_sq θ; nlinarith
        rw [heq]; exact (((hasDerivAt_id 0).mul_const _).const_add 1).congr_deriv (by ring)
      · simp only [chevalleyIwasawaVec, Prod.mk.injEq, Real.cos_two_mul, Real.sin_two_mul]
        have := Real.cos_sq_add_sin_sq θ
        exact ⟨by nlinarith, by ring, by ring⟩
    | EMinus =>
      refine ⟨-(Real.sin θ ^ 2), Real.cos θ ^ 2, Real.sin θ * Real.cos θ, ?_, ?_, ?_, ?_, ?_⟩
      · have heq : a = fun s => 1 + s * (Real.sin θ * Real.cos θ) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpEMinus, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
          have := Real.cos_sq_add_sin_sq θ; nlinarith
        rw [heq]; exact (((hasDerivAt_id 0).mul_const _).const_add 1).congr_deriv (by ring)
      · have heq : b = fun s => s * (-(Real.sin θ ^ 2)) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpEMinus, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]; exact ((hasDerivAt_id 0).mul_const (-(Real.sin θ ^ 2))).congr_deriv (by ring)
      · have heq : c = fun s => s * Real.cos θ ^ 2 := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpEMinus, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]; exact ((hasDerivAt_id 0).mul_const (Real.cos θ ^ 2)).congr_deriv (by ring)
      · have heq : d = fun s => 1 + s * (-(Real.sin θ * Real.cos θ)) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpEMinus, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
          have := Real.cos_sq_add_sin_sq θ; nlinarith
        rw [heq]; exact (((hasDerivAt_id 0).mul_const _).const_add 1).congr_deriv (by ring)
      · simp only [chevalleyIwasawaVec, Prod.mk.injEq]
        have := Real.cos_sq_add_sin_sq θ
        exact ⟨by rw [Real.cos_two_mul]; nlinarith, by rw [Real.sin_two_mul]; ring, trivial⟩
    | H =>
      have hexp_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
        have h1 := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        exact h1.congr_deriv (by simp)
      refine ⟨-Real.sin (2 * θ), -Real.sin (2 * θ), Real.cos (2 * θ), ?_, ?_, ?_, ?_, ?_⟩
      · have heq : a = fun s => Real.exp s * Real.cos θ ^ 2 + Real.exp (-s) * Real.sin θ ^ 2 := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpH, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]
        have h1 := ((Real.hasDerivAt_exp 0).mul_const (Real.cos θ ^ 2)).add
          (hexp_neg.mul_const (Real.sin θ ^ 2))
        refine h1.congr_deriv ?_
        simp [Real.cos_two_mul]; have := Real.cos_sq_add_sin_sq θ; nlinarith
      · have heq : b = fun s => (-Real.exp s + Real.exp (-s)) * (Real.sin θ * Real.cos θ) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpH, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]
        have h1 := ((Real.hasDerivAt_exp 0).neg.add hexp_neg).mul_const (Real.sin θ * Real.cos θ)
        refine h1.congr_deriv ?_
        simp [Real.sin_two_mul]; ring
      · have heq : c = fun s => (-Real.exp s + Real.exp (-s)) * (Real.sin θ * Real.cos θ) := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpH, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]
        have h1 := ((Real.hasDerivAt_exp 0).neg.add hexp_neg).mul_const (Real.sin θ * Real.cos θ)
        refine h1.congr_deriv ?_
        simp [Real.sin_two_mul]; ring
      · have heq : d = fun s => Real.exp s * Real.sin θ ^ 2 + Real.exp (-s) * Real.cos θ ^ 2 := by
          funext s; change (M s : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _; rw [hmat_entry]
          simp [expDirSL, slK, slExpH, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]; ring
        rw [heq]
        have h1 := ((Real.hasDerivAt_exp 0).mul_const (Real.sin θ ^ 2)).add
          (hexp_neg.mul_const (Real.cos θ ^ 2))
        refine h1.congr_deriv ?_
        simp [Real.cos_two_mul]; have := Real.cos_sq_add_sin_sq θ; nlinarith
      · simp only [chevalleyIwasawaVec, Prod.mk.injEq]
        exact ⟨by ring, trivial, neg_neg _⟩
  obtain ⟨e, em, h, hda, hdb, hdc, hdd, hvec⟩ := hM_deriv
  let u₀ : ℝ → ℝ := fun s => (a s * c s + b s * d s) / (c s ^ 2 + d s ^ 2)
  let v₀ : ℝ → ℝ := fun s => (c s ^ 2 + d s ^ 2)⁻¹
  let φ₀ : ℝ → ℝ := fun s => Real.arctan (-(c s) / d s)
  let γ : ℝ → ℝ × ℝ × ℝ := fun s => (x + y * u₀ s, y * v₀ s, φ₀ s + θ)
  have hden0 : c 0 ^ 2 + d 0 ^ 2 = 1 := by rw [hc0, hd0]; norm_num
  have hden_d : HasDerivAt (fun s => c s ^ 2 + d s ^ 2) (-2 * h) 0 := by
    convert (hdc.pow 2).add (hdd.pow 2) using 1
    rw [hc0, hd0]; ring
  have hu₀_d : HasDerivAt u₀ (e + em) 0 := by
    have hnum_d : HasDerivAt (fun s => a s * c s + b s * d s) (e + em) 0 := by
      convert (hda.mul hdc).add (hdb.mul hdd) using 1
      rw [ha0, hb0, hc0, hd0]; ring
    convert hnum_d.div hden_d (by rw [hden0]; norm_num) using 1
    rw [ha0, hb0, hc0, hd0]; ring
  have hv₀_d : HasDerivAt v₀ (2 * h) 0 := by
    convert hden_d.inv (by rw [hden0]; norm_num) using 1
    rw [hden0]; ring
  have hφ₀_d : HasDerivAt φ₀ (-em) 0 := by
    have hq_d : HasDerivAt (fun s => -(c s) / d s) (-em) 0 := by
      convert hdc.neg.div hdd (by rw [hd0]; norm_num) using 1
      simp only [Pi.neg_apply, hc0, hd0]; ring
    have harc := (Real.hasDerivAt_arctan (-(c 0) / d 0)).comp 0 hq_d
    refine harc.congr_deriv ?_
    have hq0 : -(c 0) / d 0 = 0 := by rw [hc0, hd0]; ring
    rw [hq0]; ring
  have hγ_d : HasDerivAt γ (chevalleyIwasawaVec Z y θ) 0 := by
    rw [← hvec]
    have hx_d : HasDerivAt (fun s => x + y * u₀ s) (y * (e + em)) 0 :=
      (hu₀_d.const_mul y).const_add x
    have hθ_d : HasDerivAt (fun s => φ₀ s + θ) (-em) 0 :=
      hφ₀_d.add_const θ
    have hprod := HasFDerivAt.prodMk hx_d (HasFDerivAt.prodMk (hv₀_d.const_mul y) hθ_d)
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hprod using 1
    ext <;> simp [mul_comm, mul_left_comm]
  have hγ0 : γ 0 = (x, y, θ) := by
    simp [γ, u₀, v₀, φ₀, ha0, hb0, hc0, hd0]
  have hd_pos_nhds : ∀ᶠ s in nhds (0 : ℝ), 0 < d s :=
    hdd.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hd0]; exact zero_lt_one))
  have hev_eq : (fun s => f (rightMulX (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ)) (expDirG Z s))) =ᶠ[nhds 0]
      (fun s => iwasawaPullback f (γ s)) := by
    filter_upwards [hd_pos_nhds] with s hs
    have hpos_den : 0 < c s ^ 2 + d s ^ 2 := by positivity
    have hv_pos : 0 < v₀ s := inv_pos.mpr hpos_den
    have hyv_pos : 0 < y * v₀ s := mul_pos hy hv_pos
    simp only [iwasawaPullback, γ, dif_pos hyv_pos]
    congr 1
    change projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ * expDirG Z s) =
      projX (iwasawaRaw ⟨⟨x + y * u₀ s, y * v₀ s⟩, hyv_pos⟩ (φ₀ s + θ))
    congr 1; unfold iwasawaRaw; rw [← toG_expDirSL]; unfold toG
    rw [← QuotientGroup.mk_mul]; congr 1
    have hMs : slN (u₀ s) * slA (v₀ s) hv_pos * slK (φ₀ s) = M s := sl2_iwasawa_arctan (M s) hs
    calc slN x * slA y hy * slK θ * expDirSL Z s
        = slN x * slA y hy * (M s * slK θ) := by
          dsimp [M]; rw [mul_assoc (slK θ * expDirSL Z s), slK_neg_mul_slK, mul_one]; simp [mul_assoc]
      _ = slN x * slA y hy * ((slN (u₀ s) * slA (v₀ s) hv_pos * slK (φ₀ s)) * slK θ) := by rw [hMs]
      _ = slN x * (slA y hy * slN (u₀ s)) * slA (v₀ s) hv_pos * (slK (φ₀ s) * slK θ) := by simp [mul_assoc]
      _ = slN x * (slN (y * u₀ s) * slA y hy) * slA (v₀ s) hv_pos * slK (φ₀ s + θ) := by
          rw [slA_mul_slN, slK_add]
      _ = (slN x * slN (y * u₀ s)) * (slA y hy * slA (v₀ s) hv_pos) * slK (φ₀ s + θ) := by simp [mul_assoc]
      _ = slN (x + y * u₀ s) * slA (y * v₀ s) hyv_pos * slK (φ₀ s + θ) := by
          rw [slN_mul_slN, slA_mul_slA]
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hf_diff : DifferentiableAt ℝ (iwasawaPullback f) (x, y, θ) :=
    (hf.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : HasDerivAt (fun s => iwasawaPullback f (γ s))
      (fderiv ℝ (iwasawaPullback f) (x, y, θ) (chevalleyIwasawaVec Z y θ)) 0 := by
    have h1 := hf_diff.hasFDerivAt
    rw [← hγ0] at h1
    have h2 := h1.comp_hasDerivAt 0 hγ_d
    rw [hγ0] at h2
    exact h2
  unfold derivLeft
  rw [hev_eq.deriv_eq, hcomp.deriv]

/-- `derivLeft Z` preserves smoothness `IsSmoothOnX`. -/
theorem isSmoothOnX_derivLeft (Z : ChevalleyDir) (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f) :
    IsSmoothOnX (derivLeft Z f) := by
  unfold IsSmoothOnX at hf ⊢
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hvec_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => chevalleyIwasawaVec Z p.2.1 p.2.2) := by
    cases Z with
    | E =>
      exact ((contDiff_fst.comp contDiff_snd).mul
          (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).prodMk
        (((contDiff_fst.comp contDiff_snd).mul
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).prodMk
          ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).pow 2))
    | EMinus =>
      exact ((contDiff_fst.comp contDiff_snd).mul
          (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).prodMk
        (((contDiff_fst.comp contDiff_snd).mul
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).prodMk
          ((Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).pow 2).neg)
    | H =>
      exact (((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))).prodMk
        ((((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
          (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))).prodMk
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
  have hfd_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hf.fderiv_of_isOpen hopen (by simp)
  have hclm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ (iwasawaPullback f) p (chevalleyIwasawaVec Z p.2.1 p.2.2))
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hfd_smooth.clm_apply hvec_smooth.contDiffOn
  refine hclm_smooth.congr ?_
  rintro ⟨x, y, θ⟩ hy
  exact iwasawaPullback_derivLeft Z f hf x y θ hy

/-- Every smooth function `IsSmoothOnX f` is continuous on `PhaseSpaceX = Γ \ G`. -/
theorem isSmoothOnX_continuous (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f) :
    Continuous f := by
  rw [continuous_coinduced_dom, continuous_coinduced_dom, continuous_iff_continuousAt]
  intro A₀
  have hpos0 := sl2_bottom_row_pos A₀
  let z₀ : ℂ := ((A₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
    ((A₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I
  let θ₀ : ℝ := Complex.arg z₀
  let w : SL(2, ℝ) → ℂ := fun A =>
    Complex.exp (-(θ₀ : ℂ) * Complex.I) *
      (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) - ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I)
  let uF : SL(2, ℝ) → ℝ := fun A =>
    let M : Matrix (Fin 2) (Fin 2) ℝ := A
    (M 0 0 * M 1 0 + M 0 1 * M 1 1) / (M 1 0 ^ 2 + M 1 1 ^ 2)
  let vF : SL(2, ℝ) → ℝ := fun A =>
    let M : Matrix (Fin 2) (Fin 2) ℝ := A
    (M 1 0 ^ 2 + M 1 1 ^ 2)⁻¹
  let θF : SL(2, ℝ) → ℝ := fun A => Complex.arg (w A) + θ₀
  have hnorm_sub : ∀ c d : ℝ, ‖(d : ℂ) - (c : ℂ) * Complex.I‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    intro c d
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
      zero_mul, add_zero, zero_sub]
    ring_nf
  have hw0 : w A₀ = ((Real.sqrt ((A₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      (A₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) : ℝ) : ℂ) := by
    dsimp [w]
    have hpolar := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hnorm_sub] at hpolar
    calc Complex.exp (-(θ₀ : ℂ) * Complex.I) * z₀
        = Complex.exp (-(θ₀ : ℂ) * Complex.I) *
            (((Real.sqrt _ : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := by rw [hpolar]
      _ = ((Real.sqrt _ : ℝ) : ℂ) *
            (Complex.exp (-(θ₀ : ℂ) * Complex.I) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := by ring
      _ = ((Real.sqrt _ : ℝ) : ℂ) := by rw [← Complex.exp_add]; simp
  have hw0_slit : w A₀ ∈ Complex.slitPlane := by
    rw [hw0, Complex.mem_slitPlane_iff]; left; simp [Real.sqrt_pos.mpr hpos0]
  have hcont_entry : ∀ r s : Fin 2, Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) r s) :=
    fun r s => (continuous_apply s).comp ((continuous_apply r).comp continuous_subtype_val)
  have hw_cont : Continuous w :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (hcont_entry 1 1)).sub
      ((Complex.continuous_ofReal.comp (hcont_entry 1 0)).mul continuous_const))
  have hden_cont : ContinuousAt (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) A₀ :=
    ((hcont_entry 1 0).continuousAt.pow 2).add ((hcont_entry 1 1).continuousAt.pow 2)
  have hu_cont : ContinuousAt uF A₀ :=
    ContinuousAt.div
      (((hcont_entry 0 0).continuousAt.mul (hcont_entry 1 0).continuousAt).add
        ((hcont_entry 0 1).continuousAt.mul (hcont_entry 1 1).continuousAt))
      hden_cont hpos0.ne'
  have hv_cont : ContinuousAt vF A₀ := ContinuousAt.inv₀ hden_cont hpos0.ne'
  have hθ_cont : ContinuousAt θF A₀ :=
    ((Complex.continuousAt_arg hw0_slit).comp hw_cont.continuousAt).add continuousAt_const
  have hchart_cont : ContinuousAt (fun A : SL(2, ℝ) => (uF A, vF A, θF A)) A₀ :=
    hu_cont.prodMk (hv_cont.prodMk hθ_cont)
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hpb_contAt : ContinuousAt (iwasawaPullback f) (uF A₀, vF A₀, θF A₀) :=
    hf.continuousOn.continuousAt (hopen.mem_nhds (inv_pos.mpr hpos0))
  have hcomp : ContinuousAt (fun A : SL(2, ℝ) => iwasawaPullback f (uF A, vF A, θF A)) A₀ :=
    ContinuousAt.comp (f := fun A : SL(2, ℝ) => (uF A, vF A, θF A)) hpb_contAt hchart_cont
  have heq : (fun A : SL(2, ℝ) => f (projX (toG A))) =
      fun A : SL(2, ℝ) => iwasawaPullback f (uF A, vF A, θF A) := by
    funext A
    have hposA := sl2_bottom_row_pos A
    have hvA : 0 < vF A := inv_pos.mpr hposA
    simp only [iwasawaPullback, dif_pos hvA]
    congr 2; unfold iwasawaRaw; congr 1
    let zA : ℂ := ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I
    have hzA_norm : ‖zA‖ = Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := hnorm_sub _ _
    have hwA_norm : ‖w A‖ = ‖zA‖ := by
      dsimp [w]
      have h1 : Complex.exp (-(θ₀ : ℂ) * Complex.I) = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring_nf
      rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcis : Complex.exp ((θF A : ℂ) * Complex.I) = zA / ((‖zA‖ : ℝ) : ℂ) := by
      have hzA_ne : ((‖zA‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by rw [hzA_norm]; exact (Real.sqrt_pos.mpr hposA).ne' : ‖zA‖ ≠ 0)
      rw [eq_div_iff hzA_ne]
      calc Complex.exp ((θF A : ℂ) * Complex.I) * ((‖zA‖ : ℝ) : ℂ)
          = Complex.exp ((θ₀ : ℂ) * Complex.I) *
              (((‖w A‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (w A) : ℂ) * Complex.I)) := by
            dsimp [θF]; rw [hwA_norm, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
        _ = Complex.exp ((θ₀ : ℂ) * Complex.I) * w A := by rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp (-(θ₀ : ℂ) * Complex.I)) * zA := by
            dsimp [w, zA]; ring
        _ = zA := by rw [← Complex.exp_add]; simp
    have hcos : Real.cos (θF A) = (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
        Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
      have hre := congr_arg Complex.re hcis
      rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
        div_eq_mul_inv, mul_comm zA, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hzA_norm] at hre
      simpa [zA, div_eq_mul_inv, mul_comm] using hre
    have hsin : Real.sin (θF A) = -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
        Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
      have him := congr_arg Complex.im hcis
      rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re,
        div_eq_mul_inv, mul_comm zA, ← Complex.ofReal_inv, Complex.im_ofReal_mul, hzA_norm] at him
      simpa [zA, div_eq_mul_inv, mul_comm] using him
    exact (sl2_iwasawa_from_trig A (θF A) hcos hsin).symm
  change ContinuousAt (fun A : SL(2, ℝ) => f (projX (toG A))) A₀
  rw [heq]; exact hcomp

/-! ### 3. Algebra and `casimirOmega` Operations on `SmoothCompactObs K₀` -/

private lemma iterDerivLeft_derivLeft (w : List ChevalleyDir) (Z : ChevalleyDir)
    (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    iterDerivLeft w (derivLeft Z f) x = iterDerivLeft (w ++ [Z]) f x := by
  induction w generalizing x with
  | nil => rfl
  | cons W rest ih =>
    simp only [List.cons_append, iterDerivLeft]
    have hfn : iterDerivLeft rest (derivLeft Z f) = iterDerivLeft (rest ++ [Z]) f := funext ih
    rw [hfn]

private lemma derivLeft_add (Z : ChevalleyDir) (f g : PhaseSpaceX → ℂ)
    (hf : IsSmoothOnX f) (hg : IsSmoothOnX g) (x : PhaseSpaceX) :
    derivLeft Z (fun y => f y + g y) x = derivLeft Z f x + derivLeft Z g x := by
  obtain ⟨u, v, θ, hv, rfl⟩ := exists_iwasawa_rep x
  have hfg : IsSmoothOnX (fun y => f y + g y) := by
    unfold IsSmoothOnX
    have heq : iwasawaPullback (fun y => f y + g y) =
        fun p => iwasawaPullback f p + iwasawaPullback g p := by
      funext p; unfold iwasawaPullback; split_ifs <;> simp
    rw [heq]; exact hf.add hg
  have h1 := iwasawaPullback_derivLeft Z (fun y => f y + g y) hfg u v θ hv
  have h2 := iwasawaPullback_derivLeft Z f hf u v θ hv
  have h3 := iwasawaPullback_derivLeft Z g hg u v θ hv
  simp only [iwasawaPullback, dif_pos hv] at h1 h2 h3
  rw [h1, h2, h3]
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hf_d : DifferentiableAt ℝ (iwasawaPullback f) (u, v, θ) :=
    (hf.contDiffAt (hopen.mem_nhds hv)).differentiableAt (by simp)
  have hg_d : DifferentiableAt ℝ (iwasawaPullback g) (u, v, θ) :=
    (hg.contDiffAt (hopen.mem_nhds hv)).differentiableAt (by simp)
  have heq : iwasawaPullback (fun y => f y + g y) =
      iwasawaPullback f + iwasawaPullback g := by
    funext p; simp only [Pi.add_apply]; unfold iwasawaPullback; split_ifs <;> simp
  rw [heq, fderiv_add hf_d hg_d]; rfl

private lemma derivLeft_smul (Z : ChevalleyDir) (c : ℂ) (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    derivLeft Z (fun y => c * f y) x = c * derivLeft Z f x := by
  unfold derivLeft; exact deriv_const_mul_field c

private lemma iterDerivLeft_add (w : List ChevalleyDir) (f g : PhaseSpaceX → ℂ)
    (hf : IsSmoothOnX f) (hg : IsSmoothOnX g) (x : PhaseSpaceX) :
    iterDerivLeft w (fun y => f y + g y) x = iterDerivLeft w f x + iterDerivLeft w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons Z rest ih =>
    have hf' : IsSmoothOnX (iterDerivLeft rest f) := by
      clear ih x g hg
      induction rest with
      | nil => exact hf
      | cons W r ih' => exact isSmoothOnX_derivLeft W _ ih'
    have hg' : IsSmoothOnX (iterDerivLeft rest g) := by
      clear ih x f hf hf'
      induction rest with
      | nil => exact hg
      | cons W r ih' => exact isSmoothOnX_derivLeft W _ ih'
    simp only [iterDerivLeft]
    have hfn : iterDerivLeft rest (fun y => f y + g y) =
        fun y => iterDerivLeft rest f y + iterDerivLeft rest g y := funext ih
    rw [hfn, derivLeft_add Z _ _ hf' hg' x]

private lemma iterDerivLeft_smul (w : List ChevalleyDir) (c : ℂ) (f : PhaseSpaceX → ℂ)
    (x : PhaseSpaceX) :
    iterDerivLeft w (fun y => c * f y) x = c * iterDerivLeft w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons Z rest ih =>
    simp only [iterDerivLeft]
    have hfn : iterDerivLeft rest (fun y => c * f y) = fun y => c * iterDerivLeft rest f y :=
      funext ih
    rw [hfn, derivLeft_smul]

/-- Left-invariant directional derivative `D_Z F ∈ SmoothCompactObs K₀`. -/
noncomputable def derivLeftObs {K₀ : Set PhaseSpaceX} (Z : ChevalleyDir)
    (F : SmoothCompactObs K₀) : SmoothCompactObs K₀ where
  toFun := derivLeft Z F.toFun
  smooth := isSmoothOnX_derivLeft Z F.toFun F.smooth
  continuous_toFun := isSmoothOnX_continuous _ (isSmoothOnX_derivLeft Z F.toFun F.smooth)
  support_subset := by
    have hsub : Function.support (derivLeft Z F.toFun) ⊆ tsupport F.toFun := by
      intro x hx
      by_contra hnot
      have hopen : IsOpen (tsupport F.toFun)ᶜ := (isClosed_tsupport F.toFun).isOpen_compl
      have hcont_s : Continuous (fun s : ℝ => rightMulX x (expDirG Z s)) := by
        obtain ⟨gx, rfl⟩ := Quot.exists_rep x
        have hexp : Continuous (fun s : ℝ => expDirG Z s) := by
          cases Z with
          | E =>
            exact continuous_coinduced_rng.comp (Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j => by
                fin_cases i <;> fin_cases j <;> simp [slN] <;> fun_prop) _)
          | EMinus =>
            exact continuous_coinduced_rng.comp (Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j => by
                fin_cases i <;> fin_cases j <;> simp [slExpEMinus] <;> fun_prop) _)
          | H =>
            exact continuous_coinduced_rng.comp (Continuous.subtype_mk
              (continuous_pi fun i => continuous_pi fun j => by
                fin_cases i <;> fin_cases j <;> simp [slExpH] <;> fun_prop) _)
        exact continuous_coinduced_rng.comp (continuous_const.mul hexp)
      have h0 : rightMulX x (expDirG Z 0) = x := by
        have he0 : expDirG Z 0 = 1 := by
          rw [← toG_expDirSL]
          have h1 : expDirSL Z 0 = 1 := by
            cases Z <;> (apply Subtype.ext; ext i j; rw [sl_coe_one]; fin_cases i <;> fin_cases j <;>
              simp [expDirSL, slN, slExpEMinus, slExpH])
          rw [h1]; rfl
        obtain ⟨gx, rfl⟩ := Quot.exists_rep x
        change projX (gx * expDirG Z 0) = projX gx
        rw [he0, mul_one]
      have hev : (fun s : ℝ => F.toFun (rightMulX x (expDirG Z s))) =ᶠ[nhds 0] fun _ => 0 := by
        have hnhds : (fun s : ℝ => rightMulX x (expDirG Z s)) ⁻¹' (tsupport F.toFun)ᶜ ∈ nhds (0 : ℝ) :=
          hcont_s.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by rwa [h0]))
        filter_upwards [hnhds] with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      have hzero : derivLeft Z F.toFun x = 0 := by
        unfold derivLeft; rw [hev.deriv_eq, deriv_const]
      exact hx hzero
    exact (closure_minimal hsub (isClosed_tsupport F.toFun)).trans F.support_subset
  derivs_bdd := fun w => by
    have hfn : (fun x => ‖iterDerivLeft w (derivLeft Z F.toFun) x‖) =
        fun x => ‖iterDerivLeft (w ++ [Z]) F.toFun x‖ :=
      funext fun x => congrArg norm (iterDerivLeft_derivLeft w Z F.toFun x)
    rw [hfn]; exact F.derivs_bdd (w ++ [Z])

lemma normC_derivLeftObs {K₀ : Set PhaseSpaceX} (Z : ChevalleyDir) (r : ℕ)
    (F : SmoothCompactObs K₀) :
    normC K₀ r (derivLeftObs Z F) ≤ normC K₀ (r + 1) F := by
  apply normC_le_of_forall
  intro w hw x
  change ‖iterDerivLeft w (derivLeft Z F.toFun) x‖ ≤ normC K₀ (r + 1) F
  rw [iterDerivLeft_derivLeft]
  exact norm_iterDerivLeft_le_normC (r + 1) F (w ++ [Z]) (by simp; omega) x

/-- Addition of smooth compactly supported observables in `SmoothCompactObs K₀`. -/
noncomputable def addObs {K₀ : Set PhaseSpaceX} (F G : SmoothCompactObs K₀) :
    SmoothCompactObs K₀ where
  toFun := fun x => F.toFun x + G.toFun x
  smooth := by
    unfold IsSmoothOnX
    have heq : iwasawaPullback (fun x => F.toFun x + G.toFun x) =
        fun p => iwasawaPullback F.toFun p + iwasawaPullback G.toFun p := by
      funext p; unfold iwasawaPullback; split_ifs <;> simp
    rw [heq]; exact F.smooth.add G.smooth
  continuous_toFun := F.continuous_toFun.add G.continuous_toFun
  support_subset := (tsupport_add (f := F.toFun) (g := G.toFun)).trans
    (Set.union_subset F.support_subset G.support_subset)
  derivs_bdd := fun w => by
    obtain ⟨BF, hBF⟩ := F.derivs_bdd w
    obtain ⟨BG, hBG⟩ := G.derivs_bdd w
    refine ⟨BF + BG, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [iterDerivLeft_add w F.toFun G.toFun F.smooth G.smooth x]
    exact (norm_add_le _ _).trans (add_le_add (hBF ⟨x, rfl⟩) (hBG ⟨x, rfl⟩))

lemma normC_addObs {K₀ : Set PhaseSpaceX} (r : ℕ) (F G : SmoothCompactObs K₀) :
    normC K₀ r (addObs F G) ≤ normC K₀ r F + normC K₀ r G := by
  apply normC_le_of_forall
  intro w hw x
  change ‖iterDerivLeft w (fun y => F.toFun y + G.toFun y) x‖ ≤ _
  rw [iterDerivLeft_add w F.toFun G.toFun F.smooth G.smooth x]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_iterDerivLeft_le_normC r F w hw x) (norm_iterDerivLeft_le_normC r G w hw x))

/-- Scalar multiplication of smooth compactly supported observables in `SmoothCompactObs K₀`. -/
noncomputable def smulObs {K₀ : Set PhaseSpaceX} (c : ℂ) (F : SmoothCompactObs K₀) :
    SmoothCompactObs K₀ where
  toFun := fun x => c * F.toFun x
  smooth := by
    unfold IsSmoothOnX
    have heq : iwasawaPullback (fun x => c * F.toFun x) =
        fun p => c * iwasawaPullback F.toFun p := by
      funext p; unfold iwasawaPullback; split_ifs <;> simp
    rw [heq]; exact contDiffOn_const.mul F.smooth
  continuous_toFun := continuous_const.mul F.continuous_toFun
  support_subset := (tsupport_mul_subset_right (f := fun _ => c) (g := F.toFun)).trans
    F.support_subset
  derivs_bdd := fun w => by
    obtain ⟨B, hB⟩ := F.derivs_bdd w
    refine ⟨‖c‖ * max 0 B, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [iterDerivLeft_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hB ⟨x, rfl⟩).trans (le_max_right _ _)) (norm_nonneg c)

lemma normC_smulObs {K₀ : Set PhaseSpaceX} (c : ℂ) (r : ℕ) (F : SmoothCompactObs K₀) :
    normC K₀ r (smulObs c F) ≤ ‖c‖ * normC K₀ r F := by
  apply normC_le_of_forall
  intro w hw x
  change ‖iterDerivLeft w (fun y => c * F.toFun y) x‖ ≤ _
  rw [iterDerivLeft_smul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_iterDerivLeft_le_normC r F w hw x) (norm_nonneg c)

/-- Casimir operator `Ω F ∈ SmoothCompactObs K₀`. -/
noncomputable def casimirObs {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    SmoothCompactObs K₀ :=
  addObs
    (smulObs (-((1 / 4 : ℝ) : ℂ)) (derivLeftObs .H (derivLeftObs .H F)))
    (smulObs (-((1 / 2 : ℝ) : ℂ))
      (addObs (derivLeftObs .E (derivLeftObs .EMinus F))
              (derivLeftObs .EMinus (derivLeftObs .E F))))

lemma casimirObs_toFun {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (x : PhaseSpaceX) :
    (casimirObs F).toFun x = casimirOmega F.toFun x := by
  simp [casimirObs, addObs, smulObs, derivLeftObs, casimirOmega]; ring

lemma normC_casimirObs {K₀ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₀) :
    normC K₀ r (casimirObs F) ≤ (5 / 4 : ℝ) * normC K₀ (r + 2) F := by
  have h1 : normC K₀ r (derivLeftObs .H (derivLeftObs .H F)) ≤ normC K₀ (r + 2) F :=
    (normC_derivLeftObs .H r _).trans (normC_derivLeftObs .H (r + 1) F)
  have h2 : normC K₀ r (derivLeftObs .E (derivLeftObs .EMinus F)) ≤ normC K₀ (r + 2) F :=
    (normC_derivLeftObs .E r _).trans (normC_derivLeftObs .EMinus (r + 1) F)
  have h3 : normC K₀ r (derivLeftObs .EMinus (derivLeftObs .E F)) ≤ normC K₀ (r + 2) F :=
    (normC_derivLeftObs .EMinus r _).trans (normC_derivLeftObs .E (r + 1) F)
  have hadd := normC_addObs r (smulObs (-((1 / 4 : ℝ) : ℂ)) (derivLeftObs .H (derivLeftObs .H F)))
    (smulObs (-((1 / 2 : ℝ) : ℂ))
      (addObs (derivLeftObs .E (derivLeftObs .EMinus F))
              (derivLeftObs .EMinus (derivLeftObs .E F))))
  have hs1 := normC_smulObs (-((1 / 4 : ℝ) : ℂ)) r (derivLeftObs .H (derivLeftObs .H F))
  have hs2 := normC_smulObs (-((1 / 2 : ℝ) : ℂ)) r
    (addObs (derivLeftObs .E (derivLeftObs .EMinus F))
            (derivLeftObs .EMinus (derivLeftObs .E F)))
  have hadd2 := normC_addObs r (derivLeftObs .E (derivLeftObs .EMinus F))
    (derivLeftObs .EMinus (derivLeftObs .E F))
  have hn1 : ‖(-((1 / 4 : ℝ) : ℂ))‖ = 1 / 4 := by
    rw [norm_neg, Complex.norm_real]; norm_num
  have hn2 : ‖(-((1 / 2 : ℝ) : ℂ))‖ = 1 / 2 := by
    rw [norm_neg, Complex.norm_real]; norm_num
  rw [hn1] at hs1; rw [hn2] at hs2
  unfold casimirObs; linarith

/-- `(1 + Ω²) F ∈ SmoothCompactObs K₀`. -/
noncomputable def oneAddCasimirSqObs {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    SmoothCompactObs K₀ :=
  addObs F (casimirObs (casimirObs F))

lemma normC_oneAddCasimirSqObs {K₀ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₀) :
    normC K₀ r (oneAddCasimirSqObs F) ≤ 3 * normC K₀ (r + 4) F := by
  have h0 : normC K₀ r F ≤ normC K₀ (r + 4) F := normC_mono K₀ F (by omega)
  have h1 : normC K₀ r (casimirObs (casimirObs F)) ≤ (25 / 16 : ℝ) * normC K₀ (r + 4) F := by
    calc normC K₀ r (casimirObs (casimirObs F))
        ≤ (5 / 4 : ℝ) * normC K₀ (r + 2) (casimirObs F) := normC_casimirObs r _
      _ ≤ (5 / 4 : ℝ) * ((5 / 4 : ℝ) * normC K₀ (r + 2 + 2) F) :=
          mul_le_mul_of_nonneg_left (normC_casimirObs (r + 2) F) (by norm_num)
      _ = (25 / 16 : ℝ) * normC K₀ (r + 4) F := by ring
  have hnn := normC_nonneg K₀ (r + 4) F
  unfold oneAddCasimirSqObs
  linarith [normC_addObs r F (casimirObs (casimirObs F))]

/-! ### 4. Right-`K` Compact Support, Parametric Smoothness, and `casimirOmega_fourierMode` -/

lemma continuous_rightMulX_rotKG :
    Continuous (fun p : PhaseSpaceX × ℝ => rightMulX p.1 (rotKG p.2)) := by
  have hq_g : IsOpenQuotientMap (toG : SL(2, ℝ) → GroupG) :=
    QuotientGroup.isOpenQuotientMap_mk
  have hq_p : IsOpenQuotientMap (projX : GroupG → PhaseSpaceX) := by
    refine ⟨Quot.mk_surjective, continuous_coinduced_rng, fun U hU => ?_⟩
    rw [isOpen_coinduced]
    have hpre : projX ⁻¹' (projX '' U) = ⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) ⁻¹' U := by
      ext g
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨g', hg', hrel⟩
        have hγ : Relation.EqvGen gammaLeftRel g' g := Quot.eq.mp hrel
        have hex : ∀ a b : GroupG, Relation.EqvGen gammaLeftRel a b →
            ∃ γ : LatticeGamma, gammaToG γ * b = a := by
          intro a b hab
          induction hab with
          | rel x y h => rcases h with ⟨γ, rfl⟩; exact ⟨γ⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩
          | refl => exact ⟨1, by simp⟩
          | symm x y _ ih => rcases ih with ⟨γ, rfl⟩; exact ⟨γ⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩
          | trans x y z _ _ ih1 ih2 =>
            rcases ih1 with ⟨γ1, rfl⟩; rcases ih2 with ⟨γ2, rfl⟩
            exact ⟨γ1 * γ2, by rw [map_mul, mul_assoc]⟩
        rcases hex g' g hγ with ⟨γ', hγ'⟩
        exact ⟨γ', hγ' ▸ hg'⟩
      · rintro ⟨γ, hγ⟩
        exact ⟨gammaToG γ * g, hγ, Quot.sound ⟨γ⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩⟩
    rw [hpre]
    exact isOpen_iUnion fun γ => hU.preimage (continuous_const.mul continuous_id)
  have hq : IsOpenQuotientMap (Prod.map (projX ∘ toG : SL(2, ℝ) → PhaseSpaceX) (id : ℝ → ℝ)) :=
    (hq_p.comp hq_g).prodMap IsOpenQuotientMap.id
  rw [← hq.continuous_comp_iff]
  have hmat : Continuous (fun p : SL(2, ℝ) × ℝ => p.1 * slK p.2) := by
    refine continuous_fst.mul (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _)
    fin_cases i <;> fin_cases j
    · exact Real.continuous_cos.comp continuous_snd
    · exact Real.continuous_sin.comp continuous_snd
    · exact (Real.continuous_sin.comp continuous_snd).neg
    · exact Real.continuous_cos.comp continuous_snd
  exact continuous_coinduced_rng.comp (continuous_coinduced_rng.comp hmat)

/-- Right-`K` saturation `K₀ · K` of a compact set `K₀ ⊂ X` is compact and contains `tsupport (fourierMode d F)`. -/
lemma fourierMode_compact_support {K₀ : Set PhaseSpaceX} (hK₀ : IsCompact K₀)
    (F : SmoothCompactObs K₀) (d : ℤ) :
    ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport (fourierMode d F.toFun) ⊆ K := by
  let K : Set PhaseSpaceX :=
    (fun p : PhaseSpaceX × ℝ => rightMulX p.1 (rotKG p.2)) '' (K₀ ×ˢ Set.Icc (-Real.pi) 0)
  have hK_comp : IsCompact K :=
    (hK₀.prod isCompact_Icc).image continuous_rightMulX_rotKG
  refine ⟨K, hK_comp, ?_⟩
  intro x hx
  by_contra hxK
  let U : Set (PhaseSpaceX × ℝ) :=
    (fun p : PhaseSpaceX × ℝ => rightMulX p.1 (rotKG p.2)) ⁻¹' (tsupport F.toFun)ᶜ
  have hU_open : IsOpen U := (isClosed_tsupport F.toFun).isOpen_compl.preimage continuous_rightMulX_rotKG
  have hslice : ({x} : Set PhaseSpaceX) ×ˢ Set.Icc (0 : ℝ) Real.pi ⊆ U := by
    rintro ⟨y, θ⟩ ⟨hy, hθ⟩
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    rw [hyx]
    change rightMulX x (rotKG θ) ∉ tsupport F.toFun
    intro hmem
    have hback : rightMulX (rightMulX x (rotKG θ)) (rotKG (-θ)) = x := by
      obtain ⟨u, v, θ', hv, hx_eq⟩ := exists_iwasawa_rep x
      rw [hx_eq, rightMulX_iwasawaRaw_rotKG_eq, rightMulX_iwasawaRaw_rotKG_eq,
        add_assoc, add_neg_cancel, add_zero]
    exact hxK ⟨(rightMulX x (rotKG θ), -θ),
      ⟨F.support_subset hmem, by constructor <;> linarith [hθ.1, hθ.2]⟩, hback⟩
  obtain ⟨V, W, hV_open, _, hxV, hIccW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU_open hslice
  have hV_zero : ∀ y ∈ V, fourierMode d F.toFun y = 0 := by
    intro y hyV
    unfold fourierMode
    have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        F.toFun (rightMulX y (rotKG θ)) *
          Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hmemU : (y, θ) ∈ U := hVW ⟨hyV, hIccW hθ⟩
      have hnot : rightMulX y (rotKG θ) ∉ tsupport F.toFun := hmemU
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) hcongr,
      intervalIntegral.integral_zero, mul_zero]
  have hnot_mem : x ∉ tsupport (fourierMode d F.toFun) := by
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    have hnhds : V ∈ nhds x := hV_open.mem_nhds (hxV (Set.mem_singleton x))
    exact Filter.eventually_of_mem hnhds hV_zero
  exact hnot_mem hx

/-- Parametric `C^k` smoothness of `x ↦ ∫ φ in (0, π], G x φ` for `G` smooth on `s × ℝ`. -/
private lemma contDiffAt_parametric_intervalIntegral_pi (k : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {s : Set (ℝ × ℝ × ℝ)} (_hs : IsOpen s)
      (G : (ℝ × ℝ × ℝ) → ℝ → E),
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) (s ×ˢ Set.univ) →
      ∀ p ∈ s, ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun x => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, G x φ) p := by
  induction k with
  | zero =>
    intro E _ _ _ s hs G hG p hp
    simp only [Nat.cast_zero, contDiffAt_zero]
    refine ⟨s, hs.mem_nhds hp, fun q hq => ContinuousAt.continuousWithinAt ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs q hq
    let B := Metric.closedBall q (ε / 2)
    have hB_sub : B ⊆ s := fun y hy => hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
    have hB_comp : IsCompact (B ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
      (isCompact_closedBall q (ε / 2)).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn
      (hG.continuousOn.mono (Set.prod_mono hB_sub (Set.subset_univ _)))
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
      (F := fun x φ => G x φ) (bound := fun _ => max 0 C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds q (half_pos hε)] with x hx
      have hx' : dist x q < ε / 2 := Metric.mem_ball.mp hx
      have hxc : Continuous (fun φ : ℝ => G x φ) :=
        continuousOn_univ.mp (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun φ _ => ⟨hball (lt_trans hx' (by linarith)), Set.mem_univ _⟩))
      exact hxc.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds q (half_pos hε)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
      exact (hC (x, φ) ⟨Metric.ball_subset_closedBall hx, Set.Ioc_subset_Icc_self hφ⟩).trans
        (le_max_right _ _)
    · exact Filter.Eventually.of_forall fun φ =>
        (hG.continuousOn.continuousAt ((hs.prod isOpen_univ).mem_nhds ⟨hq, Set.mem_univ _⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)
  | succ m ih =>
    intro E _ _ _ s hs G hG p hp
    let G' : (ℝ × ℝ × ℝ) → ℝ → ((ℝ × ℝ × ℝ) →L[ℝ] E) := fun x φ =>
      (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) (x, φ)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)
    have hG'_smooth : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => G' q.1 q.2) (s ×ˢ Set.univ) := by
      have hfd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ =>
          fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) q) (s ×ˢ Set.univ) :=
        hG.fderiv_of_isOpen (hs.prod isOpen_univ) (by simp)
      have hcompL : ContDiff ℝ ∞ (fun L : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] E =>
          L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) :=
        ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) × ℝ) E).flip
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)).contDiff
      exact hcompL.comp_contDiffOn hfd
    have hI_fd : ∀ x ∈ s,
        HasFDerivAt (fun y => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, G y φ)
          (∫ φ in Set.Ioc (0 : ℝ) Real.pi, G' x φ) x := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
      let B := Metric.closedBall x (ε / 2)
      have hB_sub : B ⊆ s := fun y hy => hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
      have hB_comp : IsCompact (B ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
        (isCompact_closedBall x (ε / 2)).prod isCompact_Icc
      obtain ⟨C', hC'⟩ := hB_comp.exists_bound_of_continuousOn
        (hG'_smooth.continuousOn.mono (Set.prod_mono hB_sub (Set.subset_univ _)))
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
        (F := G) (F' := G') (bound := fun _ => max 0 C')
        (Metric.ball_mem_nhds x (half_pos hε)) ?_ ?_ ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Metric.ball_mem_nhds x (half_pos hε)] with y hy
        have hy' : dist y x < ε / 2 := Metric.mem_ball.mp hy
        exact (continuousOn_univ.mp (hG.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun φ _ => ⟨hball (lt_trans hy' (by linarith)), Set.mem_univ _⟩))).aestronglyMeasurable
      · exact (continuousOn_univ.mp (hG.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun φ _ => ⟨hx, Set.mem_univ _⟩))).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      · exact (continuousOn_univ.mp (hG'_smooth.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun φ _ => ⟨hx, Set.mem_univ _⟩))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ y hy
        exact (hC' (y, φ) ⟨Metric.ball_subset_closedBall hy, Set.Ioc_subset_Icc_self hφ⟩).trans
          (le_max_right _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _ y hy
        have hy' : dist y x < ε / 2 := Metric.mem_ball.mp hy
        have hys : y ∈ s := hball (lt_trans hy' (by linarith))
        have hdiff : HasFDerivAt (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2)
            (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) (y, φ)) (y, φ) :=
          ((hG.contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hys, Set.mem_univ _⟩)).differentiableAt
            (by simp)).hasFDerivAt
        have hinl : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (z, φ))
            (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ) y :=
          (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const φ y)
        exact hdiff.comp y hinl
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun x => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, G' x φ,
      ⟨s, hs.mem_nhds hp, hI_fd⟩, ih hs G' hG'_smooth p hp⟩

/-- General smoothness & differentiation under the `[0, π]` integral sign for `derivLeft Z`. -/
private lemma smooth_parametric_pi (H : PhaseSpaceX → ℝ → ℂ)
    (hH : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => H y q.2) q.1)
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ)) :
    IsSmoothOnX (fun x => ∫ φ in (0 : ℝ)..Real.pi, H x φ) := by
  unfold IsSmoothOnX
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have heq : Set.EqOn (iwasawaPullback (fun x => ∫ φ in (0 : ℝ)..Real.pi, H x φ))
      (fun p : ℝ × ℝ × ℝ => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, iwasawaPullback (fun y => H y φ) p)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
    rintro ⟨x, y, θ⟩ hy
    have hy' : 0 < y := hy
    dsimp only [iwasawaPullback]
    rw [dif_pos hy', intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
    rw [dif_pos hy']
  refine ContDiffOn.congr ?_ heq
  rw [contDiffOn_infty]
  intro n p hp
  exact (contDiffAt_parametric_intervalIntegral_pi n hopen
    (fun p φ => iwasawaPullback (fun y => H y φ) p) hH p hp).contDiffWithinAt

private lemma derivLeft_parametric_pi (Z : ChevalleyDir) (H : PhaseSpaceX → ℝ → ℂ)
    (hH : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => H y q.2) q.1)
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ))
    (x : PhaseSpaceX) :
    derivLeft Z (fun y => ∫ φ in (0 : ℝ)..Real.pi, H y φ) x =
      ∫ φ in (0 : ℝ)..Real.pi, derivLeft Z (fun y => H y φ) x := by
  obtain ⟨u, v, θ, hv, rfl⟩ := exists_iwasawa_rep x
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  let G : (ℝ × ℝ × ℝ) → ℝ → ℂ := fun p φ => iwasawaPullback (fun y => H y φ) p
  let G' : (ℝ × ℝ × ℝ) → ℝ → ((ℝ × ℝ × ℝ) →L[ℝ] ℂ) := fun p φ =>
    (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) (p, φ)).comp
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)
  have hG'_smooth : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => G' q.1 q.2)
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := by
    have hfd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) q)
        ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) :=
      hH.fderiv_of_isOpen (hopen.prod isOpen_univ) (by simp)
    have hcompL : ContDiff ℝ ∞ (fun L : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℂ =>
        L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)).contDiff
    exact hcompL.comp_contDiffOn hfd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (u, v, θ) hv
  have hB_comp : IsCompact (Metric.closedBall (u, v, θ) (ε / 2) ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
    (isCompact_closedBall (u, v, θ) (ε / 2)).prod isCompact_Icc
  obtain ⟨C', hC'⟩ := hB_comp.exists_bound_of_continuousOn
    (hG'_smooth.continuousOn.mono (Set.prod_mono
      (fun y hy => hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)))
      (Set.subset_univ _)))
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfd_int : HasFDerivAt (fun p => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, G p φ)
      (∫ φ in Set.Ioc (0 : ℝ) Real.pi, G' (u, v, θ) φ) (u, v, θ) := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
      (F := G) (F' := G') (bound := fun _ => max 0 C')
      (Metric.ball_mem_nhds (u, v, θ) (half_pos hε)) ?_ ?_ ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds (u, v, θ) (half_pos hε)] with y hy
      have hy' : dist y (u, v, θ) < ε / 2 := Metric.mem_ball.mp hy
      exact (continuousOn_univ.mp (hH.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun φ _ => ⟨hball (lt_trans hy' (by linarith)), Set.mem_univ _⟩))).aestronglyMeasurable
    · exact (continuousOn_univ.mp (hH.continuousOn.comp
        ((continuous_const (y := (u, v, θ))).prodMk continuous_id).continuousOn
        (fun φ _ => ⟨hv, Set.mem_univ _⟩))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · exact (continuousOn_univ.mp (hG'_smooth.continuousOn.comp
        ((continuous_const (y := (u, v, θ))).prodMk continuous_id).continuousOn
        (fun φ _ => ⟨hv, Set.mem_univ _⟩))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ y hy
      exact (hC' (y, φ) ⟨Metric.ball_subset_closedBall hy, Set.Ioc_subset_Icc_self hφ⟩).trans
        (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _ y hy
      have hy' : dist y (u, v, θ) < ε / 2 := Metric.mem_ball.mp hy
      have hys : y ∈ {p : ℝ × ℝ × ℝ | 0 < p.2.1} := hball (lt_trans hy' (by linarith))
      have hdiff : HasFDerivAt (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2)
          (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) (y, φ)) (y, φ) :=
        ((hH.contDiffAt ((hopen.prod isOpen_univ).mem_nhds ⟨hys, Set.mem_univ _⟩)).differentiableAt
          (by simp)).hasFDerivAt
      have hinl : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (z, φ))
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const φ y)
      exact hdiff.comp y hinl
  have hpb_eq : iwasawaPullback (fun y => ∫ φ in (0 : ℝ)..Real.pi, H y φ) =ᶠ[nhds (u, v, θ)]
      fun p => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, G p φ := by
    filter_upwards [hopen.mem_nhds hv] with p hp
    have hp' : 0 < p.2.1 := hp
    dsimp only [iwasawaPullback, G]
    rw [dif_pos hp', intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
    rw [dif_pos hp']
  have h1 := iwasawaPullback_derivLeft Z (fun y => ∫ φ in (0 : ℝ)..Real.pi, H y φ)
    (smooth_parametric_pi H hH) u v θ hv
  simp only [iwasawaPullback, dif_pos hv] at h1
  rw [h1, hpb_eq.fderiv_eq, hfd_int.fderiv, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hint_G' : Integrable (fun φ => G' (u, v, θ) φ) (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    (continuousOn_univ.mp (hG'_smooth.continuousOn.comp
      ((continuous_const (y := (u, v, θ))).prodMk continuous_id).continuousOn
      (fun φ _ => ⟨hv, Set.mem_univ _⟩))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have heval := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ ℂ (chevalleyIwasawaVec Z v θ)) hint_G'
  change (ContinuousLinearMap.apply ℝ ℂ (chevalleyIwasawaVec Z v θ))
      (∫ φ in Set.Ioc (0 : ℝ) Real.pi, G' (u, v, θ) φ) = _
  rw [← heval]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
  have hH_φ : IsSmoothOnX (fun y => H y φ) := by
    unfold IsSmoothOnX
    exact hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp => ⟨hp, Set.mem_univ _⟩)
  have h2 := iwasawaPullback_derivLeft Z (fun y => H y φ) hH_φ u v θ hv
  simp only [iwasawaPullback, dif_pos hv] at h2
  have hG_fd_φ : HasFDerivAt (fun p => G p φ) (G' (u, v, θ) φ) (u, v, θ) := by
    have hmem : ((u, v, θ), φ) ∈ ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := ⟨hv, Set.mem_univ _⟩
    have hdiff : HasFDerivAt (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2)
        (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => G q.1 q.2) ((u, v, θ), φ)) ((u, v, θ), φ) :=
      ((hH.contDiffAt ((hopen.prod isOpen_univ).mem_nhds hmem)).differentiableAt
        (by simp)).hasFDerivAt
    have hinl : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (z, φ))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ) (u, v, θ) :=
      (hasFDerivAt_id (𝕜 := ℝ) (u, v, θ)).prodMk (hasFDerivAt_const φ (u, v, θ))
    exact hdiff.comp (u, v, θ) hinl
  have hG_fd_φ' : HasFDerivAt (fun p => G p φ)
      (fderiv ℝ (iwasawaPullback (fun y => H y φ)) (u, v, θ)) (u, v, θ) :=
    ((hH_φ.contDiffAt (hopen.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have heq_fd : G' (u, v, θ) φ = fderiv ℝ (iwasawaPullback (fun y => H y φ)) (u, v, θ) :=
    hG_fd_φ.unique hG_fd_φ'
  change (G' (u, v, θ) φ) (chevalleyIwasawaVec Z v θ) = _
  rw [heq_fd, ← h2]

private lemma fourier_kernel_smooth {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (d : ℤ) :
    ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        iwasawaPullback (fun y => F.toFun (rightMulX y (rotKG q.2)) *
          Complex.exp (-(2 * (d : ℂ) * (q.2 : ℂ) * Complex.I))) q.1)
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := by
  have heq : Set.EqOn
      (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        iwasawaPullback (fun y => F.toFun (rightMulX y (rotKG q.2)) *
          Complex.exp (-(2 * (d : ℂ) * (q.2 : ℂ) * Complex.I))) q.1)
      (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        iwasawaPullback F.toFun (q.1.1, q.1.2.1, q.1.2.2 + q.2) *
          Complex.exp (-(2 * (d : ℂ) * (q.2 : ℂ) * Complex.I)))
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := by
    rintro ⟨⟨x, y, θ⟩, φ⟩ ⟨hy, _⟩
    have hy' : 0 < y := hy
    dsimp only [iwasawaPullback]
    rw [dif_pos hy', dif_pos hy', rightMulX_iwasawaRaw_rotKG_eq]
  refine ContDiffOn.congr ?_ heq
  have hmap : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1, q.1.2.2 + q.2))
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) :=
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).add contDiff_snd))).contDiffOn
  have h1 := F.smooth.comp hmap (fun q hq => hq.1)
  have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ =>
      Complex.exp (-(2 * (d : ℂ) * (q.2 : ℂ) * Complex.I))) :=
    Complex.contDiff_exp.comp
      (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).neg)
  exact h1.mul h2.contDiffOn

/-- Smoothness of `fourierMode d F.toFun` for any `F : SmoothCompactObs K₀`. -/
lemma fourierMode_smooth {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (d : ℤ) :
    IsSmoothOnX (fourierMode d F.toFun) := by
  have h := smooth_parametric_pi
    (fun y φ => F.toFun (rightMulX y (rotKG φ)) *
      Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)))
    (fourier_kernel_smooth F d)
  unfold IsSmoothOnX at h ⊢
  have heq : iwasawaPullback (fourierMode d F.toFun) =
      fun p => ((1 / Real.pi : ℝ) : ℂ) *
        iwasawaPullback (fun y => ∫ φ in (0 : ℝ)..Real.pi,
          F.toFun (rightMulX y (rotKG φ)) *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I))) p := by
    funext p; unfold iwasawaPullback fourierMode; split_ifs <;> simp
  rw [heq]; exact contDiffOn_const.mul h

/-! ### 5. Right-`K` Invariance of `casimirOmega` and Commutation with `fourierMode` -/

private lemma derivLeft_rightMul_rotKG (Z : ChevalleyDir) (f : PhaseSpaceX → ℂ)
    (hf : IsSmoothOnX f) (φ : ℝ) (x : PhaseSpaceX) :
    match Z with
    | .E => derivLeft .E (fun y => f (rightMulX y (rotKG φ))) x =
        ((Real.cos φ ^ 2 : ℝ) : ℂ) * derivLeft .E f (rightMulX x (rotKG φ)) -
        ((Real.sin φ ^ 2 : ℝ) : ℂ) * derivLeft .EMinus f (rightMulX x (rotKG φ)) -
        ((Real.sin (2 * φ) / 2 : ℝ) : ℂ) * derivLeft .H f (rightMulX x (rotKG φ))
    | .EMinus => derivLeft .EMinus (fun y => f (rightMulX y (rotKG φ))) x =
        -((Real.sin φ ^ 2 : ℝ) : ℂ) * derivLeft .E f (rightMulX x (rotKG φ)) +
        ((Real.cos φ ^ 2 : ℝ) : ℂ) * derivLeft .EMinus f (rightMulX x (rotKG φ)) -
        ((Real.sin (2 * φ) / 2 : ℝ) : ℂ) * derivLeft .H f (rightMulX x (rotKG φ))
    | .H => derivLeft .H (fun y => f (rightMulX y (rotKG φ))) x =
        ((Real.sin (2 * φ) : ℝ) : ℂ) * derivLeft .E f (rightMulX x (rotKG φ)) +
        ((Real.sin (2 * φ) : ℝ) : ℂ) * derivLeft .EMinus f (rightMulX x (rotKG φ)) +
        ((Real.cos (2 * φ) : ℝ) : ℂ) * derivLeft .H f (rightMulX x (rotKG φ)) := by
  obtain ⟨u, v, θ, hv, rfl⟩ := exists_iwasawa_rep x
  have hrot_eq : rightMulX (projX (iwasawaRaw ⟨⟨u, v⟩, hv⟩ θ)) (rotKG φ) =
      projX (iwasawaRaw ⟨⟨u, v⟩, hv⟩ (θ + φ)) := rightMulX_iwasawaRaw_rotKG_eq u v θ φ hv
  have hf_rot : IsSmoothOnX (fun y => f (rightMulX y (rotKG φ))) := by
    unfold IsSmoothOnX
    have heq : Set.EqOn (iwasawaPullback (fun y => f (rightMulX y (rotKG φ))))
        (fun p : ℝ × ℝ × ℝ => iwasawaPullback f (p.1, p.2.1, p.2.2 + φ))
        {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
      rintro ⟨x', y', θ'⟩ hy'
      have hy'' : 0 < y' := hy'
      dsimp only [iwasawaPullback]; rw [dif_pos hy'', dif_pos hy'', rightMulX_iwasawaRaw_rotKG_eq]
    exact (hf.comp ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add contDiff_const))).contDiffOn) (fun p hp => hp)).congr heq
  have hfd_rot : fderiv ℝ (iwasawaPullback (fun y => f (rightMulX y (rotKG φ)))) (u, v, θ) =
      fderiv ℝ (iwasawaPullback f) (u, v, θ + φ) := by
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    have hev : iwasawaPullback (fun y => f (rightMulX y (rotKG φ))) =ᶠ[nhds (u, v, θ)]
        fun p : ℝ × ℝ × ℝ => iwasawaPullback f (p.1, p.2.1, p.2.2 + φ) := by
      filter_upwards [hopen.mem_nhds hv] with p hp
      have hp' : 0 < p.2.1 := hp
      dsimp only [iwasawaPullback]; rw [dif_pos hp', dif_pos hp', rightMulX_iwasawaRaw_rotKG_eq]
    rw [hev.fderiv_eq]
    have hdiff : HasFDerivAt (iwasawaPullback f) (fderiv ℝ (iwasawaPullback f) (u, v, θ + φ)) (u, v, θ + φ) :=
      ((hf.contDiffAt (hopen.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
    have htr : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + φ))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (u, v, θ) := by
      have h1 : (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + φ)) = fun p => p + (0, 0, φ) := by
        funext ⟨a, b, c⟩; simp
      rw [h1]; exact (hasFDerivAt_id (u, v, θ)).add_const (0, 0, φ)
    exact (hdiff.comp (u, v, θ) htr).fderiv
  have hL : ∀ W : ChevalleyDir,
      derivLeft W (fun y => f (rightMulX y (rotKG φ))) (projX (iwasawaRaw ⟨⟨u, v⟩, hv⟩ θ)) =
        fderiv ℝ (iwasawaPullback f) (u, v, θ + φ) (chevalleyIwasawaVec W v θ) := by
    intro W
    have h1 := iwasawaPullback_derivLeft W (fun y => f (rightMulX y (rotKG φ))) hf_rot u v θ hv
    simp only [iwasawaPullback, dif_pos hv] at h1
    rw [h1, hfd_rot]
  have hR : ∀ W : ChevalleyDir,
      derivLeft W f (rightMulX (projX (iwasawaRaw ⟨⟨u, v⟩, hv⟩ θ)) (rotKG φ)) =
        fderiv ℝ (iwasawaPullback f) (u, v, θ + φ) (chevalleyIwasawaVec W v (θ + φ)) := by
    intro W
    rw [hrot_eq]
    have h1 := iwasawaPullback_derivLeft W f hf u v (θ + φ) hv
    simpa only [iwasawaPullback, dif_pos hv] using h1
  set L := fderiv ℝ (iwasawaPullback f) (u, v, θ + φ)
  have hlin : ∀ (c1 c2 c3 : ℝ) (w1 w2 w3 : ℝ × ℝ × ℝ),
      ((c1 : ℝ) : ℂ) * L w1 + ((c2 : ℝ) : ℂ) * L w2 + ((c3 : ℝ) : ℂ) * L w3 =
        L (c1 • w1 + c2 • w2 + c3 • w3) := by
    intro c1 c2 c3 w1 w2 w3
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Complex.real_smul]
  have hc_add : Real.cos (2 * (θ + φ)) =
      Real.cos (2 * θ) * Real.cos (2 * φ) - Real.sin (2 * θ) * Real.sin (2 * φ) := by
    rw [mul_add, Real.cos_add]
  have hs_add : Real.sin (2 * (θ + φ)) =
      Real.sin (2 * θ) * Real.cos (2 * φ) + Real.cos (2 * θ) * Real.sin (2 * φ) := by
    rw [mul_add, Real.sin_add]
  have hc2φ : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    have := Real.cos_two_mul φ; have := Real.cos_sq_add_sin_sq φ; linarith
  have hcs2φ : Real.cos (2 * φ) ^ 2 + Real.sin (2 * φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * φ)
  have hsin2_th : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul θ; have := Real.cos_sq_add_sin_sq θ; linarith
  have hcos2_th : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul θ; have := Real.cos_sq_add_sin_sq θ; linarith
  have hsin2_tp : Real.sin (θ + φ) ^ 2 = (1 - Real.cos (2 * (θ + φ))) / 2 := by
    have := Real.cos_two_mul (θ + φ); have := Real.cos_sq_add_sin_sq (θ + φ); linarith
  have hcos2_tp : Real.cos (θ + φ) ^ 2 = (1 + Real.cos (2 * (θ + φ))) / 2 := by
    have := Real.cos_two_mul (θ + φ); have := Real.cos_sq_add_sin_sq (θ + φ); linarith
  have hcs_φ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  cases Z with
  | E =>
    rw [hL .E, hR .E, hR .EMinus, hR .H]
    have heq_vec : chevalleyIwasawaVec .E v θ =
        (Real.cos φ ^ 2) • chevalleyIwasawaVec .E v (θ + φ) +
        (-(Real.sin φ ^ 2)) • chevalleyIwasawaVec .EMinus v (θ + φ) +
        (-(Real.sin (2 * φ) / 2)) • chevalleyIwasawaVec .H v (θ + φ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [chevalleyIwasawaVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · rw [hc_add, hs_add]
        linear_combination -v * Real.cos (2 * θ) * hcs2φ +
          v * (Real.cos (2 * θ) * Real.cos (2 * φ) - Real.sin (2 * θ) * Real.sin (2 * φ)) * hc2φ
      · rw [hc_add, hs_add]
        linear_combination -v * Real.sin (2 * θ) * hcs2φ +
          v * (Real.sin (2 * θ) * Real.cos (2 * φ) + Real.cos (2 * θ) * Real.sin (2 * φ)) * hc2φ
      · rw [hsin2_th, hsin2_tp, hcos2_tp, hc_add, hs_add]
        linear_combination (1 / 2 : ℝ) * Real.cos (2 * θ) * hcs2φ -
          (1 / 2 : ℝ) * hcs_φ -
          (1 / 2 : ℝ) * (Real.cos (2 * θ) * Real.cos (2 * φ) - Real.sin (2 * θ) * Real.sin (2 * φ)) * hc2φ
    rw [heq_vec, ← hlin]; simp [sub_eq_add_neg]
  | EMinus =>
    rw [hL .EMinus, hR .E, hR .EMinus, hR .H]
    have heq_vec : chevalleyIwasawaVec .EMinus v θ =
        (-(Real.sin φ ^ 2)) • chevalleyIwasawaVec .E v (θ + φ) +
        (Real.cos φ ^ 2) • chevalleyIwasawaVec .EMinus v (θ + φ) +
        (-(Real.sin (2 * φ) / 2)) • chevalleyIwasawaVec .H v (θ + φ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [chevalleyIwasawaVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · rw [hc_add, hs_add]
        linear_combination -v * Real.cos (2 * θ) * hcs2φ +
          v * (Real.cos (2 * θ) * Real.cos (2 * φ) - Real.sin (2 * θ) * Real.sin (2 * φ)) * hc2φ
      · rw [hc_add, hs_add]
        linear_combination -v * Real.sin (2 * θ) * hcs2φ +
          v * (Real.sin (2 * θ) * Real.cos (2 * φ) + Real.cos (2 * θ) * Real.sin (2 * φ)) * hc2φ
      · rw [hcos2_th, hsin2_tp, hcos2_tp, hc_add, hs_add]
        linear_combination (1 / 2 : ℝ) * Real.cos (2 * θ) * hcs2φ +
          (1 / 2 : ℝ) * hcs_φ -
          (1 / 2 : ℝ) * (Real.cos (2 * θ) * Real.cos (2 * φ) - Real.sin (2 * θ) * Real.sin (2 * φ)) * hc2φ
    rw [heq_vec, ← hlin]; simp [sub_eq_add_neg]
  | H =>
    rw [hL .H, hR .E, hR .EMinus, hR .H]
    have heq_vec : chevalleyIwasawaVec .H v θ =
        (Real.sin (2 * φ)) • chevalleyIwasawaVec .E v (θ + φ) +
        (Real.sin (2 * φ)) • chevalleyIwasawaVec .EMinus v (θ + φ) +
        (Real.cos (2 * φ)) • chevalleyIwasawaVec .H v (θ + φ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [chevalleyIwasawaVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · rw [hc_add, hs_add]; linear_combination 2 * v * Real.sin (2 * θ) * hcs2φ
      · rw [hc_add, hs_add]; linear_combination -2 * v * Real.cos (2 * θ) * hcs2φ
      · rw [hsin2_tp, hcos2_tp, hc_add, hs_add]; linear_combination -Real.sin (2 * θ) * hcs2φ
    rw [heq_vec, ← hlin]

/-- Right-`K` invariance of `casimirOmega`: `Ω (f ∘ R_{k(φ)}) = (Ω f) ∘ R_{k(φ)}`. -/
theorem casimirOmega_rightMul_rotKG (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (φ : ℝ) (x : PhaseSpaceX) :
    casimirOmega (fun y => f (rightMulX y (rotKG φ))) x =
      casimirOmega f (rightMulX x (rotKG φ)) := by
  have hE := isSmoothOnX_derivLeft .E f hf
  have hEm := isSmoothOnX_derivLeft .EMinus f hf
  have hH := isSmoothOnX_derivLeft .H f hf
  have hrot_sm : ∀ (g : PhaseSpaceX → ℂ), IsSmoothOnX g → IsSmoothOnX (fun y => g (rightMulX y (rotKG φ))) := by
    intro g hg; unfold IsSmoothOnX
    have heq : Set.EqOn (iwasawaPullback (fun y => g (rightMulX y (rotKG φ))))
        (fun p : ℝ × ℝ × ℝ => iwasawaPullback g (p.1, p.2.1, p.2.2 + φ))
        {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
      rintro ⟨x', y', θ'⟩ hy'
      have hy'' : 0 < y' := hy'
      dsimp only [iwasawaPullback]; rw [dif_pos hy'', dif_pos hy'', rightMulX_iwasawaRaw_rotKG_eq]
    exact (hg.comp ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add contDiff_const))).contDiffOn) (fun p hp => hp)).congr heq
  have hlin : ∀ (Z : ChevalleyDir) (c1 c2 c3 : ℂ) (g1 g2 g3 : PhaseSpaceX → ℂ),
      IsSmoothOnX g1 → IsSmoothOnX g2 → IsSmoothOnX g3 →
      derivLeft Z (fun y => c1 * g1 y + c2 * g2 y + c3 * g3 y) x =
        c1 * derivLeft Z g1 x + c2 * derivLeft Z g2 x + c3 * derivLeft Z g3 x := by
    intro Z c1 c2 c3 g1 g2 g3 h1 h2 h3
    have hsm : ∀ (c : ℂ) (g : PhaseSpaceX → ℂ), IsSmoothOnX g → IsSmoothOnX (fun y => c * g y) := by
      intro c g hg; unfold IsSmoothOnX
      have heq : iwasawaPullback (fun y => c * g y) = fun p => c * iwasawaPullback g p := by
        funext p; unfold iwasawaPullback; split_ifs <;> simp
      rw [heq]; exact contDiffOn_const.mul hg
    have hadd_sm : ∀ (g a : PhaseSpaceX → ℂ), IsSmoothOnX g → IsSmoothOnX a →
        IsSmoothOnX (fun y => g y + a y) := by
      intro g a hg ha; unfold IsSmoothOnX
      have heq : iwasawaPullback (fun y => g y + a y) = fun p => iwasawaPullback g p + iwasawaPullback a p := by
        funext p; unfold iwasawaPullback; split_ifs <;> simp
      rw [heq]; exact hg.add ha
    rw [derivLeft_add Z _ _ (hadd_sm _ _ (hsm c1 g1 h1) (hsm c2 g2 h2)) (hsm c3 g3 h3) x,
      derivLeft_add Z _ _ (hsm c1 g1 h1) (hsm c2 g2 h2) x,
      derivLeft_smul, derivLeft_smul, derivLeft_smul]
  have hdE : derivLeft .E (fun y => f (rightMulX y (rotKG φ))) = fun y =>
      ((Real.cos φ ^ 2 : ℝ) : ℂ) * derivLeft .E f (rightMulX y (rotKG φ)) +
      ((-Real.sin φ ^ 2 : ℝ) : ℂ) * derivLeft .EMinus f (rightMulX y (rotKG φ)) +
      ((-Real.sin (2 * φ) / 2 : ℝ) : ℂ) * derivLeft .H f (rightMulX y (rotKG φ)) := by
    funext y; have := derivLeft_rightMul_rotKG .E f hf φ y; simp [sub_eq_add_neg] at this ⊢; linear_combination this
  have hdEm : derivLeft .EMinus (fun y => f (rightMulX y (rotKG φ))) = fun y =>
      ((-Real.sin φ ^ 2 : ℝ) : ℂ) * derivLeft .E f (rightMulX y (rotKG φ)) +
      ((Real.cos φ ^ 2 : ℝ) : ℂ) * derivLeft .EMinus f (rightMulX y (rotKG φ)) +
      ((-Real.sin (2 * φ) / 2 : ℝ) : ℂ) * derivLeft .H f (rightMulX y (rotKG φ)) := by
    funext y; have := derivLeft_rightMul_rotKG .EMinus f hf φ y; simp [sub_eq_add_neg] at this ⊢; linear_combination this
  have hdH : derivLeft .H (fun y => f (rightMulX y (rotKG φ))) = fun y =>
      ((Real.sin (2 * φ) : ℝ) : ℂ) * derivLeft .E f (rightMulX y (rotKG φ)) +
      ((Real.sin (2 * φ) : ℝ) : ℂ) * derivLeft .EMinus f (rightMulX y (rotKG φ)) +
      ((Real.cos (2 * φ) : ℝ) : ℂ) * derivLeft .H f (rightMulX y (rotKG φ)) := by
    funext y; have := derivLeft_rightMul_rotKG .H f hf φ y; simp [sub_eq_add_neg] at this ⊢; linear_combination this
  unfold casimirOmega
  rw [hdH, hdEm, hdE]
  rw [hlin .H _ _ _ _ _ _ (hrot_sm _ hE) (hrot_sm _ hEm) (hrot_sm _ hH),
      hlin .E _ _ _ _ _ _ (hrot_sm _ hE) (hrot_sm _ hEm) (hrot_sm _ hH),
      hlin .EMinus _ _ _ _ _ _ (hrot_sm _ hE) (hrot_sm _ hEm) (hrot_sm _ hH)]
  rw [derivLeft_rightMul_rotKG .H _ hE φ x, derivLeft_rightMul_rotKG .H _ hEm φ x,
      derivLeft_rightMul_rotKG .H _ hH φ x,
      derivLeft_rightMul_rotKG .E _ hE φ x, derivLeft_rightMul_rotKG .E _ hEm φ x,
      derivLeft_rightMul_rotKG .E _ hH φ x,
      derivLeft_rightMul_rotKG .EMinus _ hE φ x, derivLeft_rightMul_rotKG .EMinus _ hEm φ x,
      derivLeft_rightMul_rotKG .EMinus _ hH φ x]
  have hc2 : ((Real.cos (2 * φ) : ℝ) : ℂ) = ((Real.cos φ : ℝ) : ℂ) ^ 2 - ((Real.sin φ : ℝ) : ℂ) ^ 2 := by
    have := Real.cos_two_mul φ; have := Real.cos_sq_add_sin_sq φ
    exact_mod_cast (by linarith : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2)
  have hs2 : ((Real.sin (2 * φ) : ℝ) : ℂ) = 2 * ((Real.sin φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) := by
    exact_mod_cast Real.sin_two_mul φ
  have hcs : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_one]
  rw [hc2, hs2]
  linear_combination
    ((-1 / 4 : ℂ) * derivLeft .H (derivLeft .H f) (rightMulX x (rotKG φ)) +
     (-1 / 2 : ℂ) * derivLeft .E (derivLeft .EMinus f) (rightMulX x (rotKG φ)) +
     (-1 / 2 : ℂ) * derivLeft .EMinus (derivLeft .E f) (rightMulX x (rotKG φ))) *
      (1 + ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2) * hcs

/-- **Commutation of `casimirOmega` with right-`K` Fourier projection:**
    `casimirOmega (fourierMode d F.toFun) x = fourierMode d (casimirObs F).toFun x`. -/
theorem casimirOmega_fourierMode {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (d : ℤ)
    (x : PhaseSpaceX) :
    casimirOmega (fourierMode d F.toFun) x = fourierMode d (casimirObs F).toFun x := by
  let H₁ : PhaseSpaceX → ℝ → ℂ := fun y φ =>
    F.toFun (rightMulX y (rotKG φ)) * Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I))
  have hH₁ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => H₁ y q.2) q.1)
      ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := fourier_kernel_smooth F d
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hD_ker_smooth : ∀ Z : ChevalleyDir,
      ContDiffOn ℝ ∞
        (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => derivLeft Z (fun z => H₁ z q.2) y) q.1)
        ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := by
    intro Z
    have hvec : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => chevalleyIwasawaVec Z q.1.2.1 q.1.2.2) := by
      cases Z with
      | E =>
        exact ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
          (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
            ((Real.contDiff_sin.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).pow 2))
      | EMinus =>
        exact ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
          (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
            ((Real.contDiff_cos.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).pow 2).neg)
      | H =>
        exact (((contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).mul
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))).prodMk
          ((((contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).mul
            (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))).prodMk
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
    have hfd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => H₁ y q.2) q.1) q)
        ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) :=
      hH₁.fderiv_of_isOpen (hopen.prod isOpen_univ) (by simp)
    have hcompL : ContDiff ℝ ∞ (fun L : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℂ =>
        L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)).contDiff
    have hclm := (hcompL.comp_contDiffOn hfd).clm_apply hvec.contDiffOn
    refine hclm.congr ?_
    rintro ⟨⟨u, v, θ⟩, φ⟩ ⟨hv, _⟩
    have hH₁_φ : IsSmoothOnX (fun z => H₁ z φ) :=
      hH₁.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp => ⟨hp, Set.mem_univ _⟩)
    rw [iwasawaPullback_derivLeft Z (fun z => H₁ z φ) hH₁_φ u v θ hv]
    have hmem : ((u, v, θ), φ) ∈ ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := ⟨hv, Set.mem_univ _⟩
    have hinl : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (z, φ))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ) (u, v, θ) :=
      (hasFDerivAt_id (𝕜 := ℝ) (u, v, θ)).prodMk (hasFDerivAt_const φ (u, v, θ))
    have hdiff : HasFDerivAt (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun z => H₁ z q.2) q.1)
        (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun z => H₁ z q.2) q.1) ((u, v, θ), φ))
        ((u, v, θ), φ) :=
      ((hH₁.contDiffAt ((hopen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hfd1 : HasFDerivAt (fun p => iwasawaPullback (fun z => H₁ z φ) p)
        ((fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun z => H₁ z q.2) q.1) ((u, v, θ), φ)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) (u, v, θ) := by
      simpa [Function.comp_def] using hdiff.comp (u, v, θ) hinl
    rw [hfd1.fderiv]; rfl
  have hD2 : ∀ (Z₁ Z₂ : ChevalleyDir),
      derivLeft Z₁ (derivLeft Z₂ (fourierMode d F.toFun)) x =
        ((1 / Real.pi : ℝ) : ℂ) *
          ∫ φ in (0 : ℝ)..Real.pi,
            derivLeft Z₁ (derivLeft Z₂ (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
              Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) := by
    intro Z₁ Z₂
    have hstep1 : derivLeft Z₂ (fourierMode d F.toFun) = fun y =>
        ((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, derivLeft Z₂ (fun z => H₁ z φ) y := by
      funext y
      change derivLeft Z₂ (fun z => ((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, H₁ z φ) y = _
      rw [derivLeft_smul, derivLeft_parametric_pi Z₂ H₁ hH₁ y]
    rw [hstep1, derivLeft_smul, derivLeft_parametric_pi Z₁ _ (hD_ker_smooth Z₂) x]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hmul1 : derivLeft Z₂ (fun z => H₁ z φ) = fun z =>
        Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) *
          derivLeft Z₂ (fun w => F.toFun (rightMulX w (rotKG φ))) z := by
      funext z
      have hcomm : (fun w => H₁ w φ) = fun w =>
          Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) * F.toFun (rightMulX w (rotKG φ)) :=
        funext fun w => mul_comm _ _
      rw [hcomm, derivLeft_smul]
    rw [hmul1, derivLeft_smul, mul_comm]
  have hcont2 : ∀ (Z₁ Z₂ : ChevalleyDir),
      Continuous (fun φ : ℝ =>
        derivLeft Z₁ (derivLeft Z₂ (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
          Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I))) := by
    intro Z₁ Z₂
    obtain ⟨u, v, θ, hv, hx_eq⟩ := exists_iwasawa_rep x
    have hH2 := hD_ker_smooth Z₂
    have hvec1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ => chevalleyIwasawaVec Z₁ q.1.2.1 q.1.2.2) := by
      cases Z₁ with
      | E =>
        exact ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
          (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
            ((Real.contDiff_sin.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).pow 2))
      | EMinus =>
        exact ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
          (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).mul
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))).prodMk
            ((Real.contDiff_cos.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).pow 2).neg)
      | H =>
        exact (((contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).mul
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))).prodMk
          ((((contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).mul
            (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))).prodMk
            (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
    have hfd2 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => derivLeft Z₂ (fun z => H₁ z q.2) y) q.1) q)
        ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) :=
      hH2.fderiv_of_isOpen (hopen.prod isOpen_univ) (by simp)
    have hcompL : ContDiff ℝ ∞ (fun L : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℂ =>
        L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ × ℝ) × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)).contDiff
    have hcd_all := (hcompL.comp_contDiffOn hfd2).clm_apply hvec1.contDiffOn
    have hcont_φ : Continuous (fun φ : ℝ =>
        ((fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => derivLeft Z₂ (fun z => H₁ z q.2) y) q.1)
          ((u, v, θ), φ)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ))
          (chevalleyIwasawaVec Z₁ v θ)) :=
      continuousOn_univ.mp (hcd_all.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun φ _ => ⟨hv, Set.mem_univ _⟩))
    refine hcont_φ.congr fun φ => ?_
    have hH2_φ : IsSmoothOnX (fun y => derivLeft Z₂ (fun z => H₁ z φ) y) :=
      hH2.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp => ⟨hp, Set.mem_univ _⟩)
    have hmem : ((u, v, θ), φ) ∈ ({p : ℝ × ℝ × ℝ | 0 < p.2.1} ×ˢ Set.univ) := ⟨hv, Set.mem_univ _⟩
    have hinl : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (z, φ))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ) (u, v, θ) :=
      (hasFDerivAt_id (𝕜 := ℝ) (u, v, θ)).prodMk (hasFDerivAt_const φ (u, v, θ))
    have hdiff : HasFDerivAt
        (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => derivLeft Z₂ (fun z => H₁ z q.2) y) q.1)
        (fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => derivLeft Z₂ (fun z => H₁ z q.2) y) q.1)
          ((u, v, θ), φ)) ((u, v, θ), φ) :=
      ((hH2.contDiffAt ((hopen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have hfd1 : HasFDerivAt (fun p => iwasawaPullback (fun y => derivLeft Z₂ (fun z => H₁ z φ) y) p)
        ((fderiv ℝ (fun q : (ℝ × ℝ × ℝ) × ℝ => iwasawaPullback (fun y => derivLeft Z₂ (fun z => H₁ z q.2) y) q.1)
          ((u, v, θ), φ)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) (u, v, θ) := by
      simpa [Function.comp_def] using hdiff.comp (u, v, θ) hinl
    rw [← hfd1.fderiv, ← iwasawaPullback_derivLeft Z₁ _ hH2_φ u v θ hv]
    simp only [iwasawaPullback, dif_pos hv, ← hx_eq]
    have hmul1 : derivLeft Z₂ (fun z => H₁ z φ) = fun z =>
        Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) *
          derivLeft Z₂ (fun w => F.toFun (rightMulX w (rotKG φ))) z := by
      funext z
      have hcomm : (fun w => H₁ w φ) = fun w =>
          Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) * F.toFun (rightMulX w (rotKG φ)) :=
        funext fun w => mul_comm _ _
      rw [hcomm, derivLeft_smul]
    rw [hmul1, derivLeft_smul, mul_comm]
  unfold casimirOmega
  rw [hD2 .H .H, hD2 .E .EMinus, hD2 .EMinus .E]
  have hHH := (hcont2 .H .H).intervalIntegrable (μ := volume) 0 Real.pi
  have hEEm := (hcont2 .E .EMinus).intervalIntegrable (μ := volume) 0 Real.pi
  have hEmE := (hcont2 .EMinus .E).intervalIntegrable (μ := volume) 0 Real.pi
  have hcomb :
      -(((1 / 4 : ℝ) : ℂ) * (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
          derivLeft .H (derivLeft .H (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)))) -
      ((1 / 2 : ℝ) : ℂ) * ((((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
          derivLeft .E (derivLeft .EMinus (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I))) +
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
          derivLeft .EMinus (derivLeft .E (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)))) =
      ((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
        casimirOmega (fun y => F.toFun (rightMulX y (rotKG φ))) x *
          Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) := by
    have hsum1 := intervalIntegral.integral_add hEEm hEmE
    have hmul1 := intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
      (-((1 / 4 : ℝ) : ℂ))
      (fun φ => derivLeft .H (derivLeft .H (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
        Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)))
    have hmul2 := intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
      (-((1 / 2 : ℝ) : ℂ))
      (fun φ => derivLeft .E (derivLeft .EMinus (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
        Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) +
        derivLeft .EMinus (derivLeft .E (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
        Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)))
    have hsum2 := intervalIntegral.integral_add (hHH.const_mul (-((1 / 4 : ℝ) : ℂ)))
      ((hEEm.add hEmE).const_mul (-((1 / 2 : ℝ) : ℂ)))
    have hcongr : (∫ φ in (0 : ℝ)..Real.pi,
        (-((1 / 4 : ℝ) : ℂ) * (derivLeft .H (derivLeft .H (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I))) +
         -((1 / 2 : ℝ) : ℂ) * (derivLeft .E (derivLeft .EMinus (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) +
          derivLeft .EMinus (derivLeft .E (fun y => F.toFun (rightMulX y (rotKG φ)))) x *
            Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I))))) =
      ∫ φ in (0 : ℝ)..Real.pi,
        casimirOmega (fun y => F.toFun (rightMulX y (rotKG φ))) x *
          Complex.exp (-(2 * (d : ℂ) * (φ : ℂ) * Complex.I)) :=
      intervalIntegral.integral_congr fun φ _ => by unfold casimirOmega; ring
    rw [← hcongr, hsum2, hmul1, hmul2, hsum1]; ring
  rw [hcomb]
  unfold fourierMode; congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rw [casimirOmega_rightMul_rotKG F.toFun F.smooth φ x, casimirObs_toFun]

/-! ### 6. Weighted Spectral Parseval Bounds (`specWeight_bound_K₀`, `regime1_spectral_*`) -/

/-- General Parseval + Weyl Cauchy–Schwarz lemma for `(1 + μ²)^m * ‖⟨F_d, \bar{σ}⟩‖`. -/
private lemma spectral_pow_lintegral_bound
    (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    {K₀ : Set PhaseSpaceX} (hK₀ : IsCompact K₀)
    (F : SmoothCompactObs K₀) (d : ℤ) (m : ℕ) :
    let G : SmoothCompactObs K₀ := (oneAddCasimirSqObs)^[m] F
    ∀ (B : ℝ), 0 ≤ B → (∀ x, ‖fourierMode d G.toFun x‖ ≤ B) →
      (∫⁻ σ, ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (1 + (inp.specKind d σ).mu ^ 2) ^ m *
          (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))
        ∂(inp.specMeas d)) ≤
      ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp) * B) := by
  intro G B hB hB_bd
  haveI : IsProbabilityMeasure liouvilleMeasure :=
    RealCasimirBridge.isProbabilityMeasure_liouvilleMeasure
  have hibp_iter : ∀ (n : ℕ) (H : SmoothCompactObs K₀) (σ : inp.SpecIdx d),
      ∫ x, fourierMode d (((oneAddCasimirSqObs)^[n] H).toFun) x * inp.specFun d σ x ∂liouvilleMeasure =
        (((1 + (inp.specKind d σ).mu ^ 2) ^ n : ℝ) : ℂ) *
          ∫ x, fourierMode d H.toFun x * inp.specFun d σ x ∂liouvilleMeasure := by
    intro n
    induction n with
    | zero => intro H σ; simp
    | succ k ih =>
      intro H σ
      rw [Function.iterate_succ_apply, ih (oneAddCasimirSqObs H) σ]
      have hstep : ∫ x, fourierMode d (oneAddCasimirSqObs H).toFun x * inp.specFun d σ x ∂liouvilleMeasure =
          (((1 + (inp.specKind d σ).mu ^ 2 : ℝ) : ℂ)) *
            ∫ x, fourierMode d H.toFun x * inp.specFun d σ x ∂liouvilleMeasure := by
        have hfm_add : ∀ x, fourierMode d (oneAddCasimirSqObs H).toFun x =
            fourierMode d H.toFun x + fourierMode d (casimirObs (casimirObs H)).toFun x := by
          intro x; unfold oneAddCasimirSqObs addObs fourierMode
          have h1 : Continuous (fun θ : ℝ => H.toFun (rightMulX x (rotKG θ)) *
              Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) :=
            (H.continuous_toFun.comp (continuous_rightMulX_rotKG.comp (continuous_const.prodMk continuous_id))).mul
              (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))
          have h2 : Continuous (fun θ : ℝ => (casimirObs (casimirObs H)).toFun (rightMulX x (rotKG θ)) *
              Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) :=
            ((casimirObs (casimirObs H)).continuous_toFun.comp
              (continuous_rightMulX_rotKG.comp (continuous_const.prodMk continuous_id))).mul
              (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))
          have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
              (H.toFun (rightMulX x (rotKG θ)) + (casimirObs (casimirObs H)).toFun (rightMulX x (rotKG θ))) *
                Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) =
            (∫ θ in (0 : ℝ)..Real.pi,
              H.toFun (rightMulX x (rotKG θ)) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) +
            (∫ θ in (0 : ℝ)..Real.pi,
              (casimirObs (casimirObs H)).toFun (rightMulX x (rotKG θ)) *
                Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) := by
            rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
            refine intervalIntegral.integral_congr fun θ _ => by ring
          rw [hcongr, mul_add]
        have hint_fm : ∀ (A : SmoothCompactObs K₀),
            Integrable (fun x => fourierMode d A.toFun x * inp.specFun d σ x) liouvilleMeasure := by
          intro A
          obtain ⟨K, hK, hsupp⟩ := fourierMode_compact_support hK₀ A d
          have hcont : Continuous (fun x => fourierMode d A.toFun x * inp.specFun d σ x) :=
            (RealOperators.continuous_fourierMode d A.toFun A.continuous_toFun).mul
              (isSmoothOnX_continuous _ (inp.specFun_smooth d σ))
          obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
          refine Integrable.of_bound hcont.aestronglyMeasurable (max 0 M)
            (Filter.Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ K
          · exact (hM x hx).trans (le_max_right _ _)
          · have h0 : fourierMode d A.toFun x = 0 :=
              image_eq_zero_of_notMem_tsupport (fun hm => hx (hsupp hm))
            simp [h0]
        have h1 : (fun x => fourierMode d (oneAddCasimirSqObs H).toFun x * inp.specFun d σ x) =
            fun x => fourierMode d H.toFun x * inp.specFun d σ x +
              fourierMode d (casimirObs (casimirObs H)).toFun x * inp.specFun d σ x :=
          funext fun x => by rw [hfm_add x, add_mul]
        rw [h1, integral_add (hint_fm H) (hint_fm (casimirObs (casimirObs H)))]
        have h2 : ∫ x, fourierMode d (casimirObs (casimirObs H)).toFun x * inp.specFun d σ x ∂liouvilleMeasure =
            (((inp.specKind d σ).mu : ℝ) : ℂ) *
              ∫ x, fourierMode d (casimirObs H).toFun x * inp.specFun d σ x ∂liouvilleMeasure := by
          have hcm : (fun x => fourierMode d (casimirObs (casimirObs H)).toFun x * inp.specFun d σ x) =
              fun x => casimirOmega (fourierMode d (casimirObs H).toFun) x * inp.specFun d σ x :=
            funext fun x => by rw [casimirOmega_fourierMode]
          rw [hcm]
          exact h_ibp (fourierMode d (casimirObs H).toFun) d σ
            (fourierMode_smooth (casimirObs H) d) (fourierMode_compact_support hK₀ (casimirObs H) d)
        have h3 : ∫ x, fourierMode d (casimirObs H).toFun x * inp.specFun d σ x ∂liouvilleMeasure =
            (((inp.specKind d σ).mu : ℝ) : ℂ) *
              ∫ x, fourierMode d H.toFun x * inp.specFun d σ x ∂liouvilleMeasure := by
          have hcm : (fun x => fourierMode d (casimirObs H).toFun x * inp.specFun d σ x) =
              fun x => casimirOmega (fourierMode d H.toFun) x * inp.specFun d σ x :=
            funext fun x => by rw [casimirOmega_fourierMode]
          rw [hcm]
          exact h_ibp (fourierMode d H.toFun) d σ
            (fourierMode_smooth H d) (fourierMode_compact_support hK₀ H d)
        rw [h2, h3]; push_cast; ring
      rw [hstep, pow_succ]; push_cast; ring
  have hnorm_eq : ∀ σ : inp.SpecIdx d,
      ‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
        (1 + (inp.specKind d σ).mu ^ 2) ^ m =
      ‖∫ x, fourierMode d G.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ := by
    intro σ
    rw [hibp_iter m F σ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  let f1 : inp.SpecIdx d → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal ‖∫ x, fourierMode d G.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖
  let f2 : inp.SpecIdx d → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal ((2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))
  have hf1_meas : AEMeasurable f1 (inp.specMeas d) :=
    (ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp
      (inp.specPair_measurable d (fourierMode d G.toFun) (fourierMode_smooth G d)
        (fourierMode_compact_support hK₀ G d)))).aemeasurable
  have hf2_meas : AEMeasurable f2 (inp.specMeas d) := by
    have hmu := inp.specMu_measurable d
    have hcont : Continuous (fun μ : ℝ => (2 + |μ| + |(d : ℝ)|) ^ (-2 : ℤ)) :=
      (continuous_const.add continuous_abs |>.add continuous_const).zpow₀ (-2)
        (fun μ => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 + |μ| + |(d : ℝ)|)))
    exact (ENNReal.continuous_ofReal.measurable.comp (hcont.measurable.comp hmu)).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (p := (2 : ℝ)) (q := (2 : ℝ)) (inp.specMeas d)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hf1_meas hf2_meas
  have hL2_G : (∫⁻ σ, f1 σ ^ (2 : ℝ) ∂(inp.specMeas d)) ≤ ENNReal.ofReal (B ^ 2) := by
    have hsq : ∀ σ, f1 σ ^ (2 : ℝ) =
        ENNReal.ofReal (‖∫ x, fourierMode d G.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ ^ 2) := by
      intro σ; dsimp [f1]
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; exact Real.rpow_two _
    simp_rw [hsq]
    have hpi := inp.parseval_isometry (fourierMode d G.toFun) d (fourierMode_smooth G d)
      (RealCasimirBridge.fourierMode_hasWeight d G.toFun G.continuous_toFun)
      (fourierMode_compact_support hK₀ G d)
    refine hpi.trans (ENNReal.ofReal_le_ofReal ?_)
    have hint_sq : Integrable (fun x => ‖fourierMode d G.toFun x‖ ^ 2) liouvilleMeasure :=
      Integrable.of_bound ((RealOperators.continuous_fourierMode d G.toFun G.continuous_toFun).norm.pow 2).aestronglyMeasurable
        (B ^ 2) (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hB_bd x) 2)
    calc ∫ x, ‖fourierMode d G.toFun x‖ ^ 2 ∂liouvilleMeasure
        ≤ ∫ _x : PhaseSpaceX, B ^ 2 ∂liouvilleMeasure :=
          integral_mono hint_sq (integrable_const _) fun x =>
            pow_le_pow_left₀ (norm_nonneg _) (hB_bd x) 2
      _ = B ^ 2 := by simp
  have hL2_W : (∫⁻ σ, f2 σ ^ (2 : ℝ) ∂(inp.specMeas d)) ≤ ENNReal.ofReal (RealSpectral.weylTailConst inp) := by
    have hsq : ∀ σ, f2 σ ^ (2 : ℝ) =
        ENNReal.ofReal ((2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-4 : ℤ)) := by
      intro σ; dsimp [f2]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [Real.rpow_two, ← zpow_natCast _ 2, ← zpow_mul]; norm_num
    simp_rw [hsq]
    exact RealSpectral.weyl_tail_proved inp d
  have hlhs_eq : (∫⁻ σ, ENNReal.ofReal
      (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
        (1 + (inp.specKind d σ).mu ^ 2) ^ m *
        (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) ∂(inp.specMeas d)) =
      ∫⁻ σ, (f1 * f2) σ ∂(inp.specMeas d) := by
    congr 1; funext σ
    rw [hnorm_eq σ, ENNReal.ofReal_mul (norm_nonneg _)]; rfl
  rw [hlhs_eq]
  calc ∫⁻ σ, (f1 * f2) σ ∂(inp.specMeas d)
      ≤ (∫⁻ σ, f1 σ ^ (2 : ℝ) ∂(inp.specMeas d)) ^ (1 / (2 : ℝ)) *
        (∫⁻ σ, f2 σ ^ (2 : ℝ) ∂(inp.specMeas d)) ^ (1 / (2 : ℝ)) := hholder
    _ ≤ (ENNReal.ofReal (B ^ 2)) ^ (1 / (2 : ℝ)) *
        (ENNReal.ofReal (RealSpectral.weylTailConst inp)) ^ (1 / (2 : ℝ)) := by gcongr
    _ = ENNReal.ofReal B * ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (RealSpectral.weylTailConst_pos inp).le (by norm_num),
              ← Real.sqrt_eq_rpow, Real.sqrt_sq hB, ← Real.sqrt_eq_rpow]
    _ = ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp) * B) := by
          rw [← ENNReal.ofReal_mul hB, mul_comm]

/-- **Regime 2 spectral weight bound (`specWeight_bound` for both `MaassRepData` and `HoloRepData`):** -/
theorem specWeight_bound_K₀ (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SmoothCompactObs K₀) (d : ℤ),
      (∫⁻ σ, ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ 5) ∂(inp.specMeas d)) ≤
        ENNReal.ofReal (C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F) := by
  obtain ⟨C₂, hC₂, hdec₂⟩ := RealCasimirBridge.fourierMode_norm_decay K₀ 2
  obtain ⟨C₉, hC₉, hdec₉⟩ := RealCasimirBridge.fourierMode_norm_decay K₀ 9
  let C : ℝ := 2048 * Real.sqrt (RealSpectral.weylTailConst inp) * (81 * C₂ + C₉)
  have hC_pos : 0 < C := by
    have := Real.sqrt_pos.mpr (RealSpectral.weylTailConst_pos inp); dsimp [C]; positivity
  refine ⟨C, hC_pos, fun F d => ?_⟩
  have hpoly : ∀ μ : ℝ,
      (2 + |μ| + |(d : ℝ)|) ^ 5 ≤
        2048 * ((1 + μ ^ 2) ^ 4 + (1 + |(d : ℝ)|) ^ 7) *
          (2 + |μ| + |(d : ℝ)|) ^ (-2 : ℤ) := by
    intro μ
    set U : ℝ := 2 + |μ| + |(d : ℝ)|
    have hU_pos : 0 < U := by dsimp [U]; positivity
    have hsplit : U ^ 5 = U ^ 7 * U ^ (-2 : ℤ) := by
      rw [← zpow_natCast U 5, ← zpow_natCast U 7, ← zpow_add₀ hU_pos.ne']
      norm_num
    rw [hsplit]; gcongr
    have h1 : (1 + |μ|) ^ 2 ≤ 2 * (1 + μ ^ 2) := by nlinarith [sq_abs μ, sq_nonneg (|μ| - 1)]
    have h1_8 : (1 + |μ|) ^ 7 ≤ 16 * (1 + μ ^ 2) ^ 4 := by
      have h1a : (1 + |μ|) ^ 7 ≤ (1 + |μ|) ^ 8 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg μ]) (by norm_num)
      have h1c : ((1 + |μ|) ^ 2) ^ 4 ≤ (2 * (1 + μ ^ 2)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      linarith [show (1 + |μ|) ^ 8 = ((1 + |μ|) ^ 2) ^ 4 by ring,
                show (2 * (1 + μ ^ 2)) ^ 4 = 16 * (1 + μ ^ 2) ^ 4 by ring]
    have hmax : U ≤ 2 * max (1 + |μ|) (1 + |(d : ℝ)|) := by
      dsimp [U]; linarith [le_max_left (1 + |μ|) (1 + |(d : ℝ)|), le_max_right (1 + |μ|) (1 + |(d : ℝ)|)]
    have hpow7 : U ^ 7 ≤ 128 * ((1 + |μ|) ^ 7 + (1 + |(d : ℝ)|) ^ 7) := by
      have h7 := pow_le_pow_left₀ hU_pos.le hmax 7
      have hm7 : (max (1 + |μ|) (1 + |(d : ℝ)|)) ^ 7 ≤ (1 + |μ|) ^ 7 + (1 + |(d : ℝ)|) ^ 7 := by
        rcases le_total (1 + |μ|) (1 + |(d : ℝ)|) with hle | hle
        · rw [max_eq_right hle]; linarith [show (0 : ℝ) ≤ (1 + |μ|) ^ 7 by positivity]
        · rw [max_eq_left hle]; linarith [show (0 : ℝ) ≤ (1 + |(d : ℝ)|) ^ 7 by positivity]
      linarith [show (2 * max (1 + |μ|) (1 + |(d : ℝ)|)) ^ 7 = 128 * (max (1 + |μ|) (1 + |(d : ℝ)|)) ^ 7 by ring]
    have : (0 : ℝ) ≤ (1 + |(d : ℝ)|) ^ 7 := by positivity
    linarith
  let G4 : SmoothCompactObs K₀ := (oneAddCasimirSqObs)^[4] F
  have hnorm_G4 : normC K₀ 2 G4 ≤ 81 * normC K₀ 30 F := by
    have h1 : normC K₀ 2 G4 ≤ 3 * normC K₀ 6 ((oneAddCasimirSqObs)^[3] F) :=
      normC_oneAddCasimirSqObs 2 ((oneAddCasimirSqObs)^[3] F)
    have h2 : normC K₀ 6 ((oneAddCasimirSqObs)^[3] F) ≤ 3 * normC K₀ 10 ((oneAddCasimirSqObs)^[2] F) :=
      normC_oneAddCasimirSqObs 6 ((oneAddCasimirSqObs)^[2] F)
    have h3 : normC K₀ 10 ((oneAddCasimirSqObs)^[2] F) ≤ 3 * normC K₀ 14 (oneAddCasimirSqObs F) :=
      normC_oneAddCasimirSqObs 10 (oneAddCasimirSqObs F)
    have h4 : normC K₀ 14 (oneAddCasimirSqObs F) ≤ 3 * normC K₀ 18 F :=
      normC_oneAddCasimirSqObs 14 F
    have h5 : normC K₀ 18 F ≤ normC K₀ 30 F := normC_mono K₀ F (by norm_num)
    linarith
  have hB4 : ∀ x, ‖fourierMode d G4.toFun x‖ ≤
      81 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F := fun x => by
    calc ‖fourierMode d G4.toFun x‖
        ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 G4 := hdec₂ G4 d x
      _ ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (81 * normC K₀ 30 F) := by gcongr
      _ = 81 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F := by ring
  have hB0 : ∀ x, ‖fourierMode d F.toFun x‖ ≤
      C₉ * (1 + |(d : ℝ)|) ^ (-9 : ℤ) * normC K₀ 30 F := fun x => by
    calc ‖fourierMode d F.toFun x‖
        ≤ C₉ * (1 + |(d : ℝ)|) ^ (-9 : ℤ) * normC K₀ 9 F := hdec₉ F d x
      _ ≤ C₉ * (1 + |(d : ℝ)|) ^ (-9 : ℤ) * normC K₀ 30 F := by
          gcongr; exact normC_mono K₀ F (by norm_num)
  have hS4 := spectral_pow_lintegral_bound inp h_ibp hK₀ F d 4
    (81 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F)
    (by have := normC_nonneg K₀ 30 F; positivity) hB4
  have hS0 := spectral_pow_lintegral_bound inp h_ibp hK₀ F d 0
    (C₉ * (1 + |(d : ℝ)|) ^ (-9 : ℤ) * normC K₀ 30 F)
    (by have := normC_nonneg K₀ 30 F; positivity) hB0
  have hpt_enn : ∀ σ : inp.SpecIdx d,
      ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ 5) ≤
      ENNReal.ofReal 2048 * (
        ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
            (1 + (inp.specKind d σ).mu ^ 2) ^ 4 *
            (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) +
        ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 7) *
          ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + (inp.specKind d σ).mu ^ 2) ^ 0 *
              (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))) := by
    intro σ
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_left (hpoly (inp.specKind d σ).mu)
      (norm_nonneg (∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure))
    simpa [pow_zero, mul_one, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hm1 : AEMeasurable (fun σ : inp.SpecIdx d =>
      ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (1 + (inp.specKind d σ).mu ^ 2) ^ 4 *
          (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))) (inp.specMeas d) := by
    have h1 := continuous_norm.measurable.comp (inp.specPair_measurable d (fourierMode d F.toFun)
      (fourierMode_smooth F d) (fourierMode_compact_support hK₀ F d))
    have h2 : Measurable (fun σ : inp.SpecIdx d => (1 + (inp.specKind d σ).mu ^ 2) ^ 4) :=
      ((measurable_const.add ((inp.specMu_measurable d).pow_const 2)).pow_const 4)
    have h3 : Measurable (fun σ : inp.SpecIdx d => (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) :=
      ((continuous_const.add continuous_abs |>.add continuous_const).zpow₀ (-2)
        (fun μ => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 + |μ| + |(d : ℝ)|)))).measurable.comp
        (inp.specMu_measurable d)
    exact (ENNReal.continuous_ofReal.measurable.comp ((h1.mul h2).mul h3)).aemeasurable
  have hd_pow : (1 + |(d : ℝ)|) ^ 7 * (1 + |(d : ℝ)|) ^ (-9 : ℤ) = (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
    have hpos : (0 : ℝ) < 1 + |(d : ℝ)| := by positivity
    rw [← zpow_natCast (1 + |(d : ℝ)|) 7, ← zpow_add₀ hpos.ne']; norm_num
  calc (∫⁻ σ, ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
            (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ 5) ∂(inp.specMeas d))
      ≤ ∫⁻ σ, ENNReal.ofReal 2048 * (
          ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + (inp.specKind d σ).mu ^ 2) ^ 4 *
              (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) +
          ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 7) *
            ENNReal.ofReal
              (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
                (1 + (inp.specKind d σ).mu ^ 2) ^ 0 *
                (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))) ∂(inp.specMeas d) :=
        lintegral_mono hpt_enn
    _ = ENNReal.ofReal 2048 * (
          (∫⁻ σ, ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + (inp.specKind d σ).mu ^ 2) ^ 4 *
              (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) ∂(inp.specMeas d)) +
          ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 7) *
            (∫⁻ σ, ENNReal.ofReal
              (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
                (1 + (inp.specKind d σ).mu ^ 2) ^ 0 *
                (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) ∂(inp.specMeas d))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 2048 * (
          ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp) * (81 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F)) +
          ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 7) *
            ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp) * (C₉ * (1 + |(d : ℝ)|) ^ (-9 : ℤ) * normC K₀ 30 F))) := by
        gcongr
    _ = ENNReal.ofReal (C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F) := by
        rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by have := normC_nonneg K₀ 30 F; positivity)
              (by have := normC_nonneg K₀ 30 F; positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; dsimp [C]
        calc 2048 * (Real.sqrt (RealSpectral.weylTailConst inp) * (81 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F) +
              (1 + |(d : ℝ)|) ^ 7 * (Real.sqrt (RealSpectral.weylTailConst inp) * (C₉ * (1 + |(d : ℝ)|) ^ (-9 : ℤ) * normC K₀ 30 F)))
            = 2048 * Real.sqrt (RealSpectral.weylTailConst inp) * (81 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) +
                C₉ * ((1 + |(d : ℝ)|) ^ 7 * (1 + |(d : ℝ)|) ^ (-9 : ℤ))) * normC K₀ 30 F := by ring
          _ = 2048 * Real.sqrt (RealSpectral.weylTailConst inp) * (81 * C₂ + C₉) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 30 F := by
                rw [hd_pow]; ring

/-- Helper for Regime 1: bounds `∫⁻ σ, ‖⟨F_d, \bar{σ}⟩‖ * (1 + |μ|)^2 dσ ≤ C * (1 + |d|)^{-2} * normC K₀ 10 F`. -/
theorem regime1_weight_bound_K₀ (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SmoothCompactObs K₀) (d : ℤ),
      (∫⁻ σ, ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (1 + |(inp.specKind d σ).mu|) ^ 2) ∂(inp.specMeas d)) ≤
        ENNReal.ofReal (C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) := by
  obtain ⟨C₂, hC₂, hdec₂⟩ := RealCasimirBridge.fourierMode_norm_decay K₀ 2
  obtain ⟨C₄, hC₄, hdec₄⟩ := RealCasimirBridge.fourierMode_norm_decay K₀ 4
  let C : ℝ := 16 * Real.sqrt (RealSpectral.weylTailConst inp) * (9 * C₂ + 3 * C₄)
  have hC_pos : 0 < C := by
    have := Real.sqrt_pos.mpr (RealSpectral.weylTailConst_pos inp); dsimp [C]; positivity
  refine ⟨C, hC_pos, fun F d => ?_⟩
  have hpoly : ∀ μ : ℝ,
      (1 + |μ|) ^ 2 ≤
        16 * ((1 + μ ^ 2) ^ 2 + (1 + |(d : ℝ)|) ^ 2 * (1 + μ ^ 2)) *
          (2 + |μ| + |(d : ℝ)|) ^ (-2 : ℤ) := by
    intro μ
    set U : ℝ := 2 + |μ| + |(d : ℝ)|
    have hU_pos : 0 < U := by dsimp [U]; positivity
    have hU_sq : U ^ 2 ≤ 2 * (1 + |μ|) ^ 2 + 2 * (1 + |(d : ℝ)|) ^ 2 := by
      dsimp [U]; nlinarith [sq_nonneg ((1 + |μ|) - (1 + |(d : ℝ)|))]
    have h1 : (1 + |μ|) ^ 2 ≤ 2 * (1 + μ ^ 2) := by nlinarith [sq_abs μ, sq_nonneg (|μ| - 1)]
    have hprod : (1 + |μ|) ^ 2 * U ^ 2 ≤ 16 * ((1 + μ ^ 2) ^ 2 + (1 + |(d : ℝ)|) ^ 2 * (1 + μ ^ 2)) := by
      have h1sq : (1 + |μ|) ^ 4 ≤ 4 * (1 + μ ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (2 * (1 + μ ^ 2)) ^ 2 = 4 * (1 + μ ^ 2) ^ 2 by ring]
      have h2prod : (1 + |μ|) ^ 2 * (1 + |(d : ℝ)|) ^ 2 ≤ 2 * ((1 + |(d : ℝ)|) ^ 2 * (1 + μ ^ 2)) := by
        have : (0 : ℝ) ≤ (1 + |(d : ℝ)|) ^ 2 := by positivity
        nlinarith
      nlinarith [sq_nonneg (1 + |μ|)]
    have hsplit : (1 + |μ|) ^ 2 = ((1 + |μ|) ^ 2 * U ^ 2) * U ^ (-2 : ℤ) := by
      have hinv : U ^ 2 * U ^ (-2 : ℤ) = 1 := by
        rw [← zpow_natCast U 2, ← zpow_add₀ hU_pos.ne']; simp
      rw [mul_assoc, hinv, mul_one]
    rw [hsplit]; gcongr
  let G2 : SmoothCompactObs K₀ := (oneAddCasimirSqObs)^[2] F
  let G1 : SmoothCompactObs K₀ := (oneAddCasimirSqObs)^[1] F
  have hB2 : ∀ x, ‖fourierMode d G2.toFun x‖ ≤
      9 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F := fun x => by
    have hn : normC K₀ 2 G2 ≤ 9 * normC K₀ 10 F := by
      have h1 : normC K₀ 2 G2 ≤ 3 * normC K₀ 6 (oneAddCasimirSqObs F) :=
        normC_oneAddCasimirSqObs 2 (oneAddCasimirSqObs F)
      have h2 : normC K₀ 6 (oneAddCasimirSqObs F) ≤ 3 * normC K₀ 10 F :=
        normC_oneAddCasimirSqObs 6 F
      linarith
    calc ‖fourierMode d G2.toFun x‖
        ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 G2 := hdec₂ G2 d x
      _ ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (9 * normC K₀ 10 F) := by gcongr
      _ = 9 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F := by ring
  have hB1 : ∀ x, ‖fourierMode d G1.toFun x‖ ≤
      3 * C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * normC K₀ 10 F := fun x => by
    have hn : normC K₀ 4 G1 ≤ 3 * normC K₀ 10 F := by
      have h1 : normC K₀ 4 G1 ≤ 3 * normC K₀ 8 F := normC_oneAddCasimirSqObs 4 F
      have h2 : normC K₀ 8 F ≤ normC K₀ 10 F := normC_mono K₀ F (by norm_num)
      linarith
    calc ‖fourierMode d G1.toFun x‖
        ≤ C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * normC K₀ 4 G1 := hdec₄ G1 d x
      _ ≤ C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * (3 * normC K₀ 10 F) := by gcongr
      _ = 3 * C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * normC K₀ 10 F := by ring
  have hS2 := spectral_pow_lintegral_bound inp h_ibp hK₀ F d 2
    (9 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F)
    (by have := normC_nonneg K₀ 10 F; positivity) hB2
  have hS1 := spectral_pow_lintegral_bound inp h_ibp hK₀ F d 1
    (3 * C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * normC K₀ 10 F)
    (by have := normC_nonneg K₀ 10 F; positivity) hB1
  have hpt_enn : ∀ σ : inp.SpecIdx d,
      ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (1 + |(inp.specKind d σ).mu|) ^ 2) ≤
      ENNReal.ofReal 16 * (
        ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
            (1 + (inp.specKind d σ).mu ^ 2) ^ 2 *
            (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) +
        ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 2) *
          ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + (inp.specKind d σ).mu ^ 2) ^ 1 *
              (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))) := by
    intro σ
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_left (hpoly (inp.specKind d σ).mu)
      (norm_nonneg (∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure))
    simpa [pow_one, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hm1 : AEMeasurable (fun σ : inp.SpecIdx d =>
      ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
          (1 + (inp.specKind d σ).mu ^ 2) ^ 2 *
          (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))) (inp.specMeas d) := by
    have h1 := continuous_norm.measurable.comp (inp.specPair_measurable d (fourierMode d F.toFun)
      (fourierMode_smooth F d) (fourierMode_compact_support hK₀ F d))
    have h2 : Measurable (fun σ : inp.SpecIdx d => (1 + (inp.specKind d σ).mu ^ 2) ^ 2) :=
      ((measurable_const.add ((inp.specMu_measurable d).pow_const 2)).pow_const 2)
    have h3 : Measurable (fun σ : inp.SpecIdx d => (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) :=
      ((continuous_const.add continuous_abs |>.add continuous_const).zpow₀ (-2)
        (fun μ => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 + |μ| + |(d : ℝ)|)))).measurable.comp
        (inp.specMu_measurable d)
    exact (ENNReal.continuous_ofReal.measurable.comp ((h1.mul h2).mul h3)).aemeasurable
  have hd_pow : (1 + |(d : ℝ)|) ^ 2 * (1 + |(d : ℝ)|) ^ (-4 : ℤ) = (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
    have hpos : (0 : ℝ) < 1 + |(d : ℝ)| := by positivity
    rw [← zpow_natCast (1 + |(d : ℝ)|) 2, ← zpow_add₀ hpos.ne']; norm_num
  calc (∫⁻ σ, ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
            (1 + |(inp.specKind d σ).mu|) ^ 2) ∂(inp.specMeas d))
      ≤ ∫⁻ σ, ENNReal.ofReal 16 * (
          ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + (inp.specKind d σ).mu ^ 2) ^ 2 *
              (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) +
          ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 2) *
            ENNReal.ofReal
              (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
                (1 + (inp.specKind d σ).mu ^ 2) ^ 1 *
                (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ))) ∂(inp.specMeas d) :=
        lintegral_mono hpt_enn
    _ = ENNReal.ofReal 16 * (
          (∫⁻ σ, ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + (inp.specKind d σ).mu ^ 2) ^ 2 *
              (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) ∂(inp.specMeas d)) +
          ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 2) *
            (∫⁻ σ, ENNReal.ofReal
              (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
                (1 + (inp.specKind d σ).mu ^ 2) ^ 1 *
                (2 + |(inp.specKind d σ).mu| + |(d : ℝ)|) ^ (-2 : ℤ)) ∂(inp.specMeas d))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 16 * (
          ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp) * (9 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F)) +
          ENNReal.ofReal ((1 + |(d : ℝ)|) ^ 2) *
            ENNReal.ofReal (Real.sqrt (RealSpectral.weylTailConst inp) * (3 * C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * normC K₀ 10 F))) := by
        gcongr
    _ = ENNReal.ofReal (C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) := by
        rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by have := normC_nonneg K₀ 10 F; positivity)
              (by have := normC_nonneg K₀ 10 F; positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; dsimp [C]
        calc 16 * (Real.sqrt (RealSpectral.weylTailConst inp) * (9 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) +
              (1 + |(d : ℝ)|) ^ 2 * (Real.sqrt (RealSpectral.weylTailConst inp) * (3 * C₄ * (1 + |(d : ℝ)|) ^ (-4 : ℤ) * normC K₀ 10 F)))
            = 16 * Real.sqrt (RealSpectral.weylTailConst inp) * (9 * C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) +
                3 * C₄ * ((1 + |(d : ℝ)|) ^ 2 * (1 + |(d : ℝ)|) ^ (-4 : ℤ))) * normC K₀ 10 F := by ring
          _ = 16 * Real.sqrt (RealSpectral.weylTailConst inp) * (9 * C₂ + 3 * C₄) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F := by
                rw [hd_pow]; ring

/-- **Proposition 2.2 (`regime1_spectral` for Hecke–Maass representations):** -/
theorem regime1_spectral_maass (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀)
    (hpars : ∀ (F : SmoothCompactObs K₀) (φ : HeckeMaassForm) (d k : ℤ),
      ENNReal.ofReal ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) -
          (if d = 0 then mF F else 0)‖ ≤
        ∫⁻ σ, ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
           ‖RealSpectral.maassPeriod inp φ d σ k‖) ∂(inp.specMeas d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : HeckeMaassForm) (F : SmoothCompactObs K₀) (d k : ℤ),
      ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) - (if d = 0 then mF F else 0)‖ ≤
        C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F *
          (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero) := by
  obtain ⟨C₁, hC₁, hlem⟩ := RealSpectral.lemma_2_1_maass_triple_bound inp
  obtain ⟨C₂, hC₂, hwt⟩ := regime1_weight_bound_K₀ inp h_ibp K₀ hK₀
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun φ F d k => ?_⟩
  have hlog_pos : 0 < Real.log φ.t := Real.log_pos (by linarith [φ.ht])
  have hL_pos : 0 < inp.L_ad_maass φ := inp.L_ad_maass_pos φ
  set fac : ℝ := C₁ * (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero)
  have hfac_nn : 0 ≤ fac := by dsimp [fac]; positivity
  have hlint : ENNReal.ofReal ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) -
      (if d = 0 then mF F else 0)‖ ≤
      ENNReal.ofReal (fac * (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F)) := by
    calc ENNReal.ofReal ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) -
            (if d = 0 then mF F else 0)‖
        ≤ ∫⁻ σ, ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
             ‖RealSpectral.maassPeriod inp φ d σ k‖) ∂(inp.specMeas d) :=
          hpars F φ d k
      _ ≤ ∫⁻ σ, ENNReal.ofReal fac * ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + |(inp.specKind d σ).mu|) ^ 2) ∂(inp.specMeas d) := by
          refine lintegral_mono_ae ?_
          filter_upwards [RealSpectral.eisenstein_zero_ae inp d] with σ hne
          rw [← ENNReal.ofReal_mul hfac_nn]
          apply ENNReal.ofReal_le_ofReal
          have hb := hlem φ d k σ hne
          have hmul := mul_le_mul_of_nonneg_left hb
            (norm_nonneg (∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure))
          dsimp [fac]; linarith
      _ = ENNReal.ofReal fac * ∫⁻ σ, ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + |(inp.specKind d σ).mu|) ^ 2) ∂(inp.specMeas d) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal fac * ENNReal.ofReal (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) := by
          gcongr; exact hwt F d
      _ = ENNReal.ofReal (fac * (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F)) :=
          (ENNReal.ofReal_mul hfac_nn).symm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by have := normC_nonneg K₀ 10 F; positivity)).mp hlint
  calc ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) - (if d = 0 then mF F else 0)‖
      ≤ fac * (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) := hreal
    _ = (C₁ * C₂) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F *
          (inp.L_ad_maass φ)⁻¹ * (Real.log φ.t) ^ (-deltaZero) := by dsimp [fac]; ring

/-- **Section 9.1 (`regime1_spectral` for holomorphic discrete series):** -/
theorem regime1_spectral_holo (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀)
    (hpars : ∀ (F : SmoothCompactObs K₀) (f : HoloHeckeCuspForm) (d : ℤ) (j : ℕ),
      (0 : ℤ) ≤ (j : ℤ) + d →
      ENNReal.ofReal ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
          (if d = 0 then mF F else 0)‖ ≤
        ∫⁻ σ, ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
           ‖∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
              star (inp.specFun d σ x) ∂liouvilleMeasure‖) ∂(inp.specMeas d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HoloHeckeCuspForm) (F : SmoothCompactObs K₀) (d : ℤ) (j : ℕ),
      (0 : ℤ) ≤ (j : ℤ) + d →
      ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
          (if d = 0 then mF F else 0)‖ ≤
        C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F *
          (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) := by
  obtain ⟨C₁, hC₁, hlem⟩ := RealSpectral.sec9_1_holo_triple_bound inp
  obtain ⟨C₂, hC₂, hwt⟩ := regime1_weight_bound_K₀ inp h_ibp K₀ hK₀
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun f F d j hjd => ?_⟩
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hlog_pos : 0 < Real.log (f.ℓ : ℝ) := Real.log_pos (by linarith)
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  set fac : ℝ := C₁ * (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam))
  have hfac_nn : 0 ≤ fac := by dsimp [fac]; positivity
  have hper_eq : ∀ σ : inp.SpecIdx d,
      RealSpectral.holoPeriod inp f d σ ((f.ℓ : ℤ) + (j : ℤ)) =
        ∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
          star (inp.specFun d σ x) ∂liouvilleMeasure := by
    intro σ
    unfold RealSpectral.holoPeriod
    have h1 : (f.ℓ : ℤ) ≤ (f.ℓ : ℤ) + (j : ℤ) := by omega
    have h2 : (f.ℓ : ℤ) ≤ (f.ℓ : ℤ) + (j : ℤ) + d := by omega
    simp only [h1, h2, and_self, ↓reduceDIte]
    have ha : ((f.ℓ : ℤ) + (j : ℤ) - (f.ℓ : ℤ)).toNat = j := by omega
    have hb : ((f.ℓ : ℤ) + (j : ℤ) + d - (f.ℓ : ℤ)).toNat = ((j : ℤ) + d).toNat := by
      congr 1; omega
    rw [ha, hb]
  have hlint : ENNReal.ofReal ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
      (if d = 0 then mF F else 0)‖ ≤
      ENNReal.ofReal (fac * (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F)) := by
    calc ENNReal.ofReal ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
            (if d = 0 then mF F else 0)‖
        ≤ ∫⁻ σ, ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
             ‖RealSpectral.holoPeriod inp f d σ ((f.ℓ : ℤ) + (j : ℤ))‖) ∂(inp.specMeas d) := by
          simpa [hper_eq] using hpars F f d j hjd
      _ ≤ ∫⁻ σ, ENNReal.ofReal fac * ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + |(inp.specKind d σ).mu|) ^ 2) ∂(inp.specMeas d) := by
          refine lintegral_mono_ae ?_
          filter_upwards [RealSpectral.eisenstein_zero_ae inp d] with σ hne
          rw [← ENNReal.ofReal_mul hfac_nn]
          apply ENNReal.ofReal_le_ofReal
          have hb := hlem f d ((f.ℓ : ℤ) + (j : ℤ)) σ (by omega) (by omega) hne
          have hmul := mul_le_mul_of_nonneg_left hb
            (norm_nonneg (∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure))
          dsimp [fac]; linarith
      _ = ENNReal.ofReal fac * ∫⁻ σ, ENNReal.ofReal
            (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
              (1 + |(inp.specKind d σ).mu|) ^ 2) ∂(inp.specMeas d) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal fac * ENNReal.ofReal (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) := by
          gcongr; exact hwt F d
      _ = ENNReal.ofReal (fac * (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F)) :=
          (ENNReal.ofReal_mul hfac_nn).symm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by have := normC_nonneg K₀ 10 F; positivity)).mp hlint
  calc ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) - (if d = 0 then mF F else 0)‖
      ≤ fac * (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F) := hreal
    _ = (C₁ * C₂) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 10 F *
          (inp.L_ad_holo f)⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) := by dsimp [fac]; ring

end EffectiveQUE.RealObjects.RealSpectralBridge
