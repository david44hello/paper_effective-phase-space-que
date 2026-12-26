-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Measure on `PSL(2, ℝ)`, Unimodularity, Poincaré Unfolding, and Casimir IBP

Proves from first principles over `G = PSL(2, ℝ)` and `X = PSL(2, ℤ) \ PSL(2, ℝ)`:
1. Explicit Iwasawa measure `muG` on `GroupG` and global homeomorphism
   `iwasawaEquiv : ℍ × AddCircle Real.pi ≃ₜ GroupG`.
2. Left invariance `muG_left_invariant` via Fubini + `AddCircle.haarAddCircle` translation
   invariance + `SMulInvariantMeasure (GL (Fin 2) ℝ) ℍ volume`.
3. Right invariance (unimodularity) `muG_right_invariant` via Haar uniqueness
   `Measure.isMulLeftInvariant_eq_smul` and commutator generation of `SL(2, ℝ)`.
4. Right-`G` invariance of `liouvilleMeasure` on `X = Γ \ G` via `ModularGroup.fdo` tiling.
5. Poincaré unfolding (`poincare_unfolding_lintegral` and `poincare_unfolding_integral`).
6. First-order `derivLeft_ibp` and second-order Casimir integration by parts `casimir_ibp_obs`
   for smooth compactly supported observables against spectral eigenfunctions.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealHaarMeasure

open scoped BigOperators MatrixGroups UpperHalfPlane ContDiff NNReal ENNReal Topology Pointwise
open MeasureTheory Set Filter

/-! ### 1. Borel Measurable Space on `G = PSL(2, ℝ)` and Haar Measures -/

/-- Borel measurable space on `G = PSL(2, ℝ)`. -/
instance : MeasurableSpace GroupG := borel GroupG

instance : BorelSpace GroupG := ⟨rfl⟩

/-- Normalized invariant hyperbolic measure `(3 / π) y⁻² dx dy` on the full upper half-plane `ℍ`. -/
noncomputable def haarUpper : Measure ℍ :=
  ENNReal.ofReal (3 / Real.pi) • (volume : Measure ℍ)

/-- Product Haar measure on Iwasawa coordinates `ℍ × (ℝ/πℤ)`. -/
noncomputable def prodMeasureG : Measure (ℍ × AddCircle Real.pi) :=
  haarUpper.prod (@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩)

/-- Haar measure on `G = PSL(2, ℝ)` pushed forward from Iwasawa coordinates `ℍ × (ℝ/πℤ)`. -/
noncomputable def muG : Measure GroupG :=
  prodMeasureG.map (fun p => iwasawaG p.1 p.2)

/-! ### 2. Algebraic Helpers for `SL(2, ℝ)` and Center `{±I}` -/

private lemma sl2_coe_inj {A B : SL(2, ℝ)}
    (h : (A : Matrix (Fin 2) (Fin 2) ℝ) = (B : Matrix (Fin 2) (Fin 2) ℝ)) : A = B :=
  Subtype.val_injective h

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

private lemma toG_mul (A B : SL(2, ℝ)) : toG (A * B) = toG A * toG B := rfl

private lemma toG_inv (A : SL(2, ℝ)) : toG A⁻¹ = (toG A)⁻¹ := rfl

private lemma slN_zero : slN 0 = 1 := by
  apply sl2_coe_inj; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma slExpEMinus_zero : slExpEMinus 0 = 1 := by
  apply sl2_coe_inj; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma slExpH_zero : slExpH 0 = 1 := by
  apply sl2_coe_inj; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma slK_zero : slK 0 = 1 := by
  apply sl2_coe_inj; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma slA_one : slA 1 zero_lt_one = 1 := by
  apply sl2_coe_inj; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma slK_add (α β : ℝ) : slK (α + β) = slK α * slK β := by
  apply sl2_coe_inj
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma slN_add (s t : ℝ) : slN (s + t) = slN s * slN t := by
  apply sl2_coe_inj
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma slExpEMinus_add (s t : ℝ) : slExpEMinus (s + t) = slExpEMinus s * slExpEMinus t := by
  apply sl2_coe_inj
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma slExpH_add (s t : ℝ) : slExpH (s + t) = slExpH s * slExpH t := by
  apply sl2_coe_inj
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add]
  ring

private lemma mem_center_SL2R_iff (g : SL(2, ℝ)) :
    g ∈ Subgroup.center SL(2, ℝ) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    have h1 : g * slN 1 = slN 1 * g := (Subgroup.mem_center_iff.mp hg (slN 1)).symm
    have h2 : g * slExpEMinus 1 = slExpEMinus 1 * g :=
      (Subgroup.mem_center_iff.mp hg (slExpEMinus 1)).symm
    have h1' : (g : Matrix (Fin 2) (Fin 2) ℝ) * (slN 1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (slN 1 : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) :=
      congr_arg Subtype.val h1
    have h2' : (g : Matrix (Fin 2) (Fin 2) ℝ) * (slExpEMinus 1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (slExpEMinus 1 : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) :=
      congr_arg Subtype.val h2
    have h10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      have := congr_fun (congr_fun h1' 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith
    have h01 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      have := congr_fun (congr_fun h2' 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith
    have hdiag : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      have := congr_fun (congr_fun h1' 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01] at this
      linarith
    have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
      have h := Matrix.SpecialLinearGroup.det_coe g
      rwa [Matrix.det_fin_two] at h
    rw [h01, h10, ← hdiag] at hdet
    have hsq : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hsq with h00 | h00
    · left
      apply sl2_coe_inj; ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, ← hdiag, h01, h10]
    · right
      apply sl2_coe_inj; ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, ← hdiag, h01, h10]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr fun h => by simp

private lemma toG_eq_iff (A B : SL(2, ℝ)) : toG A = toG B ↔ A = B ∨ A = -B := by
  unfold toG
  rw [QuotientGroup.eq, mem_center_SL2R_iff]
  constructor
  · rintro (h | h)
    · left; exact inv_mul_eq_one.mp h
    · right
      have h' : B = -A := by
        calc B = A * (A⁻¹ * B) := by simp
          _ = A * (-1) := by rw [h]
          _ = -A := by simp
      rw [h', neg_neg]
  · rintro (rfl | rfl)
    · left; simp
    · right; rw [inv_neg, neg_mul, inv_mul_cancel]

lemma sl2_bottom_row_pos (A : SL(2, ℝ)) :
    0 < (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  by_contra hle
  push Not at hle
  have hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by nlinarith
  have hd : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by nlinarith
  rw [hc, hd] at hdet
  norm_num at hdet

/-! ### 3. Global Iwasawa Homeomorphism `iwasawaEquiv : ℍ × AddCircle Real.pi ≃ₜ GroupG` -/

noncomputable def sl2ToUpper (A : SL(2, ℝ)) : ℍ :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  let r2 := M 1 0 ^ 2 + M 1 1 ^ 2
  ⟨⟨(M 0 0 * M 1 0 + M 0 1 * M 1 1) / r2, r2⁻¹⟩, inv_pos.mpr (sl2_bottom_row_pos A)⟩

private lemma sl2ToUpper_eq_smul_I (A : SL(2, ℝ)) :
    sl2ToUpper A = A • UpperHalfPlane.I := by
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  have hr2 : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 :=
    sl2_bottom_row_pos A
  have hr2_ne : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 ≠ 0 :=
    hr2.ne'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [UpperHalfPlane.coe_I, UpperHalfPlane.coe_mk, sl2ToUpper,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hden : (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I +
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp at hre him
    rw [hre, him] at hr2
    norm_num at hr2
  rw [eq_div_iff hden]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    field_simp [hr2_ne]
    linear_combination (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * hdet
  · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add]
    field_simp [hr2_ne]
    linear_combination -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * hdet

noncomputable def sl2ToCircle (A : SL(2, ℝ)) : Circle :=
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  let c := M 1 0
  let d := M 1 1
  let r2 := c ^ 2 + d ^ 2
  ⟨⟨(d ^ 2 - c ^ 2) / r2, (-2 * c * d) / r2⟩, by
    show (⟨(d ^ 2 - c ^ 2) / r2, (-2 * c * d) / r2⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
    have hr2 : 0 < r2 := sl2_bottom_row_pos A
    have hsq : ((d ^ 2 - c ^ 2) / r2) ^ 2 + ((-2 * c * d) / r2) ^ 2 = 1 := by
      have hr2_ne : r2 ≠ 0 := hr2.ne'
      field_simp [hr2_ne]
      dsimp only [r2]
      ring
    simp only [hsq, Real.sqrt_one]⟩

private lemma sl2ToCircle_neg (A : SL(2, ℝ)) : sl2ToCircle (-A) = sl2ToCircle A := by
  apply Subtype.ext
  apply Complex.ext <;> simp [sl2ToCircle]

private lemma sl2ToUpper_neg (A : SL(2, ℝ)) : sl2ToUpper (-A) = sl2ToUpper A := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [sl2ToUpper]

noncomputable def sl2ToIwasawa (A : SL(2, ℝ)) : ℍ × AddCircle Real.pi :=
  (sl2ToUpper A, (AddCircle.homeomorphCircle Real.pi_ne_zero).symm (sl2ToCircle A))

lemma sl2ToIwasawa_eq_of_toG_eq {A B : SL(2, ℝ)} (h : toG A = toG B) :
    sl2ToIwasawa A = sl2ToIwasawa B := by
  rcases (toG_eq_iff A B).mp h with rfl | rfl
  · rfl
  · simp [sl2ToIwasawa, sl2ToUpper_neg, sl2ToCircle_neg]

noncomputable def iwasawaInv (g : GroupG) : ℍ × AddCircle Real.pi :=
  Quotient.liftOn' g sl2ToIwasawa fun _ _ h =>
    sl2ToIwasawa_eq_of_toG_eq (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h))

private lemma continuous_sl2ToIwasawa : Continuous sl2ToIwasawa := by
  have hval : Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_subtype_val
  have h00 : Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) :=
    (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hval)
  have h01 : Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hval)
  have h10 : Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) :=
    (continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hval)
  have h11 : Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hval)
  have hr2 : Continuous (fun A : SL(2, ℝ) =>
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) :=
    (h10.pow 2).add (h11.pow 2)
  have hr2_ne : ∀ A : SL(2, ℝ),
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 ≠ 0 :=
    fun A => (sl2_bottom_row_pos A).ne'
  have hUpper : Continuous sl2ToUpper := by
    let fRe : SL(2, ℝ) → ℝ := fun A =>
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)
    let fIm : SL(2, ℝ) → ℝ := fun A =>
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)⁻¹
    have hfRe : Continuous fRe := ((h00.mul h10).add (h01.mul h11)).div hr2 hr2_ne
    have hfIm : Continuous fIm := hr2.inv₀ hr2_ne
    have hcoe : Continuous (fun A : SL(2, ℝ) => (sl2ToUpper A : ℂ)) := by
      have hmk : Continuous (fun A : SL(2, ℝ) => Complex.equivRealProdCLM.symm (fRe A, fIm A)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (hfRe.prodMk hfIm)
      convert hmk using 1
      ext A; apply Complex.ext <;> simp [sl2ToUpper, fRe, fIm]
    exact UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr hcoe
  have hCircle : Continuous sl2ToCircle := by
    refine Continuous.subtype_mk ?_ _
    let gRe : SL(2, ℝ) → ℝ := fun A =>
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 - (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) /
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)
    let gIm : SL(2, ℝ) → ℝ := fun A =>
      (-2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)
    have hgRe : Continuous gRe := ((h11.pow 2).sub (h10.pow 2)).div hr2 hr2_ne
    have hgIm : Continuous gIm := ((continuous_const.mul h10).mul h11).div hr2 hr2_ne
    have hmk : Continuous (fun A : SL(2, ℝ) => Complex.equivRealProdCLM.symm (gRe A, gIm A)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (hgRe.prodMk hgIm)
    convert hmk using 1
    ext A; apply Complex.ext <;> simp [gRe, gIm]
  exact hUpper.prodMk ((AddCircle.homeomorphCircle Real.pi_ne_zero).symm.continuous.comp hCircle)

lemma continuous_iwasawaInv : Continuous iwasawaInv :=
  continuous_coinduced_dom.mpr continuous_sl2ToIwasawa

private lemma continuous_iwasawaRaw_toG :
    Continuous (fun p : ℍ × ℝ => iwasawaRaw p.1 p.2) := by
  have hcont_mat : Continuous (fun p : ℍ × ℝ =>
      slN p.1.re * slA p.1.im p.1.im_pos * slK p.2) := by
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j
      · exact continuous_const
      · exact UpperHalfPlane.continuous_re.comp continuous_fst
      · exact continuous_const
      · exact continuous_const
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j
      · exact Real.continuous_sqrt.comp (UpperHalfPlane.continuous_im.comp continuous_fst)
      · exact continuous_const
      · exact continuous_const
      · exact (Real.continuous_sqrt.comp (UpperHalfPlane.continuous_im.comp continuous_fst)).inv₀
          fun p => (Real.sqrt_pos.mpr p.1.im_pos).ne'
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j
      · exact Real.continuous_cos.comp continuous_snd
      · exact Real.continuous_sin.comp continuous_snd
      · exact (Real.continuous_sin.comp continuous_snd).neg
      · exact Real.continuous_cos.comp continuous_snd
  exact continuous_coinduced_rng.comp hcont_mat

lemma continuous_iwasawaG_pair :
    Continuous (fun p : ℍ × AddCircle Real.pi => iwasawaG p.1 p.2) := by
  have hopen : IsOpenQuotientMap (Prod.map (id : ℍ → ℍ)
      (QuotientAddGroup.mk : ℝ → AddCircle Real.pi)) :=
    IsOpenQuotientMap.prodMap IsOpenQuotientMap.id QuotientAddGroup.isOpenQuotientMap_mk
  exact (hopen.continuous_comp_iff).mp continuous_iwasawaRaw_toG

lemma iwasawaInv_iwasawaG (p : ℍ × AddCircle Real.pi) :
    iwasawaInv (iwasawaG p.1 p.2) = p := by
  rcases p with ⟨z, θbar⟩
  induction θbar using QuotientAddGroup.induction_on with
  | H θ =>
    change sl2ToIwasawa (slN z.re * slA z.im z.im_pos * slK θ) = (z, (θ : AddCircle Real.pi))
    set A : SL(2, ℝ) := slN z.re * slA z.im z.im_pos * slK θ
    have hsq : Real.sqrt z.im ^ 2 = z.im := Real.sq_sqrt z.im_pos.le
    have hy_ne : z.im ≠ 0 := z.im_pos.ne'
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hA00 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        Real.sqrt z.im * Real.cos θ - z.re * (Real.sqrt z.im)⁻¹ * Real.sin θ := by
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hA01 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        Real.sqrt z.im * Real.sin θ + z.re * (Real.sqrt z.im)⁻¹ * Real.cos θ := by
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hA10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -((Real.sqrt z.im)⁻¹ * Real.sin θ) := by
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hA11 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (Real.sqrt z.im)⁻¹ * Real.cos θ := by
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hr2 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 =
        z.im⁻¹ := by
      rw [hA10, hA11]
      have : (-((Real.sqrt z.im)⁻¹ * Real.sin θ)) ^ 2 + ((Real.sqrt z.im)⁻¹ * Real.cos θ) ^ 2 =
          ((Real.sqrt z.im) ^ 2)⁻¹ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [this, hsq, htrig, mul_one]
    apply Prod.ext
    · apply UpperHalfPlane.ext
      apply Complex.ext
      · change ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) = z.re
        rw [hr2, hA00, hA01, hA10, hA11]
        have hnum : (Real.sqrt z.im * Real.cos θ - z.re * (Real.sqrt z.im)⁻¹ * Real.sin θ) *
              (-((Real.sqrt z.im)⁻¹ * Real.sin θ)) +
            (Real.sqrt z.im * Real.sin θ + z.re * (Real.sqrt z.im)⁻¹ * Real.cos θ) *
              ((Real.sqrt z.im)⁻¹ * Real.cos θ) =
            z.re * ((Real.sqrt z.im) ^ 2)⁻¹ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        rw [hnum, hsq, htrig, mul_one, div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hy_ne,
          mul_one]
      · change ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)⁻¹ = z.im
        rw [hr2, inv_inv]
    · change (AddCircle.homeomorphCircle Real.pi_ne_zero).symm (sl2ToCircle A) =
        (θ : AddCircle Real.pi)
      rw [(AddCircle.homeomorphCircle Real.pi_ne_zero).symm_apply_eq]
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      have h2 : 2 * Real.pi / Real.pi * θ = 2 * θ := by
        field_simp [Real.pi_ne_zero]
      rw [h2]
      apply Subtype.ext
      apply Complex.ext
      · change ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 - (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) /
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) =
          (Circle.exp (2 * θ) : ℂ).re
        rw [Circle.coe_exp, Complex.exp_mul_I]
        simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
          Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [hr2, hA10, hA11, Real.cos_two_mul']
        have hdiff : ((Real.sqrt z.im)⁻¹ * Real.cos θ) ^ 2 -
            (-((Real.sqrt z.im)⁻¹ * Real.sin θ)) ^ 2 =
            ((Real.sqrt z.im) ^ 2)⁻¹ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by ring
        rw [hdiff, hsq, div_eq_mul_inv, inv_inv, mul_right_comm, inv_mul_cancel₀ hy_ne, one_mul]
      · change (-2 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) =
          (Circle.exp (2 * θ) : ℂ).im
        rw [Circle.coe_exp, Complex.exp_mul_I]
        simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
          Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [hr2, hA10, hA11, Real.sin_two_mul]
        have hprod : -2 * -((Real.sqrt z.im)⁻¹ * Real.sin θ) * ((Real.sqrt z.im)⁻¹ * Real.cos θ) =
            ((Real.sqrt z.im) ^ 2)⁻¹ * (2 * Real.sin θ * Real.cos θ) := by ring
        rw [hprod, hsq, div_eq_mul_inv, inv_inv, mul_right_comm, inv_mul_cancel₀ hy_ne, one_mul]

lemma iwasawaG_iwasawaInv (g : GroupG) :
    iwasawaG (iwasawaInv g).1 (iwasawaInv g).2 = g := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    change iwasawaG (sl2ToUpper A)
      ((AddCircle.homeomorphCircle Real.pi_ne_zero).symm (sl2ToCircle A)) = toG A
    set θbar : AddCircle Real.pi :=
      (AddCircle.homeomorphCircle Real.pi_ne_zero).symm (sl2ToCircle A)
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective θbar
    rw [← hθ]
    change iwasawaRaw (sl2ToUpper A) θ = toG A
    have hcirc : Circle.exp (2 * θ) = sl2ToCircle A := by
      have h1 : AddCircle.homeomorphCircle Real.pi_ne_zero (θ : AddCircle Real.pi) =
          sl2ToCircle A := by
        rw [hθ]
        exact (AddCircle.homeomorphCircle Real.pi_ne_zero).apply_symm_apply _
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] at h1
      have h2 : 2 * Real.pi / Real.pi * θ = 2 * θ := by field_simp [Real.pi_ne_zero]
      rwa [h2] at h1
    let M : Matrix (Fin 2) (Fin 2) ℝ := A
    let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
    let r2 := c ^ 2 + d ^ 2
    have hr2_pos : 0 < r2 := sl2_bottom_row_pos A
    have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
    let r := Real.sqrt r2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    have hdet : a * d - b * c = 1 := by
      have h := Matrix.SpecialLinearGroup.det_coe A
      rwa [Matrix.det_fin_two] at h
    have hcos2 : Real.cos (2 * θ) = (d ^ 2 - c ^ 2) / r2 := by
      have h := congr_arg (fun w : Circle => (w : ℂ).re) hcirc
      rw [Circle.coe_exp, Complex.exp_mul_I] at h
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h
      exact h
    have hsin2 : Real.sin (2 * θ) = (-2 * c * d) / r2 := by
      have h := congr_arg (fun w : Circle => (w : ℂ).im) hcirc
      rw [Circle.coe_exp, Complex.exp_mul_I] at h
      simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
        Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at h
      exact h
    have hcos_sq : Real.cos θ ^ 2 = (d / r) ^ 2 := by
      have h1 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
        rw [Real.cos_two_mul]; ring
      rw [h1, hcos2, div_pow, hr_sq]
      field_simp [hr2_ne]; dsimp only [r2]; ring
    have hsin_sq : Real.sin θ ^ 2 = (-c / r) ^ 2 := by
      have h1 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
        rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1, hcos2, div_pow, hr_sq]
      field_simp [hr2_ne]; dsimp only [r2]; ring
    have hprod : Real.cos θ * Real.sin θ = (d / r) * (-c / r) := by
      have h1 : 2 * Real.sin θ * Real.cos θ = (-2 * c * d) / r2 := by
        rw [← Real.sin_two_mul, hsin2]
      rw [← hr_sq] at h1
      field_simp [hr_ne] at h1 ⊢
      linarith
    have hsign : (Real.cos θ = d / r ∧ Real.sin θ = -c / r) ∨
        (Real.cos θ = -(d / r) ∧ Real.sin θ = -(-c / r)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hcos | hcos
      · by_cases hd : d = 0
        · rw [hd, zero_div] at hcos
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
          · left; exact ⟨by rw [hcos, hd, zero_div], hsin⟩
          · right; exact ⟨by rw [hcos, hd, zero_div, neg_zero], hsin⟩
        · left
          refine ⟨hcos, ?_⟩
          have hdr : d / r ≠ 0 := div_ne_zero hd hr_ne
          rw [hcos] at hprod
          exact mul_left_cancel₀ hdr hprod
      · by_cases hd : d = 0
        · rw [hd, zero_div, neg_zero] at hcos
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
          · left; exact ⟨by rw [hcos, hd, zero_div], hsin⟩
          · right; exact ⟨by rw [hcos, hd, zero_div, neg_zero], hsin⟩
        · right
          refine ⟨hcos, ?_⟩
          have hdr : -(d / r) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hd hr_ne)
          rw [hcos] at hprod
          have hprod' : -(d / r) * Real.sin θ = -(d / r) * (-(-c / r)) := by linarith
          exact mul_left_cancel₀ hdr hprod'
    have hsqrt_inv : Real.sqrt r2⁻¹ = r⁻¹ := Real.sqrt_inv r2
    have h00_id : r⁻¹ * (d / r) + ((a * c + b * d) / r2 * r) * (c / r) = a := by
      have h1 : d + (a * c + b * d) * c = a * r2 := by
        dsimp only [r2]; linear_combination -d * hdet
      have h2 : r⁻¹ * (d / r) = d / r2 := by
        rw [← hr_sq, sq, inv_eq_one_div, div_mul_div_comm, one_mul]
      have h3 : ((a * c + b * d) / r2 * r) * (c / r) = ((a * c + b * d) * c) / r2 := by
        rw [mul_assoc, mul_div_cancel₀ _ hr_ne, div_mul_eq_mul_div]
      rw [h2, h3, ← add_div, h1, mul_div_cancel_right₀ a hr2_ne]
    have h01_id : r⁻¹ * -(c / r) + ((a * c + b * d) / r2 * r) * (d / r) = b := by
      have h1 : -c + (a * c + b * d) * d = b * r2 := by
        dsimp only [r2]; linear_combination c * hdet
      have h2 : r⁻¹ * -(c / r) = -c / r2 := by
        rw [← hr_sq, sq, inv_eq_one_div, mul_neg, div_mul_div_comm, one_mul, neg_div]
      have h3 : ((a * c + b * d) / r2 * r) * (d / r) = ((a * c + b * d) * d) / r2 := by
        rw [mul_assoc, mul_div_cancel₀ _ hr_ne, div_mul_eq_mul_div]
      rw [h2, h3, ← add_div, h1, mul_div_cancel_right₀ b hr2_ne]
    unfold iwasawaRaw
    rw [toG_eq_iff]
    rcases hsign with ⟨hcos, hsin⟩ | ⟨hcos, hsin⟩
    · left
      apply sl2_coe_inj
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2ToUpper, Matrix.mul_apply, Fin.sum_univ_two, hsqrt_inv, hcos, hsin, M, c, d, r2]
      · linear_combination h00_id
      · linear_combination h01_id
      · field_simp [hr_ne]
      · field_simp [hr_ne]
    · right
      apply sl2_coe_inj
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2ToUpper, Matrix.mul_apply, Fin.sum_univ_two, hsqrt_inv, hcos, hsin, M, c, d, r2]
      · linear_combination -h00_id
      · linear_combination -h01_id
      · field_simp [hr_ne]
      · field_simp [hr_ne]

/-- Global Iwasawa homeomorphism `ℍ × (ℝ/πℤ) ≃ₜ PSL(2, ℝ)`. -/
noncomputable def iwasawaEquiv : ℍ × AddCircle Real.pi ≃ₜ GroupG where
  toFun p := iwasawaG p.1 p.2
  invFun := iwasawaInv
  left_inv := iwasawaInv_iwasawaG
  right_inv := iwasawaG_iwasawaInv
  continuous_toFun := continuous_iwasawaG_pair
  continuous_invFun := continuous_iwasawaInv

@[simp]
lemma iwasawaEquiv_apply (p : ℍ × AddCircle Real.pi) :
    iwasawaEquiv p = iwasawaG p.1 p.2 := rfl

private instance : T2Space GroupG := iwasawaEquiv.symm.isEmbedding.t2Space

private instance : SecondCountableTopology GroupG :=
  iwasawaEquiv.symm.isInducing.secondCountableTopology

private instance : LocallyCompactSpace GroupG :=
  iwasawaEquiv.symm.isOpenEmbedding.locallyCompactSpace

private instance : IsFiniteMeasureOnCompacts haarUpper := by
  refine ⟨fun K hK => ?_⟩
  unfold haarUpper
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private instance : IsLocallyFiniteMeasure haarUpper := inferInstance

private instance : SigmaFinite haarUpper := inferInstance

private lemma muG_eq_map_equiv : muG = prodMeasureG.map iwasawaEquiv := rfl

/-! ### 4. Left Invariance of `muG` -/

private lemma iwasawaG_add_mk (z : ℍ) (α : AddCircle Real.pi) (t : ℝ) :
    iwasawaG z (α + (t : AddCircle Real.pi)) = iwasawaG z α * rotKG t := by
  induction α using QuotientAddGroup.induction_on with
  | H s =>
    change iwasawaRaw z (s + t) = iwasawaRaw z s * rotKG t
    unfold iwasawaRaw rotKG
    rw [← toG_mul, slK_add, ← mul_assoc]

private lemma sl2ToUpper_mul_iwasawa (H : SL(2, ℝ)) (z : ℍ) (θ : AddCircle Real.pi) :
    (iwasawaEquiv.symm (toG H * iwasawaEquiv (z, θ))).1 = H • z := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    set A : SL(2, ℝ) := slN z.re * slA z.im z.im_pos * slK t
    have hmul : toG H * iwasawaEquiv (z, (t : AddCircle Real.pi)) = toG (H * A) := by
      change toG H * toG A = toG (H * A)
      exact (toG_mul H A).symm
    rw [hmul]
    have hsymm : (iwasawaEquiv.symm (toG (H * A))).1 = sl2ToUpper (H * A) := rfl
    rw [hsymm, sl2ToUpper_eq_smul_I, mul_smul, ← sl2ToUpper_eq_smul_I]
    have hA : sl2ToUpper A = z :=
      congr_arg Prod.fst (iwasawaInv_iwasawaG (z, (t : AddCircle Real.pi)))
    rw [hA]

private lemma iwasawaEquiv_symm_leftMul (H : SL(2, ℝ)) (z : ℍ) (θ : AddCircle Real.pi) :
    iwasawaEquiv.symm (toG H * iwasawaEquiv (z, θ)) =
      (H • z, (iwasawaEquiv.symm (toG H * iwasawaEquiv (z, 0))).2 + θ) := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    set φ : AddCircle Real.pi := (iwasawaEquiv.symm (toG H * iwasawaEquiv (z, 0))).2
    apply iwasawaEquiv.injective
    rw [iwasawaEquiv.apply_symm_apply]
    have h0 : iwasawaEquiv (z, (t : AddCircle Real.pi)) = iwasawaEquiv (z, 0) * rotKG t := by
      simpa using iwasawaG_add_mk z 0 t
    have hz : (iwasawaEquiv.symm (toG H * iwasawaEquiv (z, 0))).1 = H • z :=
      sl2ToUpper_mul_iwasawa H z 0
    have hpair : iwasawaEquiv.symm (toG H * iwasawaEquiv (z, 0)) = (H • z, φ) :=
      Prod.ext hz rfl
    have hbase : toG H * iwasawaEquiv (z, 0) = iwasawaEquiv (H • z, φ) := by
      rw [← hpair, iwasawaEquiv.apply_symm_apply]
    rw [h0, ← mul_assoc, hbase]
    exact (iwasawaG_add_mk (H • z) φ t).symm

private lemma measurePreserving_sl2_smul_haarUpper (H : SL(2, ℝ)) :
    MeasurePreserving (fun z : ℍ => H • z) haarUpper haarUpper := by
  have hgl : MeasurePreserving (fun z : ℍ => (H : GL (Fin 2) ℝ) • z)
      (volume : Measure ℍ) (volume : Measure ℍ) :=
    measurePreserving_smul (H : GL (Fin 2) ℝ) (volume : Measure ℍ)
  have heq : (fun z : ℍ => H • z) = (fun z : ℍ => (H : GL (Fin 2) ℝ) • z) :=
    funext fun _ => rfl
  rw [heq]
  unfold haarUpper
  exact hgl.smul_measure _

private lemma measurePreserving_skewProd (H : SL(2, ℝ)) :
    MeasurePreserving (fun p : ℍ × AddCircle Real.pi =>
      iwasawaEquiv.symm (toG H * iwasawaEquiv p)) prodMeasureG prodMeasureG := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let L : ℍ × AddCircle Real.pi → ℍ × AddCircle Real.pi :=
    fun p => iwasawaEquiv.symm (toG H * iwasawaEquiv p)
  have hL_cont : Continuous L :=
    iwasawaEquiv.symm.continuous.comp ((continuous_const_mul (toG H)).comp iwasawaEquiv.continuous)
  refine ⟨hL_cont.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hL_cont.measurable hS]
  let φ : ℍ → AddCircle Real.pi := fun z => (iwasawaEquiv.symm (toG H * iwasawaEquiv (z, 0))).2
  have hL_eq : ∀ p : ℍ × AddCircle Real.pi, L p = (H • p.1, φ p.1 + p.2) :=
    fun p => iwasawaEquiv_symm_leftMul H p.1 p.2
  have hmeas_ind : Measurable (fun p : ℍ × AddCircle Real.pi => S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (L p)) :=
    (measurable_const.indicator hS).comp hL_cont.measurable
  have h1 : prodMeasureG (L ⁻¹' S) = ∫⁻ p, S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (L p) ∂prodMeasureG := by
    rw [← lintegral_indicator_one (hL_cont.measurable hS)]
    rfl
  rw [h1]
  unfold prodMeasureG
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ z : ℍ,
      (∫⁻ θ, S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (L (z, θ)) ∂(@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩)) =
      ∫⁻ θ, S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (H • z, θ) ∂(@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩) := by
    intro z
    simp_rw [hL_eq (z, _)]
    exact lintegral_add_left_eq_self (fun θ => S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (H • z, θ)) (φ z)
  simp_rw [hinner]
  have hmp := (measurePreserving_sl2_smul_haarUpper H).lintegral_comp_emb
    (Homeomorph.smul H).measurableEmbedding
    (fun z : ℍ => ∫⁻ θ, S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (z, θ)
      ∂(@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩))
  have hprod_S : (∫⁻ z : ℍ, ∫⁻ θ : AddCircle Real.pi,
      S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal) (z, θ)
        ∂(@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩) ∂haarUpper) =
      (haarUpper.prod (@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩)) S := by
    rw [← lintegral_prod (S.indicator (1 : ℍ × AddCircle Real.pi → ENNReal))
      (measurable_const.indicator hS).aemeasurable, lintegral_indicator_one hS]
  rw [hmp, hprod_S]

/-- Left invariance of `muG` on `G = PSL(2, ℝ)`. -/
theorem muG_left_invariant (h : GroupG) : muG.map (fun g => h * g) = muG := by
  induction h using QuotientGroup.induction_on with
  | H H =>
    change muG.map (fun g => toG H * g) = muG
    have hcont_mul : Continuous (fun g : GroupG => toG H * g) := continuous_const_mul (toG H)
    rw [muG_eq_map_equiv]
    have h1 : (prodMeasureG.map iwasawaEquiv).map (fun g => toG H * g) =
        prodMeasureG.map (fun p => toG H * iwasawaEquiv p) :=
      Measure.map_map hcont_mul.measurable iwasawaEquiv.continuous.measurable
    have h2 : (fun p : ℍ × AddCircle Real.pi => toG H * iwasawaEquiv p) =
        iwasawaEquiv ∘ (fun p => iwasawaEquiv.symm (toG H * iwasawaEquiv p)) := by
      ext p; simp
    have hL_meas : Measurable (fun p : ℍ × AddCircle Real.pi =>
        iwasawaEquiv.symm (toG H * iwasawaEquiv p)) :=
      (iwasawaEquiv.symm.continuous.comp (hcont_mul.comp iwasawaEquiv.continuous)).measurable
    rw [h1, h2, ← Measure.map_map iwasawaEquiv.continuous.measurable hL_meas,
      (measurePreserving_skewProd H).map_eq]

/-! ### 5. `IsHaarMeasure muG` and Unimodularity (`muG_right_invariant`) -/

private instance : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hU_im_open : IsOpen (UpperHalfPlane.coe '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hU_im_ne : (UpperHalfPlane.coe '' U).Nonempty := hne.image _
  have hvol_pos : 0 < (volume : Measure ℂ) (UpperHalfPlane.coe '' U) :=
    hU_im_open.measure_pos volume hU_im_ne
  intro hzero
  rw [lintegral_eq_zero_iff (by fun_prop)] at hzero
  have hae : ∀ᵐ z : ℂ ∂(volume.restrict (UpperHalfPlane.coe '' U)), False := by
    filter_upwards [hzero, ae_restrict_mem hU_im_open.measurableSet] with z hz hmem
    rcases hmem with ⟨τ, -, rfl⟩
    have hpos : (0 : ENNReal) < ↑((1 / ‖(τ : ℂ).im‖₊) ^ 2 : ℝ≥0) := by
      rw [ENNReal.coe_pos]
      exact pow_pos (div_pos zero_lt_one (nnnorm_pos.mpr τ.im_ne_zero)) 2
    exact hpos.ne' hz
  have hzero_vol : (volume.restrict (UpperHalfPlane.coe '' U)) Set.univ = 0 := by
    simpa using ae_iff.mp hae
  rw [Measure.restrict_apply_univ] at hzero_vol
  exact hvol_pos.ne' hzero_vol

private instance : Measure.IsOpenPosMeasure haarUpper := by
  refine ⟨fun U hU hne => ?_⟩
  unfold haarUpper
  simp only [Measure.smul_apply, smul_eq_mul]
  have h1 : ENNReal.ofReal (3 / Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
  exact mul_ne_zero h1 (hU.measure_ne_zero volume hne)

private instance : IsFiniteMeasureOnCompacts prodMeasureG := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  refine ⟨fun K hK => ?_⟩
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ Set.univ := fun p hp => ⟨⟨p, hp, rfl⟩, trivial⟩
  calc prodMeasureG K
      ≤ prodMeasureG ((Prod.fst '' K) ×ˢ Set.univ) := measure_mono hsub
    _ = haarUpper (Prod.fst '' K) * (@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩) Set.univ :=
        Measure.prod_prod _ _
    _ < ⊤ := ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top (measure_lt_top _ _)

private instance : Measure.IsOpenPosMeasure prodMeasureG := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  refine ⟨fun U hU hne => ?_⟩
  rcases hne with ⟨⟨z, θ⟩, hzθ⟩
  rcases isOpen_prod_iff.mp hU z θ hzθ with ⟨V, W, hV, hW, hzV, hθW, hsub⟩
  have hpos : 0 < prodMeasureG (V ×ˢ W) := by
    unfold prodMeasureG
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hV.measure_pos haarUpper ⟨z, hzV⟩).ne'
      (hW.measure_pos _ ⟨θ, hθW⟩).ne'
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

private instance : Measure.IsMulLeftInvariant muG :=
  ⟨fun h => muG_left_invariant h⟩

private instance : IsFiniteMeasureOnCompacts muG := by
  refine ⟨fun K hK => ?_⟩
  rw [muG_eq_map_equiv, Measure.map_apply iwasawaEquiv.continuous.measurable hK.measurableSet]
  have hpre : iwasawaEquiv ⁻¹' K = iwasawaEquiv.symm '' K := by
    ext p
    exact ⟨fun hp => ⟨iwasawaEquiv p, hp, iwasawaEquiv.symm_apply_apply p⟩,
      fun ⟨x, hx, hxp⟩ => by rw [← hxp]; simpa using hx⟩
  rw [hpre]
  exact (hK.image iwasawaEquiv.symm.continuous).measure_lt_top

private instance : Measure.IsOpenPosMeasure muG := by
  refine ⟨fun U hU hne => ?_⟩
  rw [muG_eq_map_equiv, Measure.map_apply iwasawaEquiv.continuous.measurable hU.measurableSet]
  have hpre_open : IsOpen (iwasawaEquiv ⁻¹' U) :=
    hU.preimage iwasawaEquiv.continuous
  rcases hne with ⟨g, hg⟩
  have hpre_ne : (iwasawaEquiv ⁻¹' U).Nonempty :=
    ⟨iwasawaEquiv.symm g, by simpa using hg⟩
  exact hpre_open.measure_ne_zero prodMeasureG hpre_ne

private instance : Measure.IsHaarMeasure muG where

/-- Open fundamental domain `FDO_G = iwasawaEquiv '' (𝒟ᵒ ×ˢ univ) ⊂ G`. -/
def fdoG : Set GroupG :=
  iwasawaEquiv '' (ModularGroup.fdo ×ˢ Set.univ)

private lemma isOpen_fdoG : IsOpen fdoG :=
  iwasawaEquiv.isOpenMap _ (ModularGroup.isOpen_fdo.prod isOpen_univ)

private lemma measurableSet_fdoG : MeasurableSet fdoG :=
  isOpen_fdoG.measurableSet

private lemma muG_fdoG_pos : 0 < muG fdoG := by
  have hne : fdoG.Nonempty := by
    refine ⟨iwasawaEquiv (⟨⟨0, 2⟩, by norm_num⟩, 0), ⟨⟨⟨⟨0, 2⟩, by norm_num⟩, 0⟩, ⟨?_, trivial⟩, rfl⟩⟩
    constructor
    · simp [Complex.normSq_apply]; norm_num
    · simp
  exact isOpen_fdoG.measure_pos muG hne

private lemma muG_fdoG_lt_top : muG fdoG < ⊤ := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [muG_eq_map_equiv, Measure.map_apply iwasawaEquiv.continuous.measurable measurableSet_fdoG]
  have hpre : iwasawaEquiv ⁻¹' fdoG = ModularGroup.fdo ×ˢ Set.univ := by
    unfold fdoG
    exact Set.preimage_image_eq _ iwasawaEquiv.injective
  rw [hpre]
  unfold prodMeasureG haarUpper
  rw [Measure.prod_prod]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top RealPhaseSpace.volume_fdo_lt_top)
    (measure_lt_top _ _)

private lemma smul_muG_inj {c₁ c₂ : ℝ≥0} (h : c₁ • muG = c₂ • muG) : c₁ = c₂ := by
  have h1 := congr_arg (fun μ : Measure GroupG => μ fdoG) h
  simp only [Measure.smul_apply] at h1
  have hne0 : muG fdoG ≠ 0 := muG_fdoG_pos.ne'
  have hnetop : muG fdoG ≠ ⊤ := muG_fdoG_lt_top.ne
  have h2 : (c₁ : ENNReal) = (c₂ : ENNReal) :=
    (ENNReal.mul_left_inj hne0 hnetop).mp h1
  exact ENNReal.coe_inj.mp h2

private lemma muG_map_mul_right_eq_smul (h : GroupG) :
    ∃ c : ℝ≥0, muG.map (fun g => g * h) = c • muG := by
  let μ' : Measure GroupG := muG.map (fun g => g * h)
  have hcont_r : Continuous (fun g : GroupG => g * h) := continuous_mul_const h
  have : Measure.IsMulLeftInvariant μ' := by
    refine ⟨fun k => ?_⟩
    have hcont_l : Continuous (fun g : GroupG => k * g) := continuous_const_mul k
    change (muG.map (fun g => g * h)).map (fun g => k * g) = muG.map (fun g => g * h)
    rw [Measure.map_map hcont_l.measurable hcont_r.measurable]
    have hcomp : ((fun g => k * g) ∘ (fun g => g * h)) = (fun g => g * h) ∘ (fun g => k * g) := by
      ext g; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hcont_r.measurable hcont_l.measurable, muG_left_invariant k]
  have : IsFiniteMeasureOnCompacts μ' := by
    refine ⟨fun K hK => ?_⟩
    change (muG.map (fun g => g * h)) K < ⊤
    rw [Measure.map_apply hcont_r.measurable hK.measurableSet]
    have hpre : (fun g : GroupG => g * h) ⁻¹' K = (fun g => g * h⁻¹) '' K := by
      ext g; exact ⟨fun hg => ⟨g * h, hg, by simp⟩, fun ⟨x, hx, hxg⟩ => by rw [← hxg]; simpa using hx⟩
    rw [hpre]
    exact (hK.image (continuous_mul_const h⁻¹)).measure_lt_top
  refine ⟨Measure.haarScalarFactor μ' muG, ?_⟩
  exact Measure.isMulLeftInvariant_eq_smul μ' muG

private noncomputable def modularFunc (h : GroupG) : ℝ≥0 :=
  (muG_map_mul_right_eq_smul h).choose

private lemma muG_map_mul_right (h : GroupG) :
    muG.map (fun g => g * h) = modularFunc h • muG :=
  (muG_map_mul_right_eq_smul h).choose_spec

private lemma modularFunc_one : modularFunc 1 = 1 := by
  apply smul_muG_inj
  rw [← muG_map_mul_right 1, one_smul]
  simp

private lemma modularFunc_mul (h₁ h₂ : GroupG) :
    modularFunc (h₁ * h₂) = modularFunc h₁ * modularFunc h₂ := by
  apply smul_muG_inj
  rw [← muG_map_mul_right (h₁ * h₂)]
  have hcomp : (fun g : GroupG => g * (h₁ * h₂)) = (fun g => g * h₂) ∘ (fun g => g * h₁) := by
    ext g; simp [mul_assoc]
  rw [hcomp, ← Measure.map_map (continuous_mul_const h₂).measurable
    (continuous_mul_const h₁).measurable, muG_map_mul_right h₁,
    Measure.map_smul, muG_map_mul_right h₂, smul_smul]
  exact (continuous_mul_const h₂).measurable.aemeasurable

private lemma modularFunc_commutator (a b : GroupG) :
    modularFunc (a * b * a⁻¹ * b⁻¹) = 1 := by
  have ha : modularFunc a * modularFunc a⁻¹ = 1 := by
    rw [← modularFunc_mul, mul_inv_cancel, modularFunc_one]
  have hb : modularFunc b * modularFunc b⁻¹ = 1 := by
    rw [← modularFunc_mul, mul_inv_cancel, modularFunc_one]
  rw [modularFunc_mul, modularFunc_mul, modularFunc_mul]
  calc modularFunc a * modularFunc b * modularFunc a⁻¹ * modularFunc b⁻¹
      = (modularFunc a * modularFunc a⁻¹) * (modularFunc b * modularFunc b⁻¹) := by ring
    _ = 1 * 1 := by rw [ha, hb]
    _ = 1 := one_mul 1

private lemma slN_eq_commutator (s : ℝ) :
    slN s = slA 2 (by norm_num) * slN s * (slA 2 (by norm_num))⁻¹ * (slN s)⁻¹ := by
  have hAinv : (slA 2 (by norm_num))⁻¹ = slA (1 / 2) (by norm_num) := by
    rw [inv_eq_iff_mul_eq_one]
    apply sl2_coe_inj
    rw [Matrix.SpecialLinearGroup.coe_mul]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hne]
  have hNinv : (slN s)⁻¹ = slN (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← slN_add, add_neg_cancel, slN_zero]
  rw [hAinv, hNinv]
  apply sl2_coe_inj
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -s * hsq2

private lemma slExpEMinus_eq_commutator (s : ℝ) :
    slExpEMinus s = slA (1 / 2) (by norm_num) * slExpEMinus s *
      (slA (1 / 2) (by norm_num))⁻¹ * (slExpEMinus s)⁻¹ := by
  have hAinv : (slA (1 / 2) (by norm_num))⁻¹ = slA 2 (by norm_num) := by
    rw [inv_eq_iff_mul_eq_one]
    apply sl2_coe_inj
    rw [Matrix.SpecialLinearGroup.coe_mul]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hne]
  have hEinv : (slExpEMinus s)⁻¹ = slExpEMinus (-s) := by
    rw [inv_eq_iff_mul_eq_one, ← slExpEMinus_add, add_neg_cancel, slExpEMinus_zero]
  rw [hAinv, hEinv]
  apply sl2_coe_inj
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -s * hsq2

private lemma modularFunc_slN (s : ℝ) : modularFunc (toG (slN s)) = 1 := by
  have h := congr_arg toG (slN_eq_commutator s)
  simp only [toG_mul, toG_inv] at h
  rw [h]
  exact modularFunc_commutator _ _

private lemma modularFunc_slExpEMinus (s : ℝ) : modularFunc (toG (slExpEMinus s)) = 1 := by
  have h := congr_arg toG (slExpEMinus_eq_commutator s)
  simp only [toG_mul, toG_inv] at h
  rw [h]
  exact modularFunc_commutator _ _

private lemma sl2_factor_of_c_ne_zero (A : SL(2, ℝ))
    (hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    ∃ x y z : ℝ, A = slN x * slExpEMinus y * slN z := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hdet : a * d - b * c = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  refine ⟨(a - 1) / c, c, (d - 1) / c, ?_⟩
  apply sl2_coe_inj
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, M, a, c, d]
  · field_simp [hc]; ring
  · field_simp [hc]; linear_combination -hdet
  · field_simp [hc]; ring

private lemma modularFunc_eq_one (h : GroupG) : modularFunc h = 1 := by
  induction h using QuotientGroup.induction_on with
  | H A =>
    change modularFunc (toG A) = 1
    by_cases hc : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0
    · rcases sl2_factor_of_c_ne_zero A hc with ⟨x, y, z, rfl⟩
      rw [toG_mul, toG_mul, modularFunc_mul, modularFunc_mul, modularFunc_slN,
        modularFunc_slExpEMinus, modularFunc_slN, mul_one, mul_one]
    · push Not at hc
      have ha : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := by
        have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
          have h := Matrix.SpecialLinearGroup.det_coe A
          rwa [Matrix.det_fin_two] at h
        rw [hc, mul_zero, sub_zero] at hdet
        intro h0; rw [h0, zero_mul] at hdet; norm_num at hdet
      let B : SL(2, ℝ) := slExpEMinus 1 * A
      have hBc : (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := by
        simpa [B, Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
      rcases sl2_factor_of_c_ne_zero B hBc with ⟨x, y, z, hB⟩
      have hA : A = slExpEMinus (-1) * (slN x * slExpEMinus y * slN z) := by
        rw [← hB]
        simp only [B, ← mul_assoc, ← slExpEMinus_add, neg_add_cancel, slExpEMinus_zero, one_mul]
      rw [hA, toG_mul, toG_mul, toG_mul, modularFunc_mul, modularFunc_mul, modularFunc_mul,
        modularFunc_slExpEMinus, modularFunc_slN, modularFunc_slExpEMinus, modularFunc_slN]
      ring

/-- Right invariance (unimodularity) of `muG` on `G = PSL(2, ℝ)`. -/
theorem muG_right_invariant (h : GroupG) : muG.map (fun g => g * h) = muG := by
  rw [muG_map_mul_right h, modularFunc_eq_one h, one_smul]

/-! ### 6. Fundamental Domain Tiling, `liouvilleMeasure` Right-Invariance, and Poincaré Unfolding -/

private instance : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
  inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))

private instance : Countable SL(2, ℤ) := Subtype.countable

private instance : Countable LatticeGamma := Quotient.countable

private lemma volume_fd_diff_fdo : (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  let S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 1 / 2}
  let S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = -1 / 2}
  let S3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hS1_vol : (volume : Measure (ℝ × ℝ)) S1 = 0 := by
    have hS1 : S1 = ({(1 / 2 : ℝ)} : Set ℝ) ×ˢ Set.univ := by ext ⟨x, y⟩; simp [S1]
    rw [hS1, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  have hS2_vol : (volume : Measure (ℝ × ℝ)) S2 = 0 := by
    have hS2 : S2 = ({(-1 / 2 : ℝ)} : Set ℝ) ×ˢ Set.univ := by ext ⟨x, y⟩; simp [S2]
    rw [hS2, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  have hS3_meas : MeasurableSet S3 :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const |>.measurableSet
  have hS3_vol : (volume : Measure (ℝ × ℝ)) S3 = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hS3_meas]
    have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' S3) = 0 := by
      intro x
      have hsub : Prod.mk x ⁻¹' S3 ⊆ {Real.sqrt (1 - x ^ 2), -Real.sqrt (1 - x ^ 2)} := by
        intro y hy
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S3] at hy
        have h1 : y ^ 2 = 1 - x ^ 2 := by linarith
        have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith
        have hsq : y ^ 2 = Real.sqrt (1 - x ^ 2) ^ 2 := by rw [Real.sq_sqrt hnn, h1]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · left; exact h
        · right; exact h
      exact measure_mono_null hsub (Set.Finite.measure_zero (Set.toFinite _) volume)
    simp [hslice]
  have hsub_complex : UpperHalfPlane.coe '' (ModularGroup.fd \ ModularGroup.fdo) ⊆
      Complex.measurableEquivRealProd ⁻¹' (S1 ∪ S2 ∪ S3) := by
    rintro c ⟨z, ⟨hz_fd, hz_nfdo⟩, rfl⟩
    simp only [Set.mem_preimage, Set.mem_union, Complex.measurableEquivRealProd_apply,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, S1, S2, S3, Set.mem_ofPred_eq]
    have h1 : 1 ≤ z.re * z.re + z.im * z.im := by simpa [Complex.normSq_apply] using hz_fd.1
    have h2 : |z.re| ≤ 1 / 2 := hz_fd.2
    by_cases hnorm : 1 < Complex.normSq (z : ℂ)
    · have hre_ge : 1 / 2 ≤ |z.re| := by
        by_contra hlt
        push Not at hlt
        exact hz_nfdo ⟨hnorm, hlt⟩
      have habs : |z.re| = 1 / 2 := le_antisymm h2 hre_ge
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      · left; left; exact h
      · left; right; linarith
    · right
      have hle : z.re * z.re + z.im * z.im ≤ 1 := by
        have := not_lt.mp hnorm
        simpa [Complex.normSq_apply] using this
      nlinarith
  have hzero_c : (volume : Measure ℂ) (UpperHalfPlane.coe '' (ModularGroup.fd \ ModularGroup.fdo)) = 0 := by
    refine measure_mono_null hsub_complex ?_
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeasU : MeasurableSet (S1 ∪ S2 ∪ S3) :=
      ((isClosed_eq continuous_fst continuous_const).measurableSet.union
        (isClosed_eq continuous_fst continuous_const).measurableSet).union hS3_meas
    rw [hmp.measure_preimage hmeasU.nullMeasurableSet]
    exact measure_union_null (measure_union_null hS1_vol hS2_vol) hS3_vol
  rw [UpperHalfPlane.volume_eq_lintegral]
  exact setLIntegral_measure_zero _ _ hzero_c

private lemma liouvilleMeasure_eq_map_restrict_fdoG :
    liouvilleMeasure = (muG.restrict fdoG).map projX := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hfd : fdMeasure = prodMeasureG.restrict (ModularGroup.fdo ×ˢ Set.univ) := by
    unfold fdMeasure baseMeasureY prodMeasureG haarUpper
    rw [← Measure.restrict_smul, ← Measure.prod_restrict]
    simp
  have hmap_res : (prodMeasureG.restrict (ModularGroup.fdo ×ˢ Set.univ)).map
      iwasawaEquiv = muG.restrict fdoG := by
    ext S hS
    rw [Measure.map_apply iwasawaEquiv.continuous.measurable hS,
      Measure.restrict_apply (iwasawaEquiv.continuous.measurable hS),
      Measure.restrict_apply hS, muG_eq_map_equiv,
      Measure.map_apply iwasawaEquiv.continuous.measurable (hS.inter measurableSet_fdoG),
      Set.preimage_inter]
    congr 2
    unfold fdoG
    exact (Set.preimage_image_eq _ iwasawaEquiv.injective).symm
  unfold liouvilleMeasure
  have hproj_meas : Measurable projX := continuous_coinduced_rng.measurable
  change fdMeasure.map (projX ∘ iwasawaEquiv) = (muG.restrict fdoG).map projX
  rw [hfd, ← hmap_res, Measure.map_map hproj_meas iwasawaEquiv.continuous.measurable]

private lemma slZToSLR_smul (A : SL(2, ℤ)) (z : ℍ) : slZToSLR A • z = A • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [slZToSLR]

private lemma pairwise_disjoint_gamma_fdoG :
    Pairwise (Function.onFun Disjoint fun γ : LatticeGamma => (fun g => gammaToG γ * g) '' fdoG) := by
  intro γ₁ γ₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro g ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, hg₂_eq⟩
  induction γ₁ using QuotientGroup.induction_on with
  | H A₁ =>
    induction γ₂ using QuotientGroup.induction_on with
    | H A₂ =>
      rcases hg₁ with ⟨⟨z₁, θ₁⟩, ⟨hz₁, -⟩, rfl⟩
      rcases hg₂ with ⟨⟨z₂, θ₂⟩, ⟨hz₂, -⟩, rfl⟩
      have hG1 : gammaToG (QuotientGroup.mk A₁) = toG (slZToSLR A₁) := rfl
      have hG2 : gammaToG (QuotientGroup.mk A₂) = toG (slZToSLR A₂) := rfl
      rw [hG1, hG2] at hg₂_eq
      have hz_eq : A₁ • z₁ = A₂ • z₂ := by
        have h1 := congr_arg (fun x => (iwasawaEquiv.symm x).1) hg₂_eq
        rw [sl2ToUpper_mul_iwasawa, sl2ToUpper_mul_iwasawa, slZToSLR_smul, slZToSLR_smul] at h1
        exact h1.symm
      have hA : (A₂⁻¹ * A₁) • z₁ ∈ ModularGroup.fdo := by
        rw [mul_smul, hz_eq, inv_smul_smul]
        exact hz₂
      have hone : A₂⁻¹ * A₁ = 1 ∨ A₂⁻¹ * A₁ = -1 :=
        ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz₁ hA
      apply hne
      rw [QuotientGroup.eq]
      have hinv : A₁⁻¹ * A₂ = 1 ∨ A₁⁻¹ * A₂ = -1 := by
        rcases hone with h | h
        · left; have := inv_mul_eq_one.mp h; rw [this, inv_mul_cancel]
        · right
          have h' : A₁ = -A₂ := by
            calc A₁ = A₂ * (A₂⁻¹ * A₁) := by simp
              _ = A₂ * (-1) := by rw [h]
              _ = -A₂ := by simp
          rw [h', inv_neg, neg_mul, inv_mul_cancel]
      rcases hinv with h | h
      · rw [h]; exact Subgroup.one_mem _
      · rw [h]; exact Subgroup.mem_center_iff.mpr fun B => by simp

private lemma muG_compl_iUnion_fdoG :
    muG (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG)ᶜ = 0 := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let bdryG : Set GroupG := iwasawaEquiv '' ((ModularGroup.fd \ ModularGroup.fdo) ×ˢ Set.univ)
  have hsub : (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG)ᶜ ⊆
      ⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' bdryG := by
    intro g hg
    obtain ⟨⟨z, θ⟩, rfl⟩ := iwasawaEquiv.surjective g
    obtain ⟨A, hAz⟩ := ModularGroup.exists_smul_mem_fd z
    let γ : LatticeGamma := QuotientGroup.mk A⁻¹
    have hγ : gammaToG γ = toG (slZToSLR A⁻¹) := rfl
    let g' : GroupG := toG (slZToSLR A) * iwasawaEquiv (z, θ)
    have hgg' : gammaToG γ * g' = iwasawaEquiv (z, θ) := by
      dsimp only [g', hγ]
      rw [← mul_assoc]
      change toG (slZToSLR A⁻¹) * toG (slZToSLR A) * iwasawaEquiv (z, θ) = _
      rw [← toG_mul, ← map_mul, inv_mul_cancel, map_one]
      have h1 : toG 1 = 1 := rfl
      rw [h1, one_mul]
    have hg'_z : (iwasawaEquiv.symm g').1 = A • z := by
      dsimp only [g']
      rw [sl2ToUpper_mul_iwasawa, slZToSLR_smul]
    by_cases hmem : A • z ∈ ModularGroup.fdo
    · exfalso
      apply hg
      refine Set.mem_iUnion.mpr ⟨γ, g', ?_, hgg'⟩
      refine ⟨iwasawaEquiv.symm g', ⟨?_, trivial⟩, iwasawaEquiv.apply_symm_apply g'⟩
      rwa [hg'_z]
    · refine Set.mem_iUnion.mpr ⟨γ, g', ?_, hgg'⟩
      refine ⟨iwasawaEquiv.symm g', ⟨⟨?_, ?_⟩, trivial⟩, iwasawaEquiv.apply_symm_apply g'⟩
      · rwa [hg'_z]
      · rwa [hg'_z]
  have hmeas_bdry : MeasurableSet (ModularGroup.fd \ ModularGroup.fdo) := by
    have hfd_cl : IsClosed ModularGroup.fd := by
      unfold ModularGroup.fd
      exact (isClosed_le continuous_const
        (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).inter
        (isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const)
    exact hfd_cl.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet
  have hmeas_bdryG : MeasurableSet bdryG :=
    iwasawaEquiv.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (hmeas_bdry.prod MeasurableSet.univ)
  have hbdry_zero : muG bdryG = 0 := by
    rw [muG_eq_map_equiv, Measure.map_apply iwasawaEquiv.continuous.measurable hmeas_bdryG]
    have hpre : iwasawaEquiv ⁻¹' bdryG = (ModularGroup.fd \ ModularGroup.fdo) ×ˢ Set.univ := by
      dsimp only [bdryG]
      exact Set.preimage_image_eq _ iwasawaEquiv.injective
    rw [hpre]
    unfold prodMeasureG haarUpper
    rw [Measure.prod_prod]
    simp [volume_fd_diff_fdo]
  refine measure_mono_null hsub (measure_iUnion_null fun γ => ?_)
  have hpre : (fun g => gammaToG γ * g) ⁻¹' ((fun g => gammaToG γ * g) '' bdryG) = bdryG :=
    Set.preimage_image_eq bdryG (mul_right_injective _)
  have hmeas_img : MeasurableSet ((fun g => gammaToG γ * g) '' bdryG) :=
    (Homeomorph.mulLeft (gammaToG γ)).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      hmeas_bdryG
  have h1 := congr_arg (fun μ : Measure GroupG => μ ((fun g => gammaToG γ * g) '' bdryG))
    (muG_left_invariant (gammaToG γ))
  rw [Measure.map_apply (continuous_const_mul _).measurable hmeas_img, hpre] at h1
  rw [← h1, hbdry_zero]

private lemma lintegral_muG_eq_tsum_of_tiling {D : Set GroupG} (hD_meas : MeasurableSet D)
    (hD_disj : Pairwise (Function.onFun Disjoint fun γ : LatticeGamma => (fun g => gammaToG γ * g) '' D))
    (hD_null : muG (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' D)ᶜ = 0)
    {f : GroupG → ENNReal} (_hf : Measurable f) :
    ∫⁻ g, f g ∂muG = ∑' γ : LatticeGamma, ∫⁻ g in D, f (gammaToG γ * g) ∂muG := by
  let U : Set GroupG := ⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' D
  have hmeas_piece : ∀ γ : LatticeGamma, MeasurableSet ((fun g => gammaToG γ * g) '' D) := fun γ =>
    (Homeomorph.mulLeft (gammaToG γ)).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      hD_meas
  have h1 : ∫⁻ g, f g ∂muG = ∫⁻ g in U, f g ∂muG := by
    conv_lhs => rw [← setLIntegral_univ, ← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hD_null)]
    simp only [Measure.restrict_univ]
    rfl
  rw [h1, lintegral_iUnion hmeas_piece hD_disj]
  congr 1; ext γ
  have hmp : MeasurePreserving (fun g => gammaToG γ * g) muG muG :=
    ⟨(continuous_const_mul _).measurable, muG_left_invariant _⟩
  exact (hmp.setLIntegral_comp_emb (Homeomorph.mulLeft (gammaToG γ)).measurableEmbedding f D).symm

private lemma indicator_fdoG_tsum_ae :
    ∀ᵐ g ∂muG, (∑' γ : LatticeGamma, fdoG.indicator (1 : GroupG → ENNReal) (gammaToG γ * g)) = 1 := by
  classical
  filter_upwards [mem_ae_iff.mpr muG_compl_iUnion_fdoG] with g hg
  rcases Set.mem_iUnion.mp hg with ⟨γ₀, g₀, hg₀, rfl⟩
  have hterm : ∀ γ : LatticeGamma,
      fdoG.indicator (1 : GroupG → ENNReal) (gammaToG γ * (gammaToG γ₀ * g₀)) =
        if γ = γ₀⁻¹ then 1 else 0 := by
    intro γ
    by_cases hγ : γ = γ₀⁻¹
    · subst hγ
      have heq : gammaToG γ₀⁻¹ * (gammaToG γ₀ * g₀) = g₀ := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [heq]
      simp only [ite_true, Set.indicator_of_mem hg₀]
      rfl
    · simp only [hγ, ite_false, Set.indicator_apply_eq_zero]
      intro hmem
      exfalso
      have hne : γ⁻¹ ≠ γ₀ := fun heq => hγ (by rw [← heq, inv_inv])
      have hdisj := pairwise_disjoint_gamma_fdoG hne
      have h1 : gammaToG γ₀ * g₀ ∈ (fun x => gammaToG γ⁻¹ * x) '' fdoG := by
        refine ⟨gammaToG γ * (gammaToG γ₀ * g₀), hmem, ?_⟩
        dsimp only
        rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      have h2 : gammaToG γ₀ * g₀ ∈ (fun x => gammaToG γ₀ * x) '' fdoG := ⟨g₀, hg₀, rfl⟩
      exact Set.disjoint_left.mp hdisj h1 h2
  simp [hterm]

/-- Right-`G` invariance of `liouvilleMeasure` on `X = PSL(2, ℤ) \ PSL(2, ℝ)`. -/
theorem liouvilleMeasure_rightMul_invariant (h : GroupG) :
    liouvilleMeasure.map (fun x => rightMulX x h) = liouvilleMeasure := by
  have hcont_rX : Continuous (fun x : PhaseSpaceX => rightMulX x h) := by
    refine continuous_coinduced_dom.mpr ?_
    change Continuous (fun g : GroupG => projX (g * h))
    exact continuous_coinduced_rng.comp (continuous_mul_const h)
  have hproj_meas : Measurable projX := continuous_coinduced_rng.measurable
  ext S hS
  rw [Measure.map_apply hcont_rX.measurable hS]
  let D' : Set GroupG := (fun g => g * h) '' fdoG
  have hD'_meas : MeasurableSet D' :=
    (Homeomorph.mulRight h).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      measurableSet_fdoG
  have hD'_disj : Pairwise (Function.onFun Disjoint fun γ : LatticeGamma =>
      (fun g => gammaToG γ * g) '' D') := by
    intro γ₁ γ₂ hne
    have h1 : (fun g => gammaToG γ₁ * g) '' D' =
        (fun g => g * h) '' ((fun g => gammaToG γ₁ * g) '' fdoG) := by
      ext g; simp only [D', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨gammaToG γ₁ * x, ⟨x, hx, rfl⟩, mul_assoc _ _ _⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x * h, ⟨x, hx, rfl⟩, (mul_assoc _ _ _).symm⟩
    have h2 : (fun g => gammaToG γ₂ * g) '' D' =
        (fun g => g * h) '' ((fun g => gammaToG γ₂ * g) '' fdoG) := by
      ext g; simp only [D', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨gammaToG γ₂ * x, ⟨x, hx, rfl⟩, mul_assoc _ _ _⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x * h, ⟨x, hx, rfl⟩, (mul_assoc _ _ _).symm⟩
    change Disjoint ((fun g => gammaToG γ₁ * g) '' D') ((fun g => gammaToG γ₂ * g) '' D')
    rw [h1, h2]
    exact Set.disjoint_image_of_injective (mul_left_injective h) (pairwise_disjoint_gamma_fdoG hne)
  have hD'_null : muG (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' D')ᶜ = 0 := by
    have heq : (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' D')ᶜ =
        (fun g => g * h) '' (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG)ᶜ := by
      have himg : (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' D') =
          (fun g => g * h) '' (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG) := by
        ext g
        simp only [D', Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨γ, _, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨gammaToG γ * x, ⟨γ, x, hx, rfl⟩, mul_assoc _ _ _⟩
        · rintro ⟨_, ⟨γ, x, hx, rfl⟩, rfl⟩
          exact ⟨γ, x * h, ⟨x, hx, rfl⟩, (mul_assoc _ _ _).symm⟩
      rw [himg]
      exact ((Equiv.mulRight h).image_compl _).symm
    rw [heq]
    have hmeasU : MeasurableSet (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG)ᶜ :=
      (MeasurableSet.iUnion fun γ =>
        (Homeomorph.mulLeft (gammaToG γ)).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
          measurableSet_fdoG).compl
    have hmeas_img : MeasurableSet ((fun g => g * h) ''
        (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG)ᶜ) :=
      (Homeomorph.mulRight h).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hmeasU
    have h1 := congr_arg (fun μ : Measure GroupG => μ ((fun g => g * h) ''
        (⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG)ᶜ)) (muG_right_invariant h)
    rw [Measure.map_apply (continuous_mul_const h).measurable hmeas_img,
      Set.preimage_image_eq _ (mul_left_injective h)] at h1
    rw [← h1, muG_compl_iUnion_fdoG]
  have hRHS : liouvilleMeasure S =
      ∫⁻ g, S.indicator (1 : PhaseSpaceX → ENNReal) (projX g) *
        fdoG.indicator (1 : GroupG → ENNReal) g ∂muG := by
    rw [liouvilleMeasure_eq_map_restrict_fdoG, Measure.map_apply hproj_meas hS,
      ← lintegral_indicator_one (hproj_meas hS), ← lintegral_indicator measurableSet_fdoG]
    congr 1; ext g
    by_cases hg : g ∈ fdoG <;> by_cases hS' : projX g ∈ S <;> simp [hg, hS']
  have hLHS : liouvilleMeasure ((fun x => rightMulX x h) ⁻¹' S) =
      ∫⁻ g in D', S.indicator (1 : PhaseSpaceX → ENNReal) (projX g) ∂muG := by
    rw [liouvilleMeasure_eq_map_restrict_fdoG,
      Measure.map_apply hproj_meas (hcont_rX.measurable hS),
      ← lintegral_indicator_one (hproj_meas (hcont_rX.measurable hS))]
    have hmp : MeasurePreserving (fun g => g * h) muG muG :=
      ⟨(continuous_mul_const h).measurable, muG_right_invariant h⟩
    have hcomp := hmp.setLIntegral_comp_emb (Homeomorph.mulRight h).measurableEmbedding
      (fun g => S.indicator (1 : PhaseSpaceX → ENNReal) (projX g)) fdoG
    rw [← hcomp]
    rfl
  rw [hLHS, hRHS]
  have hf_meas : Measurable (fun g : GroupG =>
      S.indicator (1 : PhaseSpaceX → ENNReal) (projX g) *
        fdoG.indicator (1 : GroupG → ENNReal) g) :=
    ((measurable_const.indicator hS).comp hproj_meas).mul
      (measurable_const.indicator measurableSet_fdoG)
  rw [lintegral_muG_eq_tsum_of_tiling hD'_meas hD'_disj hD'_null hf_meas]
  have hproj_γ : ∀ (γ : LatticeGamma) (g : GroupG), projX (gammaToG γ * g) = projX g :=
    fun γ g => (Quot.sound ⟨γ, rfl⟩).symm
  simp_rw [hproj_γ]
  have htsum_sw :
      (∑' γ : LatticeGamma, ∫⁻ g in D', S.indicator (1 : PhaseSpaceX → ENNReal) (projX g) *
          fdoG.indicator (1 : GroupG → ENNReal) (gammaToG γ * g) ∂muG) =
      ∫⁻ g in D', ∑' γ : LatticeGamma, S.indicator (1 : PhaseSpaceX → ENNReal) (projX g) *
          fdoG.indicator (1 : GroupG → ENNReal) (gammaToG γ * g) ∂muG :=
    (lintegral_tsum fun γ =>
      (((measurable_const.indicator hS).comp hproj_meas).mul
        ((measurable_const.indicator measurableSet_fdoG).comp (continuous_const_mul _).measurable)).aemeasurable).symm
  rw [htsum_sw]
  simp_rw [ENNReal.tsum_mul_left]
  refine (lintegral_congr_ae ?_).symm
  filter_upwards [ae_restrict_of_ae indicator_fdoG_tsum_ae] with g hg
  rw [hg, mul_one]

/-! ### 7. Poincaré Unfolding (`lintegral` and Bochner `integral` Versions) -/

/-- Automorphization (Poincaré series) `x ↦ ∑' γ : Γ, φ(γ g)` for `ENNReal`-valued functions. -/
noncomputable def automorphizeENNReal (φ : GroupG → ENNReal) : PhaseSpaceX → ENNReal :=
  Quot.lift (fun g => ∑' γ : LatticeGamma, φ (gammaToG γ * g)) fun g₁ g₂ ⟨γ₀, hγ₀⟩ => by
    subst hγ₀
    have heq : (fun γ : LatticeGamma => φ (gammaToG γ * (gammaToG γ₀ * g₁))) =
        fun γ => φ (gammaToG (γ * γ₀) * g₁) := by
      ext γ; rw [map_mul, mul_assoc]
    rw [heq]
    exact ((Equiv.mulRight γ₀).tsum_eq fun γ => φ (gammaToG γ * g₁)).symm

@[simp]
lemma automorphizeENNReal_projX (φ : GroupG → ENNReal) (g : GroupG) :
    automorphizeENNReal φ (projX g) = ∑' γ : LatticeGamma, φ (gammaToG γ * g) := rfl

lemma automorphizeENNReal_eq_tsum_out (φ : GroupG → ENNReal) (x : PhaseSpaceX) :
    automorphizeENNReal φ x = ∑' γ : LatticeGamma, φ (gammaToG γ * Quot.out x) := by
  conv_lhs => rw [← Quot.out_eq x]
  rfl

/-- Automorphization (Poincaré series) `x ↦ ∑' γ : Γ, φ(γ g)` for `ℂ`-valued functions. -/
noncomputable def automorphizeComplex (φ : GroupG → ℂ) : PhaseSpaceX → ℂ :=
  Quot.lift (fun g => ∑' γ : LatticeGamma, φ (gammaToG γ * g)) fun g₁ g₂ ⟨γ₀, hγ₀⟩ => by
    subst hγ₀
    have heq : (fun γ : LatticeGamma => φ (gammaToG γ * (gammaToG γ₀ * g₁))) =
        fun γ => φ (gammaToG (γ * γ₀) * g₁) := by
      ext γ; rw [map_mul, mul_assoc]
    rw [heq]
    exact ((Equiv.mulRight γ₀).tsum_eq fun γ => φ (gammaToG γ * g₁)).symm

@[simp]
lemma automorphizeComplex_projX (φ : GroupG → ℂ) (g : GroupG) :
    automorphizeComplex φ (projX g) = ∑' γ : LatticeGamma, φ (gammaToG γ * g) := rfl

private lemma projX_eq_iff (g₁ g₂ : GroupG) : projX g₁ = projX g₂ ↔ gammaLeftRel g₁ g₂ := by
  constructor
  · intro hEq
    let P : PhaseSpaceX → Prop := Quot.lift (fun g => gammaLeftRel g₁ g) fun a b ⟨γ, hγ⟩ => by
      apply propext
      constructor
      · rintro ⟨γ', hγ'⟩
        exact ⟨γ * γ', by rw [map_mul, mul_assoc, hγ', hγ]⟩
      · rintro ⟨γ', hγ'⟩
        exact ⟨γ⁻¹ * γ', by rw [map_mul, mul_assoc, hγ', ← hγ, ← mul_assoc, ← map_mul,
          inv_mul_cancel, map_one, one_mul]⟩
    have h1 : P (projX g₁) := ⟨1, by simp⟩
    rw [hEq] at h1
    exact h1
  · exact Quot.sound

private lemma isOpenMap_projX : IsOpenMap projX := by
  intro U hU
  change IsOpen (projX ⁻¹' (projX '' U))
  have hpre : projX ⁻¹' (projX '' U) = ⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hgu⟩
      rcases (projX_eq_iff u g).mp hgu with ⟨γ, rfl⟩
      exact ⟨γ, u, hu, rfl⟩
    · rintro ⟨γ, u, hu, rfl⟩
      exact ⟨u, hu, Quot.sound ⟨γ, rfl⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun γ => (Homeomorph.mulLeft (gammaToG γ)).isOpenMap U hU

private lemma projX_injOn_fdoG : Set.InjOn projX fdoG := by
  intro g₁ hg₁ g₂ hg₂ hEq
  rcases (projX_eq_iff g₁ g₂).mp hEq with ⟨γ, hγ⟩
  by_cases h1 : γ = 1
  · simpa [h1] using hγ
  · exfalso
    have hdisj := pairwise_disjoint_gamma_fdoG h1
    have hmem1 : g₂ ∈ (fun g => gammaToG γ * g) '' fdoG := ⟨g₁, hg₁, hγ⟩
    have hmem2 : g₂ ∈ (fun g => gammaToG 1 * g) '' fdoG := ⟨g₂, hg₂, by simp⟩
    exact Set.disjoint_left.mp hdisj hmem1 hmem2

private lemma aemeasurable_of_measurable_comp_projX {f : PhaseSpaceX → ENNReal}
    (hf : Measurable (f ∘ projX)) :
    AEMeasurable f liouvilleMeasure := by
  let UX : Set PhaseSpaceX := projX '' fdoG
  have hUX_open : IsOpen UX := isOpenMap_projX fdoG isOpen_fdoG
  classical
  let s : PhaseSpaceX → GroupG := fun x =>
    if hx : x ∈ UX then Classical.choose hx else 1
  have hs_mem : ∀ {x : PhaseSpaceX} (hx : x ∈ UX), s x ∈ fdoG ∧ projX (s x) = x := by
    intro x hx
    simp only [s, dite_eq_left, hx]
    exact Classical.choose_spec hx
  have hs_meas : Measurable s := by
    refine measurable_of_isOpen fun V hV => ?_
    have hpre : s ⁻¹' V = (projX '' (fdoG ∩ V)) ∪ (if (1 : GroupG) ∈ V then UXᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ UX
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff]
        constructor
        · intro hV'
          left
          exact ⟨s x, ⟨(hs_mem hx).1, hV'⟩, (hs_mem hx).2⟩
        · rintro (⟨g, ⟨hg_fdo, hg_V⟩, rfl⟩ | hcontr)
          · have heq : s (projX g) = g :=
              projX_injOn_fdoG (hs_mem hx).1 hg_fdo (hs_mem hx).2
            rwa [heq]
          · split_ifs at hcontr with h1
            · exact (hcontr hx).elim
            · exact hcontr.elim
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff]
        have hsx : s x = 1 := by simp [s, hx]
        rw [hsx]
        constructor
        · intro h1; right; simp [h1, hx]
        · rintro (⟨g, ⟨hg_fdo, -⟩, rfl⟩ | h2)
          · exact (hx ⟨g, hg_fdo, rfl⟩).elim
          · split_ifs at h2 with h1
            · exact h1
            · exact h2.elim
    rw [hpre]
    refine (isOpenMap_projX (fdoG ∩ V) (isOpen_fdoG.inter hV)).measurableSet.union ?_
    split_ifs
    · exact hUX_open.measurableSet.compl
    · exact MeasurableSet.empty
  refine ⟨(f ∘ projX) ∘ s, hf.comp hs_meas, ?_⟩
  have hcompl_zero : liouvilleMeasure UXᶜ = 0 := by
    rw [liouvilleMeasure_eq_map_restrict_fdoG,
      Measure.map_apply continuous_coinduced_rng.measurable hUX_open.measurableSet.compl,
      Measure.restrict_apply (continuous_coinduced_rng.measurable hUX_open.measurableSet.compl)]
    have hempty : projX ⁻¹' UXᶜ ∩ fdoG = ∅ := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hnot hg
      exact hnot ⟨g, hg, rfl⟩
    rw [hempty, measure_empty]
  filter_upwards [mem_ae_iff.mpr hcompl_zero] with x hx
  have hx' : x ∈ UX := by simpa using hx
  change f x = f (projX (s x))
  rw [(hs_mem hx').2]

/-- Poincaré unfolding identity for `ENNReal`-valued measurable functions. -/
theorem poincare_unfolding_lintegral (Ψ : PhaseSpaceX → ENNReal) (hΨ : Measurable Ψ)
    (φ : GroupG → ENNReal) (hφ : Measurable φ) :
    ∫⁻ g, Ψ (projX g) * φ g ∂muG =
      ∫⁻ x, Ψ x * automorphizeENNReal φ x ∂liouvilleMeasure := by
  have hproj_meas : Measurable projX := continuous_coinduced_rng.measurable
  have hprod_meas : Measurable (fun g : GroupG => Ψ (projX g) * φ g) :=
    (hΨ.comp hproj_meas).mul hφ
  rw [lintegral_muG_eq_tsum_of_tiling measurableSet_fdoG pairwise_disjoint_gamma_fdoG
    muG_compl_iUnion_fdoG hprod_meas]
  have hproj_γ : ∀ (γ : LatticeGamma) (g : GroupG), projX (gammaToG γ * g) = projX g :=
    fun γ g => (Quot.sound ⟨γ, rfl⟩).symm
  simp_rw [hproj_γ]
  have htsum_sw :
      (∑' γ : LatticeGamma, ∫⁻ g in fdoG, Ψ (projX g) * φ (gammaToG γ * g) ∂muG) =
      ∫⁻ g in fdoG, ∑' γ : LatticeGamma, Ψ (projX g) * φ (gammaToG γ * g) ∂muG :=
    (lintegral_tsum fun γ =>
      ((hΨ.comp hproj_meas).mul (hφ.comp (continuous_const_mul _).measurable)).aemeasurable).symm
  rw [htsum_sw]
  simp_rw [ENNReal.tsum_mul_left]
  have hcomp_meas : Measurable ((fun x => Ψ x * automorphizeENNReal φ x) ∘ projX) := by
    refine (hΨ.comp hproj_meas).mul ?_
    change Measurable (fun g => automorphizeENNReal φ (projX g))
    simp_rw [automorphizeENNReal_projX]
    exact Measurable.tsum fun γ => hφ.comp (continuous_const_mul _).measurable
  have hauto_aem : AEMeasurable (fun x => Ψ x * automorphizeENNReal φ x) liouvilleMeasure :=
    aemeasurable_of_measurable_comp_projX hcomp_meas
  rw [liouvilleMeasure_eq_map_restrict_fdoG] at hauto_aem ⊢
  rw [lintegral_map' hauto_aem hproj_meas.aemeasurable]
  rfl

/-! ### 8. Discreteness of `Γ` in `G` and Bochner Poincaré Unfolding -/

private lemma finite_gamma_in_compact {C : Set GroupG} (hC : IsCompact C) :
    {γ : LatticeGamma | gammaToG γ ∈ C}.Finite := by
  let K : Set ℍ := Prod.fst '' (iwasawaEquiv.symm '' C)
  have hK_comp : IsCompact K := (hC.image iwasawaEquiv.symm.continuous).image continuous_fst
  obtain ⟨R, hR⟩ := hK_comp.exists_bound_of_continuousOn
    (UpperHalfPlane.continuous_coe.continuousOn)
  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε > 0, ∀ z ∈ K, ε ≤ z.im := by
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK_comp.exists_isMinOn hKne UpperHalfPlane.continuous_im.continuousOn
      exact ⟨z₀.im, z₀.im_pos, fun z hz => hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun z hz => by simp [hKne] at hz⟩
  let M : ℝ := Real.sqrt (max R 0) + (Real.sqrt ε)⁻¹ * (1 + max R 0) + 1
  have hM_bound : ∀ A : SL(2, ℤ), toG (slZToSLR A) ∈ C →
      ∀ i j : Fin 2, |(A : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ ⌈M⌉ := by
    intro A hA i j
    have hzK : (iwasawaEquiv.symm (toG (slZToSLR A))).1 ∈ K :=
      ⟨iwasawaEquiv.symm (toG (slZToSLR A)), ⟨toG (slZToSLR A), hA, rfl⟩, rfl⟩
    set z := (iwasawaEquiv.symm (toG (slZToSLR A))).1
    set θbar := (iwasawaEquiv.symm (toG (slZToSLR A))).2
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective θbar
    have hEq : iwasawaRaw z θ = toG (slZToSLR A) := by
      have h1 := iwasawaEquiv.apply_symm_apply (toG (slZToSLR A))
      change iwasawaG z θbar = toG (slZToSLR A) at h1
      rwa [← hθ] at h1
    have hnorm : ‖(z : ℂ)‖ ≤ R := hR z hzK
    have hre_le : |z.re| ≤ max R 0 :=
      (Complex.abs_re_le_norm (z : ℂ)).trans (hnorm.trans (le_max_left R 0))
    have him_le : z.im ≤ max R 0 :=
      (le_abs_self z.im).trans ((Complex.abs_im_le_norm (z : ℂ)).trans (hnorm.trans (le_max_left R 0)))
    have hε_le : ε ≤ z.im := hε z hzK
    have hsq_le : Real.sqrt z.im ≤ Real.sqrt (max R 0) := Real.sqrt_le_sqrt him_le
    have hsq_inv_le : (Real.sqrt z.im)⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hε_pos) (Real.sqrt_le_sqrt hε_le)
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hmat : slZToSLR A = slN z.re * slA z.im z.im_pos * slK θ ∨
        slZToSLR A = -(slN z.re * slA z.im z.im_pos * slK θ) :=
      (toG_eq_iff _ _).mp hEq.symm
    have habs_entry : |((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ)| ≤ M := by
      have hval : |((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ)| =
          |((slN z.re * slA z.im z.im_pos * slK θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j| := by
        rcases hmat with h | h
        · have := congr_arg (fun B : SL(2, ℝ) => (B : Matrix (Fin 2) (Fin 2) ℝ) i j) h
          simpa [slZToSLR] using congr_arg abs this
        · have := congr_arg (fun B : SL(2, ℝ) => (B : Matrix (Fin 2) (Fin 2) ℝ) i j) h
          simpa [slZToSLR, abs_neg] using congr_arg abs this
      rw [hval]
      have hnn1 : 0 ≤ Real.sqrt z.im := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ (Real.sqrt z.im)⁻¹ := inv_nonneg.mpr hnn1
      have hnnR : 0 ≤ max R 0 := le_max_right R 0
      have hnnE : 0 ≤ (Real.sqrt ε)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hnnS : 0 ≤ Real.sqrt (max R 0) := Real.sqrt_nonneg _
      have hprod_le : |z.re| * (Real.sqrt z.im)⁻¹ ≤ max R 0 * (Real.sqrt ε)⁻¹ :=
        mul_le_mul hre_le hsq_inv_le hnn2 hnnR
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        have h1 : Real.sqrt z.im * |Real.cos θ| ≤ Real.sqrt (max R 0) :=
          (mul_le_of_le_one_right hnn1 hcos).trans hsq_le
        have h2 : |z.re| * (Real.sqrt z.im)⁻¹ * |Real.sin θ| ≤ max R 0 * (Real.sqrt ε)⁻¹ :=
          (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hnn2) hsin).trans hprod_le
        dsimp only [M]
        nlinarith
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        have h1 : Real.sqrt z.im * |Real.sin θ| ≤ Real.sqrt (max R 0) :=
          (mul_le_of_le_one_right hnn1 hsin).trans hsq_le
        have h2 : |z.re| * (Real.sqrt z.im)⁻¹ * |Real.cos θ| ≤ max R 0 * (Real.sqrt ε)⁻¹ :=
          (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hnn2) hcos).trans hprod_le
        dsimp only [M]
        nlinarith
      · rw [abs_of_nonneg hnn1]
        have h1 : (Real.sqrt z.im)⁻¹ * |Real.sin θ| ≤ (Real.sqrt ε)⁻¹ :=
          (mul_le_of_le_one_right hnn2 hsin).trans hsq_inv_le
        dsimp only [M]
        nlinarith
      · rw [abs_of_nonneg hnn1]
        have h1 : (Real.sqrt z.im)⁻¹ * |Real.cos θ| ≤ (Real.sqrt ε)⁻¹ :=
          (mul_le_of_le_one_right hnn2 hcos).trans hsq_inv_le
        dsimp only [M]
        nlinarith
    have hcast : ((|(A : Matrix (Fin 2) (Fin 2) ℤ) i j| : ℤ) : ℝ) ≤ (⌈M⌉ : ℝ) := by
      rw [Int.cast_abs]
      exact habs_entry.trans (Int.le_ceil M)
    exact_mod_cast hcast
  let S_mat : Set SL(2, ℤ) := {A : SL(2, ℤ) | toG (slZToSLR A) ∈ C}
  have hS_mat_fin : S_mat.Finite := by
    let box : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-⌈M⌉) ⌈M⌉
    have hbox_fin : box.Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine (hbox_fin.preimage Subtype.val_injective.injOn).subset fun A hA => ?_
    intro i _ j _
    exact abs_le.mp (hM_bound A hA i j)
  have hsub : {γ : LatticeGamma | gammaToG γ ∈ C} ⊆ QuotientGroup.mk '' S_mat := by
    intro γ hγ
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    exact ⟨A, hγ, rfl⟩
  exact (hS_mat_fin.image _).subset hsub

private lemma continuous_automorphizeComplex {φ : GroupG → ℂ} (hφ : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    Continuous (automorphizeComplex φ) := by
  refine continuous_coinduced_dom.mpr ?_
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds g₀
  let C : Set GroupG := tsupport φ * V⁻¹
  have hC_comp : IsCompact C := hφ_supp.mul hV_comp.inv
  have hS_fin : {γ : LatticeGamma | gammaToG γ ∈ C}.Finite := finite_gamma_in_compact hC_comp
  let F : Finset LatticeGamma := hS_fin.toFinset
  have hev : (fun g => automorphizeComplex φ (projX g)) =ᶠ[𝓝 g₀]
      fun g => ∑ γ ∈ F, φ (gammaToG γ * g) := by
    filter_upwards [hV_nhds] with g hg
    rw [automorphizeComplex_projX]
    refine tsum_eq_sum fun γ hγ => ?_
    by_contra hne
    have hmem : gammaToG γ * g ∈ tsupport φ := subset_tsupport φ hne
    have hγC : gammaToG γ ∈ C := by
      refine ⟨gammaToG γ * g, hmem, g⁻¹, Set.mem_inv.mpr (by simpa using hg), ?_⟩
      simp
    exact hγ (hS_fin.mem_toFinset.mpr hγC)
  have hcont_fin : ContinuousAt (fun g => ∑ γ ∈ F, φ (gammaToG γ * g)) g₀ :=
    (continuous_finsetSum F fun γ _ => hφ.comp (continuous_const_mul _)).continuousAt
  exact hcont_fin.congr hev.symm

/-- Bochner-integral Poincaré unfolding for continuous compactly supported `φ : G → ℂ`
    and continuous `Ψ : X → ℂ`. -/
theorem poincare_unfolding_integral (Ψ : PhaseSpaceX → ℂ) (hΨ : Continuous Ψ)
    (φ : GroupG → ℂ) (hφ : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∫ g, Ψ (projX g) * φ g ∂muG =
      ∫ x, Ψ x * automorphizeComplex φ x ∂liouvilleMeasure := by
  have hproj_cont : Continuous projX := continuous_coinduced_rng
  have hproj_meas : Measurable projX := hproj_cont.measurable
  have hcont_prod : Continuous (fun g : GroupG => Ψ (projX g) * φ g) :=
    (hΨ.comp hproj_cont).mul hφ
  have hsupp_prod : HasCompactSupport (fun g : GroupG => Ψ (projX g) * φ g) :=
    hφ_supp.mul_left
  have hint_G : Integrable (fun g : GroupG => Ψ (projX g) * φ g) muG :=
    hcont_prod.integrable_of_hasCompactSupport hsupp_prod
  let U : Set GroupG := ⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) '' fdoG
  have hmeas_piece : ∀ γ : LatticeGamma, MeasurableSet ((fun g => gammaToG γ * g) '' fdoG) :=
    fun γ => (Homeomorph.mulLeft (gammaToG γ)).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      measurableSet_fdoG
  have hG_eq_U : ∫ g, Ψ (projX g) * φ g ∂muG = ∫ g in U, Ψ (projX g) * φ g ∂muG := by
    conv_lhs => rw [← setIntegral_univ, ← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr muG_compl_iUnion_fdoG)]
    simp only [Measure.restrict_univ]
    rfl
  have hU_eq_tsum : ∫ g in U, Ψ (projX g) * φ g ∂muG =
      ∑' γ : LatticeGamma, ∫ g in (fun g => gammaToG γ * g) '' fdoG, Ψ (projX g) * φ g ∂muG :=
    integral_iUnion hmeas_piece pairwise_disjoint_gamma_fdoG hint_G.integrableOn
  have hpiece : ∀ γ : LatticeGamma,
      ∫ g in (fun g => gammaToG γ * g) '' fdoG, Ψ (projX g) * φ g ∂muG =
      ∫ g in fdoG, Ψ (projX g) * φ (gammaToG γ * g) ∂muG := by
    intro γ
    have hmp : MeasurePreserving (fun g => gammaToG γ * g) muG muG :=
      ⟨(continuous_const_mul _).measurable, muG_left_invariant _⟩
    have h1 := hmp.setIntegral_image_emb (Homeomorph.mulLeft (gammaToG γ)).measurableEmbedding
      (fun g => Ψ (projX g) * φ g) fdoG
    rw [h1]
    congr 1; ext g
    have hproj_γ : projX (gammaToG γ * g) = projX g := (Quot.sound ⟨γ, rfl⟩).symm
    rw [hproj_γ]
  have hsumm : (∑' γ : LatticeGamma, ∫⁻ g in fdoG, ‖Ψ (projX g) * φ (gammaToG γ * g)‖ₑ ∂muG) ≠ ⊤ := by
    have heq := lintegral_muG_eq_tsum_of_tiling measurableSet_fdoG pairwise_disjoint_gamma_fdoG
      muG_compl_iUnion_fdoG (hcont_prod.enorm.measurable)
    have hproj_γ : ∀ (γ : LatticeGamma) (g : GroupG), projX (gammaToG γ * g) = projX g :=
      fun γ g => (Quot.sound ⟨γ, rfl⟩).symm
    simp_rw [hproj_γ] at heq
    rw [← heq]
    exact hint_G.hasFiniteIntegral.ne
  have htsum_eq : ∑' γ : LatticeGamma, ∫ g in fdoG, Ψ (projX g) * φ (gammaToG γ * g) ∂muG =
      ∫ g in fdoG, ∑' γ : LatticeGamma, Ψ (projX g) * φ (gammaToG γ * g) ∂muG := by
    rw [integral_tsum]
    · intro γ
      exact ((hΨ.comp hproj_cont).mul (hφ.comp (continuous_const_mul _))).aestronglyMeasurable
    · exact hsumm
  have hfactor : ∀ g : GroupG,
      (∑' γ : LatticeGamma, Ψ (projX g) * φ (gammaToG γ * g)) =
        Ψ (projX g) * automorphizeComplex φ (projX g) := by
    intro g
    rw [automorphizeComplex_projX, tsum_mul_left]
  rw [hG_eq_U, hU_eq_tsum]
  simp_rw [hpiece]
  rw [htsum_eq]
  simp_rw [hfactor]
  have hcont_auto : Continuous (fun x : PhaseSpaceX => Ψ x * automorphizeComplex φ x) :=
    hΨ.mul (continuous_automorphizeComplex hφ hφ_supp)
  rw [liouvilleMeasure_eq_map_restrict_fdoG,
    integral_map hproj_meas.aemeasurable hcont_auto.aestronglyMeasurable]

/-! ### 9. Smoothness, Continuity, and First-Order / Casimir Integration by Parts on `X` -/

private lemma exists_sl2_rep (x : PhaseSpaceX) : ∃ A : SL(2, ℝ), x = projX (toG A) := by
  rcases Quot.exists_rep x with ⟨g, rfl⟩
  rcases QuotientGroup.mk_surjective g with ⟨A, rfl⟩
  exact ⟨A, rfl⟩

private lemma rightMulX_projX_toG (A B : SL(2, ℝ)) :
    rightMulX (projX (toG A)) (toG B) = projX (toG (A * B)) := by
  change projX (toG A * toG B) = projX (toG (A * B))
  rw [← toG_mul]

private lemma rightMulX_mul (x : PhaseSpaceX) (g₁ g₂ : GroupG) :
    rightMulX (rightMulX x g₁) g₂ = rightMulX x (g₁ * g₂) := by
  rcases Quot.exists_rep x with ⟨g₀, rfl⟩
  change projX ((g₀ * g₁) * g₂) = projX (g₀ * (g₁ * g₂))
  rw [mul_assoc]

private lemma rightMulX_one (x : PhaseSpaceX) : rightMulX x 1 = x := by
  rcases Quot.exists_rep x with ⟨g₀, rfl⟩
  change projX (g₀ * 1) = projX g₀
  rw [mul_one]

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

private lemma expMat_add (Z : ChevalleyDir) (s t : ℝ) :
    expMat Z (s + t) = expMat Z s * expMat Z t := by
  cases Z
  · exact slN_add s t
  · exact slExpEMinus_add s t
  · exact slExpH_add s t

private lemma expDirG_zero (Z : ChevalleyDir) : expDirG Z 0 = 1 := by
  rw [← toG_expMat, expMat_zero]; rfl

private lemma expDirG_add (Z : ChevalleyDir) (s t : ℝ) :
    expDirG Z (s + t) = expDirG Z s * expDirG Z t := by
  rw [← toG_expMat, ← toG_expMat, ← toG_expMat, expMat_add, toG_mul]

private lemma continuous_expDirG (Z : ChevalleyDir) : Continuous (expDirG Z) := by
  have hmat : Continuous (expMat Z) := by
    cases Z
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j
      · exact Real.continuous_exp
      · exact continuous_const
      · exact continuous_const
      · exact Real.continuous_exp.comp continuous_neg
  have heq : expDirG Z = toG ∘ expMat Z := funext (fun s => (toG_expMat Z s).symm)
  rw [heq]
  exact continuous_coinduced_rng.comp hmat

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
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  rcases lt_trichotomy (M 1 1) 0 with hd | hd | hd
  · refine ⟨Real.pi, ?_⟩
    simp [chartD, matToE4]; linarith
  · have hc_ne : M 1 0 ≠ 0 := by
      intro hc; rw [hd, hc] at hdet; norm_num at hdet
    rcases lt_or_gt_of_ne hc_ne with hc | hc
    · refine ⟨Real.pi / 2, ?_⟩
      simp [chartD, matToE4]; linarith
    · refine ⟨-(Real.pi / 2), ?_⟩
      simp [chartD, matToE4]; linarith
  · refine ⟨0, ?_⟩
    simp [chartD, matToE4]; linarith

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
        fun q : E4 => q.2.1 * q.2.1 + q.2.2 * q.2.2 := by ext q; ring
    rw [h_eq]; exact (hc.mul hc).add (hd.mul hd)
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
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
  let q : E4 := matToE4 M
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  let c' := chartC θ₀ q; let d' := chartD θ₀ q
  have hd'_pos : 0 < d' := hA
  let r2 := c ^ 2 + d ^ 2
  have h_r2_eq : c' ^ 2 + d' ^ 2 = r2 := chartC_sq_add_chartD_sq θ₀ q
  have hr2_pos : 0 < r2 := by nlinarith [sq_nonneg c', h_r2_eq, hd'_pos]
  have hv : 0 < r2⁻¹ := inv_pos.mpr hr2_pos
  let r := Real.sqrt r2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have hd'_ne : d' ≠ 0 := hd'_pos.ne'
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  let φ := Real.arctan (-c' / d')
  have h_one_add : 1 + (-c' / d') ^ 2 = (r / d') ^ 2 := by
    have hd2_ne : d' ^ 2 ≠ 0 := pow_ne_zero 2 hd'_ne
    rw [div_pow, div_pow, hr_sq, ← h_r2_eq, neg_sq, add_div, div_self hd2_ne, add_comm]
  have h_sqrt_one_add : Real.sqrt (1 + (-c' / d') ^ 2) = r / d' := by
    rw [h_one_add, Real.sqrt_sq (div_nonneg hr_pos.le hd'_pos.le)]
  have hcos_φ : Real.cos φ = d' / r := by
    dsimp only [φ]; rw [Real.cos_arctan, h_sqrt_one_add, one_div_div]
  have hsin_φ : Real.sin φ = -c' / r := by
    dsimp only [φ]; rw [Real.sin_arctan, h_sqrt_one_add, div_div_div_cancel_right₀ hd'_ne]
  have h_trig := Real.sin_sq_add_cos_sq θ₀
  have hcos_θ : Real.cos (φ + θ₀) = d / r := by
    rw [Real.cos_add, hcos_φ, hsin_φ]
    dsimp only [c', d', chartC, chartD, q, matToE4, c, d]
    field_simp [hr_ne]; linear_combination M 1 1 * h_trig
  have hsin_θ : Real.sin (φ + θ₀) = -(c / r) := by
    rw [Real.sin_add, hcos_φ, hsin_φ]
    dsimp only [c', d', chartC, chartD, q, matToE4, c, d]
    field_simp [hr_ne]; linear_combination -(M 1 0) * h_trig
  have hdet : a * d - b * c = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe A
    rwa [Matrix.det_fin_two] at h
  have h00_val : r⁻¹ * (d / r) + ((a * c + b * d) / r2 * r) * (c / r) = a := by
    have h1 : d + (a * c + b * d) * c = a * r2 := by
      dsimp only [r2]; linear_combination -d * hdet
    have h2 : r⁻¹ * (d / r) = d / r2 := by
      rw [← hr_sq, sq, inv_eq_one_div, div_mul_div_comm, one_mul]
    have h3 : ((a * c + b * d) / r2 * r) * (c / r) = ((a * c + b * d) * c) / r2 := by
      rw [mul_assoc, mul_div_cancel₀ _ hr_ne, div_mul_eq_mul_div]
    rw [h2, h3, ← add_div, h1, mul_div_cancel_right₀ a hr2_ne]
  have h01_val : r⁻¹ * -(c / r) + ((a * c + b * d) / r2 * r) * (d / r) = b := by
    have h1 : -c + (a * c + b * d) * d = b * r2 := by
      dsimp only [r2]; linear_combination c * hdet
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
    · change _ = a; linear_combination h00_val
    · change _ = b; linear_combination h01_val
    · change _ = c; exact mul_div_cancel₀ c hr_ne
    · change _ = d; exact mul_div_cancel₀ d hr_ne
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
  exact (hf.contDiffAt (hU_open.mem_nhds h_mem)).comp q₀ (contDiffAt_localChart θ₀ hq₀)

private def vecDir : ChevalleyDir → E4 → E4
  | .E, q => ((0, q.1.1), (0, q.2.1))
  | .EMinus, q => ((q.1.2, 0), (q.2.2, 0))
  | .H, q => ((q.1.1, -q.1.2), (q.2.1, -q.2.2))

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
  let M : Matrix (Fin 2) (Fin 2) ℝ := A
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
    have hexp_pos : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c * Real.exp s) c 0 := fun c => by
      simpa using (Real.hasDerivAt_exp 0).const_mul c
    have hexp_neg : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c * Real.exp (-s)) (-c) 0 := fun c => by
      simpa using ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg' (0 : ℝ))).const_mul c
    exact ((hexp_pos (M 0 0)).prodMk (hexp_neg (M 0 1))).prodMk
      ((hexp_pos (M 1 0)).prodMk (hexp_neg (M 1 1)))

private lemma hasDerivAt_expDirG_chart {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (θ₀ : ℝ) (A : SL(2, ℝ)) (hA : 0 < chartD θ₀ (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
    (Z : ChevalleyDir) :
    HasDerivAt (fun s : ℝ => f (rightMulX (projX (toG A)) (expDirG Z s)))
      ((fderiv ℝ ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))
        (vecDir Z (matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)))) 0 := by
  let q₀ : E4 := matToE4 (A : Matrix (Fin 2) (Fin 2) ℝ)
  have hg_diff : DifferentiableAt ℝ ((iwasawaPullback f) ∘ (localChart θ₀)) q₀ :=
    (contDiffAt_infty.1 (contDiffAt_pullback_comp_localChart hf θ₀ hA) 1).differentiableAt_one
  have hγ' := hasDerivAt_matToE4_expMat A Z
  have h_comp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg_diff.hasFDerivAt hγ'
    (by simp [q₀, expMat_zero])
  have h_open : IsOpen {q : E4 | 0 < chartD θ₀ q} := by
    unfold chartD
    exact isOpen_lt continuous_const
      (((continuous_fst.comp continuous_snd).neg.mul continuous_const).add
        ((continuous_snd.comp continuous_snd).mul continuous_const))
  have h_ev_mem : {s : ℝ | matToE4 ((A * expMat Z s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ∈
      {q : E4 | 0 < chartD θ₀ q}} ∈ 𝓝 (0 : ℝ) :=
    hγ'.continuousAt.preimage_mem_nhds (h_open.mem_nhds (by simpa [q₀, expMat_zero] using hA))
  have h_ev_eq : (fun s : ℝ => f (rightMulX (projX (toG A)) (expDirG Z s))) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ => ((iwasawaPullback f) ∘ (localChart θ₀))
        (matToE4 ((A * expMat Z s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))) := by
    filter_upwards [h_ev_mem] with s hs
    rw [← toG_expMat, rightMulX_projX_toG]
    exact (iwasawaPullback_localChart_eq f θ₀ (A * expMat Z s) hs).symm
  exact h_comp.congr_of_eventuallyEq h_ev_eq

lemma hasDerivAt_expDirG_zero {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (Z : ChevalleyDir) (x : PhaseSpaceX) :
    HasDerivAt (fun s : ℝ => f (rightMulX x (expDirG Z s))) (derivLeft Z f x) 0 := by
  rcases exists_sl2_rep x with ⟨A, rfl⟩
  rcases exists_chartD_pos A with ⟨θ₀, hA⟩
  have h := hasDerivAt_expDirG_chart hf θ₀ A hA Z
  simpa [derivLeft, h.deriv] using h

lemma hasDerivAt_expDirG {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (Z : ChevalleyDir) (x : PhaseSpaceX) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (rightMulX x (expDirG Z t)))
      (derivLeft Z f (rightMulX x (expDirG Z s))) s := by
  have h0 : HasDerivAt (fun u : ℝ => f (rightMulX (rightMulX x (expDirG Z s)) (expDirG Z u)))
      (derivLeft Z f (rightMulX x (expDirG Z s))) (s - s) := by
    simpa only [sub_self] using hasDerivAt_expDirG_zero hf Z (rightMulX x (expDirG Z s))
  have h1 := h0.comp_sub_const s s
  convert h1 using 1
  ext t
  rw [rightMulX_mul, ← expDirG_add, add_sub_cancel]

lemma isSmoothOnX_derivLeft (Z : ChevalleyDir) {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    IsSmoothOnX (derivLeft Z f) := by
  intro p₀ hp₀
  have hp₀_pos : 0 < p₀.2.1 := hp₀
  let iwasawaE4 : ℝ × ℝ × ℝ → E4 := fun p =>
    let u := p.1; let v := p.2.1; let θ := p.2.2; let sv := Real.sqrt v
    ((sv * Real.cos θ - u * sv⁻¹ * Real.sin θ,
      sv * Real.sin θ + u * sv⁻¹ * Real.cos θ),
     (-(sv⁻¹ * Real.sin θ), sv⁻¹ * Real.cos θ))
  have h_mat_eq : ∀ (p : ℝ × ℝ × ℝ) (hp : 0 < p.2.1),
      matToE4 ((slN p.1 * slA p.2.1 hp * slK p.2.2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        iwasawaE4 p := by
    intro p hp
    ext <;> simp [matToE4, iwasawaE4, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hα : ContDiffAt ℝ ∞ iwasawaE4 p₀ := by
    have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) p₀ := contDiffAt_fst
    have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) p₀ :=
      contDiffAt_fst.comp p₀ contDiffAt_snd
    have hθ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) p₀ :=
      contDiffAt_snd.comp p₀ contDiffAt_snd
    have hsv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sqrt p.2.1) p₀ :=
      (Real.contDiffAt_sqrt hp₀_pos.ne').comp p₀ hv
    have hsv_inv := hsv.inv (Real.sqrt_pos.mpr hp₀_pos).ne'
    have hcos := Real.contDiff_cos.contDiffAt.comp p₀ hθ
    have hsin := Real.contDiff_sin.contDiffAt.comp p₀ hθ
    exact (((hsv.mul hcos).sub ((hu.mul hsv_inv).mul hsin)).prodMk
      ((hsv.mul hsin).add ((hu.mul hsv_inv).mul hcos))).prodMk
      ((hsv_inv.mul hsin).neg.prodMk (hsv_inv.mul hcos))
  let A₀ : SL(2, ℝ) := slN p₀.1 * slA p₀.2.1 hp₀_pos * slK p₀.2.2
  rcases exists_chartD_pos A₀ with ⟨θ₀, hA₀⟩
  have hA₀' : 0 < chartD θ₀ (iwasawaE4 p₀) := by rwa [← h_mat_eq p₀ hp₀_pos]
  let g : E4 → ℂ := (iwasawaPullback f) ∘ (localChart θ₀)
  have hg : ContDiffAt ℝ ∞ g (iwasawaE4 p₀) :=
    contDiffAt_pullback_comp_localChart hf θ₀ hA₀'
  have hg' : ContDiffAt ℝ (∞ : ℕ∞ω) (fderiv ℝ g) (iwasawaE4 p₀) :=
    hg.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) from le_rfl)
  have h_rhs : ContDiffAt ℝ ∞
      (fun p => (fderiv ℝ g (iwasawaE4 p)) (vecDir Z (iwasawaE4 p))) p₀ :=
    (hg'.comp p₀ hα).clm_apply ((contDiff_vecDir Z).contDiffAt.comp p₀ hα)
  have h_open1 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h_open2 : IsOpen {q : E4 | 0 < chartD θ₀ q} := by
    unfold chartD
    exact isOpen_lt continuous_const
      (((continuous_fst.comp continuous_snd).neg.mul continuous_const).add
        ((continuous_snd.comp continuous_snd).mul continuous_const))
  have h_ev_eq : iwasawaPullback (derivLeft Z f) =ᶠ[𝓝 p₀]
      fun p => (fderiv ℝ g (iwasawaE4 p)) (vecDir Z (iwasawaE4 p)) := by
    filter_upwards [h_open1.mem_nhds hp₀_pos,
      hα.continuousAt.preimage_mem_nhds (h_open2.mem_nhds hA₀')] with p hp1 hp2
    have hp1' : 0 < p.2.1 := hp1
    unfold iwasawaPullback
    simp only [hp1', ↓reduceDIte]
    let Ap : SL(2, ℝ) := slN p.1 * slA p.2.1 hp1' * slK p.2.2
    have hAp_D : 0 < chartD θ₀ (matToE4 (Ap : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rwa [h_mat_eq p hp1']
    have h_eq := (hasDerivAt_expDirG_chart hf θ₀ Ap hAp_D Z).deriv
    change derivLeft Z f (projX (toG Ap)) = (fderiv ℝ g (iwasawaE4 p)) (vecDir Z (iwasawaE4 p))
    rw [← h_mat_eq p hp1']
    exact h_eq
  exact (h_rhs.congr_of_eventuallyEq h_ev_eq).contDiffWithinAt

/-- Every smooth function `IsSmoothOnX f` is continuous on `PhaseSpaceX`. -/
lemma continuous_of_isSmoothOnX {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    Continuous f := by
  refine continuous_coinduced_dom.mpr ?_
  have hopen : IsOpenQuotientMap (Prod.map (id : ℍ → ℍ)
      (QuotientAddGroup.mk : ℝ → AddCircle Real.pi)) :=
    IsOpenQuotientMap.prodMap IsOpenQuotientMap.id QuotientAddGroup.isOpenQuotientMap_mk
  have hcomp_iw : Continuous (fun p : ℍ × AddCircle Real.pi => f (projX (iwasawaEquiv p))) := by
    refine (hopen.continuous_comp_iff).mp ?_
    have heq : (fun p : ℍ × ℝ => f (projX (iwasawaRaw p.1 p.2))) =
        fun p : ℍ × ℝ => iwasawaPullback f (p.1.re, p.1.im, p.2) := by
      ext ⟨z, θ⟩
      unfold iwasawaPullback
      simp only [z.im_pos, ↓reduceDIte]
      have hz : (⟨⟨z.re, z.im⟩, z.im_pos⟩ : ℍ) = z := by
        apply UpperHalfPlane.ext
        apply Complex.ext <;> rfl
      rw [hz]
    change Continuous (fun p : ℍ × ℝ => f (projX (iwasawaRaw p.1 p.2)))
    rw [heq]
    have hmap : Continuous (fun p : ℍ × ℝ => (p.1.re, p.1.im, p.2)) :=
      (UpperHalfPlane.continuous_re.comp continuous_fst).prodMk
        ((UpperHalfPlane.continuous_im.comp continuous_fst).prodMk continuous_snd)
    exact hf.continuousOn.comp_continuous hmap fun p => p.1.im_pos
  change Continuous (fun g : GroupG => f (projX g))
  have heq : (fun g : GroupG => f (projX g)) =
      (fun p => f (projX (iwasawaEquiv p))) ∘ iwasawaEquiv.symm := by
    ext g
    simp only [Function.comp_apply, iwasawaEquiv.apply_symm_apply]
  rw [heq]
  exact hcomp_iw.comp iwasawaEquiv.symm.continuous

lemma tsupport_derivLeft_subset (Z : ChevalleyDir) (F : PhaseSpaceX → ℂ) :
    tsupport (derivLeft Z F) ⊆ tsupport F := by
  have hsupp : Function.support (derivLeft Z F) ⊆ tsupport F := by
    intro x hx
    by_contra hnot
    have hopen : IsOpen (tsupport F)ᶜ := (isClosed_tsupport F).isOpen_compl
    have hcont : Continuous (fun s : ℝ => rightMulX x (expDirG Z s)) := by
      rcases Quot.exists_rep x with ⟨g, rfl⟩
      exact continuous_coinduced_rng.comp ((continuous_const_mul g).comp (continuous_expDirG Z))
    have hev : (fun s : ℝ => F (rightMulX x (expDirG Z s))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hmem : {s : ℝ | rightMulX x (expDirG Z s) ∈ (tsupport F)ᶜ} ∈ 𝓝 (0 : ℝ) :=
        (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (hopen.mem_nhds (by simpa [expDirG_zero, rightMulX_one] using hnot))
      filter_upwards [hmem] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have h0 : derivLeft Z F x = 0 := by
      unfold derivLeft
      rw [hev.deriv_eq]
      simp
    exact hx h0
  exact closure_minimal hsupp (isClosed_tsupport F)

private lemma integrable_mul_of_compact_support {F G : PhaseSpaceX → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hsupp : ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport F ⊆ K) :
    Integrable (fun x => F x * G x) liouvilleMeasure := by
  rcases hsupp with ⟨K, hK_comp, hK_sub⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hF.mul hG).continuousOn
  refine Integrable.of_bound (hF.mul hG).aestronglyMeasurable (max M 0)
    (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · exact (hM x hx).trans (le_max_left M 0)
  · have hFx : F x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hK_sub h))
    simp [hFx]

/-- First-order integration by parts for left-invariant Chevalley derivatives on `(X, m)`:
    `∫ (D_Z F) G dm = - ∫ F (D_Z G) dm` for smooth `F, G` with `F` compactly supported. -/
theorem derivLeft_ibp (Z : ChevalleyDir) (F G : PhaseSpaceX → ℂ)
    (hF : IsSmoothOnX F) (hG : IsSmoothOnX G)
    (hsupp : ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport F ⊆ K) :
    ∫ x, derivLeft Z F x * G x ∂liouvilleMeasure =
      -(∫ x, F x * derivLeft Z G x ∂liouvilleMeasure) := by
  have hDF : IsSmoothOnX (derivLeft Z F) := isSmoothOnX_derivLeft Z hF
  have hDG : IsSmoothOnX (derivLeft Z G) := isSmoothOnX_derivLeft Z hG
  have hF_cont : Continuous F := continuous_of_isSmoothOnX hF
  have hG_cont : Continuous G := continuous_of_isSmoothOnX hG
  have hDF_cont : Continuous (derivLeft Z F) := continuous_of_isSmoothOnX hDF
  have hDG_cont : Continuous (derivLeft Z G) := continuous_of_isSmoothOnX hDG
  rcases hsupp with ⟨K, hK_comp, hK_sub⟩
  have hDF_sub : tsupport (derivLeft Z F) ⊆ K := (tsupport_derivLeft_subset Z F).trans hK_sub
  let Φ : ℝ → PhaseSpaceX → ℂ := fun s x =>
    F (rightMulX x (expDirG Z s)) * G (rightMulX x (expDirG Z s))
  let Φ' : ℝ → PhaseSpaceX → ℂ := fun s x =>
    derivLeft Z F (rightMulX x (expDirG Z s)) * G (rightMulX x (expDirG Z s)) +
      F (rightMulX x (expDirG Z s)) * derivLeft Z G (rightMulX x (expDirG Z s))
  have hΦ_const : ∀ s : ℝ, ∫ x, Φ s x ∂liouvilleMeasure = ∫ x, F x * G x ∂liouvilleMeasure := by
    intro s
    have hcont_r : Continuous (fun x : PhaseSpaceX => rightMulX x (expDirG Z s)) :=
      continuous_coinduced_dom.mpr (continuous_coinduced_rng.comp (continuous_mul_const _))
    have hcont_l : Continuous (fun x : PhaseSpaceX => rightMulX x (expDirG Z (-s))) :=
      continuous_coinduced_dom.mpr (continuous_coinduced_rng.comp (continuous_mul_const _))
    let e : PhaseSpaceX ≃ₜ PhaseSpaceX :=
      { toFun := fun x => rightMulX x (expDirG Z s)
        invFun := fun x => rightMulX x (expDirG Z (-s))
        left_inv := fun x => by
          dsimp only
          rw [rightMulX_mul, ← expDirG_add, add_neg_cancel, expDirG_zero, rightMulX_one]
        right_inv := fun x => by
          dsimp only
          rw [rightMulX_mul, ← expDirG_add, neg_add_cancel, expDirG_zero, rightMulX_one]
        continuous_toFun := hcont_r
        continuous_invFun := hcont_l }
    have hmp : MeasurePreserving e.toMeasurableEquiv liouvilleMeasure liouvilleMeasure :=
      ⟨e.continuous.measurable, liouvilleMeasure_rightMul_invariant (expDirG Z s)⟩
    exact hmp.integral_comp' (g := fun x => F x * G x)
  have hcont_rX : ∀ s : ℝ, Continuous (fun x : PhaseSpaceX => rightMulX x (expDirG Z s)) := fun s =>
    continuous_coinduced_dom.mpr (continuous_coinduced_rng.comp (continuous_mul_const _))
  have hΦ_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (Φ s) liouvilleMeasure :=
    Filter.Eventually.of_forall fun s =>
      ((hF_cont.comp (hcont_rX s)).mul (hG_cont.comp (hcont_rX s))).aestronglyMeasurable
  have hΦ0_int : Integrable (Φ 0) liouvilleMeasure := by
    have heq : Φ 0 = fun x => F x * G x := by ext x; simp [Φ, expDirG_zero, rightMulX_one]
    rw [heq]
    exact integrable_mul_of_compact_support hF_cont hG_cont ⟨K, hK_comp, hK_sub⟩
  have hΦ'0_meas : AEStronglyMeasurable (Φ' 0) liouvilleMeasure :=
    (((hDF_cont.comp (hcont_rX 0)).mul (hG_cont.comp (hcont_rX 0))).add
      ((hF_cont.comp (hcont_rX 0)).mul (hDG_cont.comp (hcont_rX 0)))).aestronglyMeasurable
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    ((hDF_cont.mul hG_cont).add (hF_cont.mul hDG_cont)).continuousOn
  have hbound : ∀ᵐ x ∂liouvilleMeasure, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖Φ' s x‖ ≤ max M 0 := by
    refine Filter.Eventually.of_forall fun x s _ => ?_
    let y := rightMulX x (expDirG Z s)
    by_cases hy : y ∈ K
    · exact (hM y hy).trans (le_max_left M 0)
    · have h1 : F y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hK_sub h))
      have h2 : derivLeft Z F y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hDF_sub h))
      change ‖derivLeft Z F y * G y + F y * derivLeft Z G y‖ ≤ max M 0
      simp [h1, h2]
  have hdiff : ∀ᵐ x ∂liouvilleMeasure, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t => Φ t x) (Φ' s x) s :=
    Filter.Eventually.of_forall fun x s _ =>
      (hasDerivAt_expDirG hF Z x s).mul (hasDerivAt_expDirG hG Z x s)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hΦ_meas hΦ0_int hΦ'0_meas hbound
    (integrable_const (max M 0)) hdiff).2
  have hderiv_zero : HasDerivAt (fun s : ℝ => ∫ x, Φ s x ∂liouvilleMeasure) 0 0 := by
    have heq : (fun s : ℝ => ∫ x, Φ s x ∂liouvilleMeasure) =
        fun _ => ∫ x, F x * G x ∂liouvilleMeasure := funext hΦ_const
    rw [heq]
    exact hasDerivAt_const 0 _
  have hsum_zero : ∫ x, Φ' 0 x ∂liouvilleMeasure = 0 := hderiv_int.unique hderiv_zero
  have hΦ'0_eq : Φ' 0 = fun x => derivLeft Z F x * G x + F x * derivLeft Z G x := by
    ext x; simp [Φ', expDirG_zero, rightMulX_one]
  rw [hΦ'0_eq] at hsum_zero
  have hint1 : Integrable (fun x => derivLeft Z F x * G x) liouvilleMeasure :=
    integrable_mul_of_compact_support hDF_cont hG_cont ⟨K, hK_comp, hDF_sub⟩
  have hint2 : Integrable (fun x => F x * derivLeft Z G x) liouvilleMeasure :=
    integrable_mul_of_compact_support hF_cont hDG_cont ⟨K, hK_comp, hK_sub⟩
  rw [integral_add hint1 hint2] at hsum_zero
  exact eq_neg_of_add_eq_zero_left hsum_zero

/-- Second-order Casimir integration by parts for any smooth compactly supported observable `H`
    against any spectral eigenfunction `inp.specFun d σ` on `(X, m)`. -/
theorem casimir_ibp_obs (inp : PublishedAutomorphicInputs) (H : PhaseSpaceX → ℂ) (d : ℤ)
    (σ : inp.SpecIdx d) (hH : IsSmoothOnX H)
    (hsupp : ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) :
    ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
      (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure := by
  let f := inp.specFun d σ
  have hf : IsSmoothOnX f := inp.specFun_smooth d σ
  rcases hsupp with ⟨K, hK_comp, hK_sub⟩
  have hsub2 : ∀ Z₁ Z₂ : ChevalleyDir,
      ∫ x, derivLeft Z₁ (derivLeft Z₂ H) x * f x ∂liouvilleMeasure =
      ∫ x, H x * derivLeft Z₂ (derivLeft Z₁ f) x ∂liouvilleMeasure := by
    intro Z₁ Z₂
    have hD2H : IsSmoothOnX (derivLeft Z₂ H) := isSmoothOnX_derivLeft Z₂ hH
    have hD1f : IsSmoothOnX (derivLeft Z₁ f) := isSmoothOnX_derivLeft Z₁ hf
    have h1 := derivLeft_ibp Z₁ (derivLeft Z₂ H) f hD2H hf
      ⟨K, hK_comp, (tsupport_derivLeft_subset Z₂ H).trans hK_sub⟩
    have h2 := derivLeft_ibp Z₂ H (derivLeft Z₁ f) hH hD1f ⟨K, hK_comp, hK_sub⟩
    rw [h1, h2, neg_neg]
  have hint_pair : ∀ (Z₁ Z₂ : ChevalleyDir),
      Integrable (fun x => derivLeft Z₁ (derivLeft Z₂ H) x * f x) liouvilleMeasure := fun Z₁ Z₂ =>
    integrable_mul_of_compact_support
      (continuous_of_isSmoothOnX (isSmoothOnX_derivLeft Z₁ (isSmoothOnX_derivLeft Z₂ hH)))
      (continuous_of_isSmoothOnX hf)
      ⟨K, hK_comp, (tsupport_derivLeft_subset Z₁ _).trans
        ((tsupport_derivLeft_subset Z₂ H).trans hK_sub)⟩
  have hint_pair_f : ∀ (Z₁ Z₂ : ChevalleyDir),
      Integrable (fun x => H x * derivLeft Z₁ (derivLeft Z₂ f) x) liouvilleMeasure := fun Z₁ Z₂ =>
    integrable_mul_of_compact_support
      (continuous_of_isSmoothOnX hH)
      (continuous_of_isSmoothOnX (isSmoothOnX_derivLeft Z₁ (isSmoothOnX_derivLeft Z₂ hf)))
      ⟨K, hK_comp, hK_sub⟩
  have hLHS_eq : (fun x => casimirOmega H x * f x) =
      fun x => -(((1 / 4 : ℝ) : ℂ) * (derivLeft .H (derivLeft .H H) x * f x)) -
        ((1 / 2 : ℝ) : ℂ) * (derivLeft .E (derivLeft .EMinus H) x * f x +
          derivLeft .EMinus (derivLeft .E H) x * f x) := by
    ext x; unfold casimirOmega; ring
  have hRHS_eq : (fun x => H x * casimirOmega f x) =
      fun x => -(((1 / 4 : ℝ) : ℂ) * (H x * derivLeft .H (derivLeft .H f) x)) -
        ((1 / 2 : ℝ) : ℂ) * (H x * derivLeft .E (derivLeft .EMinus f) x +
          H x * derivLeft .EMinus (derivLeft .E f) x) := by
    ext x; unfold casimirOmega; ring
  have h_ibp : ∫ x, casimirOmega H x * f x ∂liouvilleMeasure =
      ∫ x, H x * casimirOmega f x ∂liouvilleMeasure := by
    have hL1 : Integrable (fun x => -(((1 / 4 : ℝ) : ℂ) *
        (derivLeft .H (derivLeft .H H) x * f x))) liouvilleMeasure :=
      ((hint_pair .H .H).const_mul _).neg
    have hL2 : Integrable (fun x => ((1 / 2 : ℝ) : ℂ) *
        (derivLeft .E (derivLeft .EMinus H) x * f x +
          derivLeft .EMinus (derivLeft .E H) x * f x)) liouvilleMeasure :=
      ((hint_pair .E .EMinus).add (hint_pair .EMinus .E)).const_mul _
    have hR1 : Integrable (fun x => -(((1 / 4 : ℝ) : ℂ) *
        (H x * derivLeft .H (derivLeft .H f) x))) liouvilleMeasure :=
      ((hint_pair_f .H .H).const_mul _).neg
    have hR2 : Integrable (fun x => ((1 / 2 : ℝ) : ℂ) *
        (H x * derivLeft .E (derivLeft .EMinus f) x +
          H x * derivLeft .EMinus (derivLeft .E f) x)) liouvilleMeasure :=
      ((hint_pair_f .E .EMinus).add (hint_pair_f .EMinus .E)).const_mul _
    rw [hLHS_eq, hRHS_eq, integral_sub hL1 hL2, integral_sub hR1 hR2,
      integral_neg, integral_neg,
      integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_add (hint_pair .E .EMinus) (hint_pair .EMinus .E),
      integral_add (hint_pair_f .E .EMinus) (hint_pair_f .EMinus .E),
      hsub2 .H .H, hsub2 .E .EMinus, hsub2 .EMinus .E, add_comm]
  rw [h_ibp]
  have hcas : (fun x => H x * casimirOmega f x) =
      fun x => (((inp.specKind d σ).mu : ℝ) : ℂ) * (H x * f x) := by
    ext x
    rw [inp.specFun_casimir d σ x]
    ring
  rw [hcas, integral_const_mul]

end EffectiveQUE.RealObjects.RealHaarMeasure
