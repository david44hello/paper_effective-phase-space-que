-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealPropLift
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 4.1 — Zero-Horizontal-Mean Poincaré Lifting on `X`

Proves `unipotent_collapse_box` and `prop_4_1_lift` (Proposition 4.1) on top of
`EffectiveQUE.RealPropLift`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealPropLift

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory EffectiveQUE

private lemma sl_coe_mul (A B : SL(2, ℝ)) :
    ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) := rfl


private lemma center_SL2R_eq_pm_one (Z : SL(2, ℝ)) (hZ : Z ∈ Subgroup.center SL(2, ℝ)) :
    Z = 1 ∨ Z = -1 := by
  let e12 : SL(2, ℝ) := slN 1
  let e21 : SL(2, ℝ) := slExpEMinus 1
  have h1 : (Z : Matrix (Fin 2) (Fin 2) ℝ) * (e12 : Matrix (Fin 2) (Fin 2) ℝ) =
      (e12 : Matrix (Fin 2) (Fin 2) ℝ) * (Z : Matrix (Fin 2) (Fin 2) ℝ) :=
    congr_arg Subtype.val (Subgroup.mem_center_iff.mp hZ e12).symm
  have h2 : (Z : Matrix (Fin 2) (Fin 2) ℝ) * (e21 : Matrix (Fin 2) (Fin 2) ℝ) =
      (e21 : Matrix (Fin 2) (Fin 2) ℝ) * (Z : Matrix (Fin 2) (Fin 2) ℝ) :=
    congr_arg Subtype.val (Subgroup.mem_center_iff.mp hZ e21).symm
  have h10 : (Z : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    have := congr_fun (congr_fun h1 0) 0
    simp [e12, slN, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  have h01 : (Z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    have := congr_fun (congr_fun h2 0) 0
    simp [e21, slExpEMinus, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  have hdiag : (Z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (Z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    have := congr_fun (congr_fun h1 0) 1
    simp [e12, slN, Matrix.mul_apply, Fin.sum_univ_two, h01] at this
    linarith
  have hdet : (Z : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (Z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (Z : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (Z : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have := Z.prop; rwa [Matrix.det_fin_two] at this
  rw [h01, h10, hdiag] at hdet
  have hsq : (Z : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 = 1 := by nlinarith
  rcases sq_eq_one_iff.mp hsq with hd | hd
  · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag, hd]
  · right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag, hd]


private lemma gammaLeftRel_of_projX_eq {g₁ g₂ : GroupG} (h : projX g₁ = projX g₂) :
    gammaLeftRel g₁ g₂ := by
  have heqv : Relation.EqvGen gammaLeftRel g₁ g₂ := Quot.eq.mp h
  clear h
  induction heqv with
  | rel _ _ hr => exact hr
  | refl _ => exact ⟨1, by simp⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨γ, hγ⟩
    exact ⟨γ⁻¹, by rw [← hγ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨γ₁, h₁⟩; rcases ih2 with ⟨γ₂, h₂⟩
    exact ⟨γ₂ * γ₁, by rw [map_mul, mul_assoc, h₁, h₂]⟩


private lemma sl2_iwasawa_from_trig (M : SL(2, ℝ)) (θ : ℝ)
    (hcos : Real.cos θ = (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
      Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2))
    (hsin : Real.sin θ = -(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
      Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)) :
    let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let hpos : 0 < c ^ 2 + d ^ 2 := by
      have hdet : a * d - b * c = 1 := by have := M.prop; rwa [Matrix.det_fin_two] at this
      by_contra h
      have h0 : c ^ 2 + d ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
      have hc : c = 0 := by nlinarith
      have hd : d = 0 := by nlinarith
      rw [hc, hd] at hdet; norm_num at hdet
    slN ((a * c + b * d) / (c ^ 2 + d ^ 2)) * slA (c ^ 2 + d ^ 2)⁻¹ (inv_pos.mpr hpos) * slK θ = M := by
  intro a b c d hpos
  have hsq : Real.sqrt (c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hpos.le
  have hdet : a * d - b * c = 1 := by have := M.prop; rwa [Matrix.det_fin_two] at this
  have hcos' : Real.cos θ = d / Real.sqrt (c ^ 2 + d ^ 2) := hcos
  have hsin' : Real.sin θ = -c / Real.sqrt (c ^ 2 + d ^ 2) := hsin
  apply Subtype.ext; ext i j
  rw [sl_coe_mul, sl_coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slN, slA, slK, Matrix.mul_apply, Fin.sum_univ_two, hcos', hsin', Real.sqrt_inv]
  · field_simp [hsq, hpos.ne']; rw [hsq2]; linear_combination -(c ^ 2 + d ^ 2) * d * hdet
  · field_simp [hsq, hpos.ne']; rw [hsq2]; linear_combination (c ^ 2 + d ^ 2) * c * hdet
  · field_simp [hsq]; simp [c]
  · field_simp [hsq]; simp [d]


section Prop41

/-- Weyl element `w = [[0, -1], [1, 0]] ∈ SL(2, ℤ)` (Mathlib's `ModularGroup.S`). -/
def weylSLZ : SL(2, ℤ) := ModularGroup.S

/-- Weyl element `w ∈ SL(2, ℝ)`. -/
def weylSLR : SL(2, ℝ) := slZToSLR weylSLZ

/-- Weyl element `w ∈ Γ = PSL(2, ℤ)`. -/
def weylGamma : LatticeGamma := QuotientGroup.mk weylSLZ

/-- Weyl element `w ∈ G = PSL(2, ℝ)`. -/
def weylG : GroupG := gammaToG weylGamma

/-- Weyl map in Iwasawa coordinates `(x, y, θ) ↦ (-x/(x²+y²), y/(x²+y²), θ - π/2 + arctan(x/y))`. -/
noncomputable def weylIwasawa (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x := p.1
  let y := p.2.1
  let θ := p.2.2
  (-x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2), θ - Real.pi / 2 + Real.arctan (x / y))

private lemma sl2_bottom_row_pos_lift (A : SL(2, ℝ)) :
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

/-- Explicit matrix entries of `weylSLR = [[0, -1], [1, 0]]`. -/
private lemma weylSLR_val :
    (weylSLR : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  ext i j
  change (Int.castRingHom ℝ) ((weylSLZ : Matrix (Fin 2) (Fin 2) ℤ) i j) =
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [weylSLZ, ModularGroup.S]

/-- Canonical Iwasawa angle `θ(g) ∈ ℝ / πℤ` for `g ∈ G = PSL(2, ℝ)`. -/
noncomputable def gToTheta (g : GroupG) : AddCircle Real.pi :=
  Quotient.liftOn' g
    (fun A : SL(2, ℝ) =>
      (Complex.arg (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I) : AddCircle Real.pi))
    fun A B h => by
      have hmem : A⁻¹ * B ∈ Subgroup.center SL(2, ℝ) := QuotientGroup.leftRel_apply.mp h
      rcases center_SL2R_eq_pm_one _ hmem with h1 | h1
      · have hAB : B = A := by rw [← mul_one A, ← h1, mul_inv_cancel_left]
        rw [hAB]
      · have hAB : B = -A := by
          have : A * (A⁻¹ * B) = A * (-1) := congr_arg (A * ·) h1
          simpa using this
        rw [hAB]
        set z : ℂ := ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I
        have hpos := sl2_bottom_row_pos_lift A
        have hzn : ‖z‖ = Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
            (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [z]; ring_nf
        have hzne : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact (Real.sqrt_pos.mpr hpos).ne'
        have hneg : (((-A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
            (((-A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I = -z := by
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg, z]
          ring
        rw [hneg]
        change (Complex.arg z : AddCircle Real.pi) = (Complex.arg (-z) : AddCircle Real.pi)
        have hnorm_ne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hzne)
        have hexp_eq : Complex.exp ((Complex.arg (-z) : ℂ) * Complex.I) =
            Complex.exp (((Complex.arg z + Real.pi : ℝ) : ℂ) * Complex.I) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I z
          have h2 := Complex.norm_mul_exp_arg_mul_I (-z)
          rw [norm_neg] at h2
          apply mul_left_cancel₀ hnorm_ne
          rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
          linear_combination h1
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
        have hreal : Complex.arg (-z) = Complex.arg z + ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by
          have hk' : (Complex.arg (-z) : ℂ) =
              ((Complex.arg z + Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)) := by
            apply mul_right_cancel₀ Complex.I_ne_zero
            linear_combination hk
          have hre := congr_arg Complex.re hk'
          simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
            Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat,
            Complex.im_ofNat] at hre
          push_cast; linarith
        rw [hreal, QuotientAddGroup.eq]
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨2 * k + 1, ?_⟩
        simp [zsmul_eq_mul]

lemma gToTheta_iwasawaRaw (z : ℍ) (θ : ℝ) :
    gToTheta (iwasawaRaw z θ) = (θ : AddCircle Real.pi) := by
  unfold gToTheta iwasawaRaw toG
  change (Complex.arg _ : AddCircle Real.pi) = (θ : AddCircle Real.pi)
  set M : SL(2, ℝ) := slN z.re * slA z.im z.im_pos * slK θ
  have hM10 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(Real.sqrt z.im)⁻¹ * Real.sin θ := by
    change (((slN z.re : Matrix (Fin 2) (Fin 2) ℝ) * (slA z.im z.im_pos : Matrix (Fin 2) (Fin 2) ℝ)) *
      (slK θ : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = _
    simp [slN, slA, slK, Matrix.mul_apply, Fin.sum_univ_two]
  have hM11 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (Real.sqrt z.im)⁻¹ * Real.cos θ := by
    change (((slN z.re : Matrix (Fin 2) (Fin 2) ℝ) * (slA z.im z.im_pos : Matrix (Fin 2) (Fin 2) ℝ)) *
      (slK θ : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = _
    simp [slN, slA, slK, Matrix.mul_apply, Fin.sum_univ_two]
  set w : ℂ := ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
    ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I
  have hw_eq : w = ((Real.sqrt z.im)⁻¹ : ℝ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [w]
    rw [hM10, hM11, Complex.exp_mul_I]
    push_cast; ring
  have hr_pos : 0 < (Real.sqrt z.im)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr z.im_pos)
  have harg : Complex.arg w = Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [hw_eq, Complex.arg_real_mul _ hr_pos]
  have hexp_eq : Complex.exp ((Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hreal : Complex.arg w = θ + (2 * k : ℤ) * Real.pi := by
    rw [harg]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hk' : (Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) : ℂ) =
        (θ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_right_cancel₀ hI
      linear_combination hk
    have hre := congr_arg Complex.re hk'
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat,
      Complex.im_ofNat] at hre
    push_cast; linarith
  rw [hreal, QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-(2 * k), ?_⟩
  simp [zsmul_eq_mul]

/-- Lift any `π`-periodic function `g : ℝ × ℝ × ℝ → ℂ` to `GroupG → ℂ` via global Iwasawa coordinates. -/
noncomputable def ofIwasawa (g : ℝ × ℝ × ℝ → ℂ)
    (hper : ∀ x y θ, g (x, y, θ + Real.pi) = g (x, y, θ)) (h : GroupG) : ℂ :=
  Quotient.liftOn' (gToTheta h) (fun θ => g ((gToH h).re, (gToH h).im, θ)) fun t₁ t₂ hrel => by
    have hmem : -t₁ + t₂ ∈ AddSubgroup.zmultiples Real.pi :=
      QuotientAddGroup.leftRel_apply.mp hrel
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨m, hm⟩
    have ht₂ : t₂ = t₁ + (m : ℝ) * Real.pi := by
      have : (m : ℝ) * Real.pi = -t₁ + t₂ := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [ht₂]
    have hper_z : ∀ (n : ℤ) (t : ℝ), g ((gToH h).re, (gToH h).im, t + (n : ℝ) * Real.pi) =
        g ((gToH h).re, (gToH h).im, t) := by
      intro n
      induction n using Int.induction_on with
      | zero => intro t; simp
      | succ k ih =>
        intro t
        have : t + (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (t + ((k : ℤ) : ℝ) * Real.pi) + Real.pi := by
          push_cast; ring
        rw [this, hper, ih]
      | pred k ih =>
        intro t
        have hstep : t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi =
            t + ((-(k : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
        rw [← hper, hstep, ih]
    exact (hper_z m t₁).symm

lemma iwasawaPullbackG_ofIwasawa (g : ℝ × ℝ × ℝ → ℂ)
    (hper : ∀ x y θ, g (x, y, θ + Real.pi) = g (x, y, θ)) (p : ℝ × ℝ × ℝ) :
    iwasawaPullbackG (ofIwasawa g hper) p = if 0 < p.2.1 then g p else 0 := by
  unfold iwasawaPullbackG
  by_cases hy : 0 < p.2.1
  · simp only [hy, ↓reduceDIte]
    unfold ofIwasawa
    have hth := gToTheta_iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2
    rw [hth]
    change g ((gToH (iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2)).re,
      (gToH (iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2)).im, p.2.2) = g p
    rw [gToH_iwasawaRaw]
    rfl
  · simp only [hy, ↓reduceDIte, ↓reduceIte]

lemma ofIwasawa_iwasawaPullbackG (u : GroupG → ℂ) (g : GroupG) :
    iwasawaPullbackG u ((gToH g).re, (gToH g).im, Quotient.out (gToTheta g)) = u g := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hpos := sl2_bottom_row_pos_lift A
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set z : ℂ := (d : ℂ) - (c : ℂ) * Complex.I
  set θ₀ := Complex.arg z
  set u₀ := ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * c + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * d) / (c ^ 2 + d ^ 2)
  set v₀ := (c ^ 2 + d ^ 2)⁻¹
  have hv₀ : 0 < v₀ := inv_pos.mpr hpos
  have hzn : ‖z‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z]; ring_nf
  have hzne : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact (Real.sqrt_pos.mpr hpos).ne'
  have hcos : Real.cos θ₀ = d / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.cos_arg hzne, hzn]; simp [z]
  have hsin : Real.sin θ₀ = -c / Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [Complex.sin_arg, hzn]; simp [z]
  have hA_eq : iwasawaRaw ⟨⟨u₀, v₀⟩, hv₀⟩ θ₀ = toG A := by
    unfold iwasawaRaw; congr 1
    exact sl2_iwasawa_from_trig A θ₀ hcos hsin
  change iwasawaPullbackG u ((gToH (toG A)).re, (gToH (toG A)).im, Quotient.out (gToTheta (toG A))) = u (toG A)
  rw [← hA_eq, gToH_iwasawaRaw, gToTheta_iwasawaRaw]
  have hq : ((Quotient.out (θ₀ : AddCircle Real.pi) : ℝ) : AddCircle Real.pi) = (θ₀ : AddCircle Real.pi) :=
    Quotient.out_eq _
  rw [QuotientAddGroup.eq] at hq
  rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨m, hm⟩
  have hθ_eq : Quotient.out (θ₀ : AddCircle Real.pi) = θ₀ - (m : ℝ) * Real.pi := by
    have : (m : ℝ) * Real.pi = -(Quotient.out (θ₀ : AddCircle Real.pi)) + θ₀ := by
      simpa [zsmul_eq_mul] using hm
    linarith
  change iwasawaPullbackG u (u₀, v₀, Quotient.out (θ₀ : AddCircle Real.pi)) =
    u (iwasawaRaw ⟨⟨u₀, v₀⟩, hv₀⟩ θ₀)
  simp only [iwasawaPullbackG, hv₀, ↓reduceDIte]
  rw [hθ_eq, show θ₀ - (m : ℝ) * Real.pi = θ₀ + ((-m : ℤ) : ℝ) * Real.pi by push_cast; ring,
    iwasawaRaw_add_zmul_pi]

/-- Exact Weyl action on `ℍ`: `w • z = -1 / z`. -/
lemma weylSLR_smul (z : ℍ) :
    (weylSLR • z).re = -z.re / (z.re ^ 2 + z.im ^ 2) ∧
    (weylSLR • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  have hcoe : ((weylSLR • z : ℍ) : ℂ) = -(1 : ℂ) / (z : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, weylSLR_val]
    simp
  have hns : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp [sq]
  constructor
  · rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, hns]; simp
  · rw [← UpperHalfPlane.coe_im, hcoe, Complex.div_im, hns]; simp; ring

/-- Exact Weyl angle shift on `y > 0`: `iwasawaAngle weylSLR z = -π/2 + arctan(z.re / z.im)`. -/
lemma iwasawaAngle_weylSLR (z : ℍ) :
    iwasawaAngle weylSLR z = -Real.pi / 2 + Real.arctan (z.re / z.im) := by
  unfold iwasawaAngle
  rw [weylSLR_val]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, add_zero]
  set α : ℝ := -Real.pi / 2 + Real.arctan (z.re / z.im)
  set w : ℂ := (z.re : ℂ) - (z.im : ℂ) * Complex.I
  have hy : 0 < z.im := z.im_pos
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  have hsqrt1 : Real.sqrt (1 + (z.re / z.im) ^ 2) = Real.sqrt (z.re ^ 2 + z.im ^ 2) / z.im := by
    have h1 : 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hy.ne')]; ring
    rw [h1, Real.sqrt_div hpos.le, Real.sqrt_sq hy.le]
  have hcos : Real.cos α = z.re / Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    have h1 : α = Real.arctan (z.re / z.im) - Real.pi / 2 := by dsimp [α]; ring
    rw [h1, Real.cos_sub_pi_div_two, Real.sin_arctan, hsqrt1]
    have hsq : Real.sqrt (z.re ^ 2 + z.im ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hy.ne', hsq]
  have hsin : Real.sin α = -z.im / Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    have h1 : α = Real.arctan (z.re / z.im) - Real.pi / 2 := by dsimp [α]; ring
    rw [h1, Real.sin_sub_pi_div_two, Real.cos_arctan, hsqrt1]
    have hsq : Real.sqrt (z.re ^ 2 + z.im ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hy.ne', hsq]
  have hw_eq : w = (Real.sqrt (z.re ^ 2 + z.im ^ 2) : ℝ) *
      ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) := by
    rw [hcos, hsin]
    have hsq : Real.sqrt (z.re ^ 2 + z.im ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    apply Complex.ext
    · simp [w]; field_simp [hsq]
    · simp [w]; field_simp [hsq]
  rw [hw_eq, Complex.arg_real_mul _ (Real.sqrt_pos.mpr hpos), Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_cos_add_sin_mul_I
    ⟨show -Real.pi < -Real.pi / 2 + Real.arctan (z.re / z.im) by
       linarith [Real.neg_pi_div_two_lt_arctan (z.re / z.im), Real.pi_pos],
     show -Real.pi / 2 + Real.arctan (z.re / z.im) ≤ Real.pi by
       linarith [Real.arctan_lt_pi_div_two (z.re / z.im), Real.pi_pos]⟩

lemma iwasawaPullbackG_weylG (u : GroupG → ℂ) {p : ℝ × ℝ × ℝ} (hy : 0 < p.2.1) :
    iwasawaPullbackG (fun h => u (weylG * h)) p = iwasawaPullbackG u (weylIwasawa p) := by
  rcases p with ⟨x, y, θ⟩
  dsimp only at hy ⊢
  set z : ℍ := ⟨⟨x, y⟩, hy⟩
  have hwy_pos : 0 < y / (x ^ 2 + y ^ 2) := div_pos hy (by positivity)
  have hsmul := weylSLR_smul z
  have hangle := iwasawaAngle_weylSLR z
  simp only [iwasawaPullbackG, weylIwasawa, hy, hwy_pos, ↓reduceDIte]
  change u (toG weylSLR * iwasawaRaw z θ) = _
  rw [toG_mul_iwasawaRaw, hangle]
  have hz_eq : weylSLR • z = ⟨⟨-x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2)⟩, hwy_pos⟩ := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · exact hsmul.1
    · exact hsmul.2
  rw [hz_eq]
  congr 2
  change -Real.pi / 2 + Real.arctan (x / y) + θ = θ - Real.pi / 2 + Real.arctan (x / y)
  ring

/-- Right-invariant directional derivative `(L_Z u)(g) = d/ds|_{s=0} u(exp(s Z) * g)` on `G`. -/
noncomputable def derivRightL (Z : ChevalleyDir) (u : GroupG → ℂ) (g : GroupG) : ℂ :=
  deriv (fun s : ℝ => u (expDirG Z s * g)) 0

/-- Exact Weyl conjugation `(L_{E_-} u)(w * g) = -(L_E (u ∘ ℓ_w))(g)` (Proposition 4.1 eq. (4.4)). -/
lemma derivRightL_EMinus_weylG (u : GroupG → ℂ) (g : GroupG) :
    derivRightL .EMinus u (weylG * g) = -derivRightL .E (fun h => u (weylG * h)) g := by
  unfold derivRightL
  have hmat : ∀ s : ℝ, slExpEMinus s * weylSLR = weylSLR * slN (-s) := fun s => by
    apply Subtype.ext; ext i j
    rw [sl_coe_mul, sl_coe_mul, weylSLR_val]
    fin_cases i <;> fin_cases j <;>
      simp [slExpEMinus, slN, Matrix.mul_apply, Fin.sum_univ_two]
  have heq : (fun s : ℝ => u (expDirG .EMinus s * (weylG * g))) =
      (fun s : ℝ => u (weylG * (expDirG .E (-s) * g))) := by
    funext s
    have hmul : expDirG .EMinus s * weylG = weylG * expDirG .E (-s) := by
      change toG (slExpEMinus s) * toG weylSLR = toG weylSLR * toG (slN (-s))
      unfold toG
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hmat s]
    rw [← mul_assoc, hmul, mul_assoc]
  rw [heq]
  have hneg : deriv (fun s : ℝ => u (weylG * (expDirG .E (-s) * g))) 0 =
      -(deriv (fun s : ℝ => u (weylG * (expDirG .E s * g))) 0) := by
    have := deriv_comp_neg (fun s : ℝ => u (weylG * (expDirG .E s * g))) 0
    simpa only [neg_zero] using this
  exact hneg

/-- Exact coordinate derivative `L_E = ∂_x` on `GroupG`. -/
lemma iwasawaPullbackG_derivRightL_E (u : GroupG → ℂ) {x y θ : ℝ} (hy : 0 < y) :
    iwasawaPullbackG (derivRightL .E u) (x, y, θ) =
      deriv (fun s : ℝ => iwasawaPullbackG u (x + s, y, θ)) 0 := by
  simp only [iwasawaPullbackG, hy, ↓reduceDIte, derivRightL]
  congr 1; funext s
  change u (toG (slN s) * iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) = _
  rw [toG_mul_iwasawaRaw]
  have hsmul : slN s • (⟨⟨x, y⟩, hy⟩ : ℍ) = ⟨⟨x + s, y⟩, hy⟩ := by
    rw [slN_smul]; apply UpperHalfPlane.ext; apply Complex.ext <;> simp
  have hang : iwasawaAngle (slN s) ⟨⟨x, y⟩, hy⟩ = 0 := by
    unfold iwasawaAngle
    simp [slN, Complex.arg_one]
  rw [hsmul, hang, zero_add]

/-- Exact coordinate derivative `L_{E_-} = (y² - x²) ∂_x - 2 x y ∂_y - y ∂_θ` on smooth `u : GroupG → ℂ`. -/
lemma iwasawaPullbackG_derivRightL_EMinus (u : GroupG → ℂ)
    (hu : ContDiffOn ℝ ∞ (iwasawaPullbackG u) {p : ℝ × ℝ × ℝ | 0 < p.2.1})
    {x y θ : ℝ} (hy : 0 < y) :
    iwasawaPullbackG (derivRightL .EMinus u) (x, y, θ) =
      fderiv ℝ (iwasawaPullbackG u) (x, y, θ) (y ^ 2 - x ^ 2, -2 * x * y, -y) := by
  simp only [iwasawaPullbackG, hy, ↓reduceDIte, derivRightL]
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  let γ : ℝ → ℝ × ℝ × ℝ := fun s =>
    ((x * (s * x + 1) + s * y ^ 2) / ((s * x + 1) ^ 2 + (s * y) ^ 2),
     y / ((s * x + 1) ^ 2 + (s * y) ^ 2),
     Real.arctan (-(s * y) / (s * x + 1)) + θ)
  have hev : (fun s : ℝ => u (expDirG .EMinus s * iwasawaRaw z θ)) =ᶠ[nhds (0 : ℝ)]
      (fun s : ℝ => iwasawaPullbackG u (γ s)) := by
    have hopen : IsOpen {s : ℝ | 0 < s * x + 1} :=
      isOpen_lt continuous_const ((continuous_id.mul continuous_const).add continuous_const)
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 0 * x + 1)] with s hs
    have hden_pos : 0 < (s * x + 1) ^ 2 + (s * y) ^ 2 := by positivity
    have hyv_pos : 0 < y / ((s * x + 1) ^ 2 + (s * y) ^ 2) := div_pos hy hden_pos
    simp only [iwasawaPullbackG, γ, hyv_pos, ↓reduceDIte]
    change u (toG (slExpEMinus s) * iwasawaRaw z θ) = _
    rw [toG_mul_iwasawaRaw]
    have hsmul : slExpEMinus s • z =
        ⟨⟨(x * (s * x + 1) + s * y ^ 2) / ((s * x + 1) ^ 2 + (s * y) ^ 2),
          y / ((s * x + 1) ^ 2 + (s * y) ^ 2)⟩, hyv_pos⟩ := by
      have hcoe : ((slExpEMinus s • z : ℍ) : ℂ) = (z : ℂ) / ((s : ℂ) * (z : ℂ) + 1) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [slExpEMinus]
      have hns : Complex.normSq ((s : ℂ) * (z : ℂ) + 1) = (s * x + 1) ^ 2 + (s * y) ^ 2 := by
        rw [Complex.normSq_apply]; simp [z, sq]
      apply UpperHalfPlane.ext; apply Complex.ext
      · rw [hcoe, Complex.div_re, hns]; simp [z]; ring
      · rw [hcoe, Complex.div_im, hns]; simp [z]; ring
    have hang : iwasawaAngle (slExpEMinus s) z = Real.arctan (-(s * y) / (s * x + 1)) := by
      unfold iwasawaAngle
      simp only [slExpEMinus, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, z]
      set α := Real.arctan (-(s * y) / (s * x + 1))
      have hsqrt1 : Real.sqrt (1 + (-(s * y) / (s * x + 1)) ^ 2) =
          Real.sqrt ((s * x + 1) ^ 2 + (s * y) ^ 2) / (s * x + 1) := by
        have h1 : 1 + (-(s * y) / (s * x + 1)) ^ 2 = ((s * x + 1) ^ 2 + (s * y) ^ 2) / (s * x + 1) ^ 2 := by
          rw [div_pow, neg_sq, one_add_div (pow_ne_zero 2 hs.ne')]
        rw [h1, Real.sqrt_div hden_pos.le, Real.sqrt_sq hs.le]
      have hsq : Real.sqrt ((s * x + 1) ^ 2 + (s * y) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      have hcos : Real.cos α = (s * x + 1) / Real.sqrt ((s * x + 1) ^ 2 + (s * y) ^ 2) := by
        dsimp only [α]; rw [Real.cos_arctan, hsqrt1]; field_simp [hs.ne', hsq]
      have hsin : Real.sin α = -(s * y) / Real.sqrt ((s * x + 1) ^ 2 + (s * y) ^ 2) := by
        dsimp only [α]; rw [Real.sin_arctan, hsqrt1]; field_simp [hs.ne', hsq]
      have hw_eq : ((s * x + 1 : ℝ) : ℂ) - ((s * y : ℝ) : ℂ) * Complex.I =
          (Real.sqrt ((s * x + 1) ^ 2 + (s * y) ^ 2) : ℝ) *
            ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) := by
        rw [hcos, hsin]
        apply Complex.ext
        · simp; field_simp [hsq]
        · simp; field_simp [hsq]
      change ((((s * x + 1 : ℝ) : ℂ) - ((s * y : ℝ) : ℂ) * Complex.I)).arg = α
      rw [hw_eq, Complex.arg_real_mul _ (Real.sqrt_pos.mpr hden_pos), Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_cos_add_sin_mul_I
        ⟨show -Real.pi < Real.arctan (-(s * y) / (s * x + 1)) by
           linarith [Real.neg_pi_div_two_lt_arctan (-(s * y) / (s * x + 1)), Real.pi_pos],
         show Real.arctan (-(s * y) / (s * x + 1)) ≤ Real.pi by
           linarith [Real.arctan_lt_pi_div_two (-(s * y) / (s * x + 1)), Real.pi_pos]⟩
    rw [hsmul, hang]
  have hden_d : HasDerivAt (fun s : ℝ => (s * x + 1) ^ 2 + (s * y) ^ 2) (2 * x) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * x + 1) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).add_const 1
    have h2 : HasDerivAt (fun s : ℝ => s * y) y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const y
    convert (h1.pow 2).add (h2.pow 2) using 1; ring
  have hnum_d : HasDerivAt (fun s : ℝ => x * (s * x + 1) + s * y ^ 2) (x ^ 2 + y ^ 2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x * (s * x + 1)) (x ^ 2) 0 := by
      have h0 := (((hasDerivAt_id (0 : ℝ)).mul_const x).add_const 1).const_mul x
      refine h0.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s : ℝ => s * y ^ 2) (y ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (y ^ 2)
    exact h1.add h2
  have hx_d : HasDerivAt (fun s => (γ s).1) (y ^ 2 - x ^ 2) 0 := by
    have h0 := hnum_d.div hden_d (by norm_num)
    refine h0.congr_deriv ?_; ring
  have hy_d : HasDerivAt (fun s => (γ s).2.1) (-2 * x * y) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) y).div hden_d (by norm_num)
    refine h0.congr_deriv ?_; ring
  have hθ_d : HasDerivAt (fun s => (γ s).2.2) (-y) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => -(s * y)) (-y) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const y).neg
      simpa [Pi.neg_def] using this
    have h2 : HasDerivAt (fun s : ℝ => s * x + 1) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).add_const 1
    have hq : HasDerivAt (fun s : ℝ => -(s * y) / (s * x + 1)) (-y) 0 := by
      have h0 := h1.div h2 (by norm_num)
      refine h0.congr_deriv ?_; ring
    have ha := (Real.hasDerivAt_arctan (-(0 * y) / (0 * x + 1))).comp 0 hq
    have h0 := ha.add_const θ
    refine h0.congr_deriv ?_; norm_num
  have hγ_d : HasDerivAt γ (y ^ 2 - x ^ 2, -2 * x * y, -y) 0 := by
    have hprod := HasFDerivAt.prodMk hx_d (HasFDerivAt.prodMk hy_d hθ_d)
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hprod using 1
    ext <;> simp
  have hγ0 : γ 0 = (x, y, θ) := by simp [γ]
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hu_diff : DifferentiableAt ℝ (iwasawaPullbackG u) (x, y, θ) :=
    (hu.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : HasDerivAt (fun s => iwasawaPullbackG u (γ s))
      (fderiv ℝ (iwasawaPullbackG u) (x, y, θ) (y ^ 2 - x ^ 2, -2 * x * y, -y)) 0 := by
    have h1 := hu_diff.hasFDerivAt
    rw [← hγ0] at h1
    have h2 := h1.comp_hasDerivAt 0 hγ_d
    rwa [hγ0] at h2
  rw [hev.deriv_eq, hcomp.deriv]

/-! #### Parametric Interval Integral Smoothness & Derivative Norm Bounds -/

private lemma hasFDerivAt_intervalIntegral_of_contDiff
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → ℝ → G} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x => ∫ t in a..b, F x t)
      (∫ t in a..b, fderiv ℝ (fun y => F y t) x₀) x₀ := by
  let F' : E → ℝ → E →L[ℝ] G := fun x t => fderiv ℝ (fun y => F y t) x
  have hF'_eq : Function.uncurry F' =
      fun p : E × ℝ => (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    funext ⟨x, t⟩
    dsimp only [Function.uncurry, F']
    have hdiff : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
      (hF.differentiable (by simp) (x, t)).hasFDerivAt
    have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (hdiff.comp x hinl).fderiv
  have hF'_cont : Continuous (Function.uncurry F') := by
    rw [hF'_eq]
    have hf1 : Continuous (fderiv ℝ (Function.uncurry F)) := hF.continuous_fderiv (by simp)
    exact (ContinuousLinearMap.compL ℝ E (E × ℝ) G).continuous₂.comp
      (hf1.prodMk continuous_const)
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.closedBall x₀ 1) (bound := fun _ => max 0 B)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx =>
      (hB (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩).trans (le_max_right _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ =>
      ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasFDerivAt)

private lemma contDiff_and_norm_iteratedFDeriv_intervalIntegral
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {F : E → ℝ → G} (_hF : ContDiff ℝ ∞ (Function.uncurry F)) (a b : ℝ),
      ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ t in a..b, F x t) ∧
      ∀ (x₀ : E) (M : ℝ), 0 ≤ M →
        (∀ t ∈ Set.uIcc a b, ‖iteratedFDeriv ℝ n (fun y => F y t) x₀‖ ≤ M) →
        ‖iteratedFDeriv ℝ n (fun x => ∫ t in a..b, F x t) x₀‖ ≤ |b - a| * M := by
  induction n with
  | zero =>
    intro G _ _ _ F hF a b
    refine ⟨?_, fun x₀ M hM hbdd => ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF.continuous a b
    · rw [norm_iteratedFDeriv_zero, mul_comm]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      simpa only [norm_iteratedFDeriv_zero] using hbdd t (Set.uIoc_subset_uIcc ht)
  | succ n ih =>
    intro G _ _ _ F hF a b
    let F' : E → ℝ → E →L[ℝ] G := fun x t => fderiv ℝ (fun y => F y t) x
    have hF'_eq : Function.uncurry F' =
        fun p : E × ℝ => (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
      funext ⟨x, t⟩
      dsimp only [Function.uncurry, F']
      have hdiff : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
        (hF.differentiable (by simp) (x, t)).hasFDerivAt
      have hinl : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      exact (hdiff.comp x hinl).fderiv
    have hF'_cd : ContDiff ℝ ∞ (Function.uncurry F') := by
      rw [hF'_eq]
      have hf1 : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) := hF.fderiv_right (by simp)
      exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) G).isBoundedBilinearMap.contDiff.comp
        (hf1.prodMk contDiff_const))
    have hderiv_eq : fderiv ℝ (fun x => ∫ t in a..b, F x t) = fun x => ∫ t in a..b, F' x t := by
      funext x
      exact (hasFDerivAt_intervalIntegral_of_contDiff hF a b x).fderiv
    have hdiff : Differentiable ℝ (fun x => ∫ t in a..b, F x t) :=
      fun x => (hasFDerivAt_intervalIntegral_of_contDiff hF a b x).differentiableAt
    obtain ⟨hcd', hnorm'⟩ := ih (G := E →L[ℝ] G) hF'_cd a b
    refine ⟨?_, fun x₀ M hM hbdd => ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      exact ⟨hdiff, by simp, by rwa [hderiv_eq]⟩
    · have hnorm_succ : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
          (g : E → H) (x : E),
          ‖iteratedFDeriv ℝ (n + 1) g x‖ = ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ := by
        intro H _ _ g x
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hnorm_succ, hderiv_eq]
      refine hnorm' x₀ M hM fun t ht => ?_
      rw [← hnorm_succ]
      exact hbdd t ht

private lemma contDiff_intervalIntegral_param
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → ℝ → G} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, F x t) :=
  contDiff_infty.mpr fun n => (contDiff_and_norm_iteratedFDeriv_intervalIntegral n hF a b).1

private lemma norm_iteratedFDeriv_intervalIntegral_le
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → ℝ → G} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (a b : ℝ) (n : ℕ)
    (x₀ : E) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Set.uIcc a b, ‖iteratedFDeriv ℝ n (fun y => F y t) x₀‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun x => ∫ t in a..b, F x t) x₀‖ ≤ |b - a| * M :=
  (contDiff_and_norm_iteratedFDeriv_intervalIntegral n hF a b).2 x₀ M hM hbdd

/-! #### Bounding `iteratedFDeriv ℝ k (iwasawaPullback F.toFun)` by `normC K₀ k F` -/

/-- Dual frame coefficients `ω_Z(x, y, θ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ` inverting `chevalleyIwasawaVec`. -/
private noncomputable def invFrameCLM (Z : ChevalleyDir) (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let y := p.2.1
  let θ := p.2.2
  let e1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let e2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let e3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  match Z with
  | .E =>
      (y⁻¹ * (Real.cos (2 * θ) * Real.cos θ ^ 2 + (1 / 2) * Real.sin (2 * θ) ^ 2)) • e1 +
      (y⁻¹ * (Real.sin (2 * θ) * Real.cos θ ^ 2 - (1 / 2) * Real.sin (2 * θ) * Real.cos (2 * θ))) • e2 +
      e3
  | .EMinus =>
      (y⁻¹ * (Real.cos (2 * θ) * Real.sin θ ^ 2 - (1 / 2) * Real.sin (2 * θ) ^ 2)) • e1 +
      (y⁻¹ * (Real.sin (2 * θ) * Real.sin θ ^ 2 + (1 / 2) * Real.sin (2 * θ) * Real.cos (2 * θ))) • e2 -
      e3
  | .H =>
      (-(1 / 2) * y⁻¹ * Real.sin (2 * θ)) • e1 +
      ((1 / 2) * y⁻¹ * Real.cos (2 * θ)) • e2

private lemma fderiv_iwasawaPullback_eq_sum (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    {p : ℝ × ℝ × ℝ} (hy : 0 < p.2.1) :
    fderiv ℝ (iwasawaPullback f) p =
      (iwasawaPullback (derivLeft .E f) p) • (Complex.ofRealCLM.comp (invFrameCLM .E p)) +
      (iwasawaPullback (derivLeft .EMinus f) p) • (Complex.ofRealCLM.comp (invFrameCLM .EMinus p)) +
      (iwasawaPullback (derivLeft .H f) p) • (Complex.ofRealCLM.comp (invFrameCLM .H p)) := by
  rcases p with ⟨x, y, θ⟩
  dsimp only at hy ⊢
  set L := fderiv ℝ (iwasawaPullback f) (x, y, θ)
  have hE := RealSpectralBridge.iwasawaPullback_derivLeft .E f hf x y θ hy
  have hEM := RealSpectralBridge.iwasawaPullback_derivLeft .EMinus f hf x y θ hy
  have hH := RealSpectralBridge.iwasawaPullback_derivLeft .H f hf x y θ hy
  rw [hE, hEM, hH]
  apply ContinuousLinearMap.ext
  rintro ⟨vx, vy, vθ⟩
  have hvec : (vx, vy, vθ) =
      (invFrameCLM .E (x, y, θ) (vx, vy, vθ)) • RealSpectralBridge.chevalleyIwasawaVec .E y θ +
      (invFrameCLM .EMinus (x, y, θ) (vx, vy, vθ)) • RealSpectralBridge.chevalleyIwasawaVec .EMinus y θ +
      (invFrameCLM .H (x, y, θ) (vx, vy, vθ)) • RealSpectralBridge.chevalleyIwasawaVec .H y θ := by
    have hcs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcs2 : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    have hinv : y⁻¹ * y = 1 := inv_mul_cancel₀ hy.ne'
    simp only [invFrameCLM, RealSpectralBridge.chevalleyIwasawaVec,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hy.ne']
      linear_combination -2 * vx * hcs2 - 2 * vx * Real.cos (2 * θ) ^ 2 * hcs1 -
        2 * vy * Real.sin (2 * θ) * Real.cos (2 * θ) * hcs1
    · field_simp [hy.ne']
      linear_combination -2 * vy * hcs2 - 2 * vy * Real.sin (2 * θ) ^ 2 * hcs1 -
        2 * vx * Real.cos (2 * θ) * Real.sin (2 * θ) * hcs1
    · have h2s : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      have h2c : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
        rw [Real.cos_two_mul]; nlinarith [hcs1]
      have h3 : (y⁻¹ * (Real.cos (2 * θ) * Real.cos θ ^ 2 + 1 / 2 * Real.sin (2 * θ) ^ 2) * vx +
          y⁻¹ * (Real.sin (2 * θ) * Real.cos θ ^ 2 - 1 / 2 * Real.sin (2 * θ) * Real.cos (2 * θ)) * vy + vθ) *
          Real.sin θ ^ 2 +
        (y⁻¹ * (Real.cos (2 * θ) * Real.sin θ ^ 2 - 1 / 2 * Real.sin (2 * θ) ^ 2) * vx +
          y⁻¹ * (Real.sin (2 * θ) * Real.sin θ ^ 2 + 1 / 2 * Real.sin (2 * θ) * Real.cos (2 * θ)) * vy - vθ) *
          -(Real.cos θ ^ 2) +
        (-(1 / 2) * y⁻¹ * Real.sin (2 * θ) * vx + 1 / 2 * y⁻¹ * Real.cos (2 * θ) * vy) *
          Real.sin (2 * θ) = vθ := by
        rw [h2s, h2c]
        linear_combination vθ * hcs1 +
          y⁻¹ * vx * (2 * Real.cos θ ^ 2 * Real.sin θ ^ 2) * (hcs1 - 1) -
          y⁻¹ * vy * (Real.cos θ * Real.sin θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) * (hcs1 - 1)
      exact h3.symm
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
  ring

private lemma invFrameCLM_contDiffOn (Z : ChevalleyDir) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Complex.ofRealCLM.comp (invFrameCLM Z p))
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
  have hcompL : ContDiff ℝ ∞ (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => Complex.ofRealCLM.comp L) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ × ℝ) ℝ ℂ Complex.ofRealCLM).contDiff
  refine hcompL.comp_contDiffOn ?_
  have hy_inv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1⁻¹) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.inv fun p hp => hp.ne'
  have hθ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hc1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos p.2.2) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    Real.contDiff_cos.comp_contDiffOn hθ
  have hs1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin p.2.2) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    Real.contDiff_sin.comp_contDiffOn hθ
  have hc2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos (2 * p.2.2)) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    Real.contDiff_cos.comp_contDiffOn ((contDiffOn_const (c := (2 : ℝ))).mul hθ)
  have hs2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin (2 * p.2.2)) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    Real.contDiff_sin.comp_contDiffOn ((contDiffOn_const (c := (2 : ℝ))).mul hθ)
  cases Z <;> unfold invFrameCLM
  · exact (((hy_inv.mul ((hc2.mul (hc1.pow 2)).add ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hs2.pow 2)))).smul contDiffOn_const).add
      ((hy_inv.mul ((hs2.mul (hc1.pow 2)).sub (((contDiffOn_const (c := (1 / 2 : ℝ))).mul hs2).mul hc2))).smul contDiffOn_const)).add
      contDiffOn_const
  · exact (((hy_inv.mul ((hc2.mul (hs1.pow 2)).sub ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hs2.pow 2)))).smul contDiffOn_const).add
      ((hy_inv.mul ((hs2.mul (hs1.pow 2)).add (((contDiffOn_const (c := (1 / 2 : ℝ))).mul hs2).mul hc2))).smul contDiffOn_const)).sub
      contDiffOn_const
  · exact ((((contDiffOn_const (c := -(1 / 2 : ℝ))).mul hy_inv).mul hs2).smul contDiffOn_const).add
      ((((contDiffOn_const (c := (1 / 2 : ℝ))).mul hy_inv).mul hc2).smul contDiffOn_const)

private lemma eventuallyEq_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (h : f =ᶠ[nhds x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  have h' : f =ᶠ[nhdsWithin x Set.univ] g := by rwa [nhdsWithin_univ]
  exact h'.iteratedFDerivWithin_eq h.eq_of_nhds n

private lemma norm_iteratedFDeriv_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (k n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ n g) x‖ = ‖iteratedFDeriv ℝ (k + n) g x‖ := by
  induction k generalizing n with
  | zero => rw [norm_iteratedFDeriv_zero, zero_add]
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hfd : fderiv ℝ (iteratedFDeriv ℝ n g) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F) ∘ iteratedFDeriv ℝ (n + 1) g := by
      funext y
      rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hfd, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (n + 1),
      show k + (n + 1) = k + 1 + n by omega]

private lemma norm_iteratedFDeriv_comp_clm_right {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  have hpre : L ⁻¹' Set.univ = Set.univ := Set.preimage_univ
  rw [← hpre, L.iteratedFDerivWithin_comp_right hf.contDiffOn uniqueDiffOn_univ
    (by rw [hpre]; exact uniqueDiffOn_univ) (Set.mem_univ _) (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp [Finset.prod_const]

private lemma iteratedFDeriv_clm_add_const_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : F) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ (k + 2) (fun y => L y + c) x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfd : fderiv ℝ (fun y => L y + c) = fun _ => L := by
    funext y; exact (L.hasFDerivAt.add_const c).fderiv
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) L, Pi.zero_apply, LinearIsometryEquiv.map_zero]

/-- For every `k : ℕ` and strip `0 < c₁ < c₂`, all `j`-th Fréchet derivatives (`j ≤ k`) of
    `iwasawaPullback F.toFun` on `ℝ × [c₁, c₂] × ℝ` are bounded uniformly by `C * normC K₀ k F`. -/
lemma norm_iteratedFDeriv_iwasawaPullback_le (K₀ : Set PhaseSpaceX)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (k : ℕ) :
    ∃ C > 0, ∀ j ≤ k, ∀ (F : SmoothCompactObs K₀) (p : ℝ × ℝ × ℝ),
      c₁ ≤ p.2.1 → p.2.1 ≤ c₂ →
      ‖iteratedFDeriv ℝ j (iwasawaPullback F.toFun) p‖ ≤ C * normC K₀ k F := by
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun j hj F ⟨x, y, θ⟩ hy1 _ => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    have hy : 0 < y := lt_of_lt_of_le hc₁ hy1
    rw [norm_iteratedFDeriv_zero, one_mul]
    simp only [iwasawaPullback, hy, ↓reduceDIte]
    exact RealSpectralBridge.norm_toFun_le_normC_zero F _
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    have hω_bdd : ∀ Z : ChevalleyDir, ∃ M > 0, ∀ j ≤ k, ∀ p : ℝ × ℝ × ℝ,
        c₁ ≤ p.2.1 → p.2.1 ≤ c₂ →
        ‖iteratedFDeriv ℝ j (fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)) p‖ ≤ M := by
      intro Z
      set gZ : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℂ := fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)
      have hcdZ : ContDiffOn ℝ ∞ gZ {p : ℝ × ℝ × ℝ | 0 < p.2.1} := invFrameCLM_contDiffOn Z
      have hK_comp : IsCompact (({0} : Set ℝ) ×ˢ Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
        isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
      have hK_sub : ({0} : Set ℝ) ×ˢ Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi ⊆ {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
        fun ⟨_, y, _⟩ ⟨_, hy1, _⟩ => lt_of_lt_of_le hc₁ hy1.1
      have hperZ : ∀ (q : ℝ × ℝ × ℝ) (dx : ℝ) (m : ℤ),
          gZ (q.1 + dx, q.2.1, q.2.2 + (m : ℝ) * Real.pi) = gZ q := by
        intro ⟨x, y, θ⟩ dx m
        dsimp only [gZ]
        congr 1
        have h2 : 2 * (θ + (m : ℝ) * Real.pi) = 2 * θ + (m : ℝ) * (2 * Real.pi) := by ring
        have hs2 : Real.sin (2 * (θ + (m : ℝ) * Real.pi)) = Real.sin (2 * θ) := by
          rw [h2]; exact Real.sin_add_int_mul_two_pi _ m
        have hc2 : Real.cos (2 * (θ + (m : ℝ) * Real.pi)) = Real.cos (2 * θ) := by
          rw [h2]; exact Real.cos_add_int_mul_two_pi _ m
        have hcs1 : Real.cos (θ + (m : ℝ) * Real.pi) ^ 2 = Real.cos θ ^ 2 := by
          have : Real.cos (θ + (m : ℝ) * Real.pi) = Real.cos θ ∨
              Real.cos (θ + (m : ℝ) * Real.pi) = -Real.cos θ := by
            rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · left; rw [show θ + ((r + r : ℤ) : ℝ) * Real.pi = θ + (r : ℝ) * (2 * Real.pi) by push_cast; ring]
              exact Real.cos_add_int_mul_two_pi _ r
            · right; rw [show θ + ((2 * r + 1 : ℤ) : ℝ) * Real.pi = (θ + Real.pi) + (r : ℝ) * (2 * Real.pi) by push_cast; ring]
              rw [Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
          rcases this with h | h <;> rw [h] <;> ring
        have hss1 : Real.sin (θ + (m : ℝ) * Real.pi) ^ 2 = Real.sin θ ^ 2 := by
          have := Real.cos_sq_add_sin_sq (θ + (m : ℝ) * Real.pi)
          have := Real.cos_sq_add_sin_sq θ
          nlinarith [hcs1]
        cases Z <;> simp only [invFrameCLM, hs2, hc2, hcs1, hss1]
      have hjbdd : ∀ j : ℕ, ∃ Mj > 0, ∀ p : ℝ × ℝ × ℝ,
          c₁ ≤ p.2.1 → p.2.1 ≤ c₂ → ‖iteratedFDeriv ℝ j gZ p‖ ≤ Mj := by
        intro j
        have hcont : ContinuousOn (iteratedFDerivWithin ℝ j gZ {p | 0 < p.2.1}) {p | 0 < p.2.1} :=
          hcdZ.continuousOn_iteratedFDerivWithin (by simp) hopen.uniqueDiffOn
        obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hcont.mono hK_sub)
        refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ⟨x, y, θ⟩ hy1 hy2 => ?_⟩
        set m : ℤ := ⌊θ / Real.pi⌋
        set θ' : ℝ := θ - (m : ℝ) * Real.pi
        have hθ'0 : 0 ≤ θ' := by
          have := Int.floor_le (θ / Real.pi)
          have := (le_div_iff₀ Real.pi_pos).mp this
          dsimp [θ']; linarith
        have hθ'pi : θ' ≤ Real.pi := by
          have := Int.lt_floor_add_one (θ / Real.pi)
          have := (div_lt_iff₀ Real.pi_pos).mp this
          dsimp [θ']; linarith
        have hshift : gZ = fun q => gZ (q + (-x, 0, -(m : ℝ) * Real.pi)) := by
          funext ⟨qx, qy, qθ⟩
          have := (hperZ (qx, qy, qθ) (-x) (-m)).symm
          simpa [Prod.mk_add_mk] using this
        have hnorm_shift : ‖iteratedFDeriv ℝ j gZ (x, y, θ)‖ = ‖iteratedFDeriv ℝ j gZ (0, y, θ')‖ := by
          have heq : iteratedFDeriv ℝ j gZ (x, y, θ) =
              iteratedFDeriv ℝ j gZ ((x, y, θ) + (-x, 0, -(m : ℝ) * Real.pi)) := by
            conv_lhs => rw [hshift]
            exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := gZ) j (-x, 0, -(m : ℝ) * Real.pi) (x, y, θ)
          rw [heq]
          congr 2; ext <;> simp [θ', sub_eq_add_neg]
        rw [hnorm_shift]
        have hp' : (0, y, θ') ∈ ({0} : Set ℝ) ×ˢ Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi :=
          ⟨rfl, ⟨hy1, hy2⟩, ⟨hθ'0, hθ'pi⟩⟩
        rw [← iteratedFDerivWithin_of_isOpen j hopen (hK_sub hp')]
        exact (hB (0, y, θ') hp').trans (le_max_right _ _)
      choose Mj hMj_pos hMj using hjbdd
      refine ⟨1 + ∑ j ∈ Finset.range (k + 1), Mj j, by
        have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), Mj j :=
          Finset.sum_nonneg fun j _ => (hMj_pos j).le
        linarith, fun j hj p hy1 hy2 => ?_⟩
      have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have h1 := hMj j p hy1 hy2
      have h2 : Mj j ≤ ∑ i ∈ Finset.range (k + 1), Mj i :=
        Finset.single_le_sum (fun i _ => (hMj_pos i).le) hj_mem
      linarith
    obtain ⟨ME, hME_pos, hME⟩ := hω_bdd .E
    obtain ⟨MEM, hMEM_pos, hMEM⟩ := hω_bdd .EMinus
    obtain ⟨MH, hMH_pos, hMH⟩ := hω_bdd .H
    set M := max ME (max MEM MH)
    have hM_pos : 0 < M := lt_of_lt_of_le hME_pos (le_max_left _ _)
    have hMZ : ∀ Z : ChevalleyDir, ∀ j ≤ k, ∀ p : ℝ × ℝ × ℝ, c₁ ≤ p.2.1 → p.2.1 ≤ c₂ →
        ‖iteratedFDeriv ℝ j (fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)) p‖ ≤ M := by
      intro Z j hj p hy1 hy2
      cases Z
      · exact (hME j hj p hy1 hy2).trans (le_max_left _ _)
      · exact (hMEM j hj p hy1 hy2).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hMH j hj p hy1 hy2).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨max Ck (3 * ((2 : ℝ) ^ k * Ck * M)), lt_of_lt_of_le hCk_pos (le_max_left _ _),
      fun j hj F p hy1 hy2 => ?_⟩
    by_cases hjk : j ≤ k
    · calc ‖iteratedFDeriv ℝ j (iwasawaPullback F.toFun) p‖
          ≤ Ck * normC K₀ k F := hCk j hjk F p hy1 hy2
        _ ≤ Ck * normC K₀ (k + 1) F :=
            mul_le_mul_of_nonneg_left (RealSpectralBridge.normC_mono K₀ F (Nat.le_succ k)) hCk_pos.le
        _ ≤ max Ck (3 * ((2 : ℝ) ^ k * Ck * M)) * normC K₀ (k + 1) F :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (RealSpectralBridge.normC_nonneg K₀ _ F)
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      have hy : 0 < p.2.1 := lt_of_lt_of_le hc₁ hy1
      have hnorm_succ : ‖iteratedFDeriv ℝ (k + 1) (iwasawaPullback F.toFun) p‖ =
          ‖iteratedFDeriv ℝ k (fderiv ℝ (iwasawaPullback F.toFun)) p‖ := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hnorm_succ]
      let termZ : ChevalleyDir → (ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℂ) := fun Z q =>
        (iwasawaPullback (derivLeft Z F.toFun) q) • (Complex.ofRealCLM.comp (invFrameCLM Z q))
      have hev : fderiv ℝ (iwasawaPullback F.toFun) =ᶠ[nhds p]
          fun q => termZ .E q + termZ .EMinus q + termZ .H q := by
        filter_upwards [hopen.mem_nhds hy] with q hq
        exact fderiv_iwasawaPullback_eq_sum F.toFun F.smooth hq
      rw [eventuallyEq_iteratedFDeriv hev k]
      have hcd_term : ∀ Z : ChevalleyDir, ContDiffAt ℝ k (termZ Z) p := fun Z =>
        ((RealSpectralBridge.isSmoothOnX_derivLeft Z F.toFun F.smooth).contDiffAt (hopen.mem_nhds hy) |>.of_le (by simp)).smul
          ((invFrameCLM_contDiffOn Z).contDiffAt (hopen.mem_nhds hy) |>.of_le (by simp))
      have hadd1 : iteratedFDeriv ℝ k (fun q => termZ .E q + termZ .EMinus q + termZ .H q) p =
          iteratedFDeriv ℝ k (termZ .E) p + iteratedFDeriv ℝ k (termZ .EMinus) p +
          iteratedFDeriv ℝ k (termZ .H) p := by
        have hsum1 : ContDiffAt ℝ k (termZ .E + termZ .EMinus) p := (hcd_term .E).add (hcd_term .EMinus)
        change iteratedFDeriv ℝ k ((termZ .E + termZ .EMinus) + termZ .H) p = _
        rw [iteratedFDeriv_add_apply hsum1 (hcd_term .H),
          iteratedFDeriv_add_apply (hcd_term .E) (hcd_term .EMinus)]
      rw [hadd1]
      have hbound_Z : ∀ Z : ChevalleyDir,
          ‖iteratedFDeriv ℝ k (termZ Z) p‖ ≤ (2 : ℝ) ^ k * Ck * M * normC K₀ (k + 1) F := by
        intro Z
        have hcd1 : ContDiffOn ℝ ∞ (iwasawaPullback (derivLeft Z F.toFun)) {q | 0 < q.2.1} :=
          RealSpectralBridge.isSmoothOnX_derivLeft Z F.toFun F.smooth
        have hcd2 : ContDiffOn ℝ ∞ (fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)) {q | 0 < q.2.1} :=
          invFrameCLM_contDiffOn Z
        rw [← iteratedFDerivWithin_of_isOpen k hopen hy]
        have hle := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℂ)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          hcd1 hcd2 hopen.uniqueDiffOn hy (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) ContinuousLinearMap.opNorm_lsmul_le
        refine hle.trans ?_
        have hterm_le : ∀ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (iwasawaPullback (derivLeft Z F.toFun)) {q | 0 < q.2.1} p‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)) {q | 0 < q.2.1} p‖ ≤
            (k.choose i : ℝ) * (Ck * normC K₀ (k + 1) F) * M := by
          intro i hi
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hopen hy, iteratedFDerivWithin_of_isOpen (k - i) hopen hy]
          have h1 : ‖iteratedFDeriv ℝ i (iwasawaPullback (derivLeft Z F.toFun)) p‖ ≤
              Ck * normC K₀ (k + 1) F := by
            let FZ := RealSpectralBridge.derivLeftObs Z F
            have hFZ := hCk i hi_le FZ p hy1 hy2
            have hmono := RealSpectralBridge.normC_derivLeftObs Z k F
            exact hFZ.trans (mul_le_mul_of_nonneg_left hmono hCk_pos.le)
          have h2 : ‖iteratedFDeriv ℝ (k - i) (fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)) p‖ ≤ M :=
            hMZ Z (k - i) (Nat.sub_le k i) p hy1 hy2
          refine mul_le_mul ?_ h2 (norm_nonneg _) (by
            have := RealSpectralBridge.normC_nonneg K₀ (k + 1) F; positivity)
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                ‖iteratedFDerivWithin ℝ i (iwasawaPullback (derivLeft Z F.toFun)) {q | 0 < q.2.1} p‖ *
                ‖iteratedFDerivWithin ℝ (k - i) (fun q => Complex.ofRealCLM.comp (invFrameCLM Z q)) {q | 0 < q.2.1} p‖
            ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Ck * normC K₀ (k + 1) F) * M :=
              Finset.sum_le_sum hterm_le
          _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * ((Ck * normC K₀ (k + 1) F) * M) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (2 : ℝ) ^ k * Ck * M * normC K₀ (k + 1) F := by
              have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
                exact_mod_cast Nat.sum_range_choose k
              rw [hsum]; ring
      calc ‖iteratedFDeriv ℝ k (termZ .E) p + iteratedFDeriv ℝ k (termZ .EMinus) p +
              iteratedFDeriv ℝ k (termZ .H) p‖
          ≤ ‖iteratedFDeriv ℝ k (termZ .E) p‖ + ‖iteratedFDeriv ℝ k (termZ .EMinus) p‖ +
              ‖iteratedFDeriv ℝ k (termZ .H) p‖ := by
            linarith [norm_add_le (iteratedFDeriv ℝ k (termZ .E) p + iteratedFDeriv ℝ k (termZ .EMinus) p)
              (iteratedFDeriv ℝ k (termZ .H) p),
              norm_add_le (iteratedFDeriv ℝ k (termZ .E) p) (iteratedFDeriv ℝ k (termZ .EMinus) p)]
        _ ≤ 3 * ((2 : ℝ) ^ k * Ck * M) * normC K₀ (k + 1) F := by
            linarith [hbound_Z .E, hbound_Z .EMinus, hbound_Z .H]
        _ ≤ max Ck (3 * ((2 : ℝ) ^ k * Ck * M)) * normC K₀ (k + 1) F :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (RealSpectralBridge.normC_nonneg K₀ _ F)

/-! #### 1D & 2D Integration by Parts for Fourier Modes `(h, d)` -/

private lemma fourier_x_ibp_bound {f : ℝ → ℂ} {R M₀ M₂ : ℝ} (hR : 0 < R)
    (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hf : ContDiff ℝ ∞ f)
    (hf_supp : ∀ x : ℝ, (x ≤ -R ∨ R ≤ x) → f x = 0)
    (hbound : ∀ x ∈ Set.Icc (-R) R, ‖f x‖ ≤ M₀ ∧ ‖deriv (deriv f) x‖ ≤ M₂) (h : ℤ) :
    ‖∫ x in (-R)..R, f x * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖ ≤
      2 * R * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (M₀ + M₂) := by
  have hlen : |R - (-R)| = 2 * R := by rw [abs_of_pos (by linarith)]; ring
  by_cases hh : h = 0
  · subst hh
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      abs_zero, add_zero, one_zpow]
    have hle : ‖∫ x in (-R)..R, f x‖ ≤ M₀ * |R - (-R)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hx
      exact (hbound x ⟨hx.1.le, hx.2⟩).1
    rw [hlen] at hle
    nlinarith
  · have hhR : (1 : ℝ) ≤ |(h : ℝ)| := by
      have : (1 : ℤ) ≤ |h| := Int.one_le_abs hh
      exact_mod_cast this
    let cω : ℂ := -(2 * Real.pi * (h : ℂ) * Complex.I)
    have hω_norm : ‖cω‖ = 2 * Real.pi * |(h : ℝ)| := by
      dsimp only [cω]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
    have hω_ne : cω ≠ 0 := by
      rw [← norm_ne_zero_iff, hω_norm]; positivity
    have hf_endL : f (-R) = 0 := hf_supp (-R) (Or.inl le_rfl)
    have hf_endR : f R = 0 := hf_supp R (Or.inr le_rfl)
    have hdf_endL : deriv f (-R) = 0 := by
      have h1 : HasDerivWithinAt f 0 (Set.Iic (-R)) (-R) :=
        (hasDerivWithinAt_const (-R) (Set.Iic (-R)) (0 : ℂ)).congr
          (fun x hx => hf_supp x (Or.inl hx)) hf_endL
      exact ((hf.differentiable (by simp) (-R)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Iic (-R))).symm.trans (h1.derivWithin (uniqueDiffWithinAt_Iic (-R)))
    have hdf_endR : deriv f R = 0 := by
      have h1 : HasDerivWithinAt f 0 (Set.Ici R) R :=
        (hasDerivWithinAt_const R (Set.Ici R) (0 : ℂ)).congr
          (fun x hx => hf_supp x (Or.inr hx)) hf_endR
      exact ((hf.differentiable (by simp) R).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici R)).symm.trans (h1.derivWithin (uniqueDiffWithinAt_Ici R))
    have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (cω * (t : ℂ)) / cω)
        (Complex.exp (cω * (x : ℂ))) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => cω * (t : ℂ)) cω x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul cω
      have h2 := (Complex.hasDerivAt_exp (cω * (x : ℂ))).comp x h1
      have h3 := h2.div_const cω
      refine h3.congr_deriv ?_
      simp [mul_div_cancel_right₀ _ hω_ne]
    have hibp1 : ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → g (-R) = 0 → g R = 0 →
        (∫ x in (-R)..R, g x * Complex.exp (cω * (x : ℂ))) =
          -(cω⁻¹ * ∫ x in (-R)..R, deriv g x * Complex.exp (cω * (x : ℂ))) := by
      intro g hg hgL hgR
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := -R) (b := R) (u := g) (u' := deriv g)
        (v := fun t => Complex.exp (cω * (t : ℂ)) / cω) (v' := fun t => Complex.exp (cω * (t : ℂ)))
        (fun x _ => (hg.differentiable (by simp) x).hasDerivAt)
        (fun x _ => hexp_deriv x)
        ((hg.continuous_deriv (by simp)).intervalIntegrable (-R) R)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-R) R)
      rw [hgL, hgR, zero_mul, zero_mul, sub_self, zero_sub] at h1
      rw [h1]
      have h2 : (fun x : ℝ => deriv g x * (Complex.exp (cω * (x : ℂ)) / cω)) =
          fun x : ℝ => cω⁻¹ * (deriv g x * Complex.exp (cω * (x : ℂ))) := by
        funext x; ring
      rw [h2, intervalIntegral.integral_const_mul]
    have hcd1 : ContDiff ℝ ∞ (deriv f) := by
      have heq : deriv f = fun x => fderiv ℝ f x 1 := funext fun x => rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (hf.fderiv_right (by simp) : ContDiff ℝ ∞ _)
    have hstep1 := hibp1 f hf hf_endL hf_endR
    have hstep2 := hibp1 (deriv f) hcd1 hdf_endL hdf_endR
    have hω_eq : ∀ x : ℝ, -(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I) = cω * (x : ℂ) := by
      intro x; dsimp only [cω]; ring
    simp_rw [hω_eq]
    rw [hstep1, hstep2]
    have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (cω * (x : ℂ))‖ = 1 := fun x => by
      have heq : cω * (x : ℂ) = (((-(2 * Real.pi * (h : ℝ) * x)) : ℝ) : ℂ) * Complex.I := by
        dsimp only [cω]; push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hint_le : ‖∫ x in (-R)..R, deriv (deriv f) x * Complex.exp (cω * (x : ℂ))‖ ≤ M₂ * (2 * R) := by
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hx
      rw [norm_mul, hnorm_exp, mul_one]
      exact (hbound x ⟨hx.1.le, hx.2⟩).2
    have hnorm_lhs : ‖-(cω⁻¹ * -(cω⁻¹ * ∫ x in (-R)..R, deriv (deriv f) x * Complex.exp (cω * (x : ℂ))))‖ =
        ‖cω‖⁻¹ ^ 2 * ‖∫ x in (-R)..R, deriv (deriv f) x * Complex.exp (cω * (x : ℂ))‖ := by
      rw [norm_neg, norm_mul, norm_neg, norm_mul, norm_inv, ← mul_assoc, sq]
    rw [hnorm_lhs, hω_norm]
    have hfrac : (2 * Real.pi * |(h : ℝ)|)⁻¹ ^ 2 ≤ (1 + |(h : ℝ)|) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h1 : 1 + |(h : ℝ)| ≤ 2 * Real.pi * |(h : ℝ)| := by nlinarith
      nlinarith
    calc (2 * Real.pi * |(h : ℝ)|)⁻¹ ^ 2 *
            ‖∫ x in (-R)..R, deriv (deriv f) x * Complex.exp (cω * (x : ℂ))‖
        ≤ (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (M₂ * (2 * R)) :=
          mul_le_mul hfrac hint_le (norm_nonneg _) (by positivity)
      _ ≤ 2 * R * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (M₀ + M₂) := by
          have : 0 ≤ 2 * R * (1 + |(h : ℝ)|) ^ (-2 : ℤ) := by positivity
          nlinarith

private lemma fourier_theta_ibp_bound {G : ℝ → ℂ} {M₀ M₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hG : ContDiff ℝ ∞ G)
    (hG_per : ∀ θ : ℝ, G (θ + Real.pi) = G θ)
    (hbound : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖G θ‖ ≤ M₀ ∧ ‖deriv (deriv G) θ‖ ≤ M₂) (d : ℤ) :
    ‖((1 / Real.pi : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi, G θ * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖ ≤
      (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (M₀ + M₂) := by
  have hpi_len : |Real.pi - 0| = Real.pi := by rw [sub_zero, abs_of_pos Real.pi_pos]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      abs_zero, add_zero, one_zpow]
    have hle : ‖∫ θ in (0 : ℝ)..Real.pi, G θ‖ ≤ M₀ * |Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact (hbound θ ⟨hθ.1.le, hθ.2⟩).1
    rw [hpi_len] at hle
    have h1 : (1 / Real.pi) * (M₀ * Real.pi) = M₀ := by field_simp [Real.pi_ne_zero]
    have h2 : (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, G θ‖ ≤ M₀ := by
      calc (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, G θ‖
          ≤ (1 / Real.pi) * (M₀ * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = M₀ := h1
    linarith
  · have hdR : (1 : ℝ) ≤ |(d : ℝ)| := by
      have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
      exact_mod_cast this
    let cω : ℂ := -(2 * (d : ℂ) * Complex.I)
    have hω_norm : ‖cω‖ = 2 * |(d : ℝ)| := by
      dsimp only [cω]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_intCast]
    have hω_ne : cω ≠ 0 := by rw [← norm_ne_zero_iff, hω_norm]; positivity
    have hexp_pi : Complex.exp (cω * (Real.pi : ℂ)) = 1 := by
      have heq : cω * (Real.pi : ℂ) = ((-d : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [cω]; push_cast; ring
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I (-d)
    have hexp_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (cω * (t : ℂ)) / cω)
        (Complex.exp (cω * (θ : ℂ))) θ := fun θ => by
      have h1 : HasDerivAt (fun t : ℝ => cω * (t : ℂ)) cω θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul cω
      have h2 := ((Complex.hasDerivAt_exp (cω * (θ : ℂ))).comp θ h1).div_const cω
      refine h2.congr_deriv ?_
      simp [mul_div_cancel_right₀ _ hω_ne]
    have hibp1 : ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → (∀ θ, g (θ + Real.pi) = g θ) →
        (∫ θ in (0 : ℝ)..Real.pi, g θ * Complex.exp (cω * (θ : ℂ))) =
          -(cω⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, deriv g θ * Complex.exp (cω * (θ : ℂ))) := by
      intro g hg hg_per
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := 0) (b := Real.pi) (u := g) (u' := deriv g)
        (v := fun t => Complex.exp (cω * (t : ℂ)) / cω) (v' := fun t => Complex.exp (cω * (t : ℂ)))
        (fun θ _ => (hg.differentiable (by simp) θ).hasDerivAt)
        (fun θ _ => hexp_deriv θ)
        ((hg.continuous_deriv (by simp)).intervalIntegrable 0 Real.pi)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 Real.pi)
      have hbd : g Real.pi * (Complex.exp (cω * (Real.pi : ℂ)) / cω) -
          g 0 * (Complex.exp (cω * ((0 : ℝ) : ℂ)) / cω) = 0 := by
        have hg0 : g Real.pi = g 0 := by simpa using hg_per 0
        rw [hg0, hexp_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
      rw [hbd, zero_sub] at h1
      rw [h1]
      have h2 : (fun θ : ℝ => deriv g θ * (Complex.exp (cω * (θ : ℂ)) / cω)) =
          fun θ : ℝ => cω⁻¹ * (deriv g θ * Complex.exp (cω * (θ : ℂ))) := by
        funext θ; ring
      rw [h2, intervalIntegral.integral_const_mul]
    have hdG_per : ∀ θ : ℝ, deriv G (θ + Real.pi) = deriv G θ := fun θ => by
      have heq : G = fun t => G (t + Real.pi) := funext fun t => (hG_per t).symm
      conv_rhs => rw [heq]
      rw [deriv_comp_add_const]
    have hω_eq : ∀ θ : ℝ, -(2 * (d : ℂ) * (θ : ℂ) * Complex.I) = cω * (θ : ℂ) := fun θ => by
      dsimp only [cω]; ring
    simp_rw [hω_eq]
    have hdG_cd : ContDiff ℝ ∞ (deriv G) := by
      have heq : deriv G = fun θ => fderiv ℝ G θ 1 := funext fun θ => rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (hG.fderiv_right (by simp) : ContDiff ℝ ∞ _)
    rw [hibp1 G hG hG_per, hibp1 (deriv G) hdG_cd hdG_per]
    have hnorm_exp : ∀ θ : ℝ, ‖Complex.exp (cω * (θ : ℂ))‖ = 1 := fun θ => by
      have heq : cω * (θ : ℂ) = (((-(2 * (d : ℝ) * θ)) : ℝ) : ℂ) * Complex.I := by
        dsimp only [cω]; push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hint_le : ‖∫ θ in (0 : ℝ)..Real.pi, deriv (deriv G) θ * Complex.exp (cω * (θ : ℂ))‖ ≤
        M₂ * Real.pi := by
      conv_rhs => rw [← hpi_len]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      rw [norm_mul, hnorm_exp, mul_one]
      exact (hbound θ ⟨hθ.1.le, hθ.2⟩).2
    have hnorm_lhs : ‖-(cω⁻¹ * -(cω⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, deriv (deriv G) θ * Complex.exp (cω * (θ : ℂ))))‖ =
        ‖cω‖⁻¹ ^ 2 * ‖∫ θ in (0 : ℝ)..Real.pi, deriv (deriv G) θ * Complex.exp (cω * (θ : ℂ))‖ := by
      rw [norm_neg, norm_mul, norm_neg, norm_mul, norm_inv, ← mul_assoc, sq]
    rw [hnorm_lhs, hω_norm]
    have hfrac : (2 * |(d : ℝ)|)⁻¹ ^ 2 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      have h1 : 1 + |(d : ℝ)| ≤ 2 * |(d : ℝ)| := by linarith
      nlinarith
    have hcancel : (1 / Real.pi) * ((2 * |(d : ℝ)|)⁻¹ ^ 2 * (M₂ * Real.pi)) =
        (2 * |(d : ℝ)|)⁻¹ ^ 2 * M₂ := by field_simp [Real.pi_ne_zero]
    calc (1 / Real.pi) * ((2 * |(d : ℝ)|)⁻¹ ^ 2 *
            ‖∫ θ in (0 : ℝ)..Real.pi, deriv (deriv G) θ * Complex.exp (cω * (θ : ℂ))‖)
        ≤ (1 / Real.pi) * ((2 * |(d : ℝ)|)⁻¹ ^ 2 * (M₂ * Real.pi)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      _ = (2 * |(d : ℝ)|)⁻¹ ^ 2 * M₂ := hcancel
      _ ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M₂ := mul_le_mul_of_nonneg_right hfrac hM₂
      _ ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (M₀ + M₂) := by
          have : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) := by positivity
          nlinarith

/-- Explicit `(h, d)` Iwasawa Fourier mode `β_h^{(d)}(y)` of a compactly supported lift `Q : GroupG → ℂ`. -/
noncomputable def liftFourierMode (Q : GroupG → ℂ) (R : ℝ) (h d : ℤ) (y : ℝ) : ℂ :=
  ((1 / Real.pi : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ x in (-R)..R, iwasawaPullbackG Q (x, y, θ) *
        Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))) *
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))

private lemma norm_partial_le_iteratedFDeriv_two {g : ℝ × ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (v : ℝ × ℝ × ℝ) (hv : ‖v‖ ≤ 1) (p : ℝ × ℝ × ℝ) :
    ‖deriv (deriv (fun t : ℝ => g (p + t • v))) 0‖ ≤ ‖iteratedFDeriv ℝ 2 g p‖ := by
  let φ : ℝ → ℝ × ℝ × ℝ := fun t => p + t • v
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd1 : ∀ t : ℝ, deriv (g ∘ φ) t = fderiv ℝ g (φ t) v := fun t => by
    have h1 := (hg.differentiable (by simp) (φ t)).hasFDerivAt
    have h2 : HasDerivAt φ v t := by
      simpa [φ] using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const v)
    exact (h1.comp_hasDerivAt t h2).deriv
  have hd2 : deriv (deriv (g ∘ φ)) 0 = iteratedFDeriv ℝ 2 g p ![v, v] := by
    have heq : deriv (g ∘ φ) = fun t => fderiv ℝ g (φ t) v := funext hd1
    rw [heq]
    have hf_diff : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
      (((hg.fderiv_right (by simp) : ContDiff ℝ ∞ _)).differentiable (by simp) p).hasFDerivAt
    have hφ0 : φ 0 = p := by simp [φ]
    have hφ_d : HasDerivAt φ v 0 := by
      simpa [φ] using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have heval : HasDerivAt (fun t => fderiv ℝ g (φ t) v)
        ((fderiv ℝ (fderiv ℝ g) p v) v) 0 := by
      have h1 : HasDerivAt (fun t => fderiv ℝ g (φ t)) (fderiv ℝ (fderiv ℝ g) p v) 0 := by
        have hfd0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) (φ 0) := by rwa [hφ0]
        exact hfd0.comp_hasDerivAt 0 hφ_d
      exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0 h1
    rw [heval.deriv, iteratedFDeriv_two_apply]
    simp
  change ‖deriv (deriv (g ∘ φ)) 0‖ ≤ _
  rw [hd2]
  calc ‖iteratedFDeriv ℝ 2 g p ![v, v]‖
      ≤ ‖iteratedFDeriv ℝ 2 g p‖ * ∏ i : Fin 2, ‖(![v, v] : Fin 2 → ℝ × ℝ × ℝ) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 g p‖ * (‖v‖ * ‖v‖) := by simp [Fin.prod_univ_two]
    _ ≤ ‖iteratedFDeriv ℝ 2 g p‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [norm_nonneg v]
    _ = ‖iteratedFDeriv ℝ 2 g p‖ := mul_one _

private lemma liftFourierMode_decay {Q : GroupG → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hQ_cd : ContDiff ℝ ∞ (iwasawaPullbackG Q))
    (hQ_supp : ∀ x y θ : ℝ, (x ≤ -R ∨ R ≤ x) → iwasawaPullbackG Q (x, y, θ) = 0)
    (hQ_per : ∀ x y θ : ℝ, iwasawaPullbackG Q (x, y, θ + Real.pi) = iwasawaPullbackG Q (x, y, θ))
    (hQ_bdd : ∀ k ≤ 4, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ k (iwasawaPullbackG Q) p‖ ≤ M)
    (h d : ℤ) (y : ℝ) :
    ‖liftFourierMode Q R h d y‖ ≤
      8 * R * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M := by
  let g : ℝ × ℝ × ℝ → ℂ := iwasawaPullbackG Q
  let e1 : ℝ × ℝ × ℝ := (1, 0, 0)
  let e3 : ℝ × ℝ × ℝ := (0, 0, 1)
  have he1 : ‖e1‖ ≤ 1 := by simp [e1, Prod.norm_def]
  have he3 : ‖e3‖ ≤ 1 := by simp [e3, Prod.norm_def]
  let g_θθ : ℝ × ℝ × ℝ → ℂ := fun p => iteratedFDeriv ℝ 2 g p ![e3, e3]
  have hg_θθ_cd : ContDiff ℝ ∞ g_θθ := by
    have hcd2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 g) := hQ_cd.iteratedFDeriv_right (by simp)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ × ℝ) ℂ ![e3, e3]).contDiff.comp hcd2
  have hg_θθ_eq : ∀ x θ : ℝ, g_θθ (x, y, θ) = deriv (deriv (fun t : ℝ => g (x, y, t))) θ := by
    intro x θ
    have h1 := norm_partial_le_iteratedFDeriv_two hQ_cd e3 he3 (x, y, θ)
    -- Compute directly via `iteratedFDeriv_two_apply`
    let φ : ℝ → ℝ × ℝ × ℝ := fun t => (x, y, t)
    have hd1 : ∀ t : ℝ, deriv (fun s => g (x, y, s)) t = fderiv ℝ g (x, y, t) e3 := fun t => by
      have h1' := (hQ_cd.differentiable (by simp) (x, y, t)).hasFDerivAt
      have h2' : HasDerivAt φ e3 t :=
        (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
      exact (h1'.comp_hasDerivAt t h2').deriv
    have heq : deriv (fun s => g (x, y, s)) = fun t => fderiv ℝ g (x, y, t) e3 := funext hd1
    rw [heq]
    have hf_d : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (x, y, θ)) (x, y, θ) :=
      ((hQ_cd.fderiv_right (by simp) : ContDiff ℝ ∞ _).differentiable (by simp) (x, y, θ)).hasFDerivAt
    have hφ_d : HasDerivAt φ e3 θ :=
      (hasDerivAt_const θ x).prodMk ((hasDerivAt_const θ y).prodMk (hasDerivAt_id θ))
    have hev : HasDerivAt (fun t => fderiv ℝ g (x, y, t) e3)
        ((fderiv ℝ (fderiv ℝ g) (x, y, θ) e3) e3) θ :=
      (ContinuousLinearMap.apply ℝ ℂ e3).hasFDerivAt.comp_hasDerivAt θ (hf_d.comp_hasDerivAt θ hφ_d)
    rw [hev.deriv]; dsimp only [g_θθ]; rw [iteratedFDeriv_two_apply]; simp
  have hg_θθ_supp : ∀ x θ : ℝ, (x ≤ -R ∨ R ≤ x) → g_θθ (x, y, θ) = 0 := by
    intro x θ hx
    rw [hg_θθ_eq]
    have hzero : (fun t : ℝ => g (x, y, t)) = fun _ => 0 := funext fun t => hQ_supp x y t hx
    rw [hzero]; simp
  have hg_θθ_bdd : ∀ k ≤ 2, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ k g_θθ p‖ ≤ M := by
    intro k hk p
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ × ℝ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ × ℝ) ℂ ![e3, e3]
    have hev_norm : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
      calc ‖L ![e3, e3]‖ ≤ ‖L‖ * ∏ i : Fin 2, ‖(![e3, e3] : Fin 2 → ℝ × ℝ × ℝ) i‖ := L.le_opNorm _
        _ = ‖L‖ * (‖e3‖ * ‖e3‖) := by simp [Fin.prod_univ_two]
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg e3]) (norm_nonneg L)
        _ = 1 * ‖L‖ := by ring
    have hcomp : ‖iteratedFDeriv ℝ k (ev ∘ iteratedFDeriv ℝ 2 g) p‖ ≤
        ‖ev‖ * ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ 2 g) p‖ :=
      ev.norm_iteratedFDeriv_comp_left ((hQ_cd.iteratedFDeriv_right (by simp) : ContDiff ℝ ∞ _).contDiffAt) (by simp)
    have hiter : ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ 2 g) p‖ = ‖iteratedFDeriv ℝ (k + 2) g p‖ :=
      norm_iteratedFDeriv_iteratedFDeriv g k 2 p
    change ‖iteratedFDeriv ℝ k (ev ∘ iteratedFDeriv ℝ 2 g) p‖ ≤ M
    calc ‖iteratedFDeriv ℝ k (ev ∘ iteratedFDeriv ℝ 2 g) p‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ (k + 2) g p‖ := by rwa [← hiter]
      _ ≤ 1 * M := mul_le_mul hev_norm (hQ_bdd (k + 2) (by omega) p) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  -- Apply `fourier_x_ibp_bound` to `g` and `g_θθ` for every `θ`, then `fourier_theta_ibp_bound`!
  let G : ℝ → ℂ := fun θ =>
    ∫ x in (-R)..R, g (x, y, θ) * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))
  have hG_cd : ContDiff ℝ ∞ G := by
    have hF_cd : ContDiff ℝ ∞ (Function.uncurry fun (θ : ℝ) (x : ℝ) =>
        g (x, y, θ) * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))) := by
      refine (hQ_cd.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))).mul ?_
      exact Complex.contDiff_exp.comp
        (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).neg)
    exact contDiff_intervalIntegral_param hF_cd (-R) R
  have hG_per : ∀ θ : ℝ, G (θ + Real.pi) = G θ := fun θ => by
    dsimp only [G, g]; refine intervalIntegral.integral_congr fun x _ => ?_; rw [hQ_per]
  have hG_dd : ∀ θ : ℝ, deriv (deriv G) θ =
      ∫ x in (-R)..R, g_θθ (x, y, θ) * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := by
    let F0 : ℝ → ℝ → ℂ := fun θ x =>
      g (x, y, θ) * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))
    have hF0_cd : ContDiff ℝ ∞ (Function.uncurry F0) := by
      refine (hQ_cd.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))).mul ?_
      exact Complex.contDiff_exp.comp
        (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).neg)
    have hderiv1 : ∀ θ : ℝ, deriv G θ =
        ∫ x in (-R)..R, deriv (fun t => g (x, y, t)) θ *
          Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := fun θ => by
      have hfd := hasFDerivAt_intervalIntegral_of_contDiff hF0_cd (-R) R θ
      have hd := hfd.hasDerivAt
      rw [hd.deriv]
      have hcomm : (∫ x in (-R)..R, fderiv ℝ (fun t => F0 t x) θ) (1 : ℝ) =
          ∫ x in (-R)..R, (fderiv ℝ (fun t => F0 t x) θ) (1 : ℝ) := by
        let ev1 : (ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)
        have hint : IntervalIntegrable (fun x => fderiv ℝ (fun t => F0 t x) θ) volume (-R) R := by
          have hfeq : (fun x => fderiv ℝ (fun t => F0 t x) θ) =
              fun x => (fderiv ℝ (Function.uncurry F0) (θ, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
            funext x
            have h1 := (hF0_cd.differentiable (by simp) (θ, x)).hasFDerivAt
            have h2 : HasFDerivAt (fun t : ℝ => (t, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) θ :=
              (hasFDerivAt_id θ).prodMk (hasFDerivAt_const x θ)
            exact (h1.comp θ h2).fderiv
          rw [hfeq]
          exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).continuous₂.comp
            (((hF0_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).prodMk
              continuous_const)).intervalIntegrable (-R) R
        exact (ev1.intervalIntegral_comp_comm hint).symm
      rw [hcomm]
      refine intervalIntegral.integral_congr fun x _ => ?_
      change deriv (fun t => F0 t x) θ = _
      dsimp only [F0]
      exact deriv_mul_const ((hQ_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) θ) _
    have hderiv1_eq : deriv G = fun θ =>
        ∫ x in (-R)..R, deriv (fun t => g (x, y, t)) θ *
          Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := funext hderiv1
    intro θ
    rw [hderiv1_eq]
    let g_θ : ℝ × ℝ × ℝ → ℂ := fun p => fderiv ℝ g p e3
    have hg_θ_eq : ∀ x t : ℝ, deriv (fun s => g (x, y, s)) t = g_θ (x, y, t) := fun x t => by
      have h1 := (hQ_cd.differentiable (by simp) (x, y, t)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (x, y, s)) e3 t :=
        (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
      exact (h1.comp_hasDerivAt t h2).deriv
    have hg_θ_cd : ContDiff ℝ ∞ g_θ :=
      (ContinuousLinearMap.apply ℝ ℂ e3).contDiff.comp (hQ_cd.fderiv_right (by simp))
    let F1 : ℝ → ℝ → ℂ := fun t x =>
      g_θ (x, y, t) * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))
    have hF1_cd : ContDiff ℝ ∞ (Function.uncurry F1) := by
      refine (hg_θ_cd.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))).mul ?_
      exact Complex.contDiff_exp.comp
        (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).neg)
    have hfun_eq : (fun t => ∫ x in (-R)..R, deriv (fun s => g (x, y, s)) t *
        Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))) =
        fun t => ∫ x in (-R)..R, F1 t x := by
      funext t; refine intervalIntegral.integral_congr fun x _ => by rw [hg_θ_eq]
    rw [hfun_eq]
    have hfd1 := hasFDerivAt_intervalIntegral_of_contDiff hF1_cd (-R) R θ
    rw [hfd1.hasDerivAt.deriv]
    let ev1 : (ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)
    have hint1 : IntervalIntegrable (fun x => fderiv ℝ (fun t => F1 t x) θ) volume (-R) R := by
      have hfeq : (fun x => fderiv ℝ (fun t => F1 t x) θ) =
          fun x => (fderiv ℝ (Function.uncurry F1) (θ, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        funext x
        have h1 := (hF1_cd.differentiable (by simp) (θ, x)).hasFDerivAt
        have h2 : HasFDerivAt (fun t : ℝ => (t, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) θ :=
          (hasFDerivAt_id θ).prodMk (hasFDerivAt_const x θ)
        exact (h1.comp θ h2).fderiv
      rw [hfeq]
      exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).continuous₂.comp
        (((hF1_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const)).intervalIntegrable (-R) R
    change ev1 (∫ x in (-R)..R, fderiv ℝ (fun t => F1 t x) θ) = _
    rw [← ev1.intervalIntegral_comp_comm hint1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    change deriv (fun t => F1 t x) θ = _
    dsimp only [F1]
    have hdiff_gθ : DifferentiableAt ℝ (fun t => g_θ (x, y, t)) θ := (hg_θ_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) θ
    rw [deriv_mul_const hdiff_gθ]
    congr 1
    rw [hg_θθ_eq]
    congr 1; funext t; exact (hg_θ_eq x t).symm
  have hG_bound : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ‖G θ‖ ≤ 4 * R * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * M ∧
      ‖deriv (deriv G) θ‖ ≤ 4 * R * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * M := by
    intro θ _
    constructor
    · have h1 := fourier_x_ibp_bound hR hM hM
        (hQ_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
        (fun x hx => hQ_supp x y θ hx)
        (fun x _ => by
          refine ⟨?_, ?_⟩
          · have := hQ_bdd 0 (by omega) (x, y, θ); rwa [norm_iteratedFDeriv_zero] at this
          · have h2 := norm_partial_le_iteratedFDeriv_two hQ_cd e1 he1 (x, y, θ)
            have hshift : (fun t : ℝ => g ((x, y, θ) + t • e1)) = fun t => g (x + t, y, θ) := by
              funext t; simp [e1, Prod.mk_add_mk]
            rw [hshift] at h2
            have hd_shift : deriv (deriv (fun t : ℝ => g (x + t, y, θ))) 0 =
                deriv (deriv (fun u : ℝ => g (u, y, θ))) x := by
              have h1' : deriv (fun t : ℝ => g (x + t, y, θ)) = fun t => deriv (fun u => g (u, y, θ)) (x + t) := by
                funext t
                exact deriv_comp_const_add (fun u => g (u, y, θ)) x t
              rw [h1', deriv_comp_const_add, add_zero]
            rw [hd_shift] at h2
            exact h2.trans (hQ_bdd 2 (by omega) (x, y, θ))) h
      refine h1.trans (le_of_eq ?_); ring
    · rw [hG_dd θ]
      have h1 := fourier_x_ibp_bound hR hM hM
        (hg_θθ_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
        (fun x hx => hg_θθ_supp x θ hx)
        (fun x _ => by
          refine ⟨?_, ?_⟩
          · have := hg_θθ_bdd 0 (by omega) (x, y, θ); rwa [norm_iteratedFDeriv_zero] at this
          · have h2 := norm_partial_le_iteratedFDeriv_two hg_θθ_cd e1 he1 (x, y, θ)
            have hshift : (fun t : ℝ => g_θθ ((x, y, θ) + t • e1)) = fun t => g_θθ (x + t, y, θ) := by
              funext t; simp [e1, Prod.mk_add_mk]
            rw [hshift] at h2
            have hd_shift : deriv (deriv (fun t : ℝ => g_θθ (x + t, y, θ))) 0 =
                deriv (deriv (fun u : ℝ => g_θθ (u, y, θ))) x := by
              have h1' : deriv (fun t : ℝ => g_θθ (x + t, y, θ)) =
                  fun t => deriv (fun u => g_θθ (u, y, θ)) (x + t) := by
                funext t
                exact deriv_comp_const_add (fun u => g_θθ (u, y, θ)) x t
              rw [h1', deriv_comp_const_add, add_zero]
            rw [hd_shift] at h2
            exact h2.trans (hg_θθ_bdd 2 (by omega) (x, y, θ))) h
      refine h1.trans (le_of_eq ?_); ring
  have hfinal := fourier_theta_ibp_bound (by positivity) (by positivity) hG_cd hG_per hG_bound d
  change ‖((1 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, G θ *
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖ ≤ _
  refine hfinal.trans (le_of_eq ?_)
  ring

/-! #### Smooth Cutoff `invSmooth` and Compact Partition of Unity on `K₀ ⊂ X` -/

/-- Smooth reciprocal cutoff: equals `0` on `t ≤ 1/4`, equals `t⁻¹` on `t ≥ 1/2`, and is `C^∞` on `ℝ`. -/
noncomputable def invSmooth (t : ℝ) : ℝ :=
  if 1 / 4 < t then Real.smoothTransition (4 * t - 1) / t else 0

lemma invSmooth_eq_inv_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : invSmooth t = t⁻¹ := by
  unfold invSmooth
  rw [if_pos (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_div]

lemma invSmooth_contDiff : ContDiff ℝ ∞ invSmooth := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  by_cases ht : 1 / 8 < t₀
  · have hopen : IsOpen {t : ℝ | 1 / 8 < t} := isOpen_lt continuous_const continuous_id
    have hev : invSmooth =ᶠ[nhds t₀] fun t => Real.smoothTransition (4 * t - 1) / t := by
      filter_upwards [hopen.mem_nhds ht] with t ht'
      unfold invSmooth
      by_cases h4 : 1 / 4 < t
      · rw [if_pos h4]
      · rw [if_neg h4, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
    have hcd : ContDiffAt ℝ ∞ (fun t => Real.smoothTransition (4 * t - 1) / t) t₀ :=
      ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).div
        contDiffAt_id (by linarith)
    exact hcd.congr_of_eventuallyEq hev
  · have hopen : IsOpen {t : ℝ | t < 1 / 4} := isOpen_lt continuous_id continuous_const
    have hev : invSmooth =ᶠ[nhds t₀] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (by linarith : t₀ < 1 / 4)] with t ht'
      unfold invSmooth; rw [if_neg (not_lt.mpr ht'.le)]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Smooth box bump `φ_box` equal to `1` on `|x| ≤ R'`, `y ∈ [2 c₁, c₂ - 1]` and vanishing outside
    `(-R, R) × (c₁, c₂)`. -/
private noncomputable def boxCutoff (R c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition (p.1 + R) * (1 - Real.smoothTransition (p.1 - (R - 1))) *
  (Real.smoothTransition ((p.2.1 - c₁) / c₁) * (1 - Real.smoothTransition (p.2.1 - (c₂ - 1))))

private lemma boxCutoff_contDiff (R c₁ c₂ : ℝ) : ContDiff ℝ ∞ (boxCutoff R c₁ c₂) := by
  unfold boxCutoff
  exact ((Real.smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)))).mul
    ((Real.smoothTransition.contDiff.comp (((contDiff_fst.comp contDiff_snd).sub contDiff_const).div_const c₁)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_fst.comp contDiff_snd).sub contDiff_const))))

private lemma boxCutoff_nonneg (R c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : 0 ≤ boxCutoff R c₁ c₂ p := by
  unfold boxCutoff
  have h1 := Real.smoothTransition.nonneg (p.1 + R)
  have h2 : 0 ≤ 1 - Real.smoothTransition (p.1 - (R - 1)) := by
    linarith [Real.smoothTransition.le_one (p.1 - (R - 1))]
  have h3 := Real.smoothTransition.nonneg ((p.2.1 - c₁) / c₁)
  have h4 : 0 ≤ 1 - Real.smoothTransition (p.2.1 - (c₂ - 1)) := by
    linarith [Real.smoothTransition.le_one (p.2.1 - (c₂ - 1))]
  exact mul_nonneg (mul_nonneg h1 h2) (mul_nonneg h3 h4)

private lemma boxCutoff_eq_zero_of_outside {R c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ≤ -R ∨ R ≤ p.1 ∨ p.2.1 ≤ c₁ ∨ c₂ ≤ p.2.1) : boxCutoff R c₁ c₂ p = 0 := by
  unfold boxCutoff
  rcases hp with h | h | h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · rw [Real.smoothTransition.one_of_one_le (x := p.1 - (R - 1)) (by linarith), sub_self, mul_zero, zero_mul]
  · have hle : (p.2.1 - c₁) / c₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc₁.le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, mul_zero]
  · rw [Real.smoothTransition.one_of_one_le (x := p.2.1 - (c₂ - 1)) (by linarith), sub_self, mul_zero, mul_zero]

private lemma boxCutoff_eq_one_of_inner {R c₁ c₂ : ℝ} (hR : 1 ≤ R) (hc₁ : 0 < c₁)
    {p : ℝ × ℝ × ℝ} (hx : |p.1| ≤ R - 1) (hy1 : 2 * c₁ ≤ p.2.1) (hy2 : p.2.1 ≤ c₂ - 1) :
    boxCutoff R c₁ c₂ p = 1 := by
  unfold boxCutoff
  have hx' := abs_le.mp hx
  have h1 : 1 ≤ p.1 + R := by linarith
  have h2 : p.1 - (R - 1) ≤ 0 := by linarith
  have h3 : 1 ≤ (p.2.1 - c₁) / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
  have h4 : p.2.1 - (c₂ - 1) ≤ 0 := by linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2,
    Real.smoothTransition.one_of_one_le h3, Real.smoothTransition.zero_of_nonpos h4]
  ring

/-- For any compact `K₀ ⊂ X`, construct a box `(R₀, c₁, c₂)` and a smooth partition function
    `χ : GroupG → ℝ` supported inside `(-R₀, R₀) × (c₁, c₂)` with `∑'_γ χ(γ g) = 1` on `projX ⁻¹' K₀`. -/
private lemma exists_box_partition_of_isCompact (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ (R₀ c₁ c₂ : ℝ), 0 < R₀ ∧ 0 < c₁ ∧ c₁ < c₂ ∧
      ∃ χ : GroupG → ℝ,
        ContDiff ℝ ∞ (fun p => (iwasawaPullbackG (fun g => (χ g : ℂ)) p)) ∧
        (∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
          iwasawaPullbackG (fun g => (χ g : ℂ)) (x, y, θ) = 0) ∧
        (∀ g : GroupG, projX g ∈ K₀ → (∑' γ : LatticeGamma, χ (gammaToG γ * g)) = 1) := by
  let U : ℕ → Set GroupG := fun n =>
    {g : GroupG | |(gToH g).re| < (n : ℝ) + 1 ∧
      1 / ((n : ℝ) + 2) < (gToH g).im ∧ (gToH g).im < (n : ℝ) + 2}
  let V : ℕ → Set PhaseSpaceX := fun n => projX '' U n
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n =>
    (isOpen_lt (continuous_abs.comp (UpperHalfPlane.continuous_re.comp continuous_gToH)) continuous_const).inter
      ((isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp continuous_gToH)).inter
        (isOpen_lt (UpperHalfPlane.continuous_im.comp continuous_gToH) continuous_const))
  have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n => isOpenMap_projX (U n) (hU_open n)
  have hV_mono : Monotone V := fun n m hnm => Set.image_mono fun g ⟨h1, h2, h3⟩ => by
    have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    refine ⟨by linarith, ?_, by linarith⟩
    have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hcover : K₀ ⊆ ⋃ n : ℕ, V n := by
    intro x _
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    let n : ℕ := Nat.ceil |(gToH g).re| + Nat.ceil (gToH g).im + Nat.ceil (gToH g).im⁻¹ + 1
    refine Set.mem_iUnion.mpr ⟨n, g, ?_, rfl⟩
    have h1 : |(gToH g).re| ≤ (Nat.ceil |(gToH g).re| : ℝ) := Nat.le_ceil _
    have h2 : (gToH g).im ≤ (Nat.ceil (gToH g).im : ℝ) := Nat.le_ceil _
    have h3 : (gToH g).im⁻¹ ≤ (Nat.ceil (gToH g).im⁻¹ : ℝ) := Nat.le_ceil _
    have hn_re : (Nat.ceil |(gToH g).re| : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil |(gToH g).re| ≤ n)
    have hn_im : (Nat.ceil (gToH g).im : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (gToH g).im ≤ n)
    have hn_inv : (Nat.ceil (gToH g).im⁻¹ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (gToH g).im⁻¹ ≤ n)
    refine ⟨by linarith, ?_, by linarith⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hinv_lt : (gToH g).im⁻¹ < (n : ℝ) + 2 := by linarith
    have := mul_lt_mul_of_pos_left hinv_lt (gToH g).im_pos
    rwa [mul_inv_cancel₀ (gToH g).im_pos.ne'] at this
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover V hV_open hcover
  let N₀ : ℕ := t.sup id
  have hK₀_sub : K₀ ⊆ V N₀ := by
    intro x hx
    obtain ⟨n, hn_mem, hx_n⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact hV_mono (Finset.le_sup (f := id) hn_mem) hx_n
  set R₀ : ℝ := (N₀ : ℝ) + 2
  set c₁ : ℝ := 1 / (2 * ((N₀ : ℝ) + 2))
  set c₂ : ℝ := (N₀ : ℝ) + 3
  have hR₀ : 0 < R₀ := by positivity
  have hc₁ : 0 < c₁ := by positivity
  have hc₁₂ : c₁ < c₂ := by
    have h1 : c₁ ≤ 1 := by
      dsimp only [c₁]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N₀]
    have h2 : (3 : ℝ) ≤ c₂ := by dsimp only [c₂]; linarith [Nat.cast_nonneg (α := ℝ) N₀]
    linarith
  let φ : GroupG → ℝ := fun g => boxCutoff R₀ c₁ c₂ ((gToH g).re, (gToH g).im, 0)
  let Φ : GroupG → ℝ := fun g => ∑' γ : LatticeGamma, φ (gammaToG γ * g)
  let χ : GroupG → ℝ := fun g => φ g * invSmooth (Φ g)
  have hφ_supp : ∀ g : GroupG, (|(gToH g).re| ≥ R₀ ∨ (gToH g).im ≤ c₁ ∨ c₂ ≤ (gToH g).im) → φ g = 0 := by
    intro g hg
    apply boxCutoff_eq_zero_of_outside hc₁
    rcases hg with h | h | h
    · rcases le_or_gt 0 (gToH g).re with hr | hr
      · right; left; rwa [abs_of_nonneg hr] at h
      · left; rw [abs_of_neg hr] at h; linarith
    · right; right; left; exact h
    · right; right; right; exact h
  have hΦ_inv : ∀ (γ₀ : LatticeGamma) (g : GroupG), Φ (gammaToG γ₀ * g) = Φ g := by
    intro γ₀ g
    dsimp only [Φ]
    let e : LatticeGamma ≃ LatticeGamma := Equiv.mulRight γ₀
    rw [← e.tsum_eq (fun γ => φ (gammaToG γ * g))]
    congr 1; funext γ
    change φ (gammaToG γ * (gammaToG γ₀ * g)) = φ (gammaToG (γ * γ₀) * g)
    rw [map_mul, mul_assoc]
  have hΦ_ge_one : ∀ g : GroupG, projX g ∈ K₀ → 1 ≤ Φ g := by
    intro g hg
    obtain ⟨g₀, hg₀_U, hg₀_eq⟩ := hK₀_sub hg
    obtain ⟨γ, hγ⟩ := gammaLeftRel_of_projX_eq hg₀_eq.symm
    have hfin := finite_gamma_in_box R₀ c₁ c₂ hR₀ hc₁ g
    have hsum : Summable (fun γ' : LatticeGamma => φ (gammaToG γ' * g)) := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun γ' hγ' => ?_
      apply hφ_supp
      have hnot : ¬(|(gToH (gammaToG γ' * g)).re| ≤ R₀ ∧ c₁ ≤ (gToH (gammaToG γ' * g)).im ∧
          (gToH (gammaToG γ' * g)).im ≤ c₂) := fun hm => hγ' (hfin.mem_toFinset.mpr hm)
      by_contra hall; push Not at hall; exact hnot ⟨hall.1.le, hall.2.1.le, hall.2.2.le⟩
    have hφ_γ : φ (gammaToG γ * g) = 1 := by
      rw [hγ]
      apply boxCutoff_eq_one_of_inner (by dsimp [R₀]; linarith [Nat.cast_nonneg (α := ℝ) N₀]) hc₁
      · dsimp [R₀]; linarith [hg₀_U.1]
      · have h2c : 2 * c₁ = 1 / ((N₀ : ℝ) + 2) := by
          dsimp only [c₁]; field_simp [(by positivity : ((N₀ : ℝ) + 2) ≠ 0)]
        rw [h2c]; exact hg₀_U.2.1.le
      · dsimp [c₂]; linarith [hg₀_U.2.2]
    have hle : φ (gammaToG γ * g) ≤ ∑' γ' : LatticeGamma, φ (gammaToG γ' * g) :=
      hsum.le_tsum γ fun γ' _ => boxCutoff_nonneg R₀ c₁ c₂ _
    linarith
  have hχ_sum : ∀ g : GroupG, projX g ∈ K₀ → (∑' γ : LatticeGamma, χ (gammaToG γ * g)) = 1 := by
    intro g hg
    have hΦ1 : 1 ≤ Φ g := hΦ_ge_one g hg
    have hinv : invSmooth (Φ g) = (Φ g)⁻¹ := invSmooth_eq_inv_of_ge (by linarith)
    have heq : (fun γ : LatticeGamma => χ (gammaToG γ * g)) =
        fun γ => φ (gammaToG γ * g) * (Φ g)⁻¹ := by
      funext γ; dsimp only [χ]; rw [hΦ_inv, hinv]
    rw [heq, tsum_mul_right]
    exact mul_inv_cancel₀ (by linarith)
  have hΦ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      if hy : 0 < p.2.1 then Φ (iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2) else 0)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
    intro p₀ hp₀
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    set R' : ℝ := |p₀.1| + 1
    set c₁' : ℝ := p₀.2.1 / 2
    set c₂' : ℝ := p₀.2.1 + 1
    have hS_fin := finite_overlap_two_boxes R₀ c₁ c₂ R' c₁' c₂' hR₀ hc₁ (by positivity) (half_pos hp₀)
    let S : Finset LatticeGamma := hS_fin.toFinset
    let U₀ : Set (ℝ × ℝ × ℝ) := {p | |p.1| < R' ∧ c₁' < p.2.1 ∧ p.2.1 < c₂'}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
          (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const))
    have hp₀_pos : 0 < p₀.2.1 := hp₀
    have hp₀_U₀ : p₀ ∈ U₀ := ⟨by dsimp [R']; linarith, by dsimp [c₁']; linarith, by dsimp [c₂']; linarith⟩
    have hev : (fun p : ℝ × ℝ × ℝ => if hy : 0 < p.2.1 then Φ (iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2) else 0) =ᶠ[nhds p₀]
        fun p : ℝ × ℝ × ℝ => ∑ γ ∈ S,
          if hy : 0 < p.2.1 then φ (gammaToG γ * iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2) else 0 := by
      filter_upwards [hU₀_open.mem_nhds hp₀_U₀] with p hp
      have hy : 0 < p.2.1 := lt_trans (half_pos hp₀) hp.2.1
      simp only [hy, ↓reduceDIte, Φ]
      rw [tsum_eq_sum (s := S)]
      intro γ hγS
      apply hφ_supp
      by_contra hnot; push Not at hnot
      apply hγS; apply hS_fin.mem_toFinset.mpr
      refine ⟨⟨⟨p.1, p.2.1⟩, hy⟩, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, ?_⟩
      rw [gToH_gamma_mul, gToH_iwasawaRaw] at hnot
      exact ⟨hnot.1.le, hnot.2.1.le, hnot.2.2.le⟩
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine ContDiffAt.sum fun γ _ => ?_
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    set a := ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ)
    set b := ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)
    set c := ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
    set d := ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
    let mob : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
      let den := (c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2
      (((a * p.1 + b) * (c * p.1 + d) + a * c * p.2.1 ^ 2) / den, p.2.1 / den, 0)
    have hden_pos : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → 0 < (c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2 := by
      intro p hp
      have hdet : a * d - b * c = 1 := by
        have := A.prop; rw [Matrix.det_fin_two] at this; dsimp only [a, b, c, d]; exact_mod_cast this
      by_contra hle
      have h0 : (c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hcy : c * p.2.1 = 0 := by nlinarith
      have hc0 : c = 0 := (mul_eq_zero.mp hcy).resolve_right hp.ne'
      have hd0 : d = 0 := by rw [hc0, zero_mul, zero_add] at h0; nlinarith
      rw [hc0, hd0] at hdet; norm_num at hdet
    have hev_γ : (fun p : ℝ × ℝ × ℝ =>
        if hy : 0 < p.2.1 then φ (gammaToG (QuotientGroup.mk A) * iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2) else 0) =ᶠ[nhds p₀]
        fun p : ℝ × ℝ × ℝ => boxCutoff R₀ c₁ c₂ (mob p) := by
      filter_upwards [hopen.mem_nhds hp₀] with p hp
      simp only [hp, ↓reduceDIte, φ, gToH_gamma_mul, gToH_iwasawaRaw, pslSmul_mk]
      set z : ℍ := ⟨⟨p.1, p.2.1⟩, hp⟩
      have hAz_coe : ((A • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [eq_intCast, Complex.ofReal_intCast, a, b, c, d]
      have hns : Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) = (c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2 := by
        rw [Complex.normSq_apply]; simp [z, sq]
      have hdet : a * d - b * c = 1 := by
        have := A.prop; rw [Matrix.det_fin_two] at this; dsimp only [a, b, c, d]; exact_mod_cast this
      have hre : (A • z).re = ((a * p.1 + b) * (c * p.1 + d) + a * c * p.2.1 ^ 2) /
          ((c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2) := by
        rw [← UpperHalfPlane.coe_re, hAz_coe, Complex.div_re, hns]; simp [z]; ring
      have him : (A • z).im = p.2.1 / ((c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2) := by
        rw [← UpperHalfPlane.coe_im, hAz_coe, Complex.div_im, hns]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, z]
        have hnum : a * p.2.1 * (c * p.1 + d) - (a * p.1 + b) * (c * p.2.1) = p.2.1 := by
          linear_combination p.2.1 * hdet
        rw [← sub_div, hnum]
      dsimp only [mob]; rw [hre, him]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev_γ
    have hmob_cd : ContDiffAt ℝ ∞ mob p₀ := by
      have hden_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => (c * p.1 + d) ^ 2 + (c * p.2.1) ^ 2) p₀ :=
        ((((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2).add
          ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).pow 2)).contDiffAt
      have hnum_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
          (a * p.1 + b) * (c * p.1 + d) + a * c * p.2.1 ^ 2) p₀ :=
        ((((contDiff_const.mul contDiff_fst).add contDiff_const).mul
          ((contDiff_const.mul contDiff_fst).add contDiff_const)).add
          (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2))).contDiffAt
      exact (hnum_cd.div hden_cd (hden_pos p₀ hp₀).ne').prodMk
        (((contDiff_fst.comp contDiff_snd).contDiffAt.div hden_cd (hden_pos p₀ hp₀).ne').prodMk contDiffAt_const)
    exact (boxCutoff_contDiff R₀ c₁ c₂).contDiffAt.comp p₀ hmob_cd
  have hχ_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
      iwasawaPullbackG (fun g => (χ g : ℂ)) (x, y, θ) = 0 := by
    intro x y θ h
    unfold iwasawaPullbackG
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceDIte]
      dsimp only [χ, φ]
      rw [gToH_iwasawaRaw]
      have hb : boxCutoff R₀ c₁ c₂ (x, y, 0) = 0 := boxCutoff_eq_zero_of_outside hc₁ h
      simp [hb]
    · simp only [hy, ↓reduceDIte]
  have hχ_cd : ContDiff ℝ ∞ (fun p => iwasawaPullbackG (fun g => (χ g : ℂ)) p) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hy : c₁ / 2 < p₀.2.1
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | c₁ / 2 < p.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have hev : (fun p => iwasawaPullbackG (fun g => (χ g : ℂ)) p) =ᶠ[nhds p₀]
          fun p => Complex.ofRealCLM (boxCutoff R₀ c₁ c₂ (p.1, p.2.1, 0) *
            invSmooth (if h : 0 < p.2.1 then Φ (iwasawaRaw ⟨⟨p.1, p.2.1⟩, h⟩ p.2.2) else 0)) := by
        filter_upwards [hopen.mem_nhds hy] with p hp
        have hp_pos : 0 < p.2.1 := lt_trans (half_pos hc₁) hp
        simp only [iwasawaPullbackG, hp_pos, ↓reduceDIte, χ, φ, gToH_iwasawaRaw, Complex.ofRealCLM_apply]
        rfl
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hopen0 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have hΦ_at := hΦ_cd.contDiffAt (hopen0.mem_nhds (lt_trans (half_pos hc₁) hy))
      have hb_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => boxCutoff R₀ c₁ c₂ (p.1, p.2.1, 0)) p₀ :=
        ((boxCutoff_contDiff R₀ c₁ c₂).comp
          (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const))).contDiffAt
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp p₀
        (hb_at.mul (invSmooth_contDiff.contDiffAt.comp p₀ hΦ_at))
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < c₁} :=
        isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
      have hev : (fun p => iwasawaPullbackG (fun g => (χ g : ℂ)) p) =ᶠ[nhds p₀] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds (by linarith : p₀.2.1 < c₁)] with p hp
        exact hχ_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl hp.le)))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨R₀, c₁, c₂, hR₀, hc₁, hc₁₂, χ, hχ_cd, hχ_supp, hχ_sum⟩

/-! #### Complex Marginal Splitting & Unipotent Weyl Collapse (`unipotent_collapse_box`) -/

/-- Exact variable-limit interval integral rewrite `∫_a^b g(t) dt = (b - a) * ∫_0^1 g(a + s * (b - a)) ds`. -/
private lemma intervalIntegral_eq_scale_unit {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    ∫ t in a..b, g t = ((b - a : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, g (a + s * (b - a)) := by
  by_cases hab : b = a
  · subst hab; simp
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr hab
    have hcomp := intervalIntegral.integral_comp_mul_right (f := fun u => g (a + u)) (a := (0 : ℝ)) (b := 1) (c := b - a) hne
    simp only [zero_mul, one_mul, smul_eq_mul, Complex.real_smul] at hcomp
    have hadd := intervalIntegral.integral_comp_add_left (f := g) (a := (0 : ℝ)) (b := b - a) a
    simp only [add_zero, add_sub_cancel] at hadd
    rw [← hadd, hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]

/-- Exact divergence-to-unipotent algebraic identity on smooth functions `A₁, A₂, A₃ : ℝ × ℝ × ℝ → ℂ`. -/
private lemma divergence_to_unipotent_identity
    (A₁ A₂ A₃ : ℝ × ℝ × ℝ → ℂ)
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂) (hA₃ : ContDiff ℝ ∞ A₃) :
    let u₁ : ℝ × ℝ × ℝ → ℂ := fun p =>
      ((p.2.1 ^ 2 : ℝ) : ℂ) * A₁ p - ((p.1 * p.2.1 : ℝ) : ℂ) * A₂ p +
        (((p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 : ℝ) : ℂ) * A₃ p
    let u₂ : ℝ × ℝ × ℝ → ℂ := fun p => -((p.2.1 : ℝ) : ℂ) * A₃ p
    let u₃ : ℝ × ℝ × ℝ → ℂ := fun p =>
      (((1 / 2 : ℝ) * p.2.1 : ℝ) : ℂ) * A₂ p - ((p.1 * p.2.1 : ℝ) : ℂ) * A₃ p
    let LE : (ℝ × ℝ × ℝ → ℂ) → ℝ × ℝ × ℝ → ℂ := fun g p => fderiv ℝ g p (1, 0, 0)
    let LEM : (ℝ × ℝ × ℝ → ℂ) → ℝ × ℝ × ℝ → ℂ := fun g p =>
      fderiv ℝ g p (p.2.1 ^ 2 - p.1 ^ 2, -2 * p.1 * p.2.1, -p.2.1)
    let LH : (ℝ × ℝ × ℝ → ℂ) → ℝ × ℝ × ℝ → ℂ := fun g p =>
      fderiv ℝ g p (2 * p.1, 2 * p.2.1, 0)
    ∀ p : ℝ × ℝ × ℝ,
      LE (fun q => u₁ q - LEM u₃ q) p + LEM (fun q => u₂ q + LE u₃ q) p =
        ((p.2.1 ^ 2 : ℝ) : ℂ) *
          (fderiv ℝ A₁ p (1, 0, 0) + fderiv ℝ A₂ p (0, 1, 0) + fderiv ℝ A₃ p (0, 0, 1)) := by
  intro u₁ u₂ u₃ LE LEM LH p
  have hu₁ : ContDiff ℝ ∞ u₁ := by
    dsimp only [u₁]
    refine (((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 2)).mul hA₁).sub
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).mul hA₂)).add
      ((Complex.ofRealCLM.contDiff.comp (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).mul
        (contDiff_fst.comp contDiff_snd))).mul hA₃)
  have hu₂ : ContDiff ℝ ∞ u₂ := by
    dsimp only [u₂]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).neg.mul hA₃
  have hu₃ : ContDiff ℝ ∞ u₃ := by
    dsimp only [u₃]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).mul hA₂).sub
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).mul hA₃)
  have hLE_cd : ContDiff ℝ ∞ (LE u₃) :=
    (ContinuousLinearMap.apply ℝ ℂ (1, 0, 0)).contDiff.comp (hu₃.fderiv_right (by simp))
  have hLEM_cd : ContDiff ℝ ∞ (LEM u₃) := by
    have hvec : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.2.1 ^ 2 - q.1 ^ 2, -2 * q.1 * q.2.1, -q.2.1)) :=
      (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_fst.pow 2)).prodMk
        ((((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_fst.comp contDiff_snd).neg)
    exact (hu₃.fderiv_right (by simp)).clm_apply hvec
  -- Step 1: Commutator `LEM (LE u₃) p - LE (LEM u₃) p = LH u₃ p` via Schwarz symmetry `fderiv_symmetric`!
  have hcomm : LEM (LE u₃) p - LE (LEM u₃) p = LH u₃ p := by
    let vE : ℝ × ℝ × ℝ := (1, 0, 0)
    let vEM : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.2.1 ^ 2 - q.1 ^ 2, -2 * q.1 * q.2.1, -q.2.1)
    have hvEM_d : HasFDerivAt vEM (fderiv ℝ vEM p) p := by
      have hcd : ContDiff ℝ ∞ vEM :=
        (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_fst.pow 2)).prodMk
          ((((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).prodMk
            (contDiff_fst.comp contDiff_snd).neg)
      exact (hcd.differentiable (by simp) p).hasFDerivAt
    have hvEM_E : fderiv ℝ vEM p vE = (-2 * p.1, -2 * p.2.1, 0) := by
      have h1 : HasDerivAt (fun t : ℝ => vEM (p + t • vE)) (-2 * p.1, -2 * p.2.1, 0) 0 := by
        have hx : HasDerivAt (fun t : ℝ => p.2.1 ^ 2 - (p.1 + t) ^ 2) (-2 * p.1) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_add p.1).pow 2).const_sub (p.2.1 ^ 2)
          refine this.congr_deriv ?_; simp
        have hy : HasDerivAt (fun t : ℝ => -2 * (p.1 + t) * p.2.1) (-2 * p.2.1) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).const_add p.1).const_mul (-2)).mul_const p.2.1
          refine this.congr_deriv ?_; ring
        have hθ : HasDerivAt (fun _ : ℝ => -p.2.1) 0 0 := hasDerivAt_const 0 _
        have hprod := HasFDerivAt.prodMk hx (HasFDerivAt.prodMk hy hθ)
        rw [hasDerivAt_iff_hasFDerivAt]
        convert hprod using 1
        · funext t; simp [vEM, vE, Prod.mk_add_mk]
        · ext <;> simp
      have h2 : HasDerivAt (fun t : ℝ => vEM (p + t • vE)) (fderiv ℝ vEM p vE) 0 := by
        have hφ : HasDerivAt (fun t : ℝ => p + t • vE) vE 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const vE)
        have h0 : p + (0 : ℝ) • vE = p := by simp
        have hd0 : HasFDerivAt vEM (fderiv ℝ vEM p) (p + (0 : ℝ) • vE) := by rwa [h0]
        exact hd0.comp_hasDerivAt 0 hφ
      exact h2.unique h1
    have hfd_LE : fderiv ℝ (LE u₃) p (vEM p) = (fderiv ℝ (fderiv ℝ u₃) p (vEM p)) vE := by
      have h1 := ((hu₃.fderiv_right (by simp) : ContDiff ℝ ∞ _).differentiable (by simp) p).hasFDerivAt
      have h2 := (ContinuousLinearMap.apply ℝ ℂ vE).hasFDerivAt.comp p h1
      exact congr_arg (fun L => L (vEM p)) h2.fderiv
    have hfd_LEM : fderiv ℝ (LEM u₃) p vE =
        (fderiv ℝ (fderiv ℝ u₃) p vE) (vEM p) + fderiv ℝ u₃ p (fderiv ℝ vEM p vE) := by
      have h1 := ((hu₃.fderiv_right (by simp) : ContDiff ℝ ∞ _).differentiable (by simp) p).hasFDerivAt
      have h2 := h1.clm_apply hvEM_d
      have hval := congr_arg (fun L => L vE) h2.fderiv
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply] at hval
      rw [hval, add_comm]
    have hsymm : (fderiv ℝ (fderiv ℝ u₃) p (vEM p)) vE = (fderiv ℝ (fderiv ℝ u₃) p vE) (vEM p) :=
      (hu₃.contDiffAt.isSymmSndFDerivAt (by simp)).eq (vEM p) vE
    dsimp only [LE, LEM, LH]
    rw [hfd_LE, hfd_LEM, hsymm, hvEM_E]
    have hneg_vec : (2 * p.1, 2 * p.2.1, (0 : ℝ)) = -(-2 * p.1, -2 * p.2.1, (0 : ℝ)) := by
      ext <;> simp <;> ring
    rw [hneg_vec, map_neg]
    ring
  -- Step 2: Linearity of `LE` and `LEM` reduces LHS to `LE u₁ + LEM u₂ + LH u₃`
  have hlin : LE (fun q => u₁ q - LEM u₃ q) p + LEM (fun q => u₂ q + LE u₃ q) p =
      LE u₁ p + LEM u₂ p + LH u₃ p := by
    have h1 : LE (fun q => u₁ q - LEM u₃ q) p = LE u₁ p - LE (LEM u₃) p := by
      dsimp only [LE]
      rw [fderiv_fun_sub (hu₁.differentiable (by simp) p) (hLEM_cd.differentiable (by simp) p)]
      simp
    have h2 : LEM (fun q => u₂ q + LE u₃ q) p = LEM u₂ p + LEM (LE u₃) p := by
      dsimp only [LEM]
      rw [fderiv_fun_add (hu₂.differentiable (by simp) p) (hLE_cd.differentiable (by simp) p)]
      simp
    rw [h1, h2]
    linear_combination hcomm
  rw [hlin]
  -- Step 3: Expand `LE u₁ + LEM u₂ + LH u₃` by product rule!
  have hmul_fd : ∀ (c : ℝ × ℝ × ℝ → ℝ) (A : ℝ × ℝ × ℝ → ℂ) (v : ℝ × ℝ × ℝ),
      ContDiff ℝ ∞ c → ContDiff ℝ ∞ A →
      fderiv ℝ (fun q => (c q : ℂ) * A q) p v =
        ((fderiv ℝ c p v : ℝ) : ℂ) * A p + (c p : ℂ) * fderiv ℝ A p v := by
    intro c A v hc hA
    have hc' : HasFDerivAt (fun q => (c q : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ c p)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p (hc.differentiable (by simp) p).hasFDerivAt
    have hA' : HasFDerivAt A (fderiv ℝ A p) p := (hA.differentiable (by simp) p).hasFDerivAt
    have hm := hc'.mul hA'
    have hval := congr_arg (fun L => L v) hm.fderiv
    change fderiv ℝ (fun q => (c q : ℂ) * A q) p v =
      (c p : ℂ) * fderiv ℝ A p v + A p * ((fderiv ℝ c p v : ℝ) : ℂ) at hval
    rw [hval]; ring
  have hlin_fd : ∀ (f₁ f₂ : ℝ × ℝ × ℝ → ℂ) (v : ℝ × ℝ × ℝ),
      ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      fderiv ℝ (fun q => f₁ q + f₂ q) p v = fderiv ℝ f₁ p v + fderiv ℝ f₂ p v ∧
      fderiv ℝ (fun q => f₁ q - f₂ q) p v = fderiv ℝ f₁ p v - fderiv ℝ f₂ p v := by
    intro f₁ f₂ v hf₁ hf₂
    exact ⟨by rw [fderiv_fun_add (hf₁.differentiable (by simp) p) (hf₂.differentiable (by simp) p)]; simp,
      by rw [fderiv_fun_sub (hf₁.differentiable (by simp) p) (hf₂.differentiable (by simp) p)]; simp⟩
  have hpoly : ∀ (v : ℝ × ℝ × ℝ),
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2) p v = 2 * p.2.1 * v.2.1 ∧
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => q.1 * q.2.1) p v = v.1 * p.2.1 + p.1 * v.2.1 ∧
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 + q.2.1 ^ 2) * q.2.1) p v =
        2 * p.1 * p.2.1 * v.1 + (p.1 ^ 2 + 3 * p.2.1 ^ 2) * v.2.1 ∧
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => -q.2.1) p v = -v.2.1 ∧
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => (1 / 2 : ℝ) * q.2.1) p v = (1 / 2 : ℝ) * v.2.1 := by
    intro v
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
      hasFDerivAt_fst
    have hd2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      hasFDerivAt_fst.comp p hasFDerivAt_snd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := congr_arg (fun L => L v) (hd2.pow 2).fderiv; change fderiv ℝ (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2) p v = _ at h; simp at h; linarith
    · have h := congr_arg (fun L => L v) (hd1.mul hd2).fderiv; change fderiv ℝ (fun q : ℝ × ℝ × ℝ => q.1 * q.2.1) p v = _ at h; simp at h; linarith
    · have h := congr_arg (fun L => L v) (((hd1.pow 2).add (hd2.pow 2)).mul hd2).fderiv; change fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 + q.2.1 ^ 2) * q.2.1) p v = _ at h; simp at h; linarith
    · have h := congr_arg (fun L => L v) hd2.neg.fderiv; change fderiv ℝ (fun q : ℝ × ℝ × ℝ => -q.2.1) p v = _ at h; simpa using h
    · have h := congr_arg (fun L => L v) (hd2.const_mul (1 / 2 : ℝ)).fderiv; change fderiv ℝ (fun q : ℝ × ℝ × ℝ => (1 / 2 : ℝ) * q.2.1) p v = _ at h; simpa [one_div] using h
  have hdecomp : ∀ (A : ℝ × ℝ × ℝ → ℂ) (vx vy vθ : ℝ),
      fderiv ℝ A p (vx, vy, vθ) =
        (vx : ℂ) * fderiv ℝ A p (1, 0, 0) + (vy : ℂ) * fderiv ℝ A p (0, 1, 0) +
        (vθ : ℂ) * fderiv ℝ A p (0, 0, 1) := by
    intro A vx vy vθ
    have hv : (vx, vy, vθ) = vx • (1, 0, 0) + vy • (0, 1, 0) + vθ • (0, 0, 1) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, Complex.real_smul]
  have hcd_y2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2) := (contDiff_fst.comp contDiff_snd).pow 2
  have hcd_xy : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1 * q.2.1) := contDiff_fst.mul (contDiff_fst.comp contDiff_snd)
  have hcd_r2y : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 + q.2.1 ^ 2) * q.2.1) :=
    ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).mul (contDiff_fst.comp contDiff_snd)
  have hcd_ny : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => -q.2.1) := (contDiff_fst.comp contDiff_snd).neg
  have hcd_hy : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (1 / 2 : ℝ) * q.2.1) :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hcd_y2C : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((q.2.1 ^ 2 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd_y2
  have hcd_xyC : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((q.1 * q.2.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd_xy
  have hcd_r2yC : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (((q.1 ^ 2 + q.2.1 ^ 2) * q.2.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd_r2y
  have hcd_hyC : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (((1 / 2 : ℝ) * q.2.1 : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd_hy
  have h1 : LE u₁ p =
      ((p.2.1 ^ 2 : ℝ) : ℂ) * fderiv ℝ A₁ p (1, 0, 0) -
      ((p.2.1 : ℝ) : ℂ) * A₂ p - ((p.1 * p.2.1 : ℝ) : ℂ) * fderiv ℝ A₂ p (1, 0, 0) +
      ((2 * p.1 * p.2.1 : ℝ) : ℂ) * A₃ p +
      (((p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 : ℝ) : ℂ) * fderiv ℝ A₃ p (1, 0, 0) := by
    dsimp only [LE, u₁]
    have hsplit1 := (hlin_fd (fun q => ((q.2.1 ^ 2 : ℝ) : ℂ) * A₁ q - ((q.1 * q.2.1 : ℝ) : ℂ) * A₂ q)
      (fun q => (((q.1 ^ 2 + q.2.1 ^ 2) * q.2.1 : ℝ) : ℂ) * A₃ q) (1, 0, 0)
      ((hcd_y2C.mul hA₁).sub (hcd_xyC.mul hA₂)) (hcd_r2yC.mul hA₃)).1
    have hsplit2 := (hlin_fd (fun q => ((q.2.1 ^ 2 : ℝ) : ℂ) * A₁ q)
      (fun q => ((q.1 * q.2.1 : ℝ) : ℂ) * A₂ q) (1, 0, 0)
      (hcd_y2C.mul hA₁) (hcd_xyC.mul hA₂)).2
    rw [hsplit1, hsplit2, hmul_fd _ A₁ _ hcd_y2 hA₁, hmul_fd _ A₂ _ hcd_xy hA₂,
      hmul_fd _ A₃ _ hcd_r2y hA₃]
    obtain ⟨hp1, hp2, hp3, _, _⟩ := hpoly (1, 0, 0)
    rw [hp1, hp2, hp3]
    push_cast; ring
  have h2 : LEM u₂ p =
      ((2 * p.1 * p.2.1 : ℝ) : ℂ) * A₃ p +
      (-((p.2.1 : ℝ) : ℂ)) * (((p.2.1 ^ 2 - p.1 ^ 2 : ℝ) : ℂ) * fderiv ℝ A₃ p (1, 0, 0) +
        ((-2 * p.1 * p.2.1 : ℝ) : ℂ) * fderiv ℝ A₃ p (0, 1, 0) +
        ((-p.2.1 : ℝ) : ℂ) * fderiv ℝ A₃ p (0, 0, 1)) := by
    dsimp only [LEM, u₂]
    have heq_u2 : (fun q : ℝ × ℝ × ℝ => -((q.2.1 : ℝ) : ℂ) * A₃ q) =
        fun q => (((-q.2.1 : ℝ) : ℂ)) * A₃ q := by funext q; push_cast; ring
    rw [heq_u2, hmul_fd _ A₃ _ hcd_ny hA₃, hdecomp A₃]
    obtain ⟨_, _, _, hp4, _⟩ := hpoly (p.2.1 ^ 2 - p.1 ^ 2, -2 * p.1 * p.2.1, -p.2.1)
    rw [hp4]; push_cast; ring
  have h3 : LH u₃ p =
      ((p.2.1 : ℝ) : ℂ) * A₂ p +
      (((1 / 2 * p.2.1 : ℝ) : ℂ)) * (((2 * p.1 : ℝ) : ℂ) * fderiv ℝ A₂ p (1, 0, 0) +
        ((2 * p.2.1 : ℝ) : ℂ) * fderiv ℝ A₂ p (0, 1, 0)) -
      ((4 * p.1 * p.2.1 : ℝ) : ℂ) * A₃ p -
      ((p.1 * p.2.1 : ℝ) : ℂ) * (((2 * p.1 : ℝ) : ℂ) * fderiv ℝ A₃ p (1, 0, 0) +
        ((2 * p.2.1 : ℝ) : ℂ) * fderiv ℝ A₃ p (0, 1, 0)) := by
    dsimp only [LH, u₃]
    have hsplit := (hlin_fd (fun q => (((1 / 2 : ℝ) * q.2.1 : ℝ) : ℂ) * A₂ q)
      (fun q => ((q.1 * q.2.1 : ℝ) : ℂ) * A₃ q) (2 * p.1, 2 * p.2.1, 0)
      (hcd_hyC.mul hA₂) (hcd_xyC.mul hA₃)).2
    rw [hsplit, hmul_fd _ A₂ _ hcd_hy hA₂, hmul_fd _ A₃ _ hcd_xy hA₃,
      hdecomp A₂, hdecomp A₃]
    obtain ⟨_, hp2, _, _, hp5⟩ := hpoly (2 * p.1, 2 * p.2.1, 0)
    rw [hp2, hp5]; push_cast; ring
  rw [h1, h2, h3]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
/-- **Core Unipotent Collapse on a Compact Box (Proposition 4.1 Steps 1–2):**
    Given a fixed compact box `[-R₀, R₀] × [c₁, c₂]`, constructs explicit enlarged strip parameters
    `0 < c_K < C_K`, `0 < R_K`, `0 < C_col` such that ANY smooth `f : GroupG → ℂ` supported inside
    `(-R₀, R₀) × (c₁, c₂)` with vanishing Haar triple integral collapses into `Q = L_E(Ψ_+ - Ψ_- ∘ ℓ_w)`
    with exact same Poincaré sum, exact zero horizontal integral, support in `[-R_K, R_K] × [c_K, C_K]`,
    and `C^4` norm bounded by `C_col * M` (from `C^6` bound `M` on `f`).
    Moreover, if `f` is `θ`-independent, `Ψ_+` and `Ψ_-` are `θ`-independent! -/
theorem unipotent_collapse_box (R₀ c₁ c₂ : ℝ) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) :
    ∃ (R_K c_K C_K C_col : ℝ), 0 < R_K ∧ 0 < c_K ∧ c_K < C_K ∧ 0 < C_col ∧
      ∀ (f : GroupG → ℂ) (M : ℝ), 0 ≤ M →
        ContDiff ℝ ∞ (iwasawaPullbackG f) →
        (∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) → iwasawaPullbackG f (x, y, θ) = 0) →
        (∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ)) = 0 →
        (∀ k ≤ 6, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ k (iwasawaPullbackG f) p‖ ≤ M) →
        ∃ (Ψp Ψm Q : GroupG → ℂ),
          (∀ g : GroupG, Q g = derivRightL .E Ψp g - derivRightL .E (fun h => Ψm (weylG * h)) g) ∧
          (∀ g : GroupG, f g = derivRightL .E Ψp g + derivRightL .EMinus Ψm g) ∧
          ContDiff ℝ ∞ (iwasawaPullbackG Q) ∧
          (∀ x y θ : ℝ, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) →
            iwasawaPullbackG Q (x, y, θ) = 0) ∧
          (∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
            iwasawaPullbackG Ψp (x, y, θ) = 0 ∧ iwasawaPullbackG Ψm (x, y, θ) = 0) ∧
          (∀ g : GroupG, (∑' γ : LatticeGamma, Q (gammaToG γ * g)) =
            ∑' γ : LatticeGamma, f (gammaToG γ * g)) ∧
          (∀ y θ : ℝ, 0 < y → ∫ x in (-R_K)..R_K, iwasawaPullbackG Q (x, y, θ) = 0) ∧
          (∀ k ≤ 4, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ k (iwasawaPullbackG Q) p‖ ≤ C_col * M) ∧
          ((∀ x y θ₁ θ₂ : ℝ, iwasawaPullbackG f (x, y, θ₁) = iwasawaPullbackG f (x, y, θ₂)) →
            (∀ x y θ₁ θ₂ : ℝ, iwasawaPullbackG Ψp (x, y, θ₁) = iwasawaPullbackG Ψp (x, y, θ₂)) ∧
            (∀ x y θ₁ θ₂ : ℝ, iwasawaPullbackG Ψm (x, y, θ₁) = iwasawaPullbackG Ψm (x, y, θ₂))) := by
  set R_K : ℝ := max R₀ (R₀ / c₁ ^ 2) + 1
  set c_K : ℝ := min c₁ (c₁ / (R₀ ^ 2 + c₂ ^ 2)) / 2
  set C_K : ℝ := max c₂ (c₂ / c₁ ^ 2) + 1
  have hR_K : 0 < R_K := by positivity
  have hc_K : 0 < c_K := by positivity
  have hcK_lt : c_K < C_K := by
    have h1 : c_K ≤ c₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : c₂ ≤ C_K := by dsimp [C_K]; linarith [le_max_left c₂ (c₂ / c₁ ^ 2)]
    linarith
  have hR₀_lt : R₀ < R_K := by dsimp [R_K]; linarith [le_max_left R₀ (R₀ / c₁ ^ 2)]
  have hcK_lt_c₁ : c_K < c₁ := by
    have : c_K ≤ c₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hc₂_lt_CK : c₂ < C_K := by dsimp [C_K]; linarith [le_max_left c₂ (c₂ / c₁ ^ 2)]
  -- Weyl image of `[-R₀, R₀] × [c₁, c₂]` lies strictly inside `(-R_K, R_K) × (c_K, C_K)`
  have hweyl_box : ∀ x y : ℝ, 0 < y →
      (|-x / (x ^ 2 + y ^ 2)| < R₀ ∧ c₁ < y / (x ^ 2 + y ^ 2) ∧ y / (x ^ 2 + y ^ 2) < c₂) →
      |x| < R_K ∧ c_K < y ∧ y < C_K := by
    intro x y hy ⟨h1, h2, h3⟩
    set r2 := x ^ 2 + y ^ 2
    have hr2 : 0 < r2 := by positivity
    set x' := -x / r2
    set y' := y / r2
    have hr2' : x' ^ 2 + y' ^ 2 = r2⁻¹ := by
      dsimp only [x', y', r2]; field_simp [hr2.ne']
    have hx_eq : x = -x' / (x' ^ 2 + y' ^ 2) := by
      rw [hr2', div_inv_eq_mul]; dsimp only [x']; field_simp [hr2.ne']
    have hy_eq : y = y' / (x' ^ 2 + y' ^ 2) := by
      rw [hr2', div_inv_eq_mul]; dsimp only [y']; field_simp [hr2.ne']
    have hden_lo : c₁ ^ 2 ≤ x' ^ 2 + y' ^ 2 := by nlinarith [sq_nonneg x', h2]
    have hden_hi : x' ^ 2 + y' ^ 2 ≤ R₀ ^ 2 + c₂ ^ 2 := by
      have hx'2 : x' ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_le.mp h1.le]
      nlinarith [h3]
    refine ⟨?_, ?_, ?_⟩
    · rw [hx_eq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < x' ^ 2 + y' ^ 2)]
      have hle : |x'| / (x' ^ 2 + y' ^ 2) ≤ R₀ / c₁ ^ 2 := by
        calc |x'| / (x' ^ 2 + y' ^ 2) ≤ R₀ / (x' ^ 2 + y' ^ 2) :=
              div_le_div_of_nonneg_right h1.le (by positivity)
          _ ≤ R₀ / c₁ ^ 2 := div_le_div_of_nonneg_left hR₀.le (by positivity) hden_lo
      have : R₀ / c₁ ^ 2 ≤ max R₀ (R₀ / c₁ ^ 2) := le_max_right _ _
      dsimp [R_K]; linarith
    · rw [hy_eq]
      have hge : c₁ / (R₀ ^ 2 + c₂ ^ 2) ≤ y' / (x' ^ 2 + y' ^ 2) := by
        calc c₁ / (R₀ ^ 2 + c₂ ^ 2) ≤ y' / (R₀ ^ 2 + c₂ ^ 2) :=
              div_le_div_of_nonneg_right h2.le (by positivity)
          _ ≤ y' / (x' ^ 2 + y' ^ 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) hden_hi
      have hmin : c_K < c₁ / (R₀ ^ 2 + c₂ ^ 2) := by
        have hpos : 0 < c₁ / (R₀ ^ 2 + c₂ ^ 2) := by positivity
        have : c_K ≤ (c₁ / (R₀ ^ 2 + c₂ ^ 2)) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith
      linarith
    · rw [hy_eq]
      have hle : y' / (x' ^ 2 + y' ^ 2) ≤ c₂ / c₁ ^ 2 := by
        calc y' / (x' ^ 2 + y' ^ 2) ≤ c₂ / (x' ^ 2 + y' ^ 2) :=
              div_le_div_of_nonneg_right h3.le (by positivity)
          _ ≤ c₂ / c₁ ^ 2 := div_le_div_of_nonneg_left (by linarith) (by positivity) hden_lo
      have : c₂ / c₁ ^ 2 ≤ max c₂ (c₂ / c₁ ^ 2) := le_max_right _ _
      dsimp [C_K]; linarith
  -- Pre-compute uniform `f`-independent smoothness bounds for fixed auxiliary functions on compact boxes!
  let η₁ : ℝ → ℝ := unitBumpOn (-R₀) R₀
  let η₂ : ℝ → ℝ := unitBumpOn c₁ c₂
  have hη₁_cd : ContDiff ℝ ∞ η₁ := unitBumpOn_contDiff (-R₀) R₀
  have hη₂_cd : ContDiff ℝ ∞ η₂ := unitBumpOn_contDiff c₁ c₂
  -- Compact box `B_K = [-R_K, R_K] × [c_K, C_K] × [0, π]` for bounding fixed `C^∞` multipliers & `weylIwasawa`
  let B_K : Set (ℝ × ℝ × ℝ) := Set.Icc (-R_K) R_K ×ˢ Set.Icc c_K C_K ×ˢ Set.Icc (0 : ℝ) Real.pi
  have hB_K_comp : IsCompact B_K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let B_0 : Set (ℝ × ℝ × ℝ) := Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi
  have hB_0_comp : IsCompact B_0 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  -- Smooth cutoff `y⁻²` extended smoothly to all of `ℝ` (equal to `y⁻²` on `y ≥ c₁`)
  let yInv2 : ℝ → ℝ := fun y => (invSmooth ((y / c₁) * (1 / 2))) ^ 2 * (1 / (2 * c₁)) ^ 2
  -- Even simpler: `yInv2Smooth y := invSmooth (y / c₁) ^ 2 / c₁ ^ 2`? Check: for `y ≥ c₁`, `y / c₁ ≥ 1 ≥ 1/2`, so `invSmooth (y / c₁) = c₁ / y`, squared `/ c₁ ^ 2 = y⁻²`!
  let yInv2S : ℝ → ℝ := fun y => (invSmooth (y / c₁)) ^ 2 / c₁ ^ 2
  have hyInv2S_cd : ContDiff ℝ ∞ yInv2S :=
    ((invSmooth_contDiff.comp (contDiff_id.div_const c₁)).pow 2).div_const (c₁ ^ 2)
  have hyInv2S_eq : ∀ y : ℝ, c₁ ≤ y → yInv2S y = y ^ (-2 : ℤ) := fun y hy => by
    have hge : 1 / 2 ≤ y / c₁ := by
      have h1 : 1 ≤ y / c₁ := (one_le_div hc₁).mpr hy
      linarith
    dsimp only [yInv2S]
    rw [invSmooth_eq_inv_of_ge hge, inv_div, div_pow, div_div, mul_comm (y ^ 2), ← div_div,
      div_self (pow_ne_zero 2 hc₁.ne'), one_div, zpow_neg, zpow_two, sq]
  -- Helper: bound `iteratedFDeriv` of any fixed `C^∞` function on `B_K` for `j ≤ 6`
  have hex_bdd_BK : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (φ : ℝ × ℝ × ℝ → H), ContDiffOn ℝ ∞ φ {p | 0 < p.2.1} →
      ∃ C ≥ 1, ∀ j ≤ 6, ∀ p ∈ B_K, ‖iteratedFDeriv ℝ j φ p‖ ≤ C := by
    intro H _ _ φ hφ
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    have hsub : B_K ⊆ {p : ℝ × ℝ × ℝ | 0 < p.2.1} := fun p hp => lt_of_lt_of_le hc_K hp.2.1.1
    have hj : ∀ j : ℕ, ∃ Mj ≥ 1, ∀ p ∈ B_K, ‖iteratedFDeriv ℝ j φ p‖ ≤ Mj := fun j => by
      have hcont : ContinuousOn (iteratedFDerivWithin ℝ j φ {p | 0 < p.2.1}) {p | 0 < p.2.1} :=
        hφ.continuousOn_iteratedFDerivWithin (by simp) hopen.uniqueDiffOn
      obtain ⟨B, hB⟩ := hB_K_comp.exists_bound_of_continuousOn (hcont.mono hsub)
      refine ⟨max 1 B, le_max_left _ _, fun p hp => ?_⟩
      rw [← iteratedFDerivWithin_of_isOpen j hopen (hsub hp)]
      exact (hB p hp).trans (le_max_right _ _)
    choose Mj hMj1 hMj using hj
    refine ⟨1 + ∑ j ∈ Finset.range 7, Mj j, by
      have : 0 ≤ ∑ j ∈ Finset.range 7, Mj j := Finset.sum_nonneg fun j _ => le_trans zero_le_one (hMj1 j)
      linarith, fun j hj p hp => ?_⟩
    have hmem : j ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
    have h1 := hMj j p hp
    have h2 : Mj j ≤ ∑ i ∈ Finset.range 7, Mj i :=
      Finset.single_le_sum (fun i _ => le_trans zero_le_one (hMj1 i)) hmem
    linarith
  -- Bound `yInv2S`, `η₁`, `η₂`, polynomials, and `weylIwasawa` on `B_K`!
  obtain ⟨C_y2, hCy2_1, hC_y2⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => (yInv2S p.2.1 : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hyInv2S_cd.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  obtain ⟨C_η1, hCη1_1, hC_η1⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => (η₁ p.1 : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp contDiff_fst)).contDiffOn
  obtain ⟨C_η2, hCη2_1, hC_η2⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => (η₂ p.2.1 : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp contDiff_snd))).contDiffOn
  obtain ⟨C_poly1, hCp1_1, hC_p1⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => ((p.2.1 ^ 2 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 2)).contDiffOn
  obtain ⟨C_poly2, hCp2_1, hC_p2⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => ((p.1 * p.2.1 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
  obtain ⟨C_poly3, hCp3_1, hC_p3⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => (((p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).mul
      (contDiff_fst.comp contDiff_snd))).contDiffOn
  obtain ⟨C_poly4, hCp4_1, hC_p4⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => -((p.2.1 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).neg.contDiffOn
  obtain ⟨C_poly5, hCp5_1, hC_p5⟩ := hex_bdd_BK (fun p : ℝ × ℝ × ℝ => (((1 / 2 : ℝ) * p.2.1 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
  obtain ⟨C_vEM, hCvEM_1, hC_vEM⟩ := hex_bdd_BK
    (fun p : ℝ × ℝ × ℝ => (p.2.1 ^ 2 - p.1 ^ 2, -2 * p.1 * p.2.1, -p.2.1))
    ((((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_fst.pow 2)).prodMk
      (((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_fst.comp contDiff_snd).neg)).contDiffOn
  have hweyl_cdOn : ContDiffOn ℝ ∞ weylIwasawa {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
    unfold weylIwasawa
    have hden : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2) {p | 0 < p.2.1} :=
      ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).contDiffOn
    have hden_ne : ∀ p ∈ {p : ℝ × ℝ × ℝ | 0 < p.2.1}, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 :=
      fun p hp => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp))
    refine ((contDiff_fst.neg.contDiffOn.div hden hden_ne).prodMk ?_)
    refine (((contDiff_fst.comp contDiff_snd).contDiffOn.div hden hden_ne).prodMk ?_)
    have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1 / p.2.1) {p | 0 < p.2.1} :=
      contDiff_fst.contDiffOn.div (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.ne'
    exact ((contDiff_snd.comp contDiff_snd).sub contDiff_const).contDiffOn.add
      (Real.contDiff_arctan.comp_contDiffOn hq)
  obtain ⟨C_weyl, hCweyl_1, hC_weyl⟩ := hex_bdd_BK weylIwasawa hweyl_cdOn
  -- Build a SINGLE explicit positive constant `C_col` out of all these `f`-independent constants!
  let K_M := max C_y2 (max C_η1 (max C_η2 (max C_poly1 (max C_poly2 (max C_poly3
    (max C_poly4 (max C_poly5 (max C_vEM (max C_weyl (max R_K (max C_K (max Real.pi 1))))))))))))
  have hKM1 : 1 ≤ K_M := by
    dsimp only [K_M]
    repeat (first | exact le_rfl | apply le_max_of_le_right)
  -- Compute generous clean polynomial bound in `K_M` (depends ONLY on `R₀, c₁, c₂`!)
  let C_q : ℝ := 64 * K_M
  let C_m1 : ℝ := 2 * K_M * C_q
  let C_m2 : ℝ := K_M * C_m1
  let C_scale : ℝ := 64 * (4 * K_M) ^ 6
  let C_A1 : ℝ := C_scale * (C_q + 64 * K_M * C_m1)
  let C_A2 : ℝ := 64 * K_M * (C_scale * (C_m1 + 64 * K_M * C_m2))
  let C_A3 : ℝ := 64 * K_M * (64 * K_M * (C_scale * C_m2))
  let C_u : ℝ := 64 * K_M * (C_A1 + C_A2 + C_A3)
  let C_Ψ : ℝ := C_u + 64 * K_M * C_u + C_u
  let C_col : ℝ := C_Ψ + 120 * C_Ψ * K_M ^ 5
  have hKM_pos : 0 < K_M := by linarith only [hKM1]
  have hCq_pos : 0 < C_q := mul_pos (by norm_num) hKM_pos
  have hCm1_pos : 0 < C_m1 := mul_pos (mul_pos (by norm_num) hKM_pos) hCq_pos
  have hCm2_pos : 0 < C_m2 := mul_pos hKM_pos hCm1_pos
  have hCsc_pos : 0 < C_scale := mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) hKM_pos) 6)
  have hCA1_pos : 0 < C_A1 := mul_pos hCsc_pos (add_pos hCq_pos (mul_pos (mul_pos (by norm_num) hKM_pos) hCm1_pos))
  have hCA2_pos : 0 < C_A2 := mul_pos (mul_pos (by norm_num) hKM_pos) (mul_pos hCsc_pos (add_pos hCm1_pos (mul_pos (mul_pos (by norm_num) hKM_pos) hCm2_pos)))
  have hCA3_pos : 0 < C_A3 := mul_pos (mul_pos (by norm_num) hKM_pos) (mul_pos (mul_pos (by norm_num) hKM_pos) (mul_pos hCsc_pos hCm2_pos))
  have hCu_pos : 0 < C_u := mul_pos (mul_pos (by norm_num) hKM_pos) (add_pos (add_pos hCA1_pos hCA2_pos) hCA3_pos)
  have hCΨ_pos : 0 < C_Ψ := add_pos (add_pos hCu_pos (mul_pos (mul_pos (by norm_num) hKM_pos) hCu_pos)) hCu_pos
  have hCcol_pos : 0 < C_col := add_pos hCΨ_pos (mul_pos (mul_pos (by norm_num) hCΨ_pos) (pow_pos hKM_pos 5))
  refine ⟨R_K, c_K, C_K, C_col, hR_K, hc_K, hcK_lt, hCcol_pos, ?_⟩
  intro f M hM hf_cd hf_supp hf_int hf_bdd
  -- Define `q(x, y, θ) = yInv2S(y) * iwasawaPullbackG f (x, y, θ)` (globally `C^∞` on `ℝ × ℝ × ℝ`!)
  let g : ℝ × ℝ × ℝ → ℂ := iwasawaPullbackG f
  have hg_per : ∀ x y θ : ℝ, g (x, y, θ + Real.pi) = g (x, y, θ) := by
    intro x y θ
    dsimp only [g, iwasawaPullbackG]
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceDIte]
      have h1 : θ + Real.pi = θ + ((1 : ℤ) : ℝ) * Real.pi := by simp
      rw [h1, iwasawaRaw_add_zmul_pi]
    · simp only [hy, ↓reduceDIte]
  let q : ℝ × ℝ × ℝ → ℂ := fun p => (yInv2S p.2.1 : ℂ) * g p
  have hq_cd : ContDiff ℝ ∞ q :=
    (Complex.ofRealCLM.contDiff.comp (hyInv2S_cd.comp (contDiff_fst.comp contDiff_snd))).mul hf_cd
  have hq_eq : ∀ x y θ : ℝ, c₁ ≤ y → q (x, y, θ) = ((y ^ (-2 : ℤ) : ℝ) : ℂ) * g (x, y, θ) := by
    intro x y θ hy; dsimp only [q]; rw [hyInv2S_eq y hy]
  have hq_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) → q (x, y, θ) = 0 := by
    intro x y θ h; dsimp only [q, g]; rw [hf_supp x y θ h, mul_zero]
  have hq_per : ∀ x y θ : ℝ, q (x, y, θ + Real.pi) = q (x, y, θ) := by
    intro x y θ; dsimp only [q]; rw [hg_per]
  -- Define complex marginal primitives `m₁, m₂, A₁, B₂, A₂, M₂, A₃`
  let m₁ : ℝ × ℝ → ℂ := fun p => ∫ u in (-R₀)..R₀, q (u, p.1, p.2)
  let m₂ : ℝ → ℂ := fun θ => ∫ v in c₁..c₂, m₁ (v, θ)
  let A₁ : ℝ × ℝ × ℝ → ℂ := fun p => ∫ u in (-R₀)..p.1, (q (u, p.2.1, p.2.2) - (η₁ u : ℂ) * m₁ (p.2.1, p.2.2))
  let B₂ : ℝ × ℝ → ℂ := fun p => ∫ v in c₁..p.1, (m₁ (v, p.2) - (η₂ v : ℂ) * m₂ p.2)
  let A₂ : ℝ × ℝ × ℝ → ℂ := fun p => (η₁ p.1 : ℂ) * B₂ (p.2.1, p.2.2)
  let M₂ : ℝ → ℂ := fun θ => ∫ ϑ in (0 : ℝ)..θ, m₂ ϑ
  let A₃ : ℝ × ℝ × ℝ → ℂ := fun p => (η₁ p.1 : ℂ) * (η₂ p.2.1 : ℂ) * M₂ p.2.2
  -- Smoothness of `m₁, m₂` (proved once, without unfolding `q`/`m₁`!)
  have hm1_un : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) => q (u, p.1, p.2)) := by
    have hmap : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (w.2, w.1.1, w.1.2)) :=
      contDiff_snd.prodMk ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_fst))
    have heq : (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) => q (u, p.1, p.2)) =
        q ∘ (fun w : (ℝ × ℝ) × ℝ => (w.2, w.1.1, w.1.2)) := by
      funext ⟨⟨y, θ⟩, u⟩; rfl
    rw [heq]
    exact hq_cd.comp hmap
  have hm1_cd : ContDiff ℝ ∞ m₁ := contDiff_intervalIntegral_param hm1_un (-R₀) R₀
  have hm2_un : ContDiff ℝ ∞ (Function.uncurry fun (θ : ℝ) (v : ℝ) => m₁ (v, θ)) := by
    have heq : (Function.uncurry fun (θ : ℝ) (v : ℝ) => m₁ (v, θ)) =
        m₁ ∘ (fun w : ℝ × ℝ => (w.2, w.1)) := by
      funext ⟨θ, v⟩; rfl
    rw [heq]
    exact hm1_cd.comp (contDiff_snd.prodMk contDiff_fst)
  have hm2_cd : ContDiff ℝ ∞ m₂ := contDiff_intervalIntegral_param hm2_un c₁ c₂
  -- Verify `target2_unipotent_divergence_unfolding` on `.re` and `.im` of `q`!
  have hq_eq_box : ∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, q (x, y, θ) = 0 := by
    rw [← hf_int]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hc₁₂.le] at hy
    refine intervalIntegral.integral_congr fun x _ => hq_eq x y θ hy.1
  have hq_re_int : ∫ ϑ in (0 : ℝ)..Real.pi, marginalM2 (fun x y θ => (q (x, y, θ)).re) R₀ c₁ c₂ ϑ = 0 := by
    have hpull : ∀ (a b : ℝ) (h : ℝ → ℂ), Continuous h →
        (∫ t in a..b, h t).re = ∫ t in a..b, (h t).re := fun a b h hh =>
      (Complex.reCLM.intervalIntegral_comp_comm (hh.intervalIntegrable a b)).symm
    have h1 := congr_arg Complex.re hq_eq_box
    rw [Complex.zero_re] at h1
    rw [hpull 0 Real.pi m₂ hm2_cd.continuous] at h1
    refine Eq.trans ?_ h1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold marginalM2 marginalM1
    dsimp only [m₂]
    rw [hpull c₁ c₂ (fun v => m₁ (v, θ)) (hm1_cd.continuous.comp (continuous_id.prodMk continuous_const))]
    refine intervalIntegral.integral_congr fun v _ => ?_
    exact (hpull (-R₀) R₀ (fun u => q (u, v, θ))
      (hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).symm
  have hq_im_int : ∫ ϑ in (0 : ℝ)..Real.pi, marginalM2 (fun x y θ => (q (x, y, θ)).im) R₀ c₁ c₂ ϑ = 0 := by
    have hpull : ∀ (a b : ℝ) (h : ℝ → ℂ), Continuous h →
        (∫ t in a..b, h t).im = ∫ t in a..b, (h t).im := fun a b h hh =>
      (Complex.imCLM.intervalIntegral_comp_comm (hh.intervalIntegrable a b)).symm
    have h1 := congr_arg Complex.im hq_eq_box
    rw [Complex.zero_im] at h1
    rw [hpull 0 Real.pi m₂ hm2_cd.continuous] at h1
    refine Eq.trans ?_ h1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold marginalM2 marginalM1
    dsimp only [m₂]
    rw [hpull c₁ c₂ (fun v => m₁ (v, θ)) (hm1_cd.continuous.comp (continuous_id.prodMk continuous_const))]
    refine intervalIntegral.integral_congr fun v _ => ?_
    exact (hpull (-R₀) R₀ (fun u => q (u, v, θ))
      (hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).symm
  have ht2_re := target2_unipotent_divergence_unfolding.1
    (fun x y θ => (q (x, y, θ)).re) η₁ η₂ R₀ c₁ c₂ hR₀ hc₁ hc₁₂
    (Complex.continuous_re.comp hq_cd.continuous) hη₁_cd.continuous hη₂_cd.continuous
    (fun x y θ h => by rw [hq_supp x y θ h, Complex.zero_re])
    (fun x hx => unitBumpOn_eq_zero_of_outside (by linarith) hx)
    (fun y hy => unitBumpOn_eq_zero_of_outside hc₁₂ hy)
    (fun x y θ => by rw [hq_per])
    (integral_unitBumpOn (by linarith)) (integral_unitBumpOn hc₁₂) hq_re_int
  have ht2_im := target2_unipotent_divergence_unfolding.1
    (fun x y θ => (q (x, y, θ)).im) η₁ η₂ R₀ c₁ c₂ hR₀ hc₁ hc₁₂
    (Complex.continuous_im.comp hq_cd.continuous) hη₁_cd.continuous hη₂_cd.continuous
    (fun x y θ h => by rw [hq_supp x y θ h, Complex.zero_im])
    (fun x hx => unitBumpOn_eq_zero_of_outside (by linarith) hx)
    (fun y hy => unitBumpOn_eq_zero_of_outside hc₁₂ hy)
    (fun x y θ => by rw [hq_per])
    (integral_unitBumpOn (by linarith)) (integral_unitBumpOn hc₁₂) hq_im_int
  have hA1_eq : A₁ = fun p : ℝ × ℝ × ℝ =>
      ((p.1 - (-R₀) : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1,
        (q (-R₀ + s * (p.1 - (-R₀)), p.2.1, p.2.2) -
          (η₁ (-R₀ + s * (p.1 - (-R₀))) : ℂ) * m₁ (p.2.1, p.2.2)) := by
    funext p
    have hc : Continuous (fun u => q (u, p.2.1, p.2.2) - (η₁ u : ℂ) * m₁ (p.2.1, p.2.2)) :=
      (hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).sub
        ((Complex.continuous_ofReal.comp hη₁_cd.continuous).mul continuous_const)
    exact intervalIntegral_eq_scale_unit hc (-R₀) p.1
  have hB2_eq : B₂ = fun p : ℝ × ℝ =>
      ((p.1 - c₁ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1,
        (m₁ (c₁ + s * (p.1 - c₁), p.2) - (η₂ (c₁ + s * (p.1 - c₁)) : ℂ) * m₂ p.2) := by
    funext p
    have hc : Continuous (fun v => m₁ (v, p.2) - (η₂ v : ℂ) * m₂ p.2) :=
      (hm1_cd.continuous.comp (continuous_id.prodMk continuous_const)).sub
        ((Complex.continuous_ofReal.comp hη₂_cd.continuous).mul continuous_const)
    exact intervalIntegral_eq_scale_unit hc c₁ p.1
  have hM2_eq : M₂ = fun θ : ℝ =>
      ((θ - 0 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, m₂ (0 + s * (θ - 0)) := by
    funext θ
    exact intervalIntegral_eq_scale_unit hm2_cd.continuous 0 θ
  have hA1_cd : ContDiff ℝ ∞ A₁ := by
    rw [hA1_eq]
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).mul ?_
    have hF : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ × ℝ) (s : ℝ) =>
        q (-R₀ + s * (p.1 - (-R₀)), p.2.1, p.2.2) -
          (η₁ (-R₀ + s * (p.1 - (-R₀))) : ℂ) * m₁ (p.2.1, p.2.2)) := by
      have haff : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => -R₀ + w.2 * (w.1.1 - (-R₀))) :=
        contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub contDiff_const))
      have h23 : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => (w.1.2.1, w.1.2.2)) :=
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
      have h1 : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => q (-R₀ + w.2 * (w.1.1 - (-R₀)), w.1.2.1, w.1.2.2)) :=
        hq_cd.comp (haff.prodMk h23)
      have h2 : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => (η₁ (-R₀ + w.2 * (w.1.1 - (-R₀))) : ℂ) * m₁ (w.1.2.1, w.1.2.2)) :=
        (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp haff)).mul (hm1_cd.comp h23)
      have heq : (Function.uncurry fun (p : ℝ × ℝ × ℝ) (s : ℝ) =>
          q (-R₀ + s * (p.1 - (-R₀)), p.2.1, p.2.2) -
            (η₁ (-R₀ + s * (p.1 - (-R₀))) : ℂ) * m₁ (p.2.1, p.2.2)) =
          fun w => q (-R₀ + w.2 * (w.1.1 - (-R₀)), w.1.2.1, w.1.2.2) -
            (η₁ (-R₀ + w.2 * (w.1.1 - (-R₀))) : ℂ) * m₁ (w.1.2.1, w.1.2.2) := by
        funext ⟨⟨x, y, θ⟩, s⟩; rfl
      rw [heq]
      exact h1.sub h2
    exact contDiff_intervalIntegral_param hF 0 1
  have hB2_cd : ContDiff ℝ ∞ B₂ := by
    rw [hB2_eq]
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).mul ?_
    have hF : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) =>
        m₁ (c₁ + s * (p.1 - c₁), p.2) - (η₂ (c₁ + s * (p.1 - c₁)) : ℂ) * m₂ p.2) := by
      have haff : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => c₁ + w.2 * (w.1.1 - c₁)) :=
        contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub contDiff_const))
      have hθ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.2) := contDiff_snd.comp contDiff_fst
      have h1 : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => m₁ (c₁ + w.2 * (w.1.1 - c₁), w.1.2)) :=
        hm1_cd.comp (haff.prodMk hθ)
      have h2 : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => (η₂ (c₁ + w.2 * (w.1.1 - c₁)) : ℂ) * m₂ w.1.2) :=
        (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp haff)).mul (hm2_cd.comp hθ)
      have heq : (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) =>
          m₁ (c₁ + s * (p.1 - c₁), p.2) - (η₂ (c₁ + s * (p.1 - c₁)) : ℂ) * m₂ p.2) =
          fun w => m₁ (c₁ + w.2 * (w.1.1 - c₁), w.1.2) - (η₂ (c₁ + w.2 * (w.1.1 - c₁)) : ℂ) * m₂ w.1.2 := by
        funext ⟨⟨y, θ⟩, s⟩; rfl
      rw [heq]
      exact h1.sub h2
    exact contDiff_intervalIntegral_param hF 0 1
  have hM2_cd : ContDiff ℝ ∞ M₂ := by
    rw [hM2_eq]
    refine (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul ?_
    have hF : ContDiff ℝ ∞ (Function.uncurry fun (θ : ℝ) (s : ℝ) => m₂ (0 + s * (θ - 0))) := by
      have haff : ContDiff ℝ ∞ (fun w : ℝ × ℝ => 0 + w.2 * (w.1 - 0)) :=
        contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
      have heq : (Function.uncurry fun (θ : ℝ) (s : ℝ) => m₂ (0 + s * (θ - 0))) =
          m₂ ∘ (fun w : ℝ × ℝ => 0 + w.2 * (w.1 - 0)) := by
        funext ⟨θ, s⟩; rfl
      rw [heq]
      exact hm2_cd.comp haff
    exact contDiff_intervalIntegral_param hF 0 1
  have hA2_cd : ContDiff ℝ ∞ A₂ :=
    (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp contDiff_fst)).mul
      (hB2_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)))
  have hA3_cd : ContDiff ℝ ∞ A₃ :=
    ((Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp contDiff_snd)))).mul
      (hM2_cd.comp (contDiff_snd.comp contDiff_snd))
  -- Real/imag projections of `A₁, A₂, A₃` match `marginalA1, marginalA2, marginalA3`!
  have hA_re_im : ∀ x y θ : ℝ,
      (A₁ (x, y, θ)).re = marginalA1 (fun u v t => (q (u, v, t)).re) η₁ R₀ x y θ ∧
      (A₁ (x, y, θ)).im = marginalA1 (fun u v t => (q (u, v, t)).im) η₁ R₀ x y θ ∧
      (A₂ (x, y, θ)).re = marginalA2 (fun u v t => (q (u, v, t)).re) η₁ η₂ R₀ c₁ c₂ x y θ ∧
      (A₂ (x, y, θ)).im = marginalA2 (fun u v t => (q (u, v, t)).im) η₁ η₂ R₀ c₁ c₂ x y θ ∧
      (A₃ (x, y, θ)).re = marginalA3 (fun u v t => (q (u, v, t)).re) η₁ η₂ R₀ c₁ c₂ x y θ ∧
      (A₃ (x, y, θ)).im = marginalA3 (fun u v t => (q (u, v, t)).im) η₁ η₂ R₀ c₁ c₂ x y θ := by
    intro x y θ
    have hpullR : ∀ (a b : ℝ) (h : ℝ → ℂ), Continuous h →
        (∫ t in a..b, h t).re = ∫ t in a..b, (h t).re := fun a b h hh =>
      (Complex.reCLM.intervalIntegral_comp_comm (hh.intervalIntegrable a b)).symm
    have hpullI : ∀ (a b : ℝ) (h : ℝ → ℂ), Continuous h →
        (∫ t in a..b, h t).im = ∫ t in a..b, (h t).im := fun a b h hh =>
      (Complex.imCLM.intervalIntegral_comp_comm (hh.intervalIntegrable a b)).symm
    have hm1R : ∀ v t, (m₁ (v, t)).re = marginalM1 (fun u v t => (q (u, v, t)).re) R₀ v t := fun v t =>
      hpullR (-R₀) R₀ _ (hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    have hm1I : ∀ v t, (m₁ (v, t)).im = marginalM1 (fun u v t => (q (u, v, t)).im) R₀ v t := fun v t =>
      hpullI (-R₀) R₀ _ (hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    have hm2R : ∀ t, (m₂ t).re = marginalM2 (fun u v t => (q (u, v, t)).re) R₀ c₁ c₂ t := fun t => by
      dsimp only [m₂]
      rw [hpullR c₁ c₂ (fun v => m₁ (v, t)) (hm1_cd.continuous.comp (continuous_id.prodMk continuous_const))]
      unfold marginalM2; exact intervalIntegral.integral_congr fun v _ => hm1R v t
    have hm2I : ∀ t, (m₂ t).im = marginalM2 (fun u v t => (q (u, v, t)).im) R₀ c₁ c₂ t := fun t => by
      dsimp only [m₂]
      rw [hpullI c₁ c₂ (fun v => m₁ (v, t)) (hm1_cd.continuous.comp (continuous_id.prodMk continuous_const))]
      unfold marginalM2; exact intervalIntegral.integral_congr fun v _ => hm1I v t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [A₁]
      rw [hpullR (-R₀) x (fun u => q (u, y, θ) - (η₁ u : ℂ) * m₁ (y, θ))
        ((hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).sub
          ((Complex.continuous_ofReal.comp hη₁_cd.continuous).mul continuous_const))]
      unfold marginalA1
      refine intervalIntegral.integral_congr fun u _ => by simp [hm1R]
    · dsimp only [A₁]
      rw [hpullI (-R₀) x (fun u => q (u, y, θ) - (η₁ u : ℂ) * m₁ (y, θ))
        ((hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).sub
          ((Complex.continuous_ofReal.comp hη₁_cd.continuous).mul continuous_const))]
      unfold marginalA1
      refine intervalIntegral.integral_congr fun u _ => by simp [hm1I]
    · dsimp only [A₂, B₂]; rw [Complex.re_ofReal_mul]
      rw [hpullR c₁ y (fun v => m₁ (v, θ) - (η₂ v : ℂ) * m₂ θ)
        ((hm1_cd.continuous.comp (continuous_id.prodMk continuous_const)).sub
          ((Complex.continuous_ofReal.comp hη₂_cd.continuous).mul continuous_const))]
      unfold marginalA2; congr 1
      refine intervalIntegral.integral_congr fun v _ => by simp [hm1R, hm2R]
    · dsimp only [A₂, B₂]; rw [Complex.im_ofReal_mul]
      rw [hpullI c₁ y (fun v => m₁ (v, θ) - (η₂ v : ℂ) * m₂ θ)
        ((hm1_cd.continuous.comp (continuous_id.prodMk continuous_const)).sub
          ((Complex.continuous_ofReal.comp hη₂_cd.continuous).mul continuous_const))]
      unfold marginalA2; congr 1
      refine intervalIntegral.integral_congr fun v _ => by simp [hm1I, hm2I]
    · dsimp only [A₃, M₂]; rw [mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc]
      rw [hpullR 0 θ _ hm2_cd.continuous]
      unfold marginalA3 marginalM2Prim; congr 1
      refine intervalIntegral.integral_congr fun ϑ _ => hm2R ϑ
    · dsimp only [A₃, M₂]; rw [mul_assoc, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← mul_assoc]
      rw [hpullI 0 θ _ hm2_cd.continuous]
      unfold marginalA3 marginalM2Prim; congr 1
      refine intervalIntegral.integral_congr fun ϑ _ => hm2I ϑ
  have hA_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
      A₁ (x, y, θ) = 0 ∧ A₂ (x, y, θ) = 0 ∧ A₃ (x, y, θ) = 0 := by
    intro x y θ h
    obtain ⟨h1R, h1I, h2R, h2I, h3R, h3I⟩ := hA_re_im x y θ
    obtain ⟨s1R, s2R, s3R⟩ := ht2_re.2.1 x y θ h
    obtain ⟨s1I, s2I, s3I⟩ := ht2_im.2.1 x y θ h
    exact ⟨Complex.ext (h1R.trans s1R) (h1I.trans s1I),
      Complex.ext (h2R.trans s2R) (h2I.trans s2I),
      Complex.ext (h3R.trans s3R) (h3I.trans s3I)⟩
  have hA_per : ∀ x y θ : ℝ,
      A₁ (x, y, θ + Real.pi) = A₁ (x, y, θ) ∧
      A₂ (x, y, θ + Real.pi) = A₂ (x, y, θ) ∧
      A₃ (x, y, θ + Real.pi) = A₃ (x, y, θ) := by
    intro x y θ
    have hm1_per : ∀ v t, m₁ (v, t + Real.pi) = m₁ (v, t) := fun v t => by
      dsimp only [m₁]; refine intervalIntegral.integral_congr fun u _ => hq_per u v t
    have hm2_per : ∀ t, m₂ (t + Real.pi) = m₂ t := fun t => by
      dsimp only [m₂]; refine intervalIntegral.integral_congr fun v _ => hm1_per v t
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [A₁]; refine intervalIntegral.integral_congr fun u _ => by rw [hq_per, hm1_per]
    · dsimp only [A₂, B₂]; congr 1; refine intervalIntegral.integral_congr fun v _ => by rw [hm1_per, hm2_per]
    · obtain ⟨_, _, _, _, h3R, h3I⟩ := hA_re_im x y (θ + Real.pi)
      obtain ⟨_, _, _, _, h3R0, h3I0⟩ := hA_re_im x y θ
      exact Complex.ext (h3R.trans ((ht2_re.2.2 x y θ).trans h3R0.symm))
        (h3I.trans ((ht2_im.2.2 x y θ).trans h3I0.symm))
  have hA_div : ∀ x y θ : ℝ,
      fderiv ℝ A₁ (x, y, θ) (1, 0, 0) + fderiv ℝ A₂ (x, y, θ) (0, 1, 0) +
        fderiv ℝ A₃ (x, y, θ) (0, 0, 1) = q (x, y, θ) := by
    intro x y θ
    have hd1 : fderiv ℝ A₁ (x, y, θ) (1, 0, 0) = deriv (fun x' => A₁ (x', y, θ)) x := by
      have h1 := (hA1_cd.differentiable (by simp) (x, y, θ)).hasFDerivAt
      have h2 : HasDerivAt (fun x' : ℝ => (x', y, θ)) (1, 0, 0) x :=
        (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x θ))
      exact (h1.comp_hasDerivAt x h2).deriv.symm
    have hd2 : fderiv ℝ A₂ (x, y, θ) (0, 1, 0) = deriv (fun y' => A₂ (x, y', θ)) y := by
      have h1 := (hA2_cd.differentiable (by simp) (x, y, θ)).hasFDerivAt
      have h2 : HasDerivAt (fun y' : ℝ => (x, y', θ)) (0, 1, 0) y :=
        (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y θ))
      exact (h1.comp_hasDerivAt y h2).deriv.symm
    have hd3 : fderiv ℝ A₃ (x, y, θ) (0, 0, 1) = deriv (fun θ' => A₃ (x, y, θ')) θ := by
      have h1 := (hA3_cd.differentiable (by simp) (x, y, θ)).hasFDerivAt
      have h2 : HasDerivAt (fun θ' : ℝ => (x, y, θ')) (0, 0, 1) θ :=
        (hasDerivAt_const θ x).prodMk ((hasDerivAt_const θ y).prodMk (hasDerivAt_id θ))
      exact (h1.comp_hasDerivAt θ h2).deriv.symm
    rw [hd1, hd2, hd3]
    have hre_d : ∀ (h : ℝ → ℂ) (t : ℝ), DifferentiableAt ℝ h t →
        (deriv h t).re = deriv (fun s => (h s).re) t := fun h t hh =>
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh.hasDerivAt).deriv.symm
    have him_d : ∀ (h : ℝ → ℂ) (t : ℝ), DifferentiableAt ℝ h t →
        (deriv h t).im = deriv (fun s => (h s).im) t := fun h t hh =>
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hh.hasDerivAt).deriv.symm
    have hdiff1 : DifferentiableAt ℝ (fun x' => A₁ (x', y, θ)) x :=
      (hA1_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable (by simp) x
    have hdiff2 : DifferentiableAt ℝ (fun y' => A₂ (x, y', θ)) y :=
      (hA2_cd.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable (by simp) y
    have hdiff3 : DifferentiableAt ℝ (fun θ' => A₃ (x, y, θ')) θ :=
      (hA3_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) θ
    apply Complex.ext
    · simp only [Complex.add_re]
      rw [hre_d _ _ hdiff1, hre_d _ _ hdiff2, hre_d _ _ hdiff3]
      have e1 : (fun x' => (A₁ (x', y, θ)).re) = fun x' => marginalA1 (fun u v t => (q (u, v, t)).re) η₁ R₀ x' y θ :=
        funext fun x' => (hA_re_im x' y θ).1
      have e2 : (fun y' => (A₂ (x, y', θ)).re) = fun y' => marginalA2 (fun u v t => (q (u, v, t)).re) η₁ η₂ R₀ c₁ c₂ x y' θ :=
        funext fun y' => (hA_re_im x y' θ).2.2.1
      have e3 : (fun θ' => (A₃ (x, y, θ')).re) = fun θ' => marginalA3 (fun u v t => (q (u, v, t)).re) η₁ η₂ R₀ c₁ c₂ x y θ' :=
        funext fun θ' => (hA_re_im x y θ').2.2.2.2.1
      rw [e1, e2, e3]; exact ht2_re.1 x y θ
    · simp only [Complex.add_im]
      rw [him_d _ _ hdiff1, him_d _ _ hdiff2, him_d _ _ hdiff3]
      have e1 : (fun x' => (A₁ (x', y, θ)).im) = fun x' => marginalA1 (fun u v t => (q (u, v, t)).im) η₁ R₀ x' y θ :=
        funext fun x' => (hA_re_im x' y θ).2.1
      have e2 : (fun y' => (A₂ (x, y', θ)).im) = fun y' => marginalA2 (fun u v t => (q (u, v, t)).im) η₁ η₂ R₀ c₁ c₂ x y' θ :=
        funext fun y' => (hA_re_im x y' θ).2.2.2.1
      have e3 : (fun θ' => (A₃ (x, y, θ')).im) = fun θ' => marginalA3 (fun u v t => (q (u, v, t)).im) η₁ η₂ R₀ c₁ c₂ x y θ' :=
        funext fun θ' => (hA_re_im x y θ').2.2.2.2.2
      rw [e1, e2, e3]; exact ht2_im.1 x y θ
  -- Define `u₁, u₂, u₃, ψp, ψm` on `ℝ × ℝ × ℝ` and lift to `GroupG`!
  let u₁ : ℝ × ℝ × ℝ → ℂ := fun p =>
    ((p.2.1 ^ 2 : ℝ) : ℂ) * A₁ p - ((p.1 * p.2.1 : ℝ) : ℂ) * A₂ p +
      (((p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 : ℝ) : ℂ) * A₃ p
  let u₂ : ℝ × ℝ × ℝ → ℂ := fun p => -((p.2.1 : ℝ) : ℂ) * A₃ p
  let u₃ : ℝ × ℝ × ℝ → ℂ := fun p =>
    (((1 / 2 : ℝ) * p.2.1 : ℝ) : ℂ) * A₂ p - ((p.1 * p.2.1 : ℝ) : ℂ) * A₃ p
  let ψp : ℝ × ℝ × ℝ → ℂ := fun p =>
    u₁ p - fderiv ℝ u₃ p (p.2.1 ^ 2 - p.1 ^ 2, -2 * p.1 * p.2.1, -p.2.1)
  let ψm : ℝ × ℝ × ℝ → ℂ := fun p => u₂ p + fderiv ℝ u₃ p (1, 0, 0)
  have hu₁_cd : ContDiff ℝ ∞ u₁ :=
    (((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 2)).mul hA1_cd).sub
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).mul hA2_cd)).add
      ((Complex.ofRealCLM.contDiff.comp (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).mul
        (contDiff_fst.comp contDiff_snd))).mul hA3_cd)
  have hu₂_cd : ContDiff ℝ ∞ u₂ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).neg.mul hA3_cd
  have hu₃_cd : ContDiff ℝ ∞ u₃ :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).mul hA2_cd).sub
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).mul hA3_cd)
  have hψp_cd : ContDiff ℝ ∞ ψp := by
    have hvec : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.2.1 ^ 2 - q.1 ^ 2, -2 * q.1 * q.2.1, -q.2.1)) :=
      (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_fst.pow 2)).prodMk
        (((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_fst.comp contDiff_snd).neg)
    exact hu₁_cd.sub ((hu₃_cd.fderiv_right (by simp)).clm_apply hvec)
  have hψm_cd : ContDiff ℝ ∞ ψm :=
    hu₂_cd.add ((ContinuousLinearMap.apply ℝ ℂ (1, 0, 0)).contDiff.comp (hu₃_cd.fderiv_right (by simp)))
  -- Support of `ψp, ψm` inside `[-R₀, R₀] × [c₁, c₂]` (and vanishing on boundary by continuity of `fderiv`!)
  have hu_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
      u₁ (x, y, θ) = 0 ∧ u₂ (x, y, θ) = 0 ∧ u₃ (x, y, θ) = 0 := by
    intro x y θ h
    obtain ⟨h1, h2, h3⟩ := hA_supp x y θ h
    simp [u₁, u₂, u₃, h1, h2, h3]
  have hfd_u3_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) → fderiv ℝ u₃ (x, y, θ) = 0 := by
    intro x y θ h
    have hzero_open : ∀ x' y' θ' : ℝ, (x' < -R₀ ∨ R₀ < x' ∨ y' < c₁ ∨ c₂ < y') →
        fderiv ℝ u₃ (x', y', θ') = 0 := by
      intro x' y' θ' ho
      have hev : u₃ =ᶠ[nhds (x', y', θ')] fun _ => (0 : ℂ) := by
        rcases ho with h1 | h1 | h1 | h1
        · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with p hp
          exact (hu_supp p.1 p.2.1 p.2.2 (Or.inl hp.le)).2.2
        · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with p hp
          exact (hu_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inl hp.le))).2.2
        · filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds h1] with p hp
          exact (hu_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl hp.le)))).2.2
        · filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds h1] with p hp
          exact (hu_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inr hp.le)))).2.2
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hcont : Continuous (fderiv ℝ u₃) := hu₃_cd.continuous_fderiv (by simp)
    -- Approach `(x, y, θ)` from the open exterior!
    have hseq : ∃ s : ℕ → ℝ × ℝ × ℝ, Filter.Tendsto s Filter.atTop (nhds (x, y, θ)) ∧
        ∀ n, fderiv ℝ u₃ (s n) = 0 := by
      rcases h with h1 | h1 | h1 | h1
      · refine ⟨fun n => (x - 1 / ((n : ℝ) + 1), y, θ), ?_, fun n => hzero_open _ _ _ (Or.inl (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h0; exact h0.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
      · refine ⟨fun n => (x + 1 / ((n : ℝ) + 1), y, θ), ?_, fun n => hzero_open _ _ _ (Or.inr (Or.inl (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0; exact h0.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
      · refine ⟨fun n => (x, y - 1 / ((n : ℝ) + 1), θ), ?_, fun n => hzero_open _ _ _ (Or.inr (Or.inr (Or.inl (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => y - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (y - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h0; exact tendsto_const_nhds.prodMk_nhds (h0.prodMk_nhds tendsto_const_nhds)
      · refine ⟨fun n => (x, y + 1 / ((n : ℝ) + 1), θ), ?_, fun n => hzero_open _ _ _ (Or.inr (Or.inr (Or.inr (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => y + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (y + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0; exact tendsto_const_nhds.prodMk_nhds (h0.prodMk_nhds tendsto_const_nhds)
    obtain ⟨s, hs_lim, hs_zero⟩ := hseq
    have hlim1 : Filter.Tendsto (fun n => fderiv ℝ u₃ (s n)) Filter.atTop (nhds (fderiv ℝ u₃ (x, y, θ))) :=
      (hcont.tendsto (x, y, θ)).comp hs_lim
    have hlim2 : Filter.Tendsto (fun n => fderiv ℝ u₃ (s n)) Filter.atTop (nhds 0) := by
      simp_rw [hs_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  have hψ_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
      ψp (x, y, θ) = 0 ∧ ψm (x, y, θ) = 0 := by
    intro x y θ h
    obtain ⟨h1, h2, _⟩ := hu_supp x y θ h
    have h3 := hfd_u3_supp x y θ h
    simp [ψp, ψm, h1, h2, h3]
  have hψ_per : (∀ x y θ : ℝ, ψp (x, y, θ + Real.pi) = ψp (x, y, θ)) ∧
      (∀ x y θ : ℝ, ψm (x, y, θ + Real.pi) = ψm (x, y, θ)) := by
    have hu_per : ∀ x y θ : ℝ,
        u₁ (x, y, θ + Real.pi) = u₁ (x, y, θ) ∧
        u₂ (x, y, θ + Real.pi) = u₂ (x, y, θ) ∧
        u₃ (x, y, θ + Real.pi) = u₃ (x, y, θ) := fun x y θ => by
      obtain ⟨p1, p2, p3⟩ := hA_per x y θ; simp [u₁, u₂, u₃, p1, p2, p3]
    have hfd_per : ∀ x y θ : ℝ, fderiv ℝ u₃ (x, y, θ + Real.pi) = fderiv ℝ u₃ (x, y, θ) := fun x y θ => by
      have hshift : u₃ = fun p => u₃ (p + (0, 0, Real.pi)) := funext fun ⟨qx, qy, qθ⟩ => by
        simpa [Prod.mk_add_mk] using (hu_per qx qy qθ).2.2.symm
      conv_rhs => rw [hshift]
      rw [fderiv_comp_add_right]
      congr 1; ext <;> simp
    exact ⟨fun x y θ => by dsimp only [ψp]; rw [(hu_per x y θ).1, hfd_per],
      fun x y θ => by dsimp only [ψm]; rw [(hu_per x y θ).2.1, hfd_per]⟩
  -- Lift `ψp, ψm` to `GroupG` and define `Q`!
  let Ψp : GroupG → ℂ := ofIwasawa ψp hψ_per.1
  let Ψm : GroupG → ℂ := ofIwasawa ψm hψ_per.2
  let Q : GroupG → ℂ := fun g => derivRightL .E Ψp g - derivRightL .E (fun h => Ψm (weylG * h)) g
  have hΨp_pb : iwasawaPullbackG Ψp = ψp := by
    funext ⟨x, y, θ⟩
    rw [iwasawaPullbackG_ofIwasawa]
    by_cases hy : 0 < y
    · simp [hy]
    · simp only [hy, ↓reduceDIte]
      exact ((hψ_supp x y θ (Or.inr (Or.inr (Or.inl (by linarith))))).1).symm
  have hΨm_pb : iwasawaPullbackG Ψm = ψm := by
    funext ⟨x, y, θ⟩
    rw [iwasawaPullbackG_ofIwasawa]
    by_cases hy : 0 < y
    · simp [hy]
    · simp only [hy, ↓reduceDIte]
      exact ((hψ_supp x y θ (Or.inr (Or.inr (Or.inl (by linarith))))).2).symm
  -- Check `f g = L_E Ψp g + L_{E_-} Ψm g`!
  have hf_eq_sum : ∀ g : GroupG, f g = derivRightL .E Ψp g + derivRightL .EMinus Ψm g := by
    intro g₀
    set x := (gToH g₀).re
    set y := (gToH g₀).im
    set θ := Quotient.out (gToTheta g₀)
    have hy : 0 < y := (gToH g₀).im_pos
    rw [← ofIwasawa_iwasawaPullbackG f g₀, ← ofIwasawa_iwasawaPullbackG (derivRightL .E Ψp) g₀,
      ← ofIwasawa_iwasawaPullbackG (derivRightL .EMinus Ψm) g₀]
    change g (x, y, θ) = _
    rw [iwasawaPullbackG_derivRightL_E Ψp hy,
      iwasawaPullbackG_derivRightL_EMinus Ψm (by rw [hΨm_pb]; exact hψm_cd.contDiffOn) hy,
      hΨp_pb, hΨm_pb]
    have hE_eq : deriv (fun s : ℝ => ψp (x + s, y, θ)) 0 = fderiv ℝ ψp (x, y, θ) (1, 0, 0) := by
      have h1 : HasFDerivAt ψp (fderiv ℝ ψp (x, y, θ)) (x + (0 : ℝ), y, θ) := by
        simpa using (hψp_cd.differentiable (by simp) (x, y, θ)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (x + s, y, θ)) (1, 0, 0) (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).const_add x).prodMk ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_const (0 : ℝ) θ))
      exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv
    rw [hE_eq]
    have hdiv := divergence_to_unipotent_identity A₁ A₂ A₃ hA1_cd hA2_cd hA3_cd (x, y, θ)
    dsimp only at hdiv
    rw [hdiv, hA_div x y θ]
    by_cases hy1 : c₁ ≤ y
    · rw [hq_eq x y θ hy1]
      rw [← mul_assoc]
      have hcan : ((y ^ 2 : ℝ) : ℂ) * ((y ^ (-2 : ℤ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, zpow_neg, zpow_two, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hy.ne'), Complex.ofReal_one]
      rw [hcan, one_mul]
    · dsimp only [g]
      rw [hf_supp x y θ (Or.inr (Or.inr (Or.inl (le_of_not_ge hy1)))),
        hq_supp x y θ (Or.inr (Or.inr (Or.inl (le_of_not_ge hy1)))), mul_zero]
  -- Support of `Ψm ∘ (weylG * ·)` inside `(-R_K, R_K) × (c_K, C_K)`
  let ψmW : ℝ × ℝ × ℝ → ℂ := iwasawaPullbackG (fun h => Ψm (weylG * h))
  have hψmW_supp : ∀ x y θ : ℝ, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) → ψmW (x, y, θ) = 0 := by
    intro x y θ h
    dsimp only [ψmW]
    by_cases hy : 0 < y
    · rw [iwasawaPullbackG_weylG Ψm hy, hΨm_pb]
      apply (hψ_supp _ _ _ _).2
      by_contra hnot; push Not at hnot
      have hwb := hweyl_box x y hy ⟨abs_lt.mpr ⟨hnot.1, hnot.2.1⟩, hnot.2.2.1, hnot.2.2.2⟩
      have hax := abs_lt.mp hwb.1
      rcases h with h1 | h1 | h1 | h1 <;> linarith [hax.1, hax.2, hwb.2.1, hwb.2.2]
    · simp [iwasawaPullbackG, hy]
  have hψmW_cd : ContDiff ℝ ∞ ψmW := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hy : c_K / 2 < p₀.2.1
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | c_K / 2 < p.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have hev : ψmW =ᶠ[nhds p₀] fun p => ψm (weylIwasawa p) := by
        filter_upwards [hopen.mem_nhds hy] with p hp
        dsimp only [ψmW]
        rw [iwasawaPullbackG_weylG Ψm (lt_trans (half_pos hc_K) hp), hΨm_pb]
      have hopen0 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      exact (hψm_cd.contDiffAt.comp p₀ (hweyl_cdOn.contDiffAt (hopen0.mem_nhds (lt_trans (half_pos hc_K) hy)))).congr_of_eventuallyEq hev
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < c_K} :=
        isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
      have hev : ψmW =ᶠ[nhds p₀] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds (by linarith : p₀.2.1 < c_K)] with p hp
        exact hψmW_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl hp.le)))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Exact Iwasawa pullback formula for `Q`: `iwasawaPullbackG Q p = fderiv ℝ (ψp - ψmW) p (1, 0, 0)`!
  have hQ_pb : iwasawaPullbackG Q = fun p => fderiv ℝ (fun q => ψp q - ψmW q) p (1, 0, 0) := by
    funext ⟨x, y, θ⟩
    by_cases hy : 0 < y
    · have h1 : iwasawaPullbackG Q (x, y, θ) =
          iwasawaPullbackG (derivRightL .E Ψp) (x, y, θ) -
          iwasawaPullbackG (derivRightL .E (fun h => Ψm (weylG * h))) (x, y, θ) := by
        simp [iwasawaPullbackG, Q, hy]
      rw [h1, iwasawaPullbackG_derivRightL_E Ψp hy,
        iwasawaPullbackG_derivRightL_E (fun h => Ψm (weylG * h)) hy, hΨp_pb]
      have hd1 : deriv (fun s : ℝ => ψp (x + s, y, θ)) 0 = fderiv ℝ ψp (x, y, θ) (1, 0, 0) := by
        have h1' : HasFDerivAt ψp (fderiv ℝ ψp (x, y, θ)) (x + (0 : ℝ), y, θ) := by
          simpa using (hψp_cd.differentiable (by simp) (x, y, θ)).hasFDerivAt
        have h2' : HasDerivAt (fun s : ℝ => (x + s, y, θ)) (1, 0, 0) (0 : ℝ) :=
          ((hasDerivAt_id (0 : ℝ)).const_add x).prodMk ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_const (0 : ℝ) θ))
        exact (h1'.comp_hasDerivAt (0 : ℝ) h2').deriv
      have hd2 : deriv (fun s : ℝ => ψmW (x + s, y, θ)) 0 = fderiv ℝ ψmW (x, y, θ) (1, 0, 0) := by
        have h1' : HasFDerivAt ψmW (fderiv ℝ ψmW (x, y, θ)) (x + (0 : ℝ), y, θ) := by
          simpa using (hψmW_cd.differentiable (by simp) (x, y, θ)).hasFDerivAt
        have h2' : HasDerivAt (fun s : ℝ => (x + s, y, θ)) (1, 0, 0) (0 : ℝ) :=
          ((hasDerivAt_id (0 : ℝ)).const_add x).prodMk ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_const (0 : ℝ) θ))
        exact (h1'.comp_hasDerivAt (0 : ℝ) h2').deriv
      change deriv (fun s : ℝ => ψp (x + s, y, θ)) 0 - deriv (fun s : ℝ => ψmW (x + s, y, θ)) 0 = _
      rw [hd1, hd2, fderiv_fun_sub (hψp_cd.differentiable (by simp) _) (hψmW_cd.differentiable (by simp) _)]
      simp
    · simp only [iwasawaPullbackG, hy, ↓reduceDIte]
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < c_K} :=
        isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
      have hev : (fun q => ψp q - ψmW q) =ᶠ[nhds (x, y, θ)] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds (by linarith : y < c_K)] with p hp
        rw [(hψ_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl (by linarith))))).1,
          hψmW_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl hp.le))), sub_zero]
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hQ_cd : ContDiff ℝ ∞ (iwasawaPullbackG Q) := by
    rw [hQ_pb]
    exact (ContinuousLinearMap.apply ℝ ℂ (1, 0, 0)).contDiff.comp ((hψp_cd.sub hψmW_cd).fderiv_right (by simp) : ContDiff ℝ ∞ _)
  have hQ_supp : ∀ x y θ : ℝ, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) → iwasawaPullbackG Q (x, y, θ) = 0 := by
    intro x y θ h
    rw [hQ_pb]
    have hdiff_zero : ∀ x' y' θ' : ℝ, (x' < -R_K ∨ R_K < x' ∨ y' < c_K ∨ C_K < y') →
        fderiv ℝ (fun q => ψp q - ψmW q) (x', y', θ') = 0 := by
      intro x' y' θ' ho
      have hev : (fun q => ψp q - ψmW q) =ᶠ[nhds (x', y', θ')] fun _ => (0 : ℂ) := by
        rcases ho with h1 | h1 | h1 | h1
        · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with p hp
          rw [(hψ_supp p.1 p.2.1 p.2.2 (Or.inl (by linarith))).1, hψmW_supp p.1 p.2.1 p.2.2 (Or.inl hp.le), sub_zero]
        · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with p hp
          rw [(hψ_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inl (by linarith)))).1, hψmW_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inl hp.le)), sub_zero]
        · filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds h1] with p hp
          have hp' : p.2.1 < c_K := hp
          rw [(hψ_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl (by linarith))))).1, hψmW_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl hp'.le))), sub_zero]
        · filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds h1] with p hp
          have hp' : C_K < p.2.1 := hp
          rw [(hψ_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inr (by linarith))))).1, hψmW_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inr hp'.le))), sub_zero]
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hcont : Continuous (fderiv ℝ (fun q => ψp q - ψmW q)) := (hψp_cd.sub hψmW_cd).continuous_fderiv (by simp)
    have hseq : ∃ s : ℕ → ℝ × ℝ × ℝ, Filter.Tendsto s Filter.atTop (nhds (x, y, θ)) ∧
        ∀ n, fderiv ℝ (fun q => ψp q - ψmW q) (s n) = 0 := by
      rcases h with h1 | h1 | h1 | h1
      · refine ⟨fun n => (x - 1 / ((n : ℝ) + 1), y, θ), ?_, fun n => hdiff_zero _ _ _ (Or.inl (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h0; exact h0.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
      · refine ⟨fun n => (x + 1 / ((n : ℝ) + 1), y, θ), ?_, fun n => hdiff_zero _ _ _ (Or.inr (Or.inl (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (x + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0; exact h0.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
      · refine ⟨fun n => (x, y - 1 / ((n : ℝ) + 1), θ), ?_, fun n => hdiff_zero _ _ _ (Or.inr (Or.inr (Or.inl (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => y - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (y - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h0; exact tendsto_const_nhds.prodMk_nhds (h0.prodMk_nhds tendsto_const_nhds)
      · refine ⟨fun n => (x, y + 1 / ((n : ℝ) + 1), θ), ?_, fun n => hdiff_zero _ _ _ (Or.inr (Or.inr (Or.inr (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))))⟩
        have h0 : Filter.Tendsto (fun n : ℕ => y + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (y + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0; exact tendsto_const_nhds.prodMk_nhds (h0.prodMk_nhds tendsto_const_nhds)
    obtain ⟨s, hs_lim, hs_zero⟩ := hseq
    have hfd0 : fderiv ℝ (fun q => ψp q - ψmW q) (x, y, θ) = 0 :=
      tendsto_nhds_unique ((hcont.tendsto _).comp hs_lim) (by
        have hfn : ((fderiv ℝ fun q => ψp q - ψmW q) ∘ s) = fun _ => 0 := funext hs_zero
        rw [hfn]; exact tendsto_const_nhds)
    dsimp only; rw [hfd0]; rfl
  -- Exact Poincaré sum preservation via Weyl reindexing `γ ↦ weylGamma * γ`!
  have hQ_poincare : ∀ g₀ : GroupG,
      (∑' γ : LatticeGamma, Q (gammaToG γ * g₀)) = ∑' γ : LatticeGamma, f (gammaToG γ * g₀) := by
    intro g₀
    have hfin1 := finite_gamma_in_box R₀ c₁ c₂ hR₀ hc₁ g₀
    have hfinK := finite_gamma_in_box R_K c_K C_K hR_K hc_K g₀
    have hsumm_p : Summable (fun γ : LatticeGamma => derivRightL .E Ψp (gammaToG γ * g₀)) := by
      refine summable_of_ne_finset_zero (s := hfin1.toFinset) fun γ hγ => ?_
      rw [← ofIwasawa_iwasawaPullbackG (derivRightL .E Ψp), iwasawaPullbackG_derivRightL_E Ψp (gToH _).im_pos, hΨp_pb]
      have hnot : ¬(|(gToH (gammaToG γ * g₀)).re| ≤ R₀ ∧ c₁ ≤ (gToH (gammaToG γ * g₀)).im ∧
          (gToH (gammaToG γ * g₀)).im ≤ c₂) := fun hm => hγ (hfin1.mem_toFinset.mpr hm)
      have hev : (fun s => ψp ((gToH (gammaToG γ * g₀)).re + s, (gToH (gammaToG γ * g₀)).im,
          Quotient.out (gToTheta (gammaToG γ * g₀)))) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℂ) := by
        have ho : (gToH (gammaToG γ * g₀)).re < -R₀ ∨ R₀ < (gToH (gammaToG γ * g₀)).re ∨
            (gToH (gammaToG γ * g₀)).im < c₁ ∨ c₂ < (gToH (gammaToG γ * g₀)).im := by
          by_contra hall; push Not at hall
          exact hnot ⟨abs_le.mpr ⟨hall.1, hall.2.1⟩, hall.2.2.1, hall.2.2.2⟩
        rcases ho with h1 | h1 | h1 | h1
        · filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds (by simpa using h1)] with s hs
          exact (hψ_supp _ _ _ (Or.inl hs.le)).1
        · filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using h1)] with s hs
          exact (hψ_supp _ _ _ (Or.inr (Or.inl hs.le))).1
        · exact Filter.Eventually.of_forall fun s => (hψ_supp _ _ _ (Or.inr (Or.inr (Or.inl h1.le)))).1
        · exact Filter.Eventually.of_forall fun s => (hψ_supp _ _ _ (Or.inr (Or.inr (Or.inr h1.le)))).1
      rw [hev.deriv_eq, deriv_const]
    have hsumm_mW : Summable (fun γ : LatticeGamma =>
        derivRightL .E (fun h => Ψm (weylG * h)) (gammaToG γ * g₀)) := by
      refine summable_of_ne_finset_zero (s := hfinK.toFinset) fun γ hγ => ?_
      rw [← ofIwasawa_iwasawaPullbackG (derivRightL .E (fun h => Ψm (weylG * h))),
        iwasawaPullbackG_derivRightL_E _ (gToH _).im_pos]
      have hnot : ¬(|(gToH (gammaToG γ * g₀)).re| ≤ R_K ∧ c_K ≤ (gToH (gammaToG γ * g₀)).im ∧
          (gToH (gammaToG γ * g₀)).im ≤ C_K) := fun hm => hγ (hfinK.mem_toFinset.mpr hm)
      have ho : (gToH (gammaToG γ * g₀)).re < -R_K ∨ R_K < (gToH (gammaToG γ * g₀)).re ∨
          (gToH (gammaToG γ * g₀)).im < c_K ∨ C_K < (gToH (gammaToG γ * g₀)).im := by
        by_contra hall; push Not at hall
        exact hnot ⟨abs_le.mpr ⟨hall.1, hall.2.1⟩, hall.2.2.1, hall.2.2.2⟩
      have hev : (fun s => ψmW ((gToH (gammaToG γ * g₀)).re + s, (gToH (gammaToG γ * g₀)).im,
          Quotient.out (gToTheta (gammaToG γ * g₀)))) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℂ) := by
        rcases ho with h1 | h1 | h1 | h1
        · filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds (by simpa using h1)] with s hs
          exact hψmW_supp _ _ _ (Or.inl hs.le)
        · filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using h1)] with s hs
          exact hψmW_supp _ _ _ (Or.inr (Or.inl hs.le))
        · exact Filter.Eventually.of_forall fun s => hψmW_supp _ _ _ (Or.inr (Or.inr (Or.inl h1.le)))
        · exact Filter.Eventually.of_forall fun s => hψmW_supp _ _ _ (Or.inr (Or.inr (Or.inr h1.le)))
      exact hev.deriv_eq.trans (deriv_const _ _)
    have hsumm_m : Summable (fun γ : LatticeGamma => derivRightL .EMinus Ψm (gammaToG γ * g₀)) := by
      let e : LatticeGamma ≃ LatticeGamma := Equiv.mulLeft weylGamma
      rw [← e.summable_iff]
      have heq : ((fun γ : LatticeGamma => derivRightL .EMinus Ψm (gammaToG γ * g₀)) ∘ e) =
          fun γ => -(derivRightL .E (fun h => Ψm (weylG * h)) (gammaToG γ * g₀)) := by
        funext γ
        change derivRightL .EMinus Ψm (gammaToG (weylGamma * γ) * g₀) = _
        rw [map_mul, mul_assoc]; exact derivRightL_EMinus_weylG Ψm (gammaToG γ * g₀)
      rw [heq]; exact hsumm_mW.neg
    have hreindex : (∑' γ : LatticeGamma, derivRightL .EMinus Ψm (gammaToG γ * g₀)) =
        -(∑' γ : LatticeGamma, derivRightL .E (fun h => Ψm (weylG * h)) (gammaToG γ * g₀)) := by
      let e : LatticeGamma ≃ LatticeGamma := Equiv.mulLeft weylGamma
      rw [← e.tsum_eq (fun γ => derivRightL .EMinus Ψm (gammaToG γ * g₀)), ← tsum_neg]
      congr 1; funext γ
      change derivRightL .EMinus Ψm (gammaToG (weylGamma * γ) * g₀) = _
      rw [map_mul, mul_assoc]; exact derivRightL_EMinus_weylG Ψm (gammaToG γ * g₀)
    have hLHS : (∑' γ : LatticeGamma, Q (gammaToG γ * g₀)) =
        (∑' γ : LatticeGamma, derivRightL .E Ψp (gammaToG γ * g₀)) -
        (∑' γ : LatticeGamma, derivRightL .E (fun h => Ψm (weylG * h)) (gammaToG γ * g₀)) :=
      hsumm_p.tsum_sub hsumm_mW
    have hRHS : (∑' γ : LatticeGamma, f (gammaToG γ * g₀)) =
        (∑' γ : LatticeGamma, derivRightL .E Ψp (gammaToG γ * g₀)) +
        (∑' γ : LatticeGamma, derivRightL .EMinus Ψm (gammaToG γ * g₀)) := by
      simp_rw [hf_eq_sum]; exact hsumm_p.tsum_add hsumm_m
    rw [hLHS, hRHS, hreindex, sub_eq_add_neg]
  -- Zero horizontal integral via FTC!
  have hQ_zero_int : ∀ y θ : ℝ, 0 < y → ∫ x in (-R_K)..R_K, iwasawaPullbackG Q (x, y, θ) = 0 := by
    intro y θ _
    let Φ : ℝ → ℂ := fun x => ψp (x, y, θ) - ψmW (x, y, θ)
    have hΦ_deriv : ∀ x ∈ Set.uIcc (-R_K) R_K, HasDerivAt Φ (iwasawaPullbackG Q (x, y, θ)) x := by
      intro x _
      rw [hQ_pb]
      have h1 := ((hψp_cd.sub hψmW_cd).differentiable (by simp) (x, y, θ)).hasFDerivAt
      have h2 : HasDerivAt (fun x' : ℝ => (x', y, θ)) (1, 0, 0) x :=
        (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x θ))
      exact h1.comp_hasDerivAt x h2
    have hΦ_cont : ContinuousOn (fun x => iwasawaPullbackG Q (x, y, θ)) (Set.uIcc (-R_K) R_K) :=
      (hQ_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hΦ_cont.intervalIntegrable]
    have hL : Φ (-R_K) = 0 := by
      dsimp only [Φ]; rw [(hψ_supp (-R_K) y θ (Or.inl (by linarith))).1, hψmW_supp (-R_K) y θ (Or.inl le_rfl), sub_zero]
    have hR : Φ R_K = 0 := by
      dsimp only [Φ]; rw [(hψ_supp R_K y θ (Or.inr (Or.inl (by linarith)))).1, hψmW_supp R_K y θ (Or.inr (Or.inl le_rfl)), sub_zero]
    rw [hR, hL, sub_self]
  -- `θ`-independence preservation (needed for Lemma 7.2 base decomposition `F_base = P_+ + P_- ∘ w`!)
  have hθ_indep : (∀ x y θ₁ θ₂ : ℝ, iwasawaPullbackG f (x, y, θ₁) = iwasawaPullbackG f (x, y, θ₂)) →
      (∀ x y θ₁ θ₂ : ℝ, iwasawaPullbackG Ψp (x, y, θ₁) = iwasawaPullbackG Ψp (x, y, θ₂)) ∧
      (∀ x y θ₁ θ₂ : ℝ, iwasawaPullbackG Ψm (x, y, θ₁) = iwasawaPullbackG Ψm (x, y, θ₂)) := by
    intro hind
    have hq_ind : ∀ x y θ₁ θ₂, q (x, y, θ₁) = q (x, y, θ₂) := fun x y θ₁ θ₂ => by
      dsimp only [q, g]; rw [hind x y θ₁ θ₂]
    have hm1_ind : ∀ y θ₁ θ₂, m₁ (y, θ₁) = m₁ (y, θ₂) := fun y θ₁ θ₂ => by
      dsimp only [m₁]; exact intervalIntegral.integral_congr fun u _ => hq_ind u y θ₁ θ₂
    have hm2_ind : ∀ θ₁ θ₂, m₂ θ₁ = m₂ θ₂ := fun θ₁ θ₂ => by
      dsimp only [m₂]; exact intervalIntegral.integral_congr fun v _ => hm1_ind v θ₁ θ₂
    have hm2_zero : ∀ θ, m₂ θ = 0 := fun θ => by
      have hconst : ∫ ϑ in (0 : ℝ)..Real.pi, m₂ ϑ = ((Real.pi : ℝ) : ℂ) * m₂ θ := by
        have heq : (∫ ϑ in (0 : ℝ)..Real.pi, m₂ ϑ) = ∫ _ϑ in (0 : ℝ)..Real.pi, m₂ θ :=
          intervalIntegral.integral_congr fun ϑ _ => hm2_ind ϑ θ
        rw [heq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have h0 : ∫ ϑ in (0 : ℝ)..Real.pi, m₂ ϑ = 0 := by
        apply Complex.ext
        · have hpull : (∫ ϑ in (0 : ℝ)..Real.pi, m₂ ϑ).re = ∫ ϑ in (0 : ℝ)..Real.pi, (m₂ ϑ).re :=
            (Complex.reCLM.intervalIntegral_comp_comm (hm2_cd.continuous.intervalIntegrable 0 Real.pi)).symm
          rw [hpull, Complex.zero_re]
          refine Eq.trans ?_ hq_re_int
          refine intervalIntegral.integral_congr fun ϑ _ => ?_
          have hpull2 : (m₂ ϑ).re = ∫ v in c₁..c₂, (m₁ (v, ϑ)).re :=
            (Complex.reCLM.intervalIntegral_comp_comm
              ((hm1_cd.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c₁ c₂)).symm
          rw [hpull2]; unfold marginalM2 marginalM1
          refine intervalIntegral.integral_congr fun v _ =>
            (Complex.reCLM.intervalIntegral_comp_comm
              ((hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable (-R₀) R₀)).symm
        · have hpull : (∫ ϑ in (0 : ℝ)..Real.pi, m₂ ϑ).im = ∫ ϑ in (0 : ℝ)..Real.pi, (m₂ ϑ).im :=
            (Complex.imCLM.intervalIntegral_comp_comm (hm2_cd.continuous.intervalIntegrable 0 Real.pi)).symm
          rw [hpull, Complex.zero_im]
          refine Eq.trans ?_ hq_im_int
          refine intervalIntegral.integral_congr fun ϑ _ => ?_
          have hpull2 : (m₂ ϑ).im = ∫ v in c₁..c₂, (m₁ (v, ϑ)).im :=
            (Complex.imCLM.intervalIntegral_comp_comm
              ((hm1_cd.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable c₁ c₂)).symm
          rw [hpull2]; unfold marginalM2 marginalM1
          refine intervalIntegral.integral_congr fun v _ =>
            (Complex.imCLM.intervalIntegral_comp_comm
              ((hq_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable (-R₀) R₀)).symm
      rw [hconst] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast Real.pi_ne_zero)
    have hA1_ind : ∀ x y θ₁ θ₂, A₁ (x, y, θ₁) = A₁ (x, y, θ₂) := fun x y θ₁ θ₂ => by
      dsimp only [A₁]; exact intervalIntegral.integral_congr fun u _ => by rw [hq_ind u y θ₁ θ₂, hm1_ind y θ₁ θ₂]
    have hA2_ind : ∀ x y θ₁ θ₂, A₂ (x, y, θ₁) = A₂ (x, y, θ₂) := fun x y θ₁ θ₂ => by
      dsimp only [A₂, B₂]; congr 1
      exact intervalIntegral.integral_congr fun v _ => by rw [hm1_ind v θ₁ θ₂, hm2_zero, hm2_zero]
    have hA3_zero : ∀ p, A₃ p = 0 := fun p => by
      dsimp only [A₃, M₂]; simp [hm2_zero]
    have hu_ind : ∀ x y θ₁ θ₂,
        u₁ (x, y, θ₁) = u₁ (x, y, θ₂) ∧ u₂ (x, y, θ₁) = u₂ (x, y, θ₂) ∧ u₃ (x, y, θ₁) = u₃ (x, y, θ₂) :=
      fun x y θ₁ θ₂ => by simp [u₁, u₂, u₃, hA1_ind x y θ₁ θ₂, hA2_ind x y θ₁ θ₂, hA3_zero]
    have hfd_ind : ∀ x y θ₁ θ₂, fderiv ℝ u₃ (x, y, θ₁) = fderiv ℝ u₃ (x, y, θ₂) := fun x y θ₁ θ₂ => by
      have hshift : u₃ = fun p => u₃ (p + (0, 0, θ₂ - θ₁)) := funext fun ⟨qx, qy, qθ⟩ => by
        simpa [Prod.mk_add_mk] using (hu_ind qx qy qθ (qθ + (θ₂ - θ₁))).2.2
      conv_lhs => rw [hshift]
      rw [fderiv_comp_add_right]
      congr 1; ext <;> simp
    rw [hΨp_pb, hΨm_pb]
    exact ⟨fun x y θ₁ θ₂ => by dsimp only [ψp]; rw [(hu_ind x y θ₁ θ₂).1, hfd_ind x y θ₁ θ₂],
      fun x y θ₁ θ₂ => by dsimp only [ψm]; rw [(hu_ind x y θ₁ θ₂).2.1, hfd_ind x y θ₁ θ₂]⟩
  -- `C^4` derivative bound `‖iteratedFDeriv ℝ k (iwasawaPullbackG Q) p‖ ≤ C_col * M`!
  -- Because `q, A₁, A₂, A₃, u₁, u₂, u₃, ψp, ψm, ψmW` are all `π`-periodic in `θ` and supported in `B_K`,
  -- we prove uniform bounds for `k ≤ 6` on `B_K` and extend to all `p` by periodicity + support!
  have hK_le : C_y2 ≤ K_M ∧ C_η1 ≤ K_M ∧ C_η2 ≤ K_M ∧ C_poly1 ≤ K_M ∧ C_poly2 ≤ K_M ∧
      C_poly3 ≤ K_M ∧ C_poly4 ≤ K_M ∧ C_poly5 ≤ K_M ∧ C_vEM ≤ K_M ∧ C_weyl ≤ K_M ∧
      R_K ≤ K_M ∧ C_K ≤ K_M ∧ Real.pi ≤ K_M := by
    refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [K_M] <;>
      first | exact le_max_left _ _ | exact le_trans (le_max_left _ _) (le_max_right _ _)
            | exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            | omega
            | (repeat (first | exact le_max_left _ _ | refine le_trans ?_ (le_max_right _ _)))
  -- Helper: Leibniz product bound for `j ≤ 6` (`∑_{i ≤ j} C(j, i) ≤ 2^6 = 64`)
  have hmul_le6 : ∀ (φ₁ φ₂ : ℝ × ℝ × ℝ → ℂ) (B₁ B₂ : ℝ), 0 ≤ B₁ → 0 ≤ B₂ →
      ContDiff ℝ ∞ φ₁ → ContDiff ℝ ∞ φ₂ →
      ∀ (p : ℝ × ℝ × ℝ) (j : ℕ), j ≤ 6 →
        (∀ i ≤ j, ‖iteratedFDeriv ℝ i φ₁ p‖ ≤ B₁) →
        (∀ i ≤ j, ‖iteratedFDeriv ℝ i φ₂ p‖ ≤ B₂) →
        ‖iteratedFDeriv ℝ j (fun r => φ₁ r * φ₂ r) p‖ ≤ 64 * B₁ * B₂ := by
    intro φ₁ φ₂ B₁ B₂ hB1 hB2 h1 h2 p j hj hb1 hb2
    have hle := norm_iteratedFDeriv_mul_le h1 h2 p (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ₁ p‖ * ‖iteratedFDeriv ℝ (j - i) φ₂ p‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B₁ * B₂ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hb1 i hi_le) (Nat.cast_nonneg _))
            (hb2 (j - i) (Nat.sub_le j i)) (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B₁ * B₂) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 : ℝ) ^ j * (B₁ * B₂) := by
          have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [this]
      _ ≤ 64 * B₁ * B₂ := by
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) hj
          have h64 : (2 : ℝ) ^ (6 : ℕ) = 64 := by norm_num
          rw [h64] at hpow
          rw [mul_assoc 64]; exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hB1 hB2)
  -- Helper: `π`-periodic & box-supported function bound extends from `B_K` to ALL of `ℝ × ℝ × ℝ`!
  have hextend_BK : ∀ (φ : ℝ × ℝ × ℝ → ℂ) (B : ℝ), 0 ≤ B →
      ContDiff ℝ ∞ φ →
      (∀ x y θ, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) → φ (x, y, θ) = 0) →
      (∀ x y θ, φ (x, y, θ + Real.pi) = φ (x, y, θ)) →
      ∀ (k : ℕ), (∀ p ∈ B_K, ‖iteratedFDeriv ℝ k φ p‖ ≤ B) →
      ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ k φ p‖ ≤ B := by
    intro φ B hB hφ hsupp hper k hBK ⟨x, y, θ⟩
    by_cases hbox : -R_K ≤ x ∧ x ≤ R_K ∧ c_K ≤ y ∧ y ≤ C_K
    · set m : ℤ := ⌊θ / Real.pi⌋
      set θ' : ℝ := θ - (m : ℝ) * Real.pi
      have hθ'0 : 0 ≤ θ' := by
        have hfl := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi)); dsimp only [θ']; linarith only [hfl]
      have hθ'pi : θ' ≤ Real.pi := by
        have hfl := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi)); dsimp only [θ']; linarith only [hfl]
      have hper_z : ∀ (n : ℤ) (qx qy qθ : ℝ), φ (qx, qy, qθ + (n : ℝ) * Real.pi) = φ (qx, qy, qθ) := by
        intro n
        induction n using Int.induction_on with
        | zero => intro _ _ _; simp
        | succ r ih =>
          intro qx qy qθ
          rw [show qθ + (((r : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (qθ + ((r : ℤ) : ℝ) * Real.pi) + Real.pi by push_cast; ring,
            hper, ih]
        | pred r ih =>
          intro qx qy qθ
          rw [← hper, show qθ + ((-(r : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi =
            qθ + ((-(r : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring, ih]
      have hshift : φ = fun r => φ (r + (0, 0, -(m : ℝ) * Real.pi)) := funext fun ⟨qx, qy, qθ⟩ => by
        simpa [Prod.mk_add_mk] using (hper_z (-m) qx qy qθ).symm
      have heq : iteratedFDeriv ℝ k φ (x, y, θ) = iteratedFDeriv ℝ k φ (x, y, θ') := by
        conv_lhs => rw [hshift]
        have hc := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := φ) k (0, 0, -(m : ℝ) * Real.pi) (x, y, θ)
        convert hc using 2; ext <;> simp [θ', sub_eq_add_neg]
      rw [heq]
      exact hBK (x, y, θ') ⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2⟩, ⟨hθ'0, hθ'pi⟩⟩
    · have ho : x < -R_K ∨ R_K < x ∨ y < c_K ∨ C_K < y := by
        by_contra hall; push Not at hall; exact hbox ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
      have hev : φ =ᶠ[nhds (x, y, θ)] fun _ => (0 : ℂ) := by
        rcases ho with h1 | h1 | h1 | h1
        · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with r hr
          exact hsupp r.1 r.2.1 r.2.2 (Or.inl hr.le)
        · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with r hr
          exact hsupp r.1 r.2.1 r.2.2 (Or.inr (Or.inl hr.le))
        · filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds h1] with r hr
          exact hsupp r.1 r.2.1 r.2.2 (Or.inr (Or.inr (Or.inl hr.le)))
        · filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds h1] with r hr
          exact hsupp r.1 r.2.1 r.2.2 (Or.inr (Or.inr (Or.inr hr.le)))
      have h0 : iteratedFDeriv ℝ k φ (x, y, θ) = 0 := by
        rw [eventuallyEq_iteratedFDeriv hev _]
        rcases k with _ | k'
        · ext; simp
        · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k') 0]; rfl
      rw [h0, norm_zero]; exact hB
  -- Step-by-step derivative bounds: `q` → `m₁` → `m₂` → `A₁, A₂, A₃` → `u₁, u₂, u₃` → `ψp, ψm` → `ψmW` → `Q`!
  have hbox_out : ∀ {x y : ℝ}, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) →
      (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) := fun {x y} h => by
    rcases h with h1 | h1 | h1 | h1
    · left; linarith only [h1, hR₀_lt]
    · right; left; linarith only [h1, hR₀_lt]
    · right; right; left; linarith only [h1, hcK_lt_c₁]
    · right; right; right; linarith only [h1, hc₂_lt_CK]
  have hq_bdd : ∀ j ≤ 6, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j q p‖ ≤ C_q * M := by
    intro j hj
    refine hextend_BK q (C_q * M) (by positivity) hq_cd
      (fun x y θ h => hq_supp x y θ (hbox_out h))
      hq_per j fun p hp => ?_
    have h := hmul_le6 (fun r => (yInv2S r.2.1 : ℂ)) g K_M M (by positivity) hM
      (Complex.ofRealCLM.contDiff.comp (hyInv2S_cd.comp (contDiff_fst.comp contDiff_snd))) hf_cd
      p j hj (fun i hi => (hC_y2 i (hi.trans hj) p hp).trans hK_le.1) (fun i hi => hf_bdd i (hi.trans hj) p)
    exact h
  have hm1_bdd : ∀ j ≤ 6, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j m₁ p‖ ≤ C_m1 * M := by
    intro j hj p
    have hle := norm_iteratedFDeriv_intervalIntegral_le hm1_un (-R₀) R₀ j p
      (M := C_q * M) (by positivity) fun u _ => by
      let L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
        (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      have hL_norm : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        simp [L, Prod.norm_def]
      have hfun : (fun r : ℝ × ℝ => q (u, r.1, r.2)) = (fun z => q (z + (u, 0, 0))) ∘ L := by
        funext ⟨ry, rθ⟩; simp [L, Prod.mk_add_mk]
      rw [hfun]
      have hsh_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => q (z + (u, 0, 0))) :=
        hq_cd.comp (contDiff_id.add contDiff_const)
      have hcomp := norm_iteratedFDeriv_comp_clm_right hsh_cd L j p
      refine hcomp.trans ?_
      rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := q) j (u, 0, 0) (L p)]
      calc ‖iteratedFDeriv ℝ j q (L p + (u, 0, 0))‖ * ‖L‖ ^ j
          ≤ (C_q * M) * 1 ^ j := mul_le_mul (hq_bdd j hj _) (pow_le_pow_left₀ (norm_nonneg _) hL_norm j) (by positivity) (by positivity)
        _ = C_q * M := by simp
    have h2R : |R₀ - (-R₀)| ≤ 2 * K_M := by
      rw [abs_of_pos (by linarith only [hR₀] : 0 < R₀ - (-R₀))]
      linarith only [hR₀_lt, hK_le.2.2.2.2.2.2.2.2.2.2.1]
    calc ‖iteratedFDeriv ℝ j m₁ p‖
        ≤ |R₀ - (-R₀)| * (C_q * M) := hle
      _ ≤ (2 * K_M) * (C_q * M) := mul_le_mul_of_nonneg_right h2R (mul_nonneg hCq_pos.le hM)
      _ = C_m1 * M := by dsimp only [C_m1]; ring
  have hm2_bdd : ∀ j ≤ 6, ∀ θ : ℝ, ‖iteratedFDeriv ℝ j m₂ θ‖ ≤ C_m2 * M := by
    intro j hj θ
    have hle := norm_iteratedFDeriv_intervalIntegral_le hm2_un c₁ c₂ j θ
      (M := C_m1 * M) (by positivity) fun v _ => by
      let L : ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
      have hL_norm : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
        simp [L, Prod.norm_def]
      have hfun : (fun t : ℝ => m₁ (v, t)) = (fun z => m₁ (z + (v, 0))) ∘ L := by
        funext t; simp [L, Prod.mk_add_mk]
      rw [hfun]
      have hsh_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => m₁ (z + (v, 0))) :=
        hm1_cd.comp (contDiff_id.add contDiff_const)
      have hcomp := norm_iteratedFDeriv_comp_clm_right hsh_cd L j θ
      refine hcomp.trans ?_
      rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := m₁) j (v, 0) (L θ)]
      calc ‖iteratedFDeriv ℝ j m₁ (L θ + (v, 0))‖ * ‖L‖ ^ j
          ≤ (C_m1 * M) * 1 ^ j := mul_le_mul (hm1_bdd j hj _) (pow_le_pow_left₀ (norm_nonneg _) hL_norm j) (by positivity) (by positivity)
        _ = C_m1 * M := by simp
    have hlen : |c₂ - c₁| ≤ K_M := by
      rw [abs_of_pos (sub_pos.mpr hc₁₂)]
      linarith only [hc₁, hc₂_lt_CK, hK_le.2.2.2.2.2.2.2.2.2.2.2.1]
    calc ‖iteratedFDeriv ℝ j m₂ θ‖
        ≤ |c₂ - c₁| * (C_m1 * M) := hle
      _ ≤ K_M * (C_m1 * M) := mul_le_mul_of_nonneg_right hlen (mul_nonneg hCm1_pos.le hM)
      _ = C_m2 * M := by dsimp only [C_m2]; ring
  -- Helper: bound `iteratedFDeriv ℝ j` of affine-scaled integral `p ↦ (a_coord p - a₀) * ∫_0^1 H(a₀ + s*(a_coord p - a₀), ...)`!
  -- Using `norm_iteratedFDeriv_comp_le` (for `j ≤ 6`, `‖iteratedFDeriv i affine‖ ≤ 1` for `i = 1` and `0` for `i ≥ 2`!):
  have haff_comp_le : ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      (H : E₂ → ℂ) (L : E₁ →L[ℝ] E₂) (c₀ : E₂) (B : ℝ), 0 ≤ B →
      ContDiff ℝ ∞ H → ‖L‖ ≤ 1 →
      (∀ z, ∀ j ≤ 6, ‖iteratedFDeriv ℝ j H z‖ ≤ B) →
      ∀ (j : ℕ), j ≤ 6 → ∀ x : E₁, ‖iteratedFDeriv ℝ j (fun y => H (c₀ + L y)) x‖ ≤ B := by
    intro E₁ E₂ _ _ _ _ H L c₀ B hB hH hL hH_bdd j hj x
    have hfun : (fun y => H (c₀ + L y)) = (fun z => H (z + c₀)) ∘ L := by
      funext y; simp [add_comm]
    rw [hfun]
    have hsh_cd : ContDiff ℝ ∞ (fun z : E₂ => H (z + c₀)) := hH.comp (contDiff_id.add contDiff_const)
    have hcomp := norm_iteratedFDeriv_comp_clm_right hsh_cd L j x
    refine hcomp.trans ?_
    rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := H) j c₀ (L x)]
    calc ‖iteratedFDeriv ℝ j H (L x + c₀)‖ * ‖L‖ ^ j
        ≤ B * 1 ^ j := mul_le_mul (hH_bdd _ j hj) (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) hB
      _ = B := by simp
  -- Bound `A₁, A₂, A₃` for `j ≤ 6`!
  have hA1_bdd : ∀ j ≤ 6, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j A₁ p‖ ≤ C_A1 * M := by
    intro j hj
    refine hextend_BK A₁ (C_A1 * M) (by positivity) hA1_cd
      (fun x y θ h => (hA_supp x y θ (hbox_out h)).1)
      (fun x y θ => (hA_per x y θ).1) j fun p hp => ?_
    -- `A₁ p = (p.1 + R₀) * ∫_0^1 F1(p, s) ds`
    let F1 : (ℝ × ℝ × ℝ) → ℝ → ℂ := fun r s =>
      q (-R₀ + s * (r.1 + R₀), r.2.1, r.2.2) - (η₁ (-R₀ + s * (r.1 + R₀)) : ℂ) * m₁ (r.2.1, r.2.2)
    have hF1_cd : ContDiff ℝ ∞ (Function.uncurry F1) := by
      have haff : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => -R₀ + w.2 * (w.1.1 + R₀)) :=
        contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).add contDiff_const))
      have h23 : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => (w.1.2.1, w.1.2.2)) :=
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
      have heq : Function.uncurry F1 = fun w =>
          q (-R₀ + w.2 * (w.1.1 + R₀), w.1.2.1, w.1.2.2) - (η₁ (-R₀ + w.2 * (w.1.1 + R₀)) : ℂ) * m₁ (w.1.2.1, w.1.2.2) := by
        funext ⟨⟨x, y, θ⟩, s⟩; rfl
      rw [heq]
      exact (hq_cd.comp (haff.prodMk h23)).sub ((Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp haff)).mul (hm1_cd.comp h23))
    have hA1_f : A₁ = fun r => ((r.1 + R₀ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, F1 r s := by
      rw [hA1_eq]; funext r; simp [F1, sub_neg_eq_add]
    rw [hA1_f]
    have hlin_bdd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun r : ℝ × ℝ × ℝ => ((r.1 + R₀ : ℝ) : ℂ)) p‖ ≤ 2 * K_M := by
      intro i _
      rcases i with _ | _ | i'
      · rw [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |p.1 + R₀| ≤ |p.1| + R₀ := by simpa [abs_of_pos hR₀] using abs_add_le p.1 R₀
        have h2 : |p.1| ≤ R_K := abs_le.mpr hp.1
        linarith only [h1, h2, hR₀_lt, hK_le.2.2.2.2.2.2.2.2.2.2.1]
      · rw [norm_iteratedFDeriv_one]
        have hfd : fderiv ℝ (fun r : ℝ × ℝ × ℝ => ((r.1 + R₀ : ℝ) : ℂ)) p =
            Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) := by
          have h1 := (Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst.add_const R₀)).fderiv
          exact h1
        rw [hfd]
        have h1 : ‖Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          simp [Prod.norm_def]
        linarith only [h1, hKM1]
      · have hlin_cd : (fun r : ℝ × ℝ × ℝ => ((r.1 + R₀ : ℝ) : ℂ)) =
            fun r => (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) r + (R₀ : ℂ) := by
          funext r; simp
        change ‖iteratedFDeriv ℝ (i' + 2) (fun r : ℝ × ℝ × ℝ => ((r.1 + R₀ : ℝ) : ℂ)) p‖ ≤ 2 * K_M
        rw [hlin_cd, iteratedFDeriv_clm_add_const_eq_zero (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) (R₀ : ℂ) i' p,
          norm_zero]
        positivity
    have hint_bdd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun r => ∫ s in (0 : ℝ)..1, F1 r s) p‖ ≤
        C_q * M + 64 * K_M * (C_m1 * M) := by
      intro i hi
      have hle := norm_iteratedFDeriv_intervalIntegral_le hF1_cd 0 1 i p
        (M := C_q * M + 64 * K_M * (C_m1 * M)) (by positivity) fun s hs => ?_
      · simpa using hle
      · rw [Set.uIcc_of_le zero_le_one] at hs
        let Ls : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
          (s • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) |>.prod
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        have hLs_norm : ‖Ls‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          simp only [Ls, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
            smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, one_mul]
          have h1 : s * |v.1| ≤ |v.1| := mul_le_of_le_one_left (abs_nonneg _) hs.2
          exact max_le (h1.trans (le_max_left _ _)) (le_max_right _ _)
        let c0s : ℝ × ℝ × ℝ := (-R₀ + s * R₀, 0, 0)
        have hF1s_eq : (fun r => F1 r s) =
            (fun r => q (c0s + Ls r)) - (fun r => (η₁ ((c0s + Ls r).1) : ℂ) * m₁ (r.2.1, r.2.2)) := by
          funext ⟨rx, ry, rθ⟩
          simp only [F1, c0s, Ls, Pi.sub_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
            smul_eq_mul, Prod.mk_add_mk, zero_add]
          have hx_eq : -R₀ + s * (rx + R₀) = -R₀ + s * R₀ + s * rx := by ring
          rw [hx_eq]
        rw [hF1s_eq]
        have hcd_a : ContDiff ℝ ∞ (fun r => q (c0s + Ls r)) :=
          hq_cd.comp (contDiff_const.add Ls.contDiff)
        have hcd_b : ContDiff ℝ ∞ (fun r => (η₁ ((c0s + Ls r).1) : ℂ) * m₁ (r.2.1, r.2.2)) :=
          (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp (contDiff_fst.comp (contDiff_const.add Ls.contDiff)))).mul
            (hm1_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)))
        rw [iteratedFDeriv_sub_apply (hcd_a.contDiffAt.of_le (by simp)) (hcd_b.contDiffAt.of_le (by simp))]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact haff_comp_le q Ls c0s (C_q * M) (by positivity) hq_cd hLs_norm (fun z k hk => hq_bdd k hk z) i (hi.trans hj) p
        · refine hmul_le6 _ _ K_M (C_m1 * M) (by positivity) (by positivity)
            (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp (contDiff_fst.comp (contDiff_const.add Ls.contDiff))))
            (hm1_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)))
            p i (hi.trans hj) (fun k hk => ?_) (fun k hk => ?_)
          · -- `η₁` is supported in `[-R₀, R₀] ⊆ [-R_K, R_K]`, so its derivatives are bounded everywhere by `K_M`!
            have hη1_all : ∀ z : ℝ × ℝ × ℝ, ∀ l ≤ 6, ‖iteratedFDeriv ℝ l (fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) z‖ ≤ K_M := by
              intro z l hl
              by_cases hx : -R_K ≤ z.1 ∧ z.1 ≤ R_K
              · have hshift : (fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) =
                    fun w => (fun u : ℝ × ℝ × ℝ => (η₁ u.1 : ℂ)) (w + (0, c_K - z.2.1, -z.2.2)) := by
                  funext w; simp [Prod.mk_add_mk]
                have heq : iteratedFDeriv ℝ l (fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) z =
                    iteratedFDeriv ℝ l (fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) (z.1, c_K, 0) := by
                  conv_lhs => rw [hshift]
                  have hc := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) l (0, c_K - z.2.1, -z.2.2) z
                  convert hc using 2; ext <;> simp
                rw [heq]
                exact (hC_η1 l hl (z.1, c_K, 0) ⟨hx, ⟨le_rfl, hcK_lt.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩).trans hK_le.2.1
              · have ho : z.1 < -R_K ∨ R_K < z.1 := by
                  by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2⟩
                have hev : (fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) =ᶠ[nhds z] fun _ => (0 : ℂ) := by
                  rcases ho with h1 | h1
                  · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with w hw
                    have hw' : w.1 < -R_K := hw
                    have h0 : η₁ w.1 = 0 := unitBumpOn_eq_zero_of_outside (by linarith only [hR₀] : -R₀ < R₀) (Or.inl (by linarith only [hw', hR₀_lt]))
                    rw [h0, Complex.ofReal_zero]
                  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with w hw
                    have hw' : R_K < w.1 := hw
                    have h0 : η₁ w.1 = 0 := unitBumpOn_eq_zero_of_outside (by linarith only [hR₀] : -R₀ < R₀) (Or.inr (by linarith only [hw', hR₀_lt]))
                    rw [h0, Complex.ofReal_zero]
                rw [eventuallyEq_iteratedFDeriv hev _]
                rcases l with _ | l'
                · simp [norm_iteratedFDeriv_zero]; positivity
                · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l') 0, Pi.zero_apply, norm_zero]; positivity
            exact haff_comp_le (fun w : ℝ × ℝ × ℝ => (η₁ w.1 : ℂ)) Ls c0s K_M (by positivity)
              (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp contDiff_fst)) hLs_norm hη1_all k (hk.trans (hi.trans hj)) p
          · let L23 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
            have hL23 : ‖L23‖ ≤ 1 := by
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
              simp [L23, Prod.norm_def]
            have hcomp := norm_iteratedFDeriv_comp_clm_right hm1_cd L23 k p
            refine hcomp.trans ?_
            calc ‖iteratedFDeriv ℝ k m₁ (L23 p)‖ * ‖L23‖ ^ k
                ≤ (C_m1 * M) * 1 ^ k := mul_le_mul (hm1_bdd k (hk.trans (hi.trans hj)) _)
                  (pow_le_pow_left₀ (norm_nonneg _) hL23 k) (by positivity) (by positivity)
              _ = C_m1 * M := by simp
    have hprod := hmul_le6 _ _ (2 * K_M) (C_q * M + 64 * K_M * (C_m1 * M)) (by positivity) (by positivity)
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.add contDiff_const))
      (contDiff_intervalIntegral_param hF1_cd 0 1) p j hj hlin_bdd hint_bdd
    refine hprod.trans ?_
    have hsc : 64 * (2 * K_M) ≤ C_scale := by
      dsimp only [C_scale]
      have h4 : 1 ≤ 4 * K_M := by linarith only [hKM1]
      have h1 : 2 * K_M ≤ (4 * K_M) ^ 6 := calc
        2 * K_M ≤ 4 * K_M := by linarith only [hKM1]
        _ = (4 * K_M) ^ 1 := (pow_one _).symm
        _ ≤ (4 * K_M) ^ 6 := pow_le_pow_right₀ h4 (by omega)
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hnn : 0 ≤ C_q * M + 64 * K_M * (C_m1 * M) := by positivity
    have heq : C_A1 * M = C_scale * (C_q * M + 64 * K_M * (C_m1 * M)) := by dsimp [C_A1]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hsc hnn
  have hA2_bdd : ∀ j ≤ 6, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j A₂ p‖ ≤ C_A2 * M := by
    intro j hj
    refine hextend_BK A₂ (C_A2 * M) (by positivity) hA2_cd
      (fun x y θ h => (hA_supp x y θ (hbox_out h)).2.1)
      (fun x y θ => (hA_per x y θ).2.1) j fun p hp => ?_
    -- Bound `B₂` on `B_K` identically to `A₁`!
    let F2 : (ℝ × ℝ × ℝ) → ℝ → ℂ := fun r s =>
      m₁ (c₁ + s * (r.2.1 - c₁), r.2.2) - (η₂ (c₁ + s * (r.2.1 - c₁)) : ℂ) * m₂ r.2.2
    have hF2_cd : ContDiff ℝ ∞ (Function.uncurry F2) := by
      have haff : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => c₁ + w.2 * (w.1.2.1 - c₁)) :=
        contDiff_const.add (contDiff_snd.mul ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).sub contDiff_const))
      have hθ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.2.2) :=
        contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
      have heq : Function.uncurry F2 = fun w =>
          m₁ (c₁ + w.2 * (w.1.2.1 - c₁), w.1.2.2) - (η₂ (c₁ + w.2 * (w.1.2.1 - c₁)) : ℂ) * m₂ w.1.2.2 := by
        funext ⟨⟨x, y, θ⟩, s⟩; rfl
      rw [heq]
      exact (hm1_cd.comp (haff.prodMk hθ)).sub ((Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp haff)).mul (hm2_cd.comp hθ))
    have hB2_f : (fun r : ℝ × ℝ × ℝ => B₂ (r.2.1, r.2.2)) =
        fun r => ((r.2.1 - c₁ : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, F2 r s := by
      funext r; rw [hB2_eq]
    have hB2_bdd_at : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun r : ℝ × ℝ × ℝ => B₂ (r.2.1, r.2.2)) p‖ ≤
        C_scale * (C_m1 + 64 * K_M * C_m2) * M := by
      intro i hi
      rw [hB2_f]
      have hlin_bdd : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun r : ℝ × ℝ × ℝ => ((r.2.1 - c₁ : ℝ) : ℂ)) p‖ ≤ 2 * K_M := by
        intro l _
        rcases l with _ | _ | l'
        · rw [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |p.2.1 - c₁| ≤ |p.2.1| + |c₁| := abs_sub _ _
          rw [abs_of_pos (lt_of_lt_of_le hc_K hp.2.1.1), abs_of_pos hc₁] at h1
          linarith only [h1, hp.2.1.2, hc₁₂, hc₂_lt_CK, hK_le.2.2.2.2.2.2.2.2.2.2.2.1]
        · rw [norm_iteratedFDeriv_one]
          let e2L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          have hfd : fderiv ℝ (fun r : ℝ × ℝ × ℝ => ((r.2.1 - c₁ : ℝ) : ℂ)) p = Complex.ofRealCLM.comp e2L := by
            have h1 := (Complex.ofRealCLM.hasFDerivAt.comp p ((hasFDerivAt_fst.comp p hasFDerivAt_snd).sub_const c₁)).fderiv
            exact h1
          rw [hfd]
          have h1 : ‖Complex.ofRealCLM.comp e2L‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
            simp [e2L, Prod.norm_def]
          linarith only [h1, hKM1]
        · let e2L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          have hlin_cd : (fun r : ℝ × ℝ × ℝ => ((r.2.1 - c₁ : ℝ) : ℂ)) =
              fun r => (Complex.ofRealCLM.comp e2L) r + (-(c₁ : ℂ)) := by funext r; simp [e2L, sub_eq_add_neg]
          change ‖iteratedFDeriv ℝ (l' + 2) (fun r : ℝ × ℝ × ℝ => ((r.2.1 - c₁ : ℝ) : ℂ)) p‖ ≤ 2 * K_M
          rw [hlin_cd, iteratedFDeriv_clm_add_const_eq_zero (Complex.ofRealCLM.comp e2L) (-(c₁ : ℂ)) l' p, norm_zero]
          positivity
      have hint_bdd : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun r => ∫ s in (0 : ℝ)..1, F2 r s) p‖ ≤
          C_m1 * M + 64 * K_M * (C_m2 * M) := by
        intro l hl
        have hle := norm_iteratedFDeriv_intervalIntegral_le hF2_cd 0 1 l p
          (M := C_m1 * M + 64 * K_M * (C_m2 * M)) (by positivity) fun s hs => ?_
        · simpa using hle
        · rw [Set.uIcc_of_le zero_le_one] at hs
          let Ls : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
            (s • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          have hLs_norm : ‖Ls‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
            simp only [Ls, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, one_mul]
            have h1 : s * |v.2.1| ≤ |v.2.1| := mul_le_of_le_one_left (abs_nonneg _) hs.2
            exact max_le ((h1.trans (le_max_left _ _)).trans (le_max_right _ _))
              ((le_max_right _ _).trans (le_max_right _ _))
          let c0s : ℝ × ℝ := (c₁ - s * c₁, 0)
          have hF2s_eq : (fun r => F2 r s) =
              (fun r => m₁ (c0s + Ls r)) - (fun r => (η₂ ((c0s + Ls r).1) : ℂ) * m₂ r.2.2) := by
            funext ⟨rx, ry, rθ⟩
            simp only [F2, c0s, Ls, Pi.sub_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              smul_eq_mul, Prod.mk_add_mk, zero_add]
            have hy_eq : c₁ + s * (ry - c₁) = c₁ - s * c₁ + s * ry := by ring
            rw [hy_eq]
          rw [hF2s_eq]
          have hcd_a : ContDiff ℝ ∞ (fun r => m₁ (c0s + Ls r)) := hm1_cd.comp (contDiff_const.add Ls.contDiff)
          have hcd_b : ContDiff ℝ ∞ (fun r => (η₂ ((c0s + Ls r).1) : ℂ) * m₂ r.2.2) :=
            (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp (contDiff_const.add Ls.contDiff)))).mul
              (hm2_cd.comp (contDiff_snd.comp contDiff_snd))
          rw [iteratedFDeriv_sub_apply (hcd_a.contDiffAt.of_le (by simp)) (hcd_b.contDiffAt.of_le (by simp))]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · exact haff_comp_le m₁ Ls c0s (C_m1 * M) (by positivity) hm1_cd hLs_norm (fun z k hk => hm1_bdd k hk z) l (hl.trans (hi.trans hj)) p
          · refine hmul_le6 _ _ K_M (C_m2 * M) (by positivity) (by positivity)
              (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp (contDiff_const.add Ls.contDiff))))
              (hm2_cd.comp (contDiff_snd.comp contDiff_snd))
              p l (hl.trans (hi.trans hj)) (fun k hk => ?_) (fun k hk => ?_)
            · have hη2_all : ∀ z : ℝ × ℝ, ∀ d ≤ 6, ‖iteratedFDeriv ℝ d (fun w : ℝ × ℝ => (η₂ w.1 : ℂ)) z‖ ≤ K_M := by
                intro z d hd
                by_cases hy : c_K ≤ z.1 ∧ z.1 ≤ C_K
                · let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
                    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))
                  have hι : ‖ι‖ ≤ 1 := by
                    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
                    simp [ι, Prod.norm_def]
                  have hfun : (fun w : ℝ × ℝ => (η₂ w.1 : ℂ)) =
                      (fun u : ℝ × ℝ × ℝ => (η₂ u.2.1 : ℂ)) ∘ ι := by funext w; simp [ι]
                  rw [hfun]
                  have hcomp := norm_iteratedFDeriv_comp_clm_right (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp contDiff_snd))) ι d z
                  refine hcomp.trans ?_
                  have hmem : ι z ∈ B_K := ⟨⟨show -R_K ≤ 0 by linarith only [hR_K], show (0 : ℝ) ≤ R_K from hR_K.le⟩, hy, ⟨le_rfl, Real.pi_pos.le⟩⟩
                  calc ‖iteratedFDeriv ℝ d (fun u : ℝ × ℝ × ℝ => (η₂ u.2.1 : ℂ)) (ι z)‖ * ‖ι‖ ^ d
                      ≤ K_M * 1 ^ d := mul_le_mul ((hC_η2 d hd _ hmem).trans hK_le.2.2.1)
                        (pow_le_pow_left₀ (norm_nonneg _) hι d) (by positivity) (by positivity)
                    _ = K_M := by simp
                · have ho : z.1 < c_K ∨ C_K < z.1 := by
                    by_contra hall; push Not at hall; exact hy ⟨hall.1, hall.2⟩
                  have hev : (fun w : ℝ × ℝ => (η₂ w.1 : ℂ)) =ᶠ[nhds z] fun _ => (0 : ℂ) := by
                    rcases ho with h1 | h1
                    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with w hw
                      have hw' : w.1 < c_K := hw
                      have h0 : η₂ w.1 = 0 := unitBumpOn_eq_zero_of_outside hc₁₂ (Or.inl (by linarith only [hw', hcK_lt_c₁]))
                      rw [h0, Complex.ofReal_zero]
                    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with w hw
                      have hw' : C_K < w.1 := hw
                      have h0 : η₂ w.1 = 0 := unitBumpOn_eq_zero_of_outside hc₁₂ (Or.inr (by linarith only [hw', hc₂_lt_CK]))
                      rw [h0, Complex.ofReal_zero]
                  rw [eventuallyEq_iteratedFDeriv hev _]
                  rcases d with _ | d'
                  · simp [norm_iteratedFDeriv_zero]; positivity
                  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d') 0, Pi.zero_apply, norm_zero]; positivity
              exact haff_comp_le (fun w : ℝ × ℝ => (η₂ w.1 : ℂ)) Ls c0s K_M (by positivity)
                (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp contDiff_fst)) hLs_norm hη2_all k (hk.trans (hl.trans (hi.trans hj))) p
            · let L3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
              have hL3 : ‖L3‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
                simp [L3, Prod.norm_def]
              have hcomp := norm_iteratedFDeriv_comp_clm_right hm2_cd L3 k p
              refine hcomp.trans ?_
              calc ‖iteratedFDeriv ℝ k m₂ (L3 p)‖ * ‖L3‖ ^ k
                  ≤ (C_m2 * M) * 1 ^ k := mul_le_mul (hm2_bdd k (hk.trans (hl.trans (hi.trans hj))) _)
                    (pow_le_pow_left₀ (norm_nonneg _) hL3 k) (by positivity) (by positivity)
                _ = C_m2 * M := by simp
      have hprod := hmul_le6 _ _ (2 * K_M) (C_m1 * M + 64 * K_M * (C_m2 * M)) (by positivity) (by positivity)
        (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const))
        (contDiff_intervalIntegral_param hF2_cd 0 1) p i (hi.trans hj) hlin_bdd hint_bdd
      refine hprod.trans ?_
      have hsc : 64 * (2 * K_M) ≤ C_scale := by
        dsimp only [C_scale]
        have h4 : 1 ≤ 4 * K_M := by linarith only [hKM1]
        have h1 : 2 * K_M ≤ (4 * K_M) ^ 6 := calc 2 * K_M ≤ 4 * K_M := by linarith only [hKM1]
          _ = (4 * K_M) ^ 1 := (pow_one _).symm
          _ ≤ (4 * K_M) ^ 6 := pow_le_pow_right₀ h4 (by omega)
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      have hnn : 0 ≤ C_m1 * M + 64 * K_M * (C_m2 * M) := by positivity
      have heq : C_scale * (C_m1 + 64 * K_M * C_m2) * M = C_scale * (C_m1 * M + 64 * K_M * (C_m2 * M)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hsc hnn
    have hB2_comp_cd : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => B₂ (r.2.1, r.2.2)) := by
      have heq : (fun r : ℝ × ℝ × ℝ => B₂ (r.2.1, r.2.2)) = B₂ ∘ (fun r : ℝ × ℝ × ℝ => (r.2.1, r.2.2)) := by
        funext ⟨rx, ry, rθ⟩; rfl
      rw [heq]
      exact hB2_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))
    have hprod2 := hmul_le6 (fun r => (η₁ r.1 : ℂ)) (fun r => B₂ (r.2.1, r.2.2)) K_M
      (C_scale * (C_m1 + 64 * K_M * C_m2) * M) (by positivity) (by positivity)
      (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp contDiff_fst))
      hB2_comp_cd
      p j hj (fun i hi => (hC_η1 i (hi.trans hj) p hp).trans hK_le.2.1) hB2_bdd_at
    exact hprod2.trans (le_of_eq (by dsimp [C_A2]; ring))
  have hA3_bdd : ∀ j ≤ 6, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j A₃ p‖ ≤ C_A3 * M := by
    intro j hj
    refine hextend_BK A₃ (C_A3 * M) (by positivity) hA3_cd
      (fun x y θ h => (hA_supp x y θ (hbox_out h)).2.2)
      (fun x y θ => (hA_per x y θ).2.2) j fun p hp => ?_
    let F3 : (ℝ × ℝ × ℝ) → ℝ → ℂ := fun r s => m₂ (s * r.2.2)
    have hF3_cd : ContDiff ℝ ∞ (Function.uncurry F3) := by
      have haff : ContDiff ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × ℝ => w.2 * w.1.2.2) :=
        contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
      have heq : Function.uncurry F3 = m₂ ∘ (fun w : (ℝ × ℝ × ℝ) × ℝ => w.2 * w.1.2.2) := by
        funext ⟨⟨x, y, θ⟩, s⟩; rfl
      rw [heq]
      exact hm2_cd.comp haff
    have hM2_f : (fun r : ℝ × ℝ × ℝ => M₂ r.2.2) =
        fun r => ((r.2.2 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..1, F3 r s := by
      funext r; rw [hM2_eq]; simp [F3]
    have hM2_bdd_at : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun r : ℝ × ℝ × ℝ => M₂ r.2.2) p‖ ≤
        C_scale * C_m2 * M := by
      intro i hi
      rw [hM2_f]
      have hlin_bdd : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun r : ℝ × ℝ × ℝ => ((r.2.2 : ℝ) : ℂ)) p‖ ≤ 2 * K_M := by
        intro l _
        rcases l with _ | _ | l'
        · rw [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.2.2.1]
          linarith only [hp.2.2.2, hKM1, hK_le.2.2.2.2.2.2.2.2.2.2.2.2]
        · rw [norm_iteratedFDeriv_one]
          let e3L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          have hfd : fderiv ℝ (fun r : ℝ × ℝ × ℝ => ((r.2.2 : ℝ) : ℂ)) p = Complex.ofRealCLM.comp e3L :=
            (Complex.ofRealCLM.comp e3L).hasFDerivAt.fderiv
          rw [hfd]
          have h1 : ‖Complex.ofRealCLM.comp e3L‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
            simp [e3L, Prod.norm_def]
          linarith only [h1, hKM1]
        · let e3L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          have hlin_cd : (fun r : ℝ × ℝ × ℝ => ((r.2.2 : ℝ) : ℂ)) =
              fun r => (Complex.ofRealCLM.comp e3L) r + (0 : ℂ) := by funext r; simp [e3L]
          change ‖iteratedFDeriv ℝ (l' + 2) (fun r : ℝ × ℝ × ℝ => ((r.2.2 : ℝ) : ℂ)) p‖ ≤ 2 * K_M
          rw [hlin_cd, iteratedFDeriv_clm_add_const_eq_zero (Complex.ofRealCLM.comp e3L) (0 : ℂ) l' p, norm_zero]
          positivity
      have hint_bdd : ∀ l ≤ i, ‖iteratedFDeriv ℝ l (fun r => ∫ s in (0 : ℝ)..1, F3 r s) p‖ ≤ C_m2 * M := by
        intro l hl
        have hle := norm_iteratedFDeriv_intervalIntegral_le hF3_cd 0 1 l p
          (M := C_m2 * M) (by positivity) fun s hs => ?_
        · simpa using hle
        · rw [Set.uIcc_of_le zero_le_one] at hs
          let Ls : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := s • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          have hLs : ‖Ls‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
            simp only [Ls, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, Prod.norm_def, one_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ((le_max_right _ _).trans (le_max_right _ _))
          have hfun : (fun r => F3 r s) = fun r => m₂ (0 + Ls r) := by funext r; simp [F3, Ls]
          rw [hfun]
          exact haff_comp_le m₂ Ls 0 (C_m2 * M) (by positivity) hm2_cd hLs (fun z k hk => hm2_bdd k hk z) l (hl.trans (hi.trans hj)) p
      have hprod := hmul_le6 _ _ (2 * K_M) (C_m2 * M) (by positivity) (by positivity)
        (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))
        (contDiff_intervalIntegral_param hF3_cd 0 1) p i (hi.trans hj) hlin_bdd hint_bdd
      refine hprod.trans ?_
      have hsc : 64 * (2 * K_M) ≤ C_scale := by
        dsimp only [C_scale]
        have h4 : 1 ≤ 4 * K_M := by linarith only [hKM1]
        have h1 : 2 * K_M ≤ (4 * K_M) ^ 6 := calc 2 * K_M ≤ 4 * K_M := by linarith only [hKM1]
          _ = (4 * K_M) ^ 1 := (pow_one _).symm
          _ ≤ (4 * K_M) ^ 6 := pow_le_pow_right₀ h4 (by omega)
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      rw [mul_assoc C_scale]
      exact mul_le_mul_of_nonneg_right hsc (show 0 ≤ C_m2 * M by positivity)
    have hM2_comp_cd : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => M₂ r.2.2) := by
      have heq : (fun r : ℝ × ℝ × ℝ => M₂ r.2.2) = M₂ ∘ (fun r : ℝ × ℝ × ℝ => r.2.2) := by
        funext ⟨rx, ry, rθ⟩; rfl
      rw [heq]
      exact hM2_cd.comp (contDiff_snd.comp contDiff_snd)
    have hη2M2_bdd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun r : ℝ × ℝ × ℝ => (η₂ r.2.1 : ℂ) * M₂ r.2.2) p‖ ≤
        64 * K_M * (C_scale * C_m2 * M) := fun i hi =>
      hmul_le6 _ _ K_M (C_scale * C_m2 * M) (by positivity) (by positivity)
        (Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp contDiff_snd)))
        hM2_comp_cd
        p i (hi.trans hj) (fun l hl => (hC_η2 l (hl.trans (hi.trans hj)) p hp).trans hK_le.2.2.1)
        (fun l hl => hM2_bdd_at l (hl.trans hi))
    have hA3_eq : A₃ = fun r : ℝ × ℝ × ℝ => (η₁ r.1 : ℂ) * ((η₂ r.2.1 : ℂ) * M₂ r.2.2) := by
      funext r; dsimp [A₃]; ring
    rw [hA3_eq]
    have hprod := hmul_le6 (fun r : ℝ × ℝ × ℝ => (η₁ r.1 : ℂ)) (fun r => (η₂ r.2.1 : ℂ) * M₂ r.2.2)
      K_M (64 * K_M * (C_scale * C_m2 * M)) hKM_pos.le
      (mul_nonneg (mul_nonneg (by norm_num) hKM_pos.le) (mul_nonneg (mul_nonneg hCsc_pos.le hCm2_pos.le) hM))
      (Complex.ofRealCLM.contDiff.comp (hη₁_cd.comp contDiff_fst))
      ((Complex.ofRealCLM.contDiff.comp (hη₂_cd.comp (contDiff_fst.comp contDiff_snd))).mul hM2_comp_cd)
      p j hj (fun i hi => (hC_η1 i (hi.trans hj) p hp).trans hK_le.2.1) hη2M2_bdd
    exact hprod.trans (le_of_eq (by dsimp [C_A3]; ring))
  -- Bound `u₁, u₂, u₃` for `j ≤ 6`, then `ψp, ψm` for `j ≤ 5`, then `ψmW` for `j ≤ 5`, then `Q` for `j ≤ 4`!
  have hu_bdd : ∀ j ≤ 6, ∀ p : ℝ × ℝ × ℝ,
      ‖iteratedFDeriv ℝ j u₁ p‖ ≤ C_u * M ∧
      ‖iteratedFDeriv ℝ j u₂ p‖ ≤ C_u * M ∧
      ‖iteratedFDeriv ℝ j u₃ p‖ ≤ C_u * M := by
    have hu_per : ∀ x y θ, u₁ (x, y, θ + Real.pi) = u₁ (x, y, θ) ∧
        u₂ (x, y, θ + Real.pi) = u₂ (x, y, θ) ∧ u₃ (x, y, θ + Real.pi) = u₃ (x, y, θ) := fun x y θ => by
      obtain ⟨p1, p2, p3⟩ := hA_per x y θ; simp [u₁, u₂, u₃, p1, p2, p3]
    have hu_suppK : ∀ x y θ, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) →
        u₁ (x, y, θ) = 0 ∧ u₂ (x, y, θ) = 0 ∧ u₃ (x, y, θ) = 0 := fun x y θ h =>
      hu_supp x y θ (hbox_out h)
    intro j hj
    have h1 : ∀ p, ‖iteratedFDeriv ℝ j u₁ p‖ ≤ C_u * M :=
      hextend_BK u₁ (C_u * M) (by positivity) hu₁_cd (fun x y θ h => (hu_suppK x y θ h).1)
        (fun x y θ => (hu_per x y θ).1) j fun p hp => by
        dsimp only [u₁]
        have hcd1 : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => ((r.2.1 ^ 2 : ℝ) : ℂ) * A₁ r) :=
          (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 2)).mul hA1_cd
        have hcd2 : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => ((r.1 * r.2.1 : ℝ) : ℂ) * A₂ r) :=
          (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).mul hA2_cd
        have hcd3 : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => (((r.1 ^ 2 + r.2.1 ^ 2) * r.2.1 : ℝ) : ℂ) * A₃ r) :=
          (Complex.ofRealCLM.contDiff.comp (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).mul
            (contDiff_fst.comp contDiff_snd))).mul hA3_cd
        have hsplit : iteratedFDeriv ℝ j (fun r => ((r.2.1 ^ 2 : ℝ) : ℂ) * A₁ r - ((r.1 * r.2.1 : ℝ) : ℂ) * A₂ r +
            (((r.1 ^ 2 + r.2.1 ^ 2) * r.2.1 : ℝ) : ℂ) * A₃ r) p =
            iteratedFDeriv ℝ j (fun r => ((r.2.1 ^ 2 : ℝ) : ℂ) * A₁ r) p -
            iteratedFDeriv ℝ j (fun r => ((r.1 * r.2.1 : ℝ) : ℂ) * A₂ r) p +
            iteratedFDeriv ℝ j (fun r => (((r.1 ^ 2 + r.2.1 ^ 2) * r.2.1 : ℝ) : ℂ) * A₃ r) p := by
          let f1 : ℝ × ℝ × ℝ → ℂ := fun r => ((r.2.1 ^ 2 : ℝ) : ℂ) * A₁ r
          let f2 : ℝ × ℝ × ℝ → ℂ := fun r => ((r.1 * r.2.1 : ℝ) : ℂ) * A₂ r
          let f3 : ℝ × ℝ × ℝ → ℂ := fun r => (((r.1 ^ 2 + r.2.1 ^ 2) * r.2.1 : ℝ) : ℂ) * A₃ r
          have h12 : ContDiffAt ℝ j (f1 - f2) p := (hcd1.sub hcd2).contDiffAt.of_le (by simp)
          change iteratedFDeriv ℝ j ((f1 - f2) + f3) p = _
          rw [iteratedFDeriv_add_apply h12 (hcd3.contDiffAt.of_le (by simp)),
            iteratedFDeriv_sub_apply (hcd1.contDiffAt.of_le (by simp)) (hcd2.contDiffAt.of_le (by simp))]
        rw [hsplit]
        have b1 := hmul_le6 (fun r : ℝ × ℝ × ℝ => ((r.2.1 ^ 2 : ℝ) : ℂ)) A₁ K_M (C_A1 * M) hKM_pos.le (mul_nonneg hCA1_pos.le hM)
          (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).pow 2)) hA1_cd p j hj
          (fun i hi => (hC_p1 i (hi.trans hj) p hp).trans hK_le.2.2.2.1) (fun i hi => hA1_bdd i (hi.trans hj) p)
        have b2 := hmul_le6 (fun r : ℝ × ℝ × ℝ => ((r.1 * r.2.1 : ℝ) : ℂ)) A₂ K_M (C_A2 * M) hKM_pos.le (mul_nonneg hCA2_pos.le hM)
          (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))) hA2_cd p j hj
          (fun i hi => (hC_p2 i (hi.trans hj) p hp).trans hK_le.2.2.2.2.1) (fun i hi => hA2_bdd i (hi.trans hj) p)
        have b3 := hmul_le6 (fun r : ℝ × ℝ × ℝ => (((r.1 ^ 2 + r.2.1 ^ 2) * r.2.1 : ℝ) : ℂ)) A₃ K_M (C_A3 * M) hKM_pos.le (mul_nonneg hCA3_pos.le hM)
          (Complex.ofRealCLM.contDiff.comp (((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).mul
            (contDiff_fst.comp contDiff_snd))) hA3_cd p j hj
          (fun i hi => (hC_p3 i (hi.trans hj) p hp).trans hK_le.2.2.2.2.2.1) (fun i hi => hA3_bdd i (hi.trans hj) p)
        have htri1 := norm_add_le
          (iteratedFDeriv ℝ j (fun r => ((r.2.1 ^ 2 : ℝ) : ℂ) * A₁ r) p -
            iteratedFDeriv ℝ j (fun r => ((r.1 * r.2.1 : ℝ) : ℂ) * A₂ r) p)
          (iteratedFDeriv ℝ j (fun r => (((r.1 ^ 2 + r.2.1 ^ 2) * r.2.1 : ℝ) : ℂ) * A₃ r) p)
        have htri2 := norm_sub_le
          (iteratedFDeriv ℝ j (fun r => ((r.2.1 ^ 2 : ℝ) : ℂ) * A₁ r) p)
          (iteratedFDeriv ℝ j (fun r => ((r.1 * r.2.1 : ℝ) : ℂ) * A₂ r) p)
        have hcu : C_u * M = 64 * K_M * (C_A1 * M) + 64 * K_M * (C_A2 * M) + 64 * K_M * (C_A3 * M) := by
          dsimp only [C_u]; ring
        linarith only [htri1, htri2, b1, b2, b3, hcu]
    have h2 : ∀ p, ‖iteratedFDeriv ℝ j u₂ p‖ ≤ C_u * M :=
      hextend_BK u₂ (C_u * M) (by positivity) hu₂_cd (fun x y θ h => (hu_suppK x y θ h).2.1)
        (fun x y θ => (hu_per x y θ).2.1) j fun p hp => by
        dsimp only [u₂]
        have b3 := hmul_le6 (fun r : ℝ × ℝ × ℝ => -((r.2.1 : ℝ) : ℂ)) A₃ K_M (C_A3 * M) hKM_pos.le (mul_nonneg hCA3_pos.le hM)
          (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).neg hA3_cd p j hj
          (fun i hi => (hC_p4 i (hi.trans hj) p hp).trans hK_le.2.2.2.2.2.2.1) (fun i hi => hA3_bdd i (hi.trans hj) p)
        have hnn : 0 ≤ 64 * K_M * (C_A1 + C_A2) * M := by positivity
        have hcu : C_u * M = 64 * K_M * (C_A1 + C_A2) * M + 64 * K_M * (C_A3 * M) := by
          dsimp only [C_u]; ring
        linarith only [b3, hnn, hcu]
    have h3 : ∀ p, ‖iteratedFDeriv ℝ j u₃ p‖ ≤ C_u * M :=
      hextend_BK u₃ (C_u * M) (by positivity) hu₃_cd (fun x y θ h => (hu_suppK x y θ h).2.2)
        (fun x y θ => (hu_per x y θ).2.2) j fun p hp => by
        dsimp only [u₃]
        have hcd2 : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => (((1 / 2 : ℝ) * r.2.1 : ℝ) : ℂ) * A₂ r) :=
          (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).mul hA2_cd
        have hcd3 : ContDiff ℝ ∞ (fun r : ℝ × ℝ × ℝ => ((r.1 * r.2.1 : ℝ) : ℂ) * A₃ r) :=
          (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).mul hA3_cd
        change ‖iteratedFDeriv ℝ j ((fun r : ℝ × ℝ × ℝ => (((1 / 2 : ℝ) * r.2.1 : ℝ) : ℂ) * A₂ r) - (fun r => ((r.1 * r.2.1 : ℝ) : ℂ) * A₃ r)) p‖ ≤ _; rw [iteratedFDeriv_sub_apply (hcd2.contDiffAt.of_le (by simp)) (hcd3.contDiffAt.of_le (by simp))]
        have b2 := hmul_le6 (fun r : ℝ × ℝ × ℝ => (((1 / 2 : ℝ) * r.2.1 : ℝ) : ℂ)) A₂ K_M (C_A2 * M) hKM_pos.le (mul_nonneg hCA2_pos.le hM)
          (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))) hA2_cd p j hj
          (fun i hi => (hC_p5 i (hi.trans hj) p hp).trans hK_le.2.2.2.2.2.2.2.1) (fun i hi => hA2_bdd i (hi.trans hj) p)
        have b3 := hmul_le6 (fun r : ℝ × ℝ × ℝ => ((r.1 * r.2.1 : ℝ) : ℂ)) A₃ K_M (C_A3 * M) hKM_pos.le (mul_nonneg hCA3_pos.le hM)
          (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))) hA3_cd p j hj
          (fun i hi => (hC_p2 i (hi.trans hj) p hp).trans hK_le.2.2.2.2.1) (fun i hi => hA3_bdd i (hi.trans hj) p)
        have htri := norm_sub_le
          (iteratedFDeriv ℝ j (fun r : ℝ × ℝ × ℝ => (((1 / 2 : ℝ) * r.2.1 : ℝ) : ℂ) * A₂ r) p)
          (iteratedFDeriv ℝ j (fun r : ℝ × ℝ × ℝ => ((r.1 * r.2.1 : ℝ) : ℂ) * A₃ r) p)
        have hnn : 0 ≤ 64 * K_M * C_A1 * M := by positivity
        have hcu : C_u * M = 64 * K_M * C_A1 * M + 64 * K_M * (C_A2 * M) + 64 * K_M * (C_A3 * M) := by
          dsimp only [C_u]; ring
        linarith only [htri, b2, b3, hnn, hcu]
    intro p; exact ⟨h1 p, h2 p, h3 p⟩
  have hψ_bdd : ∀ j ≤ 5, ∀ p : ℝ × ℝ × ℝ,
      ‖iteratedFDeriv ℝ j ψp p‖ ≤ C_Ψ * M ∧ ‖iteratedFDeriv ℝ j ψm p‖ ≤ C_Ψ * M := by
    intro j hj
    have hψ_suppK : ∀ x y θ, (x ≤ -R_K ∨ R_K ≤ x ∨ y ≤ c_K ∨ C_K ≤ y) →
        ψp (x, y, θ) = 0 ∧ ψm (x, y, θ) = 0 := fun x y θ h =>
      hψ_supp x y θ (hbox_out h)
    have h1 : ∀ p, ‖iteratedFDeriv ℝ j ψp p‖ ≤ C_Ψ * M :=
      hextend_BK ψp (C_Ψ * M) (by positivity) hψp_cd (fun x y θ h => (hψ_suppK x y θ h).1) hψ_per.1 j fun p hp => by
        let vEM : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r => (r.2.1 ^ 2 - r.1 ^ 2, -2 * r.1 * r.2.1, -r.2.1)
        have hvEM_cd : ContDiff ℝ ∞ vEM :=
          (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_fst.pow 2)).prodMk
            (((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
              (contDiff_fst.comp contDiff_snd).neg)
        have hclm_cd : ContDiff ℝ ∞ (fun r => fderiv ℝ u₃ r (vEM r)) :=
          (hu₃_cd.fderiv_right (by simp) : ContDiff ℝ ∞ _).clm_apply hvEM_cd
        dsimp only [ψp]
        change ‖iteratedFDeriv ℝ j (u₁ - fun r => fderiv ℝ u₃ r (vEM r)) p‖ ≤ _; rw [iteratedFDeriv_sub_apply (hu₁_cd.contDiffAt.of_le (by simp)) (hclm_cd.contDiffAt.of_le (by simp))]
        have hbil := norm_iteratedFDeriv_clm_apply
          (hu₃_cd.fderiv_right (by simp) : ContDiff ℝ ∞ _) hvEM_cd p (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
        have hclm_le : ‖iteratedFDeriv ℝ j (fun r => fderiv ℝ u₃ r (vEM r)) p‖ ≤ 64 * K_M * (C_u * M) := by
          refine hbil.trans ?_
          calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (fderiv ℝ u₃) p‖ * ‖iteratedFDeriv ℝ (j - i) vEM p‖
              ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C_u * M) * K_M := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hfd_n : ‖iteratedFDeriv ℝ i (fderiv ℝ u₃) p‖ = ‖iteratedFDeriv ℝ (i + 1) u₃ p‖ := by
                  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
                rw [hfd_n]
                refine mul_le_mul (mul_le_mul_of_nonneg_left ((hu_bdd (i + 1) (by omega) p).2.2) (Nat.cast_nonneg _))
                  ((hC_vEM (j - i) (by omega) p hp).trans hK_le.2.2.2.2.2.2.2.2.1) (norm_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ j * (K_M * (C_u * M)) := by
                have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
                  exact_mod_cast Nat.sum_range_choose j
                calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C_u * M) * K_M
                    = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (K_M * (C_u * M)) := by
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
                  _ = (2 : ℝ) ^ j * (K_M * (C_u * M)) := by rw [hsum]
            _ ≤ 64 * K_M * (C_u * M) := by
                have hpow : (2 : ℝ) ^ j ≤ 64 := by
                  calc (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
                    _ = 64 := by norm_num
                rw [mul_assoc 64]
                exact mul_le_mul_of_nonneg_right hpow (show 0 ≤ K_M * (C_u * M) by positivity)
        have htri := norm_sub_le (iteratedFDeriv ℝ j u₁ p) (iteratedFDeriv ℝ j (fun r => fderiv ℝ u₃ r (vEM r)) p)
        have h1' := (hu_bdd j (by omega) p).1
        have hnn : 0 ≤ C_u * M := by positivity
        have hcψ : C_Ψ * M = C_u * M + 64 * K_M * (C_u * M) + C_u * M := by dsimp only [C_Ψ]; ring
        linarith only [htri, h1', hclm_le, hnn, hcψ]
    have h2 : ∀ p, ‖iteratedFDeriv ℝ j ψm p‖ ≤ C_Ψ * M :=
      hextend_BK ψm (C_Ψ * M) (by positivity) hψm_cd (fun x y θ h => (hψ_suppK x y θ h).2) hψ_per.2 j fun p hp => by
        let ev1 : ((ℝ × ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1, 0, 0)
        have hev1 : ‖ev1‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
          have h1 : ‖((1, 0, 0) : ℝ × ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
          calc ‖L (1, 0, 0)‖ ≤ ‖L‖ * ‖((1, 0, 0) : ℝ × ℝ × ℝ)‖ := L.le_opNorm _
            _ = 1 * ‖L‖ := by rw [h1]; ring
        dsimp only [ψm]
        change ‖iteratedFDeriv ℝ j (u₂ + (ev1 ∘ fderiv ℝ u₃)) p‖ ≤ _
        rw [iteratedFDeriv_add_apply (hu₂_cd.contDiffAt.of_le (by simp))
          ((ev1.contDiff.comp (hu₃_cd.fderiv_right (by simp) : ContDiff ℝ ∞ _)).contDiffAt.of_le (by simp))]
        have hcomp : ‖iteratedFDeriv ℝ j (ev1 ∘ fderiv ℝ u₃) p‖ ≤
            ‖ev1‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ u₃) p‖ :=
          ev1.norm_iteratedFDeriv_comp_left ((hu₃_cd.fderiv_right (by simp) : ContDiff ℝ ∞ _).contDiffAt) (by simp)
        have hfd_n : ‖iteratedFDeriv ℝ j (fderiv ℝ u₃) p‖ = ‖iteratedFDeriv ℝ (j + 1) u₃ p‖ := by
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hle2 : ‖iteratedFDeriv ℝ j (ev1 ∘ fderiv ℝ u₃) p‖ ≤ C_u * M := by
          calc ‖iteratedFDeriv ℝ j (ev1 ∘ fderiv ℝ u₃) p‖
              ≤ ‖ev1‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ u₃) p‖ := hcomp
            _ ≤ 1 * (C_u * M) := mul_le_mul hev1 (by rw [hfd_n]; exact (hu_bdd (j + 1) (by omega) p).2.2) (norm_nonneg _) zero_le_one
            _ = C_u * M := one_mul _
        have htri := norm_add_le (iteratedFDeriv ℝ j u₂ p) (iteratedFDeriv ℝ j (ev1 ∘ fderiv ℝ u₃) p)
        have h2' := (hu_bdd j (by omega) p).2.1
        have hnn : 0 ≤ 64 * K_M * C_u * M := by positivity
        have hcψ : C_Ψ * M = C_u * M + 64 * K_M * C_u * M + C_u * M := by dsimp only [C_Ψ]; ring
        linarith only [htri, h2', hle2, hnn, hcψ]
    intro p; exact ⟨h1 p, h2 p⟩
  -- Bound `ψmW` for `j ≤ 5` using `norm_iteratedFDeriv_comp_le`, then `Q = ∂_x (ψp - ψmW)` for `k ≤ 4`!
  have hψmW_per : ∀ x y θ : ℝ, ψmW (x, y, θ + Real.pi) = ψmW (x, y, θ) := by
    intro x y θ
    dsimp only [ψmW, iwasawaPullbackG]
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceDIte]
      have h1 : θ + Real.pi = θ + ((1 : ℤ) : ℝ) * Real.pi := by simp
      rw [h1, iwasawaRaw_add_zmul_pi]
    · simp only [hy, ↓reduceDIte]
  have hψmW_bdd : ∀ j ≤ 5, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j ψmW p‖ ≤ 120 * C_Ψ * K_M ^ 5 * M := by
    intro j hj
    refine hextend_BK ψmW (120 * C_Ψ * K_M ^ 5 * M) (by positivity) hψmW_cd hψmW_supp hψmW_per j fun p hp => ?_
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    have hp_pos : 0 < p.2.1 := lt_of_lt_of_le hc_K hp.2.1.1
    have hev : ψmW =ᶠ[nhds p] ψm ∘ weylIwasawa := by
      filter_upwards [hopen.mem_nhds hp_pos] with q hq
      dsimp only [ψmW, Function.comp_apply]
      rw [iwasawaPullbackG_weylG Ψm hq, hΨm_pb]
    rw [eventuallyEq_iteratedFDeriv hev _, ← iteratedFDerivWithin_of_isOpen j hopen hp_pos]
    have hcomp := norm_iteratedFDerivWithin_comp_le hψm_cd.contDiffOn hweyl_cdOn
      (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) uniqueDiffOn_univ hopen.uniqueDiffOn
      (Set.mapsTo_univ _ _) hp_pos
      (C := C_Ψ * M) (D := K_M)
      (fun i hi => by rw [iteratedFDerivWithin_univ]; exact (hψ_bdd i (hi.trans hj) _).2)
      (fun i hi1 hi2 => by
        rw [iteratedFDerivWithin_of_isOpen i hopen hp_pos]
        have h1 := (hC_weyl i (by omega) p hp).trans hK_le.2.2.2.2.2.2.2.2.2.1
        calc ‖iteratedFDeriv ℝ i weylIwasawa p‖ ≤ K_M := h1
          _ = K_M ^ 1 := (pow_one K_M).symm
          _ ≤ K_M ^ i := pow_le_pow_right₀ hKM1 hi1)
    refine hcomp.trans ?_
    have hfac : (j.factorial : ℝ) ≤ 120 := by
      have : j.factorial ≤ Nat.factorial 5 := Nat.factorial_le hj
      have h5 : Nat.factorial 5 = 120 := by decide
      rw [h5] at this; exact_mod_cast this
    have hpow : K_M ^ j ≤ K_M ^ 5 := pow_le_pow_right₀ hKM1 hj
    calc (j.factorial : ℝ) * (C_Ψ * M) * K_M ^ j
        ≤ 120 * (C_Ψ * M) * K_M ^ 5 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow (by positivity) (by positivity)
      _ = 120 * C_Ψ * K_M ^ 5 * M := by ring
  have hQ_bdd : ∀ k ≤ 4, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ k (iwasawaPullbackG Q) p‖ ≤ C_col * M := by
    intro k hk p
    rw [hQ_pb]
    let ev1 : ((ℝ × ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1, 0, 0)
    have hev1 : ‖ev1‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
      have h1 : ‖((1, 0, 0) : ℝ × ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      calc ‖L (1, 0, 0)‖ ≤ ‖L‖ * ‖((1, 0, 0) : ℝ × ℝ × ℝ)‖ := L.le_opNorm _
        _ = 1 * ‖L‖ := by rw [h1]; ring
    have hcomp : ‖iteratedFDeriv ℝ k (ev1 ∘ fderiv ℝ (fun q => ψp q - ψmW q)) p‖ ≤
        ‖ev1‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (fun q => ψp q - ψmW q)) p‖ :=
      ev1.norm_iteratedFDeriv_comp_left (((hψp_cd.sub hψmW_cd).fderiv_right (by simp) : ContDiff ℝ ∞ _).contDiffAt) (by simp)
    have hfd_n : ‖iteratedFDeriv ℝ k (fderiv ℝ (fun q => ψp q - ψmW q)) p‖ =
        ‖iteratedFDeriv ℝ (k + 1) (fun q => ψp q - ψmW q) p‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hsub : iteratedFDeriv ℝ (k + 1) (fun q => ψp q - ψmW q) p =
        iteratedFDeriv ℝ (k + 1) ψp p - iteratedFDeriv ℝ (k + 1) ψmW p :=
      iteratedFDeriv_sub_apply (f := ψp) (g := ψmW) (hψp_cd.contDiffAt.of_le (by simp)) (hψmW_cd.contDiffAt.of_le (by simp))
    change ‖iteratedFDeriv ℝ k (ev1 ∘ fderiv ℝ (fun q => ψp q - ψmW q)) p‖ ≤ C_col * M
    calc ‖iteratedFDeriv ℝ k (ev1 ∘ fderiv ℝ (fun q => ψp q - ψmW q)) p‖
        ≤ ‖ev1‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ (fun q => ψp q - ψmW q)) p‖ := hcomp
      _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) ψp p - iteratedFDeriv ℝ (k + 1) ψmW p‖ := by
          rw [hfd_n, hsub]; exact mul_le_mul_of_nonneg_right hev1 (norm_nonneg _)
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) ψp p‖ + ‖iteratedFDeriv ℝ (k + 1) ψmW p‖ := by
          rw [one_mul]; exact norm_sub_le _ _
      _ ≤ C_Ψ * M + 120 * C_Ψ * K_M ^ 5 * M :=
          add_le_add (hψ_bdd (k + 1) (by omega) p).1 (hψmW_bdd (k + 1) (by omega) p)
      _ = C_col * M := by dsimp [C_col]; ring
  refine ⟨Ψp, Ψm, Q, fun _ => rfl, hf_eq_sum, hQ_cd, hQ_supp, ?_, hQ_poincare, hQ_zero_int, hQ_bdd, hθ_indep⟩
  intro x y θ h; rw [hΨp_pb, hΨm_pb]; exact hψ_supp x y θ h

/-- **Proposition 4.1 (`prop_4_1_lift` — Zero-Horizontal-Mean Poincaré Lifting on `X`):**
    For every compact `K₀ ⊂ X`, there exist explicit strip constants `0 < c_K < C_K`, `0 < R_K`,
    `0 < C_lift` depending ONLY on `K₀` such that for every `F : SmoothCompactObs K₀` with `mF F = 0`,
    there exists a smooth compactly supported lift `Q : GroupG → ℂ` satisfying:
    1. `ContDiff ℝ ∞ (iwasawaPullbackG Q)` and support inside `|x| ≤ R_K, y ∈ [c_K, C_K]`;
    2. Exact Poincaré sum: `∑' γ : LatticeGamma, Q (gammaToG γ * g) = F.toFun (projX g)` for all `g`;
    3. Exact zero horizontal integral: `∫ x in (-R_K)..R_K, iwasawaPullbackG Q (x, y, θ) = 0` for all `y > 0, θ`;
    4. Exact `(h, d)` Fourier mode decay `β_h^{(d)}(y) = liftFourierMode Q R_K h d y`:
       - `liftFourierMode Q R_K 0 d y = 0` for all `d, y > 0`,
       - `y ∉ Set.Icc c_K C_K → liftFourierMode Q R_K h d y = 0`,
       - `‖liftFourierMode Q R_K h d y‖ ≤ C_lift * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 6 F`. -/
theorem prop_4_1_lift (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ (R_K c_K C_K C_lift : ℝ), 0 < R_K ∧ 0 < c_K ∧ c_K < C_K ∧ 0 < C_lift ∧
      ∀ (F : SmoothCompactObs K₀), mF F = 0 →
        ∃ Q : GroupG → ℂ,
          ContDiff ℝ ∞ (iwasawaPullbackG Q) ∧
          (∀ g : GroupG, ¬(|(gToH g).re| ≤ R_K ∧ c_K ≤ (gToH g).im ∧ (gToH g).im ≤ C_K) → Q g = 0) ∧
          (∀ g : GroupG, (∑' γ : LatticeGamma, Q (gammaToG γ * g)) = F.toFun (projX g)) ∧
          (∀ y θ : ℝ, 0 < y → ∫ x in (-R_K)..R_K, iwasawaPullbackG Q (x, y, θ) = 0) ∧
          (∀ d : ℤ, ∀ y : ℝ, 0 < y → liftFourierMode Q R_K 0 d y = 0) ∧
          (∀ h d : ℤ, ∀ y : ℝ, y ∉ Set.Icc c_K C_K → liftFourierMode Q R_K h d y = 0) ∧
          (∀ h d : ℤ, ∀ y : ℝ,
            ‖liftFourierMode Q R_K h d y‖ ≤
              C_lift * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 6 F) := by
  obtain ⟨R₀, c₁, c₂, hR₀, hc₁, hc₁₂, χ, hχ_cd, hχ_supp, hχ_sum⟩ :=
    exists_box_partition_of_isCompact K₀ hK₀
  obtain ⟨R_K, c_K, C_K, C_col, hR_K, hc_K, hcK_lt, hC_col, hcollapse⟩ :=
    unipotent_collapse_box R₀ c₁ c₂ hR₀ hc₁ hc₁₂
  obtain ⟨C_F, hCF_pos, hCF⟩ := norm_iteratedFDeriv_iwasawaPullback_le K₀ c₁ c₂ hc₁ hc₁₂ 6
  -- Uniform `C^6` bound on `χ` (independent of `F`!)
  let χpb : ℝ × ℝ × ℝ → ℂ := iwasawaPullbackG (fun g => (χ g : ℂ))
  have hχ_per : ∀ x y θ : ℝ, χpb (x, y, θ + Real.pi) = χpb (x, y, θ) := fun x y θ => by
    dsimp only [χpb, iwasawaPullbackG]
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceDIte]
      rw [show θ + Real.pi = θ + ((1 : ℤ) : ℝ) * Real.pi by simp, iwasawaRaw_add_zmul_pi]
    · simp only [hy, ↓reduceDIte]
  have hχ_bdd_ex : ∃ C_χ > 0, ∀ j ≤ 6, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j χpb p‖ ≤ C_χ := by
    let B₀ : Set (ℝ × ℝ × ℝ) := Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi
    have hB₀ : IsCompact B₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hj : ∀ j : ℕ, ∃ Mj > 0, ∀ p : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ j χpb p‖ ≤ Mj := fun j => by
      obtain ⟨B, hB⟩ := hB₀.exists_bound_of_continuousOn (hχ_cd.continuous_iteratedFDeriv (by simp)).continuousOn
      refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ⟨x, y, θ⟩ => ?_⟩
      by_cases hbox : -R₀ ≤ x ∧ x ≤ R₀ ∧ c₁ ≤ y ∧ y ≤ c₂
      · set m : ℤ := ⌊θ / Real.pi⌋
        set θ' : ℝ := θ - (m : ℝ) * Real.pi
        have hθ'0 : 0 ≤ θ' := by
          have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi)); dsimp [θ']; linarith
        have hθ'pi : θ' ≤ Real.pi := by
          have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi)); dsimp [θ']; linarith
        have hper_z : ∀ (n : ℤ) (qx qy qθ : ℝ), χpb (qx, qy, qθ + (n : ℝ) * Real.pi) = χpb (qx, qy, qθ) := by
          intro n
          induction n using Int.induction_on with
          | zero => intro _ _ _; simp
          | succ r ih =>
            intro qx qy qθ
            rw [show qθ + (((r : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (qθ + ((r : ℤ) : ℝ) * Real.pi) + Real.pi by push_cast; ring,
              hχ_per, ih]
          | pred r ih =>
            intro qx qy qθ
            rw [← hχ_per, show qθ + ((-(r : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi =
              qθ + ((-(r : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring, ih]
        have hshift : χpb = fun r => χpb (r + (0, 0, -(m : ℝ) * Real.pi)) := funext fun ⟨qx, qy, qθ⟩ => by
          simpa [Prod.mk_add_mk] using (hper_z (-m) qx qy qθ).symm
        have heq : iteratedFDeriv ℝ j χpb (x, y, θ) = iteratedFDeriv ℝ j χpb (x, y, θ') := by
          conv_lhs => rw [hshift]
          have hc := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := χpb) j (0, 0, -(m : ℝ) * Real.pi) (x, y, θ)
          convert hc using 2; ext <;> simp [θ', sub_eq_add_neg]
        rw [heq]
        exact (hB (x, y, θ') ⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2⟩, ⟨hθ'0, hθ'pi⟩⟩).trans (le_max_right _ _)
      · have ho : x < -R₀ ∨ R₀ < x ∨ y < c₁ ∨ c₂ < y := by
          by_contra hall; push Not at hall; exact hbox ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
        have hev : χpb =ᶠ[nhds (x, y, θ)] fun _ => (0 : ℂ) := by
          rcases ho with h1 | h1 | h1 | h1
          · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1] with r hr
            exact hχ_supp r.1 r.2.1 r.2.2 (Or.inl hr.le)
          · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with r hr
            exact hχ_supp r.1 r.2.1 r.2.2 (Or.inr (Or.inl hr.le))
          · filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds h1] with r hr
            exact hχ_supp r.1 r.2.1 r.2.2 (Or.inr (Or.inr (Or.inl hr.le)))
          · filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds h1] with r hr
            exact hχ_supp r.1 r.2.1 r.2.2 (Or.inr (Or.inr (Or.inr hr.le)))
        rw [eventuallyEq_iteratedFDeriv hev j]
        rcases j with _ | j'
        · simp [norm_iteratedFDeriv_zero]
        · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j') 0, Pi.zero_apply, norm_zero]; positivity
    choose Mj hMj_pos hMj using hj
    refine ⟨1 + ∑ j ∈ Finset.range 7, Mj j, by
      have : 0 ≤ ∑ j ∈ Finset.range 7, Mj j := Finset.sum_nonneg fun j _ => (hMj_pos j).le
      linarith, fun j hj p => ?_⟩
    have h1 := hMj j p
    have h2 : Mj j ≤ ∑ i ∈ Finset.range 7, Mj i :=
      Finset.single_le_sum (fun i _ => (hMj_pos i).le) (Finset.mem_range.mpr (by omega))
    linarith
  obtain ⟨C_χ, hCχ_pos, hCχ⟩ := hχ_bdd_ex
  set C_lift : ℝ := 8 * R_K * C_col * (64 * C_χ * C_F)
  refine ⟨R_K, c_K, C_K, C_lift, hR_K, hc_K, hcK_lt, by positivity, fun F hmF => ?_⟩
  let f₀ : GroupG → ℂ := fun g => ((χ g : ℝ) : ℂ) * F.toFun (projX g)
  have hf₀_pb : iwasawaPullbackG f₀ = fun p => χpb p * iwasawaPullback F.toFun p := by
    funext ⟨x, y, θ⟩
    by_cases hy : 0 < y <;> simp [hy, f₀, χpb, iwasawaPullbackG, iwasawaPullback]
  have hf₀_supp : ∀ x y θ : ℝ, (x ≤ -R₀ ∨ R₀ ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
      iwasawaPullbackG f₀ (x, y, θ) = 0 := by
    intro x y θ h; rw [hf₀_pb]; dsimp only [χpb]; rw [hχ_supp x y θ h, zero_mul]
  have hf₀_cd : ContDiff ℝ ∞ (iwasawaPullbackG f₀) := by
    rw [hf₀_pb, contDiff_iff_contDiffAt]
    intro p₀
    by_cases hy : c₁ / 2 < p₀.2.1
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      exact hχ_cd.contDiffAt.mul (F.smooth.contDiffAt (hopen.mem_nhds (lt_trans (half_pos hc₁) hy)))
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 < c₁} :=
        isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
      have hev : (fun p => χpb p * iwasawaPullback F.toFun p) =ᶠ[nhds p₀] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds (by linarith : p₀.2.1 < c₁)] with p hp
        dsimp only [χpb]; rw [hχ_supp p.1 p.2.1 p.2.2 (Or.inr (Or.inr (Or.inl hp.le))), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf₀_sum : ∀ g : GroupG, (∑' γ : LatticeGamma, f₀ (gammaToG γ * g)) = F.toFun (projX g) := by
    intro g
    have hproj : ∀ γ : LatticeGamma, projX (gammaToG γ * g) = projX g := fun γ =>
      Quot.sound ⟨γ⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    by_cases hF0 : F.toFun (projX g) = 0
    · have heq : (fun γ : LatticeGamma => f₀ (gammaToG γ * g)) = fun _ => 0 := by
        funext γ; dsimp only [f₀]; rw [hproj, hF0, mul_zero]
      rw [heq, tsum_zero, hF0]
    · have hgK : projX g ∈ K₀ := F.support_subset (subset_closure hF0)
      have heq : (fun γ : LatticeGamma => f₀ (gammaToG γ * g)) =
          fun γ => ((χ (gammaToG γ * g) : ℝ) : ℂ) * F.toFun (projX g) := by
        funext γ; dsimp only [f₀]; rw [hproj]
      rw [heq, tsum_mul_right]
      have hfin := finite_gamma_in_box R₀ c₁ c₂ hR₀ hc₁ g
      have hcast : (∑' γ : LatticeGamma, ((χ (gammaToG γ * g) : ℝ) : ℂ)) =
          ((∑' γ : LatticeGamma, χ (gammaToG γ * g) : ℝ) : ℂ) := by
        have hzero : ∀ γ ∉ hfin.toFinset, χ (gammaToG γ * g) = 0 := fun γ hγ => by
          have hnot : ¬(|(gToH (gammaToG γ * g)).re| ≤ R₀ ∧ c₁ ≤ (gToH (gammaToG γ * g)).im ∧
              (gToH (gammaToG γ * g)).im ≤ c₂) := fun hm => hγ (hfin.mem_toFinset.mpr hm)
          have hpb := ofIwasawa_iwasawaPullbackG (fun h => (χ h : ℂ)) (gammaToG γ * g)
          have hor : (gToH (gammaToG γ * g)).re ≤ -R₀ ∨ R₀ ≤ (gToH (gammaToG γ * g)).re ∨
              (gToH (gammaToG γ * g)).im ≤ c₁ ∨ c₂ ≤ (gToH (gammaToG γ * g)).im := by
            by_contra hall; push Not at hall; exact hnot ⟨abs_le.mpr ⟨hall.1.le, hall.2.1.le⟩, hall.2.2.1.le, hall.2.2.2.le⟩
          have h0 : ((χ (gammaToG γ * g) : ℝ) : ℂ) = 0 := by rw [← hpb]; exact hχ_supp _ _ _ hor
          exact_mod_cast h0
        rw [tsum_eq_sum (s := hfin.toFinset) fun γ hγ => by simp [hzero γ hγ],
          tsum_eq_sum (s := hfin.toFinset) hzero, Complex.ofReal_sum]
      rw [hcast, hχ_sum g hgK, Complex.ofReal_one, one_mul]
  have hf₀_int : (∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
      ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f₀ (x, y, θ)) = 0 := by
    have hsupp_g : ∀ g : GroupG, ¬(|(gToH g).re| ≤ R₀ ∧ c₁ ≤ (gToH g).im ∧ (gToH g).im ≤ c₂) → f₀ g = 0 := by
      intro g hg
      rw [← ofIwasawa_iwasawaPullbackG f₀ g]
      apply hf₀_supp
      by_contra hall; push Not at hall
      exact hg ⟨abs_le.mpr ⟨hall.1.le, hall.2.1.le⟩, hall.2.2.1.le, hall.2.2.2.le⟩
    rw [poincare_unfolding_box F f₀ R₀ c₁ c₂ hR₀ hc₁ hc₁₂ hf₀_cd.continuous hsupp_g hf₀_sum, hmF, mul_zero]
  have hf₀_bdd : ∀ k ≤ 6, ∀ p : ℝ × ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (iwasawaPullbackG f₀) p‖ ≤ (64 * C_χ * C_F) * normC K₀ 6 F := by
    intro k hk p
    rw [hf₀_pb]
    by_cases hy : c₁ ≤ p.2.1 ∧ p.2.1 ≤ c₂
    · have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have hp_pos : 0 < p.2.1 := lt_of_lt_of_le hc₁ hy.1
      rw [← iteratedFDerivWithin_of_isOpen k hopen hp_pos]
      have hle := norm_iteratedFDerivWithin_mul_le hχ_cd.contDiffOn F.smooth hopen.uniqueDiffOn hp_pos
        (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      refine hle.trans ?_
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i χpb {q | 0 < q.2.1} p‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (iwasawaPullback F.toFun) {q | 0 < q.2.1} p‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_χ * (C_F * normC K₀ 6 F) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen i hopen hp_pos, iteratedFDerivWithin_of_isOpen (k - i) hopen hp_pos]
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hCχ i (hi_le.trans hk) p) (Nat.cast_nonneg _))
              (hCF (k - i) (by omega) F p hy.1 hy.2) (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ k * (C_χ * C_F * normC K₀ 6 F) := by
            have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C_χ * (C_F * normC K₀ 6 F)
                = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (C_χ * C_F * normC K₀ 6 F) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
              _ = (2 : ℝ) ^ k * (C_χ * C_F * normC K₀ 6 F) := by rw [hsum]
        _ ≤ (64 * C_χ * C_F) * normC K₀ 6 F := by
            have hpow : (2 : ℝ) ^ k ≤ 64 := by
              calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) hk
                _ = 64 := by norm_num
            have hnn : 0 ≤ C_χ * C_F * normC K₀ 6 F :=
              mul_nonneg (mul_nonneg hCχ_pos.le hCF_pos.le) (RealSpectralBridge.normC_nonneg K₀ 6 F)
            nlinarith
    · have ho : p.2.1 < c₁ ∨ c₂ < p.2.1 := by by_contra hall; push Not at hall; exact hy ⟨hall.1, hall.2⟩
      have hev : (fun r => χpb r * iwasawaPullback F.toFun r) =ᶠ[nhds p] fun _ => (0 : ℂ) := by
        rcases ho with h1 | h1
        · filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds h1] with r hr
          dsimp only [χpb]; rw [hχ_supp r.1 r.2.1 r.2.2 (Or.inr (Or.inr (Or.inl hr.le))), zero_mul]
        · filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds h1] with r hr
          dsimp only [χpb]; rw [hχ_supp r.1 r.2.1 r.2.2 (Or.inr (Or.inr (Or.inr hr.le))), zero_mul]
      rw [eventuallyEq_iteratedFDeriv hev k]
      have hnn : 0 ≤ (64 * C_χ * C_F) * normC K₀ 6 F :=
        mul_nonneg (by positivity) (RealSpectralBridge.normC_nonneg K₀ 6 F)
      rcases k with _ | k'
      · simpa [norm_iteratedFDeriv_zero] using hnn
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k') 0, Pi.zero_apply, norm_zero]; exact hnn
  have hM_nn : 0 ≤ (64 * C_χ * C_F) * normC K₀ 6 F :=
    mul_nonneg (by positivity) (RealSpectralBridge.normC_nonneg K₀ 6 F)
  obtain ⟨_, _, Q, _, _, hQ_cd, hQ_supp, _, hQ_poinc, hQ_zero, hQ_bdd, _⟩ :=
    hcollapse f₀ ((64 * C_χ * C_F) * normC K₀ 6 F) hM_nn hf₀_cd hf₀_supp hf₀_int hf₀_bdd
  have hQ_per : ∀ x y θ : ℝ, iwasawaPullbackG Q (x, y, θ + Real.pi) = iwasawaPullbackG Q (x, y, θ) := by
    intro x y θ
    unfold iwasawaPullbackG
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceDIte]
      rw [show θ + Real.pi = θ + ((1 : ℤ) : ℝ) * Real.pi by simp, iwasawaRaw_add_zmul_pi]
    · simp only [hy, ↓reduceDIte]
  refine ⟨Q, hQ_cd, ?_, ?_, hQ_zero, ?_, ?_, ?_⟩
  · intro g hg
    rw [← ofIwasawa_iwasawaPullbackG Q g]
    apply hQ_supp
    by_contra hall; push Not at hall
    exact hg ⟨abs_le.mpr ⟨hall.1.le, hall.2.1.le⟩, hall.2.2.1.le, hall.2.2.2.le⟩
  · intro g; rw [hQ_poinc g, hf₀_sum g]
  · intro d y hy
    unfold liftFourierMode
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    simp_rw [hQ_zero y _ hy, zero_mul, intervalIntegral.integral_zero, mul_zero]
  · intro h d y hy
    unfold liftFourierMode
    have hor : y ≤ c_K ∨ C_K ≤ y := by
      by_contra hall; push Not at hall; exact hy ⟨hall.1.le, hall.2.le⟩
    have hz : ∀ x θ : ℝ, iwasawaPullbackG Q (x, y, θ) = 0 := fun x θ =>
      hQ_supp x y θ (Or.inr (Or.inr hor))
    simp [hz]
  · intro h d y
    have hdec := liftFourierMode_decay hR_K (mul_nonneg hC_col.le hM_nn) hQ_cd
      (fun x y' θ hx => hQ_supp x y' θ (Or.elim hx Or.inl (fun h1 => Or.inr (Or.inl h1))))
      hQ_per hQ_bdd h d y
    refine hdec.trans (le_of_eq ?_)
    dsimp only [C_lift]; ring

end Prop41

end EffectiveQUE.RealObjects.RealPropLift



