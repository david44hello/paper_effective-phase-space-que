-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.UnipotentUnfolding
public import EffectiveQUE.RealSpectralBridge
public import EffectiveQUE.RealCasimirBridge
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
# Proposition 4.1 (Zero-Horizontal-Mean Poincaré Lifting), Lemma 7.2 Dyadic Shells,
# and Strip-Covering Multiplicity Bounds

Provides the strip-covering multiplicity and dyadic-shell foundations for:
1. `strip_covering_bound` and `strip_pointwise_multiplicity` (`[Tho26, §2.2]`): exact `1 + 4 / (a * Y)`
   finite multiplicity and strip-covering bounds for `Γ_∞ \ Γ` on `ℍ`.
2. `prop_4_1_lift` (Proposition 4.1): linear compactly supported lift `Q : GroupG → ℂ` for every
   `F : SmoothCompactObs K₀` with `mF F = 0`, satisfying `∑'_γ Q(γ g) = F(projX g)`, exact zero
   horizontal integral `∫ x, Q(n(x) a(y) k(θ)) dx = 0`, support in a fixed strip `[c_K₀, C_K₀]`,
   and Fourier-mode decay `‖β_h^{(d)}(y)‖ ≤ C_lift (1 + |h|)⁻² (1 + |d|)⁻² ‖F‖_{C^6(K₀)}`.
3. Lemma 7.2 smooth dyadic shells (`anchor_v0`, `shell_C1`, `shell_v`, `shell_CD`) and the
   exact `q = 2^{j-1}` dyadic scaling decomposition `v_j - (1/2) v_{j-1} = P β^+ + P β^-`
   (eq. (C.7)).
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealPropLift

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory EffectiveQUE

/-! ### 1. Iwasawa Projection `gToH`, `PSL(2, ℤ)` Action, `Γ_∞ \ Γ`, and Strip-Covering Bounds -/

private lemma sl_coe_mul (A B : SL(2, ℝ)) :
    ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) := rfl

private lemma sl_coe_one :
    ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := rfl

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

private lemma center_SL2Z_eq_pm_one (Z : SL(2, ℤ)) (hZ : Z ∈ Subgroup.center SL(2, ℤ)) :
    Z = 1 ∨ Z = -1 := by
  have hR := center_SL2R_eq_pm_one (slZToSLR Z) (slZToSLR_maps_center Z hZ)
  rcases hR with h1 | h1
  · left; apply Subtype.ext; ext i j
    have hR' : ((Z : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
      have := congr_fun (congr_fun (congr_arg Subtype.val h1) i) j
      fin_cases i <;> fin_cases j <;> simpa [slZToSLR] using this
    exact Int.cast_inj.mp hR'
  · right; apply Subtype.ext; ext i j
    have hR' : ((Z : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) = (((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
      have := congr_fun (congr_fun (congr_arg Subtype.val h1) i) j
      fin_cases i <;> fin_cases j <;> simpa [slZToSLR] using this
    exact Int.cast_inj.mp hR'

/-- Left action of `G = PSL(2, ℝ)` on `ℍ` via `SL(2, ℝ)` Möbius transformations. -/
noncomputable def pslRSmul (g : GroupG) (z : ℍ) : ℍ :=
  Quotient.liftOn' g (fun A : SL(2, ℝ) => A • z) fun A B h => by
    have hmem : A⁻¹ * B ∈ Subgroup.center SL(2, ℝ) := QuotientGroup.leftRel_apply.mp h
    rcases center_SL2R_eq_pm_one _ hmem with h1 | h1
    · have hAB : B = A := by rw [← mul_one A, ← h1, mul_inv_cancel_left]
      rw [hAB]
    · have hAB : B = -A := by
        have : A * (A⁻¹ * B) = A * (-1) := congr_arg (A * ·) h1
        simpa using this
      rw [hAB]
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg,
        RingHom.id_apply, Algebra.algebraMap_self]
      have h1' : -((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) + -((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) =
          -(((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) := by ring
      have h2' : -((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) + -((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
          -(((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by ring
      rw [h1', h2', neg_div_neg_eq]

/-- Left action of `Γ = PSL(2, ℤ)` on `ℍ`. -/
noncomputable def pslSmul (γ : LatticeGamma) (z : ℍ) : ℍ :=
  pslRSmul (gammaToG γ) z

lemma pslRSmul_toG (A : SL(2, ℝ)) (z : ℍ) : pslRSmul (toG A) z = A • z := rfl

lemma pslSmul_mk (γ : SL(2, ℤ)) (z : ℍ) : pslSmul (QuotientGroup.mk γ) z = γ • z := by
  change (slZToSLR γ) • z = γ • z
  rfl

lemma pslRSmul_one (z : ℍ) : pslRSmul 1 z = z := by
  change (1 : SL(2, ℝ)) • z = z
  exact one_smul _ _

lemma pslRSmul_mul (g₁ g₂ : GroupG) (z : ℍ) :
    pslRSmul (g₁ * g₂) z = pslRSmul g₁ (pslRSmul g₂ z) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g₁
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g₂
  change (A * B) • z = A • (B • z)
  exact mul_smul A B z

lemma pslSmul_one (z : ℍ) : pslSmul 1 z = z := by
  unfold pslSmul; rw [map_one, pslRSmul_one]

lemma pslSmul_mul (γ₁ γ₂ : LatticeGamma) (z : ℍ) :
    pslSmul (γ₁ * γ₂) z = pslSmul γ₁ (pslSmul γ₂ z) := by
  unfold pslSmul; rw [map_mul, pslRSmul_mul]

/-- Canonical projection `G = PSL(2, ℝ) → ℍ`, `g ↦ g • i`. -/
noncomputable def gToH (g : GroupG) : ℍ := pslRSmul g UpperHalfPlane.I

lemma gToH_mul (g₁ g₂ : GroupG) : gToH (g₁ * g₂) = pslRSmul g₁ (gToH g₂) :=
  pslRSmul_mul g₁ g₂ UpperHalfPlane.I

lemma gToH_gamma_mul (γ : LatticeGamma) (g : GroupG) :
    gToH (gammaToG γ * g) = pslSmul γ (gToH g) :=
  gToH_mul (gammaToG γ) g

lemma slK_smul_I (θ : ℝ) : slK θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [UpperHalfPlane.coe_I, UpperHalfPlane.num, UpperHalfPlane.denom, slK,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, RingHom.id_apply,
    Algebra.algebraMap_self, Complex.ofReal_neg, Complex.ofReal_sin, Complex.ofReal_cos]
  have hne : (-(Complex.sin θ) * Complex.I + Complex.cos θ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero,
      Complex.cos_ofReal_re, zero_add, Complex.zero_re,
      Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.cos_ofReal_im, add_zero,
      Complex.zero_im, neg_zero] at hre him
    have h1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [div_eq_iff hne]
  ring_nf
  simp [Complex.I_sq]

lemma slA_smul_I (y : ℝ) (hy : 0 < y) :
    slA y hy • UpperHalfPlane.I = ⟨⟨0, y⟩, hy⟩ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [UpperHalfPlane.coe_I, slA,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RingHom.id_apply,
    Algebra.algebraMap_self, Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_inv]
  rw [div_inv_eq_mul]
  apply Complex.ext <;> simp [Real.mul_self_sqrt hy.le]

lemma slN_smul (x : ℝ) (z : ℍ) :
    slN x • z = ⟨⟨z.re + x, z.im⟩, z.im_pos⟩ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, slN,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, RingHom.id_apply,
    Algebra.algebraMap_self, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_add, div_one]
  apply Complex.ext <;> simp

lemma gToH_iwasawaRaw (z : ℍ) (θ : ℝ) : gToH (iwasawaRaw z θ) = z := by
  unfold gToH iwasawaRaw
  rw [pslRSmul_toG, mul_smul, mul_smul, slK_smul_I, slA_smul_I, slN_smul]
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp

lemma gToH_iwasawaG (z : ℍ) (θ : AddCircle Real.pi) : gToH (iwasawaG z θ) = z := by
  refine Quotient.inductionOn' θ fun t => gToH_iwasawaRaw z t

lemma continuous_gToH : Continuous gToH := by
  rw [continuous_coinduced_dom]
  change Continuous (fun A : SL(2, ℝ) => A • UpperHalfPlane.I)
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have hcont_entry : ∀ i j : Fin 2, Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have heq : (fun A : SL(2, ℝ) => ((A • UpperHalfPlane.I : ℍ) : ℂ)) =
      fun A : SL(2, ℝ) =>
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * Complex.I + ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I + ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by
    funext A
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp
  change Continuous (fun A : SL(2, ℝ) => ((A • UpperHalfPlane.I : ℍ) : ℂ))
  rw [heq]
  refine Continuous.div
    (((Complex.continuous_ofReal.comp (hcont_entry 0 0)).mul continuous_const).add
      (Complex.continuous_ofReal.comp (hcont_entry 0 1)))
    (((Complex.continuous_ofReal.comp (hcont_entry 1 0)).mul continuous_const).add
      (Complex.continuous_ofReal.comp (hcont_entry 1 1)))
    fun A => ?_
  intro h0
  have hre := congr_arg Complex.re h0
  have him := congr_arg Complex.im h0
  simp at hre him
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    have := A.prop; rwa [Matrix.det_fin_two] at this
  rw [hre, him] at hdet; norm_num at hdet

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

/-- `projX : GroupG → PhaseSpaceX` is an open map. -/
lemma isOpenMap_projX : IsOpenMap projX := by
  intro U hU
  change IsOpen (projX ⁻¹' (projX '' U))
  have hpre : projX ⁻¹' (projX '' U) = ⋃ γ : LatticeGamma, (fun g : GroupG => gammaToG γ * g) ⁻¹' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨g', hg', hrel⟩
      rcases gammaLeftRel_of_projX_eq hrel with ⟨γ, hγ⟩
      refine ⟨γ⁻¹, ?_⟩
      simpa [← hγ, ← mul_assoc, ← map_mul] using hg'
    · rintro ⟨γ, hγ⟩
      exact ⟨gammaToG γ * g, hγ, Quot.sound ⟨γ⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
  rw [hpre]
  exact isOpen_iUnion fun γ => hU.preimage (continuous_const.mul continuous_id)

/-! #### Explicit Left Action of `SL(2, ℝ)` on Iwasawa Coordinates -/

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

/-- Angle shift `φ(A, z)` in `A · n(x) a(y) k(θ) = n(Re(A•z)) a(Im(A•z)) k(φ(A, z) + θ)`. -/
noncomputable def iwasawaAngle (A : SL(2, ℝ)) (z : ℍ) : ℝ :=
  let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  Complex.arg (((c * z.re + d : ℝ) : ℂ) - ((c * z.im : ℝ) : ℂ) * Complex.I)

private lemma slK_add' (φ θ : ℝ) : slK φ * slK θ = slK (φ + θ) := by
  apply Subtype.ext; ext i j
  rw [sl_coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Exact left action of `SL(2, ℝ)` in Iwasawa coordinates: `A` acts on `z` by Möbius
    transformation and shifts `θ` by `iwasawaAngle A z` (independent of `θ`). -/
lemma toG_mul_iwasawaRaw (A : SL(2, ℝ)) (z : ℍ) (θ : ℝ) :
    toG A * iwasawaRaw z θ = iwasawaRaw (A • z) (iwasawaAngle A z + θ) := by
  unfold iwasawaRaw toG
  rw [← QuotientGroup.mk_mul]
  congr 1
  let M : SL(2, ℝ) := A * (slN z.re * slA z.im z.im_pos)
  have hM_mul : A * (slN z.re * slA z.im z.im_pos * slK θ) = M * slK θ := by
    simp [M, mul_assoc]
  rw [hM_mul]
  set a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set x := z.re
  set y := z.im
  have hy : 0 < y := z.im_pos
  have hsqy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsqy2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have hM00 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a * Real.sqrt y := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ) * ((slN x : Matrix (Fin 2) (Fin 2) ℝ) *
      (slA y hy : Matrix (Fin 2) (Fin 2) ℝ))) 0 0 = _
    simp [slN, slA, Matrix.mul_apply, Fin.sum_univ_two, a]
  have hM01 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (a * x + b) * (Real.sqrt y)⁻¹ := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ) * ((slN x : Matrix (Fin 2) (Fin 2) ℝ) *
      (slA y hy : Matrix (Fin 2) (Fin 2) ℝ))) 0 1 = _
    simp [slN, slA, Matrix.mul_apply, Fin.sum_univ_two, a, b]; ring
  have hM10 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c * Real.sqrt y := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ) * ((slN x : Matrix (Fin 2) (Fin 2) ℝ) *
      (slA y hy : Matrix (Fin 2) (Fin 2) ℝ))) 1 0 = _
    simp [slN, slA, Matrix.mul_apply, Fin.sum_univ_two, c]
  have hM11 : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (c * x + d) * (Real.sqrt y)⁻¹ := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ) * ((slN x : Matrix (Fin 2) (Fin 2) ℝ) *
      (slA y hy : Matrix (Fin 2) (Fin 2) ℝ))) 1 1 = _
    simp [slN, slA, Matrix.mul_apply, Fin.sum_univ_two, c, d]; ring
  set wC : ℂ := ((c * x + d : ℝ) : ℂ) - ((c * y : ℝ) : ℂ) * Complex.I
  have hnormSq_wC : Complex.normSq wC = (c * x + d) ^ 2 + (c * y) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [wC, sq]
  have hdenom_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 =
      ((c * x + d) ^ 2 + (c * y) ^ 2) / y := by
    rw [hM10, hM11]
    have hsq2' : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    rw [mul_pow, mul_pow, inv_pow, hsq2']
    field_simp [hy.ne']
    ring
  have hdenom_pos : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := by
    have hdet : a * d - b * c = 1 := by have := A.prop; rwa [Matrix.det_fin_two] at this
    by_contra h
    have h0 : (c * x + d) ^ 2 + (c * y) ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
    have hcy : c * y = 0 := by nlinarith
    have hc : c = 0 := (mul_eq_zero.mp hcy).resolve_right hy.ne'
    have hd : d = 0 := by rw [hc, zero_mul, zero_add] at h0; nlinarith
    rw [hc, hd] at hdet; norm_num at hdet
  have hwC_norm : ‖wC‖ = Real.sqrt ((c * x + d) ^ 2 + (c * y) ^ 2) := by
    rw [Complex.norm_def, hnormSq_wC]
  have hwC_ne : wC ≠ 0 := by
    rw [← norm_ne_zero_iff, hwC_norm]
    exact (Real.sqrt_pos.mpr hdenom_pos).ne'
  have hsqrt_M : Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) =
      Real.sqrt ((c * x + d) ^ 2 + (c * y) ^ 2) / Real.sqrt y := by
    rw [hdenom_eq, Real.sqrt_div hdenom_pos.le]
  have hcos : Real.cos (iwasawaAngle A z) = (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
      Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
    change Real.cos (Complex.arg wC) = _
    rw [Complex.cos_arg hwC_ne, hwC_norm, hsqrt_M, hM11]
    have hre : wC.re = c * x + d := by simp [wC]
    rw [hre]
    field_simp [hsqy, (Real.sqrt_pos.mpr hdenom_pos).ne']
  have hsin : Real.sin (iwasawaAngle A z) = -(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
      Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
    change Real.sin (Complex.arg wC) = _
    rw [Complex.sin_arg, hwC_norm, hsqrt_M, hM10]
    have him : wC.im = -(c * y) := by simp [wC]
    rw [him]
    field_simp [hsqy, (Real.sqrt_pos.mpr hdenom_pos).ne']
    have hsq2' : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    rw [hsq2']
  have hM_iw := sl2_iwasawa_from_trig M (iwasawaAngle A z) hcos hsin
  have hAz_im : (A • z).im = ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)⁻¹ := by
    rw [hdenom_eq, inv_div]
    have hAz_coe : ((A • z : ℍ) : ℂ) =
        (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ))) := by
      rw [UpperHalfPlane.specialLinearGroup_apply]
      simp [a, b, c, d]
    have hdet : a * d - b * c = 1 := by have := A.prop; rwa [Matrix.det_fin_two] at this
    rw [← UpperHalfPlane.coe_im, hAz_coe, Complex.div_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, x, y]
    have hnum : a * z.im * (c * z.re + d) - (a * z.re + b) * (c * z.im) = z.im := by
      linear_combination z.im * hdet
    have hden : (c * z.re + d) * (c * z.re + d) + c * z.im * (c * z.im) =
        (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by ring
    rw [← sub_div, hnum, hden]
  have hAz_re : (A • z).re = ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
      ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) := by
    have hnum_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
        (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        (a * c * y ^ 2 + (a * x + b) * (c * x + d)) / y := by
      rw [hM00, hM10, hM01, hM11]
      have hsq2' : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
      calc a * Real.sqrt y * (c * Real.sqrt y) + (a * x + b) * (Real.sqrt y)⁻¹ * ((c * x + d) * (Real.sqrt y)⁻¹)
          = a * c * Real.sqrt y ^ 2 + (a * x + b) * (c * x + d) * (Real.sqrt y ^ 2)⁻¹ := by ring
        _ = a * c * y + (a * x + b) * (c * x + d) * y⁻¹ := by rw [hsq2']
        _ = (a * c * y ^ 2 + (a * x + b) * (c * x + d)) / y := by field_simp [hy.ne']
    rw [hnum_eq, hdenom_eq, div_div_div_cancel_right₀ hy.ne']
    have hAz_coe : ((A • z : ℍ) : ℂ) =
        (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ))) := by
      rw [UpperHalfPlane.specialLinearGroup_apply]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, a, b, c, d]
    rw [← UpperHalfPlane.coe_re, hAz_coe, Complex.div_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, x, y]
    ring
  have hM_eq : slN (A • z).re * slA (A • z).im (A • z).im_pos * slK (iwasawaAngle A z) = M := by
    have h1 : slA (A • z).im (A • z).im_pos =
        slA ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)⁻¹
          (inv_pos.mpr (by rw [hdenom_eq]; positivity)) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [slA, hAz_im]
    rw [hAz_re, h1]
    exact hM_iw
  rw [← hM_eq, mul_assoc, mul_assoc, slK_add', ← mul_assoc]

/-! #### `Γ_∞ \ Γ` Coset Space and Exact Strip-Covering Bounds -/

/-- Translation subgroup element `T^n ∈ PSL(2, ℤ)`. -/
def gammaT (n : ℤ) : LatticeGamma :=
  QuotientGroup.mk (ModularGroup.T ^ n)

/-- Right-coset equivalence on `Γ = PSL(2, ℤ)` modulo `Γ_∞ = ⟨T⟩`. -/
def gammaInfRel (γ₁ γ₂ : LatticeGamma) : Prop :=
  ∃ n : ℤ, gammaT n * γ₁ = γ₂

/-- The coset space `Γ_∞ \ Γ`. -/
def GammaInfCoset : Type := Quot gammaInfRel

/-- Quotient map `Γ → Γ_∞ \ Γ`. -/
def toGammaInfCoset : LatticeGamma → GammaInfCoset := Quot.mk gammaInfRel

/-- Imaginary part `Im(γ • z)` is well-defined on `Γ_∞ \ Γ`. -/
noncomputable def cosetIm (c : GammaInfCoset) (z : ℍ) : ℝ :=
  Quot.lift (fun γ => (pslSmul γ z).im)
    (fun γ₁ γ₂ ⟨n, hn⟩ => by
      rw [← hn, pslSmul_mul]
      symm
      change (ModularGroup.T ^ n • pslSmul γ₁ z).im = (pslSmul γ₁ z).im
      exact ModularGroup.im_T_zpow_smul (pslSmul γ₁ z) n) c

lemma cosetIm_mk (γ : LatticeGamma) (z : ℍ) :
    cosetIm (toGammaInfCoset γ) z = (pslSmul γ z).im := rfl

lemma cosetIm_pos (c : GammaInfCoset) (z : ℍ) : 0 < cosetIm c z := by
  refine Quot.inductionOn c fun γ => (pslSmul γ z).im_pos

/-- Right action of `Γ` on `Γ_∞ \ Γ`. -/
def cosetRightMul (c : GammaInfCoset) (γ₀ : LatticeGamma) : GammaInfCoset :=
  Quot.lift (fun γ => toGammaInfCoset (γ * γ₀))
    (fun γ₁ γ₂ ⟨n, hn⟩ => Quot.sound ⟨n, by rw [← mul_assoc, hn]⟩) c

lemma cosetIm_rightMul (c : GammaInfCoset) (γ₀ : LatticeGamma) (z : ℍ) :
    cosetIm (cosetRightMul c γ₀) z = cosetIm c (pslSmul γ₀ z) := by
  refine Quot.inductionOn c fun γ => ?_
  change (pslSmul (γ * γ₀) z).im = (pslSmul γ (pslSmul γ₀ z)).im
  rw [pslSmul_mul]

/-- Right multiplication by `γ₀` is a bijection on `Γ_∞ \ Γ`. -/
def cosetRightMulEquiv (γ₀ : LatticeGamma) : GammaInfCoset ≃ GammaInfCoset where
  toFun c := cosetRightMul c γ₀
  invFun c := cosetRightMul c γ₀⁻¹
  left_inv c := Quot.inductionOn c fun γ => by
    change toGammaInfCoset (γ * γ₀ * γ₀⁻¹) = toGammaInfCoset γ
    rw [mul_inv_cancel_right]
  right_inv c := Quot.inductionOn c fun γ => by
    change toGammaInfCoset (γ * γ₀⁻¹ * γ₀) = toGammaInfCoset γ
    rw [inv_mul_cancel_right]

/-- Two `SL(2, ℤ)` matrices with the same bottom row lie in the same `Γ_∞`-coset. -/
private lemma toGammaInfCoset_eq_of_bottom_row (A B : SL(2, ℤ))
    (hc : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (hd : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1) :
    toGammaInfCoset (QuotientGroup.mk A) = toGammaInfCoset (QuotientGroup.mk B) := by
  set M : SL(2, ℤ) := B * A⁻¹
  have h10 : (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℤ) =
        (B : Matrix (Fin 2) (Fin 2) ℤ) * ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := rfl
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [hc, hd]; ring
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
    have := M.prop; rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this; exact this
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · have hM : M = ModularGroup.T ^ ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) := by
      apply Subtype.ext; ext i j
      rw [ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
    apply Quot.sound
    refine ⟨(M : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_⟩
    unfold gammaT
    rw [← QuotientGroup.mk_mul]; congr 1
    rw [← hM]; dsimp [M]; exact inv_mul_cancel_right B A
  · set k : ℤ := -(M : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    have hM : M = -(ModularGroup.T ^ k) := by
      apply Subtype.ext; ext i j
      change (M : Matrix (Fin 2) (Fin 2) ℤ) i j = -((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j
      rw [ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, k]
    apply Quot.sound
    refine ⟨k, ?_⟩
    unfold gammaT
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hBA : ModularGroup.T ^ k * A = -B := by
      have h1 : -M = ModularGroup.T ^ k := by rw [hM, neg_neg]
      rw [← h1]; dsimp [M]; rw [neg_mul, inv_mul_cancel_right]
    rw [hBA]
    have hinv : (-B)⁻¹ * B = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel]
    rw [hinv]
    exact Subgroup.mem_center_iff.mpr fun g => by simp

/-- Canonical bottom-row representative `(c, d)` with `c ≥ 0` (and `d = 1` when `c = 0`)
    for each coset `Γ_∞ γ ∈ Γ_∞ \ Γ`. -/
private lemma exists_canon_bottom_row (x : GammaInfCoset) :
    ∃ (c d : ℤ), 0 ≤ c ∧ (c = 0 → d = 1) ∧
      ∃ A : SL(2, ℤ), x = toGammaInfCoset (QuotientGroup.mk A) ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d := by
  refine Quot.inductionOn x fun γ => ?_
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
  by_cases hc : 0 ≤ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  · by_cases hc0 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    · have hdet : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
        have := A.prop; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at this; exact this
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩
      · exact ⟨0, 1, le_rfl, fun _ => rfl, A, rfl, hc0, hd⟩
      · refine ⟨0, 1, le_rfl, fun _ => rfl, -A, ?_, ?_, ?_⟩
        · congr 1; symm; rw [QuotientGroup.eq]
          have : (-A)⁻¹ * A = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel]
          rw [this]; exact Subgroup.mem_center_iff.mpr fun g => by simp
        · simp [hc0]
        · simp [hd]
    · exact ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1,
        hc, fun h => absurd h hc0, A, rfl, rfl, rfl⟩
  · refine ⟨-(A : Matrix (Fin 2) (Fin 2) ℤ) 1 0, -(A : Matrix (Fin 2) (Fin 2) ℤ) 1 1,
      by omega, fun h => by omega, -A, ?_, by simp, by simp⟩
    congr 1; symm; rw [QuotientGroup.eq]
    have : (-A)⁻¹ * A = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel]
    rw [this]; exact Subgroup.mem_center_iff.mpr fun g => by simp

/-- On the closed fundamental domain `ModularGroup.fd`, every non-identity coset `c ≠ [1]`
    satisfies `cosetIm c z ≤ 2 / √3 < 2`. -/
theorem cosetIm_lt_two_of_ne_one {c : GammaInfCoset} (hc : c ≠ toGammaInfCoset 1)
    {z : ℍ} (hz : z ∈ ModularGroup.fd) : cosetIm c z < 2 := by
  obtain ⟨c₀, d₀, hc₀_nn, hc₀_zero, A, rfl, hA10, hA11⟩ := exists_canon_bottom_row c
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have hd1 : d₀ = 1 := hc₀_zero h0
    apply hc
    have h1 : toGammaInfCoset (QuotientGroup.mk A) = toGammaInfCoset (QuotientGroup.mk (1 : SL(2, ℤ))) :=
      toGammaInfCoset_eq_of_bottom_row A 1 (by simp [hA10, h0]) (by simp [hA11, hd1])
    exact h1
  have hc₀_ge : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ c₀ by omega)
  have him_sq : (3 : ℝ) ≤ 4 * z.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have hz_pos : 0 < z.im := z.im_pos
  have hcz : ((c₀ : ℝ) * z.im) ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z) := by
    simpa [hA10] using z.c_mul_im_sq_le_normSq_denom A
  have hcz_pos : 0 < ((c₀ : ℝ) * z.im) ^ 2 := by positivity
  rw [cosetIm_mk, pslSmul_mk, ModularGroup.im_smul_eq_div_normSq]
  have h1 : z.im / Complex.normSq (UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z) ≤
      z.im / ((c₀ : ℝ) * z.im) ^ 2 :=
    div_le_div_of_nonneg_left hz_pos.le hcz_pos hcz
  have h2 : z.im / ((c₀ : ℝ) * z.im) ^ 2 ≤ 1 / z.im := by
    rw [div_le_div_iff₀ hcz_pos hz_pos]
    have hsq : (1 : ℝ) ≤ (c₀ : ℝ) ^ 2 := by nlinarith
    have : 1 * (z.im ^ 2) ≤ (c₀ : ℝ) ^ 2 * z.im ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    nlinarith
  have h3 : 1 / z.im < 2 := by
    rw [div_lt_iff₀ hz_pos]
    nlinarith
  linarith

/-- Helper: counting integers in a closed real interval `[a, b]`. -/
private lemma card_int_Icc_le (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  by_cases h : ⌈a⌉ ≤ ⌊b⌋
  · rw [Int.card_Icc]
    have h1 : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [h1]
    push_cast
    have ha : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
    have hb : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    linarith
  · have hemp : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty h
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith

/-- **Pointwise strip multiplicity (`[Tho26, §2.2]`):**
    For any `T > 0` and ANY `z ∈ ℍ`, the set `{c : Γ_∞ \ Γ | T ≤ cosetIm c z}` is finite
    and has cardinality at most `1 + 4 / T`. -/
theorem strip_pointwise_multiplicity (T : ℝ) (hT : 0 < T) (z : ℍ) :
    let S := {c : GammaInfCoset | T ≤ cosetIm c z}
    S.Finite ∧ (S.ncard : ℝ) ≤ 1 + 4 / T := by
  obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_smul_mem_fd z
  set z₀ : ℍ := γ₀ • z
  have hz₀ : z₀ ∈ ModularGroup.fd := hγ₀
  let e := cosetRightMulEquiv (QuotientGroup.mk γ₀)
  have hS_eq : {c : GammaInfCoset | T ≤ cosetIm c z} =
      e '' {c : GammaInfCoset | T ≤ cosetIm c z₀} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_image, e]
    constructor
    · intro hc
      refine ⟨cosetRightMul c (QuotientGroup.mk γ₀)⁻¹, ?_, ?_⟩
      · rw [cosetIm_rightMul]
        have hinv : pslSmul (QuotientGroup.mk γ₀)⁻¹ z₀ = z := by
          have : (QuotientGroup.mk γ₀ : LatticeGamma)⁻¹ = QuotientGroup.mk γ₀⁻¹ := rfl
          rw [this, pslSmul_mk]; simp [z₀]
        rw [hinv]; exact hc
      · exact (cosetRightMulEquiv (QuotientGroup.mk γ₀)).apply_symm_apply c
    · rintro ⟨c', hc', rfl⟩
      change T ≤ cosetIm (cosetRightMul c' (QuotientGroup.mk γ₀)) z
      rw [cosetIm_rightMul, pslSmul_mk]; exact hc'
  suffices hfd : ({c : GammaInfCoset | T ≤ cosetIm c z₀}).Finite ∧
      (({c : GammaInfCoset | T ≤ cosetIm c z₀}).ncard : ℝ) ≤ 1 + 4 / T by
    rw [hS_eq]
    refine ⟨hfd.1.image e, ?_⟩
    rw [Set.ncard_image_of_injective _ e.injective]
    exact hfd.2
  -- Now `z₀ ∈ ModularGroup.fd`: split `c = [1]` vs `c ≠ [1]` (`c₀ ≥ 1`)
  set x := z₀.re
  set y := z₀.im
  have hy : 0 < y := z₀.im_pos
  have hy_sq : (3 : ℝ) ≤ 4 * y ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz₀
  set S₀ : Set GammaInfCoset := {c : GammaInfCoset | T ≤ cosetIm c z₀}
  set S_pos : Set GammaInfCoset := {c : GammaInfCoset | T ≤ cosetIm c z₀ ∧ c ≠ toGammaInfCoset 1}
  have hS₀_sub : S₀ ⊆ insert (toGammaInfCoset 1) S_pos := by
    intro c hc
    by_cases h1 : c = toGammaInfCoset 1
    · exact Or.inl h1
    · exact Or.inr ⟨hc, h1⟩
  -- For every `c ∈ S_pos`, its canonical bottom row `(c₀, d₀)` satisfies `1 ≤ c₀ ≤ ⌊1 / √(y * T)⌋`
  -- and `d₀ ∈ [⌈-c₀ x - √(y / T)⌉, ⌊-c₀ x + √(y / T)⌋]`
  let Cmax : ℕ := Nat.floor (1 / Real.sqrt (y * T))
  let L : ℝ := Real.sqrt (y / T)
  let pairFinset : Finset (ℕ × ℤ) :=
    (Finset.Icc 1 Cmax).biUnion fun c₀ =>
      (Finset.Icc ⌈-(c₀ : ℝ) * x - L⌉ ⌊-(c₀ : ℝ) * x + L⌋).image fun d₀ => (c₀, d₀)
  -- Injection from `S_pos` into `pairFinset` via canonical bottom row
  have hkey : ∀ c ∈ S_pos, ∃ p ∈ pairFinset,
      ∃ A : SL(2, ℤ), c = toGammaInfCoset (QuotientGroup.mk A) ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (p.1 : ℤ) ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.2 := by
    intro c ⟨hcT, hcne⟩
    obtain ⟨c₀, d₀, hc₀_nn, hc₀_zero, A, rfl, hA10, hA11⟩ := exists_canon_bottom_row c
    have hc₀_pos : 1 ≤ c₀ := by
      by_contra h
      have h0 : c₀ = 0 := by omega
      have hd1 : d₀ = 1 := hc₀_zero h0
      apply hcne
      exact toGammaInfCoset_eq_of_bottom_row A 1 (by simp [hA10, h0]) (by simp [hA11, hd1])
    have him_eq : cosetIm (toGammaInfCoset (QuotientGroup.mk A)) z₀ =
        y / (((c₀ : ℝ) * x + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * y) ^ 2) := by
      rw [cosetIm_mk, pslSmul_mk, ModularGroup.im_smul_eq_div_normSq]
      congr 1
      rw [ModularGroup.denom_apply, Complex.normSq_apply]
      simp only [hA10, hA11, Complex.add_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, x, y]
      ring
    rw [him_eq] at hcT
    have hden_pos : 0 < ((c₀ : ℝ) * x + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * y) ^ 2 := by
      have hcR : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast (show (0 : ℤ) < c₀ by omega)
      positivity
    have hsum_le : ((c₀ : ℝ) * x + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * y) ^ 2 ≤ y / T := by
      rw [le_div_iff₀ hT]
      have h1 := (le_div_iff₀ hden_pos).mp hcT
      linarith
    have hcy_le : ((c₀ : ℝ) * y) ^ 2 ≤ y / T := by nlinarith [sq_nonneg ((c₀ : ℝ) * x + (d₀ : ℝ))]
    have hc_le_real : (c₀ : ℝ) ≤ 1 / Real.sqrt (y * T) := by
      have hcR_nn : (0 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀_nn
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hy hT))]
      have hsq : ((c₀ : ℝ) * Real.sqrt (y * T)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_pos hy hT).le]
        have h2 : (c₀ : ℝ) ^ 2 * y ^ 2 * T ≤ y := by
          have := (le_div_iff₀ hT).mp hcy_le; linarith
        nlinarith [hy]
      nlinarith [Real.sqrt_nonneg (y * T)]
    have hc_nat_le : c₀.toNat ≤ Cmax := by
      refine Nat.le_floor ?_
      have : (c₀.toNat : ℝ) = (c₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc₀_nn
      rw [this]; exact hc_le_real
    have hcx_le : |(c₀ : ℝ) * x + (d₀ : ℝ)| ≤ L := by
      have hsq : ((c₀ : ℝ) * x + (d₀ : ℝ)) ^ 2 ≤ y / T := by
        nlinarith [sq_nonneg ((c₀ : ℝ) * y)]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hcx_bounds := abs_le.mp hcx_le
    have hd_lo : ⌈-(c₀.toNat : ℝ) * x - L⌉ ≤ d₀ := by
      have : (c₀.toNat : ℝ) = (c₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc₀_nn
      rw [this]; exact Int.ceil_le.mpr (by linarith [hcx_bounds.1])
    have hd_hi : d₀ ≤ ⌊-(c₀.toNat : ℝ) * x + L⌋ := by
      have : (c₀.toNat : ℝ) = (c₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc₀_nn
      rw [this]; exact Int.le_floor.mpr (by linarith [hcx_bounds.2])
    refine ⟨(c₀.toNat, d₀), ?_, A, rfl, ?_, hA11⟩
    · simp only [pairFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      exact ⟨c₀.toNat, ⟨by omega, hc_nat_le⟩, d₀, ⟨hd_lo, hd_hi⟩, rfl⟩
    · rw [hA10]; exact (Int.toNat_of_nonneg hc₀_nn).symm
  -- Build a surjection from a subtype of `pairFinset` (or injection from `S_pos` into `pairFinset`)
  let toPair : S_pos → ℕ × ℤ := fun c => Classical.choose (hkey c.1 c.2)
  have htoPair_mem : ∀ c : S_pos, toPair c ∈ pairFinset :=
    fun c => (Classical.choose_spec (hkey c.1 c.2)).1
  have htoPair_inj : Function.Injective toPair := by
    intro c₁ c₂ heq
    obtain ⟨_, A₁, hA₁, hc₁, hd₁⟩ := Classical.choose_spec (hkey c₁.1 c₁.2)
    obtain ⟨_, A₂, hA₂, hc₂, hd₂⟩ := Classical.choose_spec (hkey c₂.1 c₂.2)
    apply Subtype.ext
    rw [hA₁, hA₂]
    exact toGammaInfCoset_eq_of_bottom_row A₁ A₂
      (by rw [hc₁, hc₂, congr_arg Prod.fst heq]) (by rw [hd₁, hd₂, congr_arg Prod.snd heq])
  have hS_pos_fin : S_pos.Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective (fun c : S_pos => (⟨toPair c, htoPair_mem c⟩ : pairFinset))
      (fun a b h => htoPair_inj (congr_arg Subtype.val h)))
  have hS_pos_card : S_pos.ncard ≤ pairFinset.card := by
    let f_inj : hS_pos_fin.toFinset → pairFinset :=
      fun c => ⟨toPair ⟨c.1, hS_pos_fin.mem_toFinset.mp c.2⟩,
        htoPair_mem ⟨c.1, hS_pos_fin.mem_toFinset.mp c.2⟩⟩
    have hf_inj : Function.Injective f_inj := by
      intro a b h
      have h1 : toPair ⟨a.1, hS_pos_fin.mem_toFinset.mp a.2⟩ =
          toPair ⟨b.1, hS_pos_fin.mem_toFinset.mp b.2⟩ := congr_arg Subtype.val h
      have h2 := htoPair_inj h1
      exact Subtype.ext (congr_arg (Subtype.val : S_pos → GammaInfCoset) h2)
    have hcard_le := Fintype.card_le_of_injective f_inj hf_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard_le
    rwa [← Set.ncard_eq_toFinset_card S_pos hS_pos_fin] at hcard_le
  have hS₀_fin : S₀.Finite := (hS_pos_fin.insert (toGammaInfCoset 1)).subset hS₀_sub
  refine ⟨hS₀_fin, ?_⟩
  have hS₀_ncard : S₀.ncard ≤ 1 + pairFinset.card := by
    calc S₀.ncard ≤ (insert (toGammaInfCoset 1) S_pos).ncard :=
          Set.ncard_le_ncard hS₀_sub (hS_pos_fin.insert _)
      _ ≤ S_pos.ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 1 + pairFinset.card := by omega
  -- Bound `pairFinset.card ≤ 4 / T`
  have hpair_le : (pairFinset.card : ℝ) ≤ 4 / T := by
    by_cases hC0 : Cmax = 0
    · have hemp : Finset.Icc 1 Cmax = ∅ := by rw [hC0]; rfl
      have hpf : pairFinset = ∅ := by simp [pairFinset, hemp]
      rw [hpf, Finset.card_empty, Nat.cast_zero]; positivity
    · have hCpos : 1 ≤ Cmax := Nat.one_le_iff_ne_zero.mpr hC0
      have h1_le_inv : (1 : ℝ) ≤ 1 / Real.sqrt (y * T) := by
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (y * T))
        have h1 : (1 : ℝ) ≤ (Cmax : ℝ) := by exact_mod_cast hCpos
        linarith
      have hyt_le : y * T ≤ 1 := by
        have hsq_le : Real.sqrt (y * T) ≤ 1 := by
          have := (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hy hT))).mp h1_le_inv
          linarith
        nlinarith [Real.sq_sqrt (mul_pos hy hT).le, Real.sqrt_nonneg (y * T)]
      have hL_ge : (1 : ℝ) / 2 ≤ L := by
        dsimp [L]
        rw [Real.le_sqrt (by norm_num) (div_nonneg hy.le hT.le), le_div_iff₀ hT]
        nlinarith [hy_sq, hyt_le]
      have hcard_nat : pairFinset.card ≤ ∑ c₀ ∈ Finset.Icc 1 Cmax,
          (Finset.Icc ⌈-(c₀ : ℝ) * x - L⌉ ⌊-(c₀ : ℝ) * x + L⌋).card := by
        calc pairFinset.card
            ≤ ∑ c₀ ∈ Finset.Icc 1 Cmax,
                ((Finset.Icc ⌈-(c₀ : ℝ) * x - L⌉ ⌊-(c₀ : ℝ) * x + L⌋).image fun d₀ => (c₀, d₀)).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      have hcard_real : (pairFinset.card : ℝ) ≤ (Cmax : ℝ) * (2 * L + 1) := by
        have hcast : (pairFinset.card : ℝ) ≤ ∑ c₀ ∈ Finset.Icc 1 Cmax,
            ((Finset.Icc ⌈-(c₀ : ℝ) * x - L⌉ ⌊-(c₀ : ℝ) * x + L⌋).card : ℝ) := by
          exact_mod_cast hcard_nat
        refine hcast.trans ?_
        calc ∑ c₀ ∈ Finset.Icc 1 Cmax,
                ((Finset.Icc ⌈-(c₀ : ℝ) * x - L⌉ ⌊-(c₀ : ℝ) * x + L⌋).card : ℝ)
            ≤ ∑ _c₀ ∈ Finset.Icc 1 Cmax, (2 * L + 1) := by
              refine Finset.sum_le_sum fun c₀ _ => ?_
              have h1 := card_int_Icc_le (-(c₀ : ℝ) * x - L) (-(c₀ : ℝ) * x + L)
                (by linarith [Real.sqrt_nonneg (y / T)])
              linarith
          _ = ((Finset.Icc 1 Cmax).card : ℝ) * (2 * L + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (Cmax : ℝ) * (2 * L + 1) := by simp
      have hCmax_le : (Cmax : ℝ) ≤ 1 / Real.sqrt (y * T) :=
        Nat.floor_le (by positivity)
      have hprod_eq : (1 / Real.sqrt (y * T)) * (4 * L) = 4 / T := by
        dsimp [L]
        rw [Real.sqrt_mul hy.le, Real.sqrt_div hy.le]
        have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
        have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
        have hsT2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
        field_simp [hsy, hsT]
        nlinarith [hsT2]
      calc (pairFinset.card : ℝ)
          ≤ (Cmax : ℝ) * (2 * L + 1) := hcard_real
        _ ≤ (1 / Real.sqrt (y * T)) * (4 * L) := by
            refine mul_le_mul hCmax_le (by linarith) (by positivity) (by positivity)
        _ = 4 / T := hprod_eq
  have hcast : (S₀.ncard : ℝ) ≤ 1 + (pairFinset.card : ℝ) := by exact_mod_cast hS₀_ncard
  linarith

/-- **Strip-covering bound (`[Tho26, §2.2]`):**
    For any `0 < a < b` and `Y > 0`:
    1. For every `z ∈ ℍ` (in particular every `z ∈ ModularGroup.fdo`), the number of cosets
       `c ∈ Γ_∞ \ Γ` with `cosetIm c z ≥ a * Y` is finite and bounded by
       `1 + 4 / (a * Y) ≤ max 1 (4 / a) * (1 + Y⁻¹)` (and likewise for `cosetIm c z ∈ [a * Y, b * Y]`).
    2. Globally across `ModularGroup.fdo`, `{c : Γ_∞ \ Γ | ∃ z ∈ ModularGroup.fdo, a * Y ≤ cosetIm c z}`
       is finite! -/
theorem strip_covering_bound (a b Y : ℝ) (ha : 0 < a) (_hab : a < b) (hY : 0 < Y) :
    (∀ z : ℍ,
      ({c : GammaInfCoset | a * Y ≤ cosetIm c z}).Finite ∧
      (({c : GammaInfCoset | a * Y ≤ cosetIm c z}).ncard : ℝ) ≤
        max 1 (4 / a) * (1 + Y⁻¹)) ∧
    (∀ z : ℍ,
      ({c : GammaInfCoset | cosetIm c z ∈ Set.Icc (a * Y) (b * Y)}).Finite ∧
      (({c : GammaInfCoset | cosetIm c z ∈ Set.Icc (a * Y) (b * Y)}).ncard : ℝ) ≤
        max 1 (4 / a) * (1 + Y⁻¹)) ∧
    ({c : GammaInfCoset | ∃ z ∈ ModularGroup.fdo, a * Y ≤ cosetIm c z}).Finite := by
  have h1 : ∀ z : ℍ,
      ({c : GammaInfCoset | a * Y ≤ cosetIm c z}).Finite ∧
      (({c : GammaInfCoset | a * Y ≤ cosetIm c z}).ncard : ℝ) ≤
        max 1 (4 / a) * (1 + Y⁻¹) := by
    intro z
    obtain ⟨hfin, hcard⟩ := strip_pointwise_multiplicity (a * Y) (mul_pos ha hY) z
    refine ⟨hfin, hcard.trans ?_⟩
    have hdiv : 4 / (a * Y) = (4 / a) * Y⁻¹ := by field_simp [ha.ne', hY.ne']
    rw [hdiv]
    have hM1 : (1 : ℝ) ≤ max 1 (4 / a) := le_max_left _ _
    have hM2 : 4 / a ≤ max 1 (4 / a) := le_max_right _ _
    have hYinv : 0 ≤ Y⁻¹ := inv_nonneg.mpr hY.le
    nlinarith
  refine ⟨h1, ?_, ?_⟩
  · intro z
    obtain ⟨hfin, hcard⟩ := h1 z
    have hsub : {c : GammaInfCoset | cosetIm c z ∈ Set.Icc (a * Y) (b * Y)} ⊆
        {c : GammaInfCoset | a * Y ≤ cosetIm c z} := fun c hc => hc.1
    refine ⟨hfin.subset hsub, ?_⟩
    have hle : ({c : GammaInfCoset | cosetIm c z ∈ Set.Icc (a * Y) (b * Y)}).ncard ≤
        ({c : GammaInfCoset | a * Y ≤ cosetIm c z}).ncard := Set.ncard_le_ncard hsub hfin
    exact le_trans (by exact_mod_cast hle) hcard
  · -- Global finiteness across `z ∈ ModularGroup.fdo`
    set T := a * Y
    have hT : 0 < T := mul_pos ha hY
    set S_glob := {c : GammaInfCoset | ∃ z ∈ ModularGroup.fdo, T ≤ cosetIm c z}
    set S_pos := {c : GammaInfCoset | (∃ z ∈ ModularGroup.fdo, T ≤ cosetIm c z) ∧ c ≠ toGammaInfCoset 1}
    have hsub : S_glob ⊆ insert (toGammaInfCoset 1) S_pos := by
      intro c hc
      by_cases h : c = toGammaInfCoset 1
      · exact Or.inl h
      · exact Or.inr ⟨hc, h⟩
    let Cmax : ℕ := Nat.floor (Real.sqrt (2 / T))
    let Dmax : ℤ := ⌈(Cmax : ℝ) / 2 + 1 / (2 * T)⌉
    let pairFinset : Finset (ℕ × ℤ) :=
      (Finset.Icc 1 Cmax) ×ˢ (Finset.Icc (-Dmax) Dmax)
    have hkey : ∀ c ∈ S_pos, ∃ p ∈ pairFinset,
        ∃ A : SL(2, ℤ), c = toGammaInfCoset (QuotientGroup.mk A) ∧
          (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (p.1 : ℤ) ∧
          (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.2 := by
      intro c ⟨⟨z, hz, hcT⟩, hcne⟩
      obtain ⟨c₀, d₀, hc₀_nn, hc₀_zero, A, rfl, hA10, hA11⟩ := exists_canon_bottom_row c
      have hc₀_pos : 1 ≤ c₀ := by
        by_contra h
        have h0 : c₀ = 0 := by omega
        apply hcne
        exact toGammaInfCoset_eq_of_bottom_row A 1 (by simp [hA10, h0]) (by simp [hA11, hc₀_zero h0])
      have hcR : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀_pos
      have hy : 0 < z.im := z.im_pos
      have hy_sq : (3 : ℝ) < 4 * z.im ^ 2 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
      have hy_half : (1 : ℝ) / 2 < z.im := by nlinarith
      have hx_half : |z.re| < (1 : ℝ) / 2 := hz.2
      have him_eq : cosetIm (toGammaInfCoset (QuotientGroup.mk A)) z =
          z.im / (((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2) := by
        rw [cosetIm_mk, pslSmul_mk, ModularGroup.im_smul_eq_div_normSq]
        congr 1
        rw [ModularGroup.denom_apply, Complex.normSq_apply]
        simp only [hA10, hA11, Complex.add_re, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero,
          UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        ring
      rw [him_eq] at hcT
      have hden_pos : 0 < ((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2 := by positivity
      have hsum_le : ((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2 ≤ z.im / T := by
        rw [le_div_iff₀ hT]; linarith [(le_div_iff₀ hden_pos).mp hcT]
      have hc2_le : (c₀ : ℝ) ^ 2 ≤ 2 / T := by
        have h1 : (c₀ : ℝ) ^ 2 * z.im ^ 2 ≤ z.im / T := by
          nlinarith [sq_nonneg ((c₀ : ℝ) * z.re + (d₀ : ℝ))]
        have h2 : (c₀ : ℝ) ^ 2 * z.im ≤ 1 / T := by
          have : (c₀ : ℝ) ^ 2 * z.im * z.im ≤ (1 / T) * z.im := by
            calc (c₀ : ℝ) ^ 2 * z.im * z.im = (c₀ : ℝ) ^ 2 * z.im ^ 2 := by ring
              _ ≤ z.im / T := h1
              _ = (1 / T) * z.im := by ring
          exact le_of_mul_le_mul_right this hy
        have h3 : (c₀ : ℝ) ^ 2 * (1 / 2) ≤ (c₀ : ℝ) ^ 2 * z.im := by
          nlinarith [sq_nonneg (c₀ : ℝ), hy_half]
        have h2T : 2 * (1 / T) = 2 / T := by ring
        linarith
      have hc_le : (c₀ : ℝ) ≤ Real.sqrt (2 / T) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact hc2_le
      have hc_nat_le : c₀.toNat ≤ Cmax := by
        refine Nat.le_floor ?_
        have : (c₀.toNat : ℝ) = (c₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc₀_nn
        rw [this]; exact hc_le
      have hquad : ((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 ≤ (1 / (2 * T)) ^ 2 := by
        have hcomp : z.im / T - ((c₀ : ℝ) * z.im) ^ 2 ≤ 1 / (4 * (c₀ : ℝ) ^ 2 * T ^ 2) := by
          have hsq : 0 ≤ ((c₀ : ℝ) * z.im - 1 / (2 * (c₀ : ℝ) * T)) ^ 2 := sq_nonneg _
          have hne1 : (c₀ : ℝ) ≠ 0 := by linarith
          have hne2 : T ≠ 0 := hT.ne'
          have hexp : ((c₀ : ℝ) * z.im - 1 / (2 * (c₀ : ℝ) * T)) ^ 2 =
              ((c₀ : ℝ) * z.im) ^ 2 - z.im / T + 1 / (4 * (c₀ : ℝ) ^ 2 * T ^ 2) := by
            field_simp [hne1, hne2]; ring
          linarith
        have hmono : 1 / (4 * (c₀ : ℝ) ^ 2 * T ^ 2) ≤ (1 / (2 * T)) ^ 2 := by
          have h1 : (1 / (2 * T)) ^ 2 = 1 / (4 * T ^ 2) := by ring
          rw [h1]
          have hc2_ge1 : (1 : ℝ) ≤ (c₀ : ℝ) ^ 2 := by nlinarith
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hc2_ge1, sq_nonneg T])
        linarith
      have hcx_abs : |(c₀ : ℝ) * z.re + (d₀ : ℝ)| ≤ 1 / (2 * T) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * T))]
        exact Real.sqrt_le_sqrt hquad
      have hd_abs : |(d₀ : ℝ)| ≤ (Cmax : ℝ) / 2 + 1 / (2 * T) := by
        have hc_le_C : (c₀ : ℝ) ≤ (Cmax : ℝ) := by
          have : (c₀.toNat : ℝ) = (c₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc₀_nn
          rw [← this]; exact_mod_cast hc_nat_le
        have htri : |(d₀ : ℝ)| ≤ |(c₀ : ℝ) * z.re + (d₀ : ℝ)| + |(c₀ : ℝ) * z.re| := by
          calc |(d₀ : ℝ)| = |((c₀ : ℝ) * z.re + (d₀ : ℝ)) - (c₀ : ℝ) * z.re| := by congr 1; ring
            _ ≤ |(c₀ : ℝ) * z.re + (d₀ : ℝ)| + |(c₀ : ℝ) * z.re| := abs_sub _ _
        have hcx_le : |(c₀ : ℝ) * z.re| ≤ (Cmax : ℝ) / 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          nlinarith [hx_half, hc_le_C]
        linarith
      have hd_le : |d₀| ≤ Dmax := by
        have h1 : ((|d₀| : ℤ) : ℝ) ≤ (Dmax : ℝ) := by
          rw [Int.cast_abs]
          exact hd_abs.trans (Int.le_ceil _)
        exact_mod_cast h1
      refine ⟨(c₀.toNat, d₀), ?_, A, rfl, ?_, hA11⟩
      · simp only [pairFinset, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨by omega, hc_nat_le⟩, (abs_le.mp hd_le)⟩
      · rw [hA10]; exact (Int.toNat_of_nonneg hc₀_nn).symm
    let toPair : S_pos → ℕ × ℤ := fun c => Classical.choose (hkey c.1 c.2)
    have htoPair_mem : ∀ c : S_pos, toPair c ∈ pairFinset :=
      fun c => (Classical.choose_spec (hkey c.1 c.2)).1
    have htoPair_inj : Function.Injective toPair := by
      intro c₁ c₂ heq
      obtain ⟨_, A₁, hA₁, hc₁, hd₁⟩ := Classical.choose_spec (hkey c₁.1 c₁.2)
      obtain ⟨_, A₂, hA₂, hc₂, hd₂⟩ := Classical.choose_spec (hkey c₂.1 c₂.2)
      apply Subtype.ext
      rw [hA₁, hA₂]
      exact toGammaInfCoset_eq_of_bottom_row A₁ A₂
        (by rw [hc₁, hc₂, congr_arg Prod.fst heq]) (by rw [hd₁, hd₂, congr_arg Prod.snd heq])
    have hS_pos_fin : S_pos.Finite :=
      Set.finite_coe_iff.mp (Finite.of_injective (fun c : S_pos => (⟨toPair c, htoPair_mem c⟩ : pairFinset))
        (fun a b h => htoPair_inj (congr_arg Subtype.val h)))
    exact (hS_pos_fin.insert (toGammaInfCoset 1)).subset hsub

set_option maxHeartbeats 400000 in
/-- Proper discontinuity of `Γ = PSL(2, ℤ)` on compact boxes in `ℍ`:
    for any `R > 0`, `0 < c₁ ≤ c₂`, and any bounded box `B₂ = [-R₂, R₂] × [c₃, c₄]` (or `ModularGroup.fd`),
    the set of `γ ∈ Γ` translating a point of `B₂` into `[-R, R] × [c₁, c₂]` is finite! -/
theorem finite_overlap_box (R c₁ c₂ : ℝ) (hR : 0 < R) (hc₁ : 0 < c₁) :
    {γ : LatticeGamma | ∃ z ∈ ModularGroup.fd,
      |(pslSmul γ z).re| ≤ R ∧ c₁ ≤ (pslSmul γ z).im ∧ (pslSmul γ z).im ≤ c₂}.Finite := by
  -- Every such `γ` has `toGammaInfCoset γ ∈ S_coset` (finite!) and for each coset `c₀`,
  -- the shift `n` in `T^n * γ₀` is bounded because `|(γ • z).re| ≤ R`!
  -- Actually even simpler: bound `(a, b, c, d)` directly with `c ≥ 0`!
  let S := {γ : LatticeGamma | ∃ z ∈ ModularGroup.fd,
    |(pslSmul γ z).re| ≤ R ∧ c₁ ≤ (pslSmul γ z).im ∧ (pslSmul γ z).im ≤ c₂}
  let Cmax : ℕ := Nat.floor (Real.sqrt (2 / c₁))
  let Dmax : ℤ := ⌈(Cmax : ℝ) / 2 + 1 / (2 * c₁)⌉
  let Amax : ℤ := ⌈(Cmax : ℝ) * (R + 2) + 1⌉
  let Bmax : ℤ := ⌈R + 1⌉ + (Amax * Dmax + 1)
  let box4 : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-Amax) Amax) ×ˢ (Finset.Icc (-Bmax) Bmax) ×ˢ
    (Finset.Icc 0 (Cmax : ℤ)) ×ˢ (Finset.Icc (-Dmax) Dmax)
  have hrep : ∀ γ ∈ S, ∃ q ∈ box4,
      ∃ A : SL(2, ℤ), γ = QuotientGroup.mk A ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = q.1 ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = q.2.1 ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = q.2.2.1 ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = q.2.2.2 := by
    intro γ ⟨z, hz, hre, him_lo, _⟩
    obtain ⟨A₀, rfl⟩ := QuotientGroup.mk_surjective γ
    -- Choose sign so `c ≥ 0`, and if `c = 0` then `d = 1`
    have hexA : ∃ A : SL(2, ℤ), (QuotientGroup.mk A : LatticeGamma) = QuotientGroup.mk A₀ ∧
        0 ≤ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ∧
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 → (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1) := by
      have hneg_eq : QuotientGroup.mk (-A₀) = (QuotientGroup.mk A₀ : LatticeGamma) := by
        rw [QuotientGroup.eq]
        have : (-A₀)⁻¹ * A₀ = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel]
        rw [this]; exact Subgroup.mem_center_iff.mpr fun g => by simp
      by_cases hc : 0 ≤ (A₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      · by_cases hc0 : (A₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
        · have hdet : (A₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (A₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
            have := A₀.prop; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at this; exact this
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, hd⟩ | ⟨_, hd⟩
          · exact ⟨A₀, rfl, hc, fun _ => hd⟩
          · exact ⟨-A₀, hneg_eq, by simp [hc0], fun _ => by simp [hd]⟩
        · exact ⟨A₀, rfl, hc, fun h => absurd h hc0⟩
      · exact ⟨-A₀, hneg_eq, by simp; omega, fun h => by simp at h; omega⟩
    obtain ⟨A, hA_mk, hc_nn, hc_zero⟩ := hexA
    rw [← hA_mk, pslSmul_mk] at hre him_lo
    set a := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    set b := (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    set c := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    set d := (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    have hdet : a * d - b * c = 1 := by have := A.prop; rwa [Matrix.det_fin_two] at this
    have hy : 0 < z.im := z.im_pos
    have hy_sq : (3 : ℝ) ≤ 4 * z.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    have hy_half : (1 : ℝ) / 2 < z.im := by nlinarith
    have hx_half : |z.re| ≤ (1 : ℝ) / 2 := hz.2
    have hAmax_ge1 : (1 : ℤ) ≤ Amax := Int.le_ceil_iff.mpr (by
      have : (0 : ℝ) ≤ (Cmax : ℝ) * (R + 2) := by positivity
      push_cast; linarith)
    have hDmax_nn : (0 : ℤ) ≤ Dmax := Int.le_ceil_iff.mpr (by
      have : (0 : ℝ) ≤ (Cmax : ℝ) / 2 + 1 / (2 * c₁) := by positivity
      push_cast; linarith)
    by_cases hc0 : c = 0
    · have hd1 : d = 1 := hc_zero hc0
      have ha1 : a = 1 := by rw [hc0, hd1] at hdet; omega
      have hAz_re : (A • z).re = z.re + (b : ℝ) := by
        have hAz_coe : ((A • z : ℍ) : ℂ) = (z : ℂ) + (b : ℂ) := by
          rw [UpperHalfPlane.specialLinearGroup_apply]
          simp [a, b, c, d, ha1, hc0, hd1]
        rw [← UpperHalfPlane.coe_re, hAz_coe]; simp
      rw [hAz_re] at hre
      have hb_abs : |(b : ℝ)| ≤ R + 1 := by
        have h1 : |(b : ℝ)| ≤ |z.re + (b : ℝ)| + |z.re| := by
          calc |(b : ℝ)| = |(z.re + (b : ℝ)) - z.re| := by congr 1; ring
            _ ≤ |z.re + (b : ℝ)| + |z.re| := abs_sub _ _
        linarith
      have hb_le : |b| ≤ Bmax := by
        have h1 : |b| ≤ ⌈R + 1⌉ := by
          have : ((|b| : ℤ) : ℝ) ≤ (⌈R + 1⌉ : ℝ) := by rw [Int.cast_abs]; exact hb_abs.trans (Int.le_ceil _)
          exact_mod_cast this
        have h2 : 0 ≤ Amax * Dmax + 1 := by nlinarith [hAmax_ge1, hDmax_nn]
        omega
      refine ⟨(a, b, c, d), ?_, A, hA_mk.symm, rfl, rfl, rfl, rfl⟩
      simp only [box4, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, abs_le.mp hb_le, ⟨by omega, by omega⟩, ?_⟩
      have hD1 : (1 : ℤ) ≤ Dmax := by
        exact Int.le_ceil_iff.mpr (by
          have : (0 : ℝ) < (Cmax : ℝ) / 2 + 1 / (2 * c₁) := by positivity
          push_cast; linarith)
      omega
    · have hc_pos : 1 ≤ c := by omega
      have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
      have him_eq : (A • z).im = z.im / (((c : ℝ) * z.re + (d : ℝ)) ^ 2 + ((c : ℝ) * z.im) ^ 2) := by
        rw [ModularGroup.im_smul_eq_div_normSq]
        congr 1
        rw [ModularGroup.denom_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, c, d]
        ring
      rw [him_eq] at him_lo
      have hden_pos : 0 < ((c : ℝ) * z.re + (d : ℝ)) ^ 2 + ((c : ℝ) * z.im) ^ 2 := by positivity
      have hsum_le : ((c : ℝ) * z.re + (d : ℝ)) ^ 2 + ((c : ℝ) * z.im) ^ 2 ≤ z.im / c₁ := by
        rw [le_div_iff₀ hc₁]; linarith [(le_div_iff₀ hden_pos).mp him_lo]
      have hc2_le : (c : ℝ) ^ 2 ≤ 2 / c₁ := by
        have h1 : (c : ℝ) ^ 2 * z.im ^ 2 ≤ z.im / c₁ := by
          nlinarith [sq_nonneg ((c : ℝ) * z.re + (d : ℝ))]
        have h2 : (c : ℝ) ^ 2 * z.im ≤ 1 / c₁ := by
          have : (c : ℝ) ^ 2 * z.im * z.im ≤ (1 / c₁) * z.im := by
            calc (c : ℝ) ^ 2 * z.im * z.im = (c : ℝ) ^ 2 * z.im ^ 2 := by ring
              _ ≤ z.im / c₁ := h1
              _ = (1 / c₁) * z.im := by ring
          exact le_of_mul_le_mul_right this hy
        have h3 : (c : ℝ) ^ 2 * (1 / 2) ≤ (c : ℝ) ^ 2 * z.im := by
          nlinarith [sq_nonneg (c : ℝ), hy_half]
        have h2c : 2 * (1 / c₁) = 2 / c₁ := by ring
        linarith
      have hc_le_real : (c : ℝ) ≤ Real.sqrt (2 / c₁) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr hc2_le
      have hc_le_C : c ≤ (Cmax : ℤ) := by
        have hnat : c.toNat ≤ Cmax := by
          refine Nat.le_floor ?_
          have : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc_nn
          rw [this]; exact hc_le_real
        omega
      have hquad : ((c : ℝ) * z.re + (d : ℝ)) ^ 2 ≤ (1 / (2 * c₁)) ^ 2 := by
        have hcomp : z.im / c₁ - ((c : ℝ) * z.im) ^ 2 ≤ 1 / (4 * (c : ℝ) ^ 2 * c₁ ^ 2) := by
          have hsq : 0 ≤ ((c : ℝ) * z.im - 1 / (2 * (c : ℝ) * c₁)) ^ 2 := sq_nonneg _
          have hexp : ((c : ℝ) * z.im - 1 / (2 * (c : ℝ) * c₁)) ^ 2 =
              ((c : ℝ) * z.im) ^ 2 - z.im / c₁ + 1 / (4 * (c : ℝ) ^ 2 * c₁ ^ 2) := by
            field_simp [(by linarith : (c : ℝ) ≠ 0), hc₁.ne']; ring
          linarith
        have hmono : 1 / (4 * (c : ℝ) ^ 2 * c₁ ^ 2) ≤ (1 / (2 * c₁)) ^ 2 := by
          have h1 : (1 / (2 * c₁)) ^ 2 = 1 / (4 * c₁ ^ 2) := by ring
          rw [h1]
          have hc2_ge1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hc2_ge1, sq_nonneg c₁])
        linarith
      have hcx_abs : |(c : ℝ) * z.re + (d : ℝ)| ≤ 1 / (2 * c₁) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * c₁))]
        exact Real.sqrt_le_sqrt hquad
      have hd_le : |d| ≤ Dmax := by
        have htri : |(d : ℝ)| ≤ |(c : ℝ) * z.re + (d : ℝ)| + |(c : ℝ) * z.re| := by
          calc |(d : ℝ)| = |((c : ℝ) * z.re + (d : ℝ)) - (c : ℝ) * z.re| := by congr 1; ring
            _ ≤ |(c : ℝ) * z.re + (d : ℝ)| + |(c : ℝ) * z.re| := abs_sub _ _
        have hcR_le : (c : ℝ) ≤ (Cmax : ℝ) := by exact_mod_cast hc_le_C
        have hcx_le : |(c : ℝ) * z.re| ≤ (Cmax : ℝ) / 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [hx_half, hcR_le]
        have h1 : ((|d| : ℤ) : ℝ) ≤ (Dmax : ℝ) := by
          rw [Int.cast_abs]; exact (by linarith : |(d : ℝ)| ≤ (Cmax : ℝ) / 2 + 1 / (2 * c₁)).trans (Int.le_ceil _)
        exact_mod_cast h1
      -- Bound `a` from `A • z = a/c - 1 / (c * (c * z + d))`
      have ha_le : |a| ≤ Amax := by
        have hAz_eq : ((A • z : ℍ) : ℂ) = ((a : ℂ) / (c : ℂ)) - 1 / ((c : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))) := by
          have hAz_coe : ((A • z : ℍ) : ℂ) =
              ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
            rw [UpperHalfPlane.coe_specialLinearGroup_apply]
            simp [eq_intCast, Complex.ofReal_intCast, a, b, c, d]
          rw [hAz_coe]
          have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
          have hczd_ne : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
            intro h
            have him := congr_arg Complex.im h
            simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
              zero_mul, add_zero, Complex.zero_im, UpperHalfPlane.coe_im] at him
            have : (c : ℝ) ≠ 0 := by linarith
            exact this ((mul_eq_zero.mp him).resolve_right hy.ne')
          have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
          have h1 : (a : ℂ) / (c : ℂ) - 1 / ((c : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))) =
              ((a : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ)) - 1) / ((c : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))) := by
            rw [sub_div, mul_div_mul_right _ _ hczd_ne]
          rw [h1, div_eq_div_iff hczd_ne (mul_ne_zero hc_ne hczd_ne)]
          linear_combination -((c : ℂ) * (z : ℂ) + (d : ℂ)) * hdetC
        have hrem_norm : ‖(1 : ℂ) / ((c : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ)))‖ ≤ 2 := by
          rw [norm_div, norm_one, norm_mul]
          have hczd_ge : (1 : ℝ) / 2 ≤ ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ := by
            calc (1 : ℝ) / 2 ≤ (c : ℝ) * z.im := by nlinarith [hcR, hy_half]
              _ = |((c : ℂ) * (z : ℂ) + (d : ℂ)).im| := by
                simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
                  zero_mul, add_zero, UpperHalfPlane.coe_im]
                exact (abs_of_pos (by positivity)).symm
              _ ≤ ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ := Complex.abs_im_le_norm _
          have hc_norm : (1 : ℝ) ≤ ‖(c : ℂ)‖ := by
            rw [Complex.norm_intCast, abs_of_nonneg (by linarith)]; exact hcR
          have hprod : (1 : ℝ) / 2 ≤ ‖(c : ℂ)‖ * ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ := by nlinarith
          rw [div_le_iff₀ (by linarith)]; linarith
        have hrem_re : |((1 : ℂ) / ((c : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ)))).re| ≤ 2 :=
          (Complex.abs_re_le_norm _).trans hrem_norm
        have hac_eq : (a : ℝ) / (c : ℝ) = (A • z).re + ((1 : ℂ) / ((c : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ)))).re := by
          have := congr_arg Complex.re hAz_eq
          simp only [UpperHalfPlane.coe_re, Complex.sub_re] at this
          have hdiv : (((a : ℂ) / (c : ℂ)).re) = (a : ℝ) / (c : ℝ) := by
            rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [hdiv] at this
          linarith
        have ha_abs : |(a : ℝ)| ≤ (Cmax : ℝ) * (R + 2) := by
          have h1 : |(a : ℝ) / (c : ℝ)| ≤ R + 2 := by
            rw [hac_eq]
            exact (abs_add_le _ _).trans (by linarith)
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (c : ℝ)),
            div_le_iff₀ (by linarith : (0 : ℝ) < (c : ℝ))] at h1
          have hcR_le : (c : ℝ) ≤ (Cmax : ℝ) := by exact_mod_cast hc_le_C
          nlinarith [h1, hcR_le]
        have h1 : ((|a| : ℤ) : ℝ) ≤ (Amax : ℝ) := by
          rw [Int.cast_abs]
          exact (by linarith : |(a : ℝ)| ≤ (Cmax : ℝ) * (R + 2) + 1).trans (Int.le_ceil _)
        exact_mod_cast h1
      -- Bound `b` from `b * c = a * d - 1` and `c ≥ 1`
      have hb_le : |b| ≤ Bmax := by
        have hbc : |b| * |c| = |a * d - 1| := by
          rw [← abs_mul]; congr 1; omega
        have hc_abs : 1 ≤ |c| := by rw [abs_of_nonneg hc_nn]; omega
        have hab1 : |a * d - 1| ≤ Amax * Dmax + 1 := by
          calc |a * d - 1| ≤ |a * d| + |(-1 : ℤ)| := by simpa [sub_eq_add_neg] using abs_add_le (a * d) (-1)
            _ = |a| * |d| + 1 := by rw [abs_mul]; norm_num
            _ ≤ Amax * Dmax + 1 := by
                have := mul_le_mul ha_le hd_le (abs_nonneg d) (by omega : 0 ≤ Amax)
                omega
        have hR1 : (0 : ℤ) ≤ ⌈R + 1⌉ := Int.le_ceil_iff.mpr (by push_cast; linarith)
        have hb1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc_abs
        omega
      refine ⟨(a, b, c, d), ?_, A, hA_mk.symm, rfl, rfl, rfl, rfl⟩
      simp only [box4, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.mp ha_le, abs_le.mp hb_le, ⟨hc_nn, hc_le_C⟩, abs_le.mp hd_le⟩
  let toQ : S → ℤ × ℤ × ℤ × ℤ := fun γ => Classical.choose (hrep γ.1 γ.2)
  have hmem : ∀ γ : S, toQ γ ∈ box4 := fun γ => (Classical.choose_spec (hrep γ.1 γ.2)).1
  have hinj : Function.Injective toQ := by
    intro γ₁ γ₂ heq
    obtain ⟨_, A₁, hA₁, ha₁, hb₁, hc₁, hd₁⟩ := Classical.choose_spec (hrep γ₁.1 γ₁.2)
    obtain ⟨_, A₂, hA₂, ha₂, hb₂, hc₂, hd₂⟩ := Classical.choose_spec (hrep γ₂.1 γ₂.2)
    apply Subtype.ext
    rw [hA₁, hA₂]
    congr 1
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · exact ha₁.trans ((congr_arg Prod.fst heq).trans ha₂.symm)
    · exact hb₁.trans ((congr_arg (fun q => q.2.1) heq).trans hb₂.symm)
    · exact hc₁.trans ((congr_arg (fun q => q.2.2.1) heq).trans hc₂.symm)
    · exact hd₁.trans ((congr_arg (fun q => q.2.2.2) heq).trans hd₂.symm)
  exact Set.finite_coe_iff.mp (Finite.of_injective (fun γ : S => (⟨toQ γ, hmem γ⟩ : box4))
    (fun a b h => hinj (congr_arg Subtype.val h)))

/-- For any compact box `[-R, R] × [c₁, c₂]` and any point `z₀ ∈ ℍ`, there is a neighborhood
    of `z₀` (e.g., a box `[z₀.re - δ, z₀.re + δ] × [z₀.im - δ, z₀.im + δ]`) which meets only
    FINITELY MANY `γ⁻¹ • ([-R, R] × [c₁, c₂])`! -/
theorem finite_overlap_two_boxes (R c₁ c₂ R' c₁' c₂' : ℝ)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hR' : 0 < R') (hc₁' : 0 < c₁') :
    {γ : LatticeGamma | ∃ z : ℍ,
      (|z.re| ≤ R' ∧ c₁' ≤ z.im ∧ z.im ≤ c₂') ∧
      (|(pslSmul γ z).re| ≤ R ∧ c₁ ≤ (pslSmul γ z).im ∧ (pslSmul γ z).im ≤ c₂)}.Finite := by
  have h1 := finite_overlap_box R c₁ c₂ hR hc₁
  have h2 := finite_overlap_box R' c₁' c₂' hR' hc₁'
  -- If `z ∈ B'` and `γ • z ∈ B`, pick `γ₀` with `w := γ₀ • z ∈ fd`; then `γ₀⁻¹ ∈ S'` and `(γ * γ₀⁻¹) ∈ S`!
  -- So `γ = (γ * γ₀⁻¹) * γ₀ ∈ S * (S')⁻¹`, a finite set!
  let S1 := {γ : LatticeGamma | ∃ w ∈ ModularGroup.fd,
    |(pslSmul γ w).re| ≤ R ∧ c₁ ≤ (pslSmul γ w).im ∧ (pslSmul γ w).im ≤ c₂}
  let S2 := {γ : LatticeGamma | ∃ w ∈ ModularGroup.fd,
    |(pslSmul γ w).re| ≤ R' ∧ c₁' ≤ (pslSmul γ w).im ∧ (pslSmul γ w).im ≤ c₂'}
  have hfin_prod : (Set.image2 (fun α β : LatticeGamma => α * β⁻¹) S1 S2).Finite :=
    Set.Finite.image2 _ h1 h2
  refine hfin_prod.subset ?_
  rintro γ ⟨z, hzB', hγzB⟩
  obtain ⟨A₀, hA₀⟩ := ModularGroup.exists_smul_mem_fd z
  let γ₀ : LatticeGamma := QuotientGroup.mk A₀
  set w : ℍ := pslSmul γ₀ z
  have hw : w ∈ ModularGroup.fd := by simpa [w, γ₀, pslSmul_mk] using hA₀
  have hγ₀_inv_w : pslSmul γ₀⁻¹ w = z := by
    rw [← pslSmul_mul, inv_mul_cancel, pslSmul_one]
  refine ⟨γ * γ₀⁻¹, ?_, γ₀⁻¹, ?_, by simp [mul_assoc]⟩
  · exact ⟨w, hw, by rwa [pslSmul_mul, hγ₀_inv_w]⟩
  · exact ⟨w, hw, by rwa [hγ₀_inv_w]⟩

/-- For every `g : GroupG` and compact box `[-R, R] × [c₁, c₂]`, only finitely many `γ ∈ Γ`
    satisfy `gToH (gammaToG γ * g) ∈ [-R, R] × [c₁, c₂]`. -/
lemma finite_gamma_in_box (R c₁ c₂ : ℝ) (hR : 0 < R) (hc₁ : 0 < c₁) (g : GroupG) :
    {γ : LatticeGamma | |(gToH (gammaToG γ * g)).re| ≤ R ∧
      c₁ ≤ (gToH (gammaToG γ * g)).im ∧ (gToH (gammaToG γ * g)).im ≤ c₂}.Finite := by
  set z := gToH g
  have hfin := finite_overlap_two_boxes R c₁ c₂ (|z.re| + 1) (z.im / 2) (z.im + 1)
    hR hc₁ (by positivity) (half_pos z.im_pos)
  refine hfin.subset ?_
  intro γ hγ
  simp only [Set.mem_setOf_eq, gToH_gamma_mul] at hγ ⊢
  exact ⟨z, ⟨by linarith, by linarith [z.im_pos], by linarith⟩, hγ⟩

/-! ### 2. Smooth 1D Cutoffs, Unit-Integral Bumps, and `ℤ`-Partition of Unity -/

/-- Decreasing smooth transition `1 - Real.smoothTransition u`:
    equals `1` on `u ≤ 0`, `0` on `u ≥ 1`, and lies in `[0, 1]` everywhere. -/
noncomputable def smoothStep (u : ℝ) : ℝ := 1 - Real.smoothTransition u

lemma smoothStep_contDiff : ContDiff ℝ ∞ smoothStep :=
  contDiff_const.sub Real.smoothTransition.contDiff

lemma smoothStep_eq_one {u : ℝ} (hu : u ≤ 0) : smoothStep u = 1 := by
  simp [smoothStep, Real.smoothTransition.zero_of_nonpos hu]

lemma smoothStep_eq_zero {u : ℝ} (hu : 1 ≤ u) : smoothStep u = 0 := by
  simp [smoothStep, Real.smoothTransition.one_of_one_le hu]

lemma smoothStep_nonneg (u : ℝ) : 0 ≤ smoothStep u := by
  unfold smoothStep; linarith [Real.smoothTransition.le_one u]

lemma smoothStep_le_one (u : ℝ) : smoothStep u ≤ 1 := by
  unfold smoothStep; linarith [Real.smoothTransition.nonneg u]

lemma smoothStep_antitone : Antitone smoothStep := fun _ _ h =>
  sub_le_sub_left (Real.smoothTransition.monotone h) 1

/-- Smooth flat-top bump on `[-1, 1]`, equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
noncomputable def flatBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t + 2) * (1 - Real.smoothTransition (2 * t - 1))

lemma flatBump_contDiff : ContDiff ℝ ∞ flatBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma flatBump_nonneg (t : ℝ) : 0 ≤ flatBump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one (2 * t - 1)])

lemma flatBump_le_one (t : ℝ) : flatBump t ≤ 1 := by
  unfold flatBump
  have h1 := Real.smoothTransition.le_one (2 * t + 2)
  have h2 := Real.smoothTransition.nonneg (2 * t + 2)
  have h3 := Real.smoothTransition.le_one (2 * t - 1)
  have h4 := Real.smoothTransition.nonneg (2 * t - 1)
  nlinarith

lemma flatBump_eq_zero_of_le {t : ℝ} (ht : t ≤ -1) : flatBump t = 0 := by
  unfold flatBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma flatBump_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : flatBump t = 0 := by
  unfold flatBump
  have h1 : Real.smoothTransition (2 * t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [h1, sub_self, mul_zero]

lemma flatBump_eq_one {t : ℝ} (h1 : -1 / 2 ≤ t) (h2 : t ≤ 1 / 2) : flatBump t = 1 := by
  unfold flatBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Smooth flat-top bump supported in `[a, b]` and equal to `1` on the middle half
    `[(3 a + b) / 4, (a + 3 b) / 4]`. -/
noncomputable def bumpOn (a b t : ℝ) : ℝ :=
  flatBump ((2 * t - (a + b)) / (b - a))

lemma bumpOn_contDiff (a b : ℝ) : ContDiff ℝ ∞ (bumpOn a b) :=
  flatBump_contDiff.comp (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

lemma bumpOn_nonneg (a b t : ℝ) : 0 ≤ bumpOn a b t := flatBump_nonneg _

lemma bumpOn_le_one (a b t : ℝ) : bumpOn a b t ≤ 1 := flatBump_le_one _

lemma bumpOn_eq_zero_of_outside {a b t : ℝ} (hab : a < b) (ht : t ≤ a ∨ b ≤ t) :
    bumpOn a b t = 0 := by
  unfold bumpOn
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases ht with h | h
  · apply flatBump_eq_zero_of_le
    rw [div_le_iff₀ hba]; linarith
  · apply flatBump_eq_zero_of_ge
    rw [le_div_iff₀ hba]; linarith

lemma bumpOn_eq_one_of_mid {a b t : ℝ} (hab : a < b)
    (h1 : (3 * a + b) / 4 ≤ t) (h2 : t ≤ (a + 3 * b) / 4) : bumpOn a b t = 1 := by
  unfold bumpOn
  have hba : 0 < b - a := sub_pos.mpr hab
  apply flatBump_eq_one
  · rw [le_div_iff₀ hba]; linarith
  · rw [div_le_iff₀ hba]; linarith

lemma integral_bumpOn_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ t in a..b, bumpOn a b t := by
  have hcont : Continuous (bumpOn a b) := (bumpOn_contDiff a b).continuous
  set m₁ := (3 * a + b) / 4
  set m₂ := (a + 3 * b) / 4
  have hm1 : a ≤ m₁ := by dsimp [m₁]; linarith
  have hm12 : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm2 : m₂ ≤ b := by dsimp [m₂]; linarith
  have hsplit : ∫ t in a..b, bumpOn a b t =
      (∫ t in a..m₁, bumpOn a b t) + (∫ t in m₁..m₂, bumpOn a b t) + (∫ t in m₂..b, bumpOn a b t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a m₁) (hcont.intervalIntegrable m₁ m₂),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a m₂) (hcont.intervalIntegrable m₂ b)]
  rw [hsplit]
  have hnn1 : 0 ≤ ∫ t in a..m₁, bumpOn a b t :=
    intervalIntegral.integral_nonneg hm1 fun t _ => bumpOn_nonneg a b t
  have hnn3 : 0 ≤ ∫ t in m₂..b, bumpOn a b t :=
    intervalIntegral.integral_nonneg hm2 fun t _ => bumpOn_nonneg a b t
  have hmid : ∫ t in m₁..m₂, bumpOn a b t = m₂ - m₁ := by
    have hcongr : ∫ t in m₁..m₂, bumpOn a b t = ∫ _t in m₁..m₂, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hm12.le] at ht
      exact bumpOn_eq_one_of_mid hab ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

/-- Normalized smooth unit-integral bump supported in `[a, b]`. -/
noncomputable def unitBumpOn (a b t : ℝ) : ℝ :=
  bumpOn a b t / ∫ u in a..b, bumpOn a b u

lemma unitBumpOn_contDiff (a b : ℝ) : ContDiff ℝ ∞ (unitBumpOn a b) :=
  (bumpOn_contDiff a b).div_const _

lemma unitBumpOn_eq_zero_of_outside {a b t : ℝ} (hab : a < b) (ht : t ≤ a ∨ b ≤ t) :
    unitBumpOn a b t = 0 := by
  unfold unitBumpOn; rw [bumpOn_eq_zero_of_outside hab ht, zero_div]

lemma integral_unitBumpOn {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, unitBumpOn a b t = 1 := by
  unfold unitBumpOn
  rw [intervalIntegral.integral_div]
  exact div_self (integral_bumpOn_pos hab).ne'

/-- Smooth `ℤ`-partition of unity `α(x) = smoothTransition(x + 1) * (1 - smoothTransition x)`
    supported on `[-1, 1]` with `∑' n : ℤ, α(x + n) = 1`. -/
noncomputable def alphaBump (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) * (1 - Real.smoothTransition x)

lemma alphaBump_contDiff : ContDiff ℝ ∞ alphaBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_const.sub Real.smoothTransition.contDiff)

lemma alphaBump_eq_zero_of_outside {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) : alphaBump x = 0 := by
  unfold alphaBump
  rcases hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.one_of_one_le h, sub_self, mul_zero]

lemma tsum_alphaBump_add_int (x : ℝ) : (∑' n : ℤ, alphaBump (x + (n : ℝ))) = 1 := by
  set m : ℤ := ⌊x⌋
  set t : ℝ := x - (m : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hsupp : Function.support (fun n : ℤ => alphaBump (x + (n : ℝ))) ⊆ ({-m, -m - 1} : Finset ℤ) := by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    push Not at hne
    apply hn
    apply alphaBump_eq_zero_of_outside
    have hlt_or : n ≤ -m - 2 ∨ -m + 1 ≤ n := by omega
    rcases hlt_or with h | h
    · left
      have hcast : (n : ℝ) ≤ -(m : ℝ) - 2 := by exact_mod_cast h
      linarith
    · right
      have hcast : -(m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
      linarith
  rw [tsum_eq_sum (s := ({-m, -m - 1} : Finset ℤ)) fun n hn => by
    by_contra h; exact hn (hsupp h)]
  have hne : (-m : ℤ) ≠ -m - 1 := by omega
  rw [Finset.sum_pair hne]
  have h1 : x + ((-m : ℤ) : ℝ) = t := by push_cast; dsimp [t]; ring
  have h2 : x + ((-m - 1 : ℤ) : ℝ) = t - 1 := by push_cast; dsimp [t]; ring
  rw [h1, h2]
  unfold alphaBump
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ t + 1),
    Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]
  have h3 : t - 1 + 1 = t := by ring
  rw [h3]
  ring

/-! ### 3. Poincaré Unfolding from `liouvilleMeasure` to Iwasawa Coordinates -/

/-- The boundary `ModularGroup.fd \ ModularGroup.fdo` has zero hyperbolic measure. -/
lemma volume_fd_diff_fdo : (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hsub : ((↑) : ℍ → ℂ) '' (ModularGroup.fd \ ModularGroup.fdo) ⊆
      Complex.measurableEquivRealProd ⁻¹'
        ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -1 / 2} ∪
         {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}) := by
    rintro c ⟨z, ⟨⟨hnorm, hre⟩, hnot⟩, rfl⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_setOf_eq,
      Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    simp only [ModularGroup.fdo, Set.mem_setOf_eq, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · right
      have hsq : Complex.normSq (z : ℂ) = 1 := le_antisymm h1 hnorm
      rw [Complex.normSq_apply] at hsq
      change z.re ^ 2 + z.im ^ 2 = 1
      simpa only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq] using hsq
    · left
      have habs : |z.re| = 1 / 2 := le_antisymm hre h2
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hvol_zero : (volume : Measure (ℝ × ℝ))
      ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -1 / 2} ∪
       {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}) = 0 := by
    have hline : ∀ c : ℝ, (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := fun c => by
      have heq : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
        ext ⟨x, y⟩; simp
      rw [heq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hcirc : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} = 0 := by
      have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
        isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
          |>.measurableSet
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hmeas]
      have hsec : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}) = 0 := by
        intro x
        have hsub2 : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} ⊆
            {Real.sqrt (1 - x ^ 2), -Real.sqrt (1 - x ^ 2)} := by
          intro y hy
          simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
          have hsq : y ^ 2 = Real.sqrt (1 - x ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by nlinarith [sq_nonneg y])]
            linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
        exact measure_mono_null hsub2 ((Set.toFinite _).measure_zero volume)
      have hsec' : (fun x : ℝ => (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1})) =
          fun _ => 0 := funext hsec
      rw [hsec', lintegral_zero]
    exact measure_union_null (measure_union_null (hline _) (hline _)) hcirc
  have hpre_zero : (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹'
      ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -1 / 2} ∪
       {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1})) = 0 := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeas : MeasurableSet ({p : ℝ × ℝ | p.1 = 1 / 2} ∪ {p : ℝ × ℝ | p.1 = -1 / 2} ∪
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1}) :=
      ((isClosed_eq continuous_fst continuous_const).measurableSet.union
        (isClosed_eq continuous_fst continuous_const).measurableSet).union
        (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
    rw [hmp.measure_preimage hmeas.nullMeasurableSet, hvol_zero]
  exact setLIntegral_measure_zero _ _ (measure_mono_null hsub hpre_zero)

private lemma pslSmul_measurePreserving (γ : LatticeGamma) :
    MeasurePreserving (pslSmul γ) (volume : Measure ℍ) (volume : Measure ℍ) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
  have heq : pslSmul (QuotientGroup.mk A) = fun z : ℍ => ((A : GL (Fin 2) ℝ)) • z := by
    funext z; exact pslSmul_mk A z
  rw [heq]
  exact MeasureTheory.measurePreserving_smul (A : GL (Fin 2) ℝ) (volume : Measure ℍ)

private lemma pairwiseDisjoint_pslSmul_fdo :
    Pairwise fun γ₁ γ₂ : LatticeGamma =>
      Disjoint (pslSmul γ₁ '' ModularGroup.fdo) (pslSmul γ₂ '' ModularGroup.fdo) := by
  intro γ₁ γ₂ hne
  rw [Set.disjoint_left]
  rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  obtain ⟨A₁, rfl⟩ := QuotientGroup.mk_surjective γ₁
  obtain ⟨A₂, rfl⟩ := QuotientGroup.mk_surjective γ₂
  have hsmul : (A₂⁻¹ * A₁) • z₁ = z₂ := by
    rw [mul_smul, inv_smul_eq_iff]
    simpa [pslSmul_mk] using hEq.symm
  have h1 := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz₁ (hsmul.symm ▸ hz₂)
  apply hne
  rw [QuotientGroup.eq]
  rcases h1 with h | h
  · have : A₁⁻¹ * A₂ = 1 := by
      have hinv := congr_arg Inv.inv h
      simpa [mul_inv_rev] using hinv
    rw [this]; exact Subgroup.one_mem _
  · have : A₁⁻¹ * A₂ = -1 := by
      have hinv := congr_arg Inv.inv h
      simpa [mul_inv_rev, inv_neg] using hinv
    rw [this]; exact Subgroup.mem_center_iff.mpr fun g => by simp

private lemma countable_latticeGamma : Countable LatticeGamma := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    Function.Injective.countable
      (f := fun M : Matrix (Fin 2) (Fin 2) ℤ => (M 0 0, M 0 1, M 1 0, M 1 1))
      fun M₁ M₂ h => by
        ext i j; fin_cases i <;> fin_cases j
        · exact congr_arg Prod.fst h
        · exact congr_arg (fun x => x.2.1) h
        · exact congr_arg (fun x => x.2.2.1) h
        · exact congr_arg (fun x => x.2.2.2) h
  have : Countable SL(2, ℤ) := Subtype.countable
  exact Quotient.countable

private lemma continuous_pslSmul (γ : LatticeGamma) : Continuous (pslSmul γ) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have heq : (fun z : ℍ => ((pslSmul (QuotientGroup.mk A) z : ℍ) : ℂ)) =
      fun z : ℍ =>
        (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
        (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
    funext z
    rw [pslSmul_mk, UpperHalfPlane.specialLinearGroup_apply]
    simp [eq_intCast, Complex.ofReal_intCast]
  change Continuous (fun z : ℍ => ((pslSmul (QuotientGroup.mk A) z : ℍ) : ℂ))
  rw [heq]
  refine Continuous.div
    ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
    ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
    fun z => ?_
  have hpos := UpperHalfPlane.normSq_denom_pos (A : GL (Fin 2) ℝ) z.im_ne_zero
  intro h0
  have : UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z = 0 := by
    simpa [UpperHalfPlane.denom, eq_intCast, Complex.ofReal_intCast] using h0
  rw [this, map_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma continuous_iwasawaG : Continuous (fun p : ℍ × AddCircle Real.pi => iwasawaG p.1 p.2) := by
  have hraw : Continuous (fun p : ℍ × ℝ => iwasawaRaw p.1 p.2) := by
    unfold iwasawaRaw toG
    refine continuous_quotient_mk'.comp (Continuous.mul (Continuous.mul ?_ ?_) ?_)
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
  have hq : Topology.IsQuotientMap (fun p : ℍ × ℝ => (p.1, (p.2 : AddCircle Real.pi))) :=
    IsOpenMap.isQuotientMap (IsOpenMap.prodMap IsOpenMap.id
      QuotientAddGroup.isOpenMap_coe)
      (continuous_fst.prodMk ((continuous_quotient_mk').comp continuous_snd))
      (Function.Surjective.prodMap Function.surjective_id Quotient.mk''_surjective)
  exact hq.continuous_iff.mpr hraw

/-- Pullback of a function `f : GroupG → ℂ` to Iwasawa coordinates `(x, y, θ)`. -/
noncomputable def iwasawaPullbackG (f : GroupG → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  if hy : 0 < p.2.1 then f (iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2) else 0

private lemma integral_addCircle_haar_eq_interval {g : AddCircle Real.pi → ℂ} :
    ∫ θ : AddCircle Real.pi, g θ ∂(@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩) =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..Real.pi, g (t : AddCircle Real.pi) := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage Real.pi 0 g,
    zero_add, ← intervalIntegral.integral_of_le Real.pi_pos.le, Complex.real_smul]

/-- **Poincaré unfolding on a compact box:**
    If `f : GroupG → ℂ` is continuous in Iwasawa coordinates, supported inside `[-R₀, R₀] × [c₁, c₂]`,
    and satisfies `∑' γ : LatticeGamma, f (gammaToG γ * g) = F.toFun (projX g)` for all `g : GroupG`,
    then its Haar coordinate integral equals `(π² / 3) * mF F`. -/
theorem poincare_unfolding_box {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (f : GroupG → ℂ) (R₀ c₁ c₂ : ℝ) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hf_cont : Continuous (iwasawaPullbackG f))
    (hf_supp : ∀ g : GroupG,
      (¬(|(gToH g).re| ≤ R₀ ∧ c₁ ≤ (gToH g).im ∧ (gToH g).im ≤ c₂)) → f g = 0)
    (hf_sum : ∀ g : GroupG, (∑' γ : LatticeGamma, f (gammaToG γ * g)) = F.toFun (projX g)) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
      ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ)) =
      (((Real.pi ^ 2 / 3 : ℝ) : ℂ)) * mF F := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let μK : Measure (AddCircle Real.pi) := @AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩
  -- Define `h(z) = ∫ θ : AddCircle π, f (iwasawaG z θ) ∂μK`
  let h : ℍ → ℂ := fun z => ∫ θ : AddCircle Real.pi, f (iwasawaG z θ) ∂μK
  -- 1. `h` vanishes outside `K_H = [-R₀, R₀] × [c₁, c₂]`
  let K_H : Set ℍ := {z : ℍ | |z.re| ≤ R₀ ∧ c₁ ≤ z.im ∧ z.im ≤ c₂}
  have hh_supp : ∀ z : ℍ, z ∉ K_H → h z = 0 := by
    intro z hz
    dsimp only [h]
    have hzero : ∀ θ : AddCircle Real.pi, f (iwasawaG z θ) = 0 := fun θ =>
      hf_supp (iwasawaG z θ) (by rwa [gToH_iwasawaG])
    simp [hzero]
  -- 2. Translation invariance in `θ` gives `∫ θ, f (γ * iwasawaG z θ) = h (pslSmul γ z)`
  have h_gamma_int : ∀ (γ : LatticeGamma) (z : ℍ),
      (∫ θ : AddCircle Real.pi, f (gammaToG γ * iwasawaG z θ) ∂μK) = h (pslSmul γ z) := by
    intro γ z
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    let α : AddCircle Real.pi := (iwasawaAngle (slZToSLR A) z : AddCircle Real.pi)
    have heq : (fun θ : AddCircle Real.pi => f (gammaToG (QuotientGroup.mk A) * iwasawaG z θ)) =
        fun θ : AddCircle Real.pi => f (iwasawaG (pslSmul (QuotientGroup.mk A) z) (θ + α)) := by
      funext θ
      refine Quotient.inductionOn' θ fun t => ?_
      change f (toG (slZToSLR A) * iwasawaRaw z t) =
        f (iwasawaRaw (slZToSLR A • z) (t + iwasawaAngle (slZToSLR A) z))
      rw [toG_mul_iwasawaRaw, add_comm]
    rw [heq]
    exact MeasureTheory.integral_add_right_eq_self
      (fun θ : AddCircle Real.pi => f (iwasawaG (pslSmul (QuotientGroup.mk A) z) θ)) α
  -- 3. `h` is continuous and bounded on `ℍ`, hence integrable on `ℍ` (compactly supported!)
  have h_eval : ∀ z : ℍ,
      h z = ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..Real.pi, iwasawaPullbackG f (z.re, z.im, t) := by
    intro z
    dsimp only [h]
    rw [integral_addCircle_haar_eq_interval]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hz_eq : (⟨⟨z.re, z.im⟩, z.im_pos⟩ : ℍ) = z := by
      apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
    simp only [iwasawaPullbackG, z.im_pos, ↓reduceDIte, hz_eq]
    rfl
  have hh_cont : Continuous h := by
    have heq : h = fun z : ℍ =>
        ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..Real.pi, iwasawaPullbackG f (z.re, z.im, t) :=
      funext h_eval
    rw [heq]
    refine continuous_const.mul ?_
    have hg : Continuous (fun p : ℍ × ℝ => iwasawaPullbackG f (p.1.re, p.1.im, p.2)) :=
      hf_cont.comp ((UpperHalfPlane.continuous_re.comp continuous_fst).prodMk
        ((UpperHalfPlane.continuous_im.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 Real.pi
  have hK_H_comp : IsCompact K_H := by
    let B : Set (ℝ × ℝ) := Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    let ι : ℝ × ℝ → ℍ := fun p => ⟨⟨p.1, max c₁ p.2⟩, lt_of_lt_of_le hc₁ (le_max_left _ _)⟩
    have hι_cont : Continuous ι := by
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk (continuous_const.max continuous_snd))
    have hEq : K_H = ι '' B := by
      ext z
      simp only [K_H, B, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · intro ⟨hre, him1, him2⟩
        refine ⟨(z.re, z.im), ⟨abs_le.mp hre, him1, him2⟩, ?_⟩
        apply UpperHalfPlane.ext; apply Complex.ext
        · rfl
        · exact max_eq_right him1
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy1, hy2⟩, rfl⟩
        refine ⟨abs_le.mpr ⟨hx1, hx2⟩, ?_, ?_⟩
        · change c₁ ≤ max c₁ y; exact le_max_left _ _
        · change max c₁ y ≤ c₂; exact max_le hc₁₂.le hy2
    rw [hEq]
    exact hB_comp.image hι_cont
  have hh_int : Integrable h (volume : Measure ℍ) := by
    have hsupp_sub : Function.support h ⊆ K_H := fun z hz => by
      by_contra hnot; exact hz (hh_supp z hnot)
    exact hh_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK_H_comp hsupp_sub)
  -- 4. Finite set `S` of `γ ∈ Γ` meeting `K_H` from `ModularGroup.fd`
  have hS_fin := finite_overlap_box R₀ c₁ c₂ hR₀ hc₁
  let S : Finset LatticeGamma := hS_fin.toFinset
  have hS_mem : ∀ γ : LatticeGamma, (∃ z ∈ ModularGroup.fd, pslSmul γ z ∈ K_H) → γ ∈ S :=
    fun γ hγ => hS_fin.mem_toFinset.mpr hγ
  -- 5. Compute `∫ z : ℍ, h z ∂volume = ∑ γ ∈ S, ∫ z in ModularGroup.fdo, h (pslSmul γ z) ∂volume`
  have hU_ae : ∀ᵐ w : ℍ ∂(volume : Measure ℍ),
      w ∈ K_H → w ∈ ⋃ γ ∈ S, pslSmul γ '' ModularGroup.fdo := by
    haveI : Countable LatticeGamma := countable_latticeGamma
    have hnull_union : (volume : Measure ℍ) (⋃ γ : LatticeGamma, pslSmul γ '' (ModularGroup.fd \ ModularGroup.fdo)) = 0 := by
      refine measure_iUnion_null fun γ => ?_
      have himg : pslSmul γ '' (ModularGroup.fd \ ModularGroup.fdo) =
          pslSmul γ⁻¹ ⁻¹' (ModularGroup.fd \ ModularGroup.fdo) := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [← pslSmul_mul, inv_mul_cancel, pslSmul_one] using hz
        · intro hw; exact ⟨pslSmul γ⁻¹ w, hw, by rw [← pslSmul_mul, mul_inv_cancel, pslSmul_one]⟩
      rw [himg]
      have hmeas : MeasurableSet (ModularGroup.fd \ ModularGroup.fdo) :=
        ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet
      rw [(pslSmul_measurePreserving γ⁻¹).measure_preimage hmeas.nullMeasurableSet, volume_fd_diff_fdo]
    filter_upwards [compl_mem_ae_iff.mpr hnull_union] with w hw hwK
    obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd w
    let γ : LatticeGamma := (QuotientGroup.mk A)⁻¹
    set z₀ : ℍ := pslSmul (QuotientGroup.mk A) w
    have hz₀_fd : z₀ ∈ ModularGroup.fd := by simpa [z₀, pslSmul_mk] using hA
    have hγz₀ : pslSmul γ z₀ = w := by
      dsimp only [γ, z₀]; rw [← pslSmul_mul, inv_mul_cancel, pslSmul_one]
    have hz₀_fdo : z₀ ∈ ModularGroup.fdo := by
      by_contra hnot
      apply hw
      exact Set.mem_iUnion.mpr ⟨γ, z₀, ⟨hz₀_fd, hnot⟩, hγz₀⟩
    have hγS : γ ∈ S := hS_mem γ ⟨z₀, hz₀_fd, hγz₀.symm ▸ hwK⟩
    exact Set.mem_biUnion hγS ⟨z₀, hz₀_fdo, hγz₀⟩
  have hint_union : ∫ w : ℍ, h w ∂volume =
      ∫ w in ⋃ γ ∈ S, pslSmul γ '' ModularGroup.fdo, h w ∂volume := by
    rw [← integral_indicator (Finset.measurableSet_biUnion S fun γ _ => ?_)]
    · refine integral_congr_ae ?_
      filter_upwards [hU_ae] with w hw
      by_cases hwK : w ∈ K_H
      · rw [Set.indicator_of_mem (hw hwK)]
      · by_cases hwU : w ∈ ⋃ γ ∈ S, pslSmul γ '' ModularGroup.fdo
        · rw [Set.indicator_of_mem hwU]
        · rw [Set.indicator_of_notMem hwU, hh_supp w hwK]
    · have himg : pslSmul γ '' ModularGroup.fdo = pslSmul γ⁻¹ ⁻¹' ModularGroup.fdo := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [← pslSmul_mul, inv_mul_cancel, pslSmul_one] using hz
        · intro hw; exact ⟨pslSmul γ⁻¹ w, hw, by rw [← pslSmul_mul, mul_inv_cancel, pslSmul_one]⟩
      rw [himg]
      exact (pslSmul_measurePreserving γ⁻¹).measurable ModularGroup.isOpen_fdo.measurableSet
  have hint_sum_S : ∫ w : ℍ, h w ∂volume =
      ∑ γ ∈ S, ∫ z in ModularGroup.fdo, h (pslSmul γ z) ∂volume := by
    rw [hint_union, integral_biUnion_finset S]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      have hmp := pslSmul_measurePreserving γ
      have hme : MeasurableEmbedding (pslSmul γ) := by
        let he : ℍ ≃ₜ ℍ :=
          { toFun := pslSmul γ
            invFun := pslSmul γ⁻¹
            left_inv := fun z => by rw [← pslSmul_mul, inv_mul_cancel, pslSmul_one]
            right_inv := fun z => by rw [← pslSmul_mul, mul_inv_cancel, pslSmul_one]
            continuous_toFun := continuous_pslSmul γ
            continuous_invFun := continuous_pslSmul γ⁻¹ }
        exact he.measurableEmbedding
      exact hmp.setIntegral_image_emb hme h ModularGroup.fdo
    · intro γ _
      have himg : pslSmul γ '' ModularGroup.fdo = pslSmul γ⁻¹ ⁻¹' ModularGroup.fdo := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [← pslSmul_mul, inv_mul_cancel, pslSmul_one] using hz
        · intro hw; exact ⟨pslSmul γ⁻¹ w, hw, by rw [← pslSmul_mul, mul_inv_cancel, pslSmul_one]⟩
      rw [himg]
      exact (pslSmul_measurePreserving γ⁻¹).measurable ModularGroup.isOpen_fdo.measurableSet
    · intro γ₁ _ γ₂ _ hne; exact pairwiseDisjoint_pslSmul_fdo hne
    · intro γ _; exact hh_int.integrableOn
  -- 6. Connect `∑ γ ∈ S, ∫_{fdo} h(γ z)` to `mF F`!
  have hsum_eq_F : ∀ z ∈ ModularGroup.fdo,
      ∑ γ ∈ S, h (pslSmul γ z) = ∫ θ : AddCircle Real.pi, F.toFun (projX (iwasawaG z θ)) ∂μK := by
    intro z hz
    have hterm : ∀ γ ∈ S, h (pslSmul γ z) =
        ∫ θ : AddCircle Real.pi, f (gammaToG γ * iwasawaG z θ) ∂μK :=
      fun γ _ => (h_gamma_int γ z).symm
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum S]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      dsimp only
      rw [← hf_sum (iwasawaG z θ), tsum_eq_sum (s := S)]
      intro γ hγS
      apply hf_supp
      rw [gToH_gamma_mul, gToH_iwasawaG]
      intro hmem
      exact hγS (hS_mem γ ⟨z, ModularGroup.fdo_subset_fd hz, hmem⟩)
    · intro γ _
      have hcont_θ : Continuous (fun θ : AddCircle Real.pi => f (gammaToG γ * iwasawaG z θ)) := by
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
        rw [continuous_coinduced_dom]
        have heq : (fun t : ℝ => f (gammaToG (QuotientGroup.mk A) * iwasawaG z (t : AddCircle Real.pi))) =
            fun t : ℝ => iwasawaPullbackG f ((A • z).re, (A • z).im, iwasawaAngle (slZToSLR A) z + t) := by
          funext t
          change f (toG (slZToSLR A) * iwasawaRaw z t) = _
          rw [toG_mul_iwasawaRaw]
          have hAz_eq : (⟨⟨(A • z).re, (A • z).im⟩, (A • z).im_pos⟩ : ℍ) = slZToSLR A • z := by
            apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
          simp only [iwasawaPullbackG, (A • z).im_pos, ↓reduceDIte, hAz_eq]
        change Continuous (fun t : ℝ => f (gammaToG (QuotientGroup.mk A) * iwasawaG z (t : AddCircle Real.pi)))
        rw [heq]
        exact hf_cont.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.add continuous_id)))
      exact hcont_θ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_fdo_eq_mF : (∫ z in ModularGroup.fdo,
      (∫ θ : AddCircle Real.pi, F.toFun (projX (iwasawaG z θ)) ∂μK) ∂volume) =
      ((Real.pi / 3 : ℝ) : ℂ) * mF F := by
    have hmap : mF F = ∫ p : ℍ × AddCircle Real.pi, F.toFun (projX (iwasawaG p.1 p.2)) ∂fdMeasure := by
      unfold mF liouvilleMeasure
      have hcont_projX : Continuous projX := continuous_quot_mk
      have hmeas_map : AEMeasurable (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) fdMeasure :=
        (hcont_projX.comp continuous_iwasawaG).measurable.aemeasurable
      exact integral_map hmeas_map F.continuous_toFun.aestronglyMeasurable
    rw [hmap]
    unfold fdMeasure baseMeasureY
    have hint_prod : Integrable (fun p : ℍ × AddCircle Real.pi => F.toFun (projX (iwasawaG p.1 p.2)))
        ((ENNReal.ofReal (3 / Real.pi) • (volume : Measure ℍ).restrict ModularGroup.fdo).prod μK) := by
      have : IsFiniteMeasure ((ENNReal.ofReal (3 / Real.pi) •
          (volume : Measure ℍ).restrict ModularGroup.fdo).prod μK) := by
        change IsFiniteMeasure fdMeasure; infer_instance
      have hcont_projX : Continuous projX := continuous_quot_mk
      have hmeas_F : AEStronglyMeasurable (fun p : ℍ × AddCircle Real.pi =>
          F.toFun (projX (iwasawaG p.1 p.2))) fdMeasure :=
        (F.continuous_toFun.comp (hcont_projX.comp continuous_iwasawaG)).aestronglyMeasurable
      exact Integrable.of_bound hmeas_F (normC K₀ 0 F) (Filter.Eventually.of_forall fun p =>
        RealSpectralBridge.norm_toFun_le_normC_zero F _)
    rw [MeasureTheory.integral_prod _ hint_prod, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / Real.pi), Complex.real_smul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  have hh_int_eq_mF : ∫ w : ℍ, h w ∂volume = ((Real.pi / 3 : ℝ) : ℂ) * mF F := by
    have hterm_int : ∀ γ ∈ S, IntegrableOn (fun z => h (pslSmul γ z)) ModularGroup.fdo volume := by
      intro γ _
      have hcomp : Integrable (h ∘ pslSmul γ) volume :=
        (pslSmul_measurePreserving γ).integrable_comp_of_integrable hh_int
      exact hcomp.integrableOn
    rw [hint_sum_S, ← integral_finsetSum S hterm_int]
    rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet hsum_eq_F, hint_fdo_eq_mF]
  -- 7. Express `∫ w : ℍ, h w ∂volume` in `(x, y, θ)` coordinates!
  have hH_coord : ∫ w : ℍ, h w ∂volume =
      ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, ((y ^ (-2 : ℤ) : ℝ) : ℂ) *
        (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, iwasawaPullbackG f (x, y, θ)) := by
    rw [UpperHalfPlane.volume_def]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall fun z => by
      simp)]
    have hmp_coe : MeasurePreserving UpperHalfPlane.coe
        ((volume : Measure ℂ).comap UpperHalfPlane.coe)
        ((volume : Measure ℂ).restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    let gC : ℂ → ℂ := fun c =>
      if hc : 0 < c.im then ((c.im ^ (-2 : ℤ) : ℝ) : ℂ) * h ⟨c, hc⟩ else 0
    trans (∫ z : ℍ, gC (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe))
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have hy : 0 < (z : ℂ).im := z.im_pos
      dsimp only [gC]
      rw [dif_pos hy, ENNReal.coe_toReal, Complex.real_smul]
      congr 2
      simp only [NNReal.coe_pow, NNReal.coe_mk, NNReal.coe_inv,
        one_div, inv_pow, zpow_neg, zpow_two, UpperHalfPlane.coe_im]
      ring
    trans (∫ c in Set.range UpperHalfPlane.coe, gC c ∂volume)
    · exact hmp_coe.integral_comp UpperHalfPlane.measurableEmbedding_coe gC
    -- Restrict to `range coe = {c | 0 < c.im}`, and since `gC = 0` outside `range coe`, integrate over all `ℂ`
    have h_univ : ∫ c in Set.range UpperHalfPlane.coe, gC c ∂volume = ∫ c : ℂ, gC c ∂volume := by
      rw [← integral_indicator UpperHalfPlane.measurableEmbedding_coe.measurableSet_range]
      refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
      by_cases hc : c ∈ Set.range UpperHalfPlane.coe
      · rw [Set.indicator_of_mem hc]
      · rw [Set.indicator_of_notMem hc]
        have hnot : ¬(0 < c.im) := fun hpos => hc ⟨⟨c, hpos⟩, rfl⟩
        simp [gC, hnot]
    rw [h_univ]
    -- Transfer from `ℂ` to `ℝ × ℝ` via `Complex.volume_preserving_equiv_real_prod`
    let gR : ℝ × ℝ → ℂ := fun p => gC (Complex.equivRealProd.symm p)
    have h_prod : ∫ c : ℂ, gC c ∂volume = ∫ p : ℝ × ℝ, gR p ∂(volume : Measure (ℝ × ℝ)) := by
      have h := Complex.volume_preserving_equiv_real_prod.integral_comp
        Complex.measurableEquivRealProd.measurableEmbedding gR
      refine (integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)).trans h
      dsimp only [gR]
      change gC c = gC (Complex.equivRealProd.symm (Complex.equivRealProd c))
      rw [Equiv.symm_apply_apply]
    rw [h_prod, Measure.volume_eq_prod ℝ ℝ]
    -- `gR` is continuous and supported in `[-R₀, R₀] × [c₁, c₂]`, hence integrable on `ℝ × ℝ`
    have hgR_eq : ∀ p : ℝ × ℝ, gR p =
        if hp : 0 < p.2 then ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) *
          (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, iwasawaPullbackG f (p.1, p.2, θ))
        else 0 := by
      intro ⟨x, y⟩
      dsimp only [gR, gC]
      have him : (Complex.equivRealProd.symm (x, y)).im = y := rfl
      by_cases hy : 0 < y
      · have hy' : 0 < (Complex.equivRealProd.symm (x, y)).im := by simpa [him] using hy
        simp only [hy', hy, ↓reduceDIte, h_eval]
        rfl
      · have hy' : ¬(0 < (Complex.equivRealProd.symm (x, y)).im) := by simpa [him] using hy
        simp only [hy', hy, ↓reduceDIte]
    have hgR_supp : ∀ p : ℝ × ℝ, p ∉ Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂ → gR p = 0 := by
      intro ⟨x, y⟩ hp
      rw [hgR_eq]
      by_cases hy : 0 < y
      · simp only [hy, ↓reduceDIte]
        have hzero : ∀ θ : ℝ, iwasawaPullbackG f (x, y, θ) = 0 := fun θ => by
          simp only [iwasawaPullbackG, hy, ↓reduceDIte]
          apply hf_supp
          rw [gToH_iwasawaRaw]
          intro ⟨hre, him1, him2⟩
          exact hp ⟨abs_le.mp hre, him1, him2⟩
        simp [hzero]
      · simp only [hy, ↓reduceDIte]
    have hgR_cont : Continuous gR := by
      rw [continuous_iff_continuousAt]
      intro ⟨x₀, y₀⟩
      by_cases hy₀ : c₁ / 2 < y₀
      · have hopen : IsOpen {p : ℝ × ℝ | c₁ / 2 < p.2} := isOpen_lt continuous_const continuous_snd
        have hev : gR =ᶠ[nhds (x₀, y₀)] fun p : ℝ × ℝ =>
            ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) *
              (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, iwasawaPullbackG f (p.1, p.2, θ)) := by
          filter_upwards [hopen.mem_nhds hy₀] with p hp
          have hp_pos : 0 < p.2 := lt_trans (half_pos hc₁) hp
          rw [hgR_eq]
          simp only [hp_pos, ↓reduceDIte]
        refine ContinuousAt.congr ?_ hev.symm
        have hpow : ContinuousAt (fun p : ℝ × ℝ => ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ)) (x₀, y₀) :=
          Complex.continuous_ofReal.continuousAt.comp
            (ContinuousAt.zpow₀ continuous_snd.continuousAt (-2 : ℤ)
              (Or.inl (lt_trans (half_pos hc₁) hy₀).ne'))
        have hg_un : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) =>
            iwasawaPullbackG f (p.1, p.2, θ)) :=
          hf_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
        have hint_c : Continuous (fun p : ℝ × ℝ =>
            ∫ θ in (0 : ℝ)..Real.pi, iwasawaPullbackG f (p.1, p.2, θ)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_un 0 Real.pi
        exact hpow.mul (continuousAt_const.mul hint_c.continuousAt)
      · have hopen : IsOpen {p : ℝ × ℝ | p.2 < c₁} := isOpen_lt continuous_snd continuous_const
        have hy₀_lt : y₀ < c₁ := by linarith
        have hev : gR =ᶠ[nhds (x₀, y₀)] fun _ => (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hy₀_lt] with p hp
          exact hgR_supp p (fun hmem => not_lt.mpr hmem.2.1 hp)
        exact continuousAt_const.congr hev.symm
    have hgR_int : Integrable gR ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hsupp_sub : Function.support gR ⊆ Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂ := fun p hp => by
        by_contra hnot; exact hp (hgR_supp p hnot)
      exact hgR_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) hsupp_sub)
    rw [MeasureTheory.integral_prod_symm _ hgR_int]
    have hout : (∫ y : ℝ, ∫ x : ℝ, gR (x, y)) = ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, gR (x, y) := by
      rw [intervalIntegral.integral_of_le hc₁₂.le]
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := c₁))] with y hy_ne
      by_cases hy : y ∈ Set.Ioc c₁ c₂
      · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀),
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := -R₀))] with x hx
        by_cases hxI : x ∈ Set.Ioc (-R₀) R₀
        · rw [Set.indicator_of_mem hxI]
        · rw [Set.indicator_of_notMem hxI]
          have hnot_Icc : x ∉ Set.Icc (-R₀) R₀ := fun ⟨h1, h2⟩ =>
            hxI ⟨lt_of_le_of_ne h1 (Ne.symm hx), h2⟩
          exact hgR_supp (x, y) (fun hm => hnot_Icc hm.1)
      · rw [Set.indicator_of_notMem hy]
        have hnot_Icc : y ∉ Set.Icc c₁ c₂ := fun ⟨h1, h2⟩ =>
          hy ⟨lt_of_le_of_ne h1 (Ne.symm hy_ne), h2⟩
        have hzero : ∀ x : ℝ, gR (x, y) = 0 := fun x => hgR_supp (x, y) (fun hm => hnot_Icc hm.2)
        simp [hzero]
    rw [hout]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hc₁₂.le] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hgR_eq]
    simp only [hy_pos, ↓reduceDIte]
  -- 8. Pull `π⁻¹` outside and swap `θ`-integral to the outside via Fubini on the compact cube!
  have hswap : (∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, ((y ^ (-2 : ℤ) : ℝ) : ℂ) *
        (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, iwasawaPullbackG f (x, y, θ))) =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ) := by
    have h1 : (∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, ((y ^ (-2 : ℤ) : ℝ) : ℂ) *
        (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, iwasawaPullbackG f (x, y, θ))) =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
        ∫ θ in (0 : ℝ)..Real.pi, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      refine intervalIntegral.integral_congr fun x _ => ?_
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    rw [h1]
    congr 1
    have hswap1 : ∀ y ∈ Set.Icc c₁ c₂,
        (∫ x in (-R₀)..R₀, ∫ θ in (0 : ℝ)..Real.pi,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R₀)..R₀,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ) := by
      intro y _
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀),
        intervalIntegral.integral_of_le Real.pi_pos.le]
      have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (p.1, y, p.2))
          (Set.Icc (-R₀) R₀ ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
        (continuousOn_const.mul (hf_cont.comp (continuous_fst.prodMk
          (continuous_const.prodMk continuous_snd))).continuousOn)
      have h_int : Integrable (Function.uncurry fun x θ =>
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ))
          ((volume.restrict (Set.Ioc (-R₀) R₀)).prod (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
        rw [Measure.prod_restrict]
        exact (hc2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap h_int
    have h2 : (∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, ∫ θ in (0 : ℝ)..Real.pi,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ)) =
        ∫ y in c₁..c₂, ∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R₀)..R₀,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ) :=
      intervalIntegral.integral_congr fun y hy => by
        rw [Set.uIcc_of_le hc₁₂.le] at hy; exact hswap1 y hy
    rw [h2]
    have hcont_yθ : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ x in (-R₀)..R₀, ((p.1 ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, p.1, p.2))
        (Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi) := by
      have hfac : ∀ p : ℝ × ℝ,
          (∫ x in (-R₀)..R₀, ((p.1 ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, p.1, p.2)) =
          ((p.1 ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R₀)..R₀, iwasawaPullbackG f (x, p.1, p.2) :=
        fun p => intervalIntegral.integral_const_mul _ _
      simp_rw [hfac]
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul ?_
      · refine ContinuousOn.zpow₀ continuous_fst.continuousOn (-2 : ℤ) ?_
        rintro ⟨y, θ⟩ ⟨hy, _⟩; exact Or.inl (lt_of_lt_of_le hc₁ hy.1).ne'
      · have hg : Continuous (fun p : (ℝ × ℝ) × ℝ => iwasawaPullbackG f (p.2, p.1.1, p.1.2)) :=
          hf_cont.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg (-R₀) R₀).continuousOn
    simp_rw [intervalIntegral.integral_of_le hc₁₂.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    have h_int_yθ : Integrable (Function.uncurry fun y θ =>
        ∫ x in (-R₀)..R₀, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ))
        ((volume.restrict (Set.Ioc c₁ c₂)).prod (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (hcont_yθ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap h_int_yθ
  -- Combine `hh_int_eq_mF`, `hH_coord`, `hswap` and multiply by `π`!
  have hcomb : ((Real.pi⁻¹ : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
      ((y ^ (-2 : ℤ) : ℝ) : ℂ) * iwasawaPullbackG f (x, y, θ)) =
      ((Real.pi / 3 : ℝ) : ℂ) * mF F := by
    rw [← hswap, ← hH_coord, hh_int_eq_mF]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmul := congr_arg ((Real.pi : ℂ) * ·) hcomb
  simp only [← mul_assoc] at hmul
  have hpi_cancel : (Real.pi : ℂ) * ((Real.pi⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv, mul_inv_cancel₀ hpi]
  rw [hpi_cancel, one_mul] at hmul
  rw [hmul]
  congr 1
  push_cast
  ring

/-! ### 4. Lemma 7.2 Smooth Dyadic Shells and Exact Partition of Unity on `X` -/

/-- Smooth decreasing height cutoff `χ(y) = smoothStep ((y - 2) / 2)`:
    equals `1` on `y ≤ 2`, `0` on `y ≥ 4`, and lies in `[0, 1]` everywhere. -/
noncomputable def shellChi (y : ℝ) : ℝ := smoothStep ((y - 2) / 2)

lemma shellChi_contDiff : ContDiff ℝ ∞ shellChi :=
  smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)

lemma shellChi_nonneg (y : ℝ) : 0 ≤ shellChi y := smoothStep_nonneg _

lemma shellChi_le_one (y : ℝ) : shellChi y ≤ 1 := smoothStep_le_one _

lemma shellChi_eq_one {y : ℝ} (hy : y ≤ 2) : shellChi y = 1 :=
  smoothStep_eq_one (by linarith)

lemma shellChi_eq_zero {y : ℝ} (hy : 4 ≤ y) : shellChi y = 0 :=
  smoothStep_eq_zero (by linarith)

/-- Base dyadic radial-height shell `χ₁(y) = χ(y / 2) - χ(y)`, supported on `[2, 8]` with `χ₁(4) = 1`. -/
noncomputable def shellChi1 (y : ℝ) : ℝ := shellChi (y / 2) - shellChi y

lemma shellChi1_contDiff : ContDiff ℝ ∞ shellChi1 :=
  (shellChi_contDiff.comp (contDiff_id.div_const 2)).sub shellChi_contDiff

lemma shellChi1_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ shellChi1 y := by
  unfold shellChi1 shellChi
  have hle : (y / 2 - 2) / 2 ≤ (y - 2) / 2 := by linarith
  linarith [smoothStep_antitone hle]

lemma shellChi1_le_one (y : ℝ) : shellChi1 y ≤ 1 := by
  unfold shellChi1; linarith [shellChi_le_one (y / 2), shellChi_nonneg y]

lemma shellChi1_eq_zero_of_le {y : ℝ} (hy : y ≤ 2) : shellChi1 y = 0 := by
  unfold shellChi1
  rw [shellChi_eq_one (by linarith), shellChi_eq_one hy, sub_self]

lemma shellChi1_eq_zero_of_ge {y : ℝ} (hy : 8 ≤ y) : shellChi1 y = 0 := by
  unfold shellChi1
  rw [shellChi_eq_zero (by linarith), shellChi_eq_zero (by linarith), sub_self]

lemma shellChi1_four : shellChi1 4 = 1 := by
  unfold shellChi1
  rw [show (4 : ℝ) / 2 = 2 by norm_num, shellChi_eq_one le_rfl, shellChi_eq_zero le_rfl, sub_zero]

/-- Smooth dyadic vertical shell `v_j(z) = ∑'_{c ∈ Γ_∞ \ Γ} χ₁(Im(c • z) / 2^j)` on `X = Γ \ G`. -/
noncomputable def shellV (j : ℕ) (x : PhaseSpaceX) : ℝ :=
  Quot.lift (fun g : GroupG => ∑' c : GammaInfCoset, shellChi1 (cosetIm c (gToH g) / (2 : ℝ) ^ j))
    (fun g₁ g₂ ⟨γ, hγ⟩ => by
      rw [← hγ, gToH_gamma_mul]
      let e := cosetRightMulEquiv γ
      rw [← e.tsum_eq (fun c => shellChi1 (cosetIm c (gToH g₁) / (2 : ℝ) ^ j))]
      congr 1; funext c
      change shellChi1 (cosetIm (cosetRightMul c γ) (gToH g₁) / (2 : ℝ) ^ j) = _
      rw [cosetIm_rightMul]) x

/-- Compact anchor observable `v₀ = shellV 0` (Lemma 7.2). -/
noncomputable def anchor_v0 : PhaseSpaceX → ℝ := shellV 0

/-- Compact core cutoff `C₁(z) = 1 - ∑'_{c ∈ Γ_∞ \ Γ} (1 - χ(Im(c • z)))` on `X = Γ \ G`. -/
noncomputable def shellC1 (x : PhaseSpaceX) : ℝ :=
  Quot.lift (fun g : GroupG => 1 - ∑' c : GammaInfCoset, (1 - shellChi (cosetIm c (gToH g))))
    (fun g₁ g₂ ⟨γ, hγ⟩ => by
      rw [← hγ, gToH_gamma_mul]
      let e := cosetRightMulEquiv γ
      congr 1
      rw [← e.tsum_eq (fun c => 1 - shellChi (cosetIm c (gToH g₁)))]
      congr 1; funext c
      change 1 - shellChi (cosetIm (cosetRightMul c γ) (gToH g₁)) = _
      rw [cosetIm_rightMul]) x

/-- Truncated dyadic height cutoff `C_D = C₁ + ∑_{j < n₀} v_j` for `D = 2^{n₀}` (Lemma 7.2). -/
noncomputable def shellCD (n₀ : ℕ) (x : PhaseSpaceX) : ℝ :=
  shellC1 x + ∑ j ∈ Finset.range n₀, shellV j x

/-- Smooth cusp cutoff `1 - C_D` supported on `y ≥ 2 D` (`D = 2^{n₀}`) on `ModularGroup.fd`. -/
noncomputable def cuspCutoff (n₀ : ℕ) (x : PhaseSpaceX) : ℝ :=
  1 - shellCD n₀ x

/-- Exact partition of unity on `X`: `C₁ + ∑_{j < n₀} v_j + (1 - C_D) = 1`. -/
theorem dyadic_shell_partition (n₀ : ℕ) (x : PhaseSpaceX) :
    shellC1 x + (∑ j ∈ Finset.range n₀, shellV j x) + cuspCutoff n₀ x = 1 := by
  unfold cuspCutoff shellCD; ring

/-- On the fundamental domain `ModularGroup.fd`, only the identity coset contributes to `v_j`,
    so `shellV j (projX (iwasawaRaw z θ)) = shellChi1 (z.im / 2^j)` (supported on `z.im ∈ [2^{j+1}, 2^{j+3}]`). -/
theorem shellV_eq_on_fd (j : ℕ) {z : ℍ} (hz : z ∈ ModularGroup.fd) (θ : ℝ) :
    shellV j (projX (iwasawaRaw z θ)) = shellChi1 (z.im / (2 : ℝ) ^ j) := by
  change (∑' c : GammaInfCoset, shellChi1 (cosetIm c (gToH (iwasawaRaw z θ)) / (2 : ℝ) ^ j)) = _
  rw [gToH_iwasawaRaw, tsum_eq_single (toGammaInfCoset 1)]
  · rw [cosetIm_mk, pslSmul_one]
  · intro c hc
    apply shellChi1_eq_zero_of_le
    have hlt := cosetIm_lt_two_of_ne_one hc hz
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- On `ModularGroup.fd`, `shellC1 (projX (iwasawaRaw z θ)) = shellChi z.im` (supported on `z.im ≤ 4`). -/
theorem shellC1_eq_on_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) (θ : ℝ) :
    shellC1 (projX (iwasawaRaw z θ)) = shellChi z.im := by
  change 1 - (∑' c : GammaInfCoset, (1 - shellChi (cosetIm c (gToH (iwasawaRaw z θ))))) = _
  rw [gToH_iwasawaRaw, tsum_eq_single (toGammaInfCoset 1)]
  · rw [cosetIm_mk, pslSmul_one]; ring
  · intro c hc
    have hlt := cosetIm_lt_two_of_ne_one hc hz
    rw [shellChi_eq_one hlt.le, sub_self]

/-- Exact telescoping identity on `ModularGroup.fd`:
    `shellCD n₀ (projX (iwasawaRaw z θ)) = shellChi (z.im / 2^{n₀})`. -/
theorem shellCD_eq_on_fd (n₀ : ℕ) {z : ℍ} (hz : z ∈ ModularGroup.fd) (θ : ℝ) :
    shellCD n₀ (projX (iwasawaRaw z θ)) = shellChi (z.im / (2 : ℝ) ^ n₀) := by
  unfold shellCD
  rw [shellC1_eq_on_fd hz θ]
  have hsum : ∑ j ∈ Finset.range n₀, shellV j (projX (iwasawaRaw z θ)) =
      ∑ j ∈ Finset.range n₀, (shellChi (z.im / (2 : ℝ) ^ (j + 1)) - shellChi (z.im / (2 : ℝ) ^ j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shellV_eq_on_fd j hz θ]
    unfold shellChi1
    congr 2
    rw [div_div, pow_succ]
  rw [hsum, Finset.sum_range_sub (fun j => shellChi (z.im / (2 : ℝ) ^ j)) n₀]
  simp

/-- Cusp cutoff bounds on `ModularGroup.fd`:
    `0 ≤ cuspCutoff n₀ ≤ 1`, vanishes on `y ≤ 2 * 2^{n₀}`, and equals `1` on `y ≥ 4 * 2^{n₀}`. -/
theorem cuspCutoff_bounds_on_fd (n₀ : ℕ) {z : ℍ} (hz : z ∈ ModularGroup.fd) (θ : ℝ) :
    0 ≤ cuspCutoff n₀ (projX (iwasawaRaw z θ)) ∧
    cuspCutoff n₀ (projX (iwasawaRaw z θ)) ≤ 1 ∧
    (z.im ≤ 2 * (2 : ℝ) ^ n₀ → cuspCutoff n₀ (projX (iwasawaRaw z θ)) = 0) ∧
    (4 * (2 : ℝ) ^ n₀ ≤ z.im → cuspCutoff n₀ (projX (iwasawaRaw z θ)) = 1) := by
  unfold cuspCutoff
  rw [shellCD_eq_on_fd n₀ hz θ]
  refine ⟨by linarith [shellChi_le_one (z.im / (2 : ℝ) ^ n₀)],
    by linarith [shellChi_nonneg (z.im / (2 : ℝ) ^ n₀)], ?_, ?_⟩
  · intro h
    rw [shellChi_eq_one ((div_le_iff₀ (by positivity)).mpr h), sub_self]
  · intro h
    rw [shellChi_eq_zero ((le_div_iff₀ (by positivity)).mpr h), sub_zero]

/-- Base dyadic difference `F_base(x, y) = α(x) (χ₁(y / 2) - (1 / 2) χ₁(y))` (`[Tho26, §4.3]`). -/
noncomputable def dyadicFBase (x y : ℝ) : ℝ :=
  alphaBump x * (shellChi1 (y / 2) - (1 / 2 : ℝ) * shellChi1 y)

lemma dyadicFBase_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => dyadicFBase p.1 p.2) :=
  (alphaBump_contDiff.comp contDiff_fst).mul
    ((shellChi1_contDiff.comp (contDiff_snd.div_const 2)).sub
      (contDiff_const.mul (shellChi1_contDiff.comp contDiff_snd)))

lemma dyadicFBase_supp {x y : ℝ} (h : x ≤ -1 ∨ 1 ≤ x ∨ y ≤ 2 ∨ 16 ≤ y) :
    dyadicFBase x y = 0 := by
  unfold dyadicFBase
  rcases h with hx | hx | hy | hy
  · rw [alphaBump_eq_zero_of_outside (Or.inl hx), zero_mul]
  · rw [alphaBump_eq_zero_of_outside (Or.inr hx), zero_mul]
  · rw [shellChi1_eq_zero_of_le (by linarith), shellChi1_eq_zero_of_le hy]; ring
  · rw [shellChi1_eq_zero_of_ge (by linarith), shellChi1_eq_zero_of_ge (by linarith)]; ring

/-- Exact zero hyperbolic integral of `dyadicFBase`:
    `∫_{y=2}^{16} ∫_{x=-1}^1 y⁻² F_base(x, y) dx dy = 0`. -/
theorem dyadicFBase_zero_hyperbolic_integral :
    ∫ y in (2 : ℝ)..16, ∫ x in (-1 : ℝ)..1, y ^ (-2 : ℤ) * dyadicFBase x y = 0 := by
  have h1 : ∀ y : ℝ, ∫ x in (-1 : ℝ)..1, y ^ (-2 : ℤ) * dyadicFBase x y =
      (y ^ (-2 : ℤ) * (shellChi1 (y / 2) - (1 / 2 : ℝ) * shellChi1 y)) *
        ∫ x in (-1 : ℝ)..1, alphaBump x := fun y => by
    have heq : (fun x => y ^ (-2 : ℤ) * dyadicFBase x y) =
        fun x => (y ^ (-2 : ℤ) * (shellChi1 (y / 2) - (1 / 2 : ℝ) * shellChi1 y)) * alphaBump x := by
      funext x; unfold dyadicFBase; ring
    rw [heq, intervalIntegral.integral_const_mul]
  simp_rw [h1, intervalIntegral.integral_mul_const]
  suffices hy0 : ∫ y in (2 : ℝ)..16, y ^ (-2 : ℤ) * (shellChi1 (y / 2) - (1 / 2 : ℝ) * shellChi1 y) = 0 by
    rw [hy0, zero_mul]
  have hcont1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * shellChi1 (y / 2)) (Set.uIcc 2 16) := by
    refine ContinuousOn.mul ?_ (shellChi1_contDiff.continuous.comp (continuous_id.div_const 2)).continuousOn
    refine ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 16)] at hy
    exact Or.inl (show y ≠ 0 by linarith [hy.1])
  have hcont2 : ContinuousOn (fun y : ℝ => (1 / 2 : ℝ) * (y ^ (-2 : ℤ) * shellChi1 y)) (Set.uIcc 2 16) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ shellChi1_contDiff.continuous.continuousOn)
    refine ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 16)] at hy
    exact Or.inl (show y ≠ 0 by linarith [hy.1])
  have hsplit : (fun y : ℝ => y ^ (-2 : ℤ) * (shellChi1 (y / 2) - (1 / 2 : ℝ) * shellChi1 y)) =
      fun y => y ^ (-2 : ℤ) * shellChi1 (y / 2) - (1 / 2 : ℝ) * (y ^ (-2 : ℤ) * shellChi1 y) := by
    funext y; ring
  rw [hsplit, intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
    intervalIntegral.integral_const_mul]
  -- Change of variables `y = 2 u` on the first integral!
  have hcov : ∫ y in (2 : ℝ)..16, y ^ (-2 : ℤ) * shellChi1 (y / 2) =
      (1 / 2 : ℝ) * ∫ u in (1 : ℝ)..8, u ^ (-2 : ℤ) * shellChi1 u := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => (2 * u) ^ (-2 : ℤ) * shellChi1 u) (a := (1 : ℝ)) (b := 8) (c := (2 : ℝ))
    have hscale := intervalIntegral.integral_comp_div
      (f := fun u : ℝ => u ^ (-2 : ℤ) * shellChi1 u) (a := (2 : ℝ)) (b := 16) (c := (2 : ℝ)) (by norm_num)
    have hrew : (fun y : ℝ => y ^ (-2 : ℤ) * shellChi1 (y / 2)) =
        fun y => (1 / 4 : ℝ) * ((y / 2) ^ (-2 : ℤ) * shellChi1 (y / 2)) := by
      funext y
      rw [div_zpow, zpow_neg, zpow_two, zpow_neg, zpow_two]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, hscale]
    norm_num [smul_eq_mul]; ring
  -- Both `1..8` and `2..16` equal `2..8` since `shellChi1` vanishes outside `[2, 8]`!
  have hI1 : ∫ u in (1 : ℝ)..8, u ^ (-2 : ℤ) * shellChi1 u =
      ∫ u in (2 : ℝ)..8, u ^ (-2 : ℤ) * shellChi1 u := by
    have hc : ContinuousOn (fun u : ℝ => u ^ (-2 : ℤ) * shellChi1 u) (Set.Icc 1 8) := by
      refine ContinuousOn.mul ?_ shellChi1_contDiff.continuous.continuousOn
      exact ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun u hu => Or.inl (show u ≠ 0 by linarith [hu.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.mono (by intro u hu; rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
      (hc.mono (by intro u hu; rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 8)] at hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable]
    have h0 : ∫ u in (1 : ℝ)..2, u ^ (-2 : ℤ) * shellChi1 u = 0 := by
      have hcongr : ∫ u in (1 : ℝ)..2, u ^ (-2 : ℤ) * shellChi1 u = ∫ _u in (1 : ℝ)..2, (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
          rw [shellChi1_eq_zero_of_le hu.2, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h0, zero_add]
  have hI2 : ∫ y in (2 : ℝ)..16, y ^ (-2 : ℤ) * shellChi1 y =
      ∫ u in (2 : ℝ)..8, u ^ (-2 : ℤ) * shellChi1 u := by
    have hc : ContinuousOn (fun u : ℝ => u ^ (-2 : ℤ) * shellChi1 u) (Set.Icc 2 16) := by
      refine ContinuousOn.mul ?_ shellChi1_contDiff.continuous.continuousOn
      exact ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun u hu => Or.inl (show u ≠ 0 by linarith [hu.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.mono (by intro u hu; rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 8)] at hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
      (hc.mono (by intro u hu; rw [Set.uIcc_of_le (by norm_num : (8 : ℝ) ≤ 16)] at hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable]
    have h0 : ∫ u in (8 : ℝ)..16, u ^ (-2 : ℤ) * shellChi1 u = 0 := by
      have hcongr : ∫ u in (8 : ℝ)..16, u ^ (-2 : ℤ) * shellChi1 u = ∫ _u in (8 : ℝ)..16, (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by norm_num : (8 : ℝ) ≤ 16)] at hu
          rw [shellChi1_eq_zero_of_ge hu.1, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h0, add_zero]
  rw [hcov, hI1, hI2, sub_self]

/-- Exact `ℤ`-periodization identity at dyadic scale `q = 2^j`:
    `(1 / q) ∑_{n : ℤ} dyadicFBase ((x + n) / q) (y / q) = χ₁(y / 2^{j+1}) - (1 / 2) χ₁(y / 2^j)`. -/
theorem dyadic_periodization_scale (j : ℕ) (x y : ℝ) :
    let q : ℕ := 2 ^ j
    ((q : ℝ)⁻¹) * (∑' n : ℤ, dyadicFBase ((x + (n : ℝ)) / (q : ℝ)) (y / (q : ℝ))) =
      shellChi1 (y / (2 : ℝ) ^ (j + 1)) - (1 / 2 : ℝ) * shellChi1 (y / (2 : ℝ) ^ j) := by
  intro q
  have hq_pos : 0 < q := pow_pos (by norm_num) j
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_pow : (q : ℝ) = (2 : ℝ) ^ j := by dsimp [q]; push_cast; rfl
  have hfact : (fun n : ℤ => dyadicFBase ((x + (n : ℝ)) / (q : ℝ)) (y / (q : ℝ))) =
      fun n : ℤ => alphaBump ((x + (n : ℝ)) / (q : ℝ)) *
        (shellChi1 (y / (2 : ℝ) ^ (j + 1)) - (1 / 2 : ℝ) * shellChi1 (y / (2 : ℝ) ^ j)) := by
    funext n; unfold dyadicFBase
    rw [hq_pow, div_div, pow_succ]
  rw [hfact, tsum_mul_right, ← mul_assoc]
  suffices hsum : ∑' n : ℤ, alphaBump ((x + (n : ℝ)) / (q : ℝ)) = (q : ℝ) by
    rw [hsum, inv_mul_cancel₀ hqR_pos.ne', one_mul]
  -- Split `n = q * m + r` via `Equiv (ℤ × Fin q) ≃ ℤ`!
  let e : ℤ × Fin q ≃ ℤ :=
    { toFun := fun p => (q : ℤ) * p.1 + (p.2.1 : ℤ)
      invFun := fun n => (n / (q : ℤ), ⟨(n % (q : ℤ)).toNat, by
        have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq_pos.ne')
        have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hq_pos)
        omega⟩)
      left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
        ext
        · dsimp only
          rw [mul_comm, Int.mul_add_ediv_right _ _ hqZ.ne', Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr), add_zero]
        · dsimp only
          rw [mul_comm, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
          exact Int.toNat_natCast r
      right_inv := fun n => by
        dsimp only
        have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq_pos.ne')
        rw [Int.toNat_of_nonneg hnn]
        exact Int.mul_ediv_add_emod n (q : ℤ) }
  rw [← e.tsum_eq]
  let M : ℤ := ⌈|x| / (q : ℝ)⌉ + 3
  have he_div : ∀ (m : ℤ) (r : Fin q),
      (x + (e (m, r) : ℝ)) / (q : ℝ) = (x + (r.1 : ℝ)) / (q : ℝ) + (m : ℝ) := fun m r => by
    change (x + (((q : ℤ) * m + (r.1 : ℤ) : ℤ) : ℝ)) / (q : ℝ) = _
    push_cast; field_simp [hqR_pos.ne']; ring
  have hzero_out : ∀ (m : ℤ) (r : Fin q), m ∉ Finset.Icc (-M) M →
      alphaBump ((x + (e (m, r) : ℝ)) / (q : ℝ)) = 0 := by
    intro m r hm
    rw [he_div]
    apply alphaBump_eq_zero_of_outside
    simp only [Finset.mem_Icc] at hm
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) / (q : ℝ) := by positivity
    have hr1 : (r.1 : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqR_pos]; exact_mod_cast r.2.le
    have hx_le : |x| / (q : ℝ) ≤ (M : ℝ) - 3 := by
      have := Int.le_ceil (|x| / (q : ℝ)); dsimp [M]; push_cast; linarith
    have hx_b : -((M : ℝ) - 3) ≤ x / (q : ℝ) ∧ x / (q : ℝ) ≤ (M : ℝ) - 3 :=
      abs_le.mp (show |x / (q : ℝ)| ≤ (M : ℝ) - 3 by rwa [abs_div, abs_of_pos hqR_pos])
    have hm_or : m < -M ∨ M < m := by omega
    rcases hm_or with h | h
    · left
      have hmR : (m : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast (show m ≤ -M - 1 by omega)
      rw [add_div]; linarith [hx_b.2]
    · right
      have hmR : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show M + 1 ≤ m by omega)
      rw [add_div]; linarith [hx_b.1]
  rw [tsum_eq_sum (s := Finset.Icc (-M) M ×ˢ (Finset.univ : Finset (Fin q))) (fun ⟨m, r⟩ hp => by
    apply hzero_out m r
    intro hm; exact hp (Finset.mem_product.mpr ⟨hm, Finset.mem_univ r⟩))]
  rw [Finset.sum_product_right]
  have hinner : ∀ r : Fin q,
      ∑ m ∈ Finset.Icc (-M) M, alphaBump ((x + (e (m, r) : ℝ)) / (q : ℝ)) = 1 := fun r => by
    have hts : (∑' m : ℤ, alphaBump ((x + (e (m, r) : ℝ)) / (q : ℝ))) =
        ∑ m ∈ Finset.Icc (-M) M, alphaBump ((x + (e (m, r) : ℝ)) / (q : ℝ)) :=
      tsum_eq_sum (fun m hm => hzero_out m r hm)
    rw [← hts]
    simp_rw [he_div]
    exact tsum_alphaBump_add_int _
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end EffectiveQUE.RealObjects.RealPropLift



