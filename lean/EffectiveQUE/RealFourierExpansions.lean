-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealBaseFourier
public import EffectiveQUE.RealKirillovBridge
public import EffectiveQUE.RealHoloUnfolding
public import EffectiveQUE.LaguerreMoments
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raised Maass and Holomorphic Fourier Expansions and Horizontal Parseval Bounds

Proves from first principles (avoiding term-by-term differentiation of Fourier series):
1. Exact Iwasawa coordinate formulas at `θ = 0` for `maassR` and `maassD` on weight-`2k` smooth
   functions (`maassR_iwasawa_zero`, `maassD_iwasawa_zero`).
2. Horizontal `x`-Fourier coefficient ODEs under `maassR` and `maassD` via Leibniz differentiation
   in `y` and integration by parts in `x` (`xFourierCoeff_maassR`, `xFourierCoeff_maassD`).
3. Raised Maass Fourier expansion (`maass_psiFun_fourier_coeff`) for every `k ∈ ℤ` from
   `inp.maass_base_fourier`, `φ.psiFun_raise`, `φ.psiFun_lower`, `φ.phase_step`, and
   `RealKirillovBridge.kirillovJ_shift`, plus horizontal Parseval cross-correlation bounds
   (`maass_horizontal_cross_bound`, `maass_horizontal_cross_bound_neg`) and cusp-escape Parseval
   identity (`maass_horizontal_parseval`).
4. Raised holomorphic Fourier expansion (`holo_psiPlusFun_fourier_coeff_exact`,
   `holo_psiPlusFun_fourier_coeff`) for every `j ∈ ℕ` from `inp.holo_base_fourier`,
   `f.psiPlusFun_raise`, and `target5_laguerre_exact_moments.1`, plus horizontal Parseval
   cross-correlation bounds (`holo_horizontal_cross_bound`, `holo_horizontal_cross_bound_neg`)
   and cusp-escape Parseval identity (`holo_horizontal_parseval`).
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealFourierExpansions

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory EffectiveQUE

/-! ### 1. Horizontal Periodicity and Exact Iwasawa Formulas for `maassR`, `maassD` -/

/-- The modular translation `x ↦ x + 1` acts trivially on `X = PSL(2, ℤ) \ PSL(2, ℝ)`. -/
theorem projX_iwasawaRaw_add_one (x y θ : ℝ) (hy : 0 < y) :
    projX (iwasawaRaw ⟨⟨x + 1, y⟩, hy⟩ θ) = projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) := by
  let T : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hT : slZToSLR T = slN 1 := by
    apply Subtype.ext; ext i j
    change (Int.castRingHom ℝ) ((T : Matrix (Fin 2) (Fin 2) ℤ) i j) =
      (slN 1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [T, slN]
  have hN : slN 1 * slN x = slN (x + 1) := by
    apply Subtype.ext; ext i j
    change ((slN 1 : Matrix (Fin 2) (Fin 2) ℝ) * (slN x : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      (slN (x + 1) : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [slN, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  symm
  apply Quot.sound
  refine ⟨QuotientGroup.mk T, ?_⟩
  change gammaToG (QuotientGroup.mk T) * iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ =
    iwasawaRaw ⟨⟨x + 1, y⟩, hy⟩ θ
  unfold gammaToG iwasawaRaw toG
  have hmap : QuotientGroup.map (Subgroup.center SL(2, ℤ)) (Subgroup.center SL(2, ℝ)) slZToSLR
      (fun γ hγ => slZToSLR_maps_center γ hγ) (QuotientGroup.mk T) =
      QuotientGroup.mk (slZToSLR T) := rfl
  rw [hmap, ← QuotientGroup.mk_mul, hT]
  congr 1
  change slN 1 * (slN x * slA y hy * slK θ) = slN (x + 1) * slA y hy * slK θ
  rw [← mul_assoc, ← mul_assoc, hN]

private lemma iwasawaPullback_add_one (f : PhaseSpaceX → ℂ) (x y θ : ℝ) :
    iwasawaPullback f (x + 1, y, θ) = iwasawaPullback f (x, y, θ) := by
  unfold iwasawaPullback
  split_ifs with hy
  · exact congrArg f (projX_iwasawaRaw_add_one x y θ hy)
  · rfl

private lemma slK_add (θ φ : ℝ) : slK θ * slK φ = slK (θ + φ) := by
  apply Subtype.ext; ext i j
  change ((slK θ : Matrix (Fin 2) (Fin 2) ℝ) * (slK φ : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    (slK (θ + φ) : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma rightMulX_iwasawaRaw_rotKG (x y θ φ : ℝ) (hy : 0 < y) :
    rightMulX (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ)) (rotKG φ) =
      projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ (θ + φ)) := by
  change projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ * rotKG φ) = _
  congr 1; unfold iwasawaRaw rotKG toG
  rw [← QuotientGroup.mk_mul, mul_assoc, slK_add]

private lemma iwasawaPullback_weight (f : PhaseSpaceX → ℂ) (k : ℤ) (hw : HasWeight k f)
    (x y θ : ℝ) (hy : 0 < y) :
    iwasawaPullback f (x, y, θ) =
      Complex.exp (2 * (k : ℂ) * (θ : ℂ) * Complex.I) *
        f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) := by
  simp only [iwasawaPullback, hy, ↓reduceDIte]
  have hrot := rightMulX_iwasawaRaw_rotKG x y 0 θ hy
  rw [zero_add] at hrot
  rw [← hrot]
  exact hw (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) θ

/-- Angular derivative `∂_θ f(x, y, 0) = 2 i k f(x, y, 0)` for weight-`2k` functions. -/
theorem hasDerivAt_iwasawaPullback_theta (f : PhaseSpaceX → ℂ) (k : ℤ) (hw : HasWeight k f)
    (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun θ : ℝ => iwasawaPullback f (x, y, θ))
      (2 * (k : ℂ) * Complex.I * f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) 0 := by
  have heq : (fun θ : ℝ => iwasawaPullback f (x, y, θ)) =
      fun θ : ℝ => Complex.exp ((θ : ℂ) * (2 * (k : ℂ) * Complex.I)) *
        f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) := by
    funext θ
    rw [iwasawaPullback_weight f k hw x y θ hy]
    congr 2; ring
  rw [heq]
  have hlin : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (2 * (k : ℂ) * Complex.I))
      (2 * (k : ℂ) * Complex.I) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (2 * (k : ℂ) * Complex.I)
  have hexp : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * (2 * (k : ℂ) * Complex.I)))
      (Complex.exp (((0 : ℝ) : ℂ) * (2 * (k : ℂ) * Complex.I)) * (2 * (k : ℂ) * Complex.I)) 0 :=
    (Complex.hasDerivAt_exp _).comp (0 : ℝ) hlin
  have hmul := hexp.mul_const (f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)))
  refine hmul.congr_deriv ?_
  simp [mul_assoc, mul_comm, mul_left_comm]

private lemma isOpen_yPos : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

private lemma differentiableAt_iwasawaPullback {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x y θ : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (iwasawaPullback f) (x, y, θ) :=
  (hf.contDiffAt (isOpen_yPos.mem_nhds hy)).differentiableAt (by simp)

private lemma fderiv_apply_e1 {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x y θ : ℝ) (hy : 0 < y) :
    fderiv ℝ (iwasawaPullback f) (x, y, θ) (1, 0, 0) =
      deriv (fun u : ℝ => iwasawaPullback f (u, y, θ)) x := by
  have hd := (differentiableAt_iwasawaPullback hf x y θ hy).hasFDerivAt
  have hγ : HasDerivAt (fun u : ℝ => (u, y, θ)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x θ))
  exact (hd.comp_hasDerivAt x hγ).deriv.symm

private lemma fderiv_apply_e2 {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x y θ : ℝ) (hy : 0 < y) :
    fderiv ℝ (iwasawaPullback f) (x, y, θ) (0, 1, 0) =
      deriv (fun u : ℝ => iwasawaPullback f (x, u, θ)) y := by
  have hd := (differentiableAt_iwasawaPullback hf x y θ hy).hasFDerivAt
  have hγ : HasDerivAt (fun u : ℝ => (x, u, θ)) (0, 1, 0) y :=
    (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y θ))
  exact (hd.comp_hasDerivAt y hγ).deriv.symm

private lemma fderiv_apply_e3 {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x y θ : ℝ) (hy : 0 < y) :
    fderiv ℝ (iwasawaPullback f) (x, y, θ) (0, 0, 1) =
      deriv (fun u : ℝ => iwasawaPullback f (x, y, u)) θ := by
  have hd := (differentiableAt_iwasawaPullback hf x y θ hy).hasFDerivAt
  have hγ : HasDerivAt (fun u : ℝ => (x, y, u)) (0, 0, 1) θ :=
    (hasDerivAt_const θ x).prodMk ((hasDerivAt_const θ y).prodMk (hasDerivAt_id θ))
  exact (hd.comp_hasDerivAt θ hγ).deriv.symm

private lemma slK_zero : slK 0 = 1 := by
  apply Subtype.ext; ext i j
  change (slK 0 : Matrix (Fin 2) (Fin 2) ℝ) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [slK]

private lemma slN_mul_slN (x₁ x₂ : ℝ) : slN x₁ * slN x₂ = slN (x₁ + x₂) := by
  apply Subtype.ext; ext i j
  change ((slN x₁ : Matrix (Fin 2) (Fin 2) ℝ) * (slN x₂ : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    (slN (x₁ + x₂) : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [slN, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma slA_mul_slA (y₁ y₂ : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    slA y₁ hy₁ * slA y₂ hy₂ = slA (y₁ * y₂) (mul_pos hy₁ hy₂) := by
  apply Subtype.ext; ext i j
  change ((slA y₁ hy₁ : Matrix (Fin 2) (Fin 2) ℝ) * (slA y₂ hy₂ : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    (slA (y₁ * y₂) (mul_pos hy₁ hy₂) : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [slA, Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_mul hy₁.le, mul_comm]

private lemma slA_mul_slN (y : ℝ) (hy : 0 < y) (u : ℝ) :
    slA y hy * slN u = slN (y * u) * slA y hy := by
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  apply Subtype.ext; ext i j
  change ((slA y hy : Matrix (Fin 2) (Fin 2) ℝ) * (slN u : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    ((slN (y * u) : Matrix (Fin 2) (Fin 2) ℝ) * (slA y hy : Matrix (Fin 2) (Fin 2) ℝ)) i j
  fin_cases i <;> fin_cases j <;> simp [slA, slN, Matrix.mul_apply, Fin.sum_univ_two]
  calc Real.sqrt y * u = (Real.sqrt y * Real.sqrt y) * u * (Real.sqrt y)⁻¹ := by field_simp [hne]
    _ = y * u * (Real.sqrt y)⁻¹ := by rw [hsq]

private lemma slExpH_eq_slA_exp (s : ℝ) :
    slExpH s = slA (Real.exp (2 * s)) (Real.exp_pos _) := by
  have hsq : Real.sqrt (Real.exp (2 * s)) = Real.exp s := by
    have h2 : Real.exp (2 * s) = (Real.exp s) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h2, Real.sqrt_sq (Real.exp_pos s).le]
  apply Subtype.ext; ext i j
  change (slExpH s : Matrix (Fin 2) (Fin 2) ℝ) i j =
    (slA (Real.exp (2 * s)) (Real.exp_pos _) : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [slExpH, slA, hsq, Real.exp_neg]

private lemma slExpEMinus_iwasawa (s : ℝ) :
    let v : ℝ := (s ^ 2 + 1)⁻¹
    let hv : 0 < v := inv_pos.mpr (by positivity)
    slN (s / (s ^ 2 + 1)) * slA v hv * slK (Real.arctan (-s)) = slExpEMinus s := by
  intro v hv
  have hden : (0 : ℝ) < s ^ 2 + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr hden
  have hsq_ne : Real.sqrt (s ^ 2 + 1) ≠ 0 := hsq_pos.ne'
  have hsq2 : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hden.le
  have hcos : Real.cos (Real.arctan s) = (Real.sqrt (s ^ 2 + 1))⁻¹ := by
    rw [Real.cos_arctan, one_div]; congr 2; ring
  have hsin : Real.sin (Real.arctan s) = s / Real.sqrt (s ^ 2 + 1) := by
    rw [Real.sin_arctan]; congr 2; ring
  have hsqv : Real.sqrt v = (Real.sqrt (s ^ 2 + 1))⁻¹ := by
    dsimp only [v]; rw [Real.sqrt_inv]
  apply Subtype.ext; ext i j
  change (((slN (s / (s ^ 2 + 1)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (slA v hv : Matrix (Fin 2) (Fin 2) ℝ)) *
      (slK (Real.arctan (-s)) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    (slExpEMinus s : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [slN, slA, slK, slExpEMinus, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin, hsqv]
  · field_simp [hsq_ne, hden.ne']; simp only [hsq2]; ring
  · field_simp [hsq_ne, hden.ne']; simp only [hsq2]; ring
  · field_simp [hsq_ne]
  · field_simp [hsq_ne]

private lemma derivLeft_E_zero (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (x y : ℝ) (hy : 0 < y) :
    derivLeft .E f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) =
      (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x := by
  have heq : (fun s : ℝ => f (rightMulX (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) (expDirG .E s))) =
      fun s : ℝ => iwasawaPullback f (x + y * s, y, 0) := by
    funext s
    simp only [iwasawaPullback, hy, ↓reduceDIte]
    congr 1
    change projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0 * expDirG .E s) =
      projX (iwasawaRaw ⟨⟨x + y * s, y⟩, hy⟩ 0)
    congr 1; unfold iwasawaRaw expDirG toG
    rw [← QuotientGroup.mk_mul]; congr 1
    change slN x * slA y hy * slK 0 * slN s = slN (x + y * s) * slA y hy * slK 0
    rw [slK_zero, mul_one, mul_one, mul_assoc, slA_mul_slN, ← mul_assoc, slN_mul_slN]
  have hd := (differentiableAt_iwasawaPullback hf x y 0 hy).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => x + y * s) y (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y).const_add x
  have hγ : HasDerivAt (fun s : ℝ => (x + y * s, y, (0 : ℝ))) (y, 0, 0) (0 : ℝ) :=
    h1.prodMk ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hγ0 : (x + y * (0 : ℝ), y, (0 : ℝ)) = (x, y, 0) := by simp
  have hcomp : HasDerivAt (fun s : ℝ => iwasawaPullback f (x + y * s, y, 0))
      (fderiv ℝ (iwasawaPullback f) (x, y, 0) (y, 0, 0)) (0 : ℝ) := by
    rw [← hγ0] at hd
    have hc := hd.comp_hasDerivAt (0 : ℝ) hγ
    rwa [hγ0] at hc
  unfold derivLeft
  rw [heq, hcomp.deriv]
  have hvec : (y, (0 : ℝ), (0 : ℝ)) = y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [hvec, map_smul, Complex.real_smul, fderiv_apply_e1 hf x y 0 hy]

private lemma derivLeft_EMinus_zero (f : PhaseSpaceX → ℂ) (k : ℤ) (hf : IsSmoothOnX f)
    (hw : HasWeight k f) (x y : ℝ) (hy : 0 < y) :
    derivLeft .EMinus f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) =
      (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x -
        2 * (k : ℂ) * Complex.I * f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun s =>
    (x + y * (s / (s ^ 2 + 1)), y * (s ^ 2 + 1)⁻¹, Real.arctan (-s))
  have heq : (fun s : ℝ => f (rightMulX (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) (expDirG .EMinus s))) =
      fun s : ℝ => iwasawaPullback f (γ s) := by
    funext s
    have hv : 0 < (s ^ 2 + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hyv : 0 < y * (s ^ 2 + 1)⁻¹ := mul_pos hy hv
    simp only [iwasawaPullback, γ, hyv, ↓reduceDIte]
    congr 1
    change projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0 * expDirG .EMinus s) =
      projX (iwasawaRaw ⟨⟨x + y * (s / (s ^ 2 + 1)), y * (s ^ 2 + 1)⁻¹⟩, hyv⟩ (Real.arctan (-s)))
    congr 1; unfold iwasawaRaw expDirG toG
    rw [← QuotientGroup.mk_mul]; congr 1
    dsimp only [UpperHalfPlane.re, UpperHalfPlane.im]
    rw [slK_zero, mul_one, ← slExpEMinus_iwasawa s]
    calc slN x * slA y hy * (slN (s / (s ^ 2 + 1)) * slA (s ^ 2 + 1)⁻¹ hv * slK (Real.arctan (-s)))
        = slN x * (slA y hy * slN (s / (s ^ 2 + 1))) * slA (s ^ 2 + 1)⁻¹ hv * slK (Real.arctan (-s)) := by
            simp [mul_assoc]
      _ = slN x * (slN (y * (s / (s ^ 2 + 1))) * slA y hy) * slA (s ^ 2 + 1)⁻¹ hv * slK (Real.arctan (-s)) := by
            rw [slA_mul_slN]
      _ = (slN x * slN (y * (s / (s ^ 2 + 1)))) * (slA y hy * slA (s ^ 2 + 1)⁻¹ hv) * slK (Real.arctan (-s)) := by
            simp [mul_assoc]
      _ = slN (x + y * (s / (s ^ 2 + 1))) * slA (y * (s ^ 2 + 1)⁻¹) hyv * slK (Real.arctan (-s)) := by
            rw [slN_mul_slN, slA_mul_slA]
  have hden_d : HasDerivAt (fun s : ℝ => s ^ 2 + 1) 0 (0 : ℝ) := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).add_const (1 : ℝ)
    simpa using h1
  have hu_d : HasDerivAt (fun s : ℝ => x + y * (s / (s ^ 2 + 1))) y (0 : ℝ) := by
    have hq : HasDerivAt (fun s : ℝ => s / (s ^ 2 + 1)) 1 (0 : ℝ) := by
      have h1 := (hasDerivAt_id' (0 : ℝ)).fun_div hden_d (by norm_num)
      simpa using h1
    simpa using (hq.const_mul y).const_add x
  have hv_d : HasDerivAt (fun s : ℝ => y * (s ^ 2 + 1)⁻¹) 0 (0 : ℝ) := by
    have hi : HasDerivAt (fun s : ℝ => (s ^ 2 + 1)⁻¹) 0 (0 : ℝ) := by
      have h1 := hden_d.fun_inv (by norm_num)
      simpa using h1
    simpa using hi.const_mul y
  have hφ_d : HasDerivAt (fun s : ℝ => Real.arctan (-s)) (-1) (0 : ℝ) := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) (0 : ℝ) := (hasDerivAt_id' (0 : ℝ)).fun_neg
    have h1 := (Real.hasDerivAt_arctan (-(0 : ℝ))).comp (0 : ℝ) hneg
    refine h1.congr_deriv ?_
    simp
  have hγ : HasDerivAt γ (y, 0, -1) (0 : ℝ) :=
    hu_d.prodMk (hv_d.prodMk hφ_d)
  have hγ0 : γ 0 = (x, y, 0) := by simp [γ]
  have hd := (differentiableAt_iwasawaPullback hf x y 0 hy).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => iwasawaPullback f (γ s))
      (fderiv ℝ (iwasawaPullback f) (x, y, 0) (y, 0, -1)) (0 : ℝ) := by
    rw [← hγ0] at hd
    have h1 := hd.comp_hasDerivAt (0 : ℝ) hγ
    rwa [hγ0] at h1
  unfold derivLeft
  rw [heq, hcomp.deriv]
  have hvec : (y, (0 : ℝ), (-1 : ℝ)) =
      y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) - ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_sub, map_smul, Complex.real_smul, fderiv_apply_e1 hf x y 0 hy,
    fderiv_apply_e3 hf x y 0 hy, (hasDerivAt_iwasawaPullback_theta f k hw x y hy).deriv]

private lemma derivLeft_H_zero (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (x y : ℝ) (hy : 0 < y) :
    derivLeft .H f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) =
      2 * (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y := by
  have heq : (fun s : ℝ => f (rightMulX (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) (expDirG .H s))) =
      fun s : ℝ => iwasawaPullback f (x, y * Real.exp (2 * s), 0) := by
    funext s
    have hye : 0 < y * Real.exp (2 * s) := mul_pos hy (Real.exp_pos _)
    simp only [iwasawaPullback, hye, ↓reduceDIte]
    congr 1
    change projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0 * expDirG .H s) =
      projX (iwasawaRaw ⟨⟨x, y * Real.exp (2 * s)⟩, hye⟩ 0)
    congr 1; unfold iwasawaRaw expDirG toG
    rw [← QuotientGroup.mk_mul]; congr 1
    change slN x * slA y hy * slK 0 * slExpH s = slN x * slA (y * Real.exp (2 * s)) hye * slK 0
    rw [slK_zero, mul_one, mul_one, mul_assoc, slExpH_eq_slA_exp, slA_mul_slA]
  have hye_d : HasDerivAt (fun s : ℝ => y * Real.exp (2 * s)) (2 * y) (0 : ℝ) := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 (0 : ℝ) := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
    have hexp := (Real.hasDerivAt_exp (2 * (0 : ℝ))).comp (0 : ℝ) hlin
    have hmul := hexp.const_mul y
    refine hmul.congr_deriv ?_
    simp [mul_comm]
  have hγ : HasDerivAt (fun s : ℝ => (x, y * Real.exp (2 * s), (0 : ℝ))) (0, 2 * y, 0) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hye_d.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hγ0 : (x, y * Real.exp (2 * (0 : ℝ)), (0 : ℝ)) = (x, y, 0) := by simp
  have hd := (differentiableAt_iwasawaPullback hf x y 0 hy).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => iwasawaPullback f (x, y * Real.exp (2 * s), 0))
      (fderiv ℝ (iwasawaPullback f) (x, y, 0) (0, 2 * y, 0)) (0 : ℝ) := by
    rw [← hγ0] at hd
    have h1 := hd.comp_hasDerivAt (0 : ℝ) hγ
    rwa [hγ0] at h1
  unfold derivLeft
  rw [heq, hcomp.deriv]
  have hvec : ((0 : ℝ), 2 * y, (0 : ℝ)) = (2 * y) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_smul, Complex.real_smul, fderiv_apply_e2 hf x y 0 hy]
  push_cast; ring

/-- Exact Iwasawa coordinate formula for `maassR` at `θ = 0` on a smooth weight-`2k` function:
    `(R f)(x, y, 0) = y ∂_y f + i y ∂_x f + k f`. -/
theorem maassR_iwasawa_zero (f : PhaseSpaceX → ℂ) (k : ℤ) (hf : IsSmoothOnX f)
    (hw : HasWeight k f) (x y : ℝ) (hy : 0 < y) :
    maassR f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) =
      (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y +
      Complex.I * (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x +
      (k : ℂ) * f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) := by
  unfold maassR
  rw [derivLeft_H_zero f hf x y hy, derivLeft_E_zero f hf x y hy,
    derivLeft_EMinus_zero f k hf hw x y hy]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(k : ℂ) * f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * hI2

/-- Exact Iwasawa coordinate formula for `maassD` at `θ = 0` on a smooth weight-`2k` function:
    `(D f)(x, y, 0) = y ∂_y f - i y ∂_x f - k f`. -/
theorem maassD_iwasawa_zero (f : PhaseSpaceX → ℂ) (k : ℤ) (hf : IsSmoothOnX f)
    (hw : HasWeight k f) (x y : ℝ) (hy : 0 < y) :
    maassD f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) =
      (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y -
      Complex.I * (y : ℂ) * deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x -
      (k : ℂ) * f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) := by
  unfold maassD
  rw [derivLeft_H_zero f hf x y hy, derivLeft_E_zero f hf x y hy,
    derivLeft_EMinus_zero f k hf hw x y hy]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (k : ℂ) * f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * hI2

/-! ### 2. Horizontal `x`-Fourier Coefficients and Raising/Lowering ODEs -/

/-- The `n`-th horizontal `x`-Fourier coefficient of `f : X → ℂ` at height `y > 0`, `θ = 0`. -/
noncomputable def xFourierCoeff (f : PhaseSpaceX → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    iwasawaPullback f (x, y, 0) *
      Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))

lemma xFourierCoeff_eq_integral (f : PhaseSpaceX → ℂ) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    xFourierCoeff f n y =
      ∫ x in (0 : ℝ)..1,
        f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
  unfold xFourierCoeff iwasawaPullback
  simp only [hy, ↓reduceDIte]

private lemma continuous_iwasawaPullback_x {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => iwasawaPullback f (x, y, 0)) :=
  hf.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hy

private lemma continuous_deriv_y_iwasawaPullback {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun u : ℝ => iwasawaPullback f (p.1, u, 0)) p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
  have hfd_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hf.fderiv_of_isOpen isOpen_yPos (by simp)
  have hfd : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hfd_smooth.continuousOn.clm_apply continuousOn_const
  have hcomp : ContinuousOn
      (fun p : ℝ × ℝ => fderiv ℝ (iwasawaPullback f) (p.1, p.2, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
      {p : ℝ × ℝ | 0 < p.2} :=
    hfd.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun _ hp => hp
  refine hcomp.congr fun p hp => ?_
  exact (fderiv_apply_e2 hf p.1 p.2 0 hp).symm

private lemma continuous_deriv_y_iwasawaPullback_x {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y) := by
  have hfd_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hf.fderiv_of_isOpen isOpen_yPos (by simp)
  have hfd : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hfd_smooth.continuousOn.clm_apply continuousOn_const
  have hcomp : Continuous (fun x : ℝ =>
      fderiv ℝ (iwasawaPullback f) (x, y, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) :=
    hfd.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hy
  refine hcomp.congr fun x => ?_
  exact fderiv_apply_e2 hf x y 0 hy

private lemma continuous_deriv_x_iwasawaPullback {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (y : ℝ) (hy : 0 < y) :
    Continuous (fun x : ℝ => deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x) := by
  have hfd_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hf.fderiv_of_isOpen isOpen_yPos (by simp)
  have hfd : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => fderiv ℝ (iwasawaPullback f) p ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    hfd_smooth.continuousOn.clm_apply continuousOn_const
  have hcomp : Continuous (fun x : ℝ =>
      fderiv ℝ (iwasawaPullback f) (x, y, 0) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :=
    hfd.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hy
  refine hcomp.congr fun x => ?_
  exact fderiv_apply_e1 hf x y 0 hy

private lemma hasDerivAt_iwasawaPullback_x {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ => iwasawaPullback f (u, y, 0))
      (deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x) x := by
  have hd := (differentiableAt_iwasawaPullback hf x y 0 hy).hasFDerivAt
  have hγ : HasDerivAt (fun u : ℝ => (u, y, (0 : ℝ))) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x (0 : ℝ)))
  rw [← fderiv_apply_e1 hf x y 0 hy]
  exact hd.comp_hasDerivAt x hγ

private lemma hasDerivAt_iwasawaPullback_y {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f)
    (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ => iwasawaPullback f (x, u, 0))
      (deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y) y := by
  have hd := (differentiableAt_iwasawaPullback hf x y 0 hy).hasFDerivAt
  have hγ : HasDerivAt (fun u : ℝ => (x, u, (0 : ℝ))) (0, 1, 0) y :=
    (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ)))
  rw [← fderiv_apply_e2 hf x y 0 hy]
  exact hd.comp_hasDerivAt y hγ

private lemma norm_exp_neg_two_pi_mul_I (n : ℤ) (x : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
  have h : -(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I) =
      ((-(2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_neg_two_pi_I (n : ℤ) :
    Continuous (fun x : ℝ => Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) := by
  fun_prop

/-- Leibniz rule for differentiating `y ↦ xFourierCoeff f n y` under the `x`-integral on `[0, 1]`. -/
theorem hasDerivAt_xFourierCoeff (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (n : ℤ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (xFourierCoeff f n)
      (∫ x in (0 : ℝ)..1,
        deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) y := by
  let s : Set ℝ := Set.Ioo (y / 2) (2 * y)
  have hs_mem : s ∈ nhds y := Ioo_mem_nhds (by linarith) (by linarith)
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (y / 2) (2 * y)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ {p : ℝ × ℝ | 0 < p.2} := by
    intro p hp
    have hp2 : y / 2 ≤ p.2 := hp.2.1
    change 0 < p.2
    linarith
  have hcont_norm : ContinuousOn
      (fun p : ℝ × ℝ => ‖deriv (fun u : ℝ => iwasawaPullback f (p.1, u, 0)) p.2‖) K :=
    ((continuous_deriv_y_iwasawaPullback hf).mono hK_sub).norm
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcont_norm
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
  have he_cont : Continuous e := continuous_exp_neg_two_pi_I n
  let F : ℝ → ℝ → ℂ := fun u x => iwasawaPullback f (x, u, 0) * e x
  let F' : ℝ → ℝ → ℂ := fun u x => deriv (fun v : ℝ => iwasawaPullback f (x, v, 0)) u * e x
  have hF_meas : ∀ᶠ u in nhds y, AEStronglyMeasurable (F u) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs_mem] with u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    exact ((continuous_iwasawaPullback_x hf u hu_pos).mul he_cont).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F y) volume 0 1 :=
    ((continuous_iwasawaPullback_x hf y hy).mul he_cont).intervalIntegrable 0 1
  have hF'_cont_y : Continuous (F' y) :=
    (continuous_deriv_y_iwasawaPullback_x hf y hy).mul he_cont
  have hF'_meas : AEStronglyMeasurable (F' y) (volume.restrict (Set.uIoc 0 1)) :=
    hF'_cont_y.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → ∀ u ∈ s, ‖F' u x‖ ≤ M := by
    refine Filter.Eventually.of_forall fun x hx u hu => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hmem : (x, u) ∈ K := ⟨⟨hx.1.le, hx.2⟩, ⟨hu.1.le, hu.2.le⟩⟩
    have hnorm := hM (x, u) hmem
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hnorm
    dsimp only [F', e]
    rw [norm_mul, norm_exp_neg_two_pi_mul_I, mul_one]
    exact hnorm
  have h_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → ∀ u ∈ s,
      HasDerivAt (fun v => F v x) (F' u x) u := by
    refine Filter.Eventually.of_forall fun x _ u hu => ?_
    have hu_pos : 0 < u := by linarith [hu.1]
    exact (hasDerivAt_iwasawaPullback_y hf x u hu_pos).mul_const (e x)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

/-- Integration by parts in `x` on `[0, 1]` using 1-periodicity of functions on `X = Γ \ G`. -/
theorem integral_deriv_x_mul_exp (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (n : ℤ) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1,
        deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
      (2 * Real.pi * (n : ℂ) * Complex.I) * xFourierCoeff f n y := by
  let u : ℝ → ℂ := fun x => iwasawaPullback f (x, y, 0)
  let u' : ℝ → ℂ := fun x => deriv (fun t : ℝ => iwasawaPullback f (t, y, 0)) x
  let c : ℂ := -(2 * Real.pi * (n : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
  let v' : ℝ → ℂ := fun x => c * v x
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x :=
    fun x _ => hasDerivAt_iwasawaPullback_x hf x y hy
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
    intro x _
    have hveq : v = fun t : ℝ => Complex.exp ((t : ℂ) * c) := by
      funext t; dsimp only [v, c]; congr 1; ring
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const c
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c))
        (Complex.exp ((x : ℂ) * c) * c) x :=
      (Complex.hasDerivAt_exp _).comp x hlin
    rw [hveq]
    refine hexp.congr_deriv ?_
    dsimp only [v', v, c]
    rw [mul_comm]; congr 2; ring
  have hu' : IntervalIntegrable u' volume 0 1 :=
    (continuous_deriv_x_iwasawaPullback hf y hy).intervalIntegrable 0 1
  have hv' : IntervalIntegrable v' volume 0 1 :=
    (continuous_const.mul (continuous_exp_neg_two_pi_I n)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hv1 : v 1 = 1 := by
    dsimp only [v]
    have harg : -(2 * Real.pi * (n : ℂ) * ((1 : ℝ) : ℂ) * Complex.I) =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hv0 : v 0 = 1 := by simp [v]
  have hu1 : u 1 = u 0 := by
    dsimp only [u]
    simpa using iwasawaPullback_add_one f 0 y 0
  have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by rw [hu1, hv1, hv0, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hmul : ∫ x in (0 : ℝ)..1, u x * v' x = c * xFourierCoeff f n y := by
    have heq : (fun x : ℝ => u x * v' x) = fun x : ℝ => c * (u x * v x) :=
      funext fun x => by dsimp only [v']; ring
    rw [heq, intervalIntegral.integral_const_mul]
    rfl
  rw [hmul] at hibp
  have hneg : ∫ x in (0 : ℝ)..1, u' x * v x = -c * xFourierCoeff f n y := by
    linear_combination hibp
  have hmc : -c = 2 * Real.pi * (n : ℂ) * Complex.I := by dsimp only [c]; ring
  rw [hmc] at hneg
  exact hneg

/-- Exact `x`-Fourier coefficient ODE for the raising operator `maassR`. -/
theorem xFourierCoeff_maassR (f : PhaseSpaceX → ℂ) (k : ℤ) (hf : IsSmoothOnX f)
    (hw : HasWeight k f) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    xFourierCoeff (maassR f) n y =
      (y : ℂ) * deriv (xFourierCoeff f n) y -
      (2 * Real.pi * (n : ℂ) * (y : ℂ) - (k : ℂ)) * xFourierCoeff f n y := by
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
  let fy : ℝ → ℂ := fun x => deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y
  let fx : ℝ → ℂ := fun x => deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x
  let f0 : ℝ → ℂ := fun x => iwasawaPullback f (x, y, 0)
  have he_cont : Continuous e := continuous_exp_neg_two_pi_I n
  have hfy_cont : Continuous fy := continuous_deriv_y_iwasawaPullback_x hf y hy
  have hfx_cont : Continuous fx := continuous_deriv_x_iwasawaPullback hf y hy
  have hf0_cont : Continuous f0 := continuous_iwasawaPullback_x hf y hy
  rw [xFourierCoeff_eq_integral (maassR f) n y hy]
  have hpt : (fun x : ℝ => maassR f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * e x) =
      fun x : ℝ => ((y : ℂ) * (fy x * e x) + (Complex.I * (y : ℂ)) * (fx x * e x)) +
        (k : ℂ) * (f0 x * e x) := by
    funext x
    rw [maassR_iwasawa_zero f k hf hw x y hy]
    dsimp only [fy, fx, f0]
    simp only [iwasawaPullback, hy, ↓reduceDIte]
    ring
  change ∫ x in (0 : ℝ)..1, maassR f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * e x = _
  rw [hpt]
  have hi1 : IntervalIntegrable (fun x => (y : ℂ) * (fy x * e x)) volume 0 1 :=
    (continuous_const.mul (hfy_cont.mul he_cont)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x => (Complex.I * (y : ℂ)) * (fx x * e x)) volume 0 1 :=
    (continuous_const.mul (hfx_cont.mul he_cont)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun x => (k : ℂ) * (f0 x * e x)) volume 0 1 :=
    (continuous_const.mul (hf0_cont.mul he_cont)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hdy : ∫ x in (0 : ℝ)..1, fy x * e x = deriv (xFourierCoeff f n) y :=
    (hasDerivAt_xFourierCoeff f hf n y hy).deriv.symm
  have hdx : ∫ x in (0 : ℝ)..1, fx x * e x = (2 * Real.pi * (n : ℂ) * Complex.I) * xFourierCoeff f n y :=
    integral_deriv_x_mul_exp f hf n y hy
  have hf0_int : ∫ x in (0 : ℝ)..1, f0 x * e x = xFourierCoeff f n y := rfl
  rw [hdy, hdx, hf0_int]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * Real.pi * (n : ℂ) * (y : ℂ) * xFourierCoeff f n y) * hI2

/-- Exact `x`-Fourier coefficient ODE for the lowering operator `maassD`. -/
theorem xFourierCoeff_maassD (f : PhaseSpaceX → ℂ) (k : ℤ) (hf : IsSmoothOnX f)
    (hw : HasWeight k f) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    xFourierCoeff (maassD f) n y =
      (y : ℂ) * deriv (xFourierCoeff f n) y +
      (2 * Real.pi * (n : ℂ) * (y : ℂ) - (k : ℂ)) * xFourierCoeff f n y := by
  let e : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
  let fy : ℝ → ℂ := fun x => deriv (fun u : ℝ => iwasawaPullback f (x, u, 0)) y
  let fx : ℝ → ℂ := fun x => deriv (fun u : ℝ => iwasawaPullback f (u, y, 0)) x
  let f0 : ℝ → ℂ := fun x => iwasawaPullback f (x, y, 0)
  have he_cont : Continuous e := continuous_exp_neg_two_pi_I n
  have hfy_cont : Continuous fy := continuous_deriv_y_iwasawaPullback_x hf y hy
  have hfx_cont : Continuous fx := continuous_deriv_x_iwasawaPullback hf y hy
  have hf0_cont : Continuous f0 := continuous_iwasawaPullback_x hf y hy
  rw [xFourierCoeff_eq_integral (maassD f) n y hy]
  have hpt : (fun x : ℝ => maassD f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * e x) =
      fun x : ℝ => ((y : ℂ) * (fy x * e x) + (-(Complex.I * (y : ℂ))) * (fx x * e x)) +
        (-(k : ℂ)) * (f0 x * e x) := by
    funext x
    rw [maassD_iwasawa_zero f k hf hw x y hy]
    dsimp only [fy, fx, f0]
    simp only [iwasawaPullback, hy, ↓reduceDIte]
    ring
  change ∫ x in (0 : ℝ)..1, maassD f (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * e x = _
  rw [hpt]
  have hi1 : IntervalIntegrable (fun x => (y : ℂ) * (fy x * e x)) volume 0 1 :=
    (continuous_const.mul (hfy_cont.mul he_cont)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x => (-(Complex.I * (y : ℂ))) * (fx x * e x)) volume 0 1 :=
    (continuous_const.mul (hfx_cont.mul he_cont)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun x => (-(k : ℂ)) * (f0 x * e x)) volume 0 1 :=
    (continuous_const.mul (hf0_cont.mul he_cont)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hdy : ∫ x in (0 : ℝ)..1, fy x * e x = deriv (xFourierCoeff f n) y :=
    (hasDerivAt_xFourierCoeff f hf n y hy).deriv.symm
  have hdx : ∫ x in (0 : ℝ)..1, fx x * e x = (2 * Real.pi * (n : ℂ) * Complex.I) * xFourierCoeff f n y :=
    integral_deriv_x_mul_exp f hf n y hy
  have hf0_int : ∫ x in (0 : ℝ)..1, f0 x * e x = xFourierCoeff f n y := rfl
  rw [hdy, hdx, hf0_int]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(2 * Real.pi * (n : ℂ) * (y : ℂ) * xFourierCoeff f n y) * hI2

/-! ### 3. Horizontal Fourier Extraction and Parseval Identities on `[0, 1]` -/

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I) =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    let c : ℂ := 2 * Real.pi * (m : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        (Int.cast_ne_zero.mpr hm)) Complex.I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c) / c)
          (Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const c
      have hexp := ((Complex.hasDerivAt_exp _).comp x hlin).div_const c
      refine hexp.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]
      congr 1; dsimp only [c]; ring
    have hcont : Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (((1 : ℝ) : ℂ) * c) = 1 := by
      dsimp only [c]
      have harg : ((1 : ℝ) : ℂ) * (2 * Real.pi * (m : ℂ) * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (((0 : ℝ) : ℂ) * c) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma fourier_coeff_of_hasSum_int (a : ℤ → ℂ) (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, HasSum (fun m : ℤ => a m * Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I)) (g x))
    (n : ℤ) :
    ∫ x in (0 : ℝ)..1, g x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) = a n := by
  have ha0 : Summable a := by
    have h0 := hg 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    exact h0.summable
  have ha_norm : Summable (fun m : ℤ => ‖a m‖) := summable_norm_iff.mpr ha0
  let F : ℤ → ℝ → ℂ := fun m x =>
    a m * Complex.exp (2 * Real.pi * ((m - n : ℤ) : ℂ) * (x : ℂ) * Complex.I)
  have hsum_pt : ∀ x : ℝ,
      g x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) = ∑' m : ℤ, F m x := by
    intro x
    have hmul := (hg x).mul_right (Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)))
    have hcongr : (fun m : ℤ => a m * Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) = fun m => F m x := by
      funext m
      dsimp only [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hcongr] at hmul
    exact hmul.tsum_eq.symm
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [hsum_pt]
  have hF_norm : ∀ m x, ‖F m x‖ = ‖a m‖ := by
    intro m x
    dsimp only [F]
    have harg : 2 * Real.pi * ((m - n : ℤ) : ℂ) * (x : ℂ) * Complex.I =
        ((2 * Real.pi * ((m - n : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_int : ∀ m : ℤ, Integrable (F m) (volume.restrict (Set.Ioc 0 1)) := by
    intro m
    have hcont : Continuous (F m) := by dsimp only [F]; fun_prop
    exact hcont.integrableOn_Ioc
  have hF_sum : Summable (fun m : ℤ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖) := by
    have heq : (fun m : ℤ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖) = fun m => ‖a m‖ := by
      funext m
      simp_rw [hF_norm]
      simp
    rw [heq]
    exact ha_norm
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ m : ℤ, ∫ x in Set.Ioc (0 : ℝ) 1, F m x = if m = n then a n else 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int (m - n)]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
      simp [hmn, hsub]
  simp_rw [hterm]
  rw [tsum_ite_eq]

private lemma fourier_coeff_of_hasSum_nat (b : ℕ → ℂ) (g : ℝ → ℂ)
    (hg : ∀ x : ℝ, HasSum (fun m : ℕ => b m * Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I)) (g x))
    (n : ℤ) :
    ∫ x in (0 : ℝ)..1, g x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
      if 0 ≤ n then b n.toNat else 0 := by
  have hb0 : Summable b := by
    have h0 := hg 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    exact h0.summable
  have hb_norm : Summable (fun m : ℕ => ‖b m‖) := summable_norm_iff.mpr hb0
  let F : ℕ → ℝ → ℂ := fun m x =>
    b m * Complex.exp (2 * Real.pi * (((m : ℤ) - n : ℤ) : ℂ) * (x : ℂ) * Complex.I)
  have hsum_pt : ∀ x : ℝ,
      g x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) = ∑' m : ℕ, F m x := by
    intro x
    have hmul := (hg x).mul_right (Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)))
    have hcongr : (fun m : ℕ => b m * Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) = fun m => F m x := by
      funext m
      dsimp only [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hcongr] at hmul
    exact hmul.tsum_eq.symm
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [hsum_pt]
  have hF_norm : ∀ m x, ‖F m x‖ = ‖b m‖ := by
    intro m x
    dsimp only [F]
    have harg : 2 * Real.pi * (((m : ℤ) - n : ℤ) : ℂ) * (x : ℂ) * Complex.I =
        ((2 * Real.pi * (((m : ℤ) - n : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioc 0 1)) := by
    intro m
    have hcont : Continuous (F m) := by dsimp only [F]; fun_prop
    exact hcont.integrableOn_Ioc
  have hF_sum : Summable (fun m : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖) := by
    have heq : (fun m : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖) = fun m => ‖b m‖ := by
      funext m
      simp_rw [hF_norm]
      simp
    rw [heq]
    exact hb_norm
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  by_cases hn : 0 ≤ n
  · rw [ite_eq_left hn]
    have hterm : ∀ m : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, F m x = if m = n.toNat then b n.toNat else 0 := by
      intro m
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int ((m : ℤ) - n)]
      by_cases hmn : m = n.toNat
      · subst hmn
        have hsub : ((n.toNat : ℤ) - n) = 0 := by omega
        rw [hsub]
        simp
      · have hsub : (m : ℤ) - n ≠ 0 := by omega
        simp [hmn, hsub]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  · rw [ite_eq_right hn]
    have hterm : ∀ m : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, F m x = 0 := by
      intro m
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int ((m : ℤ) - n)]
      have hsub : (m : ℤ) - n ≠ 0 := by omega
      simp [hsub]
    simp_rw [hterm]
    exact tsum_zero

private lemma memLp_Ioc_zero_one_of_continuous {F : ℝ → ℂ} (hF : Continuous F) :
    MemLp F 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hM x ⟨hx.1.le, hx.2⟩)

private lemma fourierCoeffOn_zero_one_eq (F : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) F n =
      ∫ x in (0 : ℝ)..1, F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply]
  simp only [sub_zero, Complex.ofReal_one, div_one, Int.cast_neg]
  rw [mul_comm]
  congr 2
  ring

/-- Horizontal Parseval `L²` identity on `[0, 1]` for any continuous function `F : ℝ → ℂ`. -/
theorem horizontal_parseval_sq (F : ℝ → ℂ) (hF : Continuous F) :
    ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2 =
      ∑' n : ℤ,
        ‖∫ x in (0 : ℝ)..1,
          F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖ ^ 2 := by
  have hmem := memLp_Ioc_zero_one_of_continuous hF
  have h := tsum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hmem
  simp only [sub_zero, inv_one, one_smul] at h
  rw [← h]
  congr 1; funext n
  rw [fourierCoeffOn_zero_one_eq]

/-- Horizontal Parseval cross-correlation identity on `[0, 1]` for continuous functions `F, G : ℝ → ℂ`. -/
theorem horizontal_cross_hasSum (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (h : ℤ) :
    HasSum
      (fun n : ℤ =>
        (∫ x in (0 : ℝ)..1, F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) *
        star (∫ x in (0 : ℝ)..1, G x * Complex.exp (-(2 * Real.pi * ((n + h : ℤ) : ℂ) * (x : ℂ) * Complex.I))))
      (∫ x in (0 : ℝ)..1,
        F x * star (G x) * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let H : ℝ → ℂ := fun x => G x * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))
  have hH : Continuous H := hG.mul (continuous_exp_neg_two_pi_I h)
  have hF_mem : MemLp F 2 (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add]; exact memLp_Ioc_zero_one_of_continuous hF
  have hH_mem : MemLp H 2 (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) := by
    rw [zero_add]; exact memLp_Ioc_zero_one_of_continuous hH
  have hF_lift := hF_mem.memLp_liftIoc.haarAddCircle
  have hH_lift := hH_mem.memLp_liftIoc.haarAddCircle
  let v : Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩) := hF_lift.toLp
  let u : Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩) := hH_lift.toLp
  have hparseval := (@fourierBasis (1 : ℝ) ⟨zero_lt_one⟩).hasSum_inner_mul_inner u v
  have hinner_uv : ⟪u, v⟫ =
      ∫ x in (0 : ℝ)..1,
        F x * star (G x) * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I) := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun t : AddCircle (1 : ℝ) => ⟪u t, v t⟫) =ᵐ[@AddCircle.haarAddCircle (1 : ℝ) ⟨zero_lt_one⟩]
        (fun t => AddCircle.liftIoc (1 : ℝ) (0 : ℝ)
          (fun x => F x * star (G x) * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) t) := by
      filter_upwards [hH_lift.coeFn_toLp, hF_lift.coeFn_toLp] with t htH htF
      rw [htH, htF]
      have hrep : ∀ (φ : ℝ → ℂ),
          AddCircle.liftIoc (1 : ℝ) (0 : ℝ) φ t = φ (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) t).1 :=
        fun _ => rfl
      rw [hrep H, hrep F, hrep]
      set z : ℝ := (AddCircle.equivIoc (1 : ℝ) (0 : ℝ) t).1
      simp only [RCLike.inner_apply', H, starRingEnd_apply, star_mul']
      have hexp : star (Complex.exp (-(2 * Real.pi * (h : ℂ) * (z : ℂ) * Complex.I))) =
          Complex.exp (2 * Real.pi * (h : ℂ) * (z : ℂ) * Complex.I) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, map_intCast, Complex.conj_I]
        ring
      rw [hexp]
      ring
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle, inv_one, one_smul]
    simpa [zero_add] using AddCircle.integral_liftIoc_eq_intervalIntegral
      (T := (1 : ℝ)) (t := (0 : ℝ))
      (f := fun x => F x * star (G x) * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))
  have hterm : ∀ n : ℤ, ⟪u, fourierBasis n⟫ * ⟪fourierBasis n, v⟫ =
      (∫ x in (0 : ℝ)..1, F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) *
      star (∫ x in (0 : ℝ)..1, G x * Complex.exp (-(2 * Real.pi * ((n + h : ℤ) : ℂ) * (x : ℂ) * Complex.I))) := by
    intro n
    have hv_n : ⟪fourierBasis n, v⟫ =
        ∫ x in (0 : ℝ)..1, F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr,
        fourierCoeff_congr_ae hF_lift.coeFn_toLp, fourierCoeff_liftIoc_eq]
      have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
      simpa only [h01] using fourierCoeffOn_zero_one_eq F n
    have hu_n : ⟪fourierBasis n, u⟫ =
        ∫ x in (0 : ℝ)..1, G x * Complex.exp (-(2 * Real.pi * ((n + h : ℤ) : ℂ) * (x : ℂ) * Complex.I)) := by
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr,
        fourierCoeff_congr_ae hH_lift.coeFn_toLp, fourierCoeff_liftIoc_eq]
      have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
      have heq : fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) zero_lt_one) H n =
          ∫ x in (0 : ℝ)..1, H x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
        simpa only [h01] using fourierCoeffOn_zero_one_eq H n
      rw [heq]
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [H]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [← inner_conj_symm, hv_n, hu_n, starRingEnd_apply, mul_comm]
  rw [hinner_uv] at hparseval
  simpa only [hterm] using hparseval

/-- Norm bound for horizontal cross-correlation on `[0, 1]` via Parseval + AM-GM summability. -/
theorem horizontal_cross_norm_le (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (h : ℤ) :
    ‖∫ x in (0 : ℝ)..1,
        F x * star (G x) * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤
      ∑' n : ℤ,
        ‖∫ x in (0 : ℝ)..1, F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖ *
        ‖∫ x in (0 : ℝ)..1, G x * Complex.exp (-(2 * Real.pi * ((n + h : ℤ) : ℂ) * (x : ℂ) * Complex.I))‖ := by
  let a : ℤ → ℂ := fun n =>
    ∫ x in (0 : ℝ)..1, F x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
  let b : ℤ → ℂ := fun n =>
    ∫ x in (0 : ℝ)..1, G x * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
  have ha_sq : Summable (fun n : ℤ => ‖a n‖ ^ 2) := by
    have hs := (hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (memLp_Ioc_zero_one_of_continuous hF)).summable
    convert hs using 1; funext n; rw [fourierCoeffOn_zero_one_eq]
  have hb_sq : Summable (fun n : ℤ => ‖b (n + h)‖ ^ 2) := by
    have hs := (hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1)
      (memLp_Ioc_zero_one_of_continuous hG)).summable
    have hs' : Summable (fun n : ℤ => ‖b n‖ ^ 2) := by
      convert hs using 1; funext n; rw [fourierCoeffOn_zero_one_eq]
    exact hs'.comp_injective (add_left_injective h)
  have hsum_norm : Summable (fun n : ℤ => ‖a n * star (b (n + h))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => ?_) ((ha_sq.add hb_sq).mul_left (1 / 2 : ℝ))
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖a n‖ - ‖b (n + h)‖)]
  have hhas := horizontal_cross_hasSum F G hF hG h
  rw [← hhas.tsum_eq]
  calc ‖∑' n : ℤ, a n * star (b (n + h))‖
      ≤ ∑' n : ℤ, ‖a n * star (b (n + h))‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' n : ℤ, ‖a n‖ * ‖b (n + h)‖ := by
        congr 1; funext n; rw [norm_mul, norm_star]

/-! ### 4. Raised Maass Fourier Expansion and Horizontal Parseval Bounds -/

private lemma maassA_pos (t : ℝ) (ht : 3 ≤ t) (k : ℤ) : 0 < maassA t k := by
  unfold maassA
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ((k : ℝ) + 1 / 2)])

private lemma phase_step_lower (φ : HeckeMaassForm) (k : ℤ) :
    (((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - (k : ℂ)) * φ.phase k) =
      -((maassA φ.t (k - 1) : ℝ) : ℂ) * φ.phase (k - 1) := by
  have hstep := φ.phase_step (k - 1)
  rw [sub_add_cancel] at hstep
  have hA_pos : 0 < maassA φ.t (k - 1) := maassA_pos φ.t φ.ht (k - 1)
  have hA_ne : ((maassA φ.t (k - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hAsq : ((maassA φ.t (k - 1) : ℝ) : ℂ) * ((maassA φ.t (k - 1) : ℝ) : ℂ) =
      (((((k - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 + φ.t ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, maassA, Real.sq_sqrt (by positivity)]
  apply mul_right_cancel₀ hA_ne
  calc (((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - (k : ℂ)) * φ.phase k) *
        ((maassA φ.t (k - 1) : ℝ) : ℂ)
      = ((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - (k : ℂ)) *
        (φ.phase k * ((maassA φ.t (k - 1) : ℝ) : ℂ)) := by ring
    _ = ((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - (k : ℂ)) *
        ((((1 / 2 + ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ) + (φ.t : ℂ) * Complex.I) * φ.phase (k - 1)) := by
        rw [hstep]
    _ = -((maassA φ.t (k - 1) : ℝ) : ℂ) * φ.phase (k - 1) * ((maassA φ.t (k - 1) : ℝ) : ℂ) := by
        have hmul : ((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - (k : ℂ)) *
            (((1 / 2 + ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ) + (φ.t : ℂ) * Complex.I) =
            -(((((k - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 + φ.t ^ 2 : ℝ) : ℂ) := by
          push_cast
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination (φ.t : ℂ) ^ 2 * hI2
        calc _ = (((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - (k : ℂ)) *
              (((1 / 2 + ((k - 1 : ℤ) : ℝ) : ℝ) : ℂ) + (φ.t : ℂ) * Complex.I)) * φ.phase (k - 1) := by ring
          _ = -(((((k - 1 : ℤ) : ℝ) + 1 / 2) ^ 2 + φ.t ^ 2 : ℝ) : ℂ) * φ.phase (k - 1) := by rw [hmul]
          _ = -(((maassA φ.t (k - 1) : ℝ) : ℂ) * ((maassA φ.t (k - 1) : ℝ) : ℂ)) * φ.phase (k - 1) := by rw [← hAsq]
          _ = _ := by ring

/-- **Raised Maass Fourier expansion (`eq. (5.3)`):**
    For every `k, n ∈ ℤ` and `y > 0`, the `n`-th horizontal `x`-Fourier coefficient of
    `φ.psiFun k` equals `(λ_φ(|n|)/√|n|) C_φ (sgn n)^{ϖ_φ} c_k J_k(n y)` (`0` for `n = 0`),
    with `|C_φ|² = π / (6 L(1, ad φ))`. -/
theorem maass_psiFun_fourier_coeff (inp : PublishedAutomorphicInputs) (φ : HeckeMaassForm) :
    ∃ C_φ : ℂ,
      ‖C_φ‖ ^ 2 = Real.pi / (6 * inp.L_ad_maass φ) ∧
      ∀ (k n : ℤ) (y : ℝ) (hy : 0 < y),
        ∫ x in (0 : ℝ)..1,
            φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
              Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
          if n = 0 then 0 else
            ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
              C_φ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
              φ.phase k * kirillovJ φ.t k ((n : ℝ) * y) := by
  obtain ⟨C_φ, hC_norm, hbase⟩ := RealBaseFourier.maass_base_fourier_proved inp φ
  refine ⟨C_φ, hC_norm, ?_⟩
  let A : ℤ → ℤ → ℝ → ℂ := fun k n y =>
    if n = 0 then 0 else
      ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
        C_φ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
        φ.phase k * kirillovJ φ.t k ((n : ℝ) * y)
  have hmain : ∀ k : ℤ, ∀ (n : ℤ) (y : ℝ), 0 < y → xFourierCoeff (φ.psiFun k) n y = A k n y := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      intro n y hy
      rw [xFourierCoeff_eq_integral _ n y hy]
      let a0 : ℤ → ℂ := fun m =>
        if m = 0 then 0 else
          ((φ.heckeEig m.natAbs / Real.sqrt (m.natAbs : ℝ) : ℝ) : ℂ) *
            (C_φ * (((if (m : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
              kirillovJ φ.t 0 ((m : ℝ) * y))
      have hhas : ∀ x : ℝ,
          HasSum (fun m : ℤ => a0 m * Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I))
            (φ.psiFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) := by
        intro x
        convert hbase x y hy using 1
        funext m; dsimp only [a0]; split_ifs <;> simp
      rw [fourier_coeff_of_hasSum_int a0 _ hhas n]
      by_cases hn : n = 0
      · simp [a0, A, hn]
      · simp only [a0, A, ite_eq_right hn, φ.phase_zero]
        ring
    | succ k ih =>
      intro n y hy
      have hA_ne : ((maassA φ.t k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (maassA_pos φ.t φ.ht k).ne'
      have hraise_c : xFourierCoeff (maassR (φ.psiFun k)) n y =
          ((maassA φ.t k : ℝ) : ℂ) * xFourierCoeff (φ.psiFun (k + 1)) n y := by
        rw [xFourierCoeff_eq_integral _ n y hy, xFourierCoeff_eq_integral _ n y hy]
        have hfn : (fun x : ℝ => maassR (φ.psiFun k) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
              Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) =
            fun x : ℝ => ((maassA φ.t k : ℝ) : ℂ) *
              (φ.psiFun (k + 1) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
                Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) := by
          funext x; rw [φ.psiFun_raise k]; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      have hode := xFourierCoeff_maassR (φ.psiFun k) k (φ.psiFun_smooth k) (φ.psiFun_weight k) n y hy
      rw [hraise_c] at hode
      have hev : xFourierCoeff (φ.psiFun k) n =ᶠ[nhds y] A k n := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
        exact ih n u hu
      rw [ih n y hy, hev.deriv_eq] at hode
      apply mul_left_cancel₀ hA_ne
      rw [hode]
      by_cases hn : n = 0
      · subst hn
        have hA0 : A k 0 = fun _ => (0 : ℂ) := funext fun _ => by simp [A]
        rw [hA0, deriv_const]
        simp [A]
      · dsimp only [A]
        simp only [ite_eq_right hn]
        set K : ℂ := ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
          C_φ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ)
        have hv : (n : ℝ) * y ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) hy.ne'
        have hshift := (RealKirillovBridge.kirillovJ_shift φ.t k ((n : ℝ) * y) φ.ht hv).1
        have hlin : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) y := by
          simpa using (hasDerivAt_id' y).const_mul (n : ℝ)
        have hcomp := hshift.scomp y hlin
        have hAd : HasDerivAt (fun u : ℝ => K * φ.phase k * kirillovJ φ.t k ((n : ℝ) * u))
            (K * φ.phase k *
              (((n : ℝ) : ℂ) *
                ((((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I + (k : ℂ)) * kirillovJ φ.t (k + 1) ((n : ℝ) * y) +
                  (2 * Real.pi * (((n : ℝ) * y : ℝ) : ℂ) - (k : ℂ)) * kirillovJ φ.t k ((n : ℝ) * y)) /
                  (((n : ℝ) * y : ℝ) : ℂ)))) y := by
          simpa [Complex.real_smul] using hcomp.const_mul (K * φ.phase k)
        rw [hAd.deriv]
        have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hy_cancel : (y : ℂ) * (K * φ.phase k *
            (((n : ℝ) : ℂ) *
              ((((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I + (k : ℂ)) * kirillovJ φ.t (k + 1) ((n : ℝ) * y) +
                (2 * Real.pi * (((n : ℝ) * y : ℝ) : ℂ) - (k : ℂ)) * kirillovJ φ.t k ((n : ℝ) * y)) /
                (((n : ℝ) * y : ℝ) : ℂ)))) =
            K * φ.phase k *
              ((((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I + (k : ℂ)) * kirillovJ φ.t (k + 1) ((n : ℝ) * y) +
                (2 * Real.pi * (n : ℂ) * (y : ℂ) - (k : ℂ)) * kirillovJ φ.t k ((n : ℝ) * y))) := by
          push_cast
          field_simp [hy_ne, hn_ne]
        rw [hy_cancel]
        have hphase := φ.phase_step k
        push_cast at hphase ⊢
        linear_combination -K * kirillovJ φ.t (k + 1) ((n : ℝ) * y) * hphase
    | pred k ih =>
      intro n y hy
      have hA_ne : -((maassA φ.t (-(k : ℤ) - 1) : ℝ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (maassA_pos φ.t φ.ht (-(k : ℤ) - 1)).ne')
      have hlower_c : xFourierCoeff (maassD (φ.psiFun (-(k : ℤ)))) n y =
          -((maassA φ.t (-(k : ℤ) - 1) : ℝ) : ℂ) * xFourierCoeff (φ.psiFun (-(k : ℤ) - 1)) n y := by
        rw [xFourierCoeff_eq_integral _ n y hy, xFourierCoeff_eq_integral _ n y hy]
        have hfn : (fun x : ℝ => maassD (φ.psiFun (-(k : ℤ))) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
              Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) =
            fun x : ℝ => (-((maassA φ.t (-(k : ℤ) - 1) : ℝ) : ℂ)) *
              (φ.psiFun (-(k : ℤ) - 1) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
                Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) := by
          funext x; rw [φ.psiFun_lower (-(k : ℤ))]; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      have hode := xFourierCoeff_maassD (φ.psiFun (-(k : ℤ))) (-(k : ℤ))
        (φ.psiFun_smooth (-(k : ℤ))) (φ.psiFun_weight (-(k : ℤ))) n y hy
      rw [hlower_c] at hode
      have hev : xFourierCoeff (φ.psiFun (-(k : ℤ))) n =ᶠ[nhds y] A (-(k : ℤ)) n := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
        exact ih n u hu
      rw [ih n y hy, hev.deriv_eq] at hode
      apply mul_left_cancel₀ hA_ne
      rw [hode]
      by_cases hn : n = 0
      · subst hn
        have hA0 : A (-(k : ℤ)) 0 = fun _ => (0 : ℂ) := funext fun _ => by simp [A]
        rw [hA0, deriv_const]
        simp [A]
      · dsimp only [A]
        simp only [ite_eq_right hn]
        set K : ℂ := ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
          C_φ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ)
        have hv : (n : ℝ) * y ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) hy.ne'
        have hshift := (RealKirillovBridge.kirillovJ_shift φ.t (-(k : ℤ)) ((n : ℝ) * y) φ.ht hv).2
        have hlin : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) y := by
          simpa using (hasDerivAt_id' y).const_mul (n : ℝ)
        have hcomp := hshift.scomp y hlin
        have hAd : HasDerivAt (fun u : ℝ => K * φ.phase (-(k : ℤ)) * kirillovJ φ.t (-(k : ℤ)) ((n : ℝ) * u))
            (K * φ.phase (-(k : ℤ)) *
              (((n : ℝ) : ℂ) *
                ((((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - ((-(k : ℤ) : ℤ) : ℂ)) * kirillovJ φ.t (-(k : ℤ) - 1) ((n : ℝ) * y) -
                  (2 * Real.pi * (((n : ℝ) * y : ℝ) : ℂ) - ((-(k : ℤ) : ℤ) : ℂ)) * kirillovJ φ.t (-(k : ℤ)) ((n : ℝ) * y)) /
                  (((n : ℝ) * y : ℝ) : ℂ)))) y := by
          simpa [Complex.real_smul] using hcomp.const_mul (K * φ.phase (-(k : ℤ)))
        rw [hAd.deriv]
        have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hy_cancel : (y : ℂ) * (K * φ.phase (-(k : ℤ)) *
            (((n : ℝ) : ℂ) *
              ((((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - ((-(k : ℤ) : ℤ) : ℂ)) * kirillovJ φ.t (-(k : ℤ) - 1) ((n : ℝ) * y) -
                (2 * Real.pi * (((n : ℝ) * y : ℝ) : ℂ) - ((-(k : ℤ) : ℤ) : ℂ)) * kirillovJ φ.t (-(k : ℤ)) ((n : ℝ) * y)) /
                (((n : ℝ) * y : ℝ) : ℂ)))) =
            K * φ.phase (-(k : ℤ)) *
              ((((1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I - ((-(k : ℤ) : ℤ) : ℂ)) * kirillovJ φ.t (-(k : ℤ) - 1) ((n : ℝ) * y) -
                (2 * Real.pi * (n : ℂ) * (y : ℂ) - ((-(k : ℤ) : ℤ) : ℂ)) * kirillovJ φ.t (-(k : ℤ)) ((n : ℝ) * y))) := by
          push_cast
          field_simp [hy_ne, hn_ne]
        rw [hy_cancel]
        have hphase := phase_step_lower φ (-(k : ℤ))
        linear_combination K * kirillovJ φ.t (-(k : ℤ) - 1) ((n : ℝ) * y) * hphase
  intro k n y hy
  rw [← xFourierCoeff_eq_integral _ n y hy]
  exact hmain k n y hy

private lemma abs_sign_pow (n : ℤ) (p : ℕ) :
    |(if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ p| = 1 := by
  rw [abs_pow]
  split_ifs <;> simp

/-- **Maass horizontal Parseval cross-correlation bound (`+h` exponential, matching `n` and `n + h`):** -/
theorem maass_horizontal_cross_bound (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (k d h : ℤ) (y : ℝ) (hy : 0 < y) :
    ‖∫ x in (0 : ℝ)..1,
        φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
        star (φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) *
        Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤
      ∑' n : ℤ,
        if n = 0 ∨ n + h = 0 then (0 : ℝ) else
          (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
            Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
          (Real.pi / (6 * inp.L_ad_maass φ)) *
          ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
          ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ := by
  obtain ⟨C_φ, hC_sq, hcoeff⟩ := maass_psiFun_fourier_coeff inp φ
  let F : ℝ → ℂ := fun x => φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  let G : ℝ → ℂ := fun x => φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  have hF_cont : Continuous F := by
    have h1 := continuous_iwasawaPullback_x (φ.psiFun_smooth k) y hy
    refine h1.congr fun x => by simp [F, iwasawaPullback, hy]
  have hG_cont : Continuous G := by
    have h1 := continuous_iwasawaPullback_x (φ.psiFun_smooth (k + d)) y hy
    refine h1.congr fun x => by simp [G, iwasawaPullback, hy]
  have hle := horizontal_cross_norm_le F G hF_cont hG_cont h
  refine hle.trans (le_of_eq ?_)
  congr 1; funext n
  dsimp only [F, G]
  rw [hcoeff k n y hy, hcoeff (k + d) (n + h) y hy]
  by_cases h0 : n = 0 ∨ n + h = 0
  · rw [ite_eq_left h0]
    rcases h0 with rfl | hnh
    · simp
    · simp [hnh]
  · rw [ite_eq_right h0]
    push Not at h0
    rw [ite_eq_right h0.1, ite_eq_right h0.2]
    simp only [norm_mul, φ.phase_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_sign_pow]
    have hC_mul : ‖C_φ‖ * ‖C_φ‖ = Real.pi / (6 * inp.L_ad_maass φ) := by
      rw [← sq, hC_sq]
    rw [Real.sqrt_mul (Nat.cast_nonneg n.natAbs), abs_mul]
    calc (|φ.heckeEig n.natAbs| / Real.sqrt (n.natAbs : ℝ) * ‖C_φ‖ * ‖kirillovJ φ.t k ((n : ℝ) * y)‖) *
          (|φ.heckeEig (n + h).natAbs| / Real.sqrt ((n + h).natAbs : ℝ) * ‖C_φ‖ *
            ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖)
        = (|φ.heckeEig n.natAbs| * |φ.heckeEig (n + h).natAbs| /
            (Real.sqrt (n.natAbs : ℝ) * Real.sqrt ((n + h).natAbs : ℝ))) *
          (‖C_φ‖ * ‖C_φ‖) *
          ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
          ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ := by ring
      _ = _ := by rw [hC_mul]

/-- **Maass horizontal Parseval cross-correlation bound (`-h` exponential, giving `n` and `n - h`):** -/
theorem maass_horizontal_cross_bound_neg (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (k d h : ℤ) (y : ℝ) (hy : 0 < y) :
    ‖∫ x in (0 : ℝ)..1,
        φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
        star (φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) *
        Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖ ≤
      ∑' n : ℤ,
        if n = 0 ∨ n - h = 0 then (0 : ℝ) else
          (|φ.heckeEig n.natAbs * φ.heckeEig (n - h).natAbs| /
            Real.sqrt ((n.natAbs : ℝ) * ((n - h).natAbs : ℝ))) *
          (Real.pi / (6 * inp.L_ad_maass φ)) *
          ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
          ‖kirillovJ φ.t (k + d) (((n - h : ℤ) : ℝ) * y)‖ := by
  have h1 := maass_horizontal_cross_bound inp φ k d (-h) y hy
  convert h1 using 2
  · congr 1; funext x; congr 2; push_cast; ring
  · funext n; simp [sub_eq_add_neg]

/-- **Maass horizontal Parseval identity (`h = 0, d = 0`, for cusp escape):** -/
theorem maass_horizontal_parseval (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (k : ℤ) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, ‖φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 =
      ∑' n : ℤ,
        if n = 0 then (0 : ℝ) else
          (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
          (Real.pi / (6 * inp.L_ad_maass φ)) *
          ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 := by
  obtain ⟨C_φ, hC_sq, hcoeff⟩ := maass_psiFun_fourier_coeff inp φ
  let F : ℝ → ℂ := fun x => φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  have hF_cont : Continuous F := by
    have h1 := continuous_iwasawaPullback_x (φ.psiFun_smooth k) y hy
    refine h1.congr fun x => by simp [F, iwasawaPullback, hy]
  rw [horizontal_parseval_sq F hF_cont]
  congr 1; funext n
  dsimp only [F]
  rw [hcoeff k n y hy]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [ite_eq_right hn, norm_mul, φ.phase_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_sign_pow, mul_pow, div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n.natAbs), hC_sq]

/-! ### 5. Raised Holomorphic Fourier Expansion and Horizontal Parseval Bounds -/

private lemma holoA_pos (ℓ j : ℕ) (hℓ : 6 ≤ ℓ) : 0 < holoA ℓ ((ℓ : ℤ) + (j : ℤ)) := by
  unfold holoA
  apply Real.sqrt_pos.mpr
  push_cast
  have h1 : (0 : ℝ) < (ℓ : ℝ) + (j : ℝ) + (ℓ : ℝ) := by positivity
  have h2 : (0 : ℝ) < (ℓ : ℝ) + (j : ℝ) - (ℓ : ℝ) + 1 := by linarith
  exact mul_pos h1 h2

private lemma laguerreNorm_pos (α j : ℕ) : 0 < laguerreNorm α j := by
  unfold laguerreNorm
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (j + α)))
    (Nat.cast_pos.mpr (Nat.factorial_pos j))

private lemma hasDerivAt_genLaguerre (α j : ℕ) (x : ℝ) :
    HasDerivAt (genLaguerre α j) (deriv (genLaguerre α j) x) x := by
  have hdiff : DifferentiableAt ℝ (genLaguerre α j) x := by
    unfold genLaguerre
    refine DifferentiableAt.fun_sum fun i _ => ?_
    exact (differentiableAt_const _ |>.mul (differentiableAt_id.neg.pow i)).div_const _
  exact hdiff.hasDerivAt

private lemma laguerre_profile_step (ℓ j : ℕ) (hℓ : 6 ≤ ℓ) (m : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy : 0 < y) :
    let α : ℕ := 2 * ℓ - 1
    let g : ℕ → ℝ → ℝ := fun r u =>
      (4 * Real.pi * (m : ℝ) * u) ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * u)) *
        genLaguerre α r (4 * Real.pi * (m : ℝ) * u)
    y * deriv (g j) y - (2 * Real.pi * (m : ℝ) * y - ((ℓ : ℝ) + (j : ℝ))) * g j y =
      ((j + 1 : ℕ) : ℝ) * g (j + 1) y := by
  intro α g
  set c : ℝ := 4 * Real.pi * (m : ℝ)
  set x : ℝ := c * y
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc_pos : 0 < c := by positivity
  have hx_pos : 0 < x := mul_pos hc_pos hy
  have h1 : HasDerivAt (fun u : ℝ => (c * u) ^ ℓ)
      ((ℓ : ℝ) * (c * y) ^ (ℓ - 1) * c) y := by
    have hl : HasDerivAt (fun u : ℝ => c * u) c y := by
      simpa using (hasDerivAt_id' y).const_mul c
    simpa using hl.fun_pow ℓ
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(2 * Real.pi * (m : ℝ) * u)))
      (Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * (-(2 * Real.pi * (m : ℝ)))) y := by
    have hl : HasDerivAt (fun u : ℝ => -(2 * Real.pi * (m : ℝ) * u)) (-(2 * Real.pi * (m : ℝ))) y := by
      simpa using ((hasDerivAt_id' y).const_mul (2 * Real.pi * (m : ℝ))).fun_neg
    exact (Real.hasDerivAt_exp _).comp y hl
  have h3 : HasDerivAt (fun u : ℝ => genLaguerre α j (c * u))
      (deriv (genLaguerre α j) x * c) y := by
    have hl : HasDerivAt (fun u : ℝ => c * u) c y := by
      simpa using (hasDerivAt_id' y).const_mul c
    exact (hasDerivAt_genLaguerre α j x).comp y hl
  have hprod : HasDerivAt (g j)
      ((((ℓ : ℝ) * x ^ (ℓ - 1) * c) * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) +
        x ^ ℓ * (Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * (-(2 * Real.pi * (m : ℝ))))) *
          genLaguerre α j x +
       (x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y))) * (deriv (genLaguerre α j) x * c)) y :=
    (h1.mul h2).mul h3
  rw [hprod.deriv]
  have hpow : x ^ (ℓ - 1) * x = x ^ ℓ := by
    have hℓ1 : 1 ≤ ℓ := by omega
    conv_rhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ]
  have hraise := target5_laguerre_exact_moments.1 α j x
  have hα_eq : ((α + 1 + j : ℕ) : ℝ) = 2 * (ℓ : ℝ) + (j : ℝ) := by
    have hnat : α + 1 + j = 2 * ℓ + j := by unfold α; omega
    rw [hnat]; push_cast; ring
  rw [hα_eq] at hraise
  have hx_def : x = 4 * Real.pi * (m : ℝ) * y := rfl
  have hcy : y * c = x := by dsimp only [x, c]; ring
  have hhalf : 2 * Real.pi * (m : ℝ) * y = x / 2 := by rw [hx_def]; ring
  dsimp only [g]
  change y * ((((ℓ : ℝ) * x ^ (ℓ - 1) * c) * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) +
        x ^ ℓ * (Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * (-(2 * Real.pi * (m : ℝ))))) *
          genLaguerre α j x +
       x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * (deriv (genLaguerre α j) x * c)) -
      (2 * Real.pi * (m : ℝ) * y - ((ℓ : ℝ) + (j : ℝ))) *
        (x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * genLaguerre α j x) =
      ((j + 1 : ℕ) : ℝ) * (x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * genLaguerre α (j + 1) x)
  calc y * ((((ℓ : ℝ) * x ^ (ℓ - 1) * c) * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) +
          x ^ ℓ * (Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * (-(2 * Real.pi * (m : ℝ))))) *
            genLaguerre α j x +
         x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * (deriv (genLaguerre α j) x * c)) -
        (2 * Real.pi * (m : ℝ) * y - ((ℓ : ℝ) + (j : ℝ))) *
          (x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * genLaguerre α j x)
      = (ℓ : ℝ) * (x ^ (ℓ - 1) * (y * c)) * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * genLaguerre α j x +
        x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) *
          ((y * c) * deriv (genLaguerre α j) x + ((ℓ : ℝ) + (j : ℝ)) * genLaguerre α j x -
            (2 * (2 * Real.pi * (m : ℝ) * y)) * genLaguerre α j x) := by ring
    _ = x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) *
          (x * deriv (genLaguerre α j) x + (2 * (ℓ : ℝ) + (j : ℝ)) * genLaguerre α j x -
            x * genLaguerre α j x) := by rw [hcy, hpow, hhalf]; ring
    _ = ((j + 1 : ℕ) : ℝ) * (x ^ ℓ * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * genLaguerre α (j + 1) x) := by
        rw [hraise]; ring

private lemma holoA_mul_inv_sqrt_laguerreNorm (ℓ j : ℕ) (hℓ : 6 ≤ ℓ) :
    holoA ℓ ((ℓ : ℤ) + (j : ℤ)) * (1 / Real.sqrt (laguerreNorm (2 * ℓ - 1) (j + 1))) =
      ((j + 1 : ℕ) : ℝ) * (1 / Real.sqrt (laguerreNorm (2 * ℓ - 1) j)) := by
  have h1 : 0 < laguerreNorm (2 * ℓ - 1) j := laguerreNorm_pos (2 * ℓ - 1) j
  have hratio : laguerreNorm (2 * ℓ - 1) (j + 1) =
      (((2 * ℓ + j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * laguerreNorm (2 * ℓ - 1) j := by
    unfold laguerreNorm
    have hadd : j + 1 + (2 * ℓ - 1) = (j + (2 * ℓ - 1)) + 1 := by omega
    have hval : (j + (2 * ℓ - 1)) + 1 = 2 * ℓ + j := by omega
    rw [hadd, Nat.factorial_succ, Nat.factorial_succ j, hval]
    push_cast
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj1, hfj]
  have hholo : holoA ℓ ((ℓ : ℤ) + (j : ℤ)) =
      Real.sqrt (((2 * ℓ + j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    unfold holoA; congr 1; push_cast; ring
  rw [hholo, hratio, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_div (by positivity)]
  have hsq1 : Real.sqrt ((2 * ℓ + j : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hsq2 : Real.sqrt ((j + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos j))).ne'
  have hsqn : Real.sqrt (laguerreNorm (2 * ℓ - 1) j) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp [hsq1, hsq2, hsqn]
  rw [Real.sq_sqrt (by positivity)]

/-- **Exact raised holomorphic Fourier expansion (`eq. (9.5)`):**
    For every `j ∈ ℕ`, `n ∈ ℤ`, and `y > 0`, the `n`-th horizontal `x`-Fourier coefficient of
    `f.psiPlusFun j` vanishes for `n ≤ 0`, and for `n ≥ 1` equals
    `u (λ_f(n)/√n) (π/√(6 L(1, ad f))) (h_j^{2ℓ-1})^{-1/2} (4π n y)^ℓ e^{-2π n y} L_j^{2ℓ-1}(4π n y)`. -/
theorem holo_psiPlusFun_fourier_coeff_exact (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) :
    ∃ u : ℂ,
      ‖u‖ = 1 ∧
      ∀ (j : ℕ) (n : ℤ) (y : ℝ) (hy : 0 < y),
        ∫ x in (0 : ℝ)..1,
            f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
              Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
          if n ≤ 0 then 0 else
            u * ((f.heckeEig n.toNat / Real.sqrt (n.toNat : ℝ) : ℝ) : ℂ) *
              ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f) *
                (1 / Real.sqrt (laguerreNorm (2 * f.ℓ - 1) j)) *
                (4 * Real.pi * (n.toNat : ℝ) * y) ^ f.ℓ *
                Real.exp (-(2 * Real.pi * (n.toNat : ℝ) * y)) *
                genLaguerre (2 * f.ℓ - 1) j (4 * Real.pi * (n.toNat : ℝ) * y) : ℝ) : ℂ) := by
  obtain ⟨u, hu_norm, hbase⟩ := RealBaseFourier.holo_base_fourier_proved inp f
  refine ⟨u, hu_norm, ?_⟩
  let B : ℕ → ℤ → ℝ → ℂ := fun j n y =>
    if n ≤ 0 then 0 else
      u * ((f.heckeEig n.toNat / Real.sqrt (n.toNat : ℝ) : ℝ) : ℂ) *
        ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f) *
          (1 / Real.sqrt (laguerreNorm (2 * f.ℓ - 1) j)) *
          (4 * Real.pi * (n.toNat : ℝ) * y) ^ f.ℓ *
          Real.exp (-(2 * Real.pi * (n.toNat : ℝ) * y)) *
          genLaguerre (2 * f.ℓ - 1) j (4 * Real.pi * (n.toNat : ℝ) * y) : ℝ) : ℂ)
  have hmain : ∀ j : ℕ, ∀ (n : ℤ) (y : ℝ), 0 < y → xFourierCoeff (f.psiPlusFun j) n y = B j n y := by
    intro j
    induction j with
    | zero =>
      intro n y hy
      rw [xFourierCoeff_eq_integral _ n y hy]
      let b0 : ℕ → ℂ := fun m =>
        if m = 0 then 0 else
          u * ((f.heckeEig m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
            ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f) *
              Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) *
              (4 * Real.pi * (m : ℝ) * y) ^ f.ℓ *
              Real.exp (-(2 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ)
      have hhas : ∀ x : ℝ,
          HasSum (fun m : ℕ => b0 m * Complex.exp (2 * Real.pi * (m : ℂ) * (x : ℂ) * Complex.I))
            (f.psiPlusFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) := by
        intro x
        convert hbase x y hy using 1
        funext m; dsimp only [b0]; split_ifs <;> simp [mul_assoc]
      rw [fourier_coeff_of_hasSum_nat b0 _ hhas n]
      dsimp only [b0, B]
      by_cases hn : n ≤ 0
      · rw [ite_eq_left hn]
        by_cases h0 : 0 ≤ n
        · have hn0 : n = 0 := le_antisymm hn h0
          simp [hn0]
        · rw [ite_eq_right h0]
      · have h0 : 0 ≤ n := by omega
        have htoNat_ne : n.toNat ≠ 0 := by omega
        rw [ite_eq_left h0, ite_eq_right htoNat_ne, ite_eq_right hn]
        have hL0 : genLaguerre (2 * f.ℓ - 1) 0 (4 * Real.pi * (n.toNat : ℝ) * y) = 1 := by
          unfold genLaguerre; simp
        have hnorm0 : laguerreNorm (2 * f.ℓ - 1) 0 = (Nat.factorial (2 * f.ℓ - 1) : ℝ) := by
          unfold laguerreNorm; simp
        rw [hL0, mul_one, hnorm0, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    | succ j ih =>
      intro n y hy
      have hA_ne : ((holoA f.ℓ ((f.ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (holoA_pos f.ℓ j f.hℓ).ne'
      have hraise_c : xFourierCoeff (maassR (f.psiPlusFun j)) n y =
          ((holoA f.ℓ ((f.ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) * xFourierCoeff (f.psiPlusFun (j + 1)) n y := by
        rw [xFourierCoeff_eq_integral _ n y hy, xFourierCoeff_eq_integral _ n y hy]
        have hfn : (fun x : ℝ => maassR (f.psiPlusFun j) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
              Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) =
            fun x : ℝ => ((holoA f.ℓ ((f.ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) *
              (f.psiPlusFun (j + 1) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
                Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) := by
          funext x; rw [f.psiPlusFun_raise j]; ring
        rw [hfn, intervalIntegral.integral_const_mul]
      have hode := xFourierCoeff_maassR (f.psiPlusFun j) ((f.ℓ : ℤ) + (j : ℤ))
        (f.psiPlusFun_smooth j) (f.psiPlusFun_weight j) n y hy
      rw [hraise_c] at hode
      have hev : xFourierCoeff (f.psiPlusFun j) n =ᶠ[nhds y] B j n := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with v hv
        exact ih n v hv
      rw [ih n y hy, hev.deriv_eq] at hode
      apply mul_left_cancel₀ hA_ne
      rw [hode]
      by_cases hn : n ≤ 0
      · have hB0 : B j n = fun _ => (0 : ℂ) := funext fun _ => ite_eq_left hn
        rw [hB0, deriv_const]
        simp [B, hn]
      · have hm1 : 1 ≤ n.toNat := by omega
        have hn_cast : (n : ℂ) = (n.toNat : ℂ) := by
          have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this.symm
        let g : ℕ → ℝ → ℝ := fun r v =>
          (4 * Real.pi * (n.toNat : ℝ) * v) ^ f.ℓ * Real.exp (-(2 * Real.pi * (n.toNat : ℝ) * v)) *
            genLaguerre (2 * f.ℓ - 1) r (4 * Real.pi * (n.toNat : ℝ) * v)
        set K : ℂ := u * ((f.heckeEig n.toNat / Real.sqrt (n.toNat : ℝ) : ℝ) : ℂ) *
          ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f) : ℝ) : ℂ)
        set invN_j : ℂ := ((1 / Real.sqrt (laguerreNorm (2 * f.ℓ - 1) j) : ℝ) : ℂ)
        set invN_j1 : ℂ := ((1 / Real.sqrt (laguerreNorm (2 * f.ℓ - 1) (j + 1)) : ℝ) : ℂ)
        have hBj_fun : B j n = fun v : ℝ => K * invN_j * ((g j v : ℝ) : ℂ) := by
          funext v; dsimp only [B, K, invN_j, g]; rw [ite_eq_right hn]; push_cast; ring
        have hBj1_val : B (j + 1) n y = K * invN_j1 * ((g (j + 1) y : ℝ) : ℂ) := by
          dsimp only [B, K, invN_j1, g]; rw [ite_eq_right hn]; push_cast; ring
        have hgd : HasDerivAt (g j) (deriv (g j) y) y := by
          have hdiff : DifferentiableAt ℝ (g j) y := by
            dsimp only [g]
            have hlin : DifferentiableAt ℝ (fun v : ℝ => 4 * Real.pi * (n.toNat : ℝ) * v) y :=
              differentiableAt_id.const_mul _
            have hlin2 : DifferentiableAt ℝ (fun v : ℝ => -(2 * Real.pi * (n.toNat : ℝ) * v)) y :=
              (differentiableAt_id.const_mul _).neg
            exact ((hlin.pow f.ℓ).mul hlin2.exp).mul
              ((hasDerivAt_genLaguerre (2 * f.ℓ - 1) j _).differentiableAt.comp y hlin)
          exact hdiff.hasDerivAt
        have hcomp : HasDerivAt (fun v : ℝ => K * invN_j * ((g j v : ℝ) : ℂ))
            (K * invN_j * ((deriv (g j) y : ℝ) : ℂ)) y := by
          have hof : HasDerivAt (fun v : ℝ => ((g j v : ℝ) : ℂ)) ((deriv (g j) y : ℝ) : ℂ) y := by
            simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul] using
              (Complex.ofRealCLM.hasDerivAt (x := g j y)).scomp y hgd
          exact hof.const_mul (K * invN_j)
        rw [hBj_fun, hBj1_val, hcomp.deriv, hn_cast]
        have hstep : y * deriv (g j) y -
            (2 * Real.pi * (n.toNat : ℝ) * y - ((f.ℓ : ℝ) + (j : ℝ))) * g j y =
            ((j + 1 : ℕ) : ℝ) * g (j + 1) y :=
          laguerre_profile_step f.ℓ j f.hℓ n.toNat hm1 y hy
        have hstepC : (y : ℂ) * ((deriv (g j) y : ℝ) : ℂ) -
            (2 * Real.pi * (n.toNat : ℂ) * (y : ℂ) - ((f.ℓ : ℂ) + (j : ℂ))) * ((g j y : ℝ) : ℂ) =
            ((j : ℂ) + 1) * ((g (j + 1) y : ℝ) : ℂ) := by
          have h := congrArg Complex.ofReal hstep
          simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
            Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one,
            Nat.cast_add, Nat.cast_one] using h
        have hnorm_step := holoA_mul_inv_sqrt_laguerreNorm f.ℓ j f.hℓ
        have hnorm_stepC : ((holoA f.ℓ ((f.ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) * invN_j1 =
            ((j : ℂ) + 1) * invN_j := by
          have h := congrArg Complex.ofReal hnorm_step
          dsimp only [invN_j, invN_j1]
          simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add,
            Complex.ofReal_one, Nat.cast_add, Nat.cast_one] using h
        push_cast
        calc (y : ℂ) * (K * invN_j * ((deriv (g j) y : ℝ) : ℂ)) -
              (2 * Real.pi * (n.toNat : ℂ) * (y : ℂ) - ((f.ℓ : ℂ) + (j : ℂ))) *
                (K * invN_j * ((g j y : ℝ) : ℂ))
            = K * invN_j *
                ((y : ℂ) * ((deriv (g j) y : ℝ) : ℂ) -
                  (2 * Real.pi * (n.toNat : ℂ) * (y : ℂ) - ((f.ℓ : ℂ) + (j : ℂ))) *
                    ((g j y : ℝ) : ℂ)) := by ring
          _ = K * invN_j * (((j : ℂ) + 1) * ((g (j + 1) y : ℝ) : ℂ)) := by rw [hstepC]
          _ = K * (((j : ℂ) + 1) * invN_j) * ((g (j + 1) y : ℝ) : ℂ) := by ring
          _ = K * (((holoA f.ℓ ((f.ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) * invN_j1) *
                ((g (j + 1) y : ℝ) : ℂ) := by rw [← hnorm_stepC]
          _ = ((holoA f.ℓ ((f.ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) *
                (K * invN_j1 * ((g (j + 1) y : ℝ) : ℂ)) := by ring
  intro j n y hy
  rw [← xFourierCoeff_eq_integral _ n y hy]
  exact hmain j n y hy

private lemma sqrt_holoProfileSq_eq (ℓ j : ℕ) (hℓ : 6 ≤ ℓ) {v : ℝ} (hv : 0 < v) :
    Real.sqrt (RealHoloUnfolding.holoProfileSq ℓ j v) =
      (1 / Real.sqrt (laguerreNorm (2 * ℓ - 1) j)) *
        (4 * Real.pi * v) ^ ℓ * Real.exp (-(2 * Real.pi * v)) *
        |genLaguerre (2 * ℓ - 1) j (4 * Real.pi * v)| := by
  set x : ℝ := 4 * Real.pi * v
  have hx : 0 < x := by positivity
  have hnorm_pos : 0 < laguerreNorm (2 * ℓ - 1) j := laguerreNorm_pos (2 * ℓ - 1) j
  have hsq : RealHoloUnfolding.holoProfileSq ℓ j v =
      ((1 / Real.sqrt (laguerreNorm (2 * ℓ - 1) j)) *
        x ^ ℓ * Real.exp (-(2 * Real.pi * v)) *
        |genLaguerre (2 * ℓ - 1) j x|) ^ 2 := by
    have hpow : x * x ^ (2 * ℓ - 1) = (x ^ ℓ) ^ 2 := by
      have h2ℓ : 1 ≤ 2 * ℓ := by omega
      rw [← pow_succ', Nat.sub_add_cancel h2ℓ, ← pow_mul, mul_comm ℓ 2]
    have hexp : Real.exp (-x) = (Real.exp (-(2 * Real.pi * v))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; dsimp only [x]; ring
    have hL : RealHoloUnfolding.holoProfileSq ℓ j v =
        x * (x ^ (2 * ℓ - 1) * Real.exp (-x) * genLaguerre (2 * ℓ - 1) j x ^ 2 /
          laguerreNorm (2 * ℓ - 1) j) := rfl
    rw [hL]
    conv_rhs =>
      rw [mul_pow, mul_pow, mul_pow, one_div_pow, Real.sq_sqrt hnorm_pos.le, sq_abs]
    rw [← hpow, ← hexp]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- **Raised holomorphic Fourier coefficient vanishing (`n ≤ 0`) and exact modulus (`n ≥ 1`):** -/
theorem holo_psiPlusFun_fourier_coeff (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (j : ℕ) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    (n ≤ 0 →
      ∫ x in (0 : ℝ)..1,
        f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) = 0) ∧
    (1 ≤ n →
      ‖∫ x in (0 : ℝ)..1,
        f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖ =
        (|f.heckeEig n.toNat| / Real.sqrt (n.toNat : ℝ)) *
          (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y))) := by
  obtain ⟨u, hu_norm, hexact⟩ := holo_psiPlusFun_fourier_coeff_exact inp f
  constructor
  · intro hn
    rw [hexact j n y hy, ite_eq_left hn]
  · intro hn
    have hnot : ¬ n ≤ 0 := by omega
    rw [hexact j n y hy, ite_eq_right hnot]
    have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
    have hn_eq : (n.toNat : ℝ) = (n : ℝ) := by
      have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hv_pos : 0 < (n : ℝ) * y := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact mul_pos this hy
    have h4 : 4 * Real.pi * (n : ℝ) * y = 4 * Real.pi * ((n : ℝ) * y) := by ring
    have h2 : 2 * Real.pi * (n : ℝ) * y = 2 * Real.pi * ((n : ℝ) * y) := by ring
    rw [norm_mul, norm_mul, hu_norm, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))),
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (laguerreNorm_pos (2 * f.ℓ - 1) j))),
      abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi * (n.toNat : ℝ) * y) f.ℓ),
      abs_of_pos (Real.exp_pos _),
      hn_eq, h4, h2, sqrt_holoProfileSq_eq f.ℓ j f.hℓ hv_pos]
    ring

private lemma tsum_int_eq_tsum_nat_of_nonpos_zero {f : ℤ → ℝ}
    (hf : ∀ n : ℤ, n ≤ 0 → f n = 0) :
    ∑' n : ℤ, f n = ∑' n : ℕ, f (n : ℤ) := by
  have hneg_zero : (fun n : ℕ => f (-((n : ℤ) + 1))) = fun _ => (0 : ℝ) :=
    funext fun n => hf (-((n : ℤ) + 1)) (by omega)
  by_cases hsum : Summable (fun n : ℕ => f (n : ℤ))
  · have hsum_neg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
      rw [hneg_zero]; exact summable_zero
    rw [tsum_of_nat_of_neg_add_one hsum hsum_neg, hneg_zero, tsum_zero, add_zero]
  · have hnotZ : ¬ Summable f := fun hZ =>
      hsum (hZ.comp_injective Nat.cast_injective)
    rw [tsum_eq_zero_of_not_summable hnotZ, tsum_eq_zero_of_not_summable hsum]

/-- **Holomorphic horizontal Parseval cross-correlation bound (`+h` exponential, matching `n` and `n + h`):** -/
theorem holo_horizontal_cross_bound (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (j j' : ℕ) (h : ℤ) (y : ℝ) (hy : 0 < y) :
    ‖∫ x in (0 : ℝ)..1,
        f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
        star (f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) *
        Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ,
        if n = 0 ∨ ¬ (0 < (n : ℤ) + h) then (0 : ℝ) else
          (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
            Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
          (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) := by
  let F : ℝ → ℂ := fun x => f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  let G : ℝ → ℂ := fun x => f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  have hF_cont : Continuous F := by
    have h1 := continuous_iwasawaPullback_x (f.psiPlusFun_smooth j) y hy
    refine h1.congr fun x => by simp [F, iwasawaPullback, hy]
  have hG_cont : Continuous G := by
    have h1 := continuous_iwasawaPullback_x (f.psiPlusFun_smooth j') y hy
    refine h1.congr fun x => by simp [G, iwasawaPullback, hy]
  have hle := horizontal_cross_norm_le F G hF_cont hG_cont h
  refine hle.trans (le_of_eq ?_)
  rw [tsum_int_eq_tsum_nat_of_nonpos_zero]
  · congr 1; funext n
    dsimp only [F, G]
    by_cases hcond : n = 0 ∨ ¬ (0 < (n : ℤ) + h)
    · rw [ite_eq_left hcond]
      rcases hcond with rfl | hnh
      · simp only [Nat.cast_zero]
        rw [(holo_psiPlusFun_fourier_coeff inp f j 0 y hy).1 le_rfl, norm_zero, zero_mul]
      · have hle0 : (n : ℤ) + h ≤ 0 := by omega
        rw [(holo_psiPlusFun_fourier_coeff inp f j' ((n : ℤ) + h) y hy).1 hle0, norm_zero, mul_zero]
    · rw [ite_eq_right hcond]
      push Not at hcond
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      have hnh1 : (1 : ℤ) ≤ (n : ℤ) + h := by omega
      rw [(holo_psiPlusFun_fourier_coeff inp f j (n : ℤ) y hy).2 hn1,
        (holo_psiPlusFun_fourier_coeff inp f j' ((n : ℤ) + h) y hy).2 hnh1]
      have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
      have hnh_cast : ((((n : ℤ) + h).toNat : ℕ) : ℝ) = (((n : ℤ) + h : ℤ) : ℝ) := by
        have : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hpi_sq : (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
          (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) =
          Real.pi ^ 2 / (6 * inp.L_ad_holo f) := by
        rw [← sq, div_pow, Real.sq_sqrt (by positivity)]
      simp only [Int.toNat_natCast, Int.cast_natCast]
      rw [hnh_cast, Real.sqrt_mul (Nat.cast_nonneg n), abs_mul]
      calc (|f.heckeEig n| / Real.sqrt (n : ℝ) * (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
              Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y))) *
            (|f.heckeEig ((n : ℤ) + h).toNat| / Real.sqrt (((n : ℤ) + h : ℤ) : ℝ) *
              (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
              Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h : ℤ) : ℝ) * y)))
          = (|f.heckeEig n| * |f.heckeEig ((n : ℤ) + h).toNat| /
              (Real.sqrt (n : ℝ) * Real.sqrt (((n : ℤ) + h : ℤ) : ℝ))) *
            ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
              (Real.pi / Real.sqrt (6 * inp.L_ad_holo f))) *
            Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
            Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h : ℤ) : ℝ) * y)) := by ring
        _ = _ := by rw [hpi_sq]
  · intro n hn
    dsimp only [F]
    rw [(holo_psiPlusFun_fourier_coeff inp f j n y hy).1 hn, norm_zero, zero_mul]

/-- **Holomorphic horizontal Parseval cross-correlation bound (`-h` exponential, giving `n` and `n - h`):** -/
theorem holo_horizontal_cross_bound_neg (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (j j' : ℕ) (h : ℤ) (y : ℝ) (hy : 0 < y) :
    ‖∫ x in (0 : ℝ)..1,
        f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
        star (f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) *
        Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖ ≤
      ∑' n : ℕ,
        if n = 0 ∨ ¬ (0 < (n : ℤ) - h) then (0 : ℝ) else
          (|f.heckeEig n * f.heckeEig ((n : ℤ) - h).toNat| /
            Real.sqrt ((n : ℝ) * (((n : ℤ) - h).toNat : ℝ))) *
          (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) - h).toNat : ℝ) * y)) := by
  have h1 := holo_horizontal_cross_bound inp f j j' (-h) y hy
  convert h1 using 2
  · congr 1; funext x; congr 2; push_cast; ring
  · funext n; simp [sub_eq_add_neg]

/-- **Holomorphic horizontal Parseval identity (`h = 0, d = 0`, for cusp escape):** -/
theorem holo_horizontal_parseval (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (j : ℕ) (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, ‖f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 =
      ∑' n : ℕ,
        if n = 0 then (0 : ℝ) else
          (f.heckeEig n ^ 2 / (n : ℝ)) *
          (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
          RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) := by
  let F : ℝ → ℂ := fun x => f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  have hF_cont : Continuous F := by
    have h1 := continuous_iwasawaPullback_x (f.psiPlusFun_smooth j) y hy
    refine h1.congr fun x => by simp [F, iwasawaPullback, hy]
  rw [horizontal_parseval_sq F hF_cont, tsum_int_eq_tsum_nat_of_nonpos_zero]
  · congr 1; funext n
    dsimp only [F]
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, ↓reduceIte]
      rw [(holo_psiPlusFun_fourier_coeff inp f j 0 y hy).1 le_rfl]
      simp
    · rw [ite_eq_right hn]
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      rw [(holo_psiPlusFun_fourier_coeff inp f j (n : ℤ) y hy).2 hn1]
      have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
      have hprof_nn : 0 ≤ RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) := by
        unfold RealHoloUnfolding.holoProfileSq laguerreDensity
        have hnp : 0 < laguerreNorm (2 * f.ℓ - 1) j := laguerreNorm_pos (2 * f.ℓ - 1) j
        positivity
      simp only [Int.toNat_natCast, Int.cast_natCast, mul_pow, div_pow, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * inp.L_ad_holo f),
        Real.sq_sqrt hprof_nn]
  · intro n hn
    dsimp only [F]
    rw [(holo_psiPlusFun_fourier_coeff inp f j n y hy).1 hn]
    simp

end EffectiveQUE.RealObjects.RealFourierExpansions
