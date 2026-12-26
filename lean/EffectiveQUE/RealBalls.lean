-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Section 8.2: Smooth Radial Cutoffs and Self-Adjoint Geodesic-Ball Sandwich

Constructs the smooth radial cutoff observables `0 ≤ F_- ≤ 1_{B(x,r)} ≤ F_+ ≤ 1` from
`Real.smoothTransition` and the classical normal-coordinate charts (`inp.normal_coords`),
proving:
1. Self-adjointness of `mulOpBounded φ` and compressed operators `P (M_φ - c I) P` for real-valued `φ`.
2. Monotonicity of real quadratic forms `Re ⟪M_{φ₁} u, u⟫ ≤ Re ⟪M_{φ₂} u, u⟫` when `φ₁ ≤ φ₂`.
3. Uniform `C^32` derivative bounds `‖F_±‖_{C^32(K₀')} ≤ C_cut (ε r)^{-32}` and volume gap
   `m(F_+ - F_-) ≤ C_cut ε r³` (eq. (8.4)), ready to wire into `MaassRepData.radial_cutoff` and
   `HoloRepData.radial_cutoff`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects

open scoped BigOperators ComplexInnerProductSpace MatrixGroups ContDiff UpperHalfPlane Topology
open MeasureTheory

/-! ### 0. Openness and Measurability of Geodesic Balls `B(x, r)` -/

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

private lemma sl2_iwasawa_eq (A : SL(2, ℝ)) (θ : ℝ)
    (hcos : Real.cos θ = (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
      Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2))
    (hsin : Real.sin θ = -(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
      Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)) :
    let a := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let hy : 0 < (c ^ 2 + d ^ 2)⁻¹ := inv_pos.mpr (sl2_bottom_row_pos A)
    slN ((a * c + b * d) / (c ^ 2 + d ^ 2)) * slA (c ^ 2 + d ^ 2)⁻¹ hy * slK θ = A := by
  intro a b c d hy
  have hpos : 0 < c ^ 2 + d ^ 2 := sl2_bottom_row_pos A
  have hsq : Real.sqrt (c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq2 : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hpos.le
  have hsq_inv : Real.sqrt (c ^ 2 + d ^ 2)⁻¹ = (Real.sqrt (c ^ 2 + d ^ 2))⁻¹ :=
    Real.sqrt_inv (c ^ 2 + d ^ 2)
  have hdet : a * d - b * c = 1 := by
    have := A.prop; rwa [Matrix.det_fin_two] at this
  have hcos' : Real.cos θ = d / Real.sqrt (c ^ 2 + d ^ 2) := hcos
  have hsin' : Real.sin θ = -c / Real.sqrt (c ^ 2 + d ^ 2) := hsin
  apply Subtype.ext; ext i j
  change (((slN ((a * c + b * d) / (c ^ 2 + d ^ 2)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (slA (c ^ 2 + d ^ 2)⁻¹ hy : Matrix (Fin 2) (Fin 2) ℝ)) *
      (slK θ : Matrix (Fin 2) (Fin 2) ℝ)) i j = (A : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [slN, slA, slK, Matrix.mul_apply, Fin.sum_univ_two, hcos', hsin', hsq_inv]
  · change (Real.sqrt (c ^ 2 + d ^ 2))⁻¹ * (d / Real.sqrt (c ^ 2 + d ^ 2)) +
      -((a * c + b * d) / (c ^ 2 + d ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) *
        (-c / Real.sqrt (c ^ 2 + d ^ 2))) = a
    field_simp [hsq, hpos.ne']; rw [hsq2]; linear_combination -(c ^ 2 + d ^ 2) * d * hdet
  · change (Real.sqrt (c ^ 2 + d ^ 2))⁻¹ * (-c / Real.sqrt (c ^ 2 + d ^ 2)) +
      (a * c + b * d) / (c ^ 2 + d ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) *
        (d / Real.sqrt (c ^ 2 + d ^ 2)) = b
    field_simp [hsq, hpos.ne']; rw [hsq2]; linear_combination (c ^ 2 + d ^ 2) * c * hdet
  · change -(Real.sqrt (c ^ 2 + d ^ 2) * (-c / Real.sqrt (c ^ 2 + d ^ 2))) = c
    field_simp [hsq]
  · change Real.sqrt (c ^ 2 + d ^ 2) * (d / Real.sqrt (c ^ 2 + d ^ 2)) = d
    field_simp [hsq]

private lemma slExpH_eq_slA (v : ℝ) (hv : 0 < v) :
    slExpH (Real.log v / 2) = slA v hv := by
  apply Subtype.ext; ext i j
  have h1 : Real.exp (Real.log v / 2) = Real.sqrt v := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv]; congr 1; ring
  have h2 : Real.exp (-(Real.log v / 2)) = (Real.sqrt v)⁻¹ := by
    rw [Real.exp_neg, h1]
  fin_cases i <;> fin_cases j <;> simp [slExpH, slA, h1, h2]

/-- Explicit smooth `C^∞` Iwasawa segment in `SL(2, ℝ)` connecting `A` to `A * slN u * slExpH w * slK φ`. -/
noncomputable def iwasawaSegment (A : SL(2, ℝ)) (u w φ : ℝ) : C1SegmentSL2 where
  path := fun s =>
    (A : Matrix (Fin 2) (Fin 2) ℝ) *
      ((slN (s * u) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((slExpH (s * w) : Matrix (Fin 2) (Fin 2) ℝ) *
          (slK (s * φ) : Matrix (Fin 2) (Fin 2) ℝ)))
  det_one := fun s => by
    simp only [Matrix.det_mul, A.prop, (slN _).prop, (slExpH _).prop, (slK _).prop, mul_one]
  contDiff := fun i j => by
    have hmul : ∀ (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ r s, ContDiff ℝ 1 (fun t => P t r s)) →
        (∀ r s, ContDiff ℝ 1 (fun t => Q t r s)) →
        ∀ r s, ContDiff ℝ 1 (fun t => (P t * Q t) r s) := by
      intro P Q hP hQ r s
      have heq : (fun t => (P t * Q t) r s) = fun t => P t r 0 * Q t 0 s + P t r 1 * Q t 1 s := by
        funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [heq]
      exact ((hP r 0).mul (hQ 0 s)).add ((hP r 1).mul (hQ 1 s))
    have hN : ∀ r s, ContDiff ℝ 1 (fun t : ℝ => (slN (t * u) : Matrix (Fin 2) (Fin 2) ℝ) r s) := by
      intro r s; fin_cases r <;> fin_cases s
      · change ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)); exact contDiff_const
      · change ContDiff ℝ 1 (fun t : ℝ => t * u); exact contDiff_id.mul contDiff_const
      · change ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)); exact contDiff_const
      · change ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)); exact contDiff_const
    have hH : ∀ r s, ContDiff ℝ 1 (fun t : ℝ => (slExpH (t * w) : Matrix (Fin 2) (Fin 2) ℝ) r s) := by
      intro r s; fin_cases r <;> fin_cases s
      · change ContDiff ℝ 1 (fun t : ℝ => Real.exp (t * w))
        exact Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
      · change ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)); exact contDiff_const
      · change ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)); exact contDiff_const
      · change ContDiff ℝ 1 (fun t : ℝ => Real.exp (-(t * w)))
        exact Real.contDiff_exp.comp (contDiff_id.mul contDiff_const).neg
    have hK : ∀ r s, ContDiff ℝ 1 (fun t : ℝ => (slK (t * φ) : Matrix (Fin 2) (Fin 2) ℝ) r s) := by
      intro r s; fin_cases r <;> fin_cases s
      · change ContDiff ℝ 1 (fun t : ℝ => Real.cos (t * φ))
        exact Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)
      · change ContDiff ℝ 1 (fun t : ℝ => Real.sin (t * φ))
        exact Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)
      · change ContDiff ℝ 1 (fun t : ℝ => -Real.sin (t * φ))
        exact (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).neg
      · change ContDiff ℝ 1 (fun t : ℝ => Real.cos (t * φ))
        exact Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)
    exact hmul (fun _ => (A : Matrix (Fin 2) (Fin 2) ℝ)) _ (fun _ _ => contDiff_const)
      (hmul _ _ hN (hmul _ _ hH hK)) i j

private lemma norm_sub_mul_I (c d : ℝ) : ‖(d : ℂ) - (c : ℂ) * Complex.I‖ = Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : ((d : ℂ) - (c : ℂ) * Complex.I).re = d := by simp
  have him : ((d : ℂ) - (c : ℂ) * Complex.I).im = -c := by simp
  rw [hre, him]; congr 1; ring

private lemma sl2_iwasawa_exists (M : SL(2, ℝ)) :
    ∃ u w φ : ℝ, M = slN u * slExpH w * slK φ := by
  let a := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b := (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let c := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let d := (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hpos : 0 < c ^ 2 + d ^ 2 := sl2_bottom_row_pos M
  let z : ℂ := (d : ℂ) - (c : ℂ) * Complex.I
  have hz_re : z.re = d := by simp [z]
  have hz_im : z.im = -c := by simp [z]
  have hz_norm : ‖z‖ = Real.sqrt (c ^ 2 + d ^ 2) := norm_sub_mul_I c d
  have hz_ne : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hz_norm]; exact (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨(a * c + b * d) / (c ^ 2 + d ^ 2), Real.log (c ^ 2 + d ^ 2)⁻¹ / 2, Complex.arg z, ?_⟩
  rw [slExpH_eq_slA _ (inv_pos.mpr hpos)]
  symm
  refine sl2_iwasawa_eq M (Complex.arg z) ?_ ?_
  · rw [Complex.cos_arg hz_ne, hz_norm, hz_re]
  · rw [Complex.sin_arg, hz_norm, hz_im]

private lemma piecewiseC1Path_nonempty (x y : PhaseSpaceX) : Nonempty (PiecewiseC1Path x y) := by
  obtain ⟨gx, rfl⟩ := Quot.exists_rep x
  obtain ⟨gy, rfl⟩ := Quot.exists_rep y
  obtain ⟨Ax, rfl⟩ := QuotientGroup.mk_surjective gx
  obtain ⟨Ay, rfl⟩ := QuotientGroup.mk_surjective gy
  obtain ⟨u, w, φ, hM⟩ := sl2_iwasawa_exists (Ax⁻¹ * Ay)
  let seg := iwasawaSegment Ax u w φ
  have h0 : (⟨seg.path 0, seg.det_one 0⟩ : SL(2, ℝ)) = Ax := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [seg, iwasawaSegment, slN, slExpH, slK, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : (⟨seg.path 1, seg.det_one 1⟩ : SL(2, ℝ)) = Ay := by
    have hmul : Ax * (slN u * slExpH w * slK φ) = Ay := by rw [← hM, mul_inv_cancel_left]
    rw [← hmul]
    apply Subtype.ext
    change (Ax : Matrix (Fin 2) (Fin 2) ℝ) *
        ((slN (1 * u) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((slExpH (1 * w) : Matrix (Fin 2) (Fin 2) ℝ) *
            (slK (1 * φ) : Matrix (Fin 2) (Fin 2) ℝ))) =
      ((Ax * (slN u * slExpH w * slK φ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    simp only [one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  exact ⟨.snoc (.nil _) seg (congr_arg (fun g => projX (toG g)) h0)
    (congr_arg (fun g => projX (toG g)) h1)⟩

private lemma seg_length_nonneg (g : RiemannianMetricX) (seg : C1SegmentSL2) :
    0 ≤ seg.length g :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.sqrt_nonneg _

private lemma path_length_nonneg (g : RiemannianMetricX) {x y : PhaseSpaceX}
    (p : PiecewiseC1Path x y) : 0 ≤ p.length g := by
  induction p with
  | nil => simp [PiecewiseC1Path.length]
  | snoc _ seg _ _ ih =>
    simp only [PiecewiseC1Path.length]
    exact add_nonneg ih (seg_length_nonneg g seg)

private lemma continuous_tensor_sl2 (g : RiemannianMetricX) (i j : Fin 3) :
    Continuous (fun A : SL(2, ℝ) => g.tensor (projX (toG A)) i j) := by
  rw [continuous_iff_continuousAt]
  intro A₀
  let c₀ := (A₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  let d₀ := (A₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  let z₀ : ℂ := (d₀ : ℂ) - (c₀ : ℂ) * Complex.I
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
  have hpos0 : 0 < c₀ ^ 2 + d₀ ^ 2 := sl2_bottom_row_pos A₀
  have hz0_norm : ‖z₀‖ = Real.sqrt (c₀ ^ 2 + d₀ ^ 2) := norm_sub_mul_I c₀ d₀
  have hw0 : w A₀ = ((Real.sqrt (c₀ ^ 2 + d₀ ^ 2) : ℝ) : ℂ) := by
    dsimp [w]
    have hpolar := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hz0_norm] at hpolar
    calc Complex.exp (-(θ₀ : ℂ) * Complex.I) * z₀
        = Complex.exp (-(θ₀ : ℂ) * Complex.I) *
            (((Real.sqrt (c₀ ^ 2 + d₀ ^ 2) : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := by
          rw [hpolar]
      _ = ((Real.sqrt (c₀ ^ 2 + d₀ ^ 2) : ℝ) : ℂ) *
            (Complex.exp (-(θ₀ : ℂ) * Complex.I) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := by ring
      _ = ((Real.sqrt (c₀ ^ 2 + d₀ ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.exp_add]; simp
  have hw0_slit : w A₀ ∈ Complex.slitPlane := by
    rw [hw0, Complex.mem_slitPlane_iff]
    left; simp [Real.sqrt_pos.mpr hpos0]
  have hcont_entry : ∀ r s : Fin 2, Continuous (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ) r s) :=
    fun r s => (continuous_apply s).comp ((continuous_apply r).comp continuous_subtype_val)
  have hw_cont : Continuous w :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (hcont_entry 1 1)).sub
      ((Complex.continuous_ofReal.comp (hcont_entry 1 0)).mul continuous_const))
  have hθ_contAt : ContinuousAt θF A₀ :=
    ((Complex.continuousAt_arg hw0_slit).comp hw_cont.continuousAt).add continuousAt_const
  have hu_contAt : ContinuousAt uF A₀ := by
    refine ContinuousAt.div ?_ ?_ (sl2_bottom_row_pos A₀).ne'
    · exact ((hcont_entry 0 0).continuousAt.mul (hcont_entry 1 0).continuousAt).add
        ((hcont_entry 0 1).continuousAt.mul (hcont_entry 1 1).continuousAt)
    · exact ((hcont_entry 1 0).continuousAt.pow 2).add ((hcont_entry 1 1).continuousAt.pow 2)
  have hv_contAt : ContinuousAt vF A₀ :=
    ContinuousAt.inv₀ (((hcont_entry 1 0).continuousAt.pow 2).add ((hcont_entry 1 1).continuousAt.pow 2))
      (sl2_bottom_row_pos A₀).ne'
  have hchart_contAt : ContinuousAt (fun A : SL(2, ℝ) => (uF A, vF A, θF A)) A₀ :=
    hu_contAt.prodMk (hv_contAt.prodMk hθ_contAt)
  have hpb_contOn : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (iwasawaPullback (fun x => ((g.tensor x i j : ℝ) : ℂ)) p).re)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    Complex.continuous_re.comp_continuousOn (g.smooth_entries i j).continuousOn
  have hopen_pos : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hpb_contAt : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      (iwasawaPullback (fun x => ((g.tensor x i j : ℝ) : ℂ)) p).re) (uF A₀, vF A₀, θF A₀) :=
    hpb_contOn.continuousAt (hopen_pos.mem_nhds
      (show (uF A₀, vF A₀, θF A₀) ∈ {p : ℝ × ℝ × ℝ | 0 < p.2.1} from inv_pos.mpr hpos0))
  have hcomp : ContinuousAt (fun A : SL(2, ℝ) =>
      (iwasawaPullback (fun x => ((g.tensor x i j : ℝ) : ℂ)) (uF A, vF A, θF A)).re) A₀ :=
    ContinuousAt.comp (f := fun A : SL(2, ℝ) => (uF A, vF A, θF A)) hpb_contAt hchart_contAt
  have heq : (fun A : SL(2, ℝ) => g.tensor (projX (toG A)) i j) =
      (fun A : SL(2, ℝ) => (iwasawaPullback (fun x => ((g.tensor x i j : ℝ) : ℂ)) (uF A, vF A, θF A)).re) := by
    funext A
    have hposA : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 :=
      sl2_bottom_row_pos A
    have hvA : 0 < vF A := inv_pos.mpr hposA
    simp only [iwasawaPullback, hvA, ↓reduceDIte, Complex.ofReal_re]
    congr 2
    unfold iwasawaRaw
    congr 1
    let zA : ℂ := ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
      ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I
    have hzA_norm : ‖zA‖ = Real.sqrt ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) :=
      norm_sub_mul_I ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
    have hwA_norm : ‖w A‖ = ‖zA‖ := by
      dsimp [w]
      have h1 : Complex.exp (-(θ₀ : ℂ) * Complex.I) = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring_nf
      rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hpolar_w := Complex.norm_mul_exp_arg_mul_I (w A)
    have hcis : Complex.exp ((θF A : ℂ) * Complex.I) = zA / ((‖zA‖ : ℝ) : ℂ) := by
      have hzA_ne : ((‖zA‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by rw [hzA_norm]; exact (Real.sqrt_pos.mpr hposA).ne' : ‖zA‖ ≠ 0)
      rw [eq_div_iff hzA_ne]
      calc Complex.exp ((θF A : ℂ) * Complex.I) * ((‖zA‖ : ℝ) : ℂ)
          = Complex.exp ((θ₀ : ℂ) * Complex.I) *
              (((‖w A‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (w A) : ℂ) * Complex.I)) := by
            dsimp [θF]; rw [hwA_norm, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
        _ = Complex.exp ((θ₀ : ℂ) * Complex.I) * w A := by rw [hpolar_w]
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
    exact (sl2_iwasawa_eq A (θF A) hcos hsin).symm
  rw [heq]; exact hcomp

private lemma iwasawaSegment_vel_eq (A : SL(2, ℝ)) (u w φ s : ℝ) :
    let seg := iwasawaSegment A u w φ
    let Emat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let Hmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let _N : Matrix (Fin 2) (Fin 2) ℝ := slN (s * u)
    let H : Matrix (Fin 2) (Fin 2) ℝ := slExpH (s * w)
    let K : Matrix (Fin 2) (Fin 2) ℝ := slK (s * φ)
    let V := (K⁻¹ * H⁻¹) * (u • Emat) * (H * K) + K⁻¹ * (w • Hmat) * K + φ • Kmat
    seg.vel s = ![V 0 1, V 1 0, V 0 0] := by
  intro seg Emat Hmat Kmat N H K V
  have hmul_deriv : ∀ (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (P' Q' : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, HasDerivAt (fun t => P t i j) (P' i j) s) →
      (∀ i j, HasDerivAt (fun t => Q t i j) (Q' i j) s) →
      ∀ i j, HasDerivAt (fun t => (P t * Q t) i j) ((P' * Q s + P s * Q') i j) s := by
    intro P Q P' Q' hP hQ i j
    have heq : (fun t => (P t * Q t) i j) = fun t => P t i 0 * Q t 0 j + P t i 1 * Q t 1 j := by
      funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    have h0 := (hP i 0).mul (hQ 0 j)
    have h1 := (hP i 1).mul (hQ 1 j)
    convert h0.add h1 using 1
    simp [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hN_d : ∀ i j, HasDerivAt (fun t : ℝ => (slN (t * u) : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((N * (u • Emat)) i j) s := by
    intro i j; fin_cases i <;> fin_cases j
    · have h1 : (N * (u • Emat)) 0 0 = 0 := by simp [N, Emat, slN, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((N * (u • Emat)) 0 0) s; rw [h1]; exact hasDerivAt_const s (1 : ℝ)
    · have h1 : (N * (u • Emat)) 0 1 = 1 * u := by simp [N, Emat, slN, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => t * u) ((N * (u • Emat)) 0 1) s; rw [h1]; exact (hasDerivAt_id s).mul_const u
    · have h1 : (N * (u • Emat)) 1 0 = 0 := by simp [N, Emat, slN, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((N * (u • Emat)) 1 0) s; rw [h1]; exact hasDerivAt_const s (0 : ℝ)
    · have h1 : (N * (u • Emat)) 1 1 = 0 := by simp [N, Emat, slN, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((N * (u • Emat)) 1 1) s; rw [h1]; exact hasDerivAt_const s (1 : ℝ)
  have hH_d : ∀ i j, HasDerivAt (fun t : ℝ => (slExpH (t * w) : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((H * (w • Hmat)) i j) s := by
    intro i j; fin_cases i <;> fin_cases j
    · have h1 : (H * (w • Hmat)) 0 0 = Real.exp (s * w) * (1 * w) := by
        simp [H, Hmat, slExpH, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => Real.exp (t * w)) ((H * (w • Hmat)) 0 0) s
      rw [h1]; exact (Real.hasDerivAt_exp (s * w)).comp s ((hasDerivAt_id s).mul_const w)
    · have h1 : (H * (w • Hmat)) 0 1 = 0 := by simp [H, Hmat, slExpH, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((H * (w • Hmat)) 0 1) s; rw [h1]; exact hasDerivAt_const s (0 : ℝ)
    · have h1 : (H * (w • Hmat)) 1 0 = 0 := by simp [H, Hmat, slExpH, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((H * (w • Hmat)) 1 0) s; rw [h1]; exact hasDerivAt_const s (0 : ℝ)
    · have h1 : (H * (w • Hmat)) 1 1 = Real.exp (-(s * w)) * (-(1 * w)) := by
        simp [H, Hmat, slExpH, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => Real.exp (-(t * w))) ((H * (w • Hmat)) 1 1) s
      rw [h1]; exact (Real.hasDerivAt_exp (-(s * w))).comp s ((hasDerivAt_id s).mul_const w).neg
  have hK_d : ∀ i j, HasDerivAt (fun t : ℝ => (slK (t * φ) : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((K * (φ • Kmat)) i j) s := by
    intro i j; fin_cases i <;> fin_cases j
    · have h1 : (K * (φ • Kmat)) 0 0 = -Real.sin (s * φ) * (1 * φ) := by
        simp [K, Kmat, slK, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => Real.cos (t * φ)) ((K * (φ • Kmat)) 0 0) s
      rw [h1]; exact (Real.hasDerivAt_cos (s * φ)).comp s ((hasDerivAt_id s).mul_const φ)
    · have h1 : (K * (φ • Kmat)) 0 1 = Real.cos (s * φ) * (1 * φ) := by
        simp [K, Kmat, slK, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => Real.sin (t * φ)) ((K * (φ • Kmat)) 0 1) s
      rw [h1]; exact (Real.hasDerivAt_sin (s * φ)).comp s ((hasDerivAt_id s).mul_const φ)
    · have h1 : (K * (φ • Kmat)) 1 0 = -(Real.cos (s * φ) * (1 * φ)) := by
        simp [K, Kmat, slK, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => -Real.sin (t * φ)) ((K * (φ • Kmat)) 1 0) s
      rw [h1]; exact ((Real.hasDerivAt_sin (s * φ)).comp s ((hasDerivAt_id s).mul_const φ)).neg
    · have h1 : (K * (φ • Kmat)) 1 1 = -Real.sin (s * φ) * (1 * φ) := by
        simp [K, Kmat, slK, Matrix.mul_apply, Fin.sum_univ_two]
      change HasDerivAt (fun t : ℝ => Real.cos (t * φ)) ((K * (φ • Kmat)) 1 1) s
      rw [h1]; exact (Real.hasDerivAt_cos (s * φ)).comp s ((hasDerivAt_id s).mul_const φ)
  have hHK_d := hmul_deriv _ _ _ _ hH_d hK_d
  have hNHK_d := hmul_deriv _ _ _ _ hN_d hHK_d
  have hfull_d := hmul_deriv (fun _ => (A : Matrix (Fin 2) (Fin 2) ℝ)) _ 0 _
    (fun i j => hasDerivAt_const s ((A : Matrix (Fin 2) (Fin 2) ℝ) i j)) hNHK_d
  have hD : (Matrix.of fun i j => deriv (fun t => seg.path t i j) s) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) *
        (N * (u • Emat) * (H * K) + N * (H * (w • Hmat) * K + H * (K * (φ • Kmat)))) := by
    ext i j
    change deriv (fun t => seg.path t i j) s = _
    dsimp only [seg, iwasawaSegment]
    rw [(hfull_d i j).deriv]
    simp only [Matrix.zero_mul, zero_add, N, H, K, Matrix.mul_assoc]
  have hinv_SL : ∀ X : SL(2, ℝ), ((X : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * (X : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    fun X => Matrix.nonsing_inv_mul _ (by rw [X.prop]; exact isUnit_one)
  have hmul_inv : (seg.path s)⁻¹ = K⁻¹ * H⁻¹ * N⁻¹ * (A : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ) * (N * (H * K)))⁻¹ = _
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hV : (seg.path s)⁻¹ * (Matrix.of fun i j => deriv (fun t => seg.path t i j) s) = V := by
    rw [hD, hmul_inv]
    have hAA := hinv_SL A
    have hNN := hinv_SL (slN (s * u))
    have hHH := hinv_SL (slExpH (s * w))
    have hKK := hinv_SL (slK (s * φ))
    simp only [mul_add, Matrix.mul_assoc]
    rw [show (A : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((A : Matrix (Fin 2) (Fin 2) ℝ) * _) = _ by
      rw [← Matrix.mul_assoc, hAA, one_mul]]
    rw [show (A : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((A : Matrix (Fin 2) (Fin 2) ℝ) * _) = _ by
      rw [← Matrix.mul_assoc, hAA, one_mul]]
    rw [show (A : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * ((A : Matrix (Fin 2) (Fin 2) ℝ) * _) = _ by
      rw [← Matrix.mul_assoc, hAA, one_mul]]
    rw [show N⁻¹ * (N * _) = _ by rw [← Matrix.mul_assoc, hNN, one_mul]]
    rw [show N⁻¹ * (N * _) = _ by rw [← Matrix.mul_assoc, hNN, one_mul]]
    rw [show N⁻¹ * (N * _) = _ by rw [← Matrix.mul_assoc, hNN, one_mul]]
    rw [show H⁻¹ * (H * _) = _ by rw [← Matrix.mul_assoc, hHH, one_mul]]
    rw [show H⁻¹ * (H * _) = _ by rw [← Matrix.mul_assoc, hHH, one_mul]]
    rw [show K⁻¹ * (K * _) = _ by rw [← Matrix.mul_assoc, hKK, one_mul]]
    simp only [V, Matrix.mul_assoc, add_assoc]
  unfold C1SegmentSL2.vel
  dsimp only
  rw [hV]

/-- Geodesic balls `geodesicBall g x r` are open in `PhaseSpaceX = Γ \ G` (proved directly from
    the piecewise-`C¹` path-length definition of `geodesicDist`). -/
theorem isOpen_geodesicBall (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) :
    IsOpen (geodesicBall g x r) := by
  rw [isOpen_coinduced, isOpen_coinduced]
  rw [isOpen_iff_mem_nhds]
  intro A₀ hA₀
  change geodesicDist g x (projX (toG A₀)) < r at hA₀
  have hS_ne : {L : ℝ | ∃ p : PiecewiseC1Path x (projX (toG A₀)), L = p.length g}.Nonempty := by
    obtain ⟨p⟩ := piecewiseC1Path_nonempty x (projX (toG A₀))
    exact ⟨p.length g, p, rfl⟩
  have hS_bdd : BddBelow {L : ℝ | ∃ p : PiecewiseC1Path x (projX (toG A₀)), L = p.length g} :=
    ⟨0, fun L ⟨p, hL⟩ => hL ▸ path_length_nonneg g p⟩
  obtain ⟨L₀, ⟨p₀, rfl⟩, hL₀_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hA₀
  set ε : ℝ := r - p₀.length g
  have hε : 0 < ε := sub_pos.mpr hL₀_lt
  -- On the open neighborhood `U := {B | (A₀⁻¹ * B) 1 1 > 0}` of `A₀`, Iwasawa coords `(u, w, φ)`
  -- of `A₀⁻¹ * B` are continuous and vanish at `B = A₀`.
  let U : Set SL(2, ℝ) := {B : SL(2, ℝ) | 0 < ((A₀⁻¹ * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1}
  have hcont_M : ∀ i j : Fin 2, Continuous (fun B : SL(2, ℝ) =>
      ((A₀⁻¹ * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    intro i j
    have heq : (fun B : SL(2, ℝ) => ((A₀⁻¹ * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
        fun B : SL(2, ℝ) =>
          ((A₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i 0 * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
          ((A₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i 1 * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 j := by
      funext B
      change (((A₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    have hval : Continuous (fun B : SL(2, ℝ) => (B : Matrix (Fin 2) (Fin 2) ℝ)) := continuous_induced_dom
    exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply 0).comp hval))).add
      (continuous_const.mul ((continuous_apply j).comp ((continuous_apply 1).comp hval)))
  have hU_open : IsOpen U := isOpen_lt continuous_const (hcont_M 1 1)
  have hA0_id : (A₀⁻¹ * A₀ : SL(2, ℝ)) = 1 := inv_mul_cancel A₀
  have hA₀_U : A₀ ∈ U := by
    change 0 < ((A₀⁻¹ * A₀ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    rw [hA0_id]; simp
  let uM : SL(2, ℝ) → ℝ := fun B =>
    let M : Matrix (Fin 2) (Fin 2) ℝ := (A₀⁻¹ * B : SL(2, ℝ))
    (M 0 0 * M 1 0 + M 0 1 * M 1 1) / (M 1 0 ^ 2 + M 1 1 ^ 2)
  let wM : SL(2, ℝ) → ℝ := fun B =>
    let M : Matrix (Fin 2) (Fin 2) ℝ := (A₀⁻¹ * B : SL(2, ℝ))
    Real.log (M 1 0 ^ 2 + M 1 1 ^ 2)⁻¹ / 2
  let φM : SL(2, ℝ) → ℝ := fun B =>
    let M : Matrix (Fin 2) (Fin 2) ℝ := (A₀⁻¹ * B : SL(2, ℝ))
    Real.arctan (-(M 1 0) / (M 1 1))
  have hSeg_eq : ∀ B ∈ U,
      (A₀⁻¹ * B : SL(2, ℝ)) = slN (uM B) * slExpH (wM B) * slK (φM B) := by
    intro B hB
    set M := A₀⁻¹ * B
    have hd_pos : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := hB
    have hpos : 0 < (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 :=
      sl2_bottom_row_pos M
    have hsq : Real.sqrt (1 + (-(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
          (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2) =
        Real.sqrt ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
          (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) / (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      have h1 : 1 + (-(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 / (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 =
          ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) /
            ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 := by
        field_simp [hd_pos.ne']; ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd_pos.le]
    rw [slExpH_eq_slA _ (inv_pos.mpr hpos)]
    symm
    refine sl2_iwasawa_eq M (φM B) ?_ ?_
    · dsimp only [φM]; rw [Real.cos_arctan, hsq, one_div, inv_div]
    · dsimp only [φM]; rw [Real.sin_arctan, hsq]; change -((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) /
        (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (Real.sqrt _ / (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = _
      field_simp [hd_pos.ne']
  -- Continuity of the integrand `Φ(B, s)` at `(A₀, s)` for every `s ∈ [0, 1]`, with `Φ(A₀, s) = 0`.
  let Φ : SL(2, ℝ) × ℝ → ℝ := fun p =>
    let seg := iwasawaSegment A₀ (uM p.1) (wM p.1) (φM p.1)
    Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3,
      seg.vel p.2 i * g.tensor (projX (toG ⟨seg.path p.2, seg.det_one p.2⟩)) i j * seg.vel p.2 j)
  have huM0 : uM A₀ = 0 := by simp only [uM, hA0_id]; simp
  have hwM0 : wM A₀ = 0 := by simp only [wM, hA0_id]; simp
  have hφM0 : φM A₀ = 0 := by simp only [φM, hA0_id]; simp
  have hΦ0 : ∀ s : ℝ, Φ (A₀, s) = 0 := by
    intro s
    dsimp [Φ]
    rw [huM0, hwM0, hφM0, iwasawaSegment_vel_eq]
    simp [Fin.sum_univ_three]
  have huM_cont : ContinuousAt uM A₀ := by
    refine ContinuousAt.div ?_ ?_ (by simp : ((A₀⁻¹ * A₀ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((A₀⁻¹ * A₀ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 ≠ 0)
    · exact ((hcont_M 0 0).continuousAt.mul (hcont_M 1 0).continuousAt).add
        ((hcont_M 0 1).continuousAt.mul (hcont_M 1 1).continuousAt)
    · exact ((hcont_M 1 0).continuousAt.pow 2).add ((hcont_M 1 1).continuousAt.pow 2)
  have hwM_cont : ContinuousAt wM A₀ := by
    refine (ContinuousAt.log ?_ ?_).div_const 2
    · exact ContinuousAt.inv₀ (((hcont_M 1 0).continuousAt.pow 2).add ((hcont_M 1 1).continuousAt.pow 2))
        (by simp)
    · simp
  have hφM_cont : ContinuousAt φM A₀ :=
    Real.continuous_arctan.continuousAt.comp
      ((hcont_M 1 0).continuousAt.neg.div (hcont_M 1 1).continuousAt (by simp))
  have hΦ_cont : ∀ s : ℝ, ContinuousAt Φ (A₀, s) := by
    intro s
    -- Rewrite `seg.vel` via `iwasawaSegment_vel_eq` and `seg.path` explicitly in `(uM, wM, φM, s)`.
    have hΦ_eq : Φ = fun p : SL(2, ℝ) × ℝ =>
        let u := uM p.1; let w := wM p.1; let φ := φM p.1; let t := p.2
        let Emat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
        let Hmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
        let Kmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
        let Hinv : Matrix (Fin 2) (Fin 2) ℝ := slExpH (-(t * w))
        let Kinv : Matrix (Fin 2) (Fin 2) ℝ := slK (-(t * φ))
        let H : Matrix (Fin 2) (Fin 2) ℝ := slExpH (t * w)
        let K : Matrix (Fin 2) (Fin 2) ℝ := slK (t * φ)
        let V := (Kinv * Hinv) * (u • Emat) * (H * K) + Kinv * (w • Hmat) * K + φ • Kmat
        let v : Fin 3 → ℝ := ![V 0 1, V 1 0, V 0 0]
        let P : SL(2, ℝ) := A₀ * (slN (t * u) * (slExpH (t * w) * slK (t * φ)))
        Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, v i * g.tensor (projX (toG P)) i j * v j) := by
      funext ⟨B, t⟩
      dsimp only [Φ]
      rw [iwasawaSegment_vel_eq]
      have hHinv : ((slExpH (t * wM B) : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = slExpH (-(t * wM B)) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [slExpH, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
      have hKinv : ((slK (t * φM B) : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = slK (-(t * φM B)) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
        · linarith [Real.cos_sq_add_sin_sq (t * φM B)]
        · ring
        · ring
        · linarith [Real.cos_sq_add_sin_sq (t * φM B)]
      rw [hHinv, hKinv]
      rfl
    rw [hΦ_eq]
    have hca_u : ContinuousAt (fun p : SL(2, ℝ) × ℝ => uM p.1) (A₀, s) :=
      ContinuousAt.comp (f := Prod.fst) (g := uM) huM_cont continuousAt_fst
    have hca_w : ContinuousAt (fun p : SL(2, ℝ) × ℝ => wM p.1) (A₀, s) :=
      ContinuousAt.comp (f := Prod.fst) (g := wM) hwM_cont continuousAt_fst
    have hca_φ : ContinuousAt (fun p : SL(2, ℝ) × ℝ => φM p.1) (A₀, s) :=
      ContinuousAt.comp (f := Prod.fst) (g := φM) hφM_cont continuousAt_fst
    have hca_t : ContinuousAt (fun p : SL(2, ℝ) × ℝ => p.2) (A₀, s) := continuousAt_snd
    have hca_mat : ∀ (f00 f01 f10 f11 : SL(2, ℝ) × ℝ → ℝ),
        ContinuousAt f00 (A₀, s) → ContinuousAt f01 (A₀, s) →
        ContinuousAt f10 (A₀, s) → ContinuousAt f11 (A₀, s) →
        ContinuousAt (fun p => (!![f00 p, f01 p; f10 p, f11 p] : Matrix (Fin 2) (Fin 2) ℝ)) (A₀, s) := by
      intro f00 f01 f10 f11 h00 h01 h10 h11
      exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
        fin_cases i <;> fin_cases j <;> simpa
    have hca_slN : ContinuousAt (fun p : SL(2, ℝ) × ℝ => slN (p.2 * uM p.1)) (A₀, s) :=
      tendsto_subtype_rng.mpr (hca_mat _ _ _ _ continuousAt_const (hca_t.mul hca_u)
        continuousAt_const continuousAt_const)
    have hca_slH : ContinuousAt (fun p : SL(2, ℝ) × ℝ => slExpH (p.2 * wM p.1)) (A₀, s) :=
      tendsto_subtype_rng.mpr (hca_mat _ _ _ _
        (Real.continuous_exp.continuousAt.comp (hca_t.mul hca_w))
        continuousAt_const continuousAt_const
        (Real.continuous_exp.continuousAt.comp (hca_t.mul hca_w).neg))
    have hca_slK : ContinuousAt (fun p : SL(2, ℝ) × ℝ => slK (p.2 * φM p.1)) (A₀, s) :=
      tendsto_subtype_rng.mpr (hca_mat _ _ _ _
        (Real.continuous_cos.continuousAt.comp (hca_t.mul hca_φ))
        (Real.continuous_sin.continuousAt.comp (hca_t.mul hca_φ))
        (Real.continuous_sin.continuousAt.comp (hca_t.mul hca_φ)).neg
        (Real.continuous_cos.continuousAt.comp (hca_t.mul hca_φ)))
    have hca_Hinv : ContinuousAt (fun p : SL(2, ℝ) × ℝ => (slExpH (-(p.2 * wM p.1)) : Matrix (Fin 2) (Fin 2) ℝ)) (A₀, s) :=
      hca_mat _ _ _ _
        (Real.continuous_exp.continuousAt.comp (hca_t.mul hca_w).neg)
        continuousAt_const continuousAt_const
        (Real.continuous_exp.continuousAt.comp (hca_t.mul hca_w).neg.neg)
    have hca_Kinv : ContinuousAt (fun p : SL(2, ℝ) × ℝ => (slK (-(p.2 * φM p.1)) : Matrix (Fin 2) (Fin 2) ℝ)) (A₀, s) :=
      hca_mat _ _ _ _
        (Real.continuous_cos.continuousAt.comp (hca_t.mul hca_φ).neg)
        (Real.continuous_sin.continuousAt.comp (hca_t.mul hca_φ).neg)
        (Real.continuous_sin.continuousAt.comp (hca_t.mul hca_φ).neg).neg
        (Real.continuous_cos.continuousAt.comp (hca_t.mul hca_φ).neg)
    have hca_P : ContinuousAt (fun p : SL(2, ℝ) × ℝ =>
        A₀ * (slN (p.2 * uM p.1) * (slExpH (p.2 * wM p.1) * slK (p.2 * φM p.1)))) (A₀, s) :=
      continuousAt_const.mul (hca_slN.mul (hca_slH.mul hca_slK))
    have hca_V : ContinuousAt (fun p : SL(2, ℝ) × ℝ =>
        ((slK (-(p.2 * φM p.1)) : Matrix (Fin 2) (Fin 2) ℝ) * (slExpH (-(p.2 * wM p.1)) : Matrix (Fin 2) (Fin 2) ℝ)) *
            (uM p.1 • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((slExpH (p.2 * wM p.1) : Matrix (Fin 2) (Fin 2) ℝ) * (slK (p.2 * φM p.1) : Matrix (Fin 2) (Fin 2) ℝ)) +
          (slK (-(p.2 * φM p.1)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (wM p.1 • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)) *
            (slK (p.2 * φM p.1) : Matrix (Fin 2) (Fin 2) ℝ) +
          φM p.1 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) (A₀, s) := by
      have hH_m := continuous_subtype_val.continuousAt.comp hca_slH
      have hK_m := continuous_subtype_val.continuousAt.comp hca_slK
      exact (((hca_Kinv.mul hca_Hinv).mul (hca_u.smul continuousAt_const)).mul (hH_m.mul hK_m)).add
        ((hca_Kinv.mul (hca_w.smul continuousAt_const)).mul hK_m) |>.add
        (hca_φ.smul continuousAt_const)
    have hca_v : ∀ i : Fin 3, ContinuousAt (fun p : SL(2, ℝ) × ℝ =>
        let V := ((slK (-(p.2 * φM p.1)) : Matrix (Fin 2) (Fin 2) ℝ) * (slExpH (-(p.2 * wM p.1)) : Matrix (Fin 2) (Fin 2) ℝ)) *
            (uM p.1 • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((slExpH (p.2 * wM p.1) : Matrix (Fin 2) (Fin 2) ℝ) * (slK (p.2 * φM p.1) : Matrix (Fin 2) (Fin 2) ℝ)) +
          (slK (-(p.2 * φM p.1)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (wM p.1 • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)) *
            (slK (p.2 * φM p.1) : Matrix (Fin 2) (Fin 2) ℝ) +
          φM p.1 • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        (![V 0 1, V 1 0, V 0 0] : Fin 3 → ℝ) i) (A₀, s) := by
      intro i
      fin_cases i
      · exact ((continuous_apply 1).comp (continuous_apply 0)).continuousAt.comp hca_V
      · exact ((continuous_apply 0).comp (continuous_apply 1)).continuousAt.comp hca_V
      · exact ((continuous_apply 0).comp (continuous_apply 0)).continuousAt.comp hca_V
    refine Real.continuous_sqrt.continuousAt.comp ?_
    change Filter.Tendsto _ (nhds (A₀, s)) (nhds _)
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hca_v i).mul ((continuous_tensor_sl2 g i j).continuousAt.comp hca_P)).mul (hca_v j)
  -- Tube lemma over compact `[0, 1]` gives a neighborhood `V` of `A₀` where `Φ(B, s) < ε / 2` for all `s ∈ [0, 1]`.
  have htube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ W ∈ nhds A₀, ∃ T ∈ nhds s,
      ∀ B ∈ W, ∀ t ∈ T, Φ (B, t) < ε / 2 := by
    intro s _
    have hnhds : Φ ⁻¹' Set.Iio (ε / 2) ∈ nhds (A₀, s) :=
      (hΦ_cont s).preimage_mem_nhds (isOpen_Iio.mem_nhds (show Φ (A₀, s) < ε / 2 by rw [hΦ0 s]; linarith))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨W, hW, T, hT, hsub⟩ := hnhds
    exact ⟨W, hW, T, hT, fun B hB t hT' => hsub ⟨hB, hT'⟩⟩
  -- Use finite subcover of `[0, 1]`
  choose W hW T hT hWT using fun s : Set.Icc (0 : ℝ) 1 => htube s.1 s.2
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ s : Set.Icc (0 : ℝ) 1, interior (T s) := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.mpr (hT ⟨s, hs⟩)⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun s : Set.Icc (0 : ℝ) 1 => interior (T s))
    (fun _ => isOpen_interior) hcov
  let V : Set SL(2, ℝ) := U ∩ ⋂ s ∈ F, W s
  have hV_nhds : V ∈ nhds A₀ :=
    Filter.inter_mem (hU_open.mem_nhds hA₀_U)
      ((Filter.biInter_finset_mem F).mpr fun s _ => hW s)
  refine Filter.mem_of_superset hV_nhds fun B hB => ?_
  have hBU : B ∈ U := hB.1
  let seg := iwasawaSegment A₀ (uM B) (wM B) (φM B)
  have hseg0 : (⟨seg.path 0, seg.det_one 0⟩ : SL(2, ℝ)) = A₀ := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [seg, iwasawaSegment, slN, slExpH, slK, Matrix.mul_apply, Fin.sum_univ_two]
  have hseg1 : (⟨seg.path 1, seg.det_one 1⟩ : SL(2, ℝ)) = B := by
    have hmul : A₀ * (slN (uM B) * slExpH (wM B) * slK (φM B)) = B := by
      rw [← hSeg_eq B hBU, mul_inv_cancel_left]
    rw [← hmul]
    apply Subtype.ext
    change (A₀ : Matrix (Fin 2) (Fin 2) ℝ) *
        ((slN (1 * uM B) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((slExpH (1 * wM B) : Matrix (Fin 2) (Fin 2) ℝ) *
            (slK (1 * φM B) : Matrix (Fin 2) (Fin 2) ℝ))) =
      ((A₀ * (slN (uM B) * slExpH (wM B) * slK (φM B)) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    simp only [one_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  have hΦ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (B, t) ≤ ε / 2 := by
    intro t ht
    obtain ⟨s, hsF, hts⟩ := Set.mem_iUnion₂.mp (hF ht)
    have hBW : B ∈ W s := Set.mem_iInter₂.mp hB.2 s hsF
    exact (hWT s B hBW t (interior_subset hts)).le
  have hseg_len : seg.length g ≤ ε / 2 := by
    change ∫ t in (0 : ℝ)..1, Φ (B, t) ≤ ε / 2
    have hcont_t : Continuous (fun t : ℝ => Φ (B, t)) := by
      -- For fixed `B`, `Φ(B, t)` is a continuous function of `t` (same explicit `vel` formula).
      have h1 : (fun t : ℝ => Φ (B, t)) = fun t : ℝ =>
          let u := uM B; let w := wM B; let φ := φM B
          let Emat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
          let Hmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
          let Kmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
          let Hinv : Matrix (Fin 2) (Fin 2) ℝ := slExpH (-(t * w))
          let Kinv : Matrix (Fin 2) (Fin 2) ℝ := slK (-(t * φ))
          let H : Matrix (Fin 2) (Fin 2) ℝ := slExpH (t * w)
          let K : Matrix (Fin 2) (Fin 2) ℝ := slK (t * φ)
          let V := (Kinv * Hinv) * (u • Emat) * (H * K) + Kinv * (w • Hmat) * K + φ • Kmat
          let v : Fin 3 → ℝ := ![V 0 1, V 1 0, V 0 0]
          let P : SL(2, ℝ) := A₀ * (slN (t * u) * (slExpH (t * w) * slK (t * φ)))
          Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, v i * g.tensor (projX (toG P)) i j * v j) := by
        funext t; dsimp only [Φ]; rw [iwasawaSegment_vel_eq]
        have hHinv : ((slExpH (t * wM B) : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = slExpH (-(t * wM B)) := by
          refine Matrix.inv_eq_right_inv ?_
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [slExpH, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
        have hKinv : ((slK (t * φM B) : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = slK (-(t * φM B)) := by
          refine Matrix.inv_eq_right_inv ?_
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
          · linarith [Real.cos_sq_add_sin_sq (t * φM B)]
          · ring
          · ring
          · linarith [Real.cos_sq_add_sin_sq (t * φM B)]
        rw [hHinv, hKinv]; rfl
      rw [h1]
      have hcm : ∀ (f00 f01 f10 f11 : ℝ → ℝ),
          Continuous f00 → Continuous f01 → Continuous f10 → Continuous f11 →
          Continuous (fun t => (!![f00 t, f01 t; f10 t, f11 t] : Matrix (Fin 2) (Fin 2) ℝ)) := by
        intro f00 f01 f10 f11 h00 h01 h10 h11
        exact continuous_pi fun i => continuous_pi fun j => by
          fin_cases i <;> fin_cases j <;> simpa
      have hN : Continuous (fun t : ℝ => slN (t * uM B)) :=
        Continuous.subtype_mk (hcm _ _ _ _ continuous_const (continuous_id.mul continuous_const)
          continuous_const continuous_const) _
      have hH : Continuous (fun t : ℝ => slExpH (t * wM B)) :=
        Continuous.subtype_mk (hcm _ _ _ _ (Real.continuous_exp.comp (continuous_id.mul continuous_const))
          continuous_const continuous_const
          (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)) _
      have hK : Continuous (fun t : ℝ => slK (t * φM B)) :=
        Continuous.subtype_mk (hcm _ _ _ _ (Real.continuous_cos.comp (continuous_id.mul continuous_const))
          (Real.continuous_sin.comp (continuous_id.mul continuous_const))
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))) _
      have hHi : Continuous (fun t : ℝ => (slExpH (-(t * wM B)) : Matrix (Fin 2) (Fin 2) ℝ)) :=
        hcm _ _ _ _ (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
          continuous_const continuous_const
          (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg.neg)
      have hKi : Continuous (fun t : ℝ => (slK (-(t * φM B)) : Matrix (Fin 2) (Fin 2) ℝ)) :=
        hcm _ _ _ _ (Real.continuous_cos.comp (continuous_id.mul continuous_const).neg)
          (Real.continuous_sin.comp (continuous_id.mul continuous_const).neg)
          (Real.continuous_sin.comp (continuous_id.mul continuous_const).neg).neg
          (Real.continuous_cos.comp (continuous_id.mul continuous_const).neg)
      have hP : Continuous (fun t : ℝ => A₀ * (slN (t * uM B) * (slExpH (t * wM B) * slK (t * φM B)))) :=
        continuous_const.mul (hN.mul (hH.mul hK))
      have hV : Continuous (fun t : ℝ =>
          ((slK (-(t * φM B)) : Matrix (Fin 2) (Fin 2) ℝ) * (slExpH (-(t * wM B)) : Matrix (Fin 2) (Fin 2) ℝ)) *
              (uM B • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) *
              ((slExpH (t * wM B) : Matrix (Fin 2) (Fin 2) ℝ) * (slK (t * φM B) : Matrix (Fin 2) (Fin 2) ℝ)) +
            (slK (-(t * φM B)) : Matrix (Fin 2) (Fin 2) ℝ) *
              (wM B • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)) *
              (slK (t * φM B) : Matrix (Fin 2) (Fin 2) ℝ) +
            φM B • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) :=
        (((hKi.mul hHi).mul continuous_const).mul
          ((continuous_subtype_val.comp hH).mul (continuous_subtype_val.comp hK))).add
          ((hKi.mul continuous_const).mul (continuous_subtype_val.comp hK)) |>.add continuous_const
      have hv : ∀ i : Fin 3, Continuous (fun t : ℝ =>
          let V := ((slK (-(t * φM B)) : Matrix (Fin 2) (Fin 2) ℝ) * (slExpH (-(t * wM B)) : Matrix (Fin 2) (Fin 2) ℝ)) *
              (uM B • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) *
              ((slExpH (t * wM B) : Matrix (Fin 2) (Fin 2) ℝ) * (slK (t * φM B) : Matrix (Fin 2) (Fin 2) ℝ)) +
            (slK (-(t * φM B)) : Matrix (Fin 2) (Fin 2) ℝ) *
              (wM B • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)) *
              (slK (t * φM B) : Matrix (Fin 2) (Fin 2) ℝ) +
            φM B • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
          (![V 0 1, V 1 0, V 0 0] : Fin 3 → ℝ) i) := by
        intro i; fin_cases i
        · exact ((continuous_apply 1).comp (continuous_apply 0)).comp hV
        · exact ((continuous_apply 0).comp (continuous_apply 1)).comp hV
        · exact ((continuous_apply 0).comp (continuous_apply 0)).comp hV
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ =>
          ((hv i).mul ((continuous_tensor_sl2 g i j).comp hP)).mul (hv j))
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hcont_t.intervalIntegrable 0 1) intervalIntegrable_const hΦ_le
    simpa using hle
  let p₁ : PiecewiseC1Path x (projX (toG B)) :=
    .snoc p₀ seg (congr_arg (fun m => projX (toG m)) hseg0)
      (congr_arg (fun m => projX (toG m)) hseg1)
  have hbddB : BddBelow {L : ℝ | ∃ p : PiecewiseC1Path x (projX (toG B)), L = p.length g} :=
    ⟨0, fun L ⟨p, hL⟩ => hL ▸ path_length_nonneg g p⟩
  have hdist_le : geodesicDist g x (projX (toG B)) ≤ p₁.length g :=
    csInf_le hbddB ⟨p₁, rfl⟩
  change geodesicDist g x (projX (toG B)) < r
  have hp1 : p₁.length g = p₀.length g + seg.length g := by simp [p₁, PiecewiseC1Path.length]
  linarith

/-- Every geodesic ball `B(x, r)` is Borel measurable in `X = Γ \ G`. -/
lemma measurableSet_geodesicBall (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) :
    MeasurableSet (geodesicBall g x r) :=
  (isOpen_geodesicBall g x r).measurableSet

/-- Because `geodesicBall g x r` is measurable, `ballMulOp` reduces to `mulOpBounded`. -/
theorem ballMulOp_eq_mulOpBounded (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) :
    ballMulOp g x r =
      mulOpBounded
        (Set.indicator (geodesicBall g x r) (fun _ => (1 : ℂ)))
        ((measurable_const.indicator (measurableSet_geodesicBall g x r)).aestronglyMeasurable)
        1 zero_le_one
        (fun y => by by_cases hy : y ∈ geodesicBall g x r <;> simp [Set.indicator, hy]) := by
  unfold ballMulOp
  exact dite_eq_left ((measurable_const.indicator (measurableSet_geodesicBall g x r)).aestronglyMeasurable)

end EffectiveQUE.RealObjects

namespace EffectiveQUE.RealObjects.RealBalls

open scoped BigOperators ComplexInnerProductSpace ContDiff
open MeasureTheory

/-! ### 1. Self-Adjointness and Quadratic-Form Monotonicity of Real Multiplication Operators -/

/-- `mulOpBounded φ` is self-adjoint whenever `φ` is real-valued (`(φ x).im = 0`). -/
theorem mulOpBounded_isSelfAdjoint (φ : PhaseSpaceX → ℂ)
    (hmeas : AEStronglyMeasurable φ liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ x, ‖φ x‖ ≤ B)
    (hreal : ∀ x, (φ x).im = 0) :
    IsSelfAdjoint (mulOpBounded φ hmeas B hB hbdd) := by
  change ContinuousLinearMap.adjoint (mulOpBounded φ hmeas B hB hbdd) =
    mulOpBounded φ hmeas B hB hbdd
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd u),
    MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd v)] with x hu hv
  have hφ : star (φ x) = φ x := by
    rw [Complex.star_def]
    exact Complex.conj_eq_iff_im.mpr (hreal x)
  change inner ℂ ((mulOpBounded φ hmeas B hB hbdd u) x) (v x) =
    inner ℂ (u x) ((mulOpBounded φ hmeas B hB hbdd v) x)
  have hu' : (mulOpBounded φ hmeas B hB hbdd u) x = φ x * u x := hu
  have hv' : (mulOpBounded φ hmeas B hB hbdd v) x = φ x * v x := hv
  rw [hu', hv', RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_mul', hφ]
  ring

/-- Compression `P ∘ (T - c I) ∘ P` of a self-adjoint operator `T` by an orthogonal projection `P`
    with real scalar `c` is self-adjoint. -/
theorem proj_comp_sub_real_isSelfAdjoint {U : Submodule ℂ L2X} [CompleteSpace U]
    {T : L2X →L[ℂ] L2X} (hT : IsSelfAdjoint T) (c : ℂ) (hc : c.im = 0) :
    IsSelfAdjoint (U.starProjection.comp ((T - c • ContinuousLinearMap.id ℂ L2X).comp U.starProjection)) := by
  have hP : IsSelfAdjoint U.starProjection := by
    change ContinuousLinearMap.adjoint U.starProjection = U.starProjection
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    exact Submodule.inner_starProjection_left_eq_right U u v
  have hS : IsSelfAdjoint (T - c • ContinuousLinearMap.id ℂ L2X) := by
    change ContinuousLinearMap.adjoint (T - c • ContinuousLinearMap.id ℂ L2X) = _
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right]
    have h1 : ⟪T u, v⟫ = ⟪u, T v⟫ := by
      have hadj : ContinuousLinearMap.adjoint T = T := hT
      calc ⟪T u, v⟫ = ⟪u, ContinuousLinearMap.adjoint T v⟫ :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪u, T v⟫ := by rw [hadj]
    have hc' : (starRingEnd ℂ) c = c := Complex.conj_eq_iff_im.mpr hc
    rw [h1, hc']
  change ContinuousLinearMap.adjoint _ = _
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  have hP_inner : ∀ a b : L2X, ⟪U.starProjection a, b⟫ = ⟪a, U.starProjection b⟫ := fun a b => by
    have hadj : ContinuousLinearMap.adjoint U.starProjection = U.starProjection := hP
    calc ⟪U.starProjection a, b⟫ = ⟪a, ContinuousLinearMap.adjoint U.starProjection b⟫ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪a, U.starProjection b⟫ := by rw [hadj]
  have hS_inner : ∀ a b : L2X,
      ⟪(T - c • ContinuousLinearMap.id ℂ L2X) a, b⟫ =
        ⟪a, (T - c • ContinuousLinearMap.id ℂ L2X) b⟫ := fun a b => by
    have hadj : ContinuousLinearMap.adjoint (T - c • ContinuousLinearMap.id ℂ L2X) =
        T - c • ContinuousLinearMap.id ℂ L2X := hS
    calc ⟪(T - c • ContinuousLinearMap.id ℂ L2X) a, b⟫
        = ⟪a, ContinuousLinearMap.adjoint (T - c • ContinuousLinearMap.id ℂ L2X) b⟫ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪a, (T - c • ContinuousLinearMap.id ℂ L2X) b⟫ := by rw [hadj]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hP_inner, hS_inner, ← hP_inner]

/-- Pointwise real ordering `φ₁ ≤ φ₂` implies quadratic-form ordering
    `Re ⟪M_{φ₁} u, u⟫ ≤ Re ⟪M_{φ₂} u, u⟫` on `L²(X, m)`. -/
theorem mulOpBounded_quad_mono
    {φ₁ φ₂ : PhaseSpaceX → ℂ}
    (hm₁ : AEStronglyMeasurable φ₁ liouvilleMeasure)
    (hm₂ : AEStronglyMeasurable φ₂ liouvilleMeasure)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x, ‖φ₁ x‖ ≤ B₁) (hb₂ : ∀ x, ‖φ₂ x‖ ≤ B₂)
    (hr₁ : ∀ x, (φ₁ x).im = 0) (hr₂ : ∀ x, (φ₂ x).im = 0)
    (hle : ∀ x, (φ₁ x).re ≤ (φ₂ x).re) (u : L2X) :
    (⟪mulOpBounded φ₁ hm₁ B₁ hB₁ hb₁ u, u⟫).re ≤
      (⟪mulOpBounded φ₂ hm₂ B₂ hB₂ hb₂ u, u⟫).re := by
  have hint_re : ∀ (φ : PhaseSpaceX → ℂ) (hm : AEStronglyMeasurable φ liouvilleMeasure)
      (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) (hr : ∀ x, (φ x).im = 0),
      (⟪mulOpBounded φ hm B hB hb u, u⟫).re =
        ∫ x, (φ x).re * ‖u x‖ ^ 2 ∂liouvilleMeasure ∧
      Integrable (fun x => (φ x).re * ‖u x‖ ^ 2) liouvilleMeasure := by
    intro φ hm B hB hb hr
    have hintC : Integrable (fun x => inner ℂ ((mulOpBounded φ hm B hB hb u) x) (u x))
        liouvilleMeasure :=
      L2.integrable_inner (mulOpBounded φ hm B hB hb u) u
    have hae : (fun x => (inner ℂ ((mulOpBounded φ hm B hB hb u) x) (u x)).re) =ᵐ[liouvilleMeasure]
        (fun x => (φ x).re * ‖u x‖ ^ 2) := by
      filter_upwards [MemLp.coeFn_toLp (mul_memLp_of_bdd φ hm B hB hb u)] with x hx
      have hx' : (mulOpBounded φ hm B hB hb u) x = φ x * u x := hx
      have hφ : (starRingEnd ℂ) (φ x) = φ x := Complex.conj_eq_iff_im.mpr (hr x)
      rw [hx', RCLike.inner_apply, map_mul, hφ, mul_comm (u x), mul_assoc]
      have huu : (starRingEnd ℂ) (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [huu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hintR : Integrable (fun x => (φ x).re * ‖u x‖ ^ 2) liouvilleMeasure :=
      (Complex.reCLM.integrable_comp hintC).congr hae
    refine ⟨?_, hintR⟩
    rw [L2.inner_def]
    have hre_int : (∫ x, inner ℂ ((mulOpBounded φ hm B hB hb u) x) (u x) ∂liouvilleMeasure).re =
        ∫ x, (inner ℂ ((mulOpBounded φ hm B hB hb u) x) (u x)).re ∂liouvilleMeasure :=
      (Complex.reCLM.integral_comp_comm hintC).symm
    rw [hre_int]
    exact integral_congr_ae hae
  obtain ⟨h1, hi1⟩ := hint_re φ₁ hm₁ B₁ hB₁ hb₁ hr₁
  obtain ⟨h2, hi2⟩ := hint_re φ₂ hm₂ B₂ hB₂ hb₂ hr₂
  rw [h1, h2]
  exact integral_mono hi1 hi2 fun x => mul_le_mul_of_nonneg_right (hle x) (sq_nonneg _)

/-- `ballMulOp g x r` is self-adjoint on `L²(X, m)`. -/
theorem ballMulOp_isSelfAdjoint (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) :
    IsSelfAdjoint (ballMulOp g x r) := by
  rw [ballMulOp_eq_mulOpBounded]
  exact mulOpBounded_isSelfAdjoint _ _ 1 zero_le_one _ fun y => by
    by_cases hy : y ∈ geodesicBall g x r <;> simp [Set.indicator, hy]

/-- Quadratic-form monotonicity `M_F ≤ M_{1_B}` when `F` is real and `F ≤ 1_B`. -/
theorem mulOp_quad_le_ballMulOp {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ)
    (him : ∀ y, (F.toFun y).im = 0)
    (hle : ∀ y, (F.toFun y).re ≤ Set.indicator (geodesicBall g x r) (fun _ => (1 : ℝ)) y)
    (u : L2X) :
    (⟪mulOp F u, u⟫).re ≤ (⟪ballMulOp g x r u, u⟫).re := by
  rw [ballMulOp_eq_mulOpBounded]
  unfold mulOp
  exact mulOpBounded_quad_mono _ _ _ _ _ _ him
    (fun y => by by_cases hy : y ∈ geodesicBall g x r <;> simp [Set.indicator, hy])
    (fun y => by by_cases hy : y ∈ geodesicBall g x r <;> simpa [Set.indicator, hy] using hle y) u

/-- Quadratic-form monotonicity `M_{1_B} ≤ M_F` when `F` is real and `1_B ≤ F`. -/
theorem ballMulOp_quad_le_mulOp {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ)
    (him : ∀ y, (F.toFun y).im = 0)
    (hle : ∀ y, Set.indicator (geodesicBall g x r) (fun _ => (1 : ℝ)) y ≤ (F.toFun y).re)
    (u : L2X) :
    (⟪ballMulOp g x r u, u⟫).re ≤ (⟪mulOp F u, u⟫).re := by
  rw [ballMulOp_eq_mulOpBounded]
  unfold mulOp
  exact mulOpBounded_quad_mono _ _ _ _ _ _
    (fun y => by by_cases hy : y ∈ geodesicBall g x r <;> simp [Set.indicator, hy])
    him
    (fun y => by by_cases hy : y ∈ geodesicBall g x r <;> simpa [Set.indicator, hy] using hle y) u

/-! ### 2. Smooth 1D Radial Transition Profile and Uniform `C^32` Derivative Bounds -/

/-- Decreasing smooth cutoff `ψ(u) = 1 - Real.smoothTransition u`: equals `1` on `u ≤ 0`,
    lies in `[0, 1]` everywhere, and equals `0` on `u ≥ 1`. -/
noncomputable def radialStep (u : ℝ) : ℝ :=
  1 - Real.smoothTransition u

lemma radialStep_contDiff : ContDiff ℝ ∞ radialStep :=
  contDiff_const.sub Real.smoothTransition.contDiff

lemma radialStep_eq_one {u : ℝ} (hu : u ≤ 0) : radialStep u = 1 := by
  simp [radialStep, Real.smoothTransition.zero_of_nonpos hu]

lemma radialStep_eq_zero {u : ℝ} (hu : 1 ≤ u) : radialStep u = 0 := by
  simp [radialStep, Real.smoothTransition.one_of_one_le hu]

lemma radialStep_nonneg (u : ℝ) : 0 ≤ radialStep u := by
  unfold radialStep; linarith [Real.smoothTransition.le_one u]

lemma radialStep_le_one (u : ℝ) : radialStep u ≤ 1 := by
  unfold radialStep; linarith [Real.smoothTransition.nonneg u]

/-- Every `j`-th derivative of `radialStep` (`j ≥ 1`) vanishes outside `[0, 1]`, hence is
    globally bounded on `ℝ`. -/
lemma exists_radialStep_deriv_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ 32, ∀ u : ℝ, |iteratedDeriv j radialStep u| ≤ M := by
  have hbdd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv j radialStep u| ≤ C := by
    intro j
    have hcont : Continuous (fun u => |iteratedDeriv j radialStep u|) :=
      (radialStep_contDiff.continuous_iteratedDeriv j (by simp)).abs
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 1 C, by positivity, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hC u hu) (le_max_right _ _)
    · by_cases hj : j = 0
      · subst hj
        rw [iteratedDeriv_zero]
        have h0 := radialStep_nonneg u
        have h1 := radialStep_le_one u
        rw [abs_of_nonneg h0]
        exact le_trans h1 (le_max_left _ _)
      · have hconst_zero : ∀ (c : ℝ) (n : ℕ) (x : ℝ), iteratedDeriv (n + 1) (fun _ : ℝ => c) x = 0 := by
          intro c n
          induction n with
          | zero => intro x; simp [iteratedDeriv_one, deriv_const]
          | succ m ih =>
            intro x
            rw [iteratedDeriv_succ]
            have hfn : iteratedDeriv (m + 1) (fun _ : ℝ => c) = fun _ => 0 := funext ih
            rw [hfn, deriv_const]
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hzero : iteratedDeriv (n + 1) radialStep u = 0 := by
          rcases not_and_or.mp hu with hlt | hgt
          · push Not at hlt
            have hev : radialStep =ᶠ[nhds u] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => radialStep_eq_one hy.le
            rw [hev.iteratedDeriv_eq (n + 1), hconst_zero]
          · push Not at hgt
            have hev : radialStep =ᶠ[nhds u] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => radialStep_eq_zero hy.le
            rw [hev.iteratedDeriv_eq (n + 1), hconst_zero]
        rw [hzero, abs_zero]
        positivity
  choose f hf_nn hf using hbdd
  refine ⟨1 + ∑ j ∈ Finset.range 33, f j, ?_, fun j hj u => ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range 33, f j := Finset.sum_nonneg fun i _ => hf_nn i
    linarith
  · have hmem : j ∈ Finset.range 33 := Finset.mem_range.mpr (by omega)
    have hle : f j ≤ ∑ i ∈ Finset.range 33, f i :=
      Finset.single_le_sum (fun i _ => hf_nn i) hmem
    linarith [hf j u]

/-- Chain-rule scaling of `iteratedDeriv` under an affine rescaling `t ↦ f ((t - a) / s)`. -/
lemma iteratedDeriv_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a s : ℝ) (j : ℕ) :
    ∀ t : ℝ, iteratedDeriv j (fun τ => f ((τ - a) / s)) t =
      (s⁻¹) ^ j * iteratedDeriv j f ((t - a) / s) := by
  induction j with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun τ => f ((τ - a) / s)) =
        fun τ => (s⁻¹) ^ k * iteratedDeriv k f ((τ - a) / s) := funext ih
    rw [hfun]
    have hfk : ContDiff ℝ (k + 1 : ℕ) f :=
      hf.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have hg_diff : DifferentiableAt ℝ (iteratedDeriv k f) ((t - a) / s) :=
      (hfk.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)) _
    have haff : HasDerivAt (fun τ : ℝ => (τ - a) / s) (s⁻¹) t := by
      have h1 : HasDerivAt (fun τ : ℝ => τ - a) 1 t := (hasDerivAt_id t).sub_const a
      simpa [div_eq_mul_inv, one_mul] using h1.div_const s
    have hcomp : HasDerivAt ((iteratedDeriv k f) ∘ fun τ : ℝ => (τ - a) / s)
        (deriv (iteratedDeriv k f) ((t - a) / s) * s⁻¹) t :=
      HasDerivAt.comp t hg_diff.hasDerivAt haff
    change deriv (fun τ : ℝ => (s⁻¹) ^ k * ((iteratedDeriv k f ∘ fun u : ℝ => (u - a) / s) τ)) t = _
    rw [(hcomp.const_mul ((s⁻¹) ^ k)).deriv]
    ring

/-- Smoothness and uniform `C^32` Fréchet derivative bounds for the radial shell cutoff
    `ψ(u) = radialStep ((‖u‖ - a) / s)` on `ℝ³` (`0 < s ≤ 1`, `s ≤ a`), proved via homogeneity
    of the Euclidean norm on `ℝ³ \ {0}` and `norm_iteratedFDeriv_comp_le'`. -/
private lemma radial_comp_norm_bounds :
    ∃ C_rad : ℝ, 0 < C_rad ∧
      ∀ (a s : ℝ), 0 < s → s ≤ 1 → s ≤ a →
        let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => radialStep ((‖u‖ - a) / s)
        ContDiff ℝ ∞ ψ ∧
        ∀ j ≤ 32, ∀ u : EuclideanSpace ℝ (Fin 3), ‖iteratedFDeriv ℝ j ψ u‖ ≤ C_rad * s ^ (-32 : ℤ) := by
  obtain ⟨M, hM_ge, hM⟩ := exists_radialStep_deriv_bound
  let N : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => ‖v‖
  have hN_smooth_on : ContDiffOn ℝ ∞ N {v : EuclideanSpace ℝ (Fin 3) | v ≠ 0} := by
    intro v hv
    have hinner : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => @inner ℝ _ _ w w) v :=
      contDiffAt_id.inner ℝ contDiffAt_id
    have hpos : @inner ℝ _ _ v v ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hsqrt : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => Real.sqrt (@inner ℝ _ _ w w)) v :=
      ContDiffAt.comp (g := Real.sqrt) (f := fun w : EuclideanSpace ℝ (Fin 3) => @inner ℝ _ _ w w)
        v (Real.contDiffAt_sqrt hpos) hinner
    have heq : N = fun w : EuclideanSpace ℝ (Fin 3) => Real.sqrt (@inner ℝ _ _ w w) :=
      funext fun w => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
    rw [heq]
    exact hsqrt.contDiffWithinAt
  have hN_smooth_at : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → ContDiffAt ℝ ∞ N v := fun v hv =>
    hN_smooth_on.contDiffAt (isOpen_ne.mem_nhds hv)
  have hKN_exists : ∃ K_N : ℝ, 1 ≤ K_N ∧ ∀ m ≤ 32, ∀ e : EuclideanSpace ℝ (Fin 3),
      ‖e‖ = 1 → ‖iteratedFDeriv ℝ m N e‖ ≤ K_N := by
    have hm_bdd : ∀ m : ℕ, ∃ Km : ℝ, 1 ≤ Km ∧ ∀ e : EuclideanSpace ℝ (Fin 3),
        ‖e‖ = 1 → ‖iteratedFDeriv ℝ m N e‖ ≤ Km := fun m => by
      have hcont : ContinuousOn (fun e : EuclideanSpace ℝ (Fin 3) => ‖iteratedFDeriv ℝ m N e‖)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
        have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ {v | v ≠ 0} := by
          intro e he h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at he; norm_num at he
        have hcont_open : ContinuousOn (fun e : EuclideanSpace ℝ (Fin 3) => iteratedFDeriv ℝ m N e)
            {v : EuclideanSpace ℝ (Fin 3) | v ≠ 0} :=
          (hN_smooth_on.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) isOpen_ne.uniqueDiffOn).congr
            fun v hv => (iteratedFDerivWithin_of_isOpen m isOpen_ne hv).symm
        exact (hcont_open.mono hsub).norm
      obtain ⟨K, hK⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_bound_of_continuousOn hcont
      refine ⟨max 1 K, le_max_left _ _, fun e he => ?_⟩
      have hmem : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rwa [Metric.mem_sphere, dist_zero_right]
      have hb := hK e hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_right _ _)
    choose Km hKm1 hKm_le using hm_bdd
    let K_N : ℝ := (Finset.range 33).sup' (by simp) Km
    have hKN1 : 1 ≤ K_N := (hKm1 0).trans (Finset.le_sup' Km (by simp : 0 ∈ Finset.range 33))
    refine ⟨K_N, hKN1, fun m hm e he => (hKm_le m e he).trans ?_⟩
    exact Finset.le_sup' Km (Finset.mem_range.mpr (by omega))
  obtain ⟨K_N, hKN1, hKN_le⟩ := hKN_exists
  have hN_scale : ∀ (m : ℕ) (u : EuclideanSpace ℝ (Fin 3)), u ≠ 0 →
      ‖iteratedFDeriv ℝ m N u‖ = ‖u‖ * (‖u‖⁻¹) ^ m * ‖iteratedFDeriv ℝ m N (‖u‖⁻¹ • u)‖ := by
    intro m u hu
    set ρ : ℝ := ‖u‖
    have hρ : 0 < ρ := norm_pos_iff.mpr hu
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ρ⁻¹ • ContinuousLinearMap.id ℝ _
    let Linv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ρ • ContinuousLinearMap.id ℝ _
    let Leq : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.equivOfInverse L Linv
        (fun v => by
          change ρ • (ρ⁻¹ • v) = v
          rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul])
        (fun v => by
          change ρ⁻¹ • (ρ • v) = v
          rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul])
    have hLeq_apply : ∀ v, Leq v = ρ⁻¹ • v := fun _ => rfl
    have hN_eq : N = fun v => ρ * N (Leq v) := funext fun v => by
      dsimp only [N]
      rw [hLeq_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      field_simp [hρ.ne']
    have hLu_ne : Leq u ≠ 0 := by
      rw [hLeq_apply]
      exact smul_ne_zero (inv_ne_zero hρ.ne') hu
    have hcomp_R : iteratedFDeriv ℝ m (fun v => N (Leq v)) u =
        (iteratedFDeriv ℝ m N (Leq u)).compContinuousLinearMap (fun _ => (Leq : EuclideanSpace ℝ (Fin 3) →L[ℝ] _)) := by
      have h1 := Leq.iteratedFDerivWithin_comp_right N isOpen_ne.uniqueDiffOn (show Leq u ∈ {v | v ≠ 0} from hLu_ne) m
      have hopen_pre : IsOpen (Leq ⁻¹' {v : EuclideanSpace ℝ (Fin 3) | v ≠ 0}) :=
        isOpen_ne.preimage Leq.continuous
      rw [iteratedFDerivWithin_of_isOpen m hopen_pre (show u ∈ Leq ⁻¹' {v | v ≠ 0} from hLu_ne),
        iteratedFDerivWithin_of_isOpen m isOpen_ne (show Leq u ∈ {v | v ≠ 0} from hLu_ne)] at h1
      exact h1
    have hsmul_L : iteratedFDeriv ℝ m (fun v => ρ * N (Leq v)) u =
        ρ • iteratedFDeriv ℝ m (fun v => N (Leq v)) u := by
      have h1 : ContDiffAt ℝ m (fun v => N (Leq v)) u :=
        ((hN_smooth_at (Leq u) hLu_ne).comp u Leq.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
      simpa [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := ρ) h1
    have hcomp_val : (iteratedFDeriv ℝ m N (Leq u)).compContinuousLinearMap
        (fun _ => (Leq : EuclideanSpace ℝ (Fin 3) →L[ℝ] _)) =
        ((ρ⁻¹) ^ m) • iteratedFDeriv ℝ m N (Leq u) := by
      ext v
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, hLeq_apply,
        ContinuousMultilinearMap.map_smul_univ,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hLu : Leq u = ρ⁻¹ • u := rfl
    conv_lhs => rw [hN_eq]
    rw [hsmul_L, hcomp_R, hcomp_val, hLu, norm_smul, norm_smul,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg (by positivity)]
    ring
  let C_rad : ℝ := max 1 ((Nat.factorial 32 : ℝ) * M * K_N ^ 32)
  have hC_rad : 0 < C_rad := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C_rad, hC_rad, fun a s hs_pos hs_le1 hs_le_a => ?_⟩
  intro ψ
  have ha_pos : 0 < a := lt_of_lt_of_le hs_pos hs_le_a
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u = 0
    · subst hu
      have hev : ψ =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 3))] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) ha_pos] with v hv
        have hlt : ‖v‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hv
        exact radialStep_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le)
      exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq hev
    · have hg_at : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => (N v - a) / s) u :=
        ((hN_smooth_at u hu).sub contDiffAt_const).div_const s
      exact radialStep_contDiff.contDiffAt.comp u hg_at
  refine ⟨hψ_smooth, fun j hj u => ?_⟩
  have hs_inv_ge : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs_le1
  have hpow32 : (1 : ℝ) ≤ s ^ (-32 : ℤ) := by
    rw [show (-32 : ℤ) = -(32 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
    exact one_le_pow₀ hs_inv_ge
  by_cases hlt : ‖u‖ < a
  · have hev : ψ =ᶠ[nhds u] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ < a} :=
        isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hlt] with v hv
      exact radialStep_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le)
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).eq_of_nhds]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg zero_le_one]
      have h1 : 1 ≤ C_rad := le_max_left _ _
      nlinarith
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity
  · push Not at hlt
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; linarith
    let g_fn : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => (N v - a) / s
    have hg_bd : ∀ i ∈ Finset.Icc 1 j, ‖iteratedFDeriv ℝ i g_fn u‖ ≤ (K_N * s⁻¹) ^ i := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi32 : i ≤ 32 := (Finset.mem_Icc.mp hi).2.trans hj
      have hg_deriv : iteratedFDeriv ℝ i g_fn u = s⁻¹ • iteratedFDeriv ℝ i N u := by
        have hfn : g_fn = fun v => s⁻¹ * N v - a / s := funext fun v => by dsimp [g_fn]; ring
        rw [hfn]
        have hsub : iteratedFDeriv ℝ i (fun v => s⁻¹ * N v - a / s) u =
            iteratedFDeriv ℝ i (fun v => s⁻¹ * N v) u - iteratedFDeriv ℝ i (fun _ => a / s) u :=
          iteratedFDeriv_sub_apply
            (((hN_smooth_at u hu_ne).const_smul s⁻¹).of_le (by exact_mod_cast le_top))
            contDiffAt_const
        rw [hsub, iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, sub_zero]
        simpa [smul_eq_mul] using
          iteratedFDeriv_const_smul_apply' (a := s⁻¹) ((hN_smooth_at u hu_ne).of_le (by exact_mod_cast le_top))
      rw [hg_deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hN_scale i u hu_ne]
      have he_norm : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
      have hKN_u : ‖iteratedFDeriv ℝ i N (‖u‖⁻¹ • u)‖ ≤ K_N := hKN_le i hi32 _ he_norm
      have hu_inv : ‖u‖⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos (hs_le_a.trans hlt)
      have hu_pow : ‖u‖ * (‖u‖⁻¹) ^ i = (‖u‖⁻¹) ^ (i - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne), one_mul]
        rfl
      have hs_pow : s⁻¹ * (‖u‖⁻¹) ^ (i - 1) ≤ (s⁻¹) ^ i := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [pow_succ', show k.succ - 1 = k from rfl]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg u)) hu_inv k)
          (inv_nonneg.mpr hs_pos.le)
      have hKN_pow : K_N ≤ K_N ^ i := by
        have h1 : K_N ^ 1 ≤ K_N ^ i := pow_le_pow_right₀ hKN1 hi1
        simpa using h1
      calc s⁻¹ * (‖u‖ * (‖u‖⁻¹) ^ i * ‖iteratedFDeriv ℝ i N (‖u‖⁻¹ • u)‖)
          = (s⁻¹ * (‖u‖⁻¹) ^ (i - 1)) * ‖iteratedFDeriv ℝ i N (‖u‖⁻¹ • u)‖ := by rw [hu_pow]; ring
        _ ≤ (s⁻¹) ^ i * K_N := mul_le_mul hs_pow hKN_u (norm_nonneg _) (by positivity)
        _ ≤ (s⁻¹) ^ i * K_N ^ i := mul_le_mul_of_nonneg_left hKN_pow (by positivity)
        _ = (K_N * s⁻¹) ^ i := by rw [mul_pow, mul_comm]
    have hf_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i radialStep (g_fn u)‖ ≤ M := fun i hi => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hM i (hi.trans hj) (g_fn u)
    have hcomp := norm_iteratedFDerivWithin_comp_le
      radialStep_contDiff.contDiffOn
      ((hN_smooth_on.sub contDiffOn_const).div_const s)
      (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
      uniqueDiffOn_univ isOpen_ne.uniqueDiffOn
      (Set.mapsTo_univ g_fn _) hu_ne
      (fun i hi => by
        rw [iteratedFDerivWithin_univ]
        exact hf_bd i hi)
      (fun i hi1 hij => by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ne hu_ne]
        exact hg_bd i (Finset.mem_Icc.mpr ⟨hi1, hij⟩))
    rw [iteratedFDerivWithin_of_isOpen j isOpen_ne hu_ne] at hcomp
    have hfac_le : (Nat.factorial j : ℝ) ≤ (Nat.factorial 32 : ℝ) := by
      exact_mod_cast Nat.factorial_le hj
    have hKN_le32 : K_N ^ j ≤ K_N ^ 32 := pow_le_pow_right₀ hKN1 hj
    have hs_le32 : (s⁻¹) ^ j ≤ s ^ (-32 : ℤ) := by
      rw [show (-32 : ℤ) = -(32 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_right₀ hs_inv_ge hj
    have hM_nn : 0 ≤ M := by linarith
    have hKN_nn : 0 ≤ K_N := by linarith
    calc ‖iteratedFDeriv ℝ j ψ u‖
        ≤ (Nat.factorial j : ℝ) * M * (K_N * s⁻¹) ^ j := hcomp
      _ = ((Nat.factorial j : ℝ) * M * K_N ^ j) * (s⁻¹) ^ j := by rw [mul_pow]; ring
      _ ≤ ((Nat.factorial 32 : ℝ) * M * K_N ^ 32) * s ^ (-32 : ℤ) := by gcongr
      _ ≤ C_rad * s ^ (-32 : ℤ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Section 8.2 radial cutoff construction (eq. (8.4)):**
    From classical Riemannian normal coordinates (`inp.normal_coords`), for every compact `K₀ ⊂ X`
    and smooth Riemannian metric `g`, construct explicit smooth radial cutoffs `0 ≤ F_- ≤ 1_{B(x,r)}
    ≤ F_+ ≤ 1` in `SmoothCompactObs K₀'` satisfying both the volume-gap bound
    `m(F_+ - F_-) ≤ C_cut ε r³` and the derivative bound `‖F_±‖_{C^32(K₀')} ≤ C_cut (ε r)^{-32}`. -/
theorem radial_cutoffs_from_normal_coords
    (inp : PublishedAutomorphicInputs)
    (g : RiemannianMetricX) (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ (K₀' : Set PhaseSpaceX) (_ : IsCompact K₀') (r₀ c_vol C_cut : ℝ),
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < c_vol ∧ 0 < C_cut ∧
      (∀ x ∈ K₀, ∀ r, 0 < r → r ≤ r₀ → c_vol * r ^ 3 ≤ ballMeasure g x r) ∧
      (∀ x ∈ K₀, ∀ r ε, 0 < r → r ≤ r₀ → 0 < ε → ε ≤ 1 / 4 →
        ∃ (F_minus F_plus : SmoothCompactObs K₀'),
          (∀ y, (F_minus.toFun y).im = 0 ∧ (F_plus.toFun y).im = 0) ∧
          (∀ y, 0 ≤ (F_minus.toFun y).re ∧
            (F_minus.toFun y).re ≤ Set.indicator (geodesicBall g x r) (fun _ => (1 : ℝ)) y ∧
            Set.indicator (geodesicBall g x r) (fun _ => (1 : ℝ)) y ≤ (F_plus.toFun y).re ∧
            (F_plus.toFun y).re ≤ 1) ∧
          (mF F_minus).im = 0 ∧ (mF F_plus).im = 0 ∧
          (mF F_minus).re ≤ ballMeasure g x r ∧ ballMeasure g x r ≤ (mF F_plus).re ∧
          (mF F_plus).re - (mF F_minus).re ≤ C_cut * ε * r ^ 3 ∧
          normC K₀' 32 F_minus ≤ C_cut * (ε * r) ^ (-32 : ℤ) ∧
          normC K₀' 32 F_plus ≤ C_cut * (ε * r) ^ (-32 : ℤ)) := by
  obtain ⟨K₀', hK₀', r₀, c_dens, C_dens, C_chart, hr₀_pos, hr₀_le, hc_dens, hC_dens, hC_chart,
    hcharts⟩ := inp.normal_coords g K₀ hK₀
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ := radial_comp_norm_bounds
  let C_cut : ℝ := max (8 * C_dens) (C_chart * C_rad)
  have hC_cut : 0 < C_cut := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K₀', hK₀', r₀, c_dens, C_cut, hr₀_pos, hr₀_le, hc_dens, hC_cut, ?_, ?_⟩
  · intro x hx r hr_pos hr_le
    obtain ⟨_, _, _, hvol, _, _⟩ := hcharts x hx
    exact (hvol r hr_pos (by linarith)).1
  · intro x hx r ε hr_pos hr_le hε_pos hε_le
    obtain ⟨_, chart, hchart_dist, hvol, hshell, hpull⟩ := hcharts x hx
    let s : ℝ := ε * r
    have hs_pos : 0 < s := mul_pos hε_pos hr_pos
    have hs_le_one : s ≤ 1 := by dsimp [s]; nlinarith
    let χ_m : ℝ → ℝ := fun t => radialStep ((t - (1 - ε) * r) / s)
    let χ_p : ℝ → ℝ := fun t => radialStep ((t - r) / s)
    let ψ_m : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => radialStep ((‖u‖ - (1 - ε) * r) / s)
    let ψ_p : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => radialStep ((‖u‖ - r) / s)
    obtain ⟨hψm_sm, hψm_bd⟩ := hrad_bd ((1 - ε) * r) s hs_pos hs_le_one (by dsimp [s]; nlinarith)
    obtain ⟨hψp_sm, hψp_bd⟩ := hrad_bd r s hs_pos hs_le_one (by dsimp [s]; nlinarith)
    have hψm_zero : ∀ u, 2 * r₀ ≤ ‖u‖ → ψ_m u = 0 := fun u hu => by
      apply radialStep_eq_zero; rw [one_le_div hs_pos]; dsimp [s]; nlinarith
    have hψp_zero : ∀ u, 2 * r₀ ≤ ‖u‖ → ψ_p u = 0 := fun u hu => by
      apply radialStep_eq_zero; rw [one_le_div hs_pos]; dsimp [s]; nlinarith
    obtain ⟨F_minus, hFm_eq', hFm_norm⟩ := hpull ψ_m hψm_sm hψm_zero
    obtain ⟨F_plus, hFp_eq', hFp_norm⟩ := hpull ψ_p hψp_sm hψp_zero
    have hFm_eq : ∀ y, F_minus.toFun y = Set.indicator (geodesicBall g x (2 * r₀))
        (fun z => ((χ_m (geodesicDist g x z) : ℝ) : ℂ)) y := fun y => by
      rw [hFm_eq' y]
      by_cases hy : y ∈ geodesicBall g x (2 * r₀)
      · simp only [Set.indicator_of_mem hy, ψ_m, χ_m, hchart_dist y hy]
      · simp [Set.indicator_of_notMem hy]
    have hFp_eq : ∀ y, F_plus.toFun y = Set.indicator (geodesicBall g x (2 * r₀))
        (fun z => ((χ_p (geodesicDist g x z) : ℝ) : ℂ)) y := fun y => by
      rw [hFp_eq' y]
      by_cases hy : y ∈ geodesicBall g x (2 * r₀)
      · simp only [Set.indicator_of_mem hy, ψ_p, χ_p, hchart_dist y hy]
      · simp [Set.indicator_of_notMem hy]
    have hFm_im : ∀ y, (F_minus.toFun y).im = 0 := by
      intro y; rw [hFm_eq y]; by_cases hy : y ∈ geodesicBall g x (2 * r₀) <;> simp [Set.indicator, hy]
    have hFp_im : ∀ y, (F_plus.toFun y).im = 0 := by
      intro y; rw [hFp_eq y]; by_cases hy : y ∈ geodesicBall g x (2 * r₀) <;> simp [Set.indicator, hy]
    have hsand : ∀ y, 0 ≤ (F_minus.toFun y).re ∧
        (F_minus.toFun y).re ≤ Set.indicator (geodesicBall g x r) (fun _ => (1 : ℝ)) y ∧
        Set.indicator (geodesicBall g x r) (fun _ => (1 : ℝ)) y ≤ (F_plus.toFun y).re ∧
        (F_plus.toFun y).re ≤ 1 := by
      intro y
      rw [hFm_eq y, hFp_eq y]
      by_cases hy2 : y ∈ geodesicBall g x (2 * r₀)
      · simp only [Set.indicator_of_mem hy2, Complex.ofReal_re]
        refine ⟨radialStep_nonneg _, ?_, ?_, radialStep_le_one _⟩
        · by_cases hy : y ∈ geodesicBall g x r
          · rw [Set.indicator_of_mem hy]; exact radialStep_le_one _
          · rw [Set.indicator_of_notMem hy]
            have hge : r ≤ geodesicDist g x y := not_lt.mp hy
            have hz : χ_m (geodesicDist g x y) = 0 := by
              apply radialStep_eq_zero; rw [one_le_div hs_pos]; dsimp [s]; linarith
            linarith
        · by_cases hy : y ∈ geodesicBall g x r
          · rw [Set.indicator_of_mem hy]
            have hlt : geodesicDist g x y < r := hy
            have ho : χ_p (geodesicDist g x y) = 1 :=
              radialStep_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le)
            linarith
          · rw [Set.indicator_of_notMem hy]; exact radialStep_nonneg _
      · have hnotr : y ∉ geodesicBall g x r :=
          fun hy => hy2 (lt_of_lt_of_le (show geodesicDist g x y < r from hy) (by linarith))
        simp [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hnotr]
    -- Integral bounds via indicator sandwich against `B(x, (1-ε)r) ⊆ B(x, r) ⊆ B(x, (1+ε)r)`
    have hFm_int_re : Integrable (fun y => (F_minus.toFun y).re) liouvilleMeasure :=
      Complex.reCLM.integrable_comp (RealPhaseSpace.smoothObs_integrable F_minus)
    have hFp_int_re : Integrable (fun y => (F_plus.toFun y).re) liouvilleMeasure :=
      Complex.reCLM.integrable_comp (RealPhaseSpace.smoothObs_integrable F_plus)
    have hball_meas : ∀ ρ : ℝ, MeasurableSet (geodesicBall g x ρ) :=
      fun ρ => measurableSet_geodesicBall g x ρ
    have hball_int : ∀ ρ : ℝ,
        Integrable (Set.indicator (geodesicBall g x ρ) (fun _ => (1 : ℝ))) liouvilleMeasure :=
      fun ρ => (integrable_const (1 : ℝ)).indicator (hball_meas ρ)
    have hball_int_eq : ∀ ρ : ℝ,
        ∫ y, Set.indicator (geodesicBall g x ρ) (fun _ => (1 : ℝ)) y ∂liouvilleMeasure =
          ballMeasure g x ρ := by
      intro ρ
      rw [integral_indicator_const (1 : ℝ) (hball_meas ρ), smul_eq_mul, mul_one]
      rfl
    have hFm_le_ball : (mF F_minus).re ≤ ballMeasure g x r := by
      rw [RealPhaseSpace.mF_re_eq_integral, ← hball_int_eq r]
      exact integral_mono hFm_int_re (hball_int r) fun y => (hsand y).2.1
    have hball_le_Fp : ballMeasure g x r ≤ (mF F_plus).re := by
      rw [RealPhaseSpace.mF_re_eq_integral, ← hball_int_eq r]
      exact integral_mono (hball_int r) hFp_int_re fun y => (hsand y).2.2.1
    have hinner_le_Fm : ballMeasure g x ((1 - ε) * r) ≤ (mF F_minus).re := by
      rw [RealPhaseSpace.mF_re_eq_integral, ← hball_int_eq ((1 - ε) * r)]
      refine integral_mono (hball_int ((1 - ε) * r)) hFm_int_re fun y => ?_
      by_cases hy : y ∈ geodesicBall g x ((1 - ε) * r)
      · have hy_lt : geodesicDist g x y < (1 - ε) * r := hy
        have hy2 : y ∈ geodesicBall g x (2 * r₀) := lt_of_lt_of_le hy_lt (by nlinarith)
        rw [Set.indicator_of_mem hy, hFm_eq y, Set.indicator_of_mem hy2, Complex.ofReal_re]
        have ho : χ_m (geodesicDist g x y) = 1 :=
          radialStep_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le)
        linarith
      · rw [Set.indicator_of_notMem hy]
        exact (hsand y).1
    have hFp_le_outer : (mF F_plus).re ≤ ballMeasure g x ((1 + ε) * r) := by
      rw [RealPhaseSpace.mF_re_eq_integral, ← hball_int_eq ((1 + ε) * r)]
      refine integral_mono hFp_int_re (hball_int ((1 + ε) * r)) fun y => ?_
      by_cases hy : y ∈ geodesicBall g x ((1 + ε) * r)
      · rw [Set.indicator_of_mem hy]; exact (hsand y).2.2.2
      · rw [Set.indicator_of_notMem hy, hFp_eq y]
        by_cases hy2 : y ∈ geodesicBall g x (2 * r₀)
        · rw [Set.indicator_of_mem hy2, Complex.ofReal_re]
          have hge : (1 + ε) * r ≤ geodesicDist g x y := not_lt.mp hy
          have hz : χ_p (geodesicDist g x y) = 0 := by
            apply radialStep_eq_zero; rw [one_le_div hs_pos]; dsimp [s]; linarith
          linarith
        · simp [Set.indicator_of_notMem hy2]
    have hdiff_le : (mF F_plus).re - (mF F_minus).re ≤ C_cut * ε * r ^ 3 := by
      have hsh := hshell ((1 - ε) * r) ((1 + ε) * r) (by nlinarith) (by nlinarith) (by nlinarith)
      have hcube : ((1 + ε) * r) ^ 3 - ((1 - ε) * r) ^ 3 ≤ 8 * ε * r ^ 3 := by
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hfac : ((1 + ε) * r) ^ 3 - ((1 - ε) * r) ^ 3 = (6 + 2 * ε ^ 2) * ε * r ^ 3 := by ring
        rw [hfac]
        have hr3 : 0 ≤ ε * r ^ 3 := by positivity
        nlinarith
      have hC_ge : 8 * C_dens ≤ C_cut := le_max_left _ _
      have hr3 : 0 ≤ ε * r ^ 3 := by positivity
      calc (mF F_plus).re - (mF F_minus).re
          ≤ ballMeasure g x ((1 + ε) * r) - ballMeasure g x ((1 - ε) * r) := by linarith
        _ ≤ C_dens * (((1 + ε) * r) ^ 3 - ((1 - ε) * r) ^ 3) := hsh
        _ ≤ C_dens * (8 * ε * r ^ 3) := mul_le_mul_of_nonneg_left hcube hC_dens.le
        _ = (8 * C_dens) * (ε * r ^ 3) := by ring
        _ ≤ C_cut * (ε * r ^ 3) := mul_le_mul_of_nonneg_right hC_ge hr3
        _ = C_cut * ε * r ^ 3 := by ring
    have hFm_norm_le : normC K₀' 32 F_minus ≤ C_cut * (ε * r) ^ (-32 : ℤ) := by
      have hbound : normC K₀' 32 F_minus ≤ C_chart * (C_rad * s ^ (-32 : ℤ)) :=
        hFm_norm (C_rad * s ^ (-32 : ℤ)) (by positivity) fun j hj u _ => hψm_bd j hj u
      have hC_ge : C_chart * C_rad ≤ C_cut := le_max_right _ _
      calc normC K₀' 32 F_minus
          ≤ (C_chart * C_rad) * s ^ (-32 : ℤ) := by linarith
        _ ≤ C_cut * s ^ (-32 : ℤ) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    have hFp_norm_le : normC K₀' 32 F_plus ≤ C_cut * (ε * r) ^ (-32 : ℤ) := by
      have hbound : normC K₀' 32 F_plus ≤ C_chart * (C_rad * s ^ (-32 : ℤ)) :=
        hFp_norm (C_rad * s ^ (-32 : ℤ)) (by positivity) fun j hj u _ => hψp_bd j hj u
      have hC_ge : C_chart * C_rad ≤ C_cut := le_max_right _ _
      calc normC K₀' 32 F_plus
          ≤ (C_chart * C_rad) * s ^ (-32 : ℤ) := by linarith
        _ ≤ C_cut * s ^ (-32 : ℤ) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
    exact ⟨F_minus, F_plus, fun y => ⟨hFm_im y, hFp_im y⟩, hsand,
      RealPhaseSpace.mF_im_eq_zero F_minus hFm_im,
      RealPhaseSpace.mF_im_eq_zero F_plus hFp_im,
      hFm_le_ball, hball_le_Fp, hdiff_le, hFm_norm_le, hFp_norm_le⟩

end EffectiveQUE.RealObjects.RealBalls
