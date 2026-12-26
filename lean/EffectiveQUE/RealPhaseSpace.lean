-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Phase Space Measure Finiteness and Basic Properties (`X = PSL(2, ℤ) \ PSL(2, ℝ)`)

Proves `volume ModularGroup.fdo < ⊤` (adapted from TauCeti Apache-2.0) and deduces
`IsFiniteMeasure liouvilleMeasure`, together with basic properties of `mF` and `ballMeasure`
needed by Sections 2, 4, and 8.2.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealPhaseSpace

open scoped BigOperators NNReal UpperHalfPlane
open MeasureTheory Set

private lemma integrableOn_zpow_neg_two_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (· ^ (-2 : ℤ)) (Ioi c) (volume : Measure ℝ) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc
  have h_eq : (fun x : ℝ => x ^ (-2 : ℝ)) = (fun x : ℝ => x ^ (-2 : ℤ)) := by
    funext x; rw [← Real.rpow_intCast]; norm_num
  rwa [h_eq] at h

private lemma strip_lintegral_lt_top {c : ℝ} (hc : 0 < c) :
    ∫⁻ p in Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi c,
      ENNReal.ofReal (p.2 ^ (-2 : ℤ)) ∂(volume : Measure (ℝ × ℝ)) < ⊤ := by
  rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod_symm _ (by fun_prop)]
  simp_rw [setLIntegral_const]
  calc ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) *
        volume (Icc (-1 / 2 : ℝ) (1 / 2)) ∂volume
      ≤ ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) * 1 ∂volume := by
        gcongr with y
        rw [Real.volume_Icc]
        norm_num
    _ = ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) ∂volume := by simp
    _ < ⊤ := lt_of_le_of_lt
        (setLIntegral_mono' measurableSet_Ioi fun y _ => Real.ofReal_le_enorm _)
        (integrableOn_zpow_neg_two_Ioi hc).hasFiniteIntegral

/-- The standard open fundamental domain `𝒟ᵒ = ModularGroup.fdo` has finite hyperbolic measure. -/
theorem volume_fdo_lt_top : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  set T : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (Real.sqrt 3 / 4)
  have hsub : UpperHalfPlane.coe '' ModularGroup.fdo ⊆
      Complex.measurableEquivRealProd ⁻¹' T := by
    rintro z ⟨τ, hτ, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have habs : |2 * τ.re| < 1 := ModularGroup.abs_two_mul_re_lt_one_of_mem_fdo hτ
      have := abs_lt.mp habs
      simp only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re]
      linarith
    · have habs : |2 * τ.re| < 1 := ModularGroup.abs_two_mul_re_lt_one_of_mem_fdo hτ
      have := abs_lt.mp habs
      simp only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re]
      linarith
    · have him : 3 < 4 * τ.im ^ 2 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
      have hsq : Real.sqrt 3 / 2 < τ.im := by
        have hpos : 0 < τ.im := τ.im_pos
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      simp only [Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_im, Set.mem_Ioi]
      linarith
  have hmeas_im : MeasurableSet (UpperHalfPlane.coe '' ModularGroup.fdo) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
      ModularGroup.isOpen_fdo.measurableSet
  calc ∫⁻ z in UpperHalfPlane.coe '' ModularGroup.fdo, ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)
      = ∫⁻ z in UpperHalfPlane.coe '' ModularGroup.fdo, ENNReal.ofReal (z.im ^ (-2 : ℤ)) := by
        refine setLIntegral_congr_fun hmeas_im fun z hz => ?_
        obtain ⟨τ, -, rfl⟩ := hz
        have hpos : 0 < τ.im := τ.im_pos
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        simp only [NNReal.coe_pow, NNReal.coe_inv, UpperHalfPlane.coe_im,
          coe_nnnorm, Real.norm_eq_abs, abs_of_pos hpos, one_div, zpow_neg, zpow_two]
        ring
    _ ≤ ∫⁻ z in Complex.measurableEquivRealProd ⁻¹' T, ENNReal.ofReal (z.im ^ (-2 : ℤ)) :=
        lintegral_mono_set hsub
    _ = ∫⁻ p in T, ENNReal.ofReal (p.2 ^ (-2 : ℤ)) ∂(volume : Measure (ℝ × ℝ)) := by
        have h := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
          Complex.measurableEquivRealProd.measurableEmbedding
          (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-2 : ℤ)))
          (Complex.measurableEquivRealProd ⁻¹' T)
        rw [MeasurableEquiv.image_preimage] at h
        simpa only [Complex.measurableEquivRealProd_apply] using h
    _ < ⊤ := strip_lintegral_lt_top (by positivity)

/-- `baseMeasureY` is a finite measure on `ℍ`. -/
instance : IsFiniteMeasure baseMeasureY := by
  refine ⟨?_⟩
  unfold baseMeasureY
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_lt_top

/-- `fdMeasure` is a finite measure on `ℍ × (ℝ/πℤ)`. -/
instance : IsFiniteMeasure fdMeasure := by
  unfold fdMeasure
  infer_instance

/-- `liouvilleMeasure` is a finite measure on `X = Γ \ G`. -/
instance : IsFiniteMeasure liouvilleMeasure := by
  unfold liouvilleMeasure
  exact Measure.isFiniteMeasure_map fdMeasure _

/-- Every smooth compactly supported observable `F : SmoothCompactObs K₀` is integrable on `(X, m)`. -/
lemma smoothObs_integrable {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    Integrable F.toFun liouvilleMeasure := by
  let B := max 0 (sSup (Set.range fun x : PhaseSpaceX => ‖F.toFun x‖))
  exact Integrable.of_bound F.continuous_toFun.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x =>
      le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _))

/-- Real-valued observables have `(mF F).im = 0`. -/
lemma mF_im_eq_zero {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (hreal : ∀ x, (F.toFun x).im = 0) : (mF F).im = 0 := by
  unfold mF
  have hint := smoothObs_integrable F
  change Complex.imCLM (∫ x, F.toFun x ∂liouvilleMeasure) = 0
  rw [← Complex.imCLM.integral_comp_comm hint]
  have hfn : (fun x => Complex.imCLM (F.toFun x)) = fun _ => (0 : ℝ) := funext hreal
  rw [hfn, integral_zero]

/-- Pointwise real inequality between observables and a geodesic ball indicator integrates to `mF` vs `ballMeasure`. -/
lemma mF_re_eq_integral {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    (mF F).re = ∫ x, (F.toFun x).re ∂liouvilleMeasure := by
  unfold mF
  exact (Complex.reCLM.integral_comp_comm (smoothObs_integrable F)).symm

end EffectiveQUE.RealObjects.RealPhaseSpace
