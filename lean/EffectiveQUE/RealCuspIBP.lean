-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealHaarMeasure
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.Modular

/-!
# Cusp Rapid Decay, Triple-Product Integrability, and Casimir Integration by Parts (§3, Lemma 3.1)

Proves all six cusp-decay / Casimir-IBP properties directly inside Lean from the cited rapid cusp
decay of cusp forms (`maass_rapid_decay`, `holo_rapid_decay`), moderate polynomial growth of
spectral eigenfunctions (`specFun_poly_growth`), and our already-proved compactly supported
`RealHaarMeasure.derivLeft_ibp`:
1. `maass_triple_integrable_proved`
2. `maass_casimir_triple_integrable_proved`
3. `holo_triple_integrable_proved`
4. `holo_casimir_triple_integrable_proved`
5. `casimir_ibp_maass_proved`
6. `casimir_ibp_holo_proved`
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealCuspIBP

open MeasureTheory Filter Topology
open scoped MatrixGroups UpperHalfPlane ContDiff

/-! ## Part 1: Finite-measure `liouvilleMeasure`, `SL(2,ℤ)` action, and fundamental-domain reps -/

lemma isFiniteMeasure_liouvilleMeasure : IsFiniteMeasure liouvilleMeasure := by
  have hbase : IsFiniteMeasure baseMeasureY := by
    refine ⟨?_⟩
    unfold baseMeasureY
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top RealPhaseSpace.volume_fdo_lt_top
  have hfd : IsFiniteMeasure fdMeasure := by
    unfold fdMeasure
    haveI : IsFiniteMeasure baseMeasureY := hbase
    infer_instance
  refine ⟨?_⟩
  unfold liouvilleMeasure
  have hcont : Continuous (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) :=
    continuous_coinduced_rng.comp RealHaarMeasure.continuous_iwasawaG_pair
  rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ]
  exact hfd.measure_univ_lt_top

private lemma projX_mul_gamma (γ : SL(2, ℤ)) (g : GroupG) :
    projX (toG (slZToSLR γ) * g) = projX g := by
  have hrel : gammaLeftRel g (toG (slZToSLR γ) * g) :=
    ⟨QuotientGroup.mk γ, rfl⟩
  exact (Quot.sound hrel).symm

private lemma eqvGen_gammaLeftRel_iff {g₁ g₂ : GroupG} :
    projX g₁ = projX g₂ ↔ ∃ γ : SL(2, ℤ), toG (slZToSLR γ) * g₁ = g₂ := by
  constructor
  · intro h
    have heqv : Relation.EqvGen gammaLeftRel g₁ g₂ := Quot.eq.mp h
    have hex : ∀ a b : GroupG, Relation.EqvGen gammaLeftRel a b →
        ∃ γ : LatticeGamma, gammaToG γ * a = b := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact hxy
      | refl => exact ⟨1, by simp⟩
      | symm x y _ ih => rcases ih with ⟨γ, rfl⟩; exact ⟨γ⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩
      | trans x y z _ _ ih1 ih2 =>
        rcases ih1 with ⟨γ₁, rfl⟩; rcases ih2 with ⟨γ₂, rfl⟩
        exact ⟨γ₂ * γ₁, by rw [map_mul, mul_assoc]⟩
    rcases hex g₁ g₂ heqv with ⟨γq, hγq⟩
    rcases QuotientGroup.mk_surjective γq with ⟨γ, rfl⟩
    exact ⟨γ, hγq⟩
  · rintro ⟨γ, rfl⟩
    exact (projX_mul_gamma γ g₁).symm

private lemma sl2ToUpper_iwasawaRaw (z : ℍ) (θ : ℝ) :
    (RealHaarMeasure.iwasawaInv (iwasawaRaw z θ)).1 = z := by
  have heq : iwasawaRaw z θ = iwasawaG z (θ : AddCircle Real.pi) := rfl
  rw [heq]
  exact congrArg Prod.fst (RealHaarMeasure.iwasawaInv_iwasawaG (z, (θ : AddCircle Real.pi)))

private lemma sl2ToUpper_eq_smul_I (A : SL(2, ℝ)) :
    RealHaarMeasure.sl2ToUpper A = A • (⟨Complex.I, by simp⟩ : ℍ) := by
  apply UpperHalfPlane.ext
  have hpos := RealHaarMeasure.sl2_bottom_row_pos A
  set a : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := by
    have := A.prop; rwa [Matrix.det_fin_two] at this
  have hden_ne : (c : ℂ) * Complex.I + (d : ℂ) ≠ 0 := by
    intro hz
    have hre : d = 0 := by simpa using congrArg Complex.re hz
    have him : c = 0 := by simpa using congrArg Complex.im hz
    nlinarith [hpos]
  have hden2_ne : ((c : ℂ) ^ 2 + (d : ℂ) ^ 2) ≠ 0 := by
    have h1 : ((c ^ 2 + d ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simpa [Complex.ofReal_add, Complex.ofReal_pow] using h1
  have hdiv : ((a : ℂ) * Complex.I + (b : ℂ)) / ((c : ℂ) * Complex.I + (d : ℂ)) =
      (((a * c + b * d) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) +
        (((1 : ℝ) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff hden_ne, ← hdet]
    push_cast
    field_simp [hden2_ne]
    ring_nf
    simp [Complex.I_sq]
  have hlhs : ((RealHaarMeasure.sl2ToUpper A : ℍ) : ℂ) =
      (((a * c + b * d) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) +
        (((1 : ℝ) / (c ^ 2 + d ^ 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [RealHaarMeasure.sl2ToUpper, UpperHalfPlane.coe_mk, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero, mul_one, sub_zero, add_zero]; rfl
    · simp only [RealHaarMeasure.sl2ToUpper, UpperHalfPlane.coe_mk, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        mul_zero, mul_one, add_zero, zero_add, one_div]; rfl
  have hrhs : ((A • (⟨Complex.I, by simp⟩ : ℍ) : ℍ) : ℂ) =
      ((a : ℂ) * Complex.I + (b : ℂ)) / ((c : ℂ) * Complex.I + (d : ℂ)) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp [a, b, c, d]
  rw [hlhs, hrhs, hdiv]

private lemma iwasawaInv_fst_mul_gamma (γ : SL(2, ℤ)) (g : GroupG) :
    (RealHaarMeasure.iwasawaInv (toG (slZToSLR γ) * g)).1 =
      γ • (RealHaarMeasure.iwasawaInv g).1 := by
  rcases QuotientGroup.mk_surjective g with ⟨A, rfl⟩
  change (RealHaarMeasure.iwasawaInv (toG (slZToSLR γ) * toG A)).1 =
    γ • (RealHaarMeasure.iwasawaInv (toG A)).1
  have hmul : toG (slZToSLR γ) * toG A = toG (slZToSLR γ * A) := rfl
  rw [hmul]
  change RealHaarMeasure.sl2ToUpper (slZToSLR γ * A) = γ • RealHaarMeasure.sl2ToUpper A
  rw [sl2ToUpper_eq_smul_I (slZToSLR γ * A), sl2ToUpper_eq_smul_I A, mul_smul]
  rfl

private lemma exists_fd_rep (x : PhaseSpaceX) :
    ∃ (z : ℍ) (θ : ℝ), z ∈ ModularGroup.fd ∧ (1 / 2 : ℝ) ≤ z.im ∧ projX (iwasawaRaw z θ) = x := by
  rcases Quot.exists_rep x with ⟨g, rfl⟩
  let z₀ : ℍ := (RealHaarMeasure.iwasawaInv g).1
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z₀
  let g' : GroupG := toG (slZToSLR γ) * g
  have hproj : projX g' = projX g := projX_mul_gamma γ g
  have hz' : (RealHaarMeasure.iwasawaInv g').1 = γ • z₀ := iwasawaInv_fst_mul_gamma γ g
  rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ, hθ⟩
  have hg'_eq : iwasawaRaw (γ • z₀) θ = g' := by
    have h1 : iwasawaG (γ • z₀) (θ : AddCircle Real.pi) =
        iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by
      rw [hz', hθ]
    simpa [iwasawaG] using h1.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
  have him : (1 / 2 : ℝ) ≤ (γ • z₀).im := by
    have hnorm : (1 : ℝ) ≤ (γ • z₀).re ^ 2 + (γ • z₀).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using hγ.1
    have hre : |(γ • z₀).re| ≤ 1 / 2 := hγ.2
    have hre_sq : (γ • z₀).re ^ 2 ≤ 1 / 4 := by
      have h1 : (γ • z₀).re ^ 2 = |(γ • z₀).re| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (γ • z₀).re]
    have him_sq : 1 / 4 ≤ (γ • z₀).im ^ 2 := by nlinarith
    nlinarith [(γ • z₀).im_pos]
  exact ⟨γ • z₀, θ, hγ, him, by rw [hg'_eq, hproj]; rfl⟩

/-! ## Part 2: Smoothness & Leibniz rules for `derivLeft` and `casimirOmega`, and `casimir_ibp_obs_star` -/

private lemma isSmoothOnX_star {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) :
    IsSmoothOnX (fun x => star (f x)) := by
  have heq : iwasawaPullback (fun x => star (f x)) = fun p => star (iwasawaPullback f p) := by
    ext p; unfold iwasawaPullback; split_ifs <;> simp
  change ContDiffOn ℝ ∞ (iwasawaPullback (fun x => star (f x))) {p : ℝ × ℝ × ℝ | 0 < p.2.1}
  rw [heq]
  exact Complex.conjCLE.contDiff.comp_contDiffOn hf

private lemma isSmoothOnX_mul {f g : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) (hg : IsSmoothOnX g) :
    IsSmoothOnX (fun x => f x * g x) := by
  have heq : iwasawaPullback (fun x => f x * g x) =
      fun p => iwasawaPullback f p * iwasawaPullback g p := by
    ext p; unfold iwasawaPullback; split_ifs <;> simp
  change ContDiffOn ℝ ∞ (iwasawaPullback (fun x => f x * g x)) {p : ℝ × ℝ × ℝ | 0 < p.2.1}
  rw [heq]
  exact hf.mul hg

private lemma expDirG_zero' (Z : ChevalleyDir) : expDirG Z 0 = 1 := by
  cases Z
  · change toG (slN 0) = toG 1
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slN]
  · change toG (slExpEMinus 0) = toG 1
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slExpEMinus]
  · change toG (slExpH 0) = toG 1
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slExpH]

private lemma derivLeft_mul (Z : ChevalleyDir) {f g : PhaseSpaceX → ℂ}
    (hf : IsSmoothOnX f) (hg : IsSmoothOnX g) (x : PhaseSpaceX) :
    derivLeft Z (fun y => f y * g y) x = derivLeft Z f x * g x + f x * derivLeft Z g x := by
  have h1 := RealHaarMeasure.hasDerivAt_expDirG_zero hf Z x
  have h2 := RealHaarMeasure.hasDerivAt_expDirG_zero hg Z x
  have h0 : rightMulX x (expDirG Z 0) = x := by
    rcases Quot.exists_rep x with ⟨u, rfl⟩
    change projX (u * expDirG Z 0) = projX u
    rw [expDirG_zero' Z, mul_one]
  have hmul := h1.mul h2
  rw [h0] at hmul
  exact hmul.deriv

private lemma derivLeft_star (Z : ChevalleyDir) {f : PhaseSpaceX → ℂ}
    (hf : IsSmoothOnX f) (x : PhaseSpaceX) :
    derivLeft Z (fun y => star (f y)) x = star (derivLeft Z f x) := by
  have h1 := RealHaarMeasure.hasDerivAt_expDirG_zero hf Z x
  have h2 : HasDerivAt (fun s : ℝ => star (f (rightMulX x (expDirG Z s))))
      (star (derivLeft Z f x)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1
  exact h2.deriv

private lemma iterDerivLeft_star : ∀ (w : List ChevalleyDir) {f : PhaseSpaceX → ℂ},
    IsSmoothOnX f → ∀ x : PhaseSpaceX,
      iterDerivLeft w (fun y => star (f y)) x = star (iterDerivLeft w f x)
  | [], _, _, _ => rfl
  | Z :: rest, f, hf, x => by
    have hsm : IsSmoothOnX (iterDerivLeft rest f) := by
      induction rest with
      | nil => exact hf
      | cons Z' r ih => exact RealHaarMeasure.isSmoothOnX_derivLeft Z' ih
    have heq : iterDerivLeft rest (fun y => star (f y)) = fun y => star (iterDerivLeft rest f y) :=
      funext fun y => iterDerivLeft_star rest hf y
    change derivLeft Z (iterDerivLeft rest (fun y => star (f y))) x =
      star (derivLeft Z (iterDerivLeft rest f) x)
    rw [heq, derivLeft_star Z hsm x]

private lemma casimirOmega_star {f : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) (x : PhaseSpaceX) :
    casimirOmega (fun y => star (f y)) x = star (casimirOmega f x) := by
  unfold casimirOmega
  have h2 : ∀ Z₁ Z₂ : ChevalleyDir,
      derivLeft Z₁ (derivLeft Z₂ (fun y => star (f y))) x =
        star (derivLeft Z₁ (derivLeft Z₂ f) x) := fun Z₁ Z₂ => by
    have h1 : derivLeft Z₂ (fun y => star (f y)) = fun y => star (derivLeft Z₂ f y) :=
      funext fun y => derivLeft_star Z₂ hf y
    rw [h1, derivLeft_star Z₁ (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hf) x]
  rw [h2 .H .H, h2 .E .EMinus, h2 .EMinus .E]
  simp only [Complex.star_def, map_sub, map_add, map_neg, map_mul, Complex.conj_ofReal]

private lemma casimirOmega_mul {f g : PhaseSpaceX → ℂ} (hf : IsSmoothOnX f) (hg : IsSmoothOnX g)
    (x : PhaseSpaceX) :
    casimirOmega (fun y => f y * g y) x =
      f x * casimirOmega g x + casimirOmega f x * g x -
        (((1 / 2 : ℝ) : ℂ) * (derivLeft .H f x * derivLeft .H g x) +
          derivLeft .E f x * derivLeft .EMinus g x + derivLeft .EMinus f x * derivLeft .E g x) := by
  have h2 : ∀ Z₁ Z₂ : ChevalleyDir,
      derivLeft Z₁ (derivLeft Z₂ (fun y => f y * g y)) x =
        derivLeft Z₁ (derivLeft Z₂ f) x * g x + derivLeft Z₂ f x * derivLeft Z₁ g x +
          derivLeft Z₁ f x * derivLeft Z₂ g x + f x * derivLeft Z₁ (derivLeft Z₂ g) x := by
    intro Z₁ Z₂
    have heq : derivLeft Z₂ (fun y => f y * g y) =
        fun y => derivLeft Z₂ f y * g y + f y * derivLeft Z₂ g y :=
      funext fun y => derivLeft_mul Z₂ hf hg y
    rw [heq]
    have hsm1 : IsSmoothOnX (fun y => derivLeft Z₂ f y * g y) :=
      isSmoothOnX_mul (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hf) hg
    have hsm2 : IsSmoothOnX (fun y => f y * derivLeft Z₂ g y) :=
      isSmoothOnX_mul hf (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hg)
    have hadd : derivLeft Z₁ (fun y => derivLeft Z₂ f y * g y + f y * derivLeft Z₂ g y) x =
        derivLeft Z₁ (fun y => derivLeft Z₂ f y * g y) x +
          derivLeft Z₁ (fun y => f y * derivLeft Z₂ g y) x := by
      unfold derivLeft
      exact ((RealHaarMeasure.hasDerivAt_expDirG_zero hsm1 Z₁ x).add
        (RealHaarMeasure.hasDerivAt_expDirG_zero hsm2 Z₁ x)).deriv
    rw [hadd, derivLeft_mul Z₁ (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hf) hg x,
      derivLeft_mul Z₁ hf (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hg) x]
    ring
  unfold casimirOmega
  rw [h2 .H .H, h2 .E .EMinus, h2 .EMinus .E]
  push_cast
  ring

/-- Compactly supported Casimir IBP against `star (inp.specFun d σ)` (mirror of
    `RealHaarMeasure.casimir_ibp_obs`). -/
private lemma casimir_ibp_obs_star (inp : PublishedAutomorphicInputs) (H : PhaseSpaceX → ℂ) (d : ℤ)
    (σ : inp.SpecIdx d) (hH : IsSmoothOnX H)
    (hsupp : ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) :
    ∫ x, casimirOmega H x * star (inp.specFun d σ x) ∂liouvilleMeasure =
      (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * star (inp.specFun d σ x) ∂liouvilleMeasure := by
  let f : PhaseSpaceX → ℂ := fun x => star (inp.specFun d σ x)
  have hf : IsSmoothOnX f := isSmoothOnX_star (inp.specFun_smooth d σ)
  rcases hsupp with ⟨K, hK_comp, hK_sub⟩
  have hsub2 : ∀ Z₁ Z₂ : ChevalleyDir,
      ∫ x, derivLeft Z₁ (derivLeft Z₂ H) x * f x ∂liouvilleMeasure =
      ∫ x, H x * derivLeft Z₂ (derivLeft Z₁ f) x ∂liouvilleMeasure := by
    intro Z₁ Z₂
    have hD2H : IsSmoothOnX (derivLeft Z₂ H) := RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hH
    have hD1f : IsSmoothOnX (derivLeft Z₁ f) := RealHaarMeasure.isSmoothOnX_derivLeft Z₁ hf
    have h1 := RealHaarMeasure.derivLeft_ibp Z₁ (derivLeft Z₂ H) f hD2H hf
      ⟨K, hK_comp, (RealHaarMeasure.tsupport_derivLeft_subset Z₂ H).trans hK_sub⟩
    have h2 := RealHaarMeasure.derivLeft_ibp Z₂ H (derivLeft Z₁ f) hH hD1f ⟨K, hK_comp, hK_sub⟩
    rw [h1, h2, neg_neg]
  have hint_comp : ∀ {A B : PhaseSpaceX → ℂ}, IsSmoothOnX A → IsSmoothOnX B →
      tsupport A ⊆ K → Integrable (fun x => A x * B x) liouvilleMeasure := by
    intro A B hA hB hAK
    haveI : IsFiniteMeasure liouvilleMeasure := isFiniteMeasure_liouvilleMeasure
    have hcont : Continuous (fun x => A x * B x) :=
      (RealHaarMeasure.continuous_of_isSmoothOnX hA).mul (RealHaarMeasure.continuous_of_isSmoothOnX hB)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · exact (hM x hx).trans (le_max_left _ _)
    · have h0 : A x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hAK hm))
      simp [h0]
  have hint_pair : ∀ (Z₁ Z₂ : ChevalleyDir),
      Integrable (fun x => derivLeft Z₁ (derivLeft Z₂ H) x * f x) liouvilleMeasure := fun Z₁ Z₂ =>
    hint_comp (RealHaarMeasure.isSmoothOnX_derivLeft Z₁ (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hH)) hf
      ((RealHaarMeasure.tsupport_derivLeft_subset Z₁ _).trans
        ((RealHaarMeasure.tsupport_derivLeft_subset Z₂ H).trans hK_sub))
  have hint_pair_f : ∀ (Z₁ Z₂ : ChevalleyDir),
      Integrable (fun x => H x * derivLeft Z₁ (derivLeft Z₂ f) x) liouvilleMeasure := fun Z₁ Z₂ =>
    hint_comp hH (RealHaarMeasure.isSmoothOnX_derivLeft Z₁ (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hf)) hK_sub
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
      integral_neg, integral_neg, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_add (hint_pair .E .EMinus) (hint_pair .EMinus .E),
      integral_add (hint_pair_f .E .EMinus) (hint_pair_f .EMinus .E),
      hsub2 .H .H, hsub2 .E .EMinus, hsub2 .EMinus .E,
      add_comm (∫ x, H x * derivLeft .EMinus (derivLeft .E f) x ∂liouvilleMeasure)]
  have h_eig : ∀ x, casimirOmega f x = (((inp.specKind d σ).mu : ℝ) : ℂ) * f x := fun x => by
    dsimp only [f]
    rw [casimirOmega_star (inp.specFun_smooth d σ) x, inp.specFun_casimir d σ x]
    simp [Complex.star_def]
  rw [h_ibp]
  have hmul : (fun x => H x * casimirOmega f x) =
      fun x => (((inp.specKind d σ).mu : ℝ) : ℂ) * (H x * f x) := by
    ext x; rw [h_eig x]; ring
  rw [hmul, integral_const_mul]

/-! ## Part 3: Rapid decay of products and all four triple-product integrability theorems -/

/-- Rapid cusp decay up to Chevalley order 2 on `X`. -/
def RapidDecay2 (G : PhaseSpaceX → ℂ) : Prop :=
  IsSmoothOnX G ∧
  ∀ (w : List ChevalleyDir) (N : ℕ), w.length ≤ 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖iterDerivLeft w G (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ (-(N : ℤ))

private lemma rapidDecay2_mul_star {u v : PhaseSpaceX → ℂ}
    (hu : RapidDecay2 u) (hv : RapidDecay2 v) :
    RapidDecay2 (fun x => u x * star (v x)) := by
  refine ⟨isSmoothOnX_mul hu.1 (isSmoothOnX_star hv.1), fun w N hw => ?_⟩
  match w with
  | [] =>
    obtain ⟨C₁, hC₁, h1⟩ := hu.2 [] N (by simp)
    obtain ⟨C₂, hC₂, h2⟩ := hv.2 [] 0 (by simp)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun z θ hz => ?_⟩
    have hb1 := h1 z θ hz; have hb2 := h2 z θ hz
    simp only [iterDerivLeft, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb1 hb2 ⊢
    rw [norm_mul, norm_star]
    calc ‖u (projX (iwasawaRaw z θ))‖ * ‖v (projX (iwasawaRaw z θ))‖
        ≤ (C₁ * (z.im : ℝ) ^ (-(N : ℤ))) * C₂ := mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (z.im : ℝ) ^ (-(N : ℤ)) := by ring
  | [Z] =>
    obtain ⟨C₁, hC₁, h1⟩ := hu.2 [Z] N (by simp)
    obtain ⟨C₂, hC₂, h2⟩ := hv.2 [] 0 (by simp)
    obtain ⟨C₃, hC₃, h3⟩ := hu.2 [] N (by simp)
    obtain ⟨C₄, hC₄, h4⟩ := hv.2 [Z] 0 (by simp)
    refine ⟨C₁ * C₂ + C₃ * C₄, by positivity, fun z θ hz => ?_⟩
    change ‖derivLeft Z (fun y => u y * star (v y)) (projX (iwasawaRaw z θ))‖ ≤ _
    rw [derivLeft_mul Z hu.1 (isSmoothOnX_star hv.1), derivLeft_star Z hv.1]
    have hb1 := h1 z θ hz; have hb2 := h2 z θ hz; have hb3 := h3 z θ hz; have hb4 := h4 z θ hz
    simp only [iterDerivLeft, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb1 hb2 hb3 hb4
    have htri : ‖derivLeft Z u (projX (iwasawaRaw z θ)) * star (v (projX (iwasawaRaw z θ))) +
          u (projX (iwasawaRaw z θ)) * star (derivLeft Z v (projX (iwasawaRaw z θ)))‖ ≤
        ‖derivLeft Z u (projX (iwasawaRaw z θ))‖ * ‖v (projX (iwasawaRaw z θ))‖ +
          ‖u (projX (iwasawaRaw z θ))‖ * ‖derivLeft Z v (projX (iwasawaRaw z θ))‖ := by
      have h := norm_add_le
        (derivLeft Z u (projX (iwasawaRaw z θ)) * star (v (projX (iwasawaRaw z θ))))
        (u (projX (iwasawaRaw z θ)) * star (derivLeft Z v (projX (iwasawaRaw z θ))))
      simpa [norm_mul, norm_star] using h
    calc _ ≤ _ := htri
      _ ≤ (C₁ * (z.im : ℝ) ^ (-(N : ℤ))) * C₂ + (C₃ * (z.im : ℝ) ^ (-(N : ℤ))) * C₄ :=
          add_le_add (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
            (mul_le_mul hb3 hb4 (norm_nonneg _) (by positivity))
      _ = (C₁ * C₂ + C₃ * C₄) * (z.im : ℝ) ^ (-(N : ℤ)) := by ring
  | [Z₁, Z₂] =>
    obtain ⟨C₁, hC₁, h1⟩ := hu.2 [Z₁, Z₂] N (by simp)
    obtain ⟨C₂, hC₂, h2⟩ := hv.2 [] 0 (by simp)
    obtain ⟨C₃, hC₃, h3⟩ := hu.2 [Z₂] N (by simp)
    obtain ⟨C₄, hC₄, h4⟩ := hv.2 [Z₁] 0 (by simp)
    obtain ⟨C₅, hC₅, h5⟩ := hu.2 [Z₁] N (by simp)
    obtain ⟨C₆, hC₆, h6⟩ := hv.2 [Z₂] 0 (by simp)
    obtain ⟨C₇, hC₇, h7⟩ := hu.2 [] N (by simp)
    obtain ⟨C₈, hC₈, h8⟩ := hv.2 [Z₁, Z₂] 0 (by simp)
    refine ⟨C₁ * C₂ + C₃ * C₄ + C₅ * C₆ + C₇ * C₈, by positivity, fun z θ hz => ?_⟩
    set x := projX (iwasawaRaw z θ)
    have hsm_v : IsSmoothOnX (fun y => star (v y)) := isSmoothOnX_star hv.1
    have hderiv_eq : iterDerivLeft [Z₁, Z₂] (fun y => u y * star (v y)) x =
        derivLeft Z₁ (derivLeft Z₂ u) x * star (v x) +
          derivLeft Z₂ u x * star (derivLeft Z₁ v x) +
          derivLeft Z₁ u x * star (derivLeft Z₂ v x) +
          u x * star (derivLeft Z₁ (derivLeft Z₂ v) x) := by
      change derivLeft Z₁ (derivLeft Z₂ (fun y => u y * star (v y))) x = _
      have heq : derivLeft Z₂ (fun y => u y * star (v y)) =
          fun y => derivLeft Z₂ u y * star (v y) + u y * derivLeft Z₂ (fun w => star (v w)) y :=
        funext fun y => derivLeft_mul Z₂ hu.1 hsm_v y
      rw [heq]
      have hsmA : IsSmoothOnX (fun y => derivLeft Z₂ u y * star (v y)) :=
        isSmoothOnX_mul (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hu.1) hsm_v
      have hsmB : IsSmoothOnX (fun y => u y * derivLeft Z₂ (fun w => star (v w)) y) :=
        isSmoothOnX_mul hu.1 (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hsm_v)
      have hadd : derivLeft Z₁ (fun y => derivLeft Z₂ u y * star (v y) +
            u y * derivLeft Z₂ (fun w => star (v w)) y) x =
          derivLeft Z₁ (fun y => derivLeft Z₂ u y * star (v y)) x +
            derivLeft Z₁ (fun y => u y * derivLeft Z₂ (fun w => star (v w)) y) x := by
        unfold derivLeft
        exact ((RealHaarMeasure.hasDerivAt_expDirG_zero hsmA Z₁ x).add
          (RealHaarMeasure.hasDerivAt_expDirG_zero hsmB Z₁ x)).deriv
      rw [hadd, derivLeft_mul Z₁ (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hu.1) hsm_v x,
        derivLeft_mul Z₁ hu.1 (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hsm_v) x]
      have hst1 : derivLeft Z₁ (fun w => star (v w)) x = star (derivLeft Z₁ v x) :=
        derivLeft_star Z₁ hv.1 x
      have hst2 : derivLeft Z₂ (fun w => star (v w)) x = star (derivLeft Z₂ v x) :=
        derivLeft_star Z₂ hv.1 x
      have hst12 : derivLeft Z₁ (derivLeft Z₂ (fun w => star (v w))) x =
          star (derivLeft Z₁ (derivLeft Z₂ v) x) := by
        have hfn : derivLeft Z₂ (fun w => star (v w)) = fun w => star (derivLeft Z₂ v w) :=
          funext fun w => derivLeft_star Z₂ hv.1 w
        rw [hfn, derivLeft_star Z₁ (RealHaarMeasure.isSmoothOnX_derivLeft Z₂ hv.1) x]
      rw [hst1, hst2, hst12]; ring
    rw [hderiv_eq]
    have hb1 := h1 z θ hz; have hb2 := h2 z θ hz; have hb3 := h3 z θ hz; have hb4 := h4 z θ hz
    have hb5 := h5 z θ hz; have hb6 := h6 z θ hz; have hb7 := h7 z θ hz; have hb8 := h8 z θ hz
    simp only [iterDerivLeft, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
    have htri : ‖derivLeft Z₁ (derivLeft Z₂ u) x * star (v x) +
          derivLeft Z₂ u x * star (derivLeft Z₁ v x) +
          derivLeft Z₁ u x * star (derivLeft Z₂ v x) +
          u x * star (derivLeft Z₁ (derivLeft Z₂ v) x)‖ ≤
        ‖derivLeft Z₁ (derivLeft Z₂ u) x‖ * ‖v x‖ +
          ‖derivLeft Z₂ u x‖ * ‖derivLeft Z₁ v x‖ +
          ‖derivLeft Z₁ u x‖ * ‖derivLeft Z₂ v x‖ +
          ‖u x‖ * ‖derivLeft Z₁ (derivLeft Z₂ v) x‖ := by
      have t1 := norm_add_le
        (derivLeft Z₁ (derivLeft Z₂ u) x * star (v x) + derivLeft Z₂ u x * star (derivLeft Z₁ v x) +
          derivLeft Z₁ u x * star (derivLeft Z₂ v x))
        (u x * star (derivLeft Z₁ (derivLeft Z₂ v) x))
      have t2 := norm_add_le
        (derivLeft Z₁ (derivLeft Z₂ u) x * star (v x) + derivLeft Z₂ u x * star (derivLeft Z₁ v x))
        (derivLeft Z₁ u x * star (derivLeft Z₂ v x))
      have t3 := norm_add_le
        (derivLeft Z₁ (derivLeft Z₂ u) x * star (v x))
        (derivLeft Z₂ u x * star (derivLeft Z₁ v x))
      simp only [norm_mul, norm_star] at t1 t2 t3
      linarith
    calc _ ≤ _ := htri
      _ ≤ (C₁ * (z.im : ℝ) ^ (-(N : ℤ))) * C₂ + (C₃ * (z.im : ℝ) ^ (-(N : ℤ))) * C₄ +
            (C₅ * (z.im : ℝ) ^ (-(N : ℤ))) * C₆ + (C₇ * (z.im : ℝ) ^ (-(N : ℤ))) * C₈ := by
          gcongr
      _ = (C₁ * C₂ + C₃ * C₄ + C₅ * C₆ + C₇ * C₈) * (z.im : ℝ) ^ (-(N : ℤ)) := by ring
  | _ :: _ :: _ :: _ => simp at hw

private lemma integrable_iterDeriv_mul_star_spec (inp : PublishedAutomorphicInputs)
    {G : PhaseSpaceX → ℂ} (hG : RapidDecay2 G) (w : List ChevalleyDir) (hw : w.length ≤ 2)
    (d : ℤ) (σ : inp.SpecIdx d) :
    Integrable (fun x => iterDerivLeft w G x * star (inp.specFun d σ x)) liouvilleMeasure := by
  haveI : IsFiniteMeasure liouvilleMeasure := isFiniteMeasure_liouvilleMeasure
  have hsm_w : IsSmoothOnX (iterDerivLeft w G) := by
    induction w with
    | nil => exact hG.1
    | cons Z r ih => exact RealHaarMeasure.isSmoothOnX_derivLeft Z (ih (by simp at hw; omega))
  have hcont : Continuous (fun x => iterDerivLeft w G x * star (inp.specFun d σ x)) :=
    (RealHaarMeasure.continuous_of_isSmoothOnX hsm_w).mul
      (RealHaarMeasure.continuous_of_isSmoothOnX (inp.specFun_smooth d σ)).star
  obtain ⟨N, Cσ, hCσ, hσ⟩ := inp.specFun_poly_growth d σ
  obtain ⟨CG, hCG, hGd⟩ := hG.2 w N hw
  refine Integrable.of_bound hcont.aestronglyMeasurable (CG * Cσ)
    (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨z, θ, _, hz, rfl⟩ := exists_fd_rep x
  rw [norm_mul, norm_star]
  have h1 := hGd z θ hz
  have h2 := hσ z θ hz
  have hy_pos : (0 : ℝ) < (z.im : ℝ) := z.im_pos
  have hcancel : (z.im : ℝ) ^ (-(N : ℤ)) * (z.im : ℝ) ^ N = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hy_pos N).ne']
  calc ‖iterDerivLeft w G (projX (iwasawaRaw z θ))‖ * ‖inp.specFun d σ (projX (iwasawaRaw z θ))‖
      ≤ (CG * (z.im : ℝ) ^ (-(N : ℤ))) * (Cσ * (z.im : ℝ) ^ N) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = CG * Cσ * ((z.im : ℝ) ^ (-(N : ℤ)) * (z.im : ℝ) ^ N) := by ring
    _ = CG * Cσ := by rw [hcancel, mul_one]

private lemma integrable_casimir_mul_star_spec (inp : PublishedAutomorphicInputs)
    {G : PhaseSpaceX → ℂ} (hG : RapidDecay2 G) (d : ℤ) (σ : inp.SpecIdx d) :
    Integrable (fun x => casimirOmega G x * star (inp.specFun d σ x)) liouvilleMeasure := by
  have hHH := integrable_iterDeriv_mul_star_spec inp hG [.H, .H] (by simp) d σ
  have hEE := integrable_iterDeriv_mul_star_spec inp hG [.E, .EMinus] (by simp) d σ
  have hEmE := integrable_iterDeriv_mul_star_spec inp hG [.EMinus, .E] (by simp) d σ
  have heq : (fun x => casimirOmega G x * star (inp.specFun d σ x)) =
      fun x => -(((1 / 4 : ℝ) : ℂ) * (iterDerivLeft [.H, .H] G x * star (inp.specFun d σ x))) -
        ((1 / 2 : ℝ) : ℂ) * (iterDerivLeft [.E, .EMinus] G x * star (inp.specFun d σ x) +
          iterDerivLeft [.EMinus, .E] G x * star (inp.specFun d σ x)) := by
    ext x
    simp only [casimirOmega, iterDerivLeft]
    ring
  rw [heq]
  exact ((hHH.const_mul _).neg).sub ((hEE.add hEmE).const_mul _)

theorem maass_triple_integrable_proved (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (d k : ℤ) (σ : inp.SpecIdx d) :
    Integrable (fun x => φ.psiFun k x * star (φ.psiFun (k + d) x) * star (inp.specFun d σ x))
      liouvilleMeasure :=
  integrable_iterDeriv_mul_star_spec inp
    (rapidDecay2_mul_star ⟨φ.psiFun_smooth k, inp.maass_rapid_decay φ k⟩
      ⟨φ.psiFun_smooth (k + d), inp.maass_rapid_decay φ (k + d)⟩)
    [] (by simp) d σ

theorem maass_casimir_triple_integrable_proved (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (d k : ℤ) (σ : inp.SpecIdx d) :
    Integrable (fun x => casimirOmega (fun y => φ.psiFun k y * star (φ.psiFun (k + d) y)) x *
      star (inp.specFun d σ x)) liouvilleMeasure :=
  integrable_casimir_mul_star_spec inp
    (rapidDecay2_mul_star ⟨φ.psiFun_smooth k, inp.maass_rapid_decay φ k⟩
      ⟨φ.psiFun_smooth (k + d), inp.maass_rapid_decay φ (k + d)⟩) d σ

theorem holo_triple_integrable_proved (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (d : ℤ) (j : ℕ) (σ : inp.SpecIdx d) :
    Integrable (fun x => f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
      star (inp.specFun d σ x)) liouvilleMeasure :=
  integrable_iterDeriv_mul_star_spec inp
    (rapidDecay2_mul_star ⟨f.psiPlusFun_smooth j, inp.holo_rapid_decay f j⟩
      ⟨f.psiPlusFun_smooth ((j : ℤ) + d).toNat, inp.holo_rapid_decay f ((j : ℤ) + d).toNat⟩)
    [] (by simp) d σ

theorem holo_casimir_triple_integrable_proved (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (d : ℤ) (j : ℕ) (σ : inp.SpecIdx d) :
    Integrable (fun x => casimirOmega (fun y => f.psiPlusFun j y *
      star (f.psiPlusFun ((j : ℤ) + d).toNat y)) x * star (inp.specFun d σ x)) liouvilleMeasure :=
  integrable_casimir_mul_star_spec inp
    (rapidDecay2_mul_star ⟨f.psiPlusFun_smooth j, inp.holo_rapid_decay f j⟩
      ⟨f.psiPlusFun_smooth ((j : ℤ) + d).toNat, inp.holo_rapid_decay f ((j : ℤ) + d).toNat⟩) d σ

/-! ## Part 4: Smooth cusp height & cutoff `cuspCutoff Y` (`Y ≥ 2`), and Casimir IBP for cusp forms -/

/-- Canonical cusp height `y_max(x)` on `X = PSL(2, ℤ) \ PSL(2, ℝ)`. -/
noncomputable def cuspHeight (x : PhaseSpaceX) : ℝ :=
  sSup {y : ℝ | ∃ (z : ℍ) (θ : ℝ), projX (iwasawaRaw z θ) = x ∧ y = z.im}

private lemma im_smul_SL2Z (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im = z.im / Complex.normSq (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
  have h := UpperHalfPlane.im_smul_eq_div_normSq (slZToSLR γ) z
  simpa [slZToSLR, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.coe_GLPos_coe_GL_coe_matrix] using h

private lemma im_smul_le_of_im_gt_one (γ : SL(2, ℤ)) {z : ℍ} (hz : 1 < z.im) :
    (γ • z).im ≤ z.im := by
  rw [im_smul_SL2Z]
  set c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hden_ge : (1 : ℝ) ≤ Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
    by_cases hc : c = 0
    · have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * d = 1 := by
        have h := γ.prop
        rw [Matrix.det_fin_two] at h
        change (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * d - (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * c = 1 at h
        rw [hc, mul_zero, sub_zero] at h
        exact h
      have hd1 : d ^ 2 = 1 := by
        have h1 : d ∣ 1 := ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, by linarith⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with hd | hd
        · rw [hd]; norm_num
        · rw [hd]; norm_num
      have hd_r : (d : ℝ) ^ 2 = 1 := by exact_mod_cast hd1
      simp only [hc, Int.cast_zero, zero_mul, zero_add, Complex.normSq_apply, Complex.intCast_re,
        Complex.intCast_im, ← sq]
      rw [hd_r]; norm_num
    · have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by
        have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
        exact_mod_cast this
      have him_eq : ((c : ℂ) * (z : ℂ) + (d : ℂ)).im = (c : ℝ) * z.im := by simp
      rw [Complex.normSq_apply, him_eq]
      have hsq : 1 ≤ ((c : ℝ) * z.im) ^ 2 := by
        have h1 : 1 ≤ |(c : ℝ) * z.im| := by
          rw [abs_mul, abs_of_pos z.im_pos]; nlinarith
        nlinarith [sq_abs ((c : ℝ) * z.im)]
      nlinarith [sq_nonneg (((c : ℂ) * (z : ℂ) + (d : ℂ)).re)]
  exact div_le_self z.im_pos.le hden_ge

private lemma im_smul_le_of_mem_fd (γ : SL(2, ℤ)) {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    (γ • z).im ≤ z.im := by
  rw [im_smul_SL2Z]
  set c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hden_ge : (1 : ℝ) ≤ Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
    by_cases hc : c = 0
    · have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * d = 1 := by
        have h := γ.prop
        rw [Matrix.det_fin_two] at h
        change (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * d - (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * c = 1 at h
        rw [hc, mul_zero, sub_zero] at h
        exact h
      have hd1 : d ^ 2 = 1 := by
        have h1 : d ∣ 1 := ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, by linarith⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with hd | hd
        · rw [hd]; norm_num
        · rw [hd]; norm_num
      have hd_r : (d : ℝ) ^ 2 = 1 := by exact_mod_cast hd1
      simp only [hc, Int.cast_zero, zero_mul, zero_add, Complex.normSq_apply, Complex.intCast_re,
        Complex.intCast_im, ← sq]
      rw [hd_r]; norm_num
    · have hc_ge : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ c ^ 2 := by nlinarith [Int.one_le_abs hc, sq_abs c]
        exact_mod_cast this
      have hnorm : (1 : ℝ) ≤ z.re ^ 2 + z.im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using hz.1
      have hre : |z.re| ≤ 1 / 2 := hz.2
      have hexp : Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) =
          (c : ℝ) ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * (c : ℝ) * (d : ℝ) * z.re + (d : ℝ) ^ 2 := by
        simp [Complex.normSq_apply]; ring
      rw [hexp]
      have hmid : -( |(c : ℝ)| * |(d : ℝ)| ) ≤ 2 * (c : ℝ) * (d : ℝ) * z.re := by
        have hcd_nn : 0 ≤ |(c : ℝ)| * |(d : ℝ)| := by positivity
        have h1 : |2 * (c : ℝ) * (d : ℝ) * z.re| ≤ |(c : ℝ)| * |(d : ℝ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2 : 2 * |(c : ℝ)| * |(d : ℝ)| * |z.re| = (|(c : ℝ)| * |(d : ℝ)|) * (2 * |z.re|) := by ring
          rw [h2]
          nlinarith
        linarith [neg_abs_le (2 * (c : ℝ) * (d : ℝ) * z.re)]
      have hcd_int : (1 : ℝ) ≤ (c : ℝ) ^ 2 + (d : ℝ) ^ 2 - |(c : ℝ)| * |(d : ℝ)| := by
        by_cases hd : d = 0
        · rw [hd]; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero, abs_zero, mul_zero, sub_zero]; exact hc_ge
        · have hd_ge : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
          have hc_abs : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
          have hsq2 : 0 ≤ (|(c : ℝ)| - |(d : ℝ)|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (c : ℝ), sq_abs (d : ℝ)]
      nlinarith
  exact div_le_self z.im_pos.le hden_ge

private lemma cuspHeight_eq_of_forall_le {z : ℍ} {θ : ℝ}
    (hle : ∀ γ : SL(2, ℤ), (γ • z).im ≤ z.im) :
    cuspHeight (projX (iwasawaRaw z θ)) = z.im := by
  unfold cuspHeight
  apply le_antisymm
  · refine csSup_le ⟨z.im, z, θ, rfl, rfl⟩ ?_
    rintro y ⟨z', θ', hproj, rfl⟩
    obtain ⟨γ, hγ⟩ := eqvGen_gammaLeftRel_iff.mp hproj.symm
    have hz' : z' = γ • z := by
      have h1 := congrArg (fun g => (RealHaarMeasure.iwasawaInv g).1) hγ
      simpa [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw] using h1.symm
    rw [hz']; exact hle γ
  · refine le_csSup ?_ ⟨z, θ, rfl, rfl⟩
    refine ⟨z.im, ?_⟩
    rintro y ⟨z', θ', hproj, rfl⟩
    obtain ⟨γ, hγ⟩ := eqvGen_gammaLeftRel_iff.mp hproj.symm
    have hz' : z' = γ • z := by
      have h1 := congrArg (fun g => (RealHaarMeasure.iwasawaInv g).1) hγ
      simpa [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw] using h1.symm
    rw [hz']; exact hle γ

private lemma cuspHeight_of_im_gt_one {z : ℍ} (hz : 1 < z.im) (θ : ℝ) :
    cuspHeight (projX (iwasawaRaw z θ)) = z.im :=
  cuspHeight_eq_of_forall_le (fun γ => im_smul_le_of_im_gt_one γ hz)

private lemma cuspHeight_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) (θ : ℝ) :
    cuspHeight (projX (iwasawaRaw z θ)) = z.im :=
  cuspHeight_eq_of_forall_le (fun γ => im_smul_le_of_mem_fd γ hz)

private lemma im_le_cuspHeight (z : ℍ) (θ : ℝ) :
    z.im ≤ cuspHeight (projX (iwasawaRaw z θ)) := by
  obtain ⟨z₀, θ₀, hz₀, _, hrep⟩ := exists_fd_rep (projX (iwasawaRaw z θ))
  rw [← hrep, cuspHeight_of_mem_fd hz₀ θ₀]
  obtain ⟨γ, hγ⟩ := eqvGen_gammaLeftRel_iff.mp hrep
  have hz_eq : z = γ • z₀ := by
    have h1 := congrArg (fun g => (RealHaarMeasure.iwasawaInv g).1) hγ
    simpa [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw] using h1.symm
  rw [hz_eq]; exact im_smul_le_of_mem_fd γ hz₀

private lemma cuspHeight_ge_half (x : PhaseSpaceX) : (1 / 2 : ℝ) ≤ cuspHeight x := by
  obtain ⟨z, θ, hz, him, rfl⟩ := exists_fd_rep x
  rw [cuspHeight_of_mem_fd hz θ]; exact him

private lemma im_smul_le_cuspHeight (γ : SL(2, ℤ)) (z : ℍ) (θ : ℝ) :
    (γ • z).im ≤ cuspHeight (projX (iwasawaRaw z θ)) := by
  let g' : GroupG := toG (slZToSLR γ) * iwasawaRaw z θ
  have hproj : projX g' = projX (iwasawaRaw z θ) := projX_mul_gamma γ _
  have hz' : (RealHaarMeasure.iwasawaInv g').1 = γ • z := by
    rw [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw]
  rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
  have hg'_eq : iwasawaRaw (γ • z) θ' = g' := by
    have h1 : iwasawaG (γ • z) (θ' : AddCircle Real.pi) =
        iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by
      rw [hz', hθ']
    simpa [iwasawaG] using h1.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
  rw [← hproj, ← hg'_eq]
  exact im_le_cuspHeight (γ • z) θ'

private lemma cuspHeight_lt_local {z₀ : ℍ} (θ₀ : ℝ)
    (h0 : cuspHeight (projX (iwasawaRaw z₀ θ₀)) < 3 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (θ : ℝ),
      ‖(z : ℂ) - (z₀ : ℂ)‖ < δ → cuspHeight (projX (iwasawaRaw z θ)) < 3 / 2 := by
  let ε : ℝ := min (z₀.im / 2) 1
  have hε : 0 < ε := lt_min (half_pos z₀.im_pos) one_pos
  let Mc : ℕ := Nat.ceil (2 * (z₀.im + 2) / z₀.im) + 1
  let Md : ℕ := Nat.ceil ((Mc : ℝ) * (‖(z₀ : ℂ)‖ + 1) + (z₀.im + 2)) + 1
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(Mc : ℤ)) (Mc : ℤ) ×ˢ Finset.Icc (-(Md : ℤ)) (Md : ℤ)
  classical
  let good : Finset (ℤ × ℤ) :=
    box.filter (fun p => ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = p.1 ∧
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.2)
  have hbox_lt : ∀ p ∈ good,
      z₀.im / Complex.normSq ((p.1 : ℂ) * (z₀ : ℂ) + (p.2 : ℂ)) < 3 / 2 := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨γ, h10, h11⟩
    have hle := im_smul_le_cuspHeight γ z₀ θ₀
    rw [im_smul_SL2Z, h10, h11] at hle
    linarith
  have hbox_ne : ∀ p ∈ good, (p.1 : ℂ) * (z₀ : ℂ) + (p.2 : ℂ) ≠ 0 := by
    intro p hp hz
    rcases (Finset.mem_filter.mp hp).2 with ⟨γ, h10, h11⟩
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p.2 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * p.1 = 1 := by
      have := γ.prop; rwa [Matrix.det_fin_two, h10, h11] at this
    have him : (p.1 : ℝ) * z₀.im = 0 := by
      have := congrArg Complex.im hz; simpa using this
    have hp1 : p.1 = 0 := by
      have : (p.1 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right z₀.im_pos.ne'
      exact_mod_cast this
    have hp2 : p.2 = 0 := by
      have := congrArg Complex.re hz; simp [hp1] at this; exact_mod_cast this
    simp [hp1, hp2] at hdet
  have hbox_open : ∀ p ∈ good, ∃ δp : ℝ, 0 < δp ∧ ∀ z : ℍ, ‖(z : ℂ) - (z₀ : ℂ)‖ < δp →
      z.im / Complex.normSq ((p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)) < 3 / 2 := by
    intro p hp
    let gfun : ℂ → ℝ := fun w => w.im / Complex.normSq ((p.1 : ℂ) * w + (p.2 : ℂ))
    have hcont : ContinuousAt gfun (z₀ : ℂ) := by
      refine ContinuousAt.div Complex.continuous_im.continuousAt ?_ ?_
      · exact (Complex.continuous_normSq.comp (by fun_prop : Continuous fun w : ℂ => (p.1 : ℂ) * w + (p.2 : ℂ))).continuousAt
      · exact (Complex.normSq_pos.mpr (hbox_ne p hp)).ne'
    have hlt0 : gfun (z₀ : ℂ) < 3 / 2 := hbox_lt p hp
    have hnhds : {w : ℂ | gfun w < 3 / 2} ∈ 𝓝 (z₀ : ℂ) :=
      hcont.preimage_mem_nhds (Iio_mem_nhds hlt0)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨δp, hδp, hsub⟩
    exact ⟨δp, hδp, fun z hz => hsub (by rwa [Metric.mem_ball, dist_eq_norm])⟩
  choose δp hδp_pos hδp_lt using fun p : {q // q ∈ good} => hbox_open p.1 p.2
  have hgood_ne : good.attach.Nonempty := by
    refine ⟨⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, 1, by simp, by simp⟩⟩,
      Finset.mem_attach _ _⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have hMd1 : (1 : ℕ) ≤ Md := by dsimp [Md]; omega
      omega
  let δ : ℝ := min ε (good.attach.inf' hgood_ne δp)
  have hδ_pos : 0 < δ := by
    refine lt_min hε ?_
    obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_inf' hgood_ne δp
    rw [hp_eq]; exact hδp_pos p
  refine ⟨δ, hδ_pos, fun z θ hz => ?_⟩
  have hz_ε : ‖(z : ℂ) - (z₀ : ℂ)‖ < ε := lt_of_lt_of_le hz (min_le_left _ _)
  have him_lo : z₀.im / 2 < z.im := by
    have h1 : |z.im - z₀.im| ≤ ‖(z : ℂ) - (z₀ : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((z : ℂ) - (z₀ : ℂ))
    have h2 : ε ≤ z₀.im / 2 := min_le_left _ _
    have h3 : |z.im - z₀.im| < z₀.im / 2 := lt_of_le_of_lt h1 (lt_of_lt_of_le hz_ε h2)
    linarith [(abs_lt.mp h3).1]
  have him_hi : z.im < z₀.im + 1 := by
    have h1 : |z.im - z₀.im| ≤ ‖(z : ℂ) - (z₀ : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((z : ℂ) - (z₀ : ℂ))
    have h2 : ε ≤ 1 := min_le_right _ _
    have h3 : |z.im - z₀.im| < 1 := lt_of_le_of_lt h1 (lt_of_lt_of_le hz_ε h2)
    linarith [(abs_lt.mp h3).2]
  have hnorm_hi : ‖(z : ℂ)‖ ≤ ‖(z₀ : ℂ)‖ + 1 := by
    have h1 : ‖(z : ℂ)‖ - ‖(z₀ : ℂ)‖ ≤ ‖(z : ℂ) - (z₀ : ℂ)‖ := norm_sub_norm_le _ _
    have h2 : ε ≤ 1 := min_le_right _ _
    linarith
  -- Every `SL(2, ℤ)` translate of `z` has imaginary part `< 3 / 2` (in fact bounded away from `3/2`,
  -- and we evaluate `cuspHeight` at the `fd` representative `γ₀ • z`!)
  obtain ⟨γ₀, hγ₀⟩ := ModularGroup.exists_smul_mem_fd z
  let g' : GroupG := toG (slZToSLR γ₀) * iwasawaRaw z θ
  have hproj : projX g' = projX (iwasawaRaw z θ) := projX_mul_gamma γ₀ _
  have hz' : (RealHaarMeasure.iwasawaInv g').1 = γ₀ • z := by
    rw [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw]
  rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
  have hg'_eq : iwasawaRaw (γ₀ • z) θ' = g' := by
    have h1 : iwasawaG (γ₀ • z) (θ' : AddCircle Real.pi) =
        iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by
      rw [hz', hθ']
    simpa [iwasawaG] using h1.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
  rw [← hproj, ← hg'_eq, cuspHeight_of_mem_fd hγ₀ θ', im_smul_SL2Z]
  set c : ℤ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d : ℤ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  by_cases hmem : (c, d) ∈ good
  · have hδ_le : δ ≤ δp ⟨(c, d), hmem⟩ :=
      (min_le_right _ _).trans (Finset.inf'_le δp (Finset.mem_attach good ⟨(c, d), hmem⟩))
    exact hδp_lt ⟨(c, d), hmem⟩ z (lt_of_lt_of_le hz hδ_le)
  · have hnotbox : (c, d) ∉ box := fun h => hmem (Finset.mem_filter.mpr ⟨h, γ₀, rfl, rfl⟩)
    have hden_big : z₀.im + 2 ≤ ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ := by
      by_cases hc : |(c : ℝ)| > (Mc : ℝ)
      · have him_c : |(c : ℝ)| * z.im ≤ ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ := by
          have h1 := Complex.abs_im_le_norm ((c : ℂ) * (z : ℂ) + (d : ℂ))
          have h2 : ((c : ℂ) * (z : ℂ) + (d : ℂ)).im = (c : ℝ) * z.im := by simp
          rw [h2, abs_mul, abs_of_pos z.im_pos] at h1; exact h1
        have hMc : 2 * (z₀.im + 2) / z₀.im ≤ (Mc : ℝ) := by
          have := Nat.le_ceil (2 * (z₀.im + 2) / z₀.im)
          dsimp [Mc]; push_cast; linarith
        have hmul : z₀.im + 2 ≤ (Mc : ℝ) * (z₀.im / 2) := by
          have hne : z₀.im ≠ 0 := z₀.im_pos.ne'
          calc z₀.im + 2 = (2 * (z₀.im + 2) / z₀.im) * (z₀.im / 2) := by field_simp
            _ ≤ (Mc : ℝ) * (z₀.im / 2) := mul_le_mul_of_nonneg_right hMc (by positivity)
        have hmul2 : (Mc : ℝ) * (z₀.im / 2) ≤ |(c : ℝ)| * z.im :=
          mul_le_mul hc.le him_lo.le (by positivity) (by positivity)
        linarith
      · push_neg at hc
        have hc_int : -(Mc : ℤ) ≤ c ∧ c ≤ (Mc : ℤ) := by
          have h1 : |c| ≤ (Mc : ℤ) := by exact_mod_cast hc
          exact abs_le.mp h1
        have hd_big : (Md : ℝ) < |(d : ℝ)| := by
          by_contra hd
          push_neg at hd
          have hd_int : -(Md : ℤ) ≤ d ∧ d ≤ (Md : ℤ) := by
            have h1 : |d| ≤ (Md : ℤ) := by exact_mod_cast hd
            exact abs_le.mp h1
          exact hnotbox (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hc_int, Finset.mem_Icc.mpr hd_int⟩)
        have hMd : (Mc : ℝ) * (‖(z₀ : ℂ)‖ + 1) + (z₀.im + 2) ≤ (Md : ℝ) := by
          have := Nat.le_ceil ((Mc : ℝ) * (‖(z₀ : ℂ)‖ + 1) + (z₀.im + 2))
          dsimp [Md]; push_cast; linarith
        have hrev : |(d : ℝ)| - |(c : ℝ)| * ‖(z : ℂ)‖ ≤ ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ := by
          have h1 := norm_sub_norm_le (d : ℂ) (-((c : ℂ) * (z : ℂ)))
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul] at h1
          simpa only [Complex.norm_intCast, Int.cast_abs] using h1
        have hcz : |(c : ℝ)| * ‖(z : ℂ)‖ ≤ (Mc : ℝ) * (‖(z₀ : ℂ)‖ + 1) :=
          mul_le_mul hc hnorm_hi (norm_nonneg _) (by positivity)
        linarith
    have hnsq : 2 * z.im ≤ Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
      rw [Complex.normSq_eq_norm_sq]
      have h2 : (2 : ℝ) ≤ z₀.im + 2 := by linarith [z₀.im_pos]
      nlinarith [z.im_pos]
    have hdiv : z.im / Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith [z.im_pos]) (by norm_num)]
      linarith
    linarith

/-- Smooth cusp cutoff `χ_Y(x) = 1 - smoothTransition ((cuspHeight x - Y) / Y)` for `Y ≥ 2`. -/
noncomputable def cuspCutoff (Y : ℝ) (x : PhaseSpaceX) : ℂ :=
  ((1 - Real.smoothTransition ((cuspHeight x - Y) / Y) : ℝ) : ℂ)

private lemma isSmoothOnX_cuspCutoff {Y : ℝ} (hY : 2 ≤ Y) : IsSmoothOnX (cuspCutoff Y) := by
  intro p₀ hp₀
  have hp₀_pos : 0 < p₀.2.1 := hp₀
  let z₀ : ℍ := ⟨⟨p₀.1, p₀.2.1⟩, hp₀_pos⟩
  by_cases hlt : cuspHeight (projX (iwasawaRaw z₀ p₀.2.2)) < 3 / 2
  · obtain ⟨δ, hδ, hloc⟩ := cuspHeight_lt_local p₀.2.2 hlt
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧
        ‖((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) - (z₀ : ℂ)‖ < δ} := by
      refine IsOpen.inter (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)) ?_
      have hcont : Continuous (fun q : ℝ × ℝ × ℝ =>
          ‖((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) - (z₀ : ℂ)‖) := by fun_prop
      exact isOpen_lt hcont continuous_const
    have hp₀_mem : p₀ ∈ {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧
        ‖((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) - (z₀ : ℂ)‖ < δ} := by
      refine ⟨hp₀_pos, ?_⟩
      have hz₀_eq : ((p₀.1 : ℂ) + (p₀.2.1 : ℂ) * Complex.I) = (z₀ : ℂ) := by
        apply Complex.ext <;> simp [z₀]
      rw [hz₀_eq, sub_self, norm_zero]; exact hδ
    have hev : iwasawaPullback (cuspCutoff Y) =ᶠ[𝓝 p₀] fun _ => (1 : ℂ) := by
      filter_upwards [hopen.mem_nhds hp₀_mem] with q hq
      unfold iwasawaPullback cuspCutoff
      rw [dif_pos hq.1]
      have hzq : ‖((⟨⟨q.1, q.2.1⟩, hq.1⟩ : ℍ) : ℂ) - (z₀ : ℂ)‖ < δ := by
        have heq : (((⟨⟨q.1, q.2.1⟩, hq.1⟩ : ℍ) : ℂ)) = (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [heq]; exact hq.2
      have hch := hloc ⟨⟨q.1, q.2.1⟩, hq.1⟩ q.2.2 hzq
      have hnonpos : (cuspHeight (projX (iwasawaRaw ⟨⟨q.1, q.2.1⟩, hq.1⟩ q.2.2)) - Y) / Y ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos hnonpos]; simp
    exact (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq hev |>.contDiffWithinAt
  · push_neg at hlt
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z₀
    have hγ_im : 1 < (γ • z₀).im := by
      let g' : GroupG := toG (slZToSLR γ) * iwasawaRaw z₀ p₀.2.2
      have hproj : projX g' = projX (iwasawaRaw z₀ p₀.2.2) := projX_mul_gamma γ _
      have hz' : (RealHaarMeasure.iwasawaInv g').1 = γ • z₀ := by
        rw [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw]
      rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
      have hg'_eq : iwasawaRaw (γ • z₀) θ' = g' := by
        have h1 : iwasawaG (γ • z₀) (θ' : AddCircle Real.pi) =
            iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by
          rw [hz', hθ']
        simpa [iwasawaG] using h1.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
      have hch : cuspHeight (projX (iwasawaRaw z₀ p₀.2.2)) = (γ • z₀).im := by
        rw [← hproj, ← hg'_eq, cuspHeight_of_mem_fd hγ θ']
      linarith
    set c : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
    set d : ℝ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
    let imFn : ℝ × ℝ × ℝ → ℝ := fun q =>
      q.2.1 / ((c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2)
    have himFn_eq : ∀ (q : ℝ × ℝ × ℝ) (hq : 0 < q.2.1),
        (γ • (⟨⟨q.1, q.2.1⟩, hq⟩ : ℍ)).im = imFn q := fun q hq => by
      rw [im_smul_SL2Z]
      dsimp only [imFn, c, d]
      congr 1
      simp [Complex.normSq_apply]; ring
    have hden0_pos : 0 < (c * p₀.1 + d) ^ 2 + (c * p₀.2.1) ^ 2 := by
      have hne : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z₀ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) ≠ 0 := by
        intro hz
        have h1 := im_smul_SL2Z γ z₀
        rw [hz, map_zero, div_zero] at h1
        linarith [hγ_im]
      have hpos := Complex.normSq_pos.mpr hne
      simpa [Complex.normSq_apply, z₀, c, d, sq] using hpos
    have himFn_smooth : ContDiffAt ℝ ∞ imFn p₀ := by
      refine ContDiffAt.div (contDiffAt_fst.comp p₀ contDiffAt_snd) ?_ hden0_pos.ne'
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => c * q.1 + d) p₀ :=
        (contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const
      have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => c * q.2.1) p₀ :=
        contDiffAt_const.mul (contDiffAt_fst.comp p₀ contDiffAt_snd)
      exact (h1.pow 2).add (h2.pow 2)
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧
        0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2 ∧ 1 < imFn q} := by
      have hU1 : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have hU2 : IsOpen {q : ℝ × ℝ × ℝ | 0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      have hcont_im : ContinuousOn imFn {q : ℝ × ℝ × ℝ | 0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2} := by
        refine ContinuousOn.div (continuous_fst.comp continuous_snd).continuousOn
          (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2).continuousOn
          (fun q hq => hq.ne')
      have hU3 : IsOpen ({q : ℝ × ℝ × ℝ | 0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2} ∩
          imFn ⁻¹' Set.Ioi 1) := hcont_im.isOpen_inter_preimage hU2 isOpen_Ioi
      have heq : {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧
          0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2 ∧ 1 < imFn q} =
        {q : ℝ × ℝ × ℝ | 0 < q.2.1} ∩
          ({q : ℝ × ℝ × ℝ | 0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2} ∩ imFn ⁻¹' Set.Ioi 1) := by
        ext q; simp [and_assoc]
      rw [heq]; exact hU1.inter hU3
    have hp₀_mem : p₀ ∈ {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧
        0 < (c * q.1 + d) ^ 2 + (c * q.2.1) ^ 2 ∧ 1 < imFn q} :=
      ⟨hp₀_pos, hden0_pos, by rwa [← himFn_eq p₀ hp₀_pos]⟩
    have hev : iwasawaPullback (cuspCutoff Y) =ᶠ[𝓝 p₀]
        fun q => ((1 - Real.smoothTransition ((imFn q - Y) / Y) : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds hp₀_mem] with q hq
      unfold iwasawaPullback cuspCutoff
      rw [dif_pos hq.1]
      let zq : ℍ := ⟨⟨q.1, q.2.1⟩, hq.1⟩
      let g' : GroupG := toG (slZToSLR γ) * iwasawaRaw zq q.2.2
      have hproj : projX g' = projX (iwasawaRaw zq q.2.2) := projX_mul_gamma γ _
      have hz' : (RealHaarMeasure.iwasawaInv g').1 = γ • zq := by
        rw [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw]
      rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
      have hg'_eq : iwasawaRaw (γ • zq) θ' = g' := by
        have h1 : iwasawaG (γ • zq) (θ' : AddCircle Real.pi) =
            iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by
          rw [hz', hθ']
        simpa [iwasawaG] using h1.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
      have him_gt : 1 < (γ • zq).im := by rw [himFn_eq q hq.1]; exact hq.2.2
      have hch : cuspHeight (projX (iwasawaRaw zq q.2.2)) = imFn q := by
        rw [← hproj, ← hg'_eq, cuspHeight_of_im_gt_one him_gt θ', himFn_eq q hq.1]
      rw [hch]
    have hsm_rhs : ContDiffAt ℝ ∞
        (fun q => ((1 - Real.smoothTransition ((imFn q - Y) / Y) : ℝ) : ℂ)) p₀ := by
      have harg : ContDiffAt ℝ ∞ (fun q => (imFn q - Y) / Y) p₀ :=
        (himFn_smooth.sub contDiffAt_const).div_const Y
      have hst : ContDiffAt ℝ ∞ (fun q => 1 - Real.smoothTransition ((imFn q - Y) / Y)) p₀ :=
        contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp p₀ harg)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp p₀ hst
    exact (hsm_rhs.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma isClosed_cuspHeight_le {M : ℝ} (hM : 1 < M) :
    IsClosed {x : PhaseSpaceX | cuspHeight x ≤ M} := by
  rw [← isOpen_compl_iff]
  have hcompl : ({x : PhaseSpaceX | cuspHeight x ≤ M})ᶜ = {x : PhaseSpaceX | M < cuspHeight x} := by
    ext x; simp [not_le]
  rw [hcompl, isOpen_coinduced]
  have hpre : projX ⁻¹' {x : PhaseSpaceX | M < cuspHeight x} =
      ⋃ γ : SL(2, ℤ), {g : GroupG | M < (γ • (RealHaarMeasure.iwasawaInv g).1).im} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hgt
      obtain ⟨z, θ, hz_fd, _, hrep⟩ := exists_fd_rep (projX g)
      have hch : cuspHeight (projX g) = z.im := by rw [← hrep, cuspHeight_of_mem_fd hz_fd θ]
      obtain ⟨γ, hγ⟩ := eqvGen_gammaLeftRel_iff.mp hrep.symm
      have hz_eq : z = γ • (RealHaarMeasure.iwasawaInv g).1 := by
        have h1 := congrArg (fun u => (RealHaarMeasure.iwasawaInv u).1) hγ
        simpa [iwasawaInv_fst_mul_gamma, sl2ToUpper_iwasawaRaw] using h1.symm
      exact ⟨γ, by rwa [← hz_eq, ← hch]⟩
    · rintro ⟨γ, hγ⟩
      have hgt1 : 1 < (γ • (RealHaarMeasure.iwasawaInv g).1).im := lt_trans hM hγ
      let g' : GroupG := toG (slZToSLR γ) * g
      have hproj : projX g' = projX g := projX_mul_gamma γ g
      have hz' : (RealHaarMeasure.iwasawaInv g').1 = γ • (RealHaarMeasure.iwasawaInv g).1 :=
        iwasawaInv_fst_mul_gamma γ g
      rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
      have hg'_eq : iwasawaRaw (γ • (RealHaarMeasure.iwasawaInv g).1) θ' = g' := by
        have h1 : iwasawaG (γ • (RealHaarMeasure.iwasawaInv g).1) (θ' : AddCircle Real.pi) =
            iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by
          rw [hz', hθ']
        simpa [iwasawaG] using h1.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
      rw [← hproj, ← hg'_eq, cuspHeight_of_im_gt_one hgt1 θ']
      exact hγ
  rw [hpre]
  refine isOpen_iUnion fun γ => ?_
  have hcont : Continuous (fun g : GroupG => (γ • (RealHaarMeasure.iwasawaInv g).1).im) := by
    have hsm : Continuous (fun z : ℍ => (γ • z).im) := by
      have heq : (fun z : ℍ => (γ • z).im) =
          fun z : ℍ => z.im / Complex.normSq (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) +
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := funext (im_smul_SL2Z γ)
      rw [heq]
      refine UpperHalfPlane.continuous_im.div ?_ ?_
      · exact Complex.continuous_normSq.comp
          ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
      · intro z
        refine (Complex.normSq_pos.mpr ?_).ne'
        intro hz
        have hdet := γ.prop
        rw [Matrix.det_fin_two] at hdet
        have him : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * z.im = 0 := by
          have := congrArg Complex.im hz; simpa using this
        have h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
          have : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) = 0 :=
            (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
          exact_mod_cast this
        have h11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
          have := congrArg Complex.re hz; simp [h10] at this; exact_mod_cast this
        simp [h10, h11] at hdet
    exact hsm.comp (continuous_fst.comp RealHaarMeasure.continuous_iwasawaInv)
  exact isOpen_lt continuous_const hcont

private noncomputable def toUpperBox (q : ℝ × ℝ) : ℍ :=
  ⟨(q.1 : ℂ) + ((max (1 / 2 : ℝ) q.2 : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩

private lemma tsupport_cuspCutoff_compact {Y : ℝ} (hY : 2 ≤ Y) :
    ∃ K : Set PhaseSpaceX, IsCompact K ∧ IsClosed K ∧ tsupport (cuspCutoff Y) ⊆ K := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let S_box : Set (ℝ × ℝ) := Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (2 * Y)
  have hS_comp : IsCompact S_box := isCompact_Icc.prod isCompact_Icc
  have htoH_cont : Continuous toUpperBox := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun q : ℝ × ℝ => (q.1 : ℂ) + ((max (1 / 2 : ℝ) q.2 : ℝ) : ℂ) * Complex.I)
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.max continuous_snd)).mul continuous_const)
  have hcont_proj : Continuous (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) :=
    continuous_coinduced_rng.comp RealHaarMeasure.continuous_iwasawaG_pair
  let K : Set PhaseSpaceX := {x : PhaseSpaceX | cuspHeight x ≤ 2 * Y}
  have hK_closed : IsClosed K := isClosed_cuspHeight_le (by linarith)
  have hK_sub_im : K ⊆ (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) ''
      ((toUpperBox '' S_box) ×ˢ (Set.univ : Set (AddCircle Real.pi))) := by
    intro x hx
    obtain ⟨z, θ, hz_fd, hz_im, rfl⟩ := exists_fd_rep x
    have hch_eq : cuspHeight (projX (iwasawaRaw z θ)) = z.im := cuspHeight_of_mem_fd hz_fd θ
    have hz_le : z.im ≤ 2 * Y := hch_eq ▸ hx
    have hz_re : z.re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hz_fd.2
    have hz_mk : toUpperBox (z.re, z.im) = z := by
      apply UpperHalfPlane.ext; apply Complex.ext <;> simp [toUpperBox]
      linarith
    refine ⟨(z, (θ : AddCircle Real.pi)),
      ⟨⟨(z.re, z.im), ⟨hz_re, ⟨hz_im, hz_le⟩⟩, hz_mk⟩, Set.mem_univ _⟩, ?_⟩
    rfl
  have hK_comp : IsCompact K :=
    (((hS_comp.image htoH_cont).prod isCompact_univ).image hcont_proj).of_isClosed_subset hK_closed hK_sub_im
  refine ⟨K, hK_comp, hK_closed, closure_minimal ?_ hK_closed⟩
  intro x hx
  have hne : cuspCutoff Y x ≠ 0 := hx
  by_contra hgt
  have hgt' : 2 * Y < cuspHeight x := lt_of_not_ge hgt
  have hge1 : 1 ≤ (cuspHeight x - Y) / Y := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < Y)]; linarith
  have h0 : cuspCutoff Y x = 0 := by
    unfold cuspCutoff
    rw [Real.smoothTransition.one_of_one_le hge1]; simp
  exact hne h0

private lemma continuous_iwasawaInv_fst_mul_expDir (z : ℍ) (θ : ℝ) (Z : ChevalleyDir) :
    Continuous (fun s : ℝ => (RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z s)).1) := by
  let A₀ : SL(2, ℝ) := slN z.re * slA z.im z.im_pos * slK θ
  let expM : ChevalleyDir → ℝ → SL(2, ℝ)
    | .E, s => slN s
    | .EMinus, s => slExpEMinus s
    | .H, s => slExpH s
  have heq : ∀ s, iwasawaRaw z θ * expDirG Z s = toG (A₀ * expM Z s) :=
    fun s => by cases Z <;> rfl
  simp_rw [heq]
  refine (continuous_fst.comp RealHaarMeasure.continuous_iwasawaInv).comp
    (continuous_quotient_mk'.comp (continuous_const.mul ?_))
  cases Z <;> refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _ <;>
    fin_cases i <;> fin_cases j <;> simp [expM, slN, slExpEMinus, slExpH] <;> fun_prop

private lemma iwasawaInv_fst_mul_expDir_zero (z : ℍ) (θ : ℝ) (Z : ChevalleyDir) :
    (RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z 0)).1 = z := by
  have he0 : expDirG Z 0 = 1 := by
    cases Z
    · change toG (slN 0) = toG 1
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slN]
    · change toG (slExpEMinus 0) = toG 1
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slExpEMinus]
    · change toG (slExpH 0) = toG 1
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slExpH]
  rw [he0, mul_one, sl2ToUpper_iwasawaRaw]

private noncomputable def expChevalleySL2 : ChevalleyDir → ℝ → SL(2, ℝ)
  | .E, s => slN s
  | .EMinus, s => slExpEMinus s
  | .H, s => slExpH s

private noncomputable def cuspDenom (Z₁ Z₂ : ChevalleyDir) (θ s₁ s₂ : ℝ) : ℝ :=
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    ((slK θ * expChevalleySL2 Z₁ s₁ * expChevalleySL2 Z₂ s₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  B 1 0 ^ 2 + B 1 1 ^ 2

private lemma derivLeft_cuspCutoff_bounds :
    ∃ C_cut : ℝ, 0 < C_cut ∧ ∀ (Y : ℝ), 2 ≤ Y →
      (∀ (x : PhaseSpaceX), ‖cuspCutoff Y x‖ ≤ 1) ∧
      (∀ (x : PhaseSpaceX), cuspHeight x ≤ Y → cuspCutoff Y x = 1) ∧
      (∀ (Z : ChevalleyDir) (x : PhaseSpaceX),
        (cuspHeight x < Y ∨ 2 * Y < cuspHeight x → derivLeft Z (cuspCutoff Y) x = 0) ∧
        ‖derivLeft Z (cuspCutoff Y) x‖ ≤ C_cut) ∧
      (∀ (Z₁ Z₂ : ChevalleyDir) (x : PhaseSpaceX),
        (cuspHeight x < Y ∨ 2 * Y < cuspHeight x →
          derivLeft Z₁ (derivLeft Z₂ (cuspCutoff Y)) x = 0) ∧
        ‖derivLeft Z₁ (derivLeft Z₂ (cuspCutoff Y)) x‖ ≤ C_cut) := by
  -- Bounds on `deriv smoothTransition` and `deriv (deriv smoothTransition)` on `[0, 1]`
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hst1_cont : Continuous (deriv Real.smoothTransition) :=
    hst_cd.continuous_deriv (by simp)
  have hst2_cont : Continuous (deriv (deriv Real.smoothTransition)) :=
    (hst_cd.iterate_deriv 1).continuous_deriv (by simp)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hst1_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hst2_cont.continuousOn
  let M : ℝ := max 1 (max M₁ M₂)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hst1_all : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact ((Real.norm_eq_abs _).symm ▸ hM₁ t ht).trans
        ((le_max_left M₁ M₂).trans (le_max_right 1 _))
    · have h0 : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.mp ht with hlt | hgt
        · have hlt' : t < 0 := lt_of_not_ge hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [isOpen_Iio.mem_nhds hlt'] with u hu
            exact Real.smoothTransition.zero_of_nonpos hu.le
          exact hev.deriv_eq.trans (deriv_const t 0)
        · have hgt' : 1 < t := lt_of_not_ge hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt'] with u hu
            exact Real.smoothTransition.one_of_one_le hu.le
          exact hev.deriv_eq.trans (deriv_const t 1)
      rw [h0, abs_zero]; exact hM_pos.le
  have hst2_all : ∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ M := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact ((Real.norm_eq_abs _).symm ▸ hM₂ t ht).trans
        ((le_max_right M₁ M₂).trans (le_max_right 1 _))
    · have h0 : deriv (deriv Real.smoothTransition) t = 0 := by
        rcases not_and_or.mp ht with hlt | hgt
        · have hlt' : t < 0 := lt_of_not_ge hlt
          have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [isOpen_Iio.mem_nhds hlt'] with u hu
            have hev2 : Real.smoothTransition =ᶠ[𝓝 u] 0 := by
              filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
              exact Real.smoothTransition.zero_of_nonpos hv.le
            exact hev2.deriv_eq.trans (deriv_const u 0)
          exact hev.deriv_eq.trans (deriv_const t 0)
        · have hgt' : 1 < t := lt_of_not_ge hgt
          have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt'] with u hu
            have hev2 : Real.smoothTransition =ᶠ[𝓝 u] 1 := by
              filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
              exact Real.smoothTransition.one_of_one_le hv.le
            exact hev2.deriv_eq.trans (deriv_const u 1)
          exact hev.deriv_eq.trans (deriv_const t 0)
      rw [h0, abs_zero]; exact hM_pos.le
  -- Explicit denominator function `D := cuspDenom` (top-level def so `whnf` never unfolds matrix products)
  let expM := expChevalleySL2
  have htoG_expM : ∀ Z s, toG (expM Z s) = expDirG Z s := fun Z s => by cases Z <;> rfl
  let D := cuspDenom
  have hD_smooth : ∀ Z₁ Z₂, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2) := by
    intro Z₁ Z₂
    have hexp_sm : ∀ Z : ChevalleyDir, ∀ i j : Fin 2,
        ContDiff ℝ ∞ (fun s : ℝ => ((expM Z s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
      intro Z i j; cases Z <;> fin_cases i <;> fin_cases j <;> simp [expM, expChevalleySL2, slN, slExpEMinus, slExpH] <;>
        fun_prop
    have hK_sm : ∀ i j : Fin 2,
        ContDiff ℝ ∞ (fun θ : ℝ => ((slK θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [slK] <;> fun_prop
    -- `D Z₁ Z₂` is a polynomial in smooth entries of `slK θ`, `expM Z₁ s₁`, `expM Z₂ s₂`
    have hB_sm : ∀ i j : Fin 2,
        ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
          ((slK p.1 * expM Z₁ p.2.1 * expM Z₂ p.2.2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
      intro i j
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      refine ContDiff.add (ContDiff.mul ?_ ?_) (ContDiff.mul ?_ ?_)
      · exact ContDiff.add
          (ContDiff.mul ((hK_sm i 0).comp contDiff_fst) ((hexp_sm Z₁ 0 0).comp (contDiff_fst.comp contDiff_snd)))
          (ContDiff.mul ((hK_sm i 1).comp contDiff_fst) ((hexp_sm Z₁ 1 0).comp (contDiff_fst.comp contDiff_snd)))
      · exact (hexp_sm Z₂ 0 j).comp (contDiff_snd.comp contDiff_snd)
      · exact ContDiff.add
          (ContDiff.mul ((hK_sm i 0).comp contDiff_fst) ((hexp_sm Z₁ 0 1).comp (contDiff_fst.comp contDiff_snd)))
          (ContDiff.mul ((hK_sm i 1).comp contDiff_fst) ((hexp_sm Z₁ 1 1).comp (contDiff_fst.comp contDiff_snd)))
      · exact (hexp_sm Z₂ 1 j).comp (contDiff_snd.comp contDiff_snd)
    exact ((hB_sm 1 0).pow 2).add ((hB_sm 1 1).pow 2)
  have hD_zero : ∀ Z₁ Z₂ θ, D Z₁ Z₂ θ 0 0 = 1 := by
    intro Z₁ Z₂ θ
    have he1 : ∀ Z, expM Z 0 = 1 := fun Z => by
      cases Z <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [expM, expChevalleySL2, slN, slExpEMinus, slExpH]
    have hmul1 : slK θ * expM Z₁ 0 * expM Z₂ 0 = slK θ := by
      rw [he1 Z₁, he1 Z₂, mul_one, mul_one]
    dsimp only [D, cuspDenom]
    rw [hmul1]
    simp [slK, Real.sin_sq_add_cos_sq]
  have hD_per : ∀ Z₁ Z₂ θ s₁ s₂, D Z₁ Z₂ (θ + 2 * Real.pi) s₁ s₂ = D Z₁ Z₂ θ s₁ s₂ := by
    intro Z₁ Z₂ θ s₁ s₂
    have hKper : slK (θ + 2 * Real.pi) = slK θ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [slK, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [D, cuspDenom, hKper]
  have hD_cont1 : ∀ Z θ, Continuous (fun s : ℝ => D Z .E θ s 0) := fun Z θ =>
    (hD_smooth Z .E).continuous.comp
      (f := fun s : ℝ => (θ, s, (0 : ℝ)))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hD_cont2 : ∀ Z₁ Z₂ θ, Continuous (fun p : ℝ × ℝ => D Z₁ Z₂ θ p.1 p.2) := fun Z₁ Z₂ θ =>
    (hD_smooth Z₁ Z₂).continuous.comp
      (f := fun p : ℝ × ℝ => (θ, p.1, p.2))
      (continuous_const.prodMk continuous_id)
  -- Uniform bounds on first and second partial derivatives of `D Z₁ Z₂ θ` at `(0, 0)` over `θ ∈ [0, 2π]`
  let d1 : ChevalleyDir → ℝ → ℝ := fun Z θ => deriv (fun s => D Z .E θ s 0) 0
  let d2 : ChevalleyDir → ChevalleyDir → ℝ → ℝ := fun Z₁ Z₂ θ =>
    deriv (fun s₁ => deriv (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0) 0
  have hd1_cont : ∀ Z, Continuous (d1 Z) := fun Z => by
    -- `deriv (fun s => D Z .E θ s 0) 0` is a continuous function of `θ` via `fderiv`
    have hsm := hD_smooth Z .E
    have hfd : Continuous (fun θ : ℝ => fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z .E p.1 p.2.1 p.2.2) (θ, 0, 0) (0, 1, 0)) := by
      have hf := hsm.continuous_fderiv (by simp)
      exact (hf.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    refine hfd.congr fun θ => ?_
    have hhas := (hsm.differentiable (by simp) (θ, 0, 0)).hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ => (θ, s, (0 : ℝ))) (0, 1, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    exact (hhas.comp_hasDerivAt 0 hpath).deriv.symm
  have hd2_cont : ∀ Z₁ Z₂, Continuous (d2 Z₁ Z₂) := fun Z₁ Z₂ => by
    have hsm := hD_smooth Z₁ Z₂
    -- `fun (θ, s₁) => deriv (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0` is `C^∞`!
    let innerFn : ℝ × ℝ → ℝ := fun q =>
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2) (q.1, q.2, 0) (0, 0, 1)
    have hinner_eq : ∀ θ s₁, deriv (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0 = innerFn (θ, s₁) := fun θ s₁ => by
      have hhas := (hsm.differentiable (by simp) (θ, s₁, 0)).hasFDerivAt
      have hpath : HasDerivAt (fun s₂ : ℝ => (θ, s₁, s₂)) (0, 0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_const (0 : ℝ) s₁).prodMk (hasDerivAt_id (0 : ℝ)))
      exact (hhas.comp_hasDerivAt 0 hpath).deriv
    have hinner_sm : ContDiff ℝ ∞ innerFn := by
      have hf : ContDiff ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2)) :=
        hsm.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
      have hcomp : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
          fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2) (q.1, q.2, (0 : ℝ))) :=
        hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      exact hcomp.clm_apply contDiff_const
    have hfd2 : Continuous (fun θ : ℝ => fderiv ℝ innerFn (θ, 0) (0, 1)) := by
      have hf2 := hinner_sm.continuous_fderiv (by simp)
      exact (hf2.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    refine hfd2.congr fun θ => ?_
    have hhas2 := (hinner_sm.differentiable (by simp) (θ, 0)).hasFDerivAt
    have hpath2 : HasDerivAt (fun s₁ : ℝ => (θ, s₁)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ))
    have heq : (fun s₁ => deriv (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0) = fun s₁ => innerFn (θ, s₁) :=
      funext (hinner_eq θ)
    dsimp only [d2]
    rw [heq]
    exact (hhas2.comp_hasDerivAt 0 hpath2).deriv.symm
  have hd1_bdd : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ Z θ, |d1 Z θ| ≤ K₁ := by
    have hper : ∀ Z θ, d1 Z (θ + 2 * Real.pi) = d1 Z θ := fun Z θ => by
      dsimp only [d1]; simp_rw [hD_per]
    have hZ : ∀ Z : ChevalleyDir, ∃ K : ℝ, 0 < K ∧ ∀ θ, |d1 Z θ| ≤ K := fun Z => by
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
        (hd1_cont Z).continuousOn
      refine ⟨max 1 K, lt_of_lt_of_le one_pos (le_max_left _ _), fun θ => ?_⟩
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hfl := Int.floor_le (θ / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
        constructor
        · dsimp [θ', k]; nlinarith [mul_le_mul_of_nonneg_right hfl h2pi.le, div_mul_cancel₀ θ h2pi.ne']
        · dsimp [θ', k]; nlinarith [mul_lt_mul_of_pos_right hlt h2pi, div_mul_cancel₀ θ h2pi.ne']
      have hper_z : ∀ m : ℤ, d1 Z (θ' + (m : ℝ) * (2 * Real.pi)) = d1 Z θ' := fun m => by
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih => push_cast at ih ⊢; rw [show θ' + ((n : ℝ) + 1) * (2 * Real.pi) =
            (θ' + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, hper, ih]
        | pred n ih => push_cast at ih ⊢; rw [← hper, show θ' + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            θ' + (-(n : ℝ)) * (2 * Real.pi) by ring]; exact ih
      have hθ_eq : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
      rw [hθ_eq, hper_z k]
      exact ((Real.norm_eq_abs _).symm ▸ hK θ' hθ'_mem).trans (le_max_right _ _)
    obtain ⟨KE, hKE, hE⟩ := hZ .E
    obtain ⟨KM, hKM, hM'⟩ := hZ .EMinus
    obtain ⟨KH, hKH, hH⟩ := hZ .H
    refine ⟨max KE (max KM KH), lt_of_lt_of_le hKE (le_max_left _ _), fun Z θ => ?_⟩
    cases Z
    · exact (hE θ).trans (le_max_left _ _)
    · exact (hM' θ).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hH θ).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hd2_bdd : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ Z₁ Z₂ θ, |d2 Z₁ Z₂ θ| ≤ K₂ := by
    have hper : ∀ Z₁ Z₂ θ, d2 Z₁ Z₂ (θ + 2 * Real.pi) = d2 Z₁ Z₂ θ := fun Z₁ Z₂ θ => by
      dsimp only [d2]; simp_rw [hD_per]
    have hZ : ∀ Z₁ Z₂ : ChevalleyDir, ∃ K : ℝ, 0 < K ∧ ∀ θ, |d2 Z₁ Z₂ θ| ≤ K := fun Z₁ Z₂ => by
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
        (hd2_cont Z₁ Z₂).continuousOn
      refine ⟨max 1 K, lt_of_lt_of_le one_pos (le_max_left _ _), fun θ => ?_⟩
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hfl := Int.floor_le (θ / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
        constructor
        · dsimp [θ', k]; nlinarith [mul_le_mul_of_nonneg_right hfl h2pi.le, div_mul_cancel₀ θ h2pi.ne']
        · dsimp [θ', k]; nlinarith [mul_lt_mul_of_pos_right hlt h2pi, div_mul_cancel₀ θ h2pi.ne']
      have hper_z : ∀ m : ℤ, d2 Z₁ Z₂ (θ' + (m : ℝ) * (2 * Real.pi)) = d2 Z₁ Z₂ θ' := fun m => by
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih => push_cast at ih ⊢; rw [show θ' + ((n : ℝ) + 1) * (2 * Real.pi) =
            (θ' + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, hper, ih]
        | pred n ih => push_cast at ih ⊢; rw [← hper, show θ' + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
            θ' + (-(n : ℝ)) * (2 * Real.pi) by ring]; exact ih
      have hθ_eq : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
      rw [hθ_eq, hper_z k]
      exact ((Real.norm_eq_abs _).symm ▸ hK θ' hθ'_mem).trans (le_max_right _ _)
    choose KZ hKZ_pos hKZ_le using hZ
    let K₂ : ℝ := max (max (max (KZ .E .E) (KZ .E .EMinus)) (max (KZ .E .H) (KZ .EMinus .E)))
      (max (max (KZ .EMinus .EMinus) (KZ .EMinus .H)) (max (max (KZ .H .E) (KZ .H .EMinus)) (KZ .H .H)))
    have hK₂_pos : 0 < K₂ := lt_of_lt_of_le (hKZ_pos .E .E)
      (by dsimp [K₂]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    refine ⟨K₂, hK₂_pos, fun Z₁ Z₂ θ => (hKZ_le Z₁ Z₂ θ).trans ?_⟩
    cases Z₁ <;> cases Z₂ <;> dsimp [K₂] <;> simp only [le_max_iff, le_refl, true_or, or_true]
  obtain ⟨K₁, hK₁, hd1_le⟩ := hd1_bdd
  obtain ⟨K₂, hK₂, hd2_le⟩ := hd2_bdd
  -- Key height formula for `rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁ * expDirG Z₂ s₂)`
  have him_rightMul : ∀ (z : ℍ) (θ : ℝ) (Z₁ Z₂ : ChevalleyDir) (s₁ s₂ : ℝ),
      (RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z₁ s₁ * expDirG Z₂ s₂)).1.im =
        z.im / D Z₁ Z₂ θ s₁ s₂ := by
    intro z θ Z₁ Z₂ s₁ s₂
    rw [← htoG_expM Z₁ s₁, ← htoG_expM Z₂ s₂]
    let A : SL(2, ℝ) := slN z.re * slA z.im z.im_pos * slK θ * expM Z₁ s₁ * expM Z₂ s₂
    have hmul : iwasawaRaw z θ * toG (expM Z₁ s₁) * toG (expM Z₂ s₂) = toG A := rfl
    rw [hmul]
    change (RealHaarMeasure.sl2ToUpper A).im = z.im / D Z₁ Z₂ θ s₁ s₂
    have hA_im : (RealHaarMeasure.sl2ToUpper A).im =
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2)⁻¹ := rfl
    let B : SL(2, ℝ) := slK θ * expM Z₁ s₁ * expM Z₂ s₂
    have hA_eq : A = slN z.re * (slA z.im z.im_pos * B) := by dsimp [A, B]; group
    have hrow : ∀ j : Fin 2, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
        (Real.sqrt z.im)⁻¹ * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 j := fun j => by
      rw [hA_eq]
      change (((slN z.re : Matrix (Fin 2) (Fin 2) ℝ) *
        ((slA z.im z.im_pos : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ))) 1 j) = _
      fin_cases j <;> simp [slN, slA, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hA_im, hrow 0, hrow 1]
    have hsq : ((Real.sqrt z.im)⁻¹ * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
        ((Real.sqrt z.im)⁻¹ * (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 =
        (z.im)⁻¹ * D Z₁ Z₂ θ s₁ s₂ := by
      dsimp only [D, cuspDenom, B]
      rw [mul_pow, mul_pow, ← mul_add, inv_pow, Real.sq_sqrt z.im_pos.le]
    rw [hsq]
    have hy_ne : z.im ≠ 0 := z.im_pos.ne'
    have hD_pos : 0 < D Z₁ Z₂ θ s₁ s₂ := RealHaarMeasure.sl2_bottom_row_pos B
    field_simp [hy_ne, hD_pos.ne']
  -- Combine into uniform `C_cut`
  have he0_E : expDirG .E 0 = 1 := by
    change toG (slN 0) = toG 1
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [slN]
  let C_cut : ℝ := 8 * M * (K₁ ^ 2 + K₁ + K₂ + 1)
  have hC_cut : 0 < C_cut := by positivity
  refine ⟨C_cut, hC_cut, fun Y hY => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- `‖cuspCutoff Y x‖ ≤ 1`
    intro x
    unfold cuspCutoff
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg ((cuspHeight x - Y) / Y)
    have h1 := Real.smoothTransition.le_one ((cuspHeight x - Y) / Y)
    constructor <;> linarith
  · -- `cuspHeight x ≤ Y → cuspCutoff Y x = 1`
    intro x hx
    unfold cuspCutoff
    have hnonpos : (cuspHeight x - Y) / Y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos hnonpos]; simp
  · -- First derivative `derivLeft Z (cuspCutoff Y) x`
    intro Z x
    have hvan : cuspHeight x < Y ∨ 2 * Y < cuspHeight x → derivLeft Z (cuspCutoff Y) x = 0 := by
      intro hcase
      rcases hcase with hlt | hgt
      · -- Locally `cuspCutoff Y (rightMulX x (expDirG Z s)) = 1`
        by_cases h1 : cuspHeight x < 3 / 2
        · obtain ⟨z, θ, hz_fd, _, rfl⟩ := exists_fd_rep x
          obtain ⟨δ, hδ, hloc⟩ := cuspHeight_lt_local θ h1
          have hcont := continuous_iwasawaInv_fst_mul_expDir z θ Z
          have h0_eq := iwasawaInv_fst_mul_expDir_zero z θ Z
          have hnhds : {s : ℝ | ‖((RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z s)).1 : ℂ) - (z : ℂ)‖ < δ} ∈ 𝓝 (0 : ℝ) := by
            have hcont2 : Continuous (fun s : ℝ =>
                ‖((RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z s)).1 : ℂ) - (z : ℂ)‖) :=
              ((UpperHalfPlane.continuous_coe.comp hcont).sub continuous_const).norm
            exact (isOpen_lt hcont2 continuous_const).mem_nhds (by simp [h0_eq, hδ])
          have hev : (fun s : ℝ => cuspCutoff Y (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z s))) =ᶠ[𝓝 0]
              fun _ => (1 : ℂ) := by
            filter_upwards [hnhds] with s hs
            let g' := iwasawaRaw z θ * expDirG Z s
            rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
            have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
              have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                  iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
              simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
            change cuspCutoff Y (projX g') = 1
            rw [← hg'_eq]
            unfold cuspCutoff
            have hch := hloc (RealHaarMeasure.iwasawaInv g').1 θ' hs
            rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
            simp
          unfold derivLeft; exact hev.deriv_eq.trans (deriv_const 0 _)
        · push Not at h1
          obtain ⟨z, θ, hz_fd, _, rfl⟩ := exists_fd_rep x
          have hz_im : z.im = cuspHeight (projX (iwasawaRaw z θ)) := (cuspHeight_of_mem_fd hz_fd θ).symm
          have hD_cont : Continuous (fun s => D Z .E θ s 0) := hD_cont1 Z θ
          have hU : {s : ℝ | 1 < z.im / D Z .E θ s 0 ∧ z.im / D Z .E θ s 0 < Y} ∈ 𝓝 (0 : ℝ) := by
            have hD0 : D Z .E θ 0 0 = 1 := hD_zero Z .E θ
            have hcont_div : ContinuousAt (fun s => z.im / D Z .E θ s 0) 0 :=
              continuousAt_const.div hD_cont.continuousAt (by rw [hD0]; norm_num)
            have h1' : 1 < z.im / D Z .E θ 0 0 := by rw [hD0, div_one, hz_im]; linarith
            have h2' : z.im / D Z .E θ 0 0 < Y := by rw [hD0, div_one, hz_im]; exact hlt
            exact Filter.inter_mem (hcont_div.preimage_mem_nhds (Ioi_mem_nhds h1'))
              (hcont_div.preimage_mem_nhds (Iio_mem_nhds h2'))
          have hev : (fun s : ℝ => cuspCutoff Y (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z s))) =ᶠ[𝓝 0]
              fun _ => (1 : ℂ) := by
            filter_upwards [hU] with s hs
            let g' := iwasawaRaw z θ * expDirG Z s
            have him' : (RealHaarMeasure.iwasawaInv g').1.im = z.im / D Z .E θ s 0 := by
              have := him_rightMul z θ Z .E s 0
              simpa [g', he0_E, mul_one] using this
            rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
            have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
              have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                  iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
              simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
            change cuspCutoff Y (projX g') = 1
            rw [← hg'_eq]
            unfold cuspCutoff
            rw [cuspHeight_of_im_gt_one (him'.symm ▸ hs.1) θ', him',
              Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith))]
            simp
          unfold derivLeft; exact hev.deriv_eq.trans (deriv_const 0 _)
      · -- `2 * Y < cuspHeight x`: locally `cuspCutoff Y = 0`
        obtain ⟨z, θ, hz_fd, _, rfl⟩ := exists_fd_rep x
        have hz_im : z.im = cuspHeight (projX (iwasawaRaw z θ)) := (cuspHeight_of_mem_fd hz_fd θ).symm
        have hD_cont : Continuous (fun s => D Z .E θ s 0) := hD_cont1 Z θ
        have hU : {s : ℝ | 2 * Y < z.im / D Z .E θ s 0} ∈ 𝓝 (0 : ℝ) := by
          have hD0 : D Z .E θ 0 0 = 1 := hD_zero Z .E θ
          have hcont_div : ContinuousAt (fun s => z.im / D Z .E θ s 0) 0 :=
            continuousAt_const.div hD_cont.continuousAt (by rw [hD0]; norm_num)
          exact hcont_div.preimage_mem_nhds (Ioi_mem_nhds (by rw [hD0, div_one, hz_im]; exact hgt))
        have hev : (fun s : ℝ => cuspCutoff Y (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z s))) =ᶠ[𝓝 0]
            fun _ => (0 : ℂ) := by
          filter_upwards [hU] with s hs
          let g' := iwasawaRaw z θ * expDirG Z s
          have him' : (RealHaarMeasure.iwasawaInv g').1.im = z.im / D Z .E θ s 0 := by
            have := him_rightMul z θ Z .E s 0
            simpa [g', he0_E, mul_one] using this
          rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
          have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
            have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
            simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
          change cuspCutoff Y (projX g') = 0
          rw [← hg'_eq]
          unfold cuspCutoff
          have hgt1 : 1 < (RealHaarMeasure.iwasawaInv g').1.im := by rw [him']; linarith
          rw [cuspHeight_of_im_gt_one hgt1 θ', him',
            Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith : (0 : ℝ) < Y)]; linarith)]
          simp
        unfold derivLeft; exact hev.deriv_eq.trans (deriv_const 0 _)
    refine ⟨hvan, ?_⟩
    by_cases hmid : cuspHeight x < Y ∨ 2 * Y < cuspHeight x
    · rw [hvan hmid, norm_zero]; exact hC_cut.le
    · push Not at hmid
      obtain ⟨z, θ, hz_fd, _, rfl⟩ := exists_fd_rep x
      have hz_im : z.im = cuspHeight (projX (iwasawaRaw z θ)) := (cuspHeight_of_mem_fd hz_fd θ).symm
      have hD_cont : Continuous (fun s => D Z .E θ s 0) := hD_cont1 Z θ
      have hD0 : D Z .E θ 0 0 = 1 := hD_zero Z .E θ
      have hU : {s : ℝ | 1 < z.im / D Z .E θ s 0} ∈ 𝓝 (0 : ℝ) := by
        have hcont_div : ContinuousAt (fun s => z.im / D Z .E θ s 0) 0 :=
          continuousAt_const.div hD_cont.continuousAt (by rw [hD0]; norm_num)
        exact hcont_div.preimage_mem_nhds (Ioi_mem_nhds (by rw [hD0, div_one, hz_im]; linarith))
      have hev : (fun s : ℝ => cuspCutoff Y (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z s))) =ᶠ[𝓝 0]
          fun s => ((1 - Real.smoothTransition ((z.im / D Z .E θ s 0 - Y) / Y) : ℝ) : ℂ) := by
        filter_upwards [hU] with s hs
        let g' := iwasawaRaw z θ * expDirG Z s
        have him' : (RealHaarMeasure.iwasawaInv g').1.im = z.im / D Z .E θ s 0 := by
          have := him_rightMul z θ Z .E s 0
          simpa [g', he0_E, mul_one] using this
        rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
        have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
          have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
              iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
          simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
        change cuspCutoff Y (projX g') = _
        rw [← hg'_eq]; unfold cuspCutoff
        rw [cuspHeight_of_im_gt_one (him'.symm ▸ hs) θ', him']
      have hdD : HasDerivAt (fun s => D Z .E θ s 0) (d1 Z θ) 0 := by
        have hsm := hD_smooth Z .E
        have hhas := (hsm.differentiable (by simp) (θ, 0, 0)).hasFDerivAt
        have hpath : HasDerivAt (fun s : ℝ => (θ, s, (0 : ℝ))) (0, 1, 0) 0 :=
          (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
        have hcomp := hhas.comp_hasDerivAt 0 hpath
        have heq : (fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z .E p.1 p.2.1 p.2.2) (θ, 0, 0)) (0, 1, 0) = d1 Z θ :=
          hcomp.deriv.symm
        rw [← heq]
        exact hcomp
      have harg : HasDerivAt (fun s => (z.im / D Z .E θ s 0 - Y) / Y) (-(z.im / Y) * d1 Z θ) 0 := by
        have hdiv : HasDerivAt (fun s => z.im / D Z .E θ s 0) (-(z.im * d1 Z θ)) 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) z.im).div hdD (by rw [hD0]; norm_num)
          convert h1 using 1; rw [hD0]; ring
        have hsub := hdiv.sub_const Y
        convert hsub.div_const Y using 1; ring
      have hst : HasDerivAt (fun s => 1 - Real.smoothTransition ((z.im / D Z .E θ s 0 - Y) / Y))
          (-(deriv Real.smoothTransition ((z.im - Y) / Y) * (-(z.im / Y) * d1 Z θ))) 0 := by
        have h0 : (z.im / D Z .E θ 0 0 - Y) / Y = (z.im - Y) / Y := by rw [hD0, div_one]
        have hcomp : HasDerivAt (fun s => Real.smoothTransition ((z.im / D Z .E θ s 0 - Y) / Y))
            (deriv Real.smoothTransition ((z.im - Y) / Y) * (-(z.im / Y) * d1 Z θ)) 0 := by
          have hc := (hst_cd.differentiable (by simp) ((z.im / D Z .E θ 0 0 - Y) / Y)).hasDerivAt.comp 0 harg
          rw [h0] at hc; exact hc
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcomp
        rw [zero_sub] at hsub
        exact hsub
      have hderiv_val : derivLeft Z (cuspCutoff Y) (projX (iwasawaRaw z θ)) =
          ((deriv Real.smoothTransition ((z.im - Y) / Y) * (z.im / Y) * d1 Z θ : ℝ) : ℂ) := by
        unfold derivLeft
        rw [hev.deriv_eq]
        have hC := hst.ofReal_comp.deriv
        simpa [neg_mul, mul_neg, neg_neg, mul_assoc] using hC
      rw [hderiv_val, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hyY : |z.im / Y| ≤ 2 := by
        rw [abs_of_pos (div_pos z.im_pos (by linarith)), div_le_iff₀ (by linarith)]
        linarith [hmid.2]
      calc |deriv Real.smoothTransition ((z.im - Y) / Y)| * |z.im / Y| * |d1 Z θ|
          ≤ M * 2 * K₁ := by gcongr; exact hst1_all _; exact hd1_le Z θ
        _ ≤ C_cut := by dsimp [C_cut]; nlinarith [sq_nonneg K₁, hM_pos, hK₁, hK₂]
  · -- Second derivative `derivLeft Z₁ (derivLeft Z₂ (cuspCutoff Y)) x`
    intro Z₁ Z₂ x
    have hvan : cuspHeight x < Y ∨ 2 * Y < cuspHeight x →
        derivLeft Z₁ (derivLeft Z₂ (cuspCutoff Y)) x = 0 := by
      intro hcase
      -- Same locality: for small `s₁`, `rightMulX x (expDirG Z₁ s₁)` still satisfies `< Y` or `> 2*Y`!
      obtain ⟨z, θ, hz_fd, _, rfl⟩ := exists_fd_rep x
      rcases hcase with hlt | hgt
      · by_cases h1 : cuspHeight (projX (iwasawaRaw z θ)) < 3 / 2
        · obtain ⟨δ, hδ, hloc⟩ := cuspHeight_lt_local θ h1
          have hcont := continuous_iwasawaInv_fst_mul_expDir z θ Z₁
          have h0_eq := iwasawaInv_fst_mul_expDir_zero z θ Z₁
          have hnhds : {s₁ : ℝ | ‖((RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z₁ s₁)).1 : ℂ) - (z : ℂ)‖ < δ} ∈ 𝓝 (0 : ℝ) := by
            have hcont2 : Continuous (fun s₁ : ℝ =>
                ‖((RealHaarMeasure.iwasawaInv (iwasawaRaw z θ * expDirG Z₁ s₁)).1 : ℂ) - (z : ℂ)‖) :=
              ((UpperHalfPlane.continuous_coe.comp hcont).sub continuous_const).norm
            exact (isOpen_lt hcont2 continuous_const).mem_nhds (by simp [h0_eq, hδ])
          have hev : (fun s₁ : ℝ => derivLeft Z₂ (cuspCutoff Y) (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁))) =ᶠ[𝓝 0]
              fun _ => (0 : ℂ) := by
            filter_upwards [hnhds] with s₁ hs₁
            let g' := iwasawaRaw z θ * expDirG Z₁ s₁
            rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
            have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
              have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                  iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
              simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
            change derivLeft Z₂ (cuspCutoff Y) (projX g') = 0
            rw [← hg'_eq]
            have hch := hloc (RealHaarMeasure.iwasawaInv g').1 θ' hs₁
            -- Reuse first-derivative vanishing!
            have hlt' : cuspHeight (projX (iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ')) < Y := by linarith
            -- Direct local constancy around `g'`
            obtain ⟨δ', hδ', hloc'⟩ := cuspHeight_lt_local θ' hch
            have hcont' := continuous_iwasawaInv_fst_mul_expDir (RealHaarMeasure.iwasawaInv g').1 θ' Z₂
            have h0_eq' := iwasawaInv_fst_mul_expDir_zero (RealHaarMeasure.iwasawaInv g').1 θ' Z₂
            have hnhds' : {s₂ : ℝ | ‖((RealHaarMeasure.iwasawaInv (iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' * expDirG Z₂ s₂)).1 : ℂ) -
                ((RealHaarMeasure.iwasawaInv g').1 : ℂ)‖ < δ'} ∈ 𝓝 (0 : ℝ) := by
              have hcont2' : Continuous (fun s₂ : ℝ =>
                  ‖((RealHaarMeasure.iwasawaInv (iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' * expDirG Z₂ s₂)).1 : ℂ) -
                    ((RealHaarMeasure.iwasawaInv g').1 : ℂ)‖) :=
                ((UpperHalfPlane.continuous_coe.comp hcont').sub continuous_const).norm
              exact (isOpen_lt hcont2' continuous_const).mem_nhds (by simp [h0_eq', hδ'])
            have hev2 : (fun s₂ : ℝ => cuspCutoff Y (rightMulX (projX (iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ')) (expDirG Z₂ s₂))) =ᶠ[𝓝 0]
                fun _ => (1 : ℂ) := by
              filter_upwards [hnhds'] with s₂ hs₂
              let g'' := iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' * expDirG Z₂ s₂
              rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g'').2 with ⟨θ'', hθ''⟩
              have hg''_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g'').1 θ'' = g'' := by
                have h1'' : iwasawaG (RealHaarMeasure.iwasawaInv g'').1 (θ'' : AddCircle Real.pi) =
                    iwasawaG (RealHaarMeasure.iwasawaInv g'').1 (RealHaarMeasure.iwasawaInv g'').2 := by rw [hθ'']
                simpa [iwasawaG] using h1''.trans (RealHaarMeasure.iwasawaG_iwasawaInv g'')
              change cuspCutoff Y (projX g'') = 1
              rw [← hg''_eq]; unfold cuspCutoff
              have hch'' := hloc' (RealHaarMeasure.iwasawaInv g'').1 θ'' hs₂
              rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
              simp
            unfold derivLeft; exact hev2.deriv_eq.trans (deriv_const 0 _)
          unfold derivLeft; exact hev.deriv_eq.trans (deriv_const 0 _)
        · push Not at h1
          have hz_im : z.im = cuspHeight (projX (iwasawaRaw z θ)) := (cuspHeight_of_mem_fd hz_fd θ).symm
          have hD_cont2 : Continuous (fun p : ℝ × ℝ => D Z₁ Z₂ θ p.1 p.2) := hD_cont2 Z₁ Z₂ θ
          have hD0 : D Z₁ Z₂ θ 0 0 = 1 := hD_zero Z₁ Z₂ θ
          have hcont_div : ContinuousAt (fun p : ℝ × ℝ => z.im / D Z₁ Z₂ θ p.1 p.2) (0, 0) :=
            continuousAt_const.div hD_cont2.continuousAt (by rw [hD0]; norm_num)
          have hnhds2 : {p : ℝ × ℝ | 1 < z.im / D Z₁ Z₂ θ p.1 p.2 ∧ z.im / D Z₁ Z₂ θ p.1 p.2 < Y} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
            Filter.inter_mem
              (hcont_div.preimage_mem_nhds (Ioi_mem_nhds (by rw [hD0, div_one, hz_im]; linarith)))
              (hcont_div.preimage_mem_nhds (Iio_mem_nhds (by rw [hD0, div_one, hz_im]; exact hlt)))
          rw [nhds_prod_eq] at hnhds2
          rcases Filter.mem_prod_iff.mp hnhds2 with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
          have hev : (fun s₁ : ℝ => derivLeft Z₂ (cuspCutoff Y) (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁))) =ᶠ[𝓝 0]
              fun _ => (0 : ℂ) := by
            filter_upwards [hU₁] with s₁ hs₁
            have hev2 : (fun s₂ : ℝ => cuspCutoff Y (rightMulX (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁)) (expDirG Z₂ s₂))) =ᶠ[𝓝 0]
                fun _ => (1 : ℂ) := by
              filter_upwards [hU₂] with s₂ hs₂
              have hmem := hUsub (Set.mk_mem_prod hs₁ hs₂)
              let g' := iwasawaRaw z θ * expDirG Z₁ s₁ * expDirG Z₂ s₂
              have him' : (RealHaarMeasure.iwasawaInv g').1.im = z.im / D Z₁ Z₂ θ s₁ s₂ :=
                him_rightMul z θ Z₁ Z₂ s₁ s₂
              rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
              have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
                have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                    iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
                simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
              change cuspCutoff Y (projX g') = 1
              rw [← hg'_eq]; unfold cuspCutoff
              rw [cuspHeight_of_im_gt_one (him'.symm ▸ hmem.1) θ', him',
                Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hmem.2]) (by linarith))]
              simp
            unfold derivLeft; exact hev2.deriv_eq.trans (deriv_const 0 _)
          unfold derivLeft; exact hev.deriv_eq.trans (deriv_const 0 _)
      · have hz_im : z.im = cuspHeight (projX (iwasawaRaw z θ)) := (cuspHeight_of_mem_fd hz_fd θ).symm
        have hD_cont2 : Continuous (fun p : ℝ × ℝ => D Z₁ Z₂ θ p.1 p.2) := hD_cont2 Z₁ Z₂ θ
        have hD0 : D Z₁ Z₂ θ 0 0 = 1 := hD_zero Z₁ Z₂ θ
        have hcont_div : ContinuousAt (fun p : ℝ × ℝ => z.im / D Z₁ Z₂ θ p.1 p.2) (0, 0) :=
          continuousAt_const.div hD_cont2.continuousAt (by rw [hD0]; norm_num)
        have hnhds2 : {p : ℝ × ℝ | 2 * Y < z.im / D Z₁ Z₂ θ p.1 p.2} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
          hcont_div.preimage_mem_nhds (Ioi_mem_nhds (by rw [hD0, div_one, hz_im]; exact hgt))
        rw [nhds_prod_eq] at hnhds2
        rcases Filter.mem_prod_iff.mp hnhds2 with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
        have hev : (fun s₁ : ℝ => derivLeft Z₂ (cuspCutoff Y) (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁))) =ᶠ[𝓝 0]
            fun _ => (0 : ℂ) := by
          filter_upwards [hU₁] with s₁ hs₁
          have hev2 : (fun s₂ : ℝ => cuspCutoff Y (rightMulX (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁)) (expDirG Z₂ s₂))) =ᶠ[𝓝 0]
              fun _ => (0 : ℂ) := by
            filter_upwards [hU₂] with s₂ hs₂
            have hmem := hUsub (Set.mk_mem_prod hs₁ hs₂)
            let g' := iwasawaRaw z θ * expDirG Z₁ s₁ * expDirG Z₂ s₂
            have him' : (RealHaarMeasure.iwasawaInv g').1.im = z.im / D Z₁ Z₂ θ s₁ s₂ :=
              him_rightMul z θ Z₁ Z₂ s₁ s₂
            rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
            have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
              have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                  iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
              simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
            change cuspCutoff Y (projX g') = 0
            rw [← hg'_eq]; unfold cuspCutoff
            have hmem' : 2 * Y < z.im / D Z₁ Z₂ θ s₁ s₂ := hmem
            have hgt1 : 1 < (RealHaarMeasure.iwasawaInv g').1.im := by rw [him']; linarith
            rw [cuspHeight_of_im_gt_one hgt1 θ', him',
              Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith : (0 : ℝ) < Y)]; linarith)]
            simp
          unfold derivLeft; exact hev2.deriv_eq.trans (deriv_const 0 _)
        unfold derivLeft; exact hev.deriv_eq.trans (deriv_const 0 _)
    refine ⟨hvan, ?_⟩
    by_cases hmid : cuspHeight x < Y ∨ 2 * Y < cuspHeight x
    · rw [hvan hmid, norm_zero]; exact hC_cut.le
    · push Not at hmid
      obtain ⟨z, θ, hz_fd, _, rfl⟩ := exists_fd_rep x
      have hz_im : z.im = cuspHeight (projX (iwasawaRaw z θ)) := (cuspHeight_of_mem_fd hz_fd θ).symm
      have hD_cont2 : Continuous (fun p : ℝ × ℝ => D Z₁ Z₂ θ p.1 p.2) := hD_cont2 Z₁ Z₂ θ
      have hD0 : D Z₁ Z₂ θ 0 0 = 1 := hD_zero Z₁ Z₂ θ
      have hcont_div : ContinuousAt (fun p : ℝ × ℝ => z.im / D Z₁ Z₂ θ p.1 p.2) (0, 0) :=
        continuousAt_const.div hD_cont2.continuousAt (by rw [hD0]; norm_num)
      have hnhds2 : {p : ℝ × ℝ | 1 < z.im / D Z₁ Z₂ θ p.1 p.2 ∧ 0 < D Z₁ Z₂ θ p.1 p.2} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
        Filter.inter_mem
          (hcont_div.preimage_mem_nhds (Ioi_mem_nhds (by rw [hD0, div_one, hz_im]; linarith)))
          (hD_cont2.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by rw [hD0]; norm_num)))
      rw [nhds_prod_eq] at hnhds2
      rcases Filter.mem_prod_iff.mp hnhds2 with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
      let g : ℝ → ℝ → ℝ := fun s₁ s₂ => 1 - Real.smoothTransition ((z.im / D Z₁ Z₂ θ s₁ s₂ - Y) / Y)
      have hev1 : (fun s₁ : ℝ => derivLeft Z₂ (cuspCutoff Y) (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁))) =ᶠ[𝓝 0]
          fun s₁ => ((deriv (fun s₂ => g s₁ s₂) 0 : ℝ) : ℂ) := by
        filter_upwards [hU₁] with s₁ hs₁
        have hev2 : (fun s₂ : ℝ => cuspCutoff Y (rightMulX (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁)) (expDirG Z₂ s₂))) =ᶠ[𝓝 0]
            fun s₂ => ((g s₁ s₂ : ℝ) : ℂ) := by
          filter_upwards [hU₂] with s₂ hs₂
          have hmem := hUsub (Set.mk_mem_prod hs₁ hs₂)
          let g' := iwasawaRaw z θ * expDirG Z₁ s₁ * expDirG Z₂ s₂
          have him' : (RealHaarMeasure.iwasawaInv g').1.im = z.im / D Z₁ Z₂ θ s₁ s₂ :=
            him_rightMul z θ Z₁ Z₂ s₁ s₂
          rcases QuotientAddGroup.mk_surjective (RealHaarMeasure.iwasawaInv g').2 with ⟨θ', hθ'⟩
          have hg'_eq : iwasawaRaw (RealHaarMeasure.iwasawaInv g').1 θ' = g' := by
            have h1' : iwasawaG (RealHaarMeasure.iwasawaInv g').1 (θ' : AddCircle Real.pi) =
                iwasawaG (RealHaarMeasure.iwasawaInv g').1 (RealHaarMeasure.iwasawaInv g').2 := by rw [hθ']
            simpa [iwasawaG] using h1'.trans (RealHaarMeasure.iwasawaG_iwasawaInv g')
          change cuspCutoff Y (projX g') = _
          rw [← hg'_eq]; unfold cuspCutoff
          rw [cuspHeight_of_im_gt_one (him'.symm ▸ hmem.1) θ', him']
        unfold derivLeft
        rw [hev2.deriv_eq]
        have hD_s₁ : 0 < D Z₁ Z₂ θ s₁ 0 := (hUsub (Set.mk_mem_prod hs₁ (mem_of_mem_nhds hU₂))).2
        have hsm_s₂ : DifferentiableAt ℝ (fun s₂ => g s₁ s₂) 0 := by
          have hDs₂ : DifferentiableAt ℝ (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0 :=
            ((hD_smooth Z₁ Z₂).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) 0
          have harg : DifferentiableAt ℝ (fun s₂ => (z.im / D Z₁ Z₂ θ s₁ s₂ - Y) / Y) 0 :=
            (((differentiableAt_const _).div hDs₂ hD_s₁.ne').sub_const Y).div_const Y
          exact (differentiableAt_const _).sub ((hst_cd.differentiable (by simp) _).comp 0 harg)
        exact hsm_s₂.hasDerivAt.ofReal_comp.deriv
      -- Compute `deriv (fun s₁ => deriv (fun s₂ => g s₁ s₂) 0) 0` explicitly via chain rule!
      let a : ℝ → ℝ := fun s₁ => (z.im / D Z₁ Z₂ θ s₁ 0 - Y) / Y
      let b : ℝ → ℝ := fun s₁ => deriv (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0
      have hderiv_s₂ : ∀ᶠ s₁ in 𝓝 (0 : ℝ),
          deriv (fun s₂ => g s₁ s₂) 0 =
            deriv Real.smoothTransition (a s₁) * (z.im / Y) * (b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2) := by
        filter_upwards [hU₁] with s₁ hs₁
        have hD_s₁ : 0 < D Z₁ Z₂ θ s₁ 0 := (hUsub (Set.mk_mem_prod hs₁ (mem_of_mem_nhds hU₂))).2
        have hDs₂ : HasDerivAt (fun s₂ => D Z₁ Z₂ θ s₁ s₂) (b s₁) 0 := by
          have hd : DifferentiableAt ℝ (fun s₂ => D Z₁ Z₂ θ s₁ s₂) 0 :=
            ((hD_smooth Z₁ Z₂).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) 0
          exact hd.hasDerivAt
        have hdiv : HasDerivAt (fun s₂ => z.im / D Z₁ Z₂ θ s₁ s₂) (-(z.im * b s₁) / (D Z₁ Z₂ θ s₁ 0) ^ 2) 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) z.im).div hDs₂ hD_s₁.ne'
          convert h1 using 1; ring
        have harg : HasDerivAt (fun s₂ => (z.im / D Z₁ Z₂ θ s₁ s₂ - Y) / Y)
            (-(z.im / Y) * (b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2)) 0 := by
          convert (hdiv.sub_const Y).div_const Y using 1; ring
        have hcomp : HasDerivAt (fun s₂ => Real.smoothTransition ((z.im / D Z₁ Z₂ θ s₁ s₂ - Y) / Y))
            (deriv Real.smoothTransition (a s₁) * (-(z.im / Y) * (b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2))) 0 := by
          change HasDerivAt (Real.smoothTransition ∘ fun s₂ => (z.im / D Z₁ Z₂ θ s₁ s₂ - Y) / Y) _ 0
          exact (hst_cd.differentiable (by simp) (a s₁)).hasDerivAt.comp 0 harg
        have hsub : HasDerivAt (fun s₂ => g s₁ s₂)
            (0 - deriv Real.smoothTransition (a s₁) * (-(z.im / Y) * (b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2))) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcomp
        rw [hsub.deriv]; ring
      have hD_s₁_deriv : HasDerivAt (fun s₁ => D Z₁ Z₂ θ s₁ 0) (d1 Z₁ θ) 0 := by
        have hsame : (fun s₁ => D Z₁ Z₂ θ s₁ 0) = fun s₁ => D Z₁ .E θ s₁ 0 := by
          funext s₁
          have he1 : expChevalleySL2 Z₂ 0 = 1 := by
            cases Z₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [expChevalleySL2, slN, slExpEMinus, slExpH]
          have he2 : expChevalleySL2 .E 0 = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [expChevalleySL2, slN]
          dsimp only [D, cuspDenom]; rw [he1, he2]
        rw [hsame]
        have hsm := hD_smooth Z₁ .E
        have hhas := (hsm.differentiable (by simp) (θ, 0, 0)).hasFDerivAt
        have hpath : HasDerivAt (fun s : ℝ => (θ, s, (0 : ℝ))) (0, 1, 0) 0 :=
          (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
        have hc := hhas.comp_hasDerivAt 0 hpath
        have heq : (fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ .E p.1 p.2.1 p.2.2) (θ, 0, 0)) (0, 1, 0) = d1 Z₁ θ :=
          hc.deriv.symm
        rw [← heq]; exact hc
      have hb_deriv : HasDerivAt b (d2 Z₁ Z₂ θ) 0 := by
        have hsm := hD_smooth Z₁ Z₂
        let innerFn : ℝ × ℝ → ℝ := fun q =>
          fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2) (q.1, q.2, 0) (0, 0, 1)
        have hinner_eq : b = fun s₁ => innerFn (θ, s₁) := funext fun s₁ => by
          have hhas := (hsm.differentiable (by simp) (θ, s₁, 0)).hasFDerivAt
          have hpath : HasDerivAt (fun s₂ : ℝ => (θ, s₁, s₂)) (0, 0, 1) 0 :=
            (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_const (0 : ℝ) s₁).prodMk (hasDerivAt_id (0 : ℝ)))
          exact (hhas.comp_hasDerivAt 0 hpath).deriv
        have hinner_sm : ContDiff ℝ ∞ innerFn := by
          have hf : ContDiff ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2)) :=
            hsm.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
          have hcomp : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
              fderiv ℝ (fun p : ℝ × ℝ × ℝ => D Z₁ Z₂ p.1 p.2.1 p.2.2) (q.1, q.2, (0 : ℝ))) :=
            hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
          exact hcomp.clm_apply contDiff_const
        have hhas2 := (hinner_sm.differentiable (by simp) (θ, 0)).hasFDerivAt
        have hpath2 : HasDerivAt (fun s₁ : ℝ => (θ, s₁)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id (0 : ℝ))
        have hc := hhas2.comp_hasDerivAt 0 hpath2
        have heq : (fderiv ℝ innerFn (θ, 0)) (0, 1) = d2 Z₁ Z₂ θ := by
          dsimp only [d2]
          change _ = deriv b 0
          rw [hinner_eq]
          exact hc.deriv.symm
        rw [hinner_eq, ← heq]; exact hc
      have hb0 : b 0 = d1 Z₂ θ := by
        have hsame : (fun s₂ => D Z₁ Z₂ θ 0 s₂) = fun s₂ => D Z₂ .E θ s₂ 0 := by
          funext s₂
          have he1 : expChevalleySL2 Z₁ 0 = 1 := by
            cases Z₁ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [expChevalleySL2, slN, slExpEMinus, slExpH]
          have he2 : expChevalleySL2 .E 0 = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [expChevalleySL2, slN]
          dsimp only [D, cuspDenom]; rw [he1, he2, mul_one, mul_one]
        dsimp only [b, d1]; rw [hsame]
      have ha_deriv : HasDerivAt a (-(z.im / Y) * d1 Z₁ θ) 0 := by
        have h1 := ((hasDerivAt_const (0 : ℝ) z.im).div hD_s₁_deriv (by rw [hD0]; norm_num)).sub_const Y
        convert h1.div_const Y using 1; rw [hD0]; ring
      have hst'_deriv : HasDerivAt (fun s₁ => deriv Real.smoothTransition (a s₁))
          (deriv (deriv Real.smoothTransition) (a 0) * (-(z.im / Y) * d1 Z₁ θ)) 0 := by
        have hsm' : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
          hst_cd.iterate_deriv 1
        exact (hsm'.differentiable (by simp) (a 0)).hasDerivAt.comp 0 ha_deriv
      have hquot_deriv : HasDerivAt (fun s₁ => b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2)
          (d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ) 0 := by
        have hsq : HasDerivAt (fun s₁ => (D Z₁ Z₂ θ s₁ 0) ^ 2) (2 * d1 Z₁ θ) 0 := by
          convert hD_s₁_deriv.pow 2 using 1; rw [hD0]; ring
        have hd := hb_deriv.div hsq (by rw [hD0]; norm_num)
        convert hd using 1; rw [hD0]; ring
      have hprod_deriv : HasDerivAt
          (fun s₁ => deriv Real.smoothTransition (a s₁) * (z.im / Y) * (b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2))
          ((deriv (deriv Real.smoothTransition) (a 0) * (-(z.im / Y) * d1 Z₁ θ)) * (z.im / Y) * (b 0 / (D Z₁ Z₂ θ 0 0) ^ 2) +
            (deriv Real.smoothTransition (a 0) * (z.im / Y)) * (d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ)) 0 :=
        (hst'_deriv.mul_const (z.im / Y)).mul hquot_deriv
      have hderiv2_val : derivLeft Z₁ (derivLeft Z₂ (cuspCutoff Y)) (projX (iwasawaRaw z θ)) =
          (((deriv (deriv Real.smoothTransition) (a 0) * (-(z.im / Y) * d1 Z₁ θ)) * (z.im / Y) * b 0 +
            (deriv Real.smoothTransition (a 0) * (z.im / Y)) * (d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ) : ℝ) : ℂ) := by
        change deriv (fun s₁ => derivLeft Z₂ (cuspCutoff Y) (rightMulX (projX (iwasawaRaw z θ)) (expDirG Z₁ s₁))) 0 = _
        rw [hev1.deriv_eq]
        have hevC : (fun s₁ => ((deriv (fun s₂ => g s₁ s₂) 0 : ℝ) : ℂ)) =ᶠ[𝓝 0]
            fun s₁ => ((deriv Real.smoothTransition (a s₁) * (z.im / Y) * (b s₁ / (D Z₁ Z₂ θ s₁ 0) ^ 2) : ℝ) : ℂ) :=
          hderiv_s₂.mono fun s₁ hs₁ => by dsimp only; rw [hs₁]
        rw [hevC.deriv_eq, hprod_deriv.ofReal_comp.deriv, hD0]
        simp
      rw [hderiv2_val, Complex.norm_real, Real.norm_eq_abs]
      have hyY : |z.im / Y| ≤ 2 := by
        rw [abs_of_pos (div_pos z.im_pos (by linarith)), div_le_iff₀ (by linarith)]
        linarith [hmid.2]
      have hb0_le : |b 0| ≤ K₁ := by rw [hb0]; exact hd1_le Z₂ θ
      have hd1_le' : |d1 Z₁ θ| ≤ K₁ := hd1_le Z₁ θ
      have hd2_le' : |d2 Z₁ Z₂ θ| ≤ K₂ := hd2_le Z₁ Z₂ θ
      have h1_bd : |(deriv (deriv Real.smoothTransition) (a 0) * (-(z.im / Y) * d1 Z₁ θ)) * (z.im / Y) * b 0| ≤
          M * (2 * K₁) * 2 * K₁ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg]
        gcongr
        · exact hst2_all _
      have h2_bd : |(deriv Real.smoothTransition (a 0) * (z.im / Y)) * (d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ)| ≤
          (M * 2) * (K₂ + 2 * K₁ * K₁) := by
        rw [abs_mul, abs_mul]
        have hsub : |d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ| ≤ K₂ + 2 * K₁ * K₁ := by
          calc |d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ|
              ≤ |d2 Z₁ Z₂ θ| + |2 * b 0 * d1 Z₁ θ| := abs_sub _ _
            _ = |d2 Z₁ Z₂ θ| + 2 * |b 0| * |d1 Z₁ θ| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ K₂ + 2 * K₁ * K₁ := by gcongr
        gcongr
        exact hst1_all _
      have htri := abs_add_le
        ((deriv (deriv Real.smoothTransition) (a 0) * (-(z.im / Y) * d1 Z₁ θ)) * (z.im / Y) * b 0)
        ((deriv Real.smoothTransition (a 0) * (z.im / Y)) * (d2 Z₁ Z₂ θ - 2 * b 0 * d1 Z₁ θ))
      dsimp only [C_cut]
      nlinarith [hM_pos, hK₁, hK₂]

/-- **Main Casimir IBP theorem for any rapidly decaying smooth function `G` (`RapidDecay2 G`):**
    Proved by applying the compactly supported `casimir_ibp_obs_star` to `cuspCutoff (n + 2) * G`
    and passing to the limit `n → ∞` via dominated convergence. -/
theorem casimir_ibp_of_rapid (inp : PublishedAutomorphicInputs)
    {G : PhaseSpaceX → ℂ} (hG : RapidDecay2 G) (d : ℤ) (σ : inp.SpecIdx d) :
    ∫ x, casimirOmega G x * star (inp.specFun d σ x) ∂liouvilleMeasure =
      (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, G x * star (inp.specFun d σ x) ∂liouvilleMeasure := by
  haveI : IsFiniteMeasure liouvilleMeasure := isFiniteMeasure_liouvilleMeasure
  obtain ⟨C_cut, hC_cut, hcut⟩ := derivLeft_cuspCutoff_bounds
  let Y : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hY2 : ∀ n, 2 ≤ Y n := fun n => by dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) n]
  -- Exact identity for every `n`: `∫ casimirOmega (χ_n * G) * star σ = μ * ∫ (χ_n * G) * star σ`
  have hseq : ∀ n : ℕ,
      ∫ x, casimirOmega (fun y => cuspCutoff (Y n) y * G y) x * star (inp.specFun d σ x) ∂liouvilleMeasure =
      (((inp.specKind d σ).mu : ℝ) : ℂ) *
        ∫ x, (cuspCutoff (Y n) x * G x) * star (inp.specFun d σ x) ∂liouvilleMeasure := fun n => by
    obtain ⟨K, hK_comp, hK_closed, hK_sub⟩ := tsupport_cuspCutoff_compact (hY2 n)
    have hsupp : tsupport (fun y => cuspCutoff (Y n) y * G y) ⊆ K := by
      refine closure_minimal ?_ hK_closed
      intro x hx
      have hne : cuspCutoff (Y n) x ≠ 0 := left_ne_zero_of_mul hx
      exact hK_sub (subset_tsupport _ hne)
    exact casimir_ibp_obs_star inp (fun y => cuspCutoff (Y n) y * G y) d σ
      (isSmoothOnX_mul (isSmoothOnX_cuspCutoff (hY2 n)) hG.1) ⟨K, hK_comp, hsupp⟩
  -- RHS limit: `μ * ∫ (χ_n * G) * star σ → μ * ∫ G * star σ`
  have hG_int : Integrable (fun x => G x * star (inp.specFun d σ x)) liouvilleMeasure :=
    integrable_iterDeriv_mul_star_spec inp hG [] (by simp) d σ
  have hRHS_lim : Tendsto (fun n : ℕ =>
      (((inp.specKind d σ).mu : ℝ) : ℂ) *
        ∫ x, (cuspCutoff (Y n) x * G x) * star (inp.specFun d σ x) ∂liouvilleMeasure)
      atTop (𝓝 ((((inp.specKind d σ).mu : ℝ) : ℂ) *
        ∫ x, G x * star (inp.specFun d σ x) ∂liouvilleMeasure)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x * star (inp.specFun d σ x)‖)
      (fun n => ?_) hG_int.norm (fun n => ?_) ?_
    · have hcont : Continuous (fun x => (cuspCutoff (Y n) x * G x) * star (inp.specFun d σ x)) :=
        ((RealHaarMeasure.continuous_of_isSmoothOnX (isSmoothOnX_cuspCutoff (hY2 n))).mul
          (RealHaarMeasure.continuous_of_isSmoothOnX hG.1)).mul
          (RealHaarMeasure.continuous_of_isSmoothOnX (inp.specFun_smooth d σ)).star
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [mul_assoc, norm_mul]
      calc ‖cuspCutoff (Y n) x‖ * ‖G x * star (inp.specFun d σ x)‖
          ≤ 1 * ‖G x * star (inp.specFun d σ x)‖ :=
            mul_le_mul_of_nonneg_right ((hcut (Y n) (hY2 n)).1 x) (norm_nonneg _)
        _ = ‖G x * star (inp.specFun d σ x)‖ := one_mul _
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (cuspHeight x)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hle : cuspHeight x ≤ Y n := by
        have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [Y]; linarith
      rw [(hcut (Y n) (hY2 n)).2.1 x hle, one_mul]
  -- LHS limit: `∫ casimirOmega (χ_n * G) * star σ → ∫ casimirOmega G * star σ`
  obtain ⟨Nσ, Cσ, hCσ, hσ_bd⟩ := inp.specFun_poly_growth d σ
  have hDom_word : ∀ w : List ChevalleyDir, w.length ≤ 2 →
      ∃ B : ℝ, 0 < B ∧ ∀ x : PhaseSpaceX, ‖iterDerivLeft w G x * star (inp.specFun d σ x)‖ ≤ B := by
    intro w hw
    obtain ⟨CG, hCG, hGd⟩ := hG.2 w Nσ hw
    refine ⟨CG * Cσ, mul_pos hCG hCσ, fun x => ?_⟩
    obtain ⟨z, θ, _, hz, rfl⟩ := exists_fd_rep x
    rw [norm_mul, norm_star]
    have hcancel : (z.im : ℝ) ^ (-(Nσ : ℤ)) * (z.im : ℝ) ^ Nσ = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos z.im_pos Nσ).ne']
    calc ‖iterDerivLeft w G (projX (iwasawaRaw z θ))‖ * ‖inp.specFun d σ (projX (iwasawaRaw z θ))‖
        ≤ (CG * (z.im : ℝ) ^ (-(Nσ : ℤ))) * (Cσ * (z.im : ℝ) ^ Nσ) :=
          mul_le_mul (hGd z θ hz) (hσ_bd z θ hz) (norm_nonneg _) (by positivity)
      _ = CG * Cσ := by rw [mul_mul_mul_comm, hcancel, mul_one]
  obtain ⟨B₀, hB₀, hB₀_le⟩ := hDom_word [] (by simp)
  obtain ⟨BH, hBH, hBH_le⟩ := hDom_word [.H] (by simp)
  obtain ⟨BE, hBE, hBE_le⟩ := hDom_word [.E] (by simp)
  obtain ⟨BM, hBM, hBM_le⟩ := hDom_word [.EMinus] (by simp)
  let B_all : ℝ := (2 * C_cut) * B₀ + C_cut * (BH + BE + BM)
  have hcas_int : Integrable (fun x => casimirOmega G x * star (inp.specFun d σ x)) liouvilleMeasure :=
    integrable_casimir_mul_star_spec inp hG d σ
  have hdom_int : Integrable (fun x => ‖casimirOmega G x * star (inp.specFun d σ x)‖ + B_all)
      liouvilleMeasure := hcas_int.norm.add (integrable_const B_all)
  have hLHS_lim : Tendsto (fun n : ℕ =>
      ∫ x, casimirOmega (fun y => cuspCutoff (Y n) y * G y) x * star (inp.specFun d σ x) ∂liouvilleMeasure)
      atTop (𝓝 (∫ x, casimirOmega G x * star (inp.specFun d σ x) ∂liouvilleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖casimirOmega G x * star (inp.specFun d σ x)‖ + B_all)
      (fun n => ?_) hdom_int (fun n => ?_) ?_
    · have hsm : IsSmoothOnX (casimirOmega (fun y => cuspCutoff (Y n) y * G y)) := by
        have hm := isSmoothOnX_mul (isSmoothOnX_cuspCutoff (hY2 n)) hG.1
        have hHH := RealHaarMeasure.isSmoothOnX_derivLeft .H (RealHaarMeasure.isSmoothOnX_derivLeft .H hm)
        have hEE := RealHaarMeasure.isSmoothOnX_derivLeft .E (RealHaarMeasure.isSmoothOnX_derivLeft .EMinus hm)
        have hEmE := RealHaarMeasure.isSmoothOnX_derivLeft .EMinus (RealHaarMeasure.isSmoothOnX_derivLeft .E hm)
        intro p hp
        have heq : iwasawaPullback (casimirOmega (fun y => cuspCutoff (Y n) y * G y)) =
            fun q => -(((1 / 4 : ℝ) : ℂ) * iwasawaPullback (derivLeft .H (derivLeft .H (fun y => cuspCutoff (Y n) y * G y))) q) -
              ((1 / 2 : ℝ) : ℂ) * (iwasawaPullback (derivLeft .E (derivLeft .EMinus (fun y => cuspCutoff (Y n) y * G y))) q +
                iwasawaPullback (derivLeft .EMinus (derivLeft .E (fun y => cuspCutoff (Y n) y * G y))) q) := by
          ext q; unfold iwasawaPullback casimirOmega; split_ifs <;> simp
        rw [heq]
        exact ((contDiffWithinAt_const.mul (hHH p hp)).neg).sub
          (contDiffWithinAt_const.mul ((hEE p hp).add (hEmE p hp)))
      exact ((RealHaarMeasure.continuous_of_isSmoothOnX hsm).mul
        (RealHaarMeasure.continuous_of_isSmoothOnX (inp.specFun_smooth d σ)).star).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [casimirOmega_mul (isSmoothOnX_cuspCutoff (hY2 n)) hG.1 x]
      have hcas_cut : ‖casimirOmega (cuspCutoff (Y n)) x‖ ≤ 2 * C_cut := by
        unfold casimirOmega
        have h1 := ((hcut (Y n) (hY2 n)).2.2.2 .H .H x).2
        have h2 := ((hcut (Y n) (hY2 n)).2.2.2 .E .EMinus x).2
        have h3 := ((hcut (Y n) (hY2 n)).2.2.2 .EMinus .E x).2
        have htri := norm_sub_le
          (-(((1 / 4 : ℝ) : ℂ) * derivLeft .H (derivLeft .H (cuspCutoff (Y n))) x))
          (((1 / 2 : ℝ) : ℂ) * (derivLeft .E (derivLeft .EMinus (cuspCutoff (Y n))) x +
            derivLeft .EMinus (derivLeft .E (cuspCutoff (Y n))) x))
        have htri2 := norm_add_le
          (derivLeft .E (derivLeft .EMinus (cuspCutoff (Y n))) x)
          (derivLeft .EMinus (derivLeft .E (cuspCutoff (Y n))) x)
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)] at htri
        nlinarith
      have h1 : ‖(cuspCutoff (Y n) x * casimirOmega G x) * star (inp.specFun d σ x)‖ ≤
          ‖casimirOmega G x * star (inp.specFun d σ x)‖ := by
        rw [mul_assoc, norm_mul]
        calc ‖cuspCutoff (Y n) x‖ * ‖casimirOmega G x * star (inp.specFun d σ x)‖
            ≤ 1 * ‖casimirOmega G x * star (inp.specFun d σ x)‖ :=
              mul_le_mul_of_nonneg_right ((hcut (Y n) (hY2 n)).1 x) (norm_nonneg _)
          _ = ‖casimirOmega G x * star (inp.specFun d σ x)‖ := one_mul _
      have h2 : ‖(casimirOmega (cuspCutoff (Y n)) x * G x) * star (inp.specFun d σ x)‖ ≤
          2 * C_cut * B₀ := by
        rw [mul_assoc, norm_mul]
        exact mul_le_mul hcas_cut (hB₀_le x) (norm_nonneg _) (by positivity)
      have h3 : ‖((((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * derivLeft .H G x) +
            derivLeft .E (cuspCutoff (Y n)) x * derivLeft .EMinus G x +
            derivLeft .EMinus (cuspCutoff (Y n)) x * derivLeft .E G x)) * star (inp.specFun d σ x)‖ ≤
          C_cut * (BH + BE + BM) := by
        have hdist : (((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * derivLeft .H G x) +
              derivLeft .E (cuspCutoff (Y n)) x * derivLeft .EMinus G x +
              derivLeft .EMinus (cuspCutoff (Y n)) x * derivLeft .E G x) * star (inp.specFun d σ x) =
            ((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * (derivLeft .H G x * star (inp.specFun d σ x))) +
              derivLeft .E (cuspCutoff (Y n)) x * (derivLeft .EMinus G x * star (inp.specFun d σ x)) +
              derivLeft .EMinus (cuspCutoff (Y n)) x * (derivLeft .E G x * star (inp.specFun d σ x)) := by ring
        rw [hdist]
        have ht1 := norm_add_le
          (((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * (derivLeft .H G x * star (inp.specFun d σ x))) +
            derivLeft .E (cuspCutoff (Y n)) x * (derivLeft .EMinus G x * star (inp.specFun d σ x)))
          (derivLeft .EMinus (cuspCutoff (Y n)) x * (derivLeft .E G x * star (inp.specFun d σ x)))
        have ht2 := norm_add_le
          (((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * (derivLeft .H G x * star (inp.specFun d σ x))))
          (derivLeft .E (cuspCutoff (Y n)) x * (derivLeft .EMinus G x * star (inp.specFun d σ x)))
        have hcH := ((hcut (Y n) (hY2 n)).2.2.1 .H x).2
        have hcE := ((hcut (Y n) (hY2 n)).2.2.1 .E x).2
        have hcM := ((hcut (Y n) (hY2 n)).2.2.1 .EMinus x).2
        have hpH : ‖((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * (derivLeft .H G x * star (inp.specFun d σ x)))‖ ≤ C_cut * BH := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          have hBH_x : ‖derivLeft .H G x * star (inp.specFun d σ x)‖ ≤ BH := hBH_le x
          have hm := mul_le_mul hcH hBH_x (norm_nonneg _) hC_cut.le
          nlinarith [mul_nonneg hC_cut.le hBH.le]
        have hpE : ‖derivLeft .E (cuspCutoff (Y n)) x * (derivLeft .EMinus G x * star (inp.specFun d σ x))‖ ≤ C_cut * BM := by
          rw [norm_mul]; exact mul_le_mul hcE (hBM_le x) (norm_nonneg _) hC_cut.le
        have hpM : ‖derivLeft .EMinus (cuspCutoff (Y n)) x * (derivLeft .E G x * star (inp.specFun d σ x))‖ ≤ C_cut * BE := by
          rw [norm_mul]; exact mul_le_mul hcM (hBE_le x) (norm_nonneg _) hC_cut.le
        nlinarith
      have hsplit : (cuspCutoff (Y n) x * casimirOmega G x + casimirOmega (cuspCutoff (Y n)) x * G x -
            (((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * derivLeft .H G x) +
              derivLeft .E (cuspCutoff (Y n)) x * derivLeft .EMinus G x +
              derivLeft .EMinus (cuspCutoff (Y n)) x * derivLeft .E G x)) * star (inp.specFun d σ x) =
          ((cuspCutoff (Y n) x * casimirOmega G x) * star (inp.specFun d σ x) +
            (casimirOmega (cuspCutoff (Y n)) x * G x) * star (inp.specFun d σ x)) -
          ((((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * derivLeft .H G x) +
              derivLeft .E (cuspCutoff (Y n)) x * derivLeft .EMinus G x +
              derivLeft .EMinus (cuspCutoff (Y n)) x * derivLeft .E G x)) * star (inp.specFun d σ x) := by ring
      rw [hsplit]
      have htri1 := norm_sub_le
        ((cuspCutoff (Y n) x * casimirOmega G x) * star (inp.specFun d σ x) +
          (casimirOmega (cuspCutoff (Y n)) x * G x) * star (inp.specFun d σ x))
        ((((1 / 2 : ℝ) : ℂ) * (derivLeft .H (cuspCutoff (Y n)) x * derivLeft .H G x) +
            derivLeft .E (cuspCutoff (Y n)) x * derivLeft .EMinus G x +
            derivLeft .EMinus (cuspCutoff (Y n)) x * derivLeft .E G x) * star (inp.specFun d σ x))
      have htri2 := norm_add_le
        ((cuspCutoff (Y n) x * casimirOmega G x) * star (inp.specFun d σ x))
        ((casimirOmega (cuspCutoff (Y n)) x * G x) * star (inp.specFun d σ x))
      dsimp only [B_all]
      linarith
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (cuspHeight x)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hlt : cuspHeight x < Y n := by
        have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [Y]; linarith
      rw [casimirOmega_mul (isSmoothOnX_cuspCutoff (hY2 n)) hG.1 x,
        (hcut (Y n) (hY2 n)).2.1 x hlt.le, one_mul,
        ((hcut (Y n) (hY2 n)).2.2.1 .H x).1 (Or.inl hlt),
        ((hcut (Y n) (hY2 n)).2.2.1 .E x).1 (Or.inl hlt),
        ((hcut (Y n) (hY2 n)).2.2.1 .EMinus x).1 (Or.inl hlt)]
      have hcas0 : casimirOmega (cuspCutoff (Y n)) x = 0 := by
        unfold casimirOmega
        rw [((hcut (Y n) (hY2 n)).2.2.2 .H .H x).1 (Or.inl hlt),
          ((hcut (Y n) (hY2 n)).2.2.2 .E .EMinus x).1 (Or.inl hlt),
          ((hcut (Y n) (hY2 n)).2.2.2 .EMinus .E x).1 (Or.inl hlt)]
        simp
      rw [hcas0]; simp
  have hLHS_lim' : Tendsto (fun n : ℕ =>
      (((inp.specKind d σ).mu : ℝ) : ℂ) *
        ∫ x, (cuspCutoff (Y n) x * G x) * star (inp.specFun d σ x) ∂liouvilleMeasure)
      atTop (𝓝 (∫ x, casimirOmega G x * star (inp.specFun d σ x) ∂liouvilleMeasure)) := by
    simpa only [hseq] using hLHS_lim
  exact tendsto_nhds_unique hLHS_lim' hRHS_lim

/-- **Casimir integration by parts on Maass triple products (§3, Proof of Lemma 3.1):** -/
theorem casimir_ibp_maass_proved (inp : PublishedAutomorphicInputs)
    (φ : HeckeMaassForm) (d k : ℤ) (σ : inp.SpecIdx d) :
    ∫ x, casimirOmega (fun y => φ.psiFun k y * star (φ.psiFun (k + d) y)) x *
        star (inp.specFun d σ x) ∂liouvilleMeasure =
      (((inp.specKind d σ).mu : ℝ) : ℂ) *
        ∫ x, φ.psiFun k x * star (φ.psiFun (k + d) x) * star (inp.specFun d σ x) ∂liouvilleMeasure :=
  casimir_ibp_of_rapid inp
    (rapidDecay2_mul_star ⟨φ.psiFun_smooth k, inp.maass_rapid_decay φ k⟩
      ⟨φ.psiFun_smooth (k + d), inp.maass_rapid_decay φ (k + d)⟩) d σ

/-- **Casimir integration by parts on holomorphic triple products (§3, §9.1):** -/
theorem casimir_ibp_holo_proved (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (d : ℤ) (j : ℕ) (σ : inp.SpecIdx d) :
    ∫ x, casimirOmega (fun y => f.psiPlusFun j y *
          star (f.psiPlusFun ((j : ℤ) + d).toNat y)) x *
        star (inp.specFun d σ x) ∂liouvilleMeasure =
      (((inp.specKind d σ).mu : ℝ) : ℂ) *
        ∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
          star (inp.specFun d σ x) ∂liouvilleMeasure :=
  casimir_ibp_of_rapid inp
    (rapidDecay2_mul_star ⟨f.psiPlusFun_smooth j, inp.holo_rapid_decay f j⟩
      ⟨f.psiPlusFun_smooth ((j : ℤ) + d).toNat, inp.holo_rapid_decay f ((j : ℤ) + d).toNat⟩) d σ

end EffectiveQUE.RealObjects.RealCuspIBP
