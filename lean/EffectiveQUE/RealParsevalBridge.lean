-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealHaarMeasure
public import EffectiveQUE.RealCasimirBridge
public import EffectiveQUE.RealSpectralBridge
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Parseval Expansions for Maass and Holomorphic Matrix Coefficients (§8.1, §9.1, App. B eq. (B.1))

Proves both `parseval_maass_expansion_proved` and `parseval_holo_expansion_proved` directly inside
Lean from the single cited weighted spectral Parseval identity (`inp.parseval_identity`,
`[BHM24, §§3.2–3.3, eqs. (13)–(14)]`, `[Wu17, Thm 1.3 & Lem 3.24]`) together with right-`K`
invariance of `liouvilleMeasure`, `K`-mode orthogonality (`fourierMode d F`), and `L²` unit norm
(`φ.psi_orthonormal` / `f.psiPlus_orthonormal`).
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealParsevalBridge

open MeasureTheory Complex
open scoped BigOperators ComplexInnerProductSpace UpperHalfPlane ContDiff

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

private lemma hasWeight_star_mul {k₁ k₂ : ℤ} {u v : PhaseSpaceX → ℂ}
    (hu : HasWeight k₁ u) (hv : HasWeight k₂ v) :
    HasWeight (k₂ - k₁) (fun x => star (u x) * v x) := by
  intro x θ
  dsimp only
  rw [hu x θ, hv x θ, star_mul']
  have hstar_exp : star (Complex.exp (2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I)) =
      Complex.exp (-(2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I)) := by
    change starRingEnd ℂ _ = _
    rw [← Complex.exp_conj]
    congr 1; simp [map_mul, map_ofNat]
  rw [hstar_exp]
  calc Complex.exp (-(2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I)) * star (u x) *
          (Complex.exp (2 * (k₂ : ℂ) * (θ : ℂ) * Complex.I) * v x)
      = (Complex.exp (-(2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp (2 * (k₂ : ℂ) * (θ : ℂ) * Complex.I)) * (star (u x) * v x) := by ring
    _ = Complex.exp (2 * ((k₂ - k₁ : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (star (u x) * v x) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

private lemma integral_rightMul_rotKG (f : PhaseSpaceX → ℂ) (θ : ℝ) :
    ∫ x, f (rightMulX x (rotKG θ)) ∂liouvilleMeasure = ∫ x, f x ∂liouvilleMeasure := by
  have hcont : ∀ t : ℝ, Continuous (fun x => rightMulX x (rotKG t)) := fun t => by
    refine continuous_coinduced_dom.mpr ?_
    change Continuous (fun g : GroupG => projX (g * rotKG t))
    exact (continuous_quot_mk : Continuous projX).comp (continuous_mul_const (rotKG t))
  have hrot_inv : ∀ t : ℝ, rotKG t * rotKG (-t) = 1 := fun t => by
    change toG (slK t * slK (-t)) = toG 1
    congr 1; apply Subtype.ext; ext i j
    change ((slK t : Matrix (Fin 2) (Fin 2) ℝ) * (slK (-t) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;>
      simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
    · nlinarith [Real.cos_sq_add_sin_sq t]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq t]
  let e : PhaseSpaceX ≃ᵐ PhaseSpaceX :=
    { toFun := fun x => rightMulX x (rotKG θ)
      invFun := fun x => rightMulX x (rotKG (-θ))
      left_inv := fun x => by
        obtain ⟨g, rfl⟩ := Quot.exists_rep x
        change projX (g * rotKG θ * rotKG (-θ)) = projX g
        rw [mul_assoc, hrot_inv θ, mul_one]
      right_inv := fun x => by
        obtain ⟨g, rfl⟩ := Quot.exists_rep x
        change projX (g * rotKG (-θ) * rotKG θ) = projX g
        have h2 : rotKG (-θ) * rotKG θ = 1 := by simpa using hrot_inv (-θ)
        rw [mul_assoc, h2, mul_one]
      measurable_toFun := (hcont θ).measurable
      measurable_invFun := (hcont (-θ)).measurable }
  have hmp : MeasurePreserving e liouvilleMeasure liouvilleMeasure :=
    ⟨e.measurable, RealHaarMeasure.liouvilleMeasure_rightMul_invariant (rotKG θ)⟩
  exact hmp.integral_comp' f

/-- `K`-mode orthogonality: pairing `F * u` against `v` (where `u` has weight `k` and `v` has
    weight `k + d`) projects `F` onto its `d`-th `K`-Fourier mode `fourierMode d F`. -/
private lemma paperInner_mulOp_eq_fourierMode {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    {k d : ℤ} {u v : PhaseSpaceX → ℂ}
    (hu_sm : IsSmoothOnX u) (hv_sm : IsSmoothOnX v)
    (hu_w : HasWeight k u) (hv_w : HasWeight (k + d) v)
    (hu_L2 : MemLp u 2 liouvilleMeasure) (hv_L2 : MemLp v 2 liouvilleMeasure) :
    paperInner (mulOp F (hu_L2.toLp u)) (hv_L2.toLp v) =
      ∫ x, fourierMode d F.toFun x * (u x * star (v x)) ∂liouvilleMeasure := by
  haveI : IsProbabilityMeasure liouvilleMeasure :=
    RealCasimirBridge.isProbabilityMeasure_liouvilleMeasure
  -- Step 1: express `paperInner` as `∫ F * (u * star v)`
  have hinner : paperInner (mulOp F (hu_L2.toLp u)) (hv_L2.toLp v) =
      ∫ x, F.toFun x * (u x * star (v x)) ∂liouvilleMeasure := by
    unfold paperInner
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    let B := max 0 (sSup (Set.range fun x : PhaseSpaceX => ‖F.toFun x‖))
    have hB_nn : 0 ≤ B := le_max_left _ _
    have hB_bd : ∀ x, ‖F.toFun x‖ ≤ B :=
      fun x => le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _)
    have hmul_ae : (mulOp F (hu_L2.toLp u) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure]
        fun x => F.toFun x * (hu_L2.toLp u) x :=
      MemLp.coeFn_toLp (mul_memLp_of_bdd F.toFun F.continuous_toFun.aestronglyMeasurable B hB_nn hB_bd _)
    filter_upwards [hmul_ae, hu_L2.coeFn_toLp, hv_L2.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, starRingEnd_apply]; ring
  -- Step 2: for every `θ : ℝ`, right-`K` invariance inserts `e^{-2 i d θ}`
  have hrot : ∀ θ : ℝ,
      ∫ x, F.toFun x * (u x * star (v x)) ∂liouvilleMeasure =
      ∫ x, (F.toFun (rightMulX x (rotKG θ)) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) *
        (u x * star (v x)) ∂liouvilleMeasure := fun θ => by
    rw [← integral_rightMul_rotKG (fun x => F.toFun x * (u x * star (v x))) θ]
    congr 1; funext x
    rw [hu_w x θ, hv_w x θ, star_mul']
    have hstar_exp : star (Complex.exp (2 * ((k + d : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp (-(2 * ((k + d : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      change starRingEnd ℂ _ = _
      rw [← Complex.exp_conj]; congr 1; simp [map_mul, map_ofNat]
    rw [hstar_exp]
    have hexp : Complex.exp (2 * (k : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (-(2 * ((k + d : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc F.toFun (rightMulX x (rotKG θ)) *
            (Complex.exp (2 * (k : ℂ) * (θ : ℂ) * Complex.I) * u x *
              (Complex.exp (-(2 * ((k + d : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * star (v x)))
        = F.toFun (rightMulX x (rotKG θ)) *
            (Complex.exp (2 * (k : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(2 * ((k + d : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) *
            (u x * star (v x)) := by ring
      _ = (F.toFun (rightMulX x (rotKG θ)) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) *
            (u x * star (v x)) := by rw [hexp]
  -- Step 3: average over `θ ∈ (0, π]` and swap `∫ θ` with `∫ x` by Fubini
  let Φ : ℝ × PhaseSpaceX → ℂ := fun p =>
    (F.toFun (rightMulX p.2 (rotKG p.1)) * Complex.exp (-(2 * (d : ℂ) * (p.1 : ℂ) * Complex.I))) *
      (u p.2 * star (v p.2))
  have hΦ_int : Integrable Φ ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod liouvilleMeasure) := by
    have huv_int : Integrable (fun x => u x * star (v x)) liouvilleMeasure :=
      hu_L2.integrable_mul hv_L2.star
    let B := normC K₀ 0 F
    have hB_nn : 0 ≤ B := RealSpectralBridge.normC_nonneg K₀ 0 F
    have hdom_int : Integrable (fun p : ℝ × PhaseSpaceX => B * ‖u p.2 * star (v p.2)‖)
        ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod liouvilleMeasure) := by
      have h1 : Integrable (fun _ : ℝ => B) (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact h1.mul_prod huv_int.norm
    have hΦ_cont : Continuous Φ := by
      have hrot_cont : Continuous (fun p : ℝ × PhaseSpaceX => rightMulX p.2 (rotKG p.1)) :=
        RealSpectralBridge.continuous_rightMulX_rotKG.comp
          (f := fun p : ℝ × PhaseSpaceX => (p.2, p.1))
          (continuous_snd.prodMk continuous_fst)
      have hu_cont : Continuous u := RealHaarMeasure.continuous_of_isSmoothOnX hu_sm
      have hv_cont : Continuous v := RealHaarMeasure.continuous_of_isSmoothOnX hv_sm
      refine ((F.continuous_toFun.comp hrot_cont).mul ?_).mul
        ((hu_cont.comp continuous_snd).mul ((hv_cont.comp continuous_snd).star))
      exact Complex.continuous_exp.comp
        (Continuous.neg
          (((continuous_const (y := (2 : ℂ) * (d : ℂ))).mul
            (Complex.continuous_ofReal.comp continuous_fst)).mul
              (continuous_const (y := Complex.I))))
    refine hdom_int.mono' hΦ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Φ]
    rw [norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (-(2 * (d : ℂ) * (p.1 : ℂ) * Complex.I))‖ = 1 := by
      have : -(2 * (d : ℂ) * (p.1 : ℂ) * Complex.I) =
          ((-(2 * (d : ℝ) * p.1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
    exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero F _) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap (f := fun θ x => Φ (θ, x)) hΦ_int
  have havg : ((1 / Real.pi : ℝ) : ℂ) *
      ∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∫ x, Φ (θ, x) ∂liouvilleMeasure =
      ∫ x, F.toFun x * (u x * star (v x)) ∂liouvilleMeasure := by
    have hconst : ∀ θ : ℝ, ∫ x, Φ (θ, x) ∂liouvilleMeasure =
        ∫ x, F.toFun x * (u x * star (v x)) ∂liouvilleMeasure := fun θ => (hrot θ).symm
    simp_rw [hconst]
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.pi_pos.le, Complex.real_smul]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi_ne]
  rw [hinner, ← havg, hswap, ← MeasureTheory.integral_const_mul]
  congr 1; funext x
  have hpull : (∫ θ in Set.Ioc (0 : ℝ) Real.pi, Φ (θ, x)) =
      (∫ θ in (0 : ℝ)..Real.pi, F.toFun (rightMulX x (rotKG θ)) *
        Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) * (u x * star (v x)) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← MeasureTheory.integral_mul_const]
  rw [hpull]
  unfold fourierMode
  ring

private lemma integral_fourierMode_zero {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    ∫ x, fourierMode 0 F.toFun x ∂liouvilleMeasure = mF F := by
  haveI : IsProbabilityMeasure liouvilleMeasure :=
    RealCasimirBridge.isProbabilityMeasure_liouvilleMeasure
  have h1 := paperInner_mulOp_eq_fourierMode F (k := 0) (d := 0)
    (u := fun _ => (1 : ℂ)) (v := fun _ => (1 : ℂ))
    (by
      have heq : iwasawaPullback (fun _ => (1 : ℂ)) = fun p => if 0 < p.2.1 then (1 : ℂ) else 0 := rfl
      intro p hp
      have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [hopen.mem_nhds hp] with q hq
      unfold iwasawaPullback; simp [hq])
    (by
      intro p hp
      have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [hopen.mem_nhds hp] with q hq
      unfold iwasawaPullback; simp [hq])
    (fun _ _ => by simp) (fun _ _ => by simp) (memLp_const 1) (memLp_const 1)
  have hlhs : paperInner (mulOp F ((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))))
      ((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))) = mF F := by
    unfold paperInner mF
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    let B := max 0 (sSup (Set.range fun x : PhaseSpaceX => ‖F.toFun x‖))
    have hB_nn : 0 ≤ B := le_max_left _ _
    have hB_bd : ∀ x, ‖F.toFun x‖ ≤ B :=
      fun x => le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _)
    have hmul_ae : (mulOp F ((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure]
        fun x => F.toFun x * ((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))) x :=
      MemLp.coeFn_toLp (mul_memLp_of_bdd F.toFun F.continuous_toFun.aestronglyMeasurable
        B hB_nn hB_bd ((memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))))
    filter_upwards [hmul_ae, (memLp_const (1 : ℂ)).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]; simp
  rw [← hlhs, h1]; simp

/-- **Spectral Parseval expansion for Maass matrix coefficients (§8.1, Appendix B eq. (B.1)):**
    Proved from `inp.parseval_identity`, `K`-mode orthogonality, and `φ.psi_orthonormal`. -/
theorem parseval_maass_expansion_proved (inp : PublishedAutomorphicInputs)
    (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) (F : SmoothCompactObs K₀)
    (φ : HeckeMaassForm) (d k : ℤ) :
    ENNReal.ofReal ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) -
        (if d = 0 then mF F else 0)‖ ≤
      ∫⁻ σ, ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
         ‖∫ x, φ.psiFun k x * star (φ.psiFun (k + d) x) * star (inp.specFun d σ x) ∂liouvilleMeasure‖)
        ∂(inp.specMeas d) := by
  let H : PhaseSpaceX → ℂ := fourierMode d F.toFun
  let G : PhaseSpaceX → ℂ := fun x => star (φ.psiFun k x) * φ.psiFun (k + d) x
  have hH_sm : IsSmoothOnX H := RealSpectralBridge.fourierMode_smooth F d
  have hH_w : HasWeight d H := RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun
  have hH_supp : ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K :=
    RealSpectralBridge.fourierMode_compact_support hK₀ F d
  have hG_sm : IsSmoothOnX G := isSmoothOnX_mul (isSmoothOnX_star (φ.psiFun_smooth k)) (φ.psiFun_smooth (k + d))
  have hG_w : HasWeight d G := by
    have hw := hasWeight_star_mul (φ.psiFun_weight k) (φ.psiFun_weight (k + d))
    rw [add_sub_cancel_left] at hw
    exact hw
  have hG_rapid : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖G (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ (-(N : ℤ)) := fun N => by
    obtain ⟨C₁, hC₁, h1⟩ := inp.maass_rapid_decay φ k [] N (by simp)
    obtain ⟨C₂, hC₂, h2⟩ := inp.maass_rapid_decay φ (k + d) [] 0 (by simp)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun z θ hz => ?_⟩
    dsimp only [G]
    rw [norm_mul, norm_star]
    have hb1 := h1 z θ hz
    have hb2 := h2 z θ hz
    simp only [iterDerivLeft, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb1 hb2
    calc ‖φ.psiFun k (projX (iwasawaRaw z θ))‖ * ‖φ.psiFun (k + d) (projX (iwasawaRaw z θ))‖
        ≤ (C₁ * (z.im : ℝ) ^ (-(N : ℤ))) * C₂ :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (z.im : ℝ) ^ (-(N : ℤ)) := by ring
  obtain ⟨hspec_int, hpars⟩ := inp.parseval_identity d H G hH_sm hH_w hH_supp hG_sm hG_w hG_rapid
  have hlhs_eq : paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) =
      ∫ x, H x * star (G x) ∂liouvilleMeasure := by
    have h1 := paperInner_mulOp_eq_fourierMode F (φ.psiFun_smooth k) (φ.psiFun_smooth (k + d))
      (φ.psiFun_weight k) (φ.psiFun_weight (k + d)) (φ.psiFun_memLp k) (φ.psiFun_memLp (k + d))
    simpa [HeckeMaassForm.psiL2, H, G, star_mul', mul_comm] using h1
  have hconst_eq : (if d = 0 then (∫ x, H x ∂liouvilleMeasure) * star (∫ x, G x ∂liouvilleMeasure) else 0) =
      (if d = 0 then mF F else 0) := by
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte]
      have hH0 : ∫ x, H x ∂liouvilleMeasure = mF F := integral_fourierMode_zero F
      have hG0 : ∫ x, G x ∂liouvilleMeasure = 1 := by
        have horth : ⟪φ.psiL2 k, φ.psiL2 k⟫ = (1 : ℂ) := by
          have h := (orthonormal_iff_ite.mp φ.psi_orthonormal) k k
          change ⟪φ.psiL2 k, φ.psiL2 k⟫ = if k = k then 1 else 0 at h
          simpa only [↓reduceIte] using h
        rw [L2.inner_def] at horth
        rw [← horth]
        refine integral_congr_ae ?_
        filter_upwards [(φ.psiFun_memLp k).coeFn_toLp] with x hx
        dsimp only [G, HeckeMaassForm.psiL2]
        rw [hx, add_zero, RCLike.inner_apply, starRingEnd_apply]; ring
      rw [hH0, hG0, star_one, mul_one]
    · simp [hd]
  rw [hlhs_eq, hpars, hconst_eq, add_sub_cancel_left]
  have hstar_G : ∀ σ : inp.SpecIdx d,
      ‖(∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
        star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure)‖ =
      ‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
        ‖∫ x, φ.psiFun k x * star (φ.psiFun (k + d) x) * star (inp.specFun d σ x) ∂liouvilleMeasure‖ := by
    intro σ
    rw [norm_mul, Complex.star_def, ← integral_conj]
    congr 2; congr 1; funext x
    dsimp only [G]
    rw [← Complex.star_def, star_mul', star_mul', star_star]
  calc ENNReal.ofReal ‖∫ σ, (∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
          star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure) ∂(inp.specMeas d)‖
      ≤ ENNReal.ofReal (∫ σ, ‖(∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
          star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure)‖ ∂(inp.specMeas d)) :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ σ, ENNReal.ofReal ‖(∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
          star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure)‖ ∂(inp.specMeas d) :=
        ofReal_integral_eq_lintegral_ofReal hspec_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ = ∫⁻ σ, ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
           ‖∫ x, φ.psiFun k x * star (φ.psiFun (k + d) x) * star (inp.specFun d σ x) ∂liouvilleMeasure‖)
          ∂(inp.specMeas d) := by
        simp_rw [hstar_G]

/-- **Spectral Parseval expansion for holomorphic discrete-series matrix coefficients (§9.1, eq. (B.1)):**
    Proved from `inp.parseval_identity`, `K`-mode orthogonality, and `f.psiPlus_orthonormal`. -/
theorem parseval_holo_expansion_proved (inp : PublishedAutomorphicInputs)
    (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) (F : SmoothCompactObs K₀)
    (f : HoloHeckeCuspForm) (d : ℤ) (j : ℕ) (hjd : (0 : ℤ) ≤ (j : ℤ) + d) :
    ENNReal.ofReal ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
        (if d = 0 then mF F else 0)‖ ≤
      ∫⁻ σ, ENNReal.ofReal
        (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
         ‖∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
            star (inp.specFun d σ x) ∂liouvilleMeasure‖)
        ∂(inp.specMeas d) := by
  let j' : ℕ := ((j : ℤ) + d).toNat
  have hj'_cast : (j' : ℤ) = (j : ℤ) + d := Int.toNat_of_nonneg hjd
  let H : PhaseSpaceX → ℂ := fourierMode d F.toFun
  let G : PhaseSpaceX → ℂ := fun x => star (f.psiPlusFun j x) * f.psiPlusFun j' x
  have hH_sm : IsSmoothOnX H := RealSpectralBridge.fourierMode_smooth F d
  have hH_w : HasWeight d H := RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun
  have hH_supp : ∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K :=
    RealSpectralBridge.fourierMode_compact_support hK₀ F d
  have hG_sm : IsSmoothOnX G :=
    isSmoothOnX_mul (isSmoothOnX_star (f.psiPlusFun_smooth j)) (f.psiPlusFun_smooth j')
  have hG_w : HasWeight d G := by
    have hw := hasWeight_star_mul (f.psiPlusFun_weight j) (f.psiPlusFun_weight j')
    have hq : ((f.ℓ : ℤ) + (j' : ℤ)) - ((f.ℓ : ℤ) + (j : ℤ)) = d := by omega
    rwa [hq] at hw
  have hG_rapid : ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖G (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ (-(N : ℤ)) := fun N => by
    obtain ⟨C₁, hC₁, h1⟩ := inp.holo_rapid_decay f j [] N (by simp)
    obtain ⟨C₂, hC₂, h2⟩ := inp.holo_rapid_decay f j' [] 0 (by simp)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun z θ hz => ?_⟩
    dsimp only [G]
    rw [norm_mul, norm_star]
    have hb1 := h1 z θ hz
    have hb2 := h2 z θ hz
    simp only [iterDerivLeft, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb1 hb2
    calc ‖f.psiPlusFun j (projX (iwasawaRaw z θ))‖ * ‖f.psiPlusFun j' (projX (iwasawaRaw z θ))‖
        ≤ (C₁ * (z.im : ℝ) ^ (-(N : ℤ))) * C₂ :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (z.im : ℝ) ^ (-(N : ℤ)) := by ring
  obtain ⟨hspec_int, hpars⟩ := inp.parseval_identity d H G hH_sm hH_w hH_supp hG_sm hG_w hG_rapid
  have hlhs_eq : paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 j') =
      ∫ x, H x * star (G x) ∂liouvilleMeasure := by
    have hw2 : HasWeight (((f.ℓ : ℤ) + (j : ℤ)) + d) (f.psiPlusFun j') := by
      have hq : ((f.ℓ : ℤ) + (j : ℤ)) + d = (f.ℓ : ℤ) + (j' : ℤ) := by omega
      rw [hq]; exact f.psiPlusFun_weight j'
    have h1 := paperInner_mulOp_eq_fourierMode F (f.psiPlusFun_smooth j) (f.psiPlusFun_smooth j')
      (f.psiPlusFun_weight j) hw2 (f.psiPlusFun_memLp j) (f.psiPlusFun_memLp j')
    simpa [HoloHeckeCuspForm.psiPlusL2, H, G, star_mul', mul_comm] using h1
  have hconst_eq : (if d = 0 then (∫ x, H x ∂liouvilleMeasure) * star (∫ x, G x ∂liouvilleMeasure) else 0) =
      (if d = 0 then mF F else 0) := by
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte]
      have hj'_eq : j' = j := by dsimp [j']; omega
      have hH0 : ∫ x, H x ∂liouvilleMeasure = mF F := integral_fourierMode_zero F
      have hG0 : ∫ x, G x ∂liouvilleMeasure = 1 := by
        have horth : ⟪f.psiPlusL2 j, f.psiPlusL2 j⟫ = (1 : ℂ) := by
          have h := (orthonormal_iff_ite.mp f.psiPlus_orthonormal) j j
          change ⟪f.psiPlusL2 j, f.psiPlusL2 j⟫ = if j = j then 1 else 0 at h
          simpa only [↓reduceIte] using h
        rw [L2.inner_def] at horth
        rw [← horth]
        refine integral_congr_ae ?_
        filter_upwards [(f.psiPlusFun_memLp j).coeFn_toLp] with x hx
        dsimp only [G, HoloHeckeCuspForm.psiPlusL2]
        rw [hj'_eq, hx, RCLike.inner_apply, starRingEnd_apply]; ring
      rw [hH0, hG0, star_one, mul_one]
    · simp [hd]
  rw [hlhs_eq, hpars, hconst_eq, add_sub_cancel_left]
  have hstar_G : ∀ σ : inp.SpecIdx d,
      ‖(∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
        star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure)‖ =
      ‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
        ‖∫ x, f.psiPlusFun j x * star (f.psiPlusFun j' x) * star (inp.specFun d σ x) ∂liouvilleMeasure‖ := by
    intro σ
    rw [norm_mul, Complex.star_def, ← integral_conj]
    congr 2; congr 1; funext x
    dsimp only [G]
    rw [← Complex.star_def, star_mul', star_mul', star_star]
  calc ENNReal.ofReal ‖∫ σ, (∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
          star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure) ∂(inp.specMeas d)‖
      ≤ ENNReal.ofReal (∫ σ, ‖(∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
          star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure)‖ ∂(inp.specMeas d)) :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ σ, ENNReal.ofReal ‖(∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure) *
          star (∫ x, G x * inp.specFun d σ x ∂liouvilleMeasure)‖ ∂(inp.specMeas d) :=
        ofReal_integral_eq_lintegral_ofReal hspec_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ = ∫⁻ σ, ENNReal.ofReal
          (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
           ‖∫ x, f.psiPlusFun j x * star (f.psiPlusFun j' x) * star (inp.specFun d σ x) ∂liouvilleMeasure‖)
          ∂(inp.specMeas d) := by
        simp_rw [hstar_G]

end EffectiveQUE.RealObjects.RealParsevalBridge
