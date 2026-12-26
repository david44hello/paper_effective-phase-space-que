-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealStatements
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.RealSpectral
public import EffectiveQUE.RealBalls
public import EffectiveQUE.RealOperators
public import EffectiveQUE.RealCasimirBridge
public import EffectiveQUE.RealSpectralBridge
public import EffectiveQUE.RealParsevalBridge
public import EffectiveQUE.MaassSieveEngine
public import EffectiveQUE.MaassAssembly
public import EffectiveQUE.HoloAssembly

/-!
# Parameterized Real-Object End-to-End Assembly (`RealAssemblyCore`)

Constructs the concrete `MaassPhaseSpaceFamily`, `MaassRepData`, `HoloDiscreteSeriesFamily`, and
`HoloRepData` instances over `X = PSL(2, ℤ) \ PSL(2, ℝ)` and proves ALL FOUR printed main theorems
(`Theorem_1_1_Stmt`, `Theorem_1_2_Stmt`, `Corollary_1_3_Stmt`, `Theorem_1_4_Stmt`) from:
- `PublishedAutomorphicInputs`,
- all built modules (`RealSpectral`, `RealBalls`, `RealOperators`, `RealCasimirBridge`,
  `RealSpectralBridge`, `MaassSieveEngine`, `MaassAssembly`, `HoloAssembly`), and
- the three concrete Haar/unfolding/sieve bridge hypotheses (`h_ibp`, `h_maass_regime3`,
  `h_holo_regime3`) discharged unconditionally in `RealAssembly.lean`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealAssemblyCore

open scoped BigOperators ComplexInnerProductSpace ENNReal Classical
open MeasureTheory EffectiveQUE

/-! ### 1. Standard Constant Riemannian Metric and Compact Support Embedding -/

/-- Fixed smooth constant Euclidean metric `g = I₃` in the global Chevalley frame `{E, E_-, H}`
    (used for the metric-free Theorems 1.1, 1.2, and 1.4(1) so `C` depends ONLY on `K₀`). -/
noncomputable def stdMetric : RiemannianMetricX where
  tensor := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
  smooth_entries := fun i j => by
    unfold IsSmoothOnX
    have heq : Set.EqOn
        (iwasawaPullback fun _ : PhaseSpaceX => (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ))
        (fun _ => (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ)) {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
      intro p hp; have hp' : 0 < p.2.1 := hp; simp [iwasawaPullback, hp']
    exact contDiffOn_const.congr heq
  symm := fun _ => Matrix.isSymm_one
  posDef := fun _ v hv => by
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, v i * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * v j =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [Fin.sum_univ_three, Matrix.one_apply]; ring
    rw [hsum]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h; push Not at h
      apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 2)]
    · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1, sq_nonneg (v 2)]
    · nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_pos_of_ne_zero h2]

/-- Lift an observable supported in `K₀` to a larger support `K₁` (`K₀ ⊆ K₁`), preserving `normC`, `mF`, `mulOp`. -/
def liftObs {K₀ K₁ : Set PhaseSpaceX} (hsub : K₀ ⊆ K₁) (F : SmoothCompactObs K₀) :
    SmoothCompactObs K₁ where
  toFun := F.toFun
  smooth := F.smooth
  continuous_toFun := F.continuous_toFun
  support_subset := F.support_subset.trans hsub
  derivs_bdd := F.derivs_bdd

lemma normC_liftObs {K₀ K₁ : Set PhaseSpaceX} (hsub : K₀ ⊆ K₁) (r : ℕ)
    (F : SmoothCompactObs K₀) :
    normC K₁ r (liftObs hsub F) = normC K₀ r F := rfl

lemma mF_liftObs {K₀ K₁ : Set PhaseSpaceX} (hsub : K₀ ⊆ K₁) (F : SmoothCompactObs K₀) :
    mF (liftObs hsub F) = mF F := rfl

lemma mulOp_liftObs {K₀ K₁ : Set PhaseSpaceX} (hsub : K₀ ⊆ K₁) (F : SmoothCompactObs K₀) :
    mulOp (liftObs hsub F) = mulOp F := rfl

/-! ### 2. Modewise Multiplication Operators and Basis Action -/

lemma fourierMode_bdd {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (d : ℤ) :
    ∀ x : PhaseSpaceX, ‖fourierMode d F.toFun x‖ ≤ normC K₀ 0 F := by
  intro x
  unfold fourierMode
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_c : ‖((1 / Real.pi : ℝ) : ℂ)‖ = 1 / Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hnorm_c]
  have hle : ‖∫ θ in (0 : ℝ)..Real.pi, F.toFun (rightMulX x (rotKG θ)) *
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖ ≤ normC K₀ 0 F * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul]
    have hexp : ‖Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have h1 : -(2 * (d : ℂ) * (θ : ℂ) * Complex.I) =
          (((-(2 * (d : ℝ) * θ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    exact RealSpectralBridge.norm_toFun_le_normC_zero F _
  rw [sub_zero, abs_of_pos hpi] at hle
  calc (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, F.toFun (rightMulX x (rotKG θ)) *
          Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))‖
      ≤ (1 / Real.pi) * (normC K₀ 0 F * Real.pi) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = normC K₀ 0 F := by field_simp [hpi.ne']

/-- Bounded multiplication operator `M_{F_d} : L²(X, m) →L[ℂ] L²(X, m)`. -/
noncomputable def mulOpMode {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (d : ℤ) :
    L2X →L[ℂ] L2X :=
  mulOpBounded (fourierMode d F.toFun)
    (RealOperators.continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable
    (normC K₀ 0 F) (RealSpectralBridge.normC_nonneg K₀ 0 F) (fourierMode_bdd F d)

lemma mulOpBounded_congr_bound (φ : PhaseSpaceX → ℂ)
    (hmeas : AEStronglyMeasurable φ liouvilleMeasure)
    (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbdd₁ : ∀ x, ‖φ x‖ ≤ B₁) (hbdd₂ : ∀ x, ‖φ x‖ ≤ B₂) :
    mulOpBounded φ hmeas B₁ hB₁ hbdd₁ = mulOpBounded φ hmeas B₂ hB₂ hbdd₂ := by
  apply ContinuousLinearMap.ext; intro u; apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B₁ hB₁ hbdd₁ u),
    MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B₂ hB₂ hbdd₂ u)] with x h1 h2
  exact h1.trans h2.symm

lemma hasSum_mulOpMode {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    HasSum (fun d : ℤ => mulOpMode F d) (mulOp F) := by
  obtain ⟨C₂, hC₂, hdec₂⟩ := RealCasimirBridge.fourierMode_norm_decay K₀ 2
  let M : ℤ → ℝ := fun d => C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 F
  have hM_nn : ∀ d, 0 ≤ M d := fun d => by
    dsimp [M]; have := RealSpectralBridge.normC_nonneg K₀ 2 F; positivity
  have hM_sum : Summable M := by
    have hsumZ : Summable (fun d : ℤ => (1 + |(d : ℝ)|) ^ (-2 : ℤ)) := by
      have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)) |>.congr
          fun n => by push_cast; ring
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat.congr fun n => by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), zpow_neg,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast],
        hnat.congr fun n => by
          rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), zpow_neg,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]⟩
    exact ((hsumZ.mul_left C₂).mul_right (normC K₀ 2 F)).congr fun d => by dsimp [M]
  have hbase := RealOperators.hasSum_mulOp_fourierMode F M hM_nn hM_sum (hdec₂ F)
  refine hbase.congr_fun fun d => ?_
  exact mulOpBounded_congr_bound _ _ _ _ _ _ _ _

lemma paperInner_mulOpMode_eq_mulOp {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    {p q : ℤ} {u v : PhaseSpaceX → ℂ}
    (hu_mem : MemLp u 2 liouvilleMeasure) (hv_mem : MemLp v 2 liouvilleMeasure)
    (hu_w : HasWeight p u) (hv_w : HasWeight q v) :
    paperInner (mulOpMode F (q - p) (hu_mem.toLp u)) (hv_mem.toLp v) =
      paperInner (mulOp F (hu_mem.toLp u)) (hv_mem.toLp v) := by
  have hsum : HasSum (fun d : ℤ => paperInner (mulOpMode F d (hu_mem.toLp u)) (hv_mem.toLp v))
      (paperInner (mulOp F (hu_mem.toLp u)) (hv_mem.toLp v)) := by
    have h1 := ((ContinuousLinearMap.apply ℂ L2X (hu_mem.toLp u)).hasSum (hasSum_mulOpMode F))
    exact (innerSL ℂ (hv_mem.toLp v)).hasSum h1
  have hzero : ∀ d : ℤ, d ≠ q - p →
      paperInner (mulOpMode F d (hu_mem.toLp u)) (hv_mem.toLp v) = 0 := by
    intro d hd
    have hne : p + d ≠ q := by omega
    exact RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
      (fourierMode d F.toFun) _ _ _ _
      (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
      u v hu_mem hv_mem hu_w hv_w hne
  rw [← hsum.tsum_eq, tsum_eq_single (q - p) hzero]

/-- Centered mode operator `T_d(F) = P_W (M_{F_d} - δ_{d,0} m(F) I) P_W` compressed to `W`. -/
noncomputable def centeredModeOp (W : Submodule ℂ L2X) [CompleteSpace W]
    {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (d : ℤ) : W →L[ℂ] W :=
  RealOperators.compressSubspace W
    (mulOpMode F d - (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X)

/-- Centered full operator `P_W (M_F - m(F) I) P_W` compressed to `W`. -/
noncomputable def centeredFullOp (W : Submodule ℂ L2X) [CompleteSpace W]
    {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) : W →L[ℂ] W :=
  RealOperators.compressSubspace W (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X)

lemma norm_compressCross_le (W₁ W₂ : Submodule ℂ L2X) [CompleteSpace W₂] (T : L2X →L[ℂ] L2X) :
    ‖RealOperators.compressCross W₁ W₂ T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro u
  unfold RealOperators.compressCross
  simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL]
  calc ‖W₂.orthogonalProjection (T (u : L2X))‖
      ≤ ‖T (u : L2X)‖ := W₂.norm_orthogonalProjection_apply_le _
    _ ≤ ‖T‖ * ‖(u : L2X)‖ := T.le_opNorm _
    _ = ‖T‖ * ‖u‖ := rfl

lemma hasSum_centeredModeOp (W : Submodule ℂ L2X) [CompleteSpace W]
    {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    HasSum (centeredModeOp W F) (centeredFullOp W F) := by
  have h1 : HasSum (fun d : ℤ => mulOpMode F d -
      (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X)
      (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) := by
    have h2 : HasSum (fun d : ℤ => (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X)
        (mF F • ContinuousLinearMap.id ℂ L2X) := by
      have hite := hasSum_ite_eq (0 : ℤ) (mF F • ContinuousLinearMap.id ℂ L2X)
      refine hite.congr_fun fun d => ?_
      by_cases hd : d = 0
      · subst hd; simp
      · simp only [hd, ↓reduceIte]; exact zero_smul ℂ (ContinuousLinearMap.id ℂ L2X)
    exact (hasSum_mulOpMode F).sub h2
  let L : (L2X →L[ℂ] L2X) →L[ℂ] (W →L[ℂ] W) :=
    LinearMap.mkContinuous
      { toFun := RealOperators.compressSubspace W
        map_add' := fun A B => by
          apply ContinuousLinearMap.ext; intro u; unfold RealOperators.compressSubspace; simp
        map_smul' := fun c A => by
          apply ContinuousLinearMap.ext; intro u; unfold RealOperators.compressSubspace; simp }
      1 (fun T => by rw [one_mul]; exact norm_compressCross_le W W T)
  exact L.hasSum h1

lemma hasSum_compressCross_mulOpMode (W₁ W₂ : Submodule ℂ L2X) [CompleteSpace W₂]
    {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    HasSum (fun d : ℤ => RealOperators.compressCross W₁ W₂ (mulOpMode F d))
      (RealOperators.compressCross W₁ W₂ (mulOp F)) := by
  let L : (L2X →L[ℂ] L2X) →L[ℂ] (W₁ →L[ℂ] W₂) :=
    LinearMap.mkContinuous
      { toFun := RealOperators.compressCross W₁ W₂
        map_add' := fun A B => by
          apply ContinuousLinearMap.ext; intro u; unfold RealOperators.compressCross; simp
        map_smul' := fun c A => by
          apply ContinuousLinearMap.ext; intro u; unfold RealOperators.compressCross; simp }
      1 (fun T => by rw [one_mul]; exact norm_compressCross_le W₁ W₂ T)
  exact L.hasSum (hasSum_mulOpMode F)

lemma norm_mulOpMode_le_decay {K₀ : Set PhaseSpaceX} (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (hdec₂ : ∀ (F : SmoothCompactObs K₀) (d : ℤ) (x : PhaseSpaceX),
      ‖fourierMode d F.toFun x‖ ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 F)
    (F : SmoothCompactObs K₀) (d : ℤ) :
    ‖mulOpMode F d‖ ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 F := by
  have hnn : 0 ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 F := by
    have := RealSpectralBridge.normC_nonneg K₀ 2 F; positivity
  have heq : mulOpMode F d =
      mulOpBounded (fourierMode d F.toFun)
        (RealOperators.continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable
        (C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₀ 2 F) hnn (hdec₂ F d) :=
    mulOpBounded_congr_bound _ _ _ _ _ _ _ _
  rw [heq]
  exact RealOperators.norm_mulOpBounded_le _ _ _ hnn (hdec₂ F d)

/-- Helper: reconstruct vector in a Hilbert basis from inner products with every basis element. -/
private lemma eq_smul_hilbertBasis_of_inner {ι : Type*} [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (v : H) (i₀ : ι) (c : ℂ)
    (h0 : ∀ i, i ≠ i₀ → ⟪b i, v⟫ = 0) (hi₀ : ⟪b i₀, v⟫ = c) :
    v = c • b i₀ := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases hi : i = i₀
  · subst hi; simp [hi₀]
  · simp [h0 i hi, hi]

private lemma eq_zero_of_inner_hilbertBasis {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (v : H) (h0 : ∀ i, ⟪b i, v⟫ = 0) :
    v = 0 := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, map_zero]
  exact h0 i

private lemma continuousLinearMap_eq_zero_of_hilbertBasis {ι : Type*} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b : HilbertBasis ι ℂ H₁) (T : H₁ →L[ℂ] H₂) (h0 : ∀ i, T (b i) = 0) :
    T = 0 := by
  apply ContinuousLinearMap.ext; intro u
  have hsum := T.hasSum (b.hasSum_repr u)
  have hzero : (fun i => T (b.repr u i • b i)) = fun _ => 0 :=
    funext fun i => by rw [map_smul, h0 i, smul_zero]
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

private lemma isSelfAdjoint_sub_real_smul (T : L2X →L[ℂ] L2X) (hT : IsSelfAdjoint T)
    (c : ℂ) (hc : c.im = 0) :
    IsSelfAdjoint (T - c • ContinuousLinearMap.id ℂ L2X) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro u v
  change ⟪T u - c • u, v⟫ = ⟪u, T v - c • v⟫
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, Complex.star_def, Complex.conj_eq_iff_im.mpr hc]
  exact congrArg (· - c * ⟪u, v⟫) (hT u v)

/-! ### 3. Unified Spectral Measure `Σ d, inp.SpecIdx d` -/

abbrev UnifiedSpecIdx (inp : PublishedAutomorphicInputs) : Type :=
  Σ d : ℤ, inp.SpecIdx d

noncomputable def unifiedSpecMeas (inp : PublishedAutomorphicInputs) :
    Measure (UnifiedSpecIdx inp) :=
  Measure.sum (fun d : ℤ => (inp.specMeas d).map (Sigma.mk d))

lemma lintegral_unifiedSpecMeas_single (inp : PublishedAutomorphicInputs) (d : ℤ)
    (g : UnifiedSpecIdx inp → ℝ≥0∞)
    (hzero : ∀ d' σ, d' ≠ d → g ⟨d', σ⟩ = 0) :
    ∫⁻ p, g p ∂(unifiedSpecMeas inp) = ∫⁻ σ, g ⟨d, σ⟩ ∂(inp.specMeas d) := by
  unfold unifiedSpecMeas
  rw [lintegral_sum_measure]
  have hemb : ∀ d' : ℤ, MeasurableEmbedding (Sigma.mk d' : inp.SpecIdx d' → UnifiedSpecIdx inp) := by
    intro d'
    refine ⟨sigma_mk_injective, ?_, fun s hs => ?_⟩
    · intro t ht
      exact (MeasurableSpace.measurableSet_iInf.mp ht) d'
    · rw [MeasurableSpace.measurableSet_iInf]
      intro k
      change MeasurableSet (Sigma.mk k ⁻¹' (Sigma.mk d' '' s))
      by_cases hk : k = d'
      · subst hk
        have hpre : (Sigma.mk k ⁻¹' (Sigma.mk k '' s)) = s := Set.preimage_image_eq s sigma_mk_injective
        rwa [hpre]
      · have hpre : (Sigma.mk k ⁻¹' (Sigma.mk d' '' s)) = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
            not_exists, not_and]
          intro y _ heq
          exact hk (congrArg Sigma.fst heq).symm
        rw [hpre]; exact MeasurableSet.empty
  simp_rw [(hemb _).lintegral_map]
  rw [tsum_eq_single d]
  intro d' hd'
  have h0 : (fun σ : inp.SpecIdx d' => g ⟨d', σ⟩) = fun _ => 0 := funext fun σ => hzero d' σ hd'
  rw [h0, lintegral_zero]

lemma testSpectrumKind_mu_range (k : TestSpectrumKind) :
    1 / 4 ≤ k.mu ∨ k.mu ≤ -30 := by
  cases k with
  | maass r _ => left; simp only [TestSpectrumKind.mu]; nlinarith [sq_nonneg r]
  | eisenstein r => left; simp only [TestSpectrumKind.mu]; nlinarith [sq_nonneg r]
  | holo ℓ hℓ =>
    right; simp only [TestSpectrumKind.mu]
    have h6 : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith

/-! ### 4. Maass Family & Representation Construction (Theorems 1.1, 1.2, Corollary 1.3) -/

set_option maxHeartbeats 800000 in
theorem maass_real_theorems_from_bridges (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (h_maass_regime3 : ∀ (K₁ : Set PhaseSpaceX), IsCompact K₁ →
      ∃ (T₀ C_Z C_unf C_anc : ℝ), 3 ≤ T₀ ∧ 0 < C_Z ∧ 0 < C_unf ∧ 0 < C_anc ∧
        ∀ (φ : HeckeMaassForm),
          ∃ (Z : ℝ) (α : ℤ → ℝ),
            0 ≤ Z ∧
            (T₀ ≤ φ.t → ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 3 →
              Z ≤ C_Z * (inp.L_ad_maass φ ^ κ *
                  (Real.log φ.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
                (Real.log φ.t) ^ (-2 : ℤ))) ∧
            (T₀ ≤ φ.t → ∀ (F : SmoothCompactObs K₁) (d k : ℤ), |(k : ℝ)| ≤ φ.t ^ 2 →
              ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) - if d = 0 then mF F else 0‖ ≤
                C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * (Z + (Real.log φ.t) ^ (-2 : ℤ)) +
                  (if d = 0 then ‖mF F‖ * |1 - α k| else 0)) ∧
            (T₀ ≤ φ.t → ∀ k : ℤ, |(k : ℝ)| ≤ φ.t ^ 2 →
              |1 - α k| ≤ C_anc * (Real.log φ.t) ^ (etaParam ^ 2 / 80) *
                (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))))
    (g : RiemannianMetricX) (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (F : SmoothCompactObs K₀) (φ : HeckeMaassForm),
        let op := φ.proj.comp ((mulOp F - mF F • ContinuousLinearMap.id ℂ L2X).comp φ.proj)
        ‖op‖ ≤ C * normC K₀ maassDerivOrder F * (Real.log φ.t) ^ (-queExp) ∧
        ∀ (u v : L2X), u ∈ φ.rep → v ∈ φ.rep → ‖u‖ = 1 → ‖v‖ = 1 →
          ‖paperInner (mulOp F u) v - mF F * paperInner u v‖ ≤
            C * normC K₀ maassDerivOrder F * (Real.log φ.t) ^ (-queExp)) ∧
      (∀ (F : SmoothCompactObs K₀) (φ : HeckeMaassForm),
        (∀ (m₀ : ℤ) (ξ : ℤ → ℂ), (∀ d : ℤ, ‖ξ d‖ ≤ 1) →
          Summable (fun d : ℤ =>
            ξ d * paperInner (mulOp F (φ.canonKType m₀)) (φ.canonKType (m₀ + d))) ∧
          ‖(∑' d : ℤ, ξ d * paperInner (mulOp F (φ.canonKType m₀)) (φ.canonKType (m₀ + d))) -
              ξ 0 * mF F‖ ≤
            C * normC K₀ wignerDerivOrder F * (Real.log φ.t) ^ (-queExp)) ∧
        ‖φ.wignerDist F - mF F‖ ≤
          C * normC K₀ wignerDerivOrder F * (Real.log φ.t) ^ (-queExp)) ∧
      (∀ (φ : HeckeMaassForm) (x : PhaseSpaceX), x ∈ K₀ →
        ∀ r : ℝ, (Real.log φ.t) ^ (-ballExp) ≤ r → r ≤ r₀ →
          let op := φ.proj.comp
            ((ballMulOp g x r - ((ballMeasure g x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X).comp φ.proj)
          ‖op‖ ≤ C * ballMeasure g x r * (Real.log φ.t) ^ (-ballExp) ∧
          ∀ ψ : L2X, ψ ∈ φ.rep → ‖ψ‖ = 1 →
            |(paperInner (ballMulOp g x r ψ) ψ).re - ballMeasure g x r| ≤
              C * ballMeasure g x r * (Real.log φ.t) ^ (-ballExp)) := by
  obtain ⟨K₀', hK₀', r₀, c_vol, C_cut, hr₀_pos, hr₀_le, hc_vol, hC_cut, hmBall_lo, hcut⟩ :=
    RealBalls.radial_cutoffs_from_normal_coords inp g K₀ hK₀
  let K₁ : Set PhaseSpaceX := K₀ ∪ K₀'
  have hK₁ : IsCompact K₁ := hK₀.union hK₀'
  have hsub0 : K₀ ⊆ K₁ := Set.subset_union_left
  have hsub' : K₀' ⊆ K₁ := Set.subset_union_right
  obtain ⟨C₂, hC₂, hdec₂⟩ := RealCasimirBridge.fourierMode_norm_decay K₁ 2
  obtain ⟨C_spec, hC_spec, hreg1⟩ := RealSpectralBridge.regime1_spectral_maass inp h_ibp K₁ hK₁
    (RealParsevalBridge.parseval_maass_expansion_proved inp K₁ hK₁)
  obtain ⟨C_parseval, hC_parseval, hspecWt⟩ := RealSpectralBridge.specWeight_bound_K₀ inp h_ibp K₁ hK₁
  obtain ⟨C_lem21, hC_lem21, hlem21⟩ := RealSpectral.lemma_2_1_maass_triple_bound inp
  obtain ⟨T₀, C_Z, C_unf, C_anc, hT₀, hC_Z, hC_unf, hC_anc, hreg3⟩ := h_maass_regime3 K₁ hK₁
  let fam : MaassPhaseSpaceFamily :=
    { Obs := SmoothCompactObs K₁
      normC := normC K₁
      normC_nonneg := RealSpectralBridge.normC_nonneg K₁
      normC_mono := fun F h => RealSpectralBridge.normC_mono K₁ F h
      mF := mF
      mF_bound := RealCasimirBridge.mF_norm_le_normC_zero
      Center := {x : PhaseSpaceX // x ∈ K₀}
      r₀ := r₀
      hr₀_pos := hr₀_pos
      hr₀_le := hr₀_le
      mBall := fun x r => ballMeasure g x.1 r
      c_vol := c_vol
      hc_vol := hc_vol
      mBall_lower := fun x r hr1 hr2 => hmBall_lo x.1 x.2 r hr1 hr2
      C_HL := inp.C_HL
      hC_HL := inp.hC_HL
      C_triv := C₂ + 1
      hC_triv := by linarith
      C_spec := C_spec
      hC_spec := hC_spec
      C_I := C_lem21 * inp.C_HL
      hC_I := mul_pos hC_lem21 inp.hC_HL
      C_parseval := C_parseval
      hC_parseval := hC_parseval
      T₀ := T₀
      hT₀ := hT₀
      C_Z := C_Z
      hC_Z := hC_Z
      C_unf := C_unf
      hC_unf := hC_unf
      C_anc := C_anc
      hC_anc := hC_anc
      C_cut := C_cut
      hC_cut := hC_cut }
  obtain ⟨C, hC_pos, hT7⟩ := target7_maass_phase_space_que_assembly fam
  let mkRep : HeckeMaassForm → MaassRepData fam := fun φ =>
    let Z := (hreg3 φ).choose
    let α := (hreg3 φ).choose_spec.choose
    let hZα := (hreg3 φ).choose_spec.choose_spec
    { H := φ.rep
      ψ := RealOperators.maassHilbertBasis φ
      phase := φ.phase
      phase_zero := φ.phase_zero
      phase_norm := φ.phase_norm
      t := φ.t
      ht := φ.ht
      L := inp.L_ad_maass φ
      hL_pos := inp.L_ad_maass_pos φ
      hL_lower := inp.hl94_maass φ
      coeff := fun F d k => paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d))
      modeOp := centeredModeOp φ.rep
      modeOp_basis := fun F d k => by
        apply eq_smul_hilbertBasis_of_inner (RealOperators.maassHilbertBasis φ) _ (k + d)
        · intro m hm
          rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
            RealOperators.maassHilbertBasis_coe, RealOperators.maassHilbertBasis_coe]
          suffices hzero : ⟪φ.psiL2 m, (mulOpMode F d -
              (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X) (φ.psiL2 k)⟫ = 0 by
            rw [← inner_conj_symm, hzero]; simp
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
          have h1 : paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 m) = 0 :=
            RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
              (fourierMode d F.toFun) _ _ _ _
              (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
              (φ.psiFun k) (φ.psiFun m) (φ.psiFun_memLp k) (φ.psiFun_memLp m)
              (φ.psiFun_weight k) (φ.psiFun_weight m) (by omega)
          have h2 : ⟪φ.psiL2 m, φ.psiL2 k⟫ = if m = k then 1 else 0 :=
            (orthonormal_iff_ite.mp φ.psi_orthonormal) m k
          have hzero2 : (if d = 0 then mF F else 0) * ⟪φ.psiL2 m, φ.psiL2 k⟫ = 0 := by
            rw [h2]; split_ifs with hd hmk <;> simp_all
          change paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 m) -
            (if d = 0 then mF F else 0) * ⟪φ.psiL2 m, φ.psiL2 k⟫ = 0
          rw [h1, hzero2, sub_self]
        · rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
            RealOperators.maassHilbertBasis_coe, RealOperators.maassHilbertBasis_coe, inner_conj_symm]
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
          have h1 : paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 (k + d)) =
              paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) := by
            have hsub_eq : k + d - k = d := by omega
            have h := paperInner_mulOpMode_eq_mulOp F (φ.psiFun_memLp k)
              (φ.psiFun_memLp (k + d)) (φ.psiFun_weight k) (φ.psiFun_weight (k + d))
            rwa [hsub_eq] at h
          have h2 : (if d = 0 then mF F else 0) * ⟪φ.psiL2 (k + d), φ.psiL2 k⟫ =
              if d = 0 then mF F else 0 := by
            by_cases hd : d = 0
            · subst hd
              have h11 : ⟪φ.psiL2 (k + 0), φ.psiL2 k⟫ = 1 := by
                rw [add_zero]
                exact ((orthonormal_iff_ite.mp φ.psi_orthonormal) k k).trans (if_pos rfl)
              rw [if_pos rfl, h11, mul_one]
            · simp [hd]
          change paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 (k + d)) -
            (if d = 0 then mF F else 0) * ⟪φ.psiL2 (k + d), φ.psiL2 k⟫ = _
          rw [h1, h2]
      fullOp := centeredFullOp φ.rep
      fullOp_hasSum := hasSum_centeredModeOp φ.rep
      coeff_trivial := fun F d k => by
        have h1 : paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) =
            paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 (k + d)) := by
          have hsub_eq : k + d - k = d := by omega
          have h := (paperInner_mulOpMode_eq_mulOp F (φ.psiFun_memLp k)
            (φ.psiFun_memLp (k + d)) (φ.psiFun_weight k) (φ.psiFun_weight (k + d))).symm
          rwa [hsub_eq] at h
        rw [h1]
        have hnorm : ∀ m, ‖φ.psiL2 m‖ = 1 := φ.psi_orthonormal.1
        have hmode_bd : ‖paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 (k + d))‖ ≤
            C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F := by
          unfold paperInner
          calc ‖⟪φ.psiL2 (k + d), mulOpMode F d (φ.psiL2 k)⟫‖
              ≤ ‖φ.psiL2 (k + d)‖ * ‖mulOpMode F d (φ.psiL2 k)‖ := norm_inner_le_norm _ _
            _ ≤ 1 * (‖mulOpMode F d‖ * 1) := by
                rw [hnorm (k + d)]
                gcongr
                exact ((mulOpMode F d).le_opNorm (φ.psiL2 k)).trans (by rw [hnorm k])
            _ = ‖mulOpMode F d‖ := by ring
            _ ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F :=
                norm_mulOpMode_le_decay C₂ hC₂.le hdec₂ F d
        by_cases hd : d = 0
        · subst hd
          have hmF_le : ‖mF F‖ ≤ normC K₁ 2 F :=
            (RealCasimirBridge.mF_norm_le_normC_zero F).trans (RealSpectralBridge.normC_mono K₁ F (by norm_num))
          simp only [↓reduceIte, Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one] at hmode_bd ⊢
          calc ‖paperInner (mulOpMode F 0 (φ.psiL2 k)) (φ.psiL2 k) - mF F‖
              ≤ ‖paperInner (mulOpMode F 0 (φ.psiL2 k)) (φ.psiL2 k)‖ + ‖mF F‖ := norm_sub_le _ _
            _ ≤ C₂ * normC K₁ 2 F + normC K₁ 2 F := add_le_add hmode_bd hmF_le
            _ = (C₂ + 1) * normC K₁ 2 F := by ring
        · simp only [hd, ↓reduceIte, sub_zero]
          have hnn : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F := by
            have := RealSpectralBridge.normC_nonneg K₁ 2 F; positivity
          calc ‖paperInner (mulOpMode F d (φ.psiL2 k)) (φ.psiL2 (k + d))‖
              ≤ C₂ * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F) := by linarith
            _ ≤ (C₂ + 1) * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F) := by nlinarith
            _ = (C₂ + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F := by ring
      regime1_spectral := fun F d k => hreg1 φ F d k
      SpecIdx := UnifiedSpecIdx inp
      specMeas := unifiedSpecMeas inp
      specMu := fun p => (inp.specKind p.1 p.2).mu
      specMu_range := fun p => testSpectrumKind_mu_range (inp.specKind p.1 p.2)
      specI := fun d p k =>
        if h : p.1 = d ∧ inp.specKind p.1 p.2 ≠ .eisenstein 0 then
          RealSpectral.maassPeriod inp φ d (h.1 ▸ p.2) k
        else 0
      specI_rec := fun d p => by
        by_cases h : p.1 = d ∧ inp.specKind p.1 p.2 ≠ .eisenstein 0
        · rcases p with ⟨d', σ⟩; rcases h with ⟨h1, h2⟩; dsimp only at h1 h2; subst h1
          have hrec := RealCasimirBridge.maassPeriod_casimir_rec inp φ d' σ
          intro k
          simpa [h2] using hrec k
        · intro k
          simp only [h, ↓reduceDIte, mul_zero, add_zero, sub_self, zero_mul]
      specI_bound := fun d p k => by
        by_cases h : p.1 = d ∧ inp.specKind p.1 p.2 ≠ .eisenstein 0
        · rcases p with ⟨d', σ⟩; rcases h with ⟨h1, h2⟩; dsimp only at h1 h2; subst h1
          simp [h2]
          have h1 := hlem21 φ d' k σ h2
          have hlog_ge : 1 ≤ Real.log φ.t := by
            have he : Real.exp 1 ≤ φ.t := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith [φ.ht])
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          have hlog_neg : (Real.log φ.t) ^ (-deltaZero) ≤ 1 := by
            have hδ : 0 ≤ deltaZero := by unfold deltaZero; positivity
            calc (Real.log φ.t) ^ (-deltaZero) ≤ (Real.log φ.t) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith)
              _ = 1 := Real.rpow_zero _
          have hU_le : (1 + |(inp.specKind d' σ).mu|) ^ 2 ≤
              (2 + |(inp.specKind d' σ).mu| + |(d' : ℝ)|) ^ 2 := by
            have h0 : 0 ≤ 1 + |(inp.specKind d' σ).mu| := by positivity
            exact pow_le_pow_left₀ h0 (by linarith [abs_nonneg (d' : ℝ)]) 2
          have hL_bd := inp.hl94_maass φ
          have hlog_pos : 0 < Real.log φ.t := by linarith
          calc ‖RealSpectral.maassPeriod inp φ d' σ k‖
              ≤ C_lem21 * (1 + |(inp.specKind d' σ).mu|) ^ 2 * (inp.L_ad_maass φ)⁻¹ *
                  (Real.log φ.t) ^ (-deltaZero) := h1
            _ ≤ C_lem21 * (2 + |(inp.specKind d' σ).mu| + |(d' : ℝ)|) ^ 2 *
                  (inp.C_HL * Real.log φ.t) * 1 := by
                have := inp.hC_HL; have := inp.L_ad_maass_pos φ
                have h1nn : 0 ≤ (Real.log φ.t) ^ (-deltaZero) := Real.rpow_nonneg hlog_pos.le _
                gcongr
            _ = C_lem21 * inp.C_HL * (2 + |(inp.specKind d' σ).mu| + |(d' : ℝ)|) ^ 2 *
                  Real.log φ.t := by ring
        · simp only [h, ↓reduceDIte, norm_zero]
          have hlog_nn : 0 ≤ Real.log φ.t := Real.log_nonneg (by linarith [φ.ht])
          have := inp.hC_HL; positivity
      specWeight := fun F d p =>
        if h : p.1 = d then ‖∫ x, fourierMode d F.toFun x * inp.specFun d (h ▸ p.2) x ∂liouvilleMeasure‖
        else 0
      specWeight_nonneg := fun F d p => by split_ifs <;> positivity
      specWeight_bound := fun F d => by
        rw [lintegral_unifiedSpecMeas_single inp d _ (fun d' σ hd' => by simp [hd'])]
        simp only [↓reduceDIte]
        exact hspecWt F d
      regime2_parseval := fun F d k => by
        rw [lintegral_unifiedSpecMeas_single inp d _ (fun d' σ hd' => by simp [hd'])]
        have hcongr : (∫⁻ σ, ENNReal.ofReal
            ((if h : d = d then ‖∫ x, fourierMode d F.toFun x * inp.specFun d (h ▸ σ) x ∂liouvilleMeasure‖ else 0) *
             ‖if h : d = d ∧ inp.specKind d σ ≠ .eisenstein 0 then
                RealSpectral.maassPeriod inp φ d (h.1 ▸ σ) k else 0‖) ∂(inp.specMeas d)) =
            ∫⁻ σ, ENNReal.ofReal
              (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
               ‖RealSpectral.maassPeriod inp φ d σ k‖) ∂(inp.specMeas d) := by
          refine lintegral_congr_ae ?_
          filter_upwards [RealSpectral.eisenstein_zero_ae inp d] with σ hne
          simp [hne]
        rw [hcongr]
        exact RealParsevalBridge.parseval_maass_expansion_proved inp K₁ hK₁ F φ d k
      Z := Z
      hZ_nonneg := hZα.1
      shifted_conv_bound := hZα.2.1
      α := α
      unfolded_small_k := hZα.2.2.1
      anchor_telescoping := hZα.2.2.2
      ballOp := fun x r => RealOperators.compressSubspace φ.rep
        (ballMulOp g x.1 r - ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X)
      ballOp_selfAdjoint := fun x r => by
        apply RealOperators.compressSubspace_isSelfAdjoint
        exact isSelfAdjoint_sub_real_smul _ (RealBalls.ballMulOp_isSelfAdjoint g x.1 r) _ (Complex.ofReal_im _)
      radial_cutoff := fun x r ε hr1 hr2 hε1 hε2 => by
        obtain ⟨Fm, Fp, him, hmono, hm_im, hp_im, hm_le, hp_le, hgap, hnm, hnp⟩ :=
          hcut x.1 x.2 r ε hr1 hr2 hε1 hε2
        refine ⟨liftObs hsub' Fm, liftObs hsub' Fp, ?_, ?_, ?_, hm_im, hp_im, hm_le, hp_le, hgap, hnm, hnp⟩
        · unfold centeredFullOp mulOp
          apply RealOperators.compressSubspace_isSelfAdjoint
          exact isSelfAdjoint_sub_real_smul _
            (RealBalls.mulOpBounded_isSelfAdjoint _ _ _ _ _ fun y => (him y).1) _ hm_im
        · unfold centeredFullOp mulOp
          apply RealOperators.compressSubspace_isSelfAdjoint
          exact isSelfAdjoint_sub_real_smul _
            (RealBalls.mulOpBounded_isSelfAdjoint _ _ _ _ _ fun y => (him y).2) _ hp_im
        · intro u
          have hadd_eq : ∀ (T : L2X →L[ℂ] L2X) (c : ℂ),
              RealOperators.compressSubspace φ.rep (T - c • ContinuousLinearMap.id ℂ L2X) +
                c • ContinuousLinearMap.id ℂ φ.rep = RealOperators.compressSubspace φ.rep T := by
            intro T c; rw [RealOperators.compressSubspace_sub_smul]; abel
          change (⟪(centeredFullOp φ.rep (liftObs hsub' Fm) +
              mF (liftObs hsub' Fm) • ContinuousLinearMap.id ℂ φ.rep) u, u⟫).re ≤
            (⟪(RealOperators.compressSubspace φ.rep (ballMulOp g x.1 r -
                ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X) +
              ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ φ.rep) u, u⟫).re ∧
            (⟪(RealOperators.compressSubspace φ.rep (ballMulOp g x.1 r -
                ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X) +
              ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ φ.rep) u, u⟫).re ≤
            (⟪(centeredFullOp φ.rep (liftObs hsub' Fp) +
              mF (liftObs hsub' Fp) • ContinuousLinearMap.id ℂ φ.rep) u, u⟫).re
          unfold centeredFullOp
          rw [mulOp_liftObs, mulOp_liftObs, mF_liftObs, mF_liftObs,
            hadd_eq (mulOp Fm) (mF Fm), hadd_eq (mulOp Fp) (mF Fp),
            hadd_eq (ballMulOp g x.1 r) ((ballMeasure g x.1 r : ℝ) : ℂ)]
          simp only [RealOperators.compressSubspace_inner]
          constructor
          · exact RealBalls.mulOp_quad_le_ballMulOp Fm g x.1 r (fun y => (him y).1)
              (fun y => (hmono y).2.1) (u : L2X)
          · exact RealBalls.ballMulOp_quad_le_mulOp Fp g x.1 r (fun y => (him y).2)
              (fun y => (hmono y).2.2.1) (u : L2X) }
  refine ⟨r₀, hr₀_pos, hr₀_le, C, hC_pos, ?_, ?_, ?_⟩
  · intro F φ
    have hrep := (hT7 (mkRep φ)).1 (liftObs hsub0 F)
    have hop_norm : ‖φ.proj.comp ((mulOp F - mF F • ContinuousLinearMap.id ℂ L2X).comp φ.proj)‖ =
        ‖(mkRep φ).fullOp (liftObs hsub0 F)‖ :=
      RealOperators.norm_starProj_comp_eq_norm_compress φ.rep _
    refine ⟨?_, fun u v hu hv hun hvn => ?_⟩
    · rw [hop_norm]; exact hrep.1
    · have hinner : ‖paperInner (mulOp F u) v - mF F * paperInner u v‖ =
          ‖⟪(mkRep φ).fullOp (liftObs hsub0 F) ⟨u, hu⟩, ⟨v, hv⟩⟫‖ := by
        have heq : ⟪(mkRep φ).fullOp (liftObs hsub0 F) ⟨u, hu⟩, ⟨v, hv⟩⟫ =
            star (paperInner (mulOp F u) v - mF F * paperInner u v) := by
          change ⟪centeredFullOp φ.rep (liftObs hsub0 F) ⟨u, hu⟩, ⟨v, hv⟩⟫ = _
          unfold centeredFullOp
          rw [RealOperators.compressSubspace_inner, ← inner_conj_symm]
          change starRingEnd ℂ ⟪v, mulOp F u - mF F • u⟫ = _
          rw [inner_sub_right, inner_smul_right]; rfl
        rw [heq, norm_star]
      rw [hinner]
      exact hrep.2 ⟨u, hu⟩ ⟨v, hv⟩ hun hvn
  · intro F φ
    have hrep := hT7 (mkRep φ)
    have hcanon : ∀ (m₀ d : ℤ),
        paperInner (mulOp F (φ.canonKType m₀)) (φ.canonKType (m₀ + d)) =
          star (φ.phase m₀) * φ.phase (m₀ + d) * (mkRep φ).coeff (liftObs hsub0 F) d m₀ := by
      intro m₀ d
      change paperInner (mulOp F (star (φ.phase m₀) • φ.psiL2 m₀))
          (star (φ.phase (m₀ + d)) • φ.psiL2 (m₀ + d)) = _
      unfold paperInner
      rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]
      change φ.phase (m₀ + d) * (star (φ.phase m₀) * (mkRep φ).coeff (liftObs hsub0 F) d m₀) = _
      ring
    refine ⟨fun m₀ ξ hξ => ?_, ?_⟩
    · have h := hrep.2.1 (liftObs hsub0 F) m₀ ξ hξ
      constructor
      · exact h.1.congr fun d => by rw [hcanon]
      · have h2 := h.2
        have heq_sum : (∑' d : ℤ, ξ d * paperInner (mulOp F (φ.canonKType m₀)) (φ.canonKType (m₀ + d))) =
            ∑' d : ℤ, ξ d * (star (φ.phase m₀) * φ.phase (m₀ + d) * (mkRep φ).coeff (liftObs hsub0 F) d m₀) := by
          congr 1; funext d; rw [hcanon]
        rw [heq_sum]
        have hmF_eq : fam.mF (liftObs hsub0 F) = mF F := mF_liftObs hsub0 F
        have hnorm_eq : fam.normC wignerDerivOrder (liftObs hsub0 F) = normC K₀ wignerDerivOrder F :=
          normC_liftObs hsub0 wignerDerivOrder F
        change ‖(∑' d : ℤ, ξ d * (star ((mkRep φ).phase m₀) * (mkRep φ).phase (m₀ + d) *
            (mkRep φ).coeff (liftObs hsub0 F) d m₀)) - ξ 0 * mF F‖ ≤
          C * normC K₀ wignerDerivOrder F * (Real.log (mkRep φ).t) ^ (-queExp)
        rw [← hmF_eq, ← hnorm_eq]
        exact h2
    · have hwig : φ.wignerDist F = ∑' d : ℤ, φ.phase d * (mkRep φ).coeff (liftObs hsub0 F) d 0 := by
        unfold HeckeMaassForm.wignerDist
        congr 1; funext d
        have hc := hcanon 0 d
        rw [φ.phase_zero, star_one, one_mul, zero_add] at hc
        exact hc
      rw [hwig]
      exact hrep.2.2.1 (liftObs hsub0 F)
  · intro φ x hx r hr1 hr2
    have hrep := (hT7 (mkRep φ)).2.2.2 ⟨x, hx⟩ r hr1 hr2
    have hop_norm : ‖φ.proj.comp ((ballMulOp g x r -
          ((ballMeasure g x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X).comp φ.proj)‖ =
        ‖(mkRep φ).ballOp ⟨x, hx⟩ r‖ :=
      RealOperators.norm_starProj_comp_eq_norm_compress φ.rep _
    refine ⟨?_, fun ψ hψ hψn => ?_⟩
    · rw [hop_norm]; exact hrep.1
    · have hre : (paperInner (ballMulOp g x r ψ) ψ).re - ballMeasure g x r =
          (⟪(mkRep φ).ballOp ⟨x, hx⟩ r ⟨ψ, hψ⟩, ⟨ψ, hψ⟩⟫).re := by
        have h1 : ⟪(mkRep φ).ballOp ⟨x, hx⟩ r ⟨ψ, hψ⟩, ⟨ψ, hψ⟩⟫ =
            star (paperInner (ballMulOp g x r ψ) ψ - ((ballMeasure g x r : ℝ) : ℂ)) := by
          change ⟪RealOperators.compressSubspace φ.rep _ ⟨ψ, hψ⟩, ⟨ψ, hψ⟩⟫ = _
          rw [RealOperators.compressSubspace_inner, ← inner_conj_symm]
          have hn1 : ⟪ψ, ψ⟫ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hψn]; simp
          change starRingEnd ℂ ⟪ψ, ballMulOp g x r ψ - ((ballMeasure g x r : ℝ) : ℂ) • ψ⟫ = _
          rw [inner_sub_right, inner_smul_right, hn1, mul_one]; rfl
        rw [h1, Complex.star_def, Complex.conj_re, Complex.sub_re, Complex.ofReal_re]
      rw [hre]
      exact hrep.2 ⟨ψ, hψ⟩ hψn

/-! ### 5. Holomorphic Discrete-Series Family & Construction (Theorem 1.4) -/

set_option maxHeartbeats 1600000 in
theorem holo_real_theorems_from_bridges (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (h_holo_regime3 : ∀ (K₁ : Set PhaseSpaceX), IsCompact K₁ →
      ∃ (L₀ : ℕ) (C_holo_small : ℝ), 6 ≤ L₀ ∧ 0 < C_holo_small ∧
        ∀ (f : HoloHeckeCuspForm),
          L₀ ≤ f.ℓ → inp.L_ad_holo f < (Real.log (f.ℓ : ℝ)) ^ (-etaParam) →
          ∀ (F : SmoothCompactObs K₁) (d : ℤ) (j : ℕ),
            ((f.ℓ + j : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ 2 → (0 : ℤ) ≤ (j : ℤ) + d →
            ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
                (if d = 0 then mF F else 0)‖ ≤
              C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F *
                (inp.L_ad_holo f ^ (etaParam / 2) *
                    (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
                  (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3)))
    (g : RiemannianMetricX) (K₀ : Set PhaseSpaceX) (hK₀ : IsCompact K₀) :
    ∃ (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (f : HoloHeckeCuspForm) (F : SmoothCompactObs K₀) (P : L2X →L[ℂ] L2X),
        (P = f.projPlus ∨ P = f.projMinus ∨ P = f.projSum) →
        ‖P.comp ((mulOp F - mF F • ContinuousLinearMap.id ℂ L2X).comp P)‖ ≤
          C * normC K₀ wignerDerivOrder F * (Real.log (f.ℓ : ℝ)) ^ (-queExp)) ∧
      (∀ (f : HoloHeckeCuspForm) (x : PhaseSpaceX), x ∈ K₀ →
        ∀ r : ℝ, (Real.log (f.ℓ : ℝ)) ^ (-ballExp) ≤ r → r ≤ r₀ →
          ∀ (P : L2X →L[ℂ] L2X),
            (P = f.projPlus ∨ P = f.projMinus ∨ P = f.projSum) →
            ‖P.comp ((ballMulOp g x r -
              ((ballMeasure g x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X).comp P)‖ ≤
              C * ballMeasure g x r * (Real.log (f.ℓ : ℝ)) ^ (-ballExp)) := by
  obtain ⟨K₀', hK₀', r₀, c_vol, C_cut, hr₀_pos, hr₀_le, hc_vol, hC_cut, hmBall_lo, hcut⟩ :=
    RealBalls.radial_cutoffs_from_normal_coords inp g K₀ hK₀
  let K₁ : Set PhaseSpaceX := K₀ ∪ K₀'
  have hK₁ : IsCompact K₁ := hK₀.union hK₀'
  have hsub0 : K₀ ⊆ K₁ := Set.subset_union_left
  have hsub' : K₀' ⊆ K₁ := Set.subset_union_right
  obtain ⟨C₂, hC₂, hdec₂⟩ := RealCasimirBridge.fourierMode_norm_decay K₁ 2
  obtain ⟨C_spec, hC_spec, hreg1⟩ := RealSpectralBridge.regime1_spectral_holo inp h_ibp K₁ hK₁
    (RealParsevalBridge.parseval_holo_expansion_proved inp K₁ hK₁)
  obtain ⟨C_parseval, hC_parseval, hspecWt⟩ := RealSpectralBridge.specWeight_bound_K₀ inp h_ibp K₁ hK₁
  obtain ⟨C_sec91, hC_sec91, hsec91⟩ := RealSpectral.sec9_1_holo_triple_bound inp
  obtain ⟨L₀, C_holo_small, hL₀, hC_holo_small, hreg3⟩ := h_holo_regime3 K₁ hK₁
  let fam : HoloDiscreteSeriesFamily :=
    { Obs := SmoothCompactObs K₁
      normC := normC K₁
      normC_nonneg := RealSpectralBridge.normC_nonneg K₁
      normC_mono := fun F h => RealSpectralBridge.normC_mono K₁ F h
      mF := mF
      mF_bound := RealCasimirBridge.mF_norm_le_normC_zero
      conjObs := RealOperators.conjObs
      normC_conjObs := fun r F => (RealOperators.normC_conjObs r F).le
      mF_conjObs := RealOperators.mF_conjObs
      Center := {x : PhaseSpaceX // x ∈ K₀}
      r₀ := r₀
      hr₀_pos := hr₀_pos
      hr₀_le := hr₀_le
      mBall := fun x r => ballMeasure g x.1 r
      c_vol := c_vol
      hc_vol := hc_vol
      mBall_lower := fun x r hr1 hr2 => hmBall_lo x.1 x.2 r hr1 hr2
      C_HS := inp.C_HL
      hC_HS := inp.hC_HL
      C_cross := C₂
      hC_cross := hC₂
      C_triv := C₂ + 1
      hC_triv := by linarith
      C_spec := C_spec
      hC_spec := hC_spec
      C_I := C_sec91 * inp.C_HL
      hC_I := mul_pos hC_sec91 inp.hC_HL
      C_parseval := C_parseval
      hC_parseval := hC_parseval
      L₀ := L₀
      hL₀ := hL₀
      C_holo_small := C_holo_small
      hC_holo_small := hC_holo_small
      C_cut := C_cut
      hC_cut := hC_cut }
  obtain ⟨C, hC_pos, hT8⟩ := target8_holo_discrete_series_que_assembly fam
  have hminus_w : ∀ (f : HoloHeckeCuspForm) (j : ℕ),
      HasWeight (-((f.ℓ : ℤ) + (j : ℤ))) (fun x => star (f.psiPlusFun j x)) := by
    intro f j x θ
    dsimp only
    rw [f.psiPlusFun_weight j x θ, star_mul']
    have hexp : star (Complex.exp (2 * (((f.ℓ : ℤ) + (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        Complex.exp (2 * (((-((f.ℓ : ℤ) + (j : ℤ)) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I, map_ofNat]
      ring
    rw [hexp, mul_comm]
  let mkRep : HoloHeckeCuspForm → HoloRepData fam := fun f =>
    { H_plus := f.repPlus
      H_minus := f.repMinus
      ψPlus := RealOperators.holoHilbertBasisPlus f
      ψMinus := RealOperators.holoHilbertBasisMinus f
      ℓ := f.ℓ
      hℓ := f.hℓ
      L := inp.L_ad_holo f
      hL_pos := inp.L_ad_holo_pos f
      hL_lower := inp.hl94_holo f
      coeffPlus := fun F d j =>
        if (0 : ℤ) ≤ (j : ℤ) + d then
          paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat)
        else 0
      coeffMinus := fun F d j =>
        if (0 : ℤ) ≤ (j : ℤ) - d then
          paperInner (mulOp F (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat)
        else 0
      modeOpPlus := centeredModeOp f.repPlus
      modeOpPlus_basis := fun F d j => by
        by_cases hjd : (0 : ℤ) ≤ (j : ℤ) + d
        · simp only [hjd, ↓reduceIte]
          apply eq_smul_hilbertBasis_of_inner (RealOperators.holoHilbertBasisPlus f) _ ((j : ℤ) + d).toNat
          · intro m hm
            rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
              RealOperators.holoHilbertBasisPlus_coe, RealOperators.holoHilbertBasisPlus_coe]
            suffices hzero : ⟪f.psiPlusL2 m, (mulOpMode F d -
                (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X) (f.psiPlusL2 j)⟫ = 0 by
              rw [← inner_conj_symm, hzero]; simp
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
            have hne : ((f.ℓ : ℤ) + (j : ℤ)) + d ≠ ((f.ℓ : ℤ) + (m : ℤ)) := by omega
            have h1 : paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 m) = 0 :=
              RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
                (fourierMode d F.toFun) _ _ _ _
                (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
                (f.psiPlusFun j) (f.psiPlusFun m) (f.psiPlusFun_memLp j) (f.psiPlusFun_memLp m)
                (f.psiPlusFun_weight j) (f.psiPlusFun_weight m) hne
            have h2 : (if d = 0 then mF F else 0) * ⟪f.psiPlusL2 m, f.psiPlusL2 j⟫ = 0 := by
              have horth : ⟪f.psiPlusL2 m, f.psiPlusL2 j⟫ = if m = j then 1 else 0 :=
                (orthonormal_iff_ite.mp f.psiPlus_orthonormal) m j
              rw [horth]
              split_ifs with hd hmj <;> simp_all
            change paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 m) -
              (if d = 0 then mF F else 0) * ⟪f.psiPlusL2 m, f.psiPlusL2 j⟫ = 0
            rw [h1, h2, sub_self]
          · rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
              RealOperators.holoHilbertBasisPlus_coe, RealOperators.holoHilbertBasisPlus_coe, inner_conj_symm]
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
            have h1 : paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) =
                paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) := by
              have hsub_eq : ((f.ℓ : ℤ) + (((j : ℤ) + d).toNat : ℤ)) - ((f.ℓ : ℤ) + (j : ℤ)) = d := by omega
              have h := paperInner_mulOpMode_eq_mulOp F (f.psiPlusFun_memLp j)
                (f.psiPlusFun_memLp ((j : ℤ) + d).toNat)
                (f.psiPlusFun_weight j) (f.psiPlusFun_weight ((j : ℤ) + d).toNat)
              rwa [hsub_eq] at h
            have h2 : (if d = 0 then mF F else 0) * ⟪f.psiPlusL2 ((j : ℤ) + d).toNat, f.psiPlusL2 j⟫ =
                if d = 0 then mF F else 0 := by
              by_cases hd : d = 0
              · subst hd
                have h11 : ⟪f.psiPlusL2 ((j : ℤ) + 0).toNat, f.psiPlusL2 j⟫ = 1 := by
                  have hj0 : ((j : ℤ) + 0).toNat = j := by omega
                  rw [hj0]
                  exact ((orthonormal_iff_ite.mp f.psiPlus_orthonormal) j j).trans (if_pos rfl)
                rw [if_pos rfl, h11, mul_one]
              · simp [hd]
            change paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
              (if d = 0 then mF F else 0) * ⟪f.psiPlusL2 ((j : ℤ) + d).toNat, f.psiPlusL2 j⟫ = _
            rw [h1, h2]
        · simp only [hjd, ↓reduceIte]
          apply eq_zero_of_inner_hilbertBasis (RealOperators.holoHilbertBasisPlus f)
          intro m
          rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
            RealOperators.holoHilbertBasisPlus_coe, RealOperators.holoHilbertBasisPlus_coe]
          suffices hzero : ⟪f.psiPlusL2 m, (mulOpMode F d -
              (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X) (f.psiPlusL2 j)⟫ = 0 by
            rw [← inner_conj_symm, hzero]; simp
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
          have hne : ((f.ℓ : ℤ) + (j : ℤ)) + d ≠ ((f.ℓ : ℤ) + (m : ℤ)) := by omega
          have hd0 : d ≠ 0 := by omega
          have h1 : paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 m) = 0 :=
            RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
              (fourierMode d F.toFun) _ _ _ _
              (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
              (f.psiPlusFun j) (f.psiPlusFun m) (f.psiPlusFun_memLp j) (f.psiPlusFun_memLp m)
              (f.psiPlusFun_weight j) (f.psiPlusFun_weight m) hne
          change paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 m) -
            (if d = 0 then mF F else 0) * ⟪f.psiPlusL2 m, f.psiPlusL2 j⟫ = 0
          rw [h1]; simp [hd0]
      modeOpMinus := centeredModeOp f.repMinus
      modeOpMinus_basis := fun F d j => by
        by_cases hjd : (0 : ℤ) ≤ (j : ℤ) - d
        · simp only [hjd, ↓reduceIte]
          apply eq_smul_hilbertBasis_of_inner (RealOperators.holoHilbertBasisMinus f) _ ((j : ℤ) - d).toNat
          · intro m hm
            rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
              RealOperators.holoHilbertBasisMinus_coe, RealOperators.holoHilbertBasisMinus_coe]
            suffices hzero : ⟪f.psiMinusL2 m, (mulOpMode F d -
                (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X) (f.psiMinusL2 j)⟫ = 0 by
              rw [← inner_conj_symm, hzero]; simp
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
            have hne : (-((f.ℓ : ℤ) + (j : ℤ))) + d ≠ (-((f.ℓ : ℤ) + (m : ℤ))) := by omega
            have h1 : paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 m) = 0 :=
              RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
                (fourierMode d F.toFun) _ _ _ _
                (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
                (fun x => star (f.psiPlusFun j x)) (fun x => star (f.psiPlusFun m x))
                (f.psiMinusFun_memLp j) (f.psiMinusFun_memLp m)
                (hminus_w f j) (hminus_w f m) hne
            have h2 : (if d = 0 then mF F else 0) * ⟪f.psiMinusL2 m, f.psiMinusL2 j⟫ = 0 := by
              have horth : ⟪f.psiMinusL2 m, f.psiMinusL2 j⟫ = if m = j then 1 else 0 :=
                (orthonormal_iff_ite.mp f.psiMinus_orthonormal) m j
              rw [horth]
              split_ifs with hd hmj <;> simp_all
            change paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 m) -
              (if d = 0 then mF F else 0) * ⟪f.psiMinusL2 m, f.psiMinusL2 j⟫ = 0
            rw [h1, h2, sub_self]
          · rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
              RealOperators.holoHilbertBasisMinus_coe, RealOperators.holoHilbertBasisMinus_coe, inner_conj_symm]
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
            have h1 : paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat) =
                paperInner (mulOp F (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat) := by
              have hsub_eq : (-((f.ℓ : ℤ) + (((j : ℤ) - d).toNat : ℤ))) - (-((f.ℓ : ℤ) + (j : ℤ))) = d := by omega
              have h := paperInner_mulOpMode_eq_mulOp F (f.psiMinusFun_memLp j)
                (f.psiMinusFun_memLp ((j : ℤ) - d).toNat)
                (hminus_w f j) (hminus_w f ((j : ℤ) - d).toNat)
              rwa [hsub_eq] at h
            have h2 : (if d = 0 then mF F else 0) * ⟪f.psiMinusL2 ((j : ℤ) - d).toNat, f.psiMinusL2 j⟫ =
                if d = 0 then mF F else 0 := by
              by_cases hd : d = 0
              · subst hd
                have h11 : ⟪f.psiMinusL2 ((j : ℤ) - 0).toNat, f.psiMinusL2 j⟫ = 1 := by
                  have hj0 : ((j : ℤ) - 0).toNat = j := by omega
                  rw [hj0]
                  exact ((orthonormal_iff_ite.mp f.psiMinus_orthonormal) j j).trans (if_pos rfl)
                rw [if_pos rfl, h11, mul_one]
              · simp [hd]
            change paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat) -
              (if d = 0 then mF F else 0) * ⟪f.psiMinusL2 ((j : ℤ) - d).toNat, f.psiMinusL2 j⟫ = _
            rw [h1, h2]
        · simp only [hjd, ↓reduceIte]
          apply eq_zero_of_inner_hilbertBasis (RealOperators.holoHilbertBasisMinus f)
          intro m
          rw [← inner_conj_symm, centeredModeOp, RealOperators.compressSubspace_inner,
            RealOperators.holoHilbertBasisMinus_coe, RealOperators.holoHilbertBasisMinus_coe]
          suffices hzero : ⟪f.psiMinusL2 m, (mulOpMode F d -
              (if d = 0 then mF F else 0) • ContinuousLinearMap.id ℂ L2X) (f.psiMinusL2 j)⟫ = 0 by
            rw [← inner_conj_symm, hzero]; simp
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right]
          have hne : (-((f.ℓ : ℤ) + (j : ℤ))) + d ≠ (-((f.ℓ : ℤ) + (m : ℤ))) := by omega
          have hd0 : d ≠ 0 := by omega
          have h1 : paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 m) = 0 :=
            RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
              (fourierMode d F.toFun) _ _ _ _
              (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
              (fun x => star (f.psiPlusFun j x)) (fun x => star (f.psiPlusFun m x))
              (f.psiMinusFun_memLp j) (f.psiMinusFun_memLp m)
              (hminus_w f j) (hminus_w f m) hne
          change paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 m) -
            (if d = 0 then mF F else 0) * ⟪f.psiMinusL2 m, f.psiMinusL2 j⟫ = 0
          rw [h1]; simp [hd0]
      fullOpPlus := centeredFullOp f.repPlus
      fullOpPlus_hasSum := hasSum_centeredModeOp f.repPlus
      fullOpMinus := centeredFullOp f.repMinus
      fullOpMinus_hasSum := hasSum_centeredModeOp f.repMinus
      crossPM := fun F => RealOperators.compressCross f.repPlus f.repMinus (mulOp F)
      crossMP := fun F => RealOperators.compressCross f.repMinus f.repPlus (mulOp F)
      crossModePM := fun F d => RealOperators.compressCross f.repPlus f.repMinus (mulOpMode F d)
      crossModeMP := fun F d => RealOperators.compressCross f.repMinus f.repPlus (mulOpMode F d)
      crossPM_hasSum := hasSum_compressCross_mulOpMode f.repPlus f.repMinus
      crossMP_hasSum := hasSum_compressCross_mulOpMode f.repMinus f.repPlus
      crossModePM_vanish := fun F d hd => by
        apply continuousLinearMap_eq_zero_of_hilbertBasis (RealOperators.holoHilbertBasisPlus f)
        intro j
        apply eq_zero_of_inner_hilbertBasis (RealOperators.holoHilbertBasisMinus f)
        intro m
        rw [← inner_conj_symm, RealOperators.compressCross_inner, RealOperators.holoHilbertBasisPlus_coe,
          RealOperators.holoHilbertBasisMinus_coe]
        have hdZ : |d| < 2 * (f.ℓ : ℤ) := by exact_mod_cast hd
        have habs : -(2 * (f.ℓ : ℤ)) < d ∧ d < 2 * (f.ℓ : ℤ) := abs_lt.mp hdZ
        have hne : ((f.ℓ : ℤ) + (j : ℤ)) + d ≠ (-((f.ℓ : ℤ) + (m : ℤ))) := by omega
        have h0 : paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiMinusL2 m) = 0 :=
          RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
            (fourierMode d F.toFun) _ _ _ _
            (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
            (f.psiPlusFun j) (fun x => star (f.psiPlusFun m x))
            (f.psiPlusFun_memLp j) (f.psiMinusFun_memLp m)
            (f.psiPlusFun_weight j) (hminus_w f m) hne
        change starRingEnd ℂ ⟪(mulOpMode F d) (f.psiPlusL2 j), f.psiMinusL2 m⟫ = 0
        rw [← inner_conj_symm]; change starRingEnd ℂ (starRingEnd ℂ (paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiMinusL2 m))) = 0
        rw [h0]; simp
      crossModeMP_vanish := fun F d hd => by
        apply continuousLinearMap_eq_zero_of_hilbertBasis (RealOperators.holoHilbertBasisMinus f)
        intro j
        apply eq_zero_of_inner_hilbertBasis (RealOperators.holoHilbertBasisPlus f)
        intro m
        rw [← inner_conj_symm, RealOperators.compressCross_inner, RealOperators.holoHilbertBasisMinus_coe,
          RealOperators.holoHilbertBasisPlus_coe]
        have hdZ : |d| < 2 * (f.ℓ : ℤ) := by exact_mod_cast hd
        have habs : -(2 * (f.ℓ : ℤ)) < d ∧ d < 2 * (f.ℓ : ℤ) := abs_lt.mp hdZ
        have hne : (-((f.ℓ : ℤ) + (j : ℤ))) + d ≠ ((f.ℓ : ℤ) + (m : ℤ)) := by omega
        have h0 : paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiPlusL2 m) = 0 :=
          RealOperators.paperInner_mulOpBounded_eq_zero_of_weight
            (fourierMode d F.toFun) _ _ _ _
            (RealCasimirBridge.fourierMode_hasWeight d F.toFun F.continuous_toFun)
            (fun x => star (f.psiPlusFun j x)) (f.psiPlusFun m)
            (f.psiMinusFun_memLp j) (f.psiPlusFun_memLp m)
            (hminus_w f j) (f.psiPlusFun_weight m) hne
        change starRingEnd ℂ ⟪(mulOpMode F d) (f.psiMinusL2 j), f.psiPlusL2 m⟫ = 0
        rw [← inner_conj_symm]; change starRingEnd ℂ (starRingEnd ℂ (paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiPlusL2 m))) = 0
        rw [h0]; simp
      crossModePM_bound := fun F d =>
        (norm_compressCross_le f.repPlus f.repMinus (mulOpMode F d)).trans
          (norm_mulOpMode_le_decay C₂ hC₂.le hdec₂ F d)
      crossModeMP_bound := fun F d =>
        (norm_compressCross_le f.repMinus f.repPlus (mulOpMode F d)).trans
          (norm_mulOpMode_le_decay C₂ hC₂.le hdec₂ F d)
      coeff_conj_symm := fun F d j => by
        by_cases hjd : (0 : ℤ) ≤ (j : ℤ) - d
        · have hjd' : (0 : ℤ) ≤ (j : ℤ) + (-d) := by omega
          simp only [hjd, hjd', ↓reduceIte, neg_eq_zero]
          have hsub_eq : ((j : ℤ) + -d).toNat = ((j : ℤ) - d).toNat := by congr 1
          rw [hsub_eq]
          have hm1 : paperInner (mulOp F (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat) =
              paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat) := by
            have heq : (-((f.ℓ : ℤ) + (((j : ℤ) - d).toNat : ℤ))) - (-((f.ℓ : ℤ) + (j : ℤ))) = d := by omega
            have h := (paperInner_mulOpMode_eq_mulOp F (f.psiMinusFun_memLp j)
              (f.psiMinusFun_memLp ((j : ℤ) - d).toNat)
              (hminus_w f j) (hminus_w f ((j : ℤ) - d).toNat)).symm
            rwa [heq] at h
          have hm2 : paperInner (mulOp (RealOperators.conjObs F) (f.psiPlusL2 j))
              (f.psiPlusL2 ((j : ℤ) - d).toNat) =
              paperInner (mulOpMode (RealOperators.conjObs F) (-d) (f.psiPlusL2 j))
                (f.psiPlusL2 ((j : ℤ) - d).toNat) := by
            have heq : ((f.ℓ : ℤ) + (((j : ℤ) - d).toNat : ℤ)) - ((f.ℓ : ℤ) + (j : ℤ)) = -d := by omega
            have h := (paperInner_mulOpMode_eq_mulOp (RealOperators.conjObs F) (f.psiPlusFun_memLp j)
              (f.psiPlusFun_memLp ((j : ℤ) - d).toNat)
              (f.psiPlusFun_weight j) (f.psiPlusFun_weight ((j : ℤ) - d).toNat)).symm
            rwa [heq] at h
          have hsym := RealOperators.holo_coeff_conj_symm f F d j (normC K₁ 0 F)
            (RealSpectralBridge.normC_nonneg K₁ 0 F) (fourierMode_bdd F d)
          have hmode_conj : mulOpBounded (fourierMode (-d) (RealOperators.conjObs F).toFun)
              (RealOperators.continuous_fourierMode (-d) (RealOperators.conjObs F).toFun
                (RealOperators.conjObs F).continuous_toFun).aestronglyMeasurable
              (normC K₁ 0 F) (RealSpectralBridge.normC_nonneg K₁ 0 F)
              (fun x => by
                change ‖fourierMode (-d) (fun y => star (F.toFun y)) x‖ ≤ normC K₁ 0 F
                rw [RealOperators.fourierMode_conj, norm_star]; exact fourierMode_bdd F d x) =
              mulOpMode (RealOperators.conjObs F) (-d) :=
            mulOpBounded_congr_bound _ _ _ _ _ _ _ _
          rw [hm1, hm2]
          -- `hsym` matches `mulOpMode F d` on LHS and `mulOpMode (conjObs F) (-d)` on RHS!
          have hsym' : ‖paperInner (mulOpMode F d (f.psiMinusL2 j)) (f.psiMinusL2 ((j : ℤ) - d).toNat) -
                (if d = 0 then mF F else 0)‖ =
              ‖paperInner (mulOpMode (RealOperators.conjObs F) (-d) (f.psiPlusL2 j))
                (f.psiPlusL2 ((j : ℤ) - d).toNat) -
                (if d = 0 then mF (RealOperators.conjObs F) else 0)‖ := by
            have h1 := hsym
            dsimp only at h1
            rw [hmode_conj, hsub_eq] at h1
            simpa only [mulOpMode, neg_eq_zero] using h1
          exact hsym'.le
        · have hjd' : ¬ (0 : ℤ) ≤ (j : ℤ) + (-d) := by omega
          have hd0 : d ≠ 0 := by omega
          simp only [hjd, hjd', hd0, neg_eq_zero, ↓reduceIte, sub_zero, norm_zero, le_rfl]
      coeffPlus_trivial := fun F d j => by
        by_cases hjd : (0 : ℤ) ≤ (j : ℤ) + d
        · simp only [hjd, ↓reduceIte]
          have h1 : paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) =
              paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) := by
            have hsub_eq : ((f.ℓ : ℤ) + (((j : ℤ) + d).toNat : ℤ)) - ((f.ℓ : ℤ) + (j : ℤ)) = d := by omega
            have h := (paperInner_mulOpMode_eq_mulOp F (f.psiPlusFun_memLp j)
              (f.psiPlusFun_memLp ((j : ℤ) + d).toNat)
              (f.psiPlusFun_weight j) (f.psiPlusFun_weight ((j : ℤ) + d).toNat)).symm
            rwa [hsub_eq] at h
          rw [h1]
          have hnorm : ∀ m, ‖f.psiPlusL2 m‖ = 1 := f.psiPlus_orthonormal.1
          have hmode_bd : ‖paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat)‖ ≤
              C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F := by
            unfold paperInner
            calc ‖⟪f.psiPlusL2 ((j : ℤ) + d).toNat, mulOpMode F d (f.psiPlusL2 j)⟫‖
                ≤ ‖f.psiPlusL2 ((j : ℤ) + d).toNat‖ * ‖mulOpMode F d (f.psiPlusL2 j)‖ := norm_inner_le_norm _ _
              _ ≤ 1 * (‖mulOpMode F d‖ * 1) := by
                  rw [hnorm _]
                  gcongr
                  exact ((mulOpMode F d).le_opNorm (f.psiPlusL2 j)).trans (by rw [hnorm j])
              _ = ‖mulOpMode F d‖ := by ring
              _ ≤ C₂ * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F :=
                  norm_mulOpMode_le_decay C₂ hC₂.le hdec₂ F d
          by_cases hd : d = 0
          · subst hd
            have hmF_le : ‖mF F‖ ≤ normC K₁ 2 F :=
              (RealCasimirBridge.mF_norm_le_normC_zero F).trans (RealSpectralBridge.normC_mono K₁ F (by norm_num))
            simp only [↓reduceIte, Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one] at hmode_bd ⊢
            calc ‖paperInner (mulOpMode F 0 (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat) - mF F‖
                ≤ ‖paperInner (mulOpMode F 0 (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)‖ + ‖mF F‖ :=
                  norm_sub_le _ _
              _ ≤ C₂ * normC K₁ 2 F + normC K₁ 2 F := by
                  have hmode_bd' : ‖paperInner (mulOpMode F 0 (f.psiPlusL2 j))
                      (f.psiPlusL2 ((j : ℤ) + 0).toNat)‖ ≤ C₂ * normC K₁ 2 F := by
                    simpa using hmode_bd
                  exact add_le_add hmode_bd' hmF_le
              _ = (C₂ + 1) * normC K₁ 2 F := by ring
          · simp only [hd, ↓reduceIte, sub_zero]
            have hnn : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F := by
              have := RealSpectralBridge.normC_nonneg K₁ 2 F; positivity
            calc ‖paperInner (mulOpMode F d (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat)‖
                ≤ C₂ * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F) := by linarith
              _ ≤ (C₂ + 1) * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F) := by nlinarith
              _ = (C₂ + 1) * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 2 F := by ring
        · have hd0 : d ≠ 0 := by omega
          simp only [hjd, hd0, ↓reduceIte, sub_zero, norm_zero]
          have := RealSpectralBridge.normC_nonneg K₁ 2 F; positivity
      regime1_spectral := fun F d j => by
        by_cases hjd : (0 : ℤ) ≤ (j : ℤ) + d
        · simp only [hjd, ↓reduceIte]; exact hreg1 f F d j hjd
        · have hd0 : d ≠ 0 := by omega
          simp only [hjd, hd0, ↓reduceIte, sub_zero, norm_zero]
          have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
          have hlog_pos : 0 < Real.log (f.ℓ : ℝ) := Real.log_pos (by linarith)
          have := RealSpectralBridge.normC_nonneg K₁ 10 F; have := inp.L_ad_holo_pos f; positivity
      SpecIdx := UnifiedSpecIdx inp
      specMeas := unifiedSpecMeas inp
      specMu := fun p => (inp.specKind p.1 p.2).mu
      specMu_range := fun p => testSpectrumKind_mu_range (inp.specKind p.1 p.2)
      specI := fun d p k =>
        if h : p.1 = d ∧ inp.specKind p.1 p.2 ≠ .eisenstein 0 then
          RealSpectral.holoPeriod inp f d (h.1 ▸ p.2) k
        else 0
      specI_rec := fun d p => by
        by_cases h : p.1 = d ∧ inp.specKind p.1 p.2 ≠ .eisenstein 0
        · rcases p with ⟨d', σ⟩; rcases h with ⟨h1, h2⟩; dsimp only at h1 h2; subst h1
          have hrec := RealCasimirBridge.holoPeriod_casimir_rec inp f d' σ
          intro k hk1 hk2
          simpa [h2] using hrec k hk1 hk2
        · intro k hk1 hk2
          simp only [h, ↓reduceDIte, mul_zero, add_zero, sub_self, zero_mul]
      specI_bound := fun d p k hk1 hk2 => by
        by_cases h : p.1 = d ∧ inp.specKind p.1 p.2 ≠ .eisenstein 0
        · rcases p with ⟨d', σ⟩; rcases h with ⟨h1, h2⟩; dsimp only at h1 h2; subst h1
          simp [h2]
          have h1 := hsec91 f d' k σ hk1 hk2 h2
          have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
          have hlog_ge : 1 ≤ Real.log (f.ℓ : ℝ) := by
            have he : Real.exp 1 ≤ (f.ℓ : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          have hlog_neg : (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) ≤ 1 := by
            have hη : 0 ≤ 2 * etaParam := by unfold etaParam; positivity
            calc (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) ≤ (Real.log (f.ℓ : ℝ)) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith)
              _ = 1 := Real.rpow_zero _
          have hU_le : (1 + |(inp.specKind d' σ).mu|) ^ 2 ≤
              (2 + |(inp.specKind d' σ).mu| + |(d' : ℝ)|) ^ 2 := by
            have h0 : 0 ≤ 1 + |(inp.specKind d' σ).mu| := by positivity
            exact pow_le_pow_left₀ h0 (by linarith [abs_nonneg (d' : ℝ)]) 2
          have hL_bd := inp.hl94_holo f
          have hlog_pos : 0 < Real.log (f.ℓ : ℝ) := by linarith
          calc ‖RealSpectral.holoPeriod inp f d' σ k‖
              ≤ C_sec91 * (1 + |(inp.specKind d' σ).mu|) ^ 2 * (inp.L_ad_holo f)⁻¹ *
                  (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) := h1
            _ ≤ C_sec91 * (2 + |(inp.specKind d' σ).mu| + |(d' : ℝ)|) ^ 2 *
                  (inp.C_HL * Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ))) ^ 3) * 1 := by
                have := inp.hC_HL; have := inp.L_ad_holo_pos f
                have hll_nn : 0 ≤ Real.log (Real.log (f.ℓ : ℝ)) := Real.log_nonneg hlog_ge
                have h1nn : 0 ≤ (Real.log (f.ℓ : ℝ)) ^ (-(2 * etaParam)) := Real.rpow_nonneg hlog_pos.le _
                gcongr
            _ = C_sec91 * inp.C_HL * (2 + |(inp.specKind d' σ).mu| + |(d' : ℝ)|) ^ 2 *
                  Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ))) ^ 3 := by ring
        · simp only [h, ↓reduceDIte, norm_zero]
          have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
          have hlog_ge : 1 ≤ Real.log (f.ℓ : ℝ) := by
            have he : Real.exp 1 ≤ (f.ℓ : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          have hll_nn : 0 ≤ Real.log (Real.log (f.ℓ : ℝ)) := Real.log_nonneg hlog_ge
          have := inp.hC_HL; positivity
      specWeight := fun F d p =>
        if h : p.1 = d then ‖∫ x, fourierMode d F.toFun x * inp.specFun d (h ▸ p.2) x ∂liouvilleMeasure‖
        else 0
      specWeight_nonneg := fun F d p => by split_ifs <;> positivity
      specWeight_bound := fun F d => by
        rw [lintegral_unifiedSpecMeas_single inp d _ (fun d' σ hd' => by simp [hd'])]
        simp only [↓reduceDIte]
        exact hspecWt F d
      regime2_parseval := fun F d j hjd => by
        simp only [hjd, ↓reduceIte]
        rw [lintegral_unifiedSpecMeas_single inp d _ (fun d' σ hd' => by simp [hd'])]
        have hper_eq : ∀ σ : inp.SpecIdx d,
            RealSpectral.holoPeriod inp f d σ ((f.ℓ : ℤ) + (j : ℤ)) =
              ∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
                star (inp.specFun d σ x) ∂liouvilleMeasure := by
          intro σ; unfold RealSpectral.holoPeriod
          have h1 : (f.ℓ : ℤ) ≤ (f.ℓ : ℤ) + (j : ℤ) := by omega
          have h2 : (f.ℓ : ℤ) ≤ (f.ℓ : ℤ) + (j : ℤ) + d := by omega
          simp only [h1, h2, and_self, ↓reduceDIte]
          have ha : ((f.ℓ : ℤ) + (j : ℤ) - (f.ℓ : ℤ)).toNat = j := by omega
          have hb : ((f.ℓ : ℤ) + (j : ℤ) + d - (f.ℓ : ℤ)).toNat = ((j : ℤ) + d).toNat := by congr 1; omega
          rw [ha, hb]
        have hcongr : (∫⁻ σ, ENNReal.ofReal
            ((if h : d = d then ‖∫ x, fourierMode d F.toFun x * inp.specFun d (h ▸ σ) x ∂liouvilleMeasure‖ else 0) *
             ‖if h : d = d ∧ inp.specKind d σ ≠ .eisenstein 0 then
                RealSpectral.holoPeriod inp f d (h.1 ▸ σ) ((f.ℓ : ℤ) + (j : ℤ)) else 0‖) ∂(inp.specMeas d)) =
            ∫⁻ σ, ENNReal.ofReal
              (‖∫ x, fourierMode d F.toFun x * inp.specFun d σ x ∂liouvilleMeasure‖ *
               ‖∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
                  star (inp.specFun d σ x) ∂liouvilleMeasure‖) ∂(inp.specMeas d) := by
          refine lintegral_congr_ae ?_
          filter_upwards [RealSpectral.eisenstein_zero_ae inp d] with σ hne
          simp [hne, hper_eq σ]
        rw [hcongr]
        exact RealParsevalBridge.parseval_holo_expansion_proved inp K₁ hK₁ F f d j hjd
      regime3_small_L := fun hℓL hL F d j hle hjd => by
        simp only [hjd, ↓reduceIte]; exact hreg3 f hℓL hL F d j hle hjd
      ballOpPlus := fun x r => RealOperators.compressSubspace f.repPlus
        (ballMulOp g x.1 r - ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X)
      ballOpMinus := fun x r => RealOperators.compressSubspace f.repMinus
        (ballMulOp g x.1 r - ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X)
      ballOpSum := fun x r => RealOperators.compressSumOnProd f
        (ballMulOp g x.1 r - ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X)
      ballOpPlus_selfAdjoint := fun x r => by
        apply RealOperators.compressSubspace_isSelfAdjoint
        exact isSelfAdjoint_sub_real_smul _ (RealBalls.ballMulOp_isSelfAdjoint g x.1 r) _ (Complex.ofReal_im _)
      ballOpMinus_selfAdjoint := fun x r => by
        apply RealOperators.compressSubspace_isSelfAdjoint
        exact isSelfAdjoint_sub_real_smul _ (RealBalls.ballMulOp_isSelfAdjoint g x.1 r) _ (Complex.ofReal_im _)
      ballOpSum_selfAdjoint := fun x r => by
        apply RealOperators.compressSumOnProd_isSelfAdjoint
        exact isSelfAdjoint_sub_real_smul _ (RealBalls.ballMulOp_isSelfAdjoint g x.1 r) _ (Complex.ofReal_im _)
      radial_cutoff := fun x r ε hr1 hr2 hε1 hε2 => by
        obtain ⟨Fm, Fp, him, hmono, hm_im, hp_im, hm_le, hp_le, hgap, hnm, hnp⟩ :=
          hcut x.1 x.2 r ε hr1 hr2 hε1 hε2
        have hsa_Fm : IsSelfAdjoint (mulOp Fm) := by
          unfold mulOp
          exact RealBalls.mulOpBounded_isSelfAdjoint _ _ _ _ _ fun y => (him y).1
        have hsa_Fp : IsSelfAdjoint (mulOp Fp) := by
          unfold mulOp
          exact RealBalls.mulOpBounded_isSelfAdjoint _ _ _ _ _ fun y => (him y).2
        have hsa_cFm : IsSelfAdjoint (mulOp Fm - mF Fm • ContinuousLinearMap.id ℂ L2X) :=
          isSelfAdjoint_sub_real_smul _ hsa_Fm _ hm_im
        have hsa_cFp : IsSelfAdjoint (mulOp Fp - mF Fp • ContinuousLinearMap.id ℂ L2X) :=
          isSelfAdjoint_sub_real_smul _ hsa_Fp _ hp_im
        have hquad_sub : ∀ (W : Submodule ℂ L2X) [CompleteSpace W] (u : W),
            (⟪(centeredFullOp W (liftObs hsub' Fm) + mF (liftObs hsub' Fm) • ContinuousLinearMap.id ℂ W) u, u⟫).re ≤
              (⟪(RealOperators.compressSubspace W (ballMulOp g x.1 r -
                ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X) +
                ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ W) u, u⟫).re ∧
            (⟪(RealOperators.compressSubspace W (ballMulOp g x.1 r -
                ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X) +
                ((ballMeasure g x.1 r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ W) u, u⟫).re ≤
              (⟪(centeredFullOp W (liftObs hsub' Fp) + mF (liftObs hsub' Fp) • ContinuousLinearMap.id ℂ W) u, u⟫).re := by
          intro W _ u
          have hadd_eq : ∀ (T : L2X →L[ℂ] L2X) (c : ℂ),
              RealOperators.compressSubspace W (T - c • ContinuousLinearMap.id ℂ L2X) +
                c • ContinuousLinearMap.id ℂ W = RealOperators.compressSubspace W T := by
            intro T c; rw [RealOperators.compressSubspace_sub_smul]; abel
          unfold centeredFullOp
          rw [mulOp_liftObs, mulOp_liftObs, mF_liftObs, mF_liftObs,
            hadd_eq (mulOp Fm) (mF Fm), hadd_eq (mulOp Fp) (mF Fp),
            hadd_eq (ballMulOp g x.1 r) ((ballMeasure g x.1 r : ℝ) : ℂ)]
          simp only [RealOperators.compressSubspace_inner]
          constructor
          · exact RealBalls.mulOp_quad_le_ballMulOp Fm g x.1 r (fun y => (him y).1)
              (fun y => (hmono y).2.1) (u : L2X)
          · exact RealBalls.ballMulOp_quad_le_mulOp Fp g x.1 r (fun y => (him y).2)
              (fun y => (hmono y).2.2.1) (u : L2X)
        refine ⟨liftObs hsub' Fm, liftObs hsub' Fp,
          RealOperators.compressSubspace_isSelfAdjoint f.repPlus _ hsa_cFm,
          RealOperators.compressSubspace_isSelfAdjoint f.repPlus _ hsa_cFp,
          RealOperators.compressSubspace_isSelfAdjoint f.repMinus _ hsa_cFm,
          RealOperators.compressSubspace_isSelfAdjoint f.repMinus _ hsa_cFp,
          ?_, ?_, hquad_sub f.repPlus, hquad_sub f.repMinus, ?_,
          hm_im, hp_im, hm_le, hp_le, hgap, hnm, hnp⟩
        · rw [mulOp_liftObs]; exact RealOperators.compressCross_adjoint f.repPlus f.repMinus (mulOp Fm) hsa_Fm
        · rw [mulOp_liftObs]; exact RealOperators.compressCross_adjoint f.repPlus f.repMinus (mulOp Fp) hsa_Fp
        · intro opSum hcoords _ _ u
          have hcr_mp : ∀ (c : ℂ) (T : L2X →L[ℂ] L2X),
              RealOperators.compressCross f.repMinus f.repPlus (T - c • ContinuousLinearMap.id ℂ L2X) =
                RealOperators.compressCross f.repMinus f.repPlus T := by
            intro c T; apply ContinuousLinearMap.ext; intro v
            apply ext_inner_right ℂ; intro w
            rw [RealOperators.compressCross_inner, RealOperators.compressCross_inner]
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left]
            have horth : ⟪(v : L2X), (w : L2X)⟫ = 0 := by
              rw [← inner_conj_symm, RealOperators.repPlus_orthogonal_repMinus f w.1 w.2 v.1 v.2]; simp
            rw [horth, mul_zero, sub_zero]
          have hcr_pm : ∀ (c : ℂ) (T : L2X →L[ℂ] L2X),
              RealOperators.compressCross f.repPlus f.repMinus (T - c • ContinuousLinearMap.id ℂ L2X) =
                RealOperators.compressCross f.repPlus f.repMinus T := by
            intro c T; apply ContinuousLinearMap.ext; intro v
            apply ext_inner_right ℂ; intro w
            rw [RealOperators.compressCross_inner, RealOperators.compressCross_inner]
            simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left]
            have horth : ⟪(v : L2X), (w : L2X)⟫ = 0 :=
              RealOperators.repPlus_orthogonal_repMinus f v.1 v.2 w.1 w.2
            rw [horth, mul_zero, sub_zero]
          have hop_eq : ∀ (F : SmoothCompactObs K₁),
              opSum F = RealOperators.compressSumOnProd f (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) := by
            intro F; apply ContinuousLinearMap.ext; intro v
            apply WithLp.ofLp_injective 2
            apply Prod.ext
            · rw [(hcoords F v).1,
                (RealOperators.compressSumOnProd_coords f (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) v).1,
                hcr_mp]; rfl
            · rw [(hcoords F v).2,
                (RealOperators.compressSumOnProd_coords f (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) v).2,
                hcr_pm]; rfl
          have hadd_sum : ∀ (T : L2X →L[ℂ] L2X) (c : ℂ),
              RealOperators.compressSumOnProd f (T - c • ContinuousLinearMap.id ℂ L2X) +
                c • ContinuousLinearMap.id ℂ (WithLp 2 (f.repPlus × f.repMinus)) =
                RealOperators.compressSumOnProd f T := by
            intro T c; apply ContinuousLinearMap.ext; intro v
            apply ext_inner_right ℂ; intro w
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
              RealOperators.compressSumOnProd_inner, ContinuousLinearMap.sub_apply,
              inner_sub_left]
            have hiso : ⟪((RealOperators.repSumEquiv f v : f.repSum) : L2X),
                ((RealOperators.repSumEquiv f w : f.repSum) : L2X)⟫ = ⟪v, w⟫ := by
              rw [RealOperators.repSumEquiv_apply_val, RealOperators.repSumEquiv_apply_val,
                inner_add_left, inner_add_right, inner_add_right,
                RealOperators.repPlus_orthogonal_repMinus f v.ofLp.1.1 v.ofLp.1.2 w.ofLp.2.1 w.ofLp.2.2,
                show ⟪(v.ofLp.2 : L2X), (w.ofLp.1 : L2X)⟫ = 0 by
                  rw [← inner_conj_symm, RealOperators.repPlus_orthogonal_repMinus f w.ofLp.1.1 w.ofLp.1.2 v.ofLp.2.1 v.ofLp.2.2]; simp,
                add_zero, zero_add, WithLp.prod_inner_apply]
              rfl
            have hsm : ⟪c • v, w⟫ = (starRingEnd ℂ) c * ⟪v, w⟫ := inner_smul_left v w c
            rw [hiso, hsm]; ring
          dsimp only [fam]
          rw [hop_eq (liftObs hsub' Fm), hop_eq (liftObs hsub' Fp),
            mulOp_liftObs, mulOp_liftObs, mF_liftObs, mF_liftObs,
            hadd_sum (mulOp Fm) (mF Fm), hadd_sum (mulOp Fp) (mF Fp),
            hadd_sum (ballMulOp g x.1 r) ((ballMeasure g x.1 r : ℝ) : ℂ)]
          simp only [RealOperators.compressSumOnProd_inner]
          constructor
          · exact RealBalls.mulOp_quad_le_ballMulOp Fm g x.1 r (fun y => (him y).1)
              (fun y => (hmono y).2.1) ((RealOperators.repSumEquiv f u : f.repSum) : L2X)
          · exact RealBalls.ballMulOp_quad_le_mulOp Fp g x.1 r (fun y => (him y).2)
              (fun y => (hmono y).2.2.1) ((RealOperators.repSumEquiv f u : f.repSum) : L2X) }
  have hfullSum_eq : ∀ (f : HoloHeckeCuspForm) (F : SmoothCompactObs K₁),
      (mkRep f).fullOpSum F =
        RealOperators.compressSumOnProd f (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) := by
    intro f F
    apply ContinuousLinearMap.ext; intro v
    apply WithLp.ofLp_injective 2
    have h1 := (RealOperators.compressSumOnProd_coords f (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) v)
    have hcr_mp : RealOperators.compressCross f.repMinus f.repPlus (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) =
        RealOperators.compressCross f.repMinus f.repPlus (mulOp F) := by
      apply ContinuousLinearMap.ext; intro w; apply ext_inner_right ℂ; intro z
      rw [RealOperators.compressCross_inner, RealOperators.compressCross_inner]
      change ⟪mulOp F w - mF F • (w : L2X), (z : L2X)⟫ = ⟪mulOp F w, (z : L2X)⟫
      rw [inner_sub_left, inner_smul_left]
      have horth : ⟪(w : L2X), (z : L2X)⟫ = 0 := by
        rw [← inner_conj_symm, RealOperators.repPlus_orthogonal_repMinus f z.1 z.2 w.1 w.2]; simp
      rw [horth, mul_zero, sub_zero]
    have hcr_pm : RealOperators.compressCross f.repPlus f.repMinus (mulOp F - mF F • ContinuousLinearMap.id ℂ L2X) =
        RealOperators.compressCross f.repPlus f.repMinus (mulOp F) := by
      apply ContinuousLinearMap.ext; intro w; apply ext_inner_right ℂ; intro z
      rw [RealOperators.compressCross_inner, RealOperators.compressCross_inner]
      change ⟪mulOp F w - mF F • (w : L2X), (z : L2X)⟫ = ⟪mulOp F w, (z : L2X)⟫
      rw [inner_sub_left, inner_smul_left]
      have horth : ⟪(w : L2X), (z : L2X)⟫ = 0 := RealOperators.repPlus_orthogonal_repMinus f w.1 w.2 z.1 z.2
      rw [horth, mul_zero, sub_zero]
    apply Prod.ext
    · change ((mkRep f).fullOpSum F v).ofLp.1 = _
      rw [h1.1, hcr_mp]; unfold HoloRepData.fullOpSum; simp; rfl
    · change ((mkRep f).fullOpSum F v).ofLp.2 = _
      rw [h1.2, hcr_pm]; unfold HoloRepData.fullOpSum; simp; rfl
  refine ⟨r₀, hr₀_pos, hr₀_le, C, hC_pos, ?_, ?_⟩
  · intro f F P hP
    have hrep := (hT8 (mkRep f)).1 (liftObs hsub0 F)
    rcases hP with rfl | rfl | rfl
    · rw [HoloHeckeCuspForm.projPlus, RealOperators.norm_starProj_comp_eq_norm_compress f.repPlus]; exact hrep.1
    · rw [HoloHeckeCuspForm.projMinus, RealOperators.norm_starProj_comp_eq_norm_compress f.repMinus]; exact hrep.2.1
    · rw [RealOperators.norm_starProj_sum_eq_norm_compressSumOnProd f]
      have heq := hfullSum_eq f (liftObs hsub0 F)
      rw [mulOp_liftObs, mF_liftObs] at heq
      rw [← heq]; exact hrep.2.2.1
  · intro f x hx r hr1 hr2 P hP
    have hrep := (hT8 (mkRep f)).2 ⟨x, hx⟩ r hr1 hr2
    rcases hP with rfl | rfl | rfl
    · rw [HoloHeckeCuspForm.projPlus, RealOperators.norm_starProj_comp_eq_norm_compress f.repPlus]; exact hrep.1
    · rw [HoloHeckeCuspForm.projMinus, RealOperators.norm_starProj_comp_eq_norm_compress f.repMinus]; exact hrep.2.1
    · rw [RealOperators.norm_starProj_sum_eq_norm_compressSumOnProd f]; exact hrep.2.2

/-! ### 6. Direct Implications to All Four Printed Main Statements (`RealStatements.lean`) -/

theorem all_four_main_theorems_from_bridges (inp : PublishedAutomorphicInputs)
    (h_ibp : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ) (σ : inp.SpecIdx d),
      IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
      ∫ x, casimirOmega H x * inp.specFun d σ x ∂liouvilleMeasure =
        (((inp.specKind d σ).mu : ℝ) : ℂ) * ∫ x, H x * inp.specFun d σ x ∂liouvilleMeasure)
    (h_maass_regime3 : ∀ (K₁ : Set PhaseSpaceX), IsCompact K₁ →
      ∃ (T₀ C_Z C_unf C_anc : ℝ), 3 ≤ T₀ ∧ 0 < C_Z ∧ 0 < C_unf ∧ 0 < C_anc ∧
        ∀ (φ : HeckeMaassForm),
          ∃ (Z : ℝ) (α : ℤ → ℝ),
            0 ≤ Z ∧
            (T₀ ≤ φ.t → ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 3 →
              Z ≤ C_Z * (inp.L_ad_maass φ ^ κ *
                  (Real.log φ.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
                (Real.log φ.t) ^ (-2 : ℤ))) ∧
            (T₀ ≤ φ.t → ∀ (F : SmoothCompactObs K₁) (d k : ℤ), |(k : ℝ)| ≤ φ.t ^ 2 →
              ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) - if d = 0 then mF F else 0‖ ≤
                C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * (Z + (Real.log φ.t) ^ (-2 : ℤ)) +
                  (if d = 0 then ‖mF F‖ * |1 - α k| else 0)) ∧
            (T₀ ≤ φ.t → ∀ k : ℤ, |(k : ℝ)| ≤ φ.t ^ 2 →
              |1 - α k| ≤ C_anc * (Real.log φ.t) ^ (etaParam ^ 2 / 80) *
                (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))))
    (h_holo_regime3 : ∀ (K₁ : Set PhaseSpaceX), IsCompact K₁ →
      ∃ (L₀ : ℕ) (C_holo_small : ℝ), 6 ≤ L₀ ∧ 0 < C_holo_small ∧
        ∀ (f : HoloHeckeCuspForm),
          L₀ ≤ f.ℓ → inp.L_ad_holo f < (Real.log (f.ℓ : ℝ)) ^ (-etaParam) →
          ∀ (F : SmoothCompactObs K₁) (d : ℤ) (j : ℕ),
            ((f.ℓ + j : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ 2 → (0 : ℤ) ≤ (j : ℤ) + d →
            ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat) -
                (if d = 0 then mF F else 0)‖ ≤
              C_holo_small * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F *
                (inp.L_ad_holo f ^ (etaParam / 2) *
                    (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
                  (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3))) :
    Theorem_1_1_Stmt inp ∧ Theorem_1_2_Stmt inp ∧ Corollary_1_3_Stmt inp ∧ Theorem_1_4_Stmt inp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K₀ hK₀
    obtain ⟨_, _, _, C, hC, h1, _, _⟩ :=
      maass_real_theorems_from_bridges inp h_ibp h_maass_regime3 stdMetric K₀ hK₀
    exact ⟨C, hC, h1⟩
  · intro K₀ hK₀
    obtain ⟨_, _, _, C, hC, _, h2, _⟩ :=
      maass_real_theorems_from_bridges inp h_ibp h_maass_regime3 stdMetric K₀ hK₀
    exact ⟨C, hC, h2⟩
  · intro g K₀ hK₀
    obtain ⟨r₀, hr₀, hr₀_le, C, hC, _, _, h3⟩ :=
      maass_real_theorems_from_bridges inp h_ibp h_maass_regime3 g K₀ hK₀
    exact ⟨r₀, hr₀, hr₀_le, C, hC, h3⟩
  · intro K₀ hK₀
    refine ⟨?_, ?_⟩
    · obtain ⟨_, _, _, C₁, hC₁, h1, _⟩ :=
        holo_real_theorems_from_bridges inp h_ibp h_holo_regime3 stdMetric K₀ hK₀
      exact ⟨C₁, hC₁, h1⟩
    · intro g
      obtain ⟨r₀, hr₀, hr₀_le, C₂, hC₂, _, h2⟩ :=
        holo_real_theorems_from_bridges inp h_ibp h_holo_regime3 g K₀ hK₀
      exact ⟨r₀, hr₀, hr₀_le, C₂, hC₂, h2⟩

end EffectiveQUE.RealObjects.RealAssemblyCore
