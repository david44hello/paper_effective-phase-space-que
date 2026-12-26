-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.RealBalls
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-Space Compression, Right-`K` Weight Orthogonality, and Fourier-Mode Operator Sums

Builds the concrete operator-theoretic bridge on `L2X = Lp ℂ 2 liouvilleMeasure` between
`RealDefs.lean` and the uniform assembly interfaces `MaassRepData` / `HoloRepData`:

1. `HilbertBasis` constructions on `φ.rep`, `f.repPlus`, `f.repMinus`, and the isometric
   orthogonal direct sum `repSumEquiv : WithLp 2 (f.repPlus × f.repMinus) ≃ₗᵢ[ℂ] f.repSum`.
2. Subspace compression `compressSubspace W T = π_W ∘ T ∘ ι_W` with exact operator-norm
   identity `‖P_W T P_W‖ = ‖compressSubspace W T‖`, self-adjointness, and quadratic monotonicity.
3. Right-`K` weight orthogonality directly from `fdMeasure = baseMeasureY.prod haarAddCircle`.
4. Operator-norm convergence `HasSum (fun d => mulOpBounded (fourierMode d F) ...) (mulOp F)`
   from Mathlib's `has_pointwise_sum_fourier_series_of_summable` on `AddCircle Real.pi`.
5. Pointwise complex conjugation `conjObs` on `SmoothCompactObs K₀` and exact conjugation
   symmetry between `π_ℓ^+` and `π_ℓ^-`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealOperators

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory EffectiveQUE

/-! ### 1. Hilbert Bases on `φ.rep`, `f.repPlus`, `f.repMinus`, and `f.repSum` -/

lemma orthonormal_sub_of_mem {ι : Type*} (W : Submodule ℂ L2X)
    (v : ι → L2X) (hv : Orthonormal ℂ v) (hmem : ∀ i, v i ∈ W) :
    Orthonormal ℂ (fun i => (⟨v i, hmem i⟩ : W)) :=
  ⟨fun i => hv.1 i, fun _ _ hij => hv.2 hij⟩

lemma span_closure_eq_top_of_eq {ι : Type*} (v : ι → L2X)
    (W : Submodule ℂ L2X) (hW : W = (Submodule.span ℂ (Set.range v)).topologicalClosure)
    (hmem : ∀ i, v i ∈ W) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun i => (⟨v i, hmem i⟩ : W)))).topologicalClosure := by
  intro w _
  have hw : (w : L2X) ∈ closure ((Submodule.span ℂ (Set.range v) : Submodule ℂ L2X) : Set L2X) :=
    hW ▸ w.2
  change w ∈ closure ((Submodule.span ℂ (Set.range (fun i => (⟨v i, hmem i⟩ : W))) : Submodule ℂ W) : Set W)
  rw [mem_closure_iff] at hw ⊢
  intro U hU hmemU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV_open, rfl⟩ := hU
  obtain ⟨x, hxV, hxSpan⟩ := hw V hV_open hmemU
  have hxW : x ∈ W := hW ▸ Submodule.le_topologicalClosure _ hxSpan
  refine ⟨⟨x, hxW⟩, hxV, ?_⟩
  have hmap : Submodule.map W.subtype
      (Submodule.span ℂ (Set.range (fun i => (⟨v i, hmem i⟩ : W)))) =
      Submodule.span ℂ (Set.range v) := by
    rw [Submodule.map_span]
    congr 1; ext y; simp
  have hxSpan' : x ∈ Submodule.map W.subtype
      (Submodule.span ℂ (Set.range (fun i => (⟨v i, hmem i⟩ : W)))) := hmap.symm ▸ hxSpan
  rw [Submodule.mem_map] at hxSpan'
  obtain ⟨y, hySpan, hyEq⟩ := hxSpan'
  have hyw : y = ⟨x, hxW⟩ := Subtype.ext hyEq
  rwa [← hyw]

/-- Canonical orthonormal Hilbert basis `{ψ_k}_{k ∈ ℤ}` of `φ.rep`. -/
noncomputable def maassHilbertBasis (φ : HeckeMaassForm) : HilbertBasis ℤ ℂ φ.rep :=
  let hmem : ∀ k : ℤ, φ.psiL2 k ∈ φ.rep := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  HilbertBasis.mk (orthonormal_sub_of_mem φ.rep φ.psiL2 φ.psi_orthonormal hmem)
    (span_closure_eq_top_of_eq φ.psiL2 φ.rep rfl hmem)

@[simp]
lemma maassHilbertBasis_coe (φ : HeckeMaassForm) (k : ℤ) :
    ((maassHilbertBasis φ k : φ.rep) : L2X) = φ.psiL2 k := by
  unfold maassHilbertBasis
  rw [HilbertBasis.coe_mk]

/-- Canonical orthonormal Hilbert basis `{ψ_{ℓ+j}}_{j ∈ ℕ}` of `f.repPlus`. -/
noncomputable def holoHilbertBasisPlus (f : HoloHeckeCuspForm) : HilbertBasis ℕ ℂ f.repPlus :=
  let hmem : ∀ j : ℕ, f.psiPlusL2 j ∈ f.repPlus := fun j =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
  HilbertBasis.mk (orthonormal_sub_of_mem f.repPlus f.psiPlusL2 f.psiPlus_orthonormal hmem)
    (span_closure_eq_top_of_eq f.psiPlusL2 f.repPlus rfl hmem)

@[simp]
lemma holoHilbertBasisPlus_coe (f : HoloHeckeCuspForm) (j : ℕ) :
    ((holoHilbertBasisPlus f j : f.repPlus) : L2X) = f.psiPlusL2 j := by
  unfold holoHilbertBasisPlus
  rw [HilbertBasis.coe_mk]

/-- Canonical orthonormal Hilbert basis `{\bar{ψ_{ℓ+j}}}_{j ∈ ℕ}` of `f.repMinus`. -/
noncomputable def holoHilbertBasisMinus (f : HoloHeckeCuspForm) : HilbertBasis ℕ ℂ f.repMinus :=
  let hmem : ∀ j : ℕ, f.psiMinusL2 j ∈ f.repMinus := fun j =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)
  HilbertBasis.mk (orthonormal_sub_of_mem f.repMinus f.psiMinusL2 f.psiMinus_orthonormal hmem)
    (span_closure_eq_top_of_eq f.psiMinusL2 f.repMinus rfl hmem)

@[simp]
lemma holoHilbertBasisMinus_coe (f : HoloHeckeCuspForm) (j : ℕ) :
    ((holoHilbertBasisMinus f j : f.repMinus) : L2X) = f.psiMinusL2 j := by
  unfold holoHilbertBasisMinus
  rw [HilbertBasis.coe_mk]

private lemma inner_eq_zero_of_mem_topologicalClosure (S : Submodule ℂ L2X) (y : L2X)
    (hS : ∀ w ∈ S, ⟪w, y⟫ = 0) : ∀ w ∈ S.topologicalClosure, ⟪w, y⟫ = 0 := by
  intro w hw
  have hcl : IsClosed {z : L2X | ⟪z, y⟫ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact closure_minimal (fun z hz => hS z hz) hcl hw

/-- `f.repPlus` and `f.repMinus` are mutually orthogonal closed subspaces of `L2X`. -/
lemma repPlus_orthogonal_repMinus (f : HoloHeckeCuspForm) :
    ∀ u ∈ f.repPlus, ∀ v ∈ f.repMinus, ⟪u, v⟫ = 0 := by
  have h1 : ∀ j₁ : ℕ, ∀ v ∈ f.repMinus, ⟪v, f.psiPlusL2 j₁⟫ = 0 := by
    intro j₁
    apply inner_eq_zero_of_mem_topologicalClosure (Submodule.span ℂ (Set.range f.psiMinusL2))
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j₂, rfl⟩
      exact f.plus_minus_orthog j₁ j₂
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  intro u hu v hv
  have h2 : ∀ w ∈ f.repPlus, ⟪w, v⟫ = 0 := by
    apply inner_eq_zero_of_mem_topologicalClosure (Submodule.span ℂ (Set.range f.psiPlusL2))
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j₁, rfl⟩
      rw [← inner_conj_symm, h1 j₁ v hv, map_zero]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  exact h2 u hu

/-- Linear isometry `WithLp 2 (f.repPlus × f.repMinus) →ₗᵢ[ℂ] f.repSum` sending `(u, v) ↦ u + v`. -/
noncomputable def repSumAddIsometry (f : HoloHeckeCuspForm) :
    WithLp 2 (f.repPlus × f.repMinus) →ₗᵢ[ℂ] f.repSum where
  toLinearMap :=
    { toFun := fun p =>
        ⟨(p.ofLp.1 : L2X) + (p.ofLp.2 : L2X),
          Submodule.le_topologicalClosure _
            (Submodule.add_mem_sup p.ofLp.1.2 p.ofLp.2.2)⟩
      map_add' := fun p q => by
        apply Subtype.ext
        change ((p.ofLp.1 : L2X) + (q.ofLp.1 : L2X)) + ((p.ofLp.2 : L2X) + (q.ofLp.2 : L2X)) =
          ((p.ofLp.1 : L2X) + (p.ofLp.2 : L2X)) + ((q.ofLp.1 : L2X) + (q.ofLp.2 : L2X))
        abel
      map_smul' := fun c p => by
        apply Subtype.ext
        change c • (p.ofLp.1 : L2X) + c • (p.ofLp.2 : L2X) = c • ((p.ofLp.1 : L2X) + (p.ofLp.2 : L2X))
        rw [smul_add] }
  norm_map' := fun p => by
    change ‖(p.ofLp.1 : L2X) + (p.ofLp.2 : L2X)‖ = ‖p‖
    have horth : ⟪(p.ofLp.1 : L2X), (p.ofLp.2 : L2X)⟫ = 0 :=
      repPlus_orthogonal_repMinus f p.ofLp.1 p.ofLp.1.2 p.ofLp.2 p.ofLp.2.2
    have horth_re : RCLike.re ⟪(p.ofLp.1 : L2X), (p.ofLp.2 : L2X)⟫ = 0 := by
      rw [horth, map_zero]
    have hsq1 : ‖(p.ofLp.1 : L2X) + (p.ofLp.2 : L2X)‖ ^ 2 =
        ‖(p.ofLp.1 : L2X)‖ ^ 2 + ‖(p.ofLp.2 : L2X)‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth_re, mul_zero, add_zero]
    have hsq2 : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 p
    have h1n : ‖(p.ofLp.1 : L2X)‖ = ‖p.ofLp.1‖ := rfl
    have h2n : ‖(p.ofLp.2 : L2X)‖ = ‖p.ofLp.2‖ := rfl
    rw [h1n, h2n] at hsq1
    have hnn1 : 0 ≤ ‖(p.ofLp.1 : L2X) + (p.ofLp.2 : L2X)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖p‖ := norm_nonneg _
    nlinarith

/-- Isometric equivalence `WithLp 2 (f.repPlus × f.repMinus) ≃ₗᵢ[ℂ] f.repSum`. -/
noncomputable def repSumEquiv (f : HoloHeckeCuspForm) :
    WithLp 2 (f.repPlus × f.repMinus) ≃ₗᵢ[ℂ] f.repSum := by
  have hsurj : Function.Surjective (repSumAddIsometry f) := by
    have hclosed : IsClosed (Set.range (repSumAddIsometry f)) :=
      (repSumAddIsometry f).isometry.isClosedEmbedding.isClosed_range
    have hsub : ((f.repPlus ⊔ f.repMinus : Submodule ℂ L2X) : Set L2X) ⊆
        (Subtype.val : f.repSum → L2X) '' Set.range (repSumAddIsometry f) := by
      intro x hx
      have hx' : x ∈ f.repPlus ⊔ f.repMinus := hx
      rw [Submodule.mem_sup] at hx'
      obtain ⟨u, hu, v, hv, rfl⟩ := hx'
      exact ⟨repSumAddIsometry f (WithLp.toLp 2 (⟨u, hu⟩, ⟨v, hv⟩)), ⟨_, rfl⟩, rfl⟩
    have hclosed_val : IsClosed ((Subtype.val : f.repSum → L2X) '' Set.range (repSumAddIsometry f)) :=
      ((Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap) _ hclosed
    intro w
    have hw_mem : (w : L2X) ∈ (Subtype.val : f.repSum → L2X) '' Set.range (repSumAddIsometry f) :=
      closure_minimal hsub hclosed_val w.2
    obtain ⟨y, hy, hyw⟩ := hw_mem
    have hy' : y = w := Subtype.ext hyw
    rwa [← hy']
  exact LinearIsometryEquiv.ofSurjective (repSumAddIsometry f) hsurj

@[simp]
lemma repSumEquiv_apply_val (f : HoloHeckeCuspForm) (p : WithLp 2 (f.repPlus × f.repMinus)) :
    ((repSumEquiv f p : f.repSum) : L2X) = (p.ofLp.1 : L2X) + (p.ofLp.2 : L2X) := rfl

/-! ### 2. Subspace Compression, Exact Norm Transfer, and Quadratic Monotonicity -/

/-- Subspace compression `π_W ∘ T ∘ ι_W : W →L[ℂ] W` of `T : L2X →L[ℂ] L2X` to a closed subspace `W`. -/
noncomputable def compressSubspace (W : Submodule ℂ L2X) [CompleteSpace W]
    (T : L2X →L[ℂ] L2X) : W →L[ℂ] W :=
  W.orthogonalProjectionOnto.comp (T.comp W.subtypeL)

/-- Cross-subspace compression `π_{W₂} ∘ T ∘ ι_{W₁} : W₁ →L[ℂ] W₂`. -/
noncomputable def compressCross (W₁ W₂ : Submodule ℂ L2X) [CompleteSpace W₂]
    (T : L2X →L[ℂ] L2X) : W₁ →L[ℂ] W₂ :=
  W₂.orthogonalProjectionOnto.comp (T.comp W₁.subtypeL)

private lemma inner_orthogonalProjectionOnto_eq (W : Submodule ℂ L2X) [CompleteSpace W]
    (x : L2X) (v : W) :
    ⟪W.orthogonalProjectionOnto x, v⟫ = ⟪x, (v : L2X)⟫ := by
  have horth : x - (W.orthogonalProjectionOnto x : L2X) ∈ Wᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have h0 : ⟪(v : L2X), x - (W.orthogonalProjectionOnto x : L2X)⟫ = 0 :=
    (Submodule.mem_orthogonal W _).mp horth (v : L2X) v.2
  have h0' : ⟪x - (W.orthogonalProjectionOnto x : L2X), (v : L2X)⟫ = 0 := by
    rw [← inner_conj_symm, h0, map_zero]
  rw [inner_sub_left] at h0'
  exact (sub_eq_zero.mp h0').symm

lemma compressSubspace_inner (W : Submodule ℂ L2X) [CompleteSpace W]
    (T : L2X →L[ℂ] L2X) (u v : W) :
    ⟪compressSubspace W T u, v⟫ = ⟪T (u : L2X), (v : L2X)⟫ := by
  unfold compressSubspace
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact inner_orthogonalProjectionOnto_eq W (T (u : L2X)) v

lemma compressCross_inner (W₁ W₂ : Submodule ℂ L2X) [CompleteSpace W₂]
    (T : L2X →L[ℂ] L2X) (u : W₁) (v : W₂) :
    ⟪compressCross W₁ W₂ T u, v⟫ = ⟪T (u : L2X), (v : L2X)⟫ := by
  unfold compressCross
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact inner_orthogonalProjectionOnto_eq W₂ (T (u : L2X)) v

lemma compressSubspace_isSelfAdjoint (W : Submodule ℂ L2X) [CompleteSpace W]
    (T : L2X →L[ℂ] L2X) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (compressSubspace W T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro u v
  change ⟪compressSubspace W T u, v⟫ = ⟪u, compressSubspace W T v⟫
  rw [compressSubspace_inner, ← inner_conj_symm (x := u) (y := compressSubspace W T v),
    compressSubspace_inner, inner_conj_symm]
  exact hT (u : L2X) (v : L2X)

lemma compressCross_adjoint (W₁ W₂ : Submodule ℂ L2X) [CompleteSpace W₁] [CompleteSpace W₂]
    (T : L2X →L[ℂ] L2X) (hT : IsSelfAdjoint T) :
    compressCross W₂ W₁ T = ContinuousLinearMap.adjoint (compressCross W₁ W₂ T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, compressCross_inner,
    ← inner_conj_symm (x := u) (y := compressCross W₁ W₂ T v), compressCross_inner, inner_conj_symm]
  exact hT (u : L2X) (v : L2X)

lemma compressSubspace_sub_smul (W : Submodule ℂ L2X) [CompleteSpace W]
    (T : L2X →L[ℂ] L2X) (c : ℂ) :
    compressSubspace W (T - c • ContinuousLinearMap.id ℂ L2X) =
      compressSubspace W T - c • ContinuousLinearMap.id ℂ W := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  have hL : ⟪compressSubspace W (T - c • ContinuousLinearMap.id ℂ L2X) u, v⟫ =
      ⟪T (u : L2X), (v : L2X)⟫ - star c * ⟪(u : L2X), (v : L2X)⟫ := by
    rw [compressSubspace_inner]
    change ⟪T (u : L2X) - c • (u : L2X), (v : L2X)⟫ = _
    rw [inner_sub_left, inner_smul_left]; rfl
  have hR : ⟪(compressSubspace W T - c • ContinuousLinearMap.id ℂ W) u, v⟫ =
      ⟪T (u : L2X), (v : L2X)⟫ - star c * ⟪(u : L2X), (v : L2X)⟫ := by
    change ⟪compressSubspace W T u - c • u, v⟫ = _
    rw [inner_sub_left, compressSubspace_inner]
    have hsm : ⟪c • u, v⟫ = star c * ⟪(u : L2X), (v : L2X)⟫ := by
      change ⟪c • (u : L2X), (v : L2X)⟫ = _
      rw [inner_smul_left]; rfl
    rw [hsm]
  rw [hL, hR]

/-- Exact operator-norm identity `‖P_W T P_W‖ = ‖compressSubspace W T‖` for any closed subspace `W`. -/
theorem norm_starProj_comp_eq_norm_compress (W : Submodule ℂ L2X) [CompleteSpace W]
    (T : L2X →L[ℂ] L2X) :
    ‖W.starProjection.comp (T.comp W.starProjection)‖ = ‖compressSubspace W T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (compressSubspace W T)) fun x => ?_
    have hstar : ∀ y : L2X, W.starProjection y = (W.orthogonalProjectionOnto y : L2X) := fun _ => rfl
    have heq : (W.starProjection.comp (T.comp W.starProjection)) x =
        ((compressSubspace W T (W.orthogonalProjectionOnto x) : W) : L2X) := by
      simp only [ContinuousLinearMap.comp_apply, compressSubspace, Submodule.subtypeL_apply, hstar]
    rw [heq]
    have h1 : ‖((compressSubspace W T (W.orthogonalProjectionOnto x) : W) : L2X)‖ =
        ‖compressSubspace W T (W.orthogonalProjectionOnto x)‖ := rfl
    rw [h1]
    have hproj : ‖W.orthogonalProjectionOnto x‖ ≤ ‖x‖ := by
      have hle := W.norm_starProjection_apply_le x
      exact hle
    calc ‖compressSubspace W T (W.orthogonalProjectionOnto x)‖
        ≤ ‖compressSubspace W T‖ * ‖W.orthogonalProjectionOnto x‖ :=
          (compressSubspace W T).le_opNorm _
      _ ≤ ‖compressSubspace W T‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left hproj (norm_nonneg (compressSubspace W T))
  · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (W.starProjection.comp (T.comp W.starProjection))) fun u => ?_
    have hstar : ∀ y : L2X, W.starProjection y = (W.orthogonalProjectionOnto y : L2X) := fun _ => rfl
    have hpu : W.starProjection (u : L2X) = (u : L2X) := by
      rw [hstar, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have heq : ((compressSubspace W T u : W) : L2X) =
        (W.starProjection.comp (T.comp W.starProjection)) (u : L2X) := by
      simp only [ContinuousLinearMap.comp_apply, compressSubspace, Submodule.subtypeL_apply, hpu]
      rfl
    have h1 : ‖compressSubspace W T u‖ = ‖((compressSubspace W T u : W) : L2X)‖ := rfl
    rw [h1, heq]
    exact (W.starProjection.comp (T.comp W.starProjection)).le_opNorm (u : L2X)

/-- Conjugating `compressSubspace f.repSum T` to `WithLp 2 (f.repPlus × f.repMinus)`. -/
noncomputable def compressSumOnProd (f : HoloHeckeCuspForm) (T : L2X →L[ℂ] L2X) :
    WithLp 2 (f.repPlus × f.repMinus) →L[ℂ] WithLp 2 (f.repPlus × f.repMinus) :=
  (repSumEquiv f).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((compressSubspace f.repSum T).comp (repSumEquiv f).toLinearIsometry.toContinuousLinearMap)

lemma norm_starProj_sum_eq_norm_compressSumOnProd (f : HoloHeckeCuspForm) (T : L2X →L[ℂ] L2X) :
    ‖f.projSum.comp (T.comp f.projSum)‖ = ‖compressSumOnProd f T‖ := by
  rw [HoloHeckeCuspForm.projSum, norm_starProj_comp_eq_norm_compress]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (compressSumOnProd f T)) fun w => ?_
    let p := (repSumEquiv f).symm w
    have hwp : repSumEquiv f p = w := (repSumEquiv f).apply_symm_apply w
    have h1 : ‖compressSubspace f.repSum T w‖ = ‖compressSumOnProd f T p‖ := by
      unfold compressSumOnProd
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, hwp, LinearIsometryEquiv.norm_map]
    rw [h1]
    have hp_norm : ‖p‖ = ‖w‖ := by
      dsimp [p]; exact (repSumEquiv f).symm.norm_map w
    calc ‖compressSumOnProd f T p‖ ≤ ‖compressSumOnProd f T‖ * ‖p‖ :=
          (compressSumOnProd f T).le_opNorm p
      _ = ‖compressSumOnProd f T‖ * ‖w‖ := by rw [hp_norm]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (compressSubspace f.repSum T)) fun p => ?_
    unfold compressSumOnProd
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
    calc ‖compressSubspace f.repSum T (repSumEquiv f p)‖
        ≤ ‖compressSubspace f.repSum T‖ * ‖repSumEquiv f p‖ :=
          (compressSubspace f.repSum T).le_opNorm _
      _ = ‖compressSubspace f.repSum T‖ * ‖p‖ := by rw [(repSumEquiv f).norm_map p]

lemma compressSumOnProd_inner (f : HoloHeckeCuspForm) (T : L2X →L[ℂ] L2X)
    (u v : WithLp 2 (f.repPlus × f.repMinus)) :
    ⟪compressSumOnProd f T u, v⟫ = ⟪T ((repSumEquiv f u : f.repSum) : L2X),
      ((repSumEquiv f v : f.repSum) : L2X)⟫ := by
  unfold compressSumOnProd
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← (repSumEquiv f).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    compressSubspace_inner]

lemma compressSumOnProd_isSelfAdjoint (f : HoloHeckeCuspForm) (T : L2X →L[ℂ] L2X)
    (hT : IsSelfAdjoint T) : IsSelfAdjoint (compressSumOnProd f T) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
  intro u v
  change ⟪compressSumOnProd f T u, v⟫ = ⟪u, compressSumOnProd f T v⟫
  rw [compressSumOnProd_inner, ← inner_conj_symm (x := u) (y := compressSumOnProd f T v),
    compressSumOnProd_inner, inner_conj_symm]
  exact hT ((repSumEquiv f u : f.repSum) : L2X) ((repSumEquiv f v : f.repSum) : L2X)

lemma compressSumOnProd_coords (f : HoloHeckeCuspForm) (T : L2X →L[ℂ] L2X)
    (v : WithLp 2 (f.repPlus × f.repMinus)) :
    (compressSumOnProd f T v).ofLp.1 =
      compressSubspace f.repPlus T v.ofLp.1 + compressCross f.repMinus f.repPlus T v.ofLp.2 ∧
    (compressSumOnProd f T v).ofLp.2 =
      compressCross f.repPlus f.repMinus T v.ofLp.1 + compressSubspace f.repMinus T v.ofLp.2 := by
  constructor
  · apply ext_inner_right ℂ
    intro w₁
    have hw : ⟪(compressSumOnProd f T v).ofLp.1, w₁⟫ =
        ⟪compressSumOnProd f T v, WithLp.toLp 2 (w₁, (0 : f.repMinus))⟫ := by
      simp [WithLp.prod_inner_apply]
    rw [hw, compressSumOnProd_inner, repSumEquiv_apply_val, repSumEquiv_apply_val]
    simp only [ZeroMemClass.coe_zero, add_zero, map_add, inner_add_left,
      compressSubspace_inner, compressCross_inner]
  · apply ext_inner_right ℂ
    intro w₂
    have hw : ⟪(compressSumOnProd f T v).ofLp.2, w₂⟫ =
        ⟪compressSumOnProd f T v, WithLp.toLp 2 ((0 : f.repPlus), w₂)⟫ := by
      simp [WithLp.prod_inner_apply]
    rw [hw, compressSumOnProd_inner, repSumEquiv_apply_val, repSumEquiv_apply_val]
    simp only [ZeroMemClass.coe_zero, zero_add, map_add, inner_add_left,
      compressSubspace_inner, compressCross_inner]

/-! ### 3. Right-`K` Weight Orthogonality Directly from `liouvilleMeasure` -/

private lemma slK_add (θ₁ θ₂ : ℝ) : slK (θ₁ + θ₂) = slK θ₁ * slK θ₂ := by
  apply Subtype.ext; ext i j
  change (slK (θ₁ + θ₂) : Matrix (Fin 2) (Fin 2) ℝ) i j =
    ((slK θ₁ : Matrix (Fin 2) (Fin 2) ℝ) * (slK θ₂ : Matrix (Fin 2) (Fin 2) ℝ)) i j
  fin_cases i <;> fin_cases j <;>
    simp [slK, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rightMulX_iwasawaRaw_rotKG (z : ℍ) (θ₁ θ₂ : ℝ) :
    rightMulX (projX (iwasawaRaw z θ₁)) (rotKG θ₂) = projX (iwasawaRaw z (θ₁ + θ₂)) := by
  unfold rightMulX iwasawaRaw rotKG toG
  change projX (QuotientGroup.mk (slN z.re * slA z.im z.im_pos * slK θ₁) *
    QuotientGroup.mk (slK θ₂)) = _
  rw [← QuotientGroup.mk_mul, mul_assoc, ← slK_add]

private lemma fourier_pi_coe (m : ℤ) (θ : ℝ) :
    @fourier Real.pi m (θ : AddCircle Real.pi) =
      Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  field_simp [hpi]

private lemma integral_fourier_pi_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ θ : AddCircle Real.pi, @fourier Real.pi m θ
      ∂(@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩) = 0 := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage Real.pi 0]
  simp only [zero_add]
  have hfn : (fun θ : ℝ => @fourier Real.pi m (θ : AddCircle Real.pi)) =
      fun θ : ℝ => Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) := funext (fourier_pi_coe m)
  rw [hfn]
  set c : ℂ := 2 * (m : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact mul_ne_zero (mul_ne_zero (by norm_num) hmC) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ)))
        (Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
    have h2 := (Complex.hasDerivAt_exp (c * (θ : ℂ))).comp θ h1
    have h3 := h2.const_mul c⁻¹
    refine h3.congr_deriv ?_
    rw [← mul_assoc, mul_comm c⁻¹ (Complex.exp _), mul_assoc, inv_mul_cancel₀ hc, mul_one]
    congr 1; dsimp [c]; ring
  have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Real.pi)]
  have hpi_eq : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
    have : c * (Real.pi : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  simp [hpi_eq]

private lemma continuous_iwasawaRaw_pair :
    Continuous (fun p : ℍ × ℝ => projX (iwasawaRaw p.1 p.2)) := by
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
  exact continuous_coinduced_rng.comp (continuous_coinduced_rng.comp hcont_mat)

private lemma measurable_iwasawaMap :
    Measurable (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) := by
  have hopen : IsOpenQuotientMap (Prod.map (id : ℍ → ℍ)
      (QuotientAddGroup.mk : ℝ → AddCircle Real.pi)) :=
    IsOpenQuotientMap.prodMap IsOpenQuotientMap.id QuotientAddGroup.isOpenQuotientMap_mk
  have hcont : Continuous (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) :=
    (hopen.continuous_comp_iff).mp continuous_iwasawaRaw_pair
  exact hcont.measurable

/-- Any `L¹` function `h : PhaseSpaceX → ℂ` of nonzero right-`K` weight `HasWeight m h` (`m ≠ 0`)
    has vanishing Liouville integral `∫ x, h x ∂liouvilleMeasure = 0`. -/
theorem integral_eq_zero_of_hasWeight {m : ℤ} (hm : m ≠ 0) (h : PhaseSpaceX → ℂ)
    (hweight : HasWeight m h) (hint : Integrable h liouvilleMeasure) :
    ∫ x, h x ∂liouvilleMeasure = 0 := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hmeas_map : AEMeasurable (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) fdMeasure :=
    measurable_iwasawaMap.aemeasurable
  have hmeas_h : AEStronglyMeasurable h liouvilleMeasure := hint.aestronglyMeasurable
  unfold liouvilleMeasure at hint hmeas_h ⊢
  rw [integral_map hmeas_map hmeas_h]
  have hint_prod : Integrable (fun p : ℍ × AddCircle Real.pi => h (projX (iwasawaG p.1 p.2))) fdMeasure :=
    (integrable_map_measure hmeas_h hmeas_map).mp hint
  unfold fdMeasure at hint_prod ⊢
  rw [integral_prod _ hint_prod]
  have hzero : ∀ z : ℍ,
      ∫ θ : AddCircle Real.pi, h (projX (iwasawaG z θ)) ∂AddCircle.haarAddCircle = 0 := by
    intro z
    have heq : (fun θ : AddCircle Real.pi => h (projX (iwasawaG z θ))) =
        fun θ : AddCircle Real.pi => @fourier Real.pi m θ * h (projX (iwasawaRaw z 0)) := by
      funext θ
      refine Quotient.inductionOn' θ fun t => ?_
      change h (projX (iwasawaRaw z t)) =
        @fourier Real.pi m (t : AddCircle Real.pi) * h (projX (iwasawaRaw z 0))
      have hr : projX (iwasawaRaw z t) = rightMulX (projX (iwasawaRaw z 0)) (rotKG t) := by
        rw [rightMulX_iwasawaRaw_rotKG, zero_add]
      rw [hr, hweight, fourier_pi_coe]
    rw [heq, integral_mul_const, integral_fourier_pi_eq_zero hm, zero_mul]
  simp [hzero]

/-- Pointwise inner product formula for `paperInner (mulOpBounded g ... u) v` when `u, v` are
    represented by `ψ₁, ψ₂`. -/
lemma paperInner_mulOpBounded_toLp
    (g : PhaseSpaceX → ℂ) (hg : AEStronglyMeasurable g liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ x, ‖g x‖ ≤ B)
    (ψ₁ ψ₂ : PhaseSpaceX → ℂ) (h₁ : MemLp ψ₁ 2 liouvilleMeasure) (h₂ : MemLp ψ₂ 2 liouvilleMeasure) :
    paperInner (mulOpBounded g hg B hB hbdd (h₁.toLp ψ₁)) (h₂.toLp ψ₂) =
      ∫ x, g x * ψ₁ x * star (ψ₂ x) ∂liouvilleMeasure := by
  unfold paperInner
  rw [L2.inner_def]
  apply integral_congr_ae
  have hcoe : (mulOpBounded g hg B hB hbdd (h₁.toLp ψ₁) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure]
      fun x => g x * ψ₁ x := by
    filter_upwards [MemLp.coeFn_toLp (mul_memLp_of_bdd g hg B hB hbdd (h₁.toLp ψ₁)),
      h₁.coeFn_toLp] with x hx1 hx2
    change (mul_memLp_of_bdd g hg B hB hbdd (h₁.toLp ψ₁)).toLp _ x = g x * ψ₁ x
    rw [hx1, hx2]
  filter_upwards [hcoe, h₂.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]
  simp only [RCLike.inner_apply, starRingEnd_apply]

/-- Right-`K` weight orthogonality for `paperInner (mulOpBounded g ... ψ₁) ψ₂`:
    if `g` has weight `2d`, `ψ₁` has weight `2k₁`, `ψ₂` has weight `2k₂`, and `k₁ + d ≠ k₂`,
    then `paperInner (mulOpBounded g ... ψ₁) ψ₂ = 0`. -/
theorem paperInner_mulOpBounded_eq_zero_of_weight
    (g : PhaseSpaceX → ℂ) (hg : AEStronglyMeasurable g liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ x, ‖g x‖ ≤ B)
    {d k₁ k₂ : ℤ} (hwd : HasWeight d g)
    (ψ₁ ψ₂ : PhaseSpaceX → ℂ) (h₁ : MemLp ψ₁ 2 liouvilleMeasure) (h₂ : MemLp ψ₂ 2 liouvilleMeasure)
    (hw₁ : HasWeight k₁ ψ₁) (hw₂ : HasWeight k₂ ψ₂) (hne : k₁ + d ≠ k₂) :
    paperInner (mulOpBounded g hg B hB hbdd (h₁.toLp ψ₁)) (h₂.toLp ψ₂) = 0 := by
  rw [paperInner_mulOpBounded_toLp]
  have hm : d + k₁ - k₂ ≠ 0 := by omega
  have hweight : HasWeight (d + k₁ - k₂) (fun x => g x * ψ₁ x * star (ψ₂ x)) := by
    intro x θ
    simp only [hwd x θ, hw₁ x θ, hw₂ x θ, star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * (k₂ : ℂ) * (θ : ℂ) * Complex.I) =
        -(2 * (k₂ : ℂ) * (θ : ℂ) * Complex.I) := by
      simp [map_mul, Complex.conj_ofReal, map_ofNat]
    rw [hconj]
    calc Complex.exp (2 * (d : ℂ) * (θ : ℂ) * Complex.I) * g x *
            (Complex.exp (2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I) * ψ₁ x) *
            ((starRingEnd ℂ) (ψ₂ x) * Complex.exp (-(2 * (k₂ : ℂ) * (θ : ℂ) * Complex.I)))
        = (Complex.exp (2 * (d : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-(2 * (k₂ : ℂ) * (θ : ℂ) * Complex.I))) *
            (g x * ψ₁ x * (starRingEnd ℂ) (ψ₂ x)) := by ring
      _ = Complex.exp (2 * ((d + k₁ - k₂ : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
            (g x * ψ₁ x * (starRingEnd ℂ) (ψ₂ x)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
  have hint : Integrable (fun x => g x * ψ₁ x * star (ψ₂ x)) liouvilleMeasure := by
    have hm1 : MemLp (fun x => g x * ψ₁ x) 2 liouvilleMeasure := by
      refine MemLp.mono' (h₁.norm.const_mul B) (hg.mul h₁.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
    have hm2 : MemLp (fun x => star (ψ₂ x)) 2 liouvilleMeasure := by
      refine MemLp.mono' h₂.norm (Complex.continuous_conj.comp_aestronglyMeasurable h₂.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by simp)
    exact hm1.integrable_mul hm2
  exact integral_eq_zero_of_hasWeight hm _ hweight hint

/-! ### 4. Right-`K` Fourier Series Convergence in Operator Norm -/

/-- For any continuous `F : X → ℂ`, `fourierMode d F` is continuous on `X`. -/
lemma continuous_fourierMode (d : ℤ) (F : PhaseSpaceX → ℂ) (hF : Continuous F) :
    Continuous (fourierMode d F) := by
  have hcont_mul : Continuous (fun p : PhaseSpaceX × ℝ => rightMulX p.1 (rotKG p.2)) := by
    have hq_g : IsOpenQuotientMap (toG : SL(2, ℝ) → GroupG) :=
      QuotientGroup.isOpenQuotientMap_mk
    have hq_p : IsOpenQuotientMap (projX : GroupG → PhaseSpaceX) := by
      refine ⟨Quot.mk_surjective, continuous_coinduced_rng, ?_⟩
      intro U hU
      rw [isOpen_coinduced]
      have hpre : projX ⁻¹' (projX '' U) = ⋃ γ : LatticeGamma, (fun g => gammaToG γ * g) ⁻¹' U := by
        ext g; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
        constructor
        · rintro ⟨g', hg', heq⟩
          have hγ : Relation.EqvGen gammaLeftRel g' g := Quot.eq.mp heq
          have hex : ∀ a b : GroupG, Relation.EqvGen gammaLeftRel a b →
              ∃ γ' : LatticeGamma, gammaToG γ' * b = a := by
            intro a b hab
            induction hab with
            | rel x y h =>
              rcases h with ⟨γ, rfl⟩
              exact ⟨γ⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩
            | refl => exact ⟨1, by simp⟩
            | symm x y _ ih =>
              rcases ih with ⟨γ, rfl⟩
              exact ⟨γ⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩
            | trans x y z _ _ ih1 ih2 =>
              rcases ih1 with ⟨γ1, rfl⟩
              rcases ih2 with ⟨γ2, rfl⟩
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
  unfold fourierMode
  refine continuous_const.mul ?_
  have hker : Continuous (fun p : PhaseSpaceX × ℝ =>
      F (rightMulX p.1 (rotKG p.2)) * Complex.exp (-(2 * (d : ℂ) * (p.2 : ℂ) * Complex.I))) :=
    (hF.comp hcont_mul).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).neg)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hker 0 Real.pi

/-- Operator-norm bound `‖mulOpBounded φ ...‖ ≤ B`. -/
lemma norm_mulOpBounded_le (φ : PhaseSpaceX → ℂ)
    (hmeas : AEStronglyMeasurable φ liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ x, ‖φ x‖ ≤ B) :
    ‖mulOpBounded φ hmeas B hB hbdd‖ ≤ B := by
  unfold mulOpBounded
  exact LinearMap.mkContinuous_norm_le _ hB _

/-- Pointwise Fourier series convergence `HasSum (fun d => fourierMode d F x) (F x)` whenever
    `d ↦ fourierMode d F x` is summable for continuous `F : X → ℂ`. -/
lemma hasSum_fourierMode_pointwise (F : PhaseSpaceX → ℂ) (hF : Continuous F) (x : PhaseSpaceX)
    (hsum : Summable (fun d : ℤ => fourierMode d F x)) :
    HasSum (fun d : ℤ => fourierMode d F x) (F x) := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hper : Function.Periodic (fun θ : ℝ => F (rightMulX x (rotKG θ))) Real.pi := by
    intro θ
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    apply congrArg F
    change projX (toG (A * slK (θ + Real.pi))) = projX (toG (A * slK θ))
    congr 1; unfold toG
    rw [slK_add_pi, QuotientGroup.eq]
    have hmul : A * (-slK θ) = -(A * slK θ) := by
      apply Subtype.ext; ext i j
      change ((A : Matrix (Fin 2) (Fin 2) ℝ) * (-(slK θ : Matrix (Fin 2) (Fin 2) ℝ))) i j =
        -((A : Matrix (Fin 2) (Fin 2) ℝ) * (slK θ : Matrix (Fin 2) (Fin 2) ℝ)) i j
      simp
    rw [hmul, show -(A * slK θ) = (-1 : SL(2, ℝ)) * (A * slK θ) by simp]
    have hc : (-1 : SL(2, ℝ)) ∈ Subgroup.center SL(2, ℝ) :=
      Subgroup.mem_center_iff.mpr fun y => by simp
    have hcomm : ∀ y : SL(2, ℝ), y * (-1 : SL(2, ℝ)) = (-1 : SL(2, ℝ)) * y :=
      Subgroup.mem_center_iff.mp hc
    rw [mul_inv_rev, mul_assoc, ← mul_assoc (A * slK θ)⁻¹ (-1 : SL(2, ℝ))⁻¹,
      show (-1 : SL(2, ℝ))⁻¹ = -1 by rw [inv_eq_iff_mul_eq_one]; simp,
      hcomm, mul_assoc, inv_mul_cancel, mul_one]
    exact hc
  have hcont_rot : Continuous (fun θ : ℝ => F (rightMulX x (rotKG θ))) := by
    have hmat : Continuous (fun θ : ℝ => rotKG θ) := by
      refine continuous_coinduced_rng.comp (Continuous.subtype_mk
        (continuous_pi fun i => continuous_pi fun j => ?_) _)
      fin_cases i <;> fin_cases j
      · exact Real.continuous_cos
      · exact Real.continuous_sin
      · exact Real.continuous_sin.neg
      · exact Real.continuous_cos
    have hrm : Continuous (fun g : GroupG => rightMulX x g) := by
      obtain ⟨g₀, rfl⟩ := Quot.exists_rep x
      exact continuous_coinduced_rng.comp (continuous_const.mul continuous_id)
    exact hF.comp (hrm.comp hmat)
  let fC : C(AddCircle Real.pi, ℂ) :=
    ⟨hper.lift, QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp hcont_rot⟩
  have hcoeff : ∀ d : ℤ, fourierCoeff fC d = fourierMode d F x := by
    intro d
    rw [fourierCoeff_eq_intervalIntegral fC d 0]
    simp only [zero_add, Complex.real_smul, smul_eq_mul]
    unfold fourierMode
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change @fourier Real.pi (-d) (θ : AddCircle Real.pi) *
        F (rightMulX x (rotKG θ)) =
      F (rightMulX x (rotKG θ)) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))
    rw [fourier_pi_coe (-d), mul_comm]
    congr 2; push_cast; ring
  have hsum' : Summable (fourierCoeff fC) := by
    simpa [funext hcoeff] using hsum
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum' (0 : AddCircle Real.pi)
  have h0 : fC 0 = F x := by
    change F (rightMulX x (rotKG 0)) = F x
    have hrot0 : rotKG 0 = 1 := by
      unfold rotKG toG
      have h1 : slK 0 = 1 := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [slK]
      rw [h1]; rfl
    rw [hrot0]
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    change F (projX (g * 1)) = F (projX g)
    rw [mul_one]
  rw [h0] at hpt
  refine hpt.congr_fun fun d => ?_
  simp [hcoeff d, fourier_apply]

private lemma tsum_compl_eq_sub {M : ℤ → ℝ} (hM_nn : ∀ d, 0 ≤ M d) (hM_sum : Summable M)
    (s : Finset ℤ) :
    (∑' d : ℤ, if d ∈ s then (0 : ℝ) else M d) = (∑' d : ℤ, M d) - ∑ d ∈ s, M d := by
  have hs1 : Summable (fun d : ℤ => if d ∈ s then M d else 0) :=
    summable_of_ne_finset_zero (s := s) fun d hd => by simp [hd]
  have hs2 : Summable (fun d : ℤ => if d ∈ s then (0 : ℝ) else M d) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact le_rfl; exact hM_nn d])
      (fun d => by split_ifs <;> [exact hM_nn d; exact le_rfl]) hM_sum
  have hadd := hs1.tsum_add hs2
  have hfun : (fun d : ℤ => (if d ∈ s then M d else 0) + (if d ∈ s then (0 : ℝ) else M d)) = M := by
    funext d; split_ifs <;> ring
  rw [hfun] at hadd
  have hfin : (∑' d : ℤ, if d ∈ s then M d else 0) = ∑ d ∈ s, M d := by
    rw [tsum_eq_sum (s := s) fun d hd => by simp [hd]]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  linarith

private lemma fourierMode_finset_tail_bound {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (M : ℤ → ℝ) (hM_nn : ∀ d, 0 ≤ M d) (hM_sum : Summable M)
    (hM_bd : ∀ d x, ‖fourierMode d F.toFun x‖ ≤ M d) (s : Finset ℤ) (x : PhaseSpaceX) :
    ‖(∑ d ∈ s, fourierMode d F.toFun x) - F.toFun x‖ ≤
      ∑' d : ℤ, if d ∈ s then (0 : ℝ) else M d := by
  have hsum_x : Summable (fun d : ℤ => fourierMode d F.toFun x) :=
    Summable.of_norm_bounded hM_sum (fun d => hM_bd d x)
  have hhas_x := hasSum_fourierMode_pointwise F.toFun F.continuous_toFun x hsum_x
  have hs1 : Summable (fun d : ℤ => if d ∈ s then fourierMode d F.toFun x else 0) :=
    summable_of_ne_finset_zero (s := s) fun d hd => by simp [hd]
  have hs2 : Summable (fun d : ℤ => if d ∈ s then (0 : ℂ) else fourierMode d F.toFun x) :=
    Summable.of_norm_bounded hM_sum fun d => by
      split_ifs <;> [simpa using hM_nn d; exact hM_bd d x]
  have hsplit : F.toFun x = (∑ d ∈ s, fourierMode d F.toFun x) +
      ∑' d : ℤ, if d ∈ s then (0 : ℂ) else fourierMode d F.toFun x := by
    rw [← hhas_x.tsum_eq]
    have hadd := hs1.tsum_add hs2
    have hfun : (fun d : ℤ => (if d ∈ s then fourierMode d F.toFun x else 0) +
        (if d ∈ s then (0 : ℂ) else fourierMode d F.toFun x)) = fun d => fourierMode d F.toFun x := by
      funext d; split_ifs <;> ring
    rw [hfun] at hadd
    have hfin : (∑' d : ℤ, if d ∈ s then fourierMode d F.toFun x else 0) =
        ∑ d ∈ s, fourierMode d F.toFun x := by
      rw [tsum_eq_sum (s := s) fun d hd => by simp [hd]]
      exact Finset.sum_congr rfl fun d hd => by simp [hd]
    rw [hadd, hfin]
  have hsub : (∑ d ∈ s, fourierMode d F.toFun x) - F.toFun x =
      -(∑' d : ℤ, if d ∈ s then (0 : ℂ) else fourierMode d F.toFun x) := by
    rw [hsplit]; ring
  rw [hsub, norm_neg]
  refine (norm_tsum_le_tsum_norm hs2.norm).trans ?_
  have hsR : Summable (fun d : ℤ => if d ∈ s then (0 : ℝ) else M d) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact le_rfl; exact hM_nn d])
      (fun d => by split_ifs <;> [exact hM_nn d; exact le_rfl]) hM_sum
  exact hs2.norm.tsum_le_tsum (fun d => by split_ifs <;> [simp; exact hM_bd d x]) hsR

private lemma mulOpBounded_coeFn_ae
    (φ : PhaseSpaceX → ℂ) (hmeas : AEStronglyMeasurable φ liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ x, ‖φ x‖ ≤ B) (u : L2X) :
    ((mulOpBounded φ hmeas B hB hbdd u : L2X) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure]
      fun x => φ x * u x :=
  MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd u)

private lemma mulOp_coeFn_ae {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) (u : L2X) :
    ((mulOp F u : L2X) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure] fun x => F.toFun x * u x := by
  unfold mulOp
  exact mulOpBounded_coeFn_ae _ _ _ _ _ u

private lemma finset_sum_mulOpBounded_sub_mulOp {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (M : ℤ → ℝ) (hM_nn : ∀ d, 0 ≤ M d) (hM_bd : ∀ d x, ‖fourierMode d F.toFun x‖ ≤ M d)
    (s : Finset ℤ) (R : ℝ) (hR_nn : 0 ≤ R)
    (hpt_bd : ∀ x, ‖(∑ d ∈ s, fourierMode d F.toFun x) - F.toFun x‖ ≤ R) (u : L2X) :
    let op : ℤ → (L2X →L[ℂ] L2X) := fun d =>
      mulOpBounded (fourierMode d F.toFun)
        (continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable
        (M d) (hM_nn d) (hM_bd d)
    ‖(∑ d ∈ s, op d) u - mulOp F u‖ ≤ R * ‖u‖ := by
  intro op
  have hmeas_diff : AEStronglyMeasurable
      (fun x => (∑ d ∈ s, fourierMode d F.toFun x) - F.toFun x) liouvilleMeasure :=
    ((continuous_finsetSum s fun d _ =>
      continuous_fourierMode d F.toFun F.continuous_toFun).sub F.continuous_toFun).aestronglyMeasurable
  have hsum_ae : ∀ (t : Finset ℤ),
      (((∑ d ∈ t, op d) u : L2X) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure]
        fun x => (∑ d ∈ t, fourierMode d F.toFun x) * u x := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 liouvilleMeasure] with x hx
      simpa [Finset.sum_empty] using hx
    | @insert d t hdt ih =>
      rw [Finset.sum_insert hdt]
      have hadd_apply : (op d + ∑ i ∈ t, op i) u = op d u + (∑ i ∈ t, op i) u := rfl
      rw [hadd_apply]
      filter_upwards [Lp.coeFn_add (op d u) ((∑ i ∈ t, op i) u), ih,
        mulOpBounded_coeFn_ae (fourierMode d F.toFun)
          (continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable
          (M d) (hM_nn d) (hM_bd d) u] with x hadd hih hop
      simp only [Pi.add_apply, Finset.sum_insert hdt, add_mul] at hadd hih hop ⊢
      rw [hadd, hih, hop]
  have heq_u : (∑ d ∈ s, op d) u - mulOp F u =
      mulOpBounded (fun x => (∑ d ∈ s, fourierMode d F.toFun x) - F.toFun x)
        hmeas_diff R hR_nn hpt_bd u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((∑ d ∈ s, op d) u) (mulOp F u), hsum_ae s,
      mulOp_coeFn_ae F u, mulOpBounded_coeFn_ae _ hmeas_diff R hR_nn hpt_bd u] with x hsub hs_x hF_x hd_x
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hs_x, hF_x, hd_x, sub_mul]
  rw [heq_u]
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (norm_mulOpBounded_le _ _ R hR_nn hpt_bd) (norm_nonneg u))

private lemma clm_apply_hasSum {f : ℤ → (L2X →L[ℂ] L2X)} {A : L2X →L[ℂ] L2X}
    (hf : HasSum f A) (u : L2X) :
    Filter.Tendsto (fun s : Finset ℤ => (∑ d ∈ s, f d) u) Filter.atTop (nhds (A u)) := by
  have h1 : HasSum (fun d => f d u) (A u) := (ContinuousLinearMap.apply ℂ L2X u).hasSum hf
  have hfn : (fun s : Finset ℤ => (∑ d ∈ s, f d) u) = fun s : Finset ℤ => ∑ d ∈ s, f d u :=
    funext fun s => ContinuousLinearMap.sum_apply s f u
  rwa [hfn]

/-- Operator-norm convergence of the Fourier-mode multiplication operators to `mulOp F`
    given a uniform summable bound `‖fourierMode d F.toFun x‖ ≤ M d`. -/
theorem hasSum_mulOp_fourierMode {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (M : ℤ → ℝ) (hM_nn : ∀ d, 0 ≤ M d) (hM_sum : Summable M)
    (hM_bd : ∀ d x, ‖fourierMode d F.toFun x‖ ≤ M d) :
    HasSum
      (fun d : ℤ => mulOpBounded (fourierMode d F.toFun)
        (continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable
        (M d) (hM_nn d) (hM_bd d))
      (mulOp F) := by
  let op : ℤ → (L2X →L[ℂ] L2X) := fun d =>
    mulOpBounded (fourierMode d F.toFun)
      (continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable
      (M d) (hM_nn d) (hM_bd d)
  have hsum_op : Summable op :=
    Summable.of_norm_bounded hM_sum fun d => norm_mulOpBounded_le _ _ (M d) (hM_nn d) (hM_bd d)
  have heq : (∑' d : ℤ, op d) = mulOp F := by
    apply ContinuousLinearMap.ext
    intro u
    have hhas' := clm_apply_hasSum hsum_op.hasSum u
    have htsum_tail : Filter.Tendsto (fun s : Finset ℤ => ∑' d : ℤ, if d ∈ s then (0 : ℝ) else M d)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun s : Finset ℤ => (∑' d, M d) - ∑ d ∈ s, M d)
          Filter.atTop (nhds ((∑' d, M d) - ∑' d, M d)) :=
        Filter.Tendsto.const_sub (∑' d, M d) hM_sum.hasSum
      rw [sub_self] at h1
      exact h1.congr fun s => (tsum_compl_eq_sub hM_nn hM_sum s).symm
    have hmul0 : Filter.Tendsto (fun s : Finset ℤ => (∑' d : ℤ, if d ∈ s then (0 : ℝ) else M d) * ‖u‖)
        Filter.atTop (nhds 0) := by
      have h1 := htsum_tail.mul_const ‖u‖
      rwa [zero_mul] at h1
    have hnorm_tendsto : Filter.Tendsto (fun s : Finset ℤ => ‖(∑ d ∈ s, op d) u - mulOp F u‖)
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun s =>
        finset_sum_mulOpBounded_sub_mulOp F M hM_nn hM_bd s
          (∑' d : ℤ, if d ∈ s then (0 : ℝ) else M d)
          (tsum_nonneg fun d => by split_ifs <;> [exact le_rfl; exact hM_nn d])
          (fourierMode_finset_tail_bound F M hM_nn hM_sum hM_bd s) u) hmul0
    have htend : Filter.Tendsto (fun s : Finset ℤ => (∑ d ∈ s, op d) u) Filter.atTop (nhds (mulOp F u)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
    exact tendsto_nhds_unique hhas' htend
  rw [← heq]
  exact hsum_op.hasSum

/-! ### 5. Pointwise Complex Conjugation on `SmoothCompactObs K₀` -/

private lemma derivLeft_conj (Z : ChevalleyDir) (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    derivLeft Z (fun y => star (f y)) x = star (derivLeft Z f x) := by
  unfold derivLeft
  change deriv (fun s : ℝ => Complex.conjCLE (f (rightMulX x (expDirG Z s)))) 0 =
    Complex.conjCLE (deriv (fun s : ℝ => f (rightMulX x (expDirG Z s))) 0)
  by_cases hd : DifferentiableAt ℝ (fun s : ℝ => f (rightMulX x (expDirG Z s))) 0
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s : ℝ => Complex.conjCLE (f (rightMulX x (expDirG Z s)))) 0 := by
      intro hc
      have hcomp := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hc.hasDerivAt).differentiableAt
      have heq : (⇑Complex.conjCLE ∘ fun s : ℝ => Complex.conjCLE (f (rightMulX x (expDirG Z s)))) =
          fun s : ℝ => f (rightMulX x (expDirG Z s)) := funext fun s => by simp
      rw [heq] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]

private lemma iterDerivLeft_conj (w : List ChevalleyDir) (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    iterDerivLeft w (fun y => star (f y)) x = star (iterDerivLeft w f x) := by
  induction w generalizing x with
  | nil => rfl
  | cons Z rest ih =>
    simp only [iterDerivLeft]
    have hfn : iterDerivLeft rest (fun y => star (f y)) = fun y => star (iterDerivLeft rest f y) :=
      funext ih
    rw [hfn, derivLeft_conj]

/-- Pointwise complex conjugate `\bar{F} ∈ C_c^∞(X)` of an observable `F ∈ C_c^∞(X)`. -/
noncomputable def conjObs {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) : SmoothCompactObs K₀ where
  toFun := fun x => star (F.toFun x)
  smooth := by
    unfold IsSmoothOnX
    have heq : iwasawaPullback (fun x => star (F.toFun x)) =
        fun p => Complex.conjCLE (iwasawaPullback F.toFun p) := by
      funext p
      unfold iwasawaPullback
      split_ifs <;> simp
    rw [heq]
    exact Complex.conjCLE.contDiff.comp_contDiffOn F.smooth
  continuous_toFun := Complex.continuous_conj.comp F.continuous_toFun
  support_subset := by
    have hsupp : Function.support (fun x => star (F.toFun x)) = Function.support F.toFun := by
      ext x; simp [Function.mem_support]
    unfold tsupport
    rw [hsupp]
    exact F.support_subset
  derivs_bdd := fun w => by
    have hrange : (Set.range fun x : PhaseSpaceX => ‖iterDerivLeft w (fun y => star (F.toFun y)) x‖) =
        Set.range fun x : PhaseSpaceX => ‖iterDerivLeft w F.toFun x‖ := by
      ext v
      simp only [Set.mem_range]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, by rwa [iterDerivLeft_conj, norm_star] at hx⟩,
             fun ⟨x, hx⟩ => ⟨x, by rw [iterDerivLeft_conj, norm_star]; exact hx⟩⟩
    rw [hrange]
    exact F.derivs_bdd w

lemma normC_conjObs {K₀ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₀) :
    normC K₀ r (conjObs F) = normC K₀ r F := by
  unfold normC conjObs
  congr 1; ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, x, rfl⟩
    exact ⟨w, hw, x, by rw [iterDerivLeft_conj, norm_star]⟩
  · rintro ⟨w, hw, x, rfl⟩
    exact ⟨w, hw, x, by rw [iterDerivLeft_conj, norm_star]⟩

lemma mF_conjObs {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) :
    mF (conjObs F) = star (mF F) := by
  unfold mF conjObs
  change ∫ x, Complex.conjCLE (F.toFun x) ∂liouvilleMeasure =
    Complex.conjCLE (∫ x, F.toFun x ∂liouvilleMeasure)
  exact Complex.conjCLE.integral_comp_comm F.toFun

lemma fourierMode_conj (d : ℤ) (F : PhaseSpaceX → ℂ) (x : PhaseSpaceX) :
    fourierMode (-d) (fun y => star (F y)) x = star (fourierMode d F x) := by
  unfold fourierMode
  rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
  change (∫ θ in Set.Ioc (0 : ℝ) Real.pi,
      star (F (rightMulX x (rotKG θ))) *
        Complex.exp (-(2 * ((-d : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
    Complex.conjCLE (∫ θ in Set.Ioc (0 : ℝ) Real.pi,
      F (rightMulX x (rotKG θ)) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)))
  rw [← Complex.conjCLE.integral_comp_comm]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp only [Complex.conjCLE_apply, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, map_neg, map_ofNat, map_intCast, Complex.star_def]
  congr 2; push_cast; ring

/-- Exact conjugation symmetry between `π_ℓ^-` and `π_ℓ^+` matrix entries:
    `‖⟨F_d \bar{ψ^+_j}, \bar{ψ^+_{j-d}}⟩ - δ_{d,0} m(F)‖ =
     ‖⟨(\bar{F})_{-d} ψ^+_j, ψ^+_{j-d}⟩ - δ_{-d,0} m(\bar{F})‖`. -/
theorem holo_coeff_conj_symm {K₀ : Set PhaseSpaceX} (f : HoloHeckeCuspForm)
    (F : SmoothCompactObs K₀) (d : ℤ) (j : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hbd : ∀ x, ‖fourierMode d F.toFun x‖ ≤ B) :
    let hbd' : ∀ x, ‖fourierMode (-d) (conjObs F).toFun x‖ ≤ B := fun x => by
      change ‖fourierMode (-d) (fun y => star (F.toFun y)) x‖ ≤ B
      rw [fourierMode_conj, norm_star]; exact hbd x
    ‖paperInner (mulOpBounded (fourierMode d F.toFun)
          (continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable B hB hbd
          (f.psiMinusL2 j))
        (f.psiMinusL2 ((j : ℤ) - d).toNat) - (if d = 0 then mF F else 0)‖ =
    ‖paperInner (mulOpBounded (fourierMode (-d) (conjObs F).toFun)
          (continuous_fourierMode (-d) (conjObs F).toFun (conjObs F).continuous_toFun).aestronglyMeasurable
          B hB hbd' (f.psiPlusL2 j))
        (f.psiPlusL2 ((j : ℤ) + -d).toNat) - (if -d = 0 then mF (conjObs F) else 0)‖ := by
  intro hbd'
  have h1 := paperInner_mulOpBounded_toLp (fourierMode d F.toFun)
    (continuous_fourierMode d F.toFun F.continuous_toFun).aestronglyMeasurable B hB hbd
    (fun x => star (f.psiPlusFun j x))
    (fun x => star (f.psiPlusFun ((j : ℤ) - d).toNat x))
    (f.psiMinusFun_memLp j) (f.psiMinusFun_memLp ((j : ℤ) - d).toNat)
  have h2 := paperInner_mulOpBounded_toLp (fourierMode (-d) (conjObs F).toFun)
    (continuous_fourierMode (-d) (conjObs F).toFun (conjObs F).continuous_toFun).aestronglyMeasurable
    B hB hbd'
    (f.psiPlusFun j) (f.psiPlusFun ((j : ℤ) + -d).toNat)
    (f.psiPlusFun_memLp j) (f.psiPlusFun_memLp ((j : ℤ) + -d).toNat)
  change ‖paperInner (mulOpBounded _ _ B hB hbd (f.psiMinusL2 j))
        (f.psiMinusL2 ((j : ℤ) - d).toNat) - (if d = 0 then mF F else 0)‖ = _
  rw [HoloHeckeCuspForm.psiMinusL2, HoloHeckeCuspForm.psiMinusL2,
    HoloHeckeCuspForm.psiPlusL2, HoloHeckeCuspForm.psiPlusL2, h1, h2]
  have hconj_int :
      ∫ x, fourierMode (-d) (conjObs F).toFun x * f.psiPlusFun j x *
          star (f.psiPlusFun ((j : ℤ) + -d).toNat x) ∂liouvilleMeasure =
      star (∫ x, fourierMode d F.toFun x * star (f.psiPlusFun j x) *
          star (star (f.psiPlusFun ((j : ℤ) - d).toNat x)) ∂liouvilleMeasure) := by
    have hidx : ((j : ℤ) + -d).toNat = ((j : ℤ) - d).toNat := by congr 1
    rw [hidx]
    change _ = Complex.conjCLE (∫ x, _ ∂liouvilleMeasure)
    rw [← Complex.conjCLE.integral_comp_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change fourierMode (-d) (fun y => star (F.toFun y)) x * f.psiPlusFun j x *
        star (f.psiPlusFun ((j : ℤ) - d).toNat x) =
      star (fourierMode d F.toFun x * star (f.psiPlusFun j x) *
        star (star (f.psiPlusFun ((j : ℤ) - d).toNat x)))
    rw [fourierMode_conj, star_mul, star_mul, star_star, star_star]
    ring
  rw [hconj_int]
  have hite : (if -d = 0 then mF (conjObs F) else 0) = star (if d = 0 then mF F else 0) := by
    by_cases hd : d = 0
    · simp [hd, mF_conjObs]
    · have hnd : -d ≠ 0 := neg_ne_zero.mpr hd
      simp [hd, hnd]
  rw [hite, ← star_sub, norm_star]

end EffectiveQUE.RealObjects.RealOperators
