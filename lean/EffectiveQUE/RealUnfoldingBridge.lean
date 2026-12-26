-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.RealSpectralBridge
public import EffectiveQUE.RealPropLift
public import EffectiveQUE.RealFourierExpansions
public import EffectiveQUE.RealKirillovBridge
public import EffectiveQUE.RealHoloUnfolding
public import EffectiveQUE.MaassSieveEngine
public import EffectiveQUE.HoloSieveEngine
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unfolding, Cusp Escape, `Z`-Supremum, Geometric Telescoping, and Compact Anchor Bridge

Proves with zero open proofs and zero custom axioms:
1. `dyadic_geometric_telescoping`: exact `O(E_geo + n₀ E_flat)` telescoping inequality for Lemma 7.2.
2. `maass_Z_exists`: finite-supremum `Z` over dyadic `(N, h) ∈ [t^{1/5}, t^3] × [1, (log t)²]`
   from `MaassSieveEngine.prop_6_2_maass_shifted_conv`.
3. `K_shell`, `anchor_v0_obs`, `shellC1_obs`: compactly supported smooth observables (`SmoothCompactObs K_shell`)
   with `0 < (mF anchor_v0_obs).re`, `(mF anchor_v0_obs).im = 0`, and right-`K`-invariance.
4. `cuspCutoff_measure_bound`, `maass_cusp_cutoff_bound`, `holo_cusp_cutoff_bound`:
   exact cusp-escape bounds on `RealPropLift.cuspCutoff n₀` from horizontal Parseval and
   `RealKirillovBridge.maass_cusp_escape_sum_bound` / `RealHoloUnfolding.holo_cusp_escape_sum_bound`.
5. `maass_unfold_from_lift` and `holo_unfold_from_lift`: general-scale `Y` unfolding of
   `paperInner (mulOp F ψ_k) ψ_{k+d}` from a zero-horizontal-mean compact box lift `Q`,
   splitting `1 ≤ |h| ≤ (log T)²` via shifted-sum bounds and `|h| > (log T)²` via `strip_covering_bound`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealUnfoldingBridge

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory EffectiveQUE

/-! ### 1. Exact `(h, d)` Fourier Mode of a Box Lift, Geometric Telescoping, and `maass_Z_exists` -/

/-- Explicit `(h, d)` Iwasawa Fourier mode `β_h^{(d)}(y)` of a compactly supported lift `Q : GroupG → ℂ`
    (identical to `RealPropLift.liftFourierMode`). -/
noncomputable def liftFourierMode (Q : GroupG → ℂ) (R : ℝ) (h d : ℤ) (y : ℝ) : ℂ :=
  ((1 / Real.pi : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..Real.pi,
      (∫ x in (-R)..R, RealPropLift.iwasawaPullbackG Q (x, y, θ) *
        Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))) *
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))

/-- **Lemma 7.2 geometric-plus-flat telescoping:**
    If `v 0 = 0`, `|v (j + 1) - (1 / 2) * v j| ≤ E_geo / 2^j + E_flat` for all `j < n₀`,
    `|c₁| ≤ E₀`, and `|1 - α - (c₁ + ∑_{j < n₀} v j)| ≤ E_tail`, then
    `|1 - α| ≤ E₀ + 4 * E_geo + 2 * n₀ * E_flat + E_tail`. -/
theorem dyadic_geometric_telescoping
    (n₀ : ℕ) (α c₁ E₀ E_geo E_flat E_tail : ℝ) (v : ℕ → ℝ)
    (_hE₀ : 0 ≤ E₀) (hEg : 0 ≤ E_geo) (_hEf : 0 ≤ E_flat) (_hEt : 0 ≤ E_tail)
    (hv0 : v 0 = 0)
    (hstep : ∀ j < n₀, |v (j + 1) - (1 / 2 : ℝ) * v j| ≤ E_geo / (2 : ℝ) ^ j + E_flat)
    (hc1 : |c₁| ≤ E₀)
    (htail : |1 - α - (c₁ + ∑ j ∈ Finset.range n₀, v j)| ≤ E_tail) :
    |1 - α| ≤ E₀ + 4 * E_geo + 2 * (n₀ : ℝ) * E_flat + E_tail := by
  set S : ℝ := ∑ j ∈ Finset.range n₀, |v j|
  have hshift : ∑ j ∈ Finset.range n₀, |v (j + 1)| = S + |v n₀| := by
    have h1 := Finset.sum_range_succ' (fun j => |v j|) n₀
    have h2 := Finset.sum_range_succ (fun j => |v j|) n₀
    rw [hv0, abs_zero, add_zero] at h1
    linarith
  have hgeom : ∑ j ∈ Finset.range n₀, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hsum := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n₀
    rw [hsum]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n₀ := by positivity
    have hdiv : ((1 / 2 : ℝ) ^ n₀ - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ n₀) := by ring
    rw [hdiv]
    linarith
  have hrec : ∑ j ∈ Finset.range n₀, |v (j + 1)| ≤
      (1 / 2 : ℝ) * S + 2 * E_geo + (n₀ : ℝ) * E_flat := by
    have hpt : ∀ j ∈ Finset.range n₀,
        |v (j + 1)| ≤ (1 / 2 : ℝ) * |v j| + E_geo * (1 / 2 : ℝ) ^ j + E_flat := by
      intro j hj
      have hj' : j < n₀ := Finset.mem_range.mp hj
      have hs := hstep j hj'
      have htri : |v (j + 1)| ≤ |v (j + 1) - (1 / 2 : ℝ) * v j| + |(1 / 2 : ℝ) * v j| := by
        calc |v (j + 1)| = |(v (j + 1) - (1 / 2 : ℝ) * v j) + (1 / 2 : ℝ) * v j| := by congr 1; ring
          _ ≤ |v (j + 1) - (1 / 2 : ℝ) * v j| + |(1 / 2 : ℝ) * v j| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      have hdiv : E_geo / (2 : ℝ) ^ j = E_geo * (1 / 2 : ℝ) ^ j := by rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
    calc ∑ j ∈ Finset.range n₀, |v (j + 1)|
        ≤ ∑ j ∈ Finset.range n₀, ((1 / 2 : ℝ) * |v j| + E_geo * (1 / 2 : ℝ) ^ j + E_flat) :=
          Finset.sum_le_sum hpt
      _ = (1 / 2 : ℝ) * S + E_geo * (∑ j ∈ Finset.range n₀, (1 / 2 : ℝ) ^ j) + (n₀ : ℝ) * E_flat := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, S]
      _ ≤ (1 / 2 : ℝ) * S + 2 * E_geo + (n₀ : ℝ) * E_flat := by
          nlinarith [mul_le_mul_of_nonneg_left hgeom hEg]
  have hS_le : S ≤ 4 * E_geo + 2 * (n₀ : ℝ) * E_flat := by
    have hnn : 0 ≤ |v n₀| := abs_nonneg _
    linarith
  have hsum_v : |∑ j ∈ Finset.range n₀, v j| ≤ 4 * E_geo + 2 * (n₀ : ℝ) * E_flat :=
    (Finset.abs_sum_le_sum_abs _ _).trans hS_le
  rw [abs_le] at hc1 hsum_v htail ⊢
  constructor <;> linarith

/-- **Section 6 (`maass_Z_exists`):**
    Produces uniform `T₀ ≥ inp.T₀_tho`, `C_Z > 0`, and for every `φ : HeckeMaassForm` with `T₀ ≤ φ.t`,
    an explicit `Z ≥ 0` bounding every dyadic shifted sum on `[t^{1/5}, t^3] × [1, (log t)²]`
    AND obeying the shifted-convolution upper bound for every `0 < κ ≤ 1 / 3`. -/
theorem maass_Z_exists (inp : PublishedAutomorphicInputs) :
    ∃ (T₀ C_Z : ℝ), inp.T₀_tho ≤ T₀ ∧ 0 < C_Z ∧
      ∀ (φ : HeckeMaassForm), T₀ ≤ φ.t →
        ∃ Z : ℝ, 0 ≤ Z ∧
          (∀ (m : ℕ) (h : ℤ),
            let N : ℕ := 2 ^ m
            φ.t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ φ.t ^ 3 →
            1 ≤ |h| → (|h| : ℝ) ≤ (Real.log φ.t) ^ 2 →
            (1 / ((N : ℝ) * inp.L_ad_maass φ)) *
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
                |φ.heckeEig n * φ.heckeEig ((n : ℤ) + h).toNat| ≤ Z) ∧
          (∀ κ : ℝ, 0 < κ → κ ≤ 1 / 3 →
            Z ≤ C_Z * (inp.L_ad_maass φ ^ κ *
                  (Real.log φ.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
                (Real.log φ.t) ^ (-2 : ℤ))) := by
  have hT₀_ge3 : 3 ≤ inp.T₀_tho := by linarith [inp.hT₀_tho]
  obtain ⟨T₀, C_Z, hT₀_le, hCZ_pos, hconv⟩ :=
    MaassSieveEngine.prop_6_2_maass_shifted_conv hT₀_ge3 inp.hC_tho
  refine ⟨T₀, C_Z, hT₀_le, hCZ_pos, fun φ hφ => ?_⟩
  let M_max : ℕ := ⌊φ.t ^ 3⌋₊ + 1
  let H_max : ℤ := ⌈(Real.log φ.t) ^ 2⌉
  let S : Finset (ℕ × ℤ) :=
    ((Finset.range M_max) ×ˢ (Finset.Icc (-H_max) H_max)).filter fun p =>
      φ.t ^ ((1 : ℝ) / 5) ≤ ((2 ^ p.1 : ℕ) : ℝ) ∧ ((2 ^ p.1 : ℕ) : ℝ) ≤ φ.t ^ 3 ∧
      1 ≤ |p.2| ∧ (|p.2| : ℝ) ≤ (Real.log φ.t) ^ 2
  let val : ℕ × ℤ → ℝ := fun p =>
    let N : ℕ := 2 ^ p.1
    (1 / ((N : ℝ) * inp.L_ad_maass φ)) *
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + p.2),
        |φ.heckeEig n * φ.heckeEig ((n : ℤ) + p.2).toNat|
  let Z : ℝ := if hne : S.Nonempty then S.sup' hne val else 0
  have hval_nn : ∀ p : ℕ × ℤ, 0 ≤ val p := fun p => by
    dsimp only [val]
    have hL := inp.L_ad_maass_pos φ
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hZ_nn : 0 ≤ Z := by
    dsimp only [Z]
    split_ifs with hne
    · obtain ⟨p, hp⟩ := hne
      exact (hval_nn p).trans (Finset.le_sup' val hp)
    · exact le_rfl
  refine ⟨Z, hZ_nn, ?_, ?_⟩
  · intro m h N hN_lo hN_hi hh_lo hh_hi
    dsimp only [N] at hN_lo hN_hi ⊢
    have hm_lt : m < M_max := by
      have hm_le : m < 2 ^ m := Nat.lt_two_pow_self
      have h2m_le : 2 ^ m ≤ ⌊φ.t ^ 3⌋₊ := Nat.le_floor hN_hi
      omega
    have hh_mem : h ∈ Finset.Icc (-H_max) H_max := by
      rw [Finset.mem_Icc]
      have h1 : ((|h| : ℤ) : ℝ) ≤ (H_max : ℝ) := by
        rw [Int.cast_abs]; exact hh_hi.trans (Int.le_ceil _)
      have h2 : |h| ≤ H_max := by exact_mod_cast h1
      exact abs_le.mp h2
    have hpS : (m, h) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hm_lt, hh_mem⟩, hN_lo, hN_hi, hh_lo, hh_hi⟩
    have hne : S.Nonempty := ⟨(m, h), hpS⟩
    dsimp only [Z]
    rw [dif_pos hne]
    exact Finset.le_sup' val hpS
  · intro κ hκ0 hκ1
    have hbound_rhs_nn : 0 ≤ C_Z * (inp.L_ad_maass φ ^ κ *
        (Real.log φ.t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
        (Real.log φ.t) ^ (-2 : ℤ)) := by
      have hL := inp.L_ad_maass_pos φ
      have hlog : 0 < Real.log φ.t := Real.log_pos (by linarith [φ.ht])
      positivity
    dsimp only [Z]
    split_ifs with hne
    · refine Finset.sup'_le hne val fun ⟨m, h⟩ hp => ?_
      simp only [S, Finset.mem_filter] at hp
      exact hconv φ.t (inp.L_ad_maass φ) φ.heckeEig hφ (inp.L_ad_maass_pos φ)
        (fun N h' h1 h2 h3 h4 => inp.tho26_prop34 φ N h' (hT₀_le.trans hφ) h1 h2 h3 h4)
        (fun v hv1 hv2 => inp.tho26_eq219 φ v (hT₀_le.trans hφ) hv1 hv2)
        (2 ^ m) h κ hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hκ0 hκ1
    · exact hbound_rhs_nn

/-! ### Shared Private Helpers -/

private lemma ofReal_tsum_le_tsum_ofReal {α : Type*} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑' a, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by
  by_cases hs : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le

private lemma summable_int_of_nat {f : ℤ → ℝ}
    (h1 : Summable fun n : ℕ => f n) (h2 : Summable fun n : ℕ => f (-((n : ℤ) + 1))) :
    Summable f := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨h1, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine h2.congr fun n => ?_
  have heq : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by omega
  rw [heq]

private lemma projX_iwasawaRaw_rotKG (z : ℍ) (θ : ℝ) :
    projX (iwasawaRaw z θ) = rightMulX (projX (iwasawaRaw z 0)) (rotKG θ) := by
  change projX (iwasawaRaw z θ) = projX (iwasawaRaw z 0 * rotKG θ)
  congr 1; unfold iwasawaRaw rotKG toG
  rw [← QuotientGroup.mk_mul]
  congr 1
  have h0 : slK 0 = 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [slK]
  rw [h0, mul_one]

private lemma integrable_norm_sq_of_memLp {u : PhaseSpaceX → ℂ} (hu : MemLp u 2 liouvilleMeasure) :
    Integrable (fun x => ‖u x‖ ^ 2) liouvilleMeasure := by
  have h1 := (hu.integrable_mul hu.star).norm
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, sq]

private lemma ae_fdMeasure_fdo :
    ∀ᵐ p : ℍ × AddCircle Real.pi ∂fdMeasure, p.1 ∈ ModularGroup.fdo := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [ae_iff]
  have hset : {p : ℍ × AddCircle Real.pi | ¬p.1 ∈ ModularGroup.fdo} =
      ModularGroup.fdoᶜ ×ˢ (Set.univ : Set (AddCircle Real.pi)) := by
    ext ⟨z, θ⟩; simp
  rw [hset]
  unfold fdMeasure baseMeasureY
  rw [Measure.prod_prod, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply ModularGroup.isOpen_fdo.measurableSet.compl,
    Set.compl_inter_self, measure_empty, mul_zero, zero_mul]

private lemma T_zpow_smul_re (z : ℍ) (n : ℤ) : (ModularGroup.T ^ n • z).re = z.re + (n : ℝ) := by
  have hcoe : ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (z : ℂ) + (n : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.coe_T_zpow]
    simp [eq_intCast, Complex.ofReal_intCast]
  rw [← UpperHalfPlane.coe_re, hcoe]; simp

private noncomputable def cosetSumX (h : ℝ → ℝ) (x : PhaseSpaceX) : ℝ :=
  Quot.lift (fun g : GroupG => ∑' c : RealPropLift.GammaInfCoset, h (RealPropLift.cosetIm c (RealPropLift.gToH g)))
    (fun g₁ g₂ ⟨γ, hγ⟩ => by
      rw [← hγ, RealPropLift.gToH_gamma_mul]
      let e := RealPropLift.cosetRightMulEquiv γ
      rw [← e.tsum_eq]
      congr 1; funext c
      change h (RealPropLift.cosetIm (RealPropLift.cosetRightMul c γ) (RealPropLift.gToH g₁)) = _
      rw [RealPropLift.cosetIm_rightMul]) x

/-! ### 2. Compact Anchor `anchor_v0_obs` and Core Cutoff `shellC1_obs` as `SmoothCompactObs K_shell` -/

/-- Open cusp region `U_cusp = projX '' {g | 8 < (gToH g).im}` in `X = Γ \ G`. -/
def U_cusp : Set PhaseSpaceX :=
  projX '' {g : GroupG | 8 < (RealPropLift.gToH g).im}

/-- Compact core `K_shell = U_cuspᶜ ⊂ X` supporting `anchor_v0` and `shellC1`. -/
def K_shell : Set PhaseSpaceX := U_cuspᶜ

lemma isOpen_U_cusp : IsOpen U_cusp :=
  RealPropLift.isOpenMap_projX _
    (isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp RealPropLift.continuous_gToH))

lemma isClosed_K_shell : IsClosed K_shell := isOpen_U_cusp.isClosed_compl

lemma isCompact_K_shell : IsCompact K_shell := by
  let B : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 8 ×ˢ Set.Icc (0 : ℝ) Real.pi
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let ι : ℝ × ℝ × ℝ → PhaseSpaceX := fun p =>
    projX (iwasawaRaw ⟨⟨p.1, max (1 / 2) p.2.1⟩, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)⟩ p.2.2)
  have hι_cont : Continuous ι := by
    have hcont_H : Continuous (fun p : ℝ × ℝ × ℝ =>
        (⟨⟨p.1, max (1 / 2) p.2.1⟩, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)⟩ : ℍ)) := by
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk (continuous_const.max (continuous_fst.comp continuous_snd)))
    have hcont_raw : Continuous (fun p : ℝ × ℝ × ℝ =>
        iwasawaRaw ⟨⟨p.1, max (1 / 2) p.2.1⟩, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)⟩ p.2.2) := by
      unfold iwasawaRaw toG
      refine continuous_quotient_mk'.comp (Continuous.mul (Continuous.mul ?_ ?_) ?_)
      · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        fin_cases i <;> fin_cases j
        · exact continuous_const
        · exact continuous_fst
        · exact continuous_const
        · exact continuous_const
      · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        fin_cases i <;> fin_cases j
        · exact Real.continuous_sqrt.comp (continuous_const.max (continuous_fst.comp continuous_snd))
        · exact continuous_const
        · exact continuous_const
        · exact (Real.continuous_sqrt.comp (continuous_const.max (continuous_fst.comp continuous_snd))).inv₀
            fun p => (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _))).ne'
      · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        fin_cases i <;> fin_cases j
        · exact Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
        · exact Real.continuous_sin.comp (continuous_snd.comp continuous_snd)
        · exact (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).neg
        · exact Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
    exact (continuous_quot_mk : Continuous projX).comp hcont_raw
  have hsub : K_shell ⊆ ι '' B := by
    intro x hx
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd (RealPropLift.gToH g)
    set z : ℍ := A • RealPropLift.gToH g
    have hz_fd : z ∈ ModularGroup.fd := hA
    have hrel_z : ∃ θ : ℝ, projX g = projX (iwasawaRaw z θ) := by
      let g' : GroupG := gammaToG (QuotientGroup.mk A) * g
      have hg'_eq : projX g = projX g' := Quot.sound ⟨QuotientGroup.mk A, rfl⟩
      have hg'_H : RealPropLift.gToH g' = z := by
        dsimp only [g']; rw [RealPropLift.gToH_gamma_mul, RealPropLift.pslSmul_mk]
      obtain ⟨B, hB_eq⟩ := QuotientGroup.mk_surjective g'
      -- Represent `B` in Iwasawa form `iwasawaRaw z θ` using `gToH g' = z`!
      let θ : ℝ := Complex.arg (((B : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) -
        ((B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I)
      -- Simply note `(slN z.re * slA z.im z.im_pos)⁻¹ * B` fixes `I`, hence is `±slK θ`!
      have hM_fix : ((slN z.re * slA z.im z.im_pos)⁻¹ * B) • UpperHalfPlane.I = UpperHalfPlane.I := by
        rw [mul_smul, inv_smul_eq_iff]
        have hB_I : B • UpperHalfPlane.I = z := by
          rw [← hg'_H, ← hB_eq]; rfl
        rw [hB_I, mul_smul, RealPropLift.slA_smul_I, RealPropLift.slN_smul]
        apply UpperHalfPlane.ext; apply Complex.ext <;> simp
      set M : SL(2, ℝ) := (slN z.re * slA z.im z.im_pos)⁻¹ * B
      have hM_coe : ((M • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := by rw [hM_fix]; rfl
      rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hM_coe
      have hden_ne : ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I +
          ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := by
        intro h0
        have hre := congr_arg Complex.re h0; have him := congr_arg Complex.im h0
        simp at hre him
        have hdet : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
            (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
          have := M.prop; rwa [Matrix.det_fin_two] at this
        rw [hre, him] at hdet; norm_num at hdet
      have hmul := (div_eq_iff hden_ne).mp (by simpa [RingHom.id_apply, Algebra.algebraMap_self] using hM_coe)
      have hre := congr_arg Complex.re hmul; have him := congr_arg Complex.im hmul
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_sub,
        Complex.add_im, Complex.mul_im] at hre him
      have hdet : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
          (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
        have := M.prop; rwa [Matrix.det_fin_two] at this
      have hre' : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by linarith
      have him' : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by linarith
      have hsq : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := by
        rw [← him', show (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 by linarith] at hdet
        linarith
      set φ : ℝ := Complex.arg (((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
        ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I)
      have hwn : ‖((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
          ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [hsq]
      have hwne : ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
          ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I ≠ 0 := by
        rw [← norm_ne_zero_iff, hwn]; exact one_ne_zero
      have hcos : Real.cos φ = (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
        rw [Complex.cos_arg hwne, hwn, div_one]; simp
      have hsin : Real.sin φ = (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
        rw [Complex.sin_arg, hwn, div_one]; simp
      have hM_eq : M = slK φ := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [slK, hcos, hsin] <;> linarith [hre, him]
      refine ⟨φ, ?_⟩
      rw [hg'_eq, ← hB_eq]
      congr 1; unfold iwasawaRaw toG; congr 1
      have : B = (slN z.re * slA z.im z.im_pos) * M := by dsimp [M]; rw [mul_inv_cancel_left]
      rw [this, hM_eq]
    obtain ⟨θ, hθ_eq⟩ := hrel_z
    set m : ℤ := ⌊θ / Real.pi⌋
    set θ' : ℝ := θ - (m : ℝ) * Real.pi
    have hθ'0 : 0 ≤ θ' := by
      have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi)); dsimp [θ']; linarith
    have hθ'pi : θ' ≤ Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi)); dsimp [θ']; linarith
    have hθ_shift : iwasawaRaw z θ = iwasawaRaw z θ' := by
      have : θ = θ' + (m : ℝ) * Real.pi := by dsimp [θ']; ring
      rw [this, iwasawaRaw_add_zmul_pi]
    have hzim_le : z.im ≤ 8 := by
      by_contra hgt; push Not at hgt
      apply hx
      refine ⟨iwasawaRaw z θ', ?_, ?_⟩
      · change 8 < (RealPropLift.gToH (iwasawaRaw z θ')).im
        rwa [RealPropLift.gToH_iwasawaRaw]
      · exact (hθ_eq.trans (congr_arg projX hθ_shift)).symm
    have hzim_ge : Real.sqrt 3 / 2 ≤ z.im := by
      have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz_fd
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [z.im_pos, Real.sqrt_nonneg 3]
    have hhalf_le : (1 : ℝ) / 2 ≤ z.im := by
      have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz_fd
      nlinarith [z.im_pos]
    refine ⟨(z.re, z.im, θ'), ⟨⟨by linarith [(abs_le.mp hz_fd.2).1], (abs_le.mp hz_fd.2).2⟩, ⟨hzim_ge, hzim_le⟩, ⟨hθ'0, hθ'pi⟩⟩, ?_⟩
    change ι (z.re, z.im, θ') = projX g
    rw [hθ_eq, hθ_shift]
    dsimp only [ι]
    congr 2
    apply UpperHalfPlane.ext; apply Complex.ext
    · rfl
    · exact max_eq_right hhalf_le
  exact (hB.image hι_cont).of_isClosed_subset isClosed_K_shell hsub

private lemma isSmoothOnX_coset_sum (h : ℝ → ℝ) (hcd : ContDiff ℝ ∞ h)
    (hsupp : ∀ y : ℝ, y ≤ 2 → h y = 0) :
    IsSmoothOnX (fun x : PhaseSpaceX => ((cosetSumX h x : ℝ) : ℂ)) := by
  classical
  intro p₀ hp₀
  have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  set R' : ℝ := |p₀.1| + 1
  set c₁' : ℝ := p₀.2.1 / 2
  set c₂' : ℝ := p₀.2.1 + 1
  have hS_fin := RealPropLift.finite_overlap_box R' c₁' c₂' (by positivity) (half_pos hp₀)
  let S_coset : Finset RealPropLift.GammaInfCoset :=
    hS_fin.toFinset.image (fun γ => RealPropLift.toGammaInfCoset γ⁻¹)
  let U₀ : Set (ℝ × ℝ × ℝ) := {p | |p.1| < R' ∧ c₁' < p.2.1 ∧ p.2.1 < c₂'}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const))
  have hp₀_pos : 0 < p₀.2.1 := hp₀
  have hp₀_U₀ : p₀ ∈ U₀ := ⟨by dsimp [R']; linarith, by dsimp [c₁']; linarith, by dsimp [c₂']; linarith⟩
  have hev : iwasawaPullback (fun x : PhaseSpaceX => ((cosetSumX h x : ℝ) : ℂ)) =ᶠ[nhds p₀]
      fun p => ∑ c ∈ S_coset,
        if hy : 0 < p.2.1 then ((h (RealPropLift.cosetIm c ⟨⟨p.1, p.2.1⟩, hy⟩) : ℝ) : ℂ) else 0 := by
    filter_upwards [hU₀_open.mem_nhds hp₀_U₀] with p hp
    have hy : 0 < p.2.1 := lt_trans (half_pos hp₀) hp.2.1
    set z : ℍ := ⟨⟨p.1, p.2.1⟩, hy⟩
    simp only [iwasawaPullback, hy, ↓reduceDIte]
    change ((∑' c : RealPropLift.GammaInfCoset, h (RealPropLift.cosetIm c (RealPropLift.gToH (iwasawaRaw z p.2.2))) : ℝ) : ℂ) = _
    rw [RealPropLift.gToH_iwasawaRaw, tsum_eq_sum (s := S_coset)]
    · rw [Complex.ofReal_sum]
    · intro c hcS
      apply hsupp
      by_contra hgt; push Not at hgt
      apply hcS
      obtain ⟨A₀, hA₀⟩ := ModularGroup.exists_smul_mem_fd z
      let γ₀ : LatticeGamma := QuotientGroup.mk A₀
      set w : ℍ := RealPropLift.pslSmul γ₀ z
      have hw : w ∈ ModularGroup.fd := by simpa [w, γ₀, RealPropLift.pslSmul_mk] using hA₀
      have hγ₀_inv : RealPropLift.pslSmul γ₀⁻¹ w = z := by
        rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
      have hγ₀_mem : γ₀⁻¹ ∈ hS_fin.toFinset :=
        hS_fin.mem_toFinset.mpr ⟨w, hw, by rw [hγ₀_inv]; exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩⟩
      have hc_eq : RealPropLift.cosetRightMul c γ₀⁻¹ = RealPropLift.toGammaInfCoset 1 := by
        by_contra hne
        have hlt := RealPropLift.cosetIm_lt_two_of_ne_one hne hw
        rw [RealPropLift.cosetIm_rightMul, hγ₀_inv] at hlt
        linarith
      have hc_is : c = RealPropLift.toGammaInfCoset γ₀ := by
        have h1 := congr_arg (fun d => RealPropLift.cosetRightMul d γ₀) hc_eq
        have hL : RealPropLift.cosetRightMul (RealPropLift.cosetRightMul c γ₀⁻¹) γ₀ = c :=
          (RealPropLift.cosetRightMulEquiv γ₀).apply_symm_apply c
        have hR : RealPropLift.cosetRightMul (RealPropLift.toGammaInfCoset 1) γ₀ =
            RealPropLift.toGammaInfCoset γ₀ := by
          change RealPropLift.toGammaInfCoset (1 * γ₀) = _; rw [one_mul]
        rw [hL, hR] at h1; exact h1
      rw [hc_is]
      exact Finset.mem_image.mpr ⟨γ₀⁻¹, hγ₀_mem, congr_arg RealPropLift.toGammaInfCoset (inv_inv γ₀)⟩
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  refine ContDiffAt.sum fun c _ => ?_
  obtain ⟨γ, rfl⟩ := Quot.exists_rep c
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
  set c₀ := ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
  set d₀ := ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
  have hden_pos : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → 0 < (c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2 := by
    intro p hp
    have hdet : ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * d₀ -
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * c₀ = 1 := by
      dsimp only [c₀, d₀]
      have := A.prop; rw [Matrix.det_fin_two] at this; exact_mod_cast this
    by_contra hle
    have h0 : (c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hcy : c₀ * p.2.1 = 0 := by nlinarith
    have hc0 : c₀ = 0 := (mul_eq_zero.mp hcy).resolve_right hp.ne'
    have hd0 : d₀ = 0 := by rw [hc0, zero_mul, zero_add] at h0; nlinarith
    rw [hc0, hd0] at hdet; norm_num at hdet
  have hev_c : (fun p : ℝ × ℝ × ℝ =>
      if hy : 0 < p.2.1 then ((h (RealPropLift.cosetIm (RealPropLift.toGammaInfCoset (QuotientGroup.mk A))
        ⟨⟨p.1, p.2.1⟩, hy⟩) : ℝ) : ℂ) else 0) =ᶠ[nhds p₀]
      fun p : ℝ × ℝ × ℝ => Complex.ofRealCLM (h (p.2.1 / ((c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2))) := by
    filter_upwards [hopen.mem_nhds hp₀] with p hp
    simp only [hp, ↓reduceDIte, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_mk,
      Complex.ofRealCLM_apply]
    congr 2
    rw [ModularGroup.im_smul_eq_div_normSq]
    congr 1
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [c₀, d₀]; ring
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_c
  have hden_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => (c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2) p₀ :=
    ((((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2).add
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).pow 2)).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p₀
    (hcd.contDiffAt.comp p₀ ((contDiff_fst.comp contDiff_snd).contDiffAt.div hden_cd (hden_pos p₀ hp₀).ne'))

lemma derivs_bdd_of_support_K_shell (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (hsupp : ∀ x ∈ U_cusp, f x = 0) :
    ∀ w : List ChevalleyDir, BddAbove (Set.range fun x : PhaseSpaceX => ‖iterDerivLeft w f x‖) := by
  have hsupp_iter : ∀ (w : List ChevalleyDir), IsSmoothOnX (iterDerivLeft w f) ∧
      ∀ x ∈ U_cusp, iterDerivLeft w f x = 0 := by
    intro w
    induction w with
    | nil => exact ⟨hf, hsupp⟩
    | cons Z rest ih =>
      refine ⟨RealSpectralBridge.isSmoothOnX_derivLeft Z _ ih.1, fun x hx => ?_⟩
      change deriv (fun s : ℝ => iterDerivLeft rest f (rightMulX x (expDirG Z s))) 0 = 0
      have hcont_r : Continuous (fun s : ℝ => rightMulX x (expDirG Z s)) := by
        obtain ⟨g, rfl⟩ := Quot.exists_rep x
        change Continuous (fun s : ℝ => projX (g * expDirG Z s))
        refine (continuous_quot_mk : Continuous projX).comp (continuous_const.mul ?_)
        cases Z
        · refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _)
          fin_cases i <;> fin_cases j <;> simp [slN] <;> fun_prop
        · refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _)
          fin_cases i <;> fin_cases j <;> simp [slExpEMinus] <;> fun_prop
        · refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _)
          fin_cases i <;> fin_cases j <;> simp [slExpH] <;> fun_prop
      have h0 : rightMulX x (expDirG Z 0) = x := by
        obtain ⟨g, rfl⟩ := Quot.exists_rep x
        change projX (g * expDirG Z 0) = projX g
        have h1 : expDirG Z 0 = 1 := by
          cases Z
          · change toG (slN 0) = toG 1; congr 1; apply Subtype.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [slN]
          · change toG (slExpEMinus 0) = toG 1; congr 1; apply Subtype.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [slExpEMinus]
          · change toG (slExpH 0) = toG 1; congr 1; apply Subtype.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [slExpH]
        rw [h1, mul_one]
      have hev : (fun s : ℝ => iterDerivLeft rest f (rightMulX x (expDirG Z s))) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
        have hnh : (fun s : ℝ => rightMulX x (expDirG Z s)) ⁻¹' U_cusp ∈ nhds (0 : ℝ) :=
          (isOpen_U_cusp.preimage hcont_r).mem_nhds (by simpa [h0] using hx)
        filter_upwards [hnh] with s hs
        exact ih.2 _ hs
      rw [hev.deriv_eq, deriv_const]
  intro w
  have hcont : Continuous (iterDerivLeft w f) := RealSpectralBridge.isSmoothOnX_continuous _ (hsupp_iter w).1
  obtain ⟨B, hB⟩ := isCompact_K_shell.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 B, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ K_shell
  · exact (hB x hx).trans (le_max_right _ _)
  · have hxU : x ∈ U_cusp := by rwa [K_shell, Set.mem_compl_iff, not_not] at hx
    dsimp only
    rw [(hsupp_iter w).2 x hxU, norm_zero]
    exact le_max_left _ _

private lemma continuous_projX_iwasawaG :
    Continuous (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) := by
  have hq : Topology.IsQuotientMap (fun p : ℍ × ℝ => (p.1, (p.2 : AddCircle Real.pi))) :=
    IsOpenMap.isQuotientMap (IsOpenMap.prodMap IsOpenMap.id QuotientAddGroup.isOpenMap_coe)
      (continuous_fst.prodMk ((continuous_quotient_mk').comp continuous_snd))
      (Function.Surjective.prodMap Function.surjective_id Quotient.mk''_surjective)
  have hraw : Continuous (fun p : ℍ × ℝ => iwasawaRaw p.1 p.2) := by
    unfold iwasawaRaw toG
    refine continuous_quotient_mk'.comp (Continuous.mul (Continuous.mul ?_ ?_) ?_)
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j <;>
        [exact continuous_const; exact UpperHalfPlane.continuous_re.comp continuous_fst;
         exact continuous_const; exact continuous_const]
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j <;>
        [exact Real.continuous_sqrt.comp (UpperHalfPlane.continuous_im.comp continuous_fst);
         exact continuous_const; exact continuous_const;
         exact (Real.continuous_sqrt.comp (UpperHalfPlane.continuous_im.comp continuous_fst)).inv₀
           fun p => (Real.sqrt_pos.mpr p.1.im_pos).ne']
    · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      fin_cases i <;> fin_cases j <;>
        [exact Real.continuous_cos.comp continuous_snd; exact Real.continuous_sin.comp continuous_snd;
         exact (Real.continuous_sin.comp continuous_snd).neg; exact Real.continuous_cos.comp continuous_snd]
  exact (continuous_quot_mk : Continuous projX).comp (hq.continuous_iff.mpr hraw)

private lemma coset_val_zero_on_U_cusp (h : ℝ → ℝ) (hsupp_lo : ∀ y ≤ 2, h y = 0)
    (hsupp_hi : ∀ y, 8 ≤ y → h y = 0) :
    ∀ x ∈ U_cusp, cosetSumX h x = 0 := by
  rintro _ ⟨g, hg, rfl⟩
  change (∑' c : RealPropLift.GammaInfCoset, h (RealPropLift.cosetIm c (RealPropLift.gToH g))) = 0
  obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd (RealPropLift.gToH g)
  let γ : LatticeGamma := QuotientGroup.mk A
  set w : ℍ := RealPropLift.pslSmul γ (RealPropLift.gToH g)
  have hw : w ∈ ModularGroup.fd := by simpa [w, γ, RealPropLift.pslSmul_mk] using hA
  let e := RealPropLift.cosetRightMulEquiv γ
  rw [← e.tsum_eq]
  have hzero : ∀ c : RealPropLift.GammaInfCoset, h (RealPropLift.cosetIm (e c) (RealPropLift.gToH g)) = 0 := by
    intro c
    change h (RealPropLift.cosetIm (RealPropLift.cosetRightMul c γ) (RealPropLift.gToH g)) = 0
    rw [RealPropLift.cosetIm_rightMul]
    by_cases hc : c = RealPropLift.toGammaInfCoset 1
    · rw [hc, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_one]
      apply hsupp_hi
      have hgt : 8 < RealPropLift.cosetIm (RealPropLift.toGammaInfCoset γ⁻¹) w := by
        rw [RealPropLift.cosetIm_mk]
        have : RealPropLift.pslSmul γ⁻¹ w = RealPropLift.gToH g := by
          dsimp only [w]; rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
        rw [this]; exact hg
      have hγ_one : RealPropLift.toGammaInfCoset γ⁻¹ = RealPropLift.toGammaInfCoset 1 := by
        by_contra hne
        have hlt := RealPropLift.cosetIm_lt_two_of_ne_one hne hw
        linarith
      rw [hγ_one, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_one] at hgt
      exact hgt.le
    · exact hsupp_lo _ (RealPropLift.cosetIm_lt_two_of_ne_one hc hw).le
  simp [hzero]

private lemma shellV_eq_cosetSumX (j : ℕ) (x : PhaseSpaceX) :
    RealPropLift.shellV j x = cosetSumX (fun y => RealPropLift.shellChi1 (y / (2 : ℝ) ^ j)) x :=
  Quot.inductionOn x fun _ => rfl

private lemma anchor_v0_eq_cosetSumX (x : PhaseSpaceX) :
    RealPropLift.anchor_v0 x = cosetSumX RealPropLift.shellChi1 x := by
  unfold RealPropLift.anchor_v0
  rw [shellV_eq_cosetSumX]
  refine Quot.inductionOn x fun g => ?_
  change (∑' c : RealPropLift.GammaInfCoset, RealPropLift.shellChi1 (RealPropLift.cosetIm c (RealPropLift.gToH g) / (2 : ℝ) ^ 0)) =
    ∑' c : RealPropLift.GammaInfCoset, RealPropLift.shellChi1 (RealPropLift.cosetIm c (RealPropLift.gToH g))
  simp

private lemma shellC1_eq_sub_cosetSumX (x : PhaseSpaceX) :
    RealPropLift.shellC1 x = 1 - cosetSumX (fun y => 1 - RealPropLift.shellChi y) x :=
  Quot.inductionOn x fun _ => rfl

/-- Smooth compactly supported anchor observable `v₀ ∈ SmoothCompactObs K_shell`. -/
noncomputable def anchor_v0_obs : SmoothCompactObs K_shell where
  toFun := fun x => ((RealPropLift.anchor_v0 x : ℝ) : ℂ)
  smooth := by
    have hsm := isSmoothOnX_coset_sum RealPropLift.shellChi1 RealPropLift.shellChi1_contDiff
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_le hy)
    exact hsm.congr fun p _ => by
      unfold iwasawaPullback
      split_ifs <;> simp [anchor_v0_eq_cosetSumX]
  continuous_toFun := RealSpectralBridge.isSmoothOnX_continuous _ (by
    have hsm := isSmoothOnX_coset_sum RealPropLift.shellChi1 RealPropLift.shellChi1_contDiff
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_le hy)
    exact hsm.congr fun p _ => by
      unfold iwasawaPullback
      split_ifs <;> simp [anchor_v0_eq_cosetSumX])
  support_subset := by
    refine closure_minimal (fun x hx => ?_) isClosed_K_shell
    by_contra hnot
    have hxU : x ∈ U_cusp := by rwa [K_shell, Set.mem_compl_iff, not_not] at hnot
    have h0 := coset_val_zero_on_U_cusp RealPropLift.shellChi1
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_le hy)
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_ge hy) x hxU
    have heq : RealPropLift.anchor_v0 x = 0 := by rw [anchor_v0_eq_cosetSumX]; exact h0
    exact hx (by simp [heq])
  derivs_bdd := derivs_bdd_of_support_K_shell _ (by
    have hsm := isSmoothOnX_coset_sum RealPropLift.shellChi1 RealPropLift.shellChi1_contDiff
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_le hy)
    exact hsm.congr fun p _ => by
      unfold iwasawaPullback
      split_ifs <;> simp [anchor_v0_eq_cosetSumX]) fun x hx => by
    have h0 := coset_val_zero_on_U_cusp RealPropLift.shellChi1
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_le hy)
      (fun y hy => RealPropLift.shellChi1_eq_zero_of_ge hy) x hx
    have heq : RealPropLift.anchor_v0 x = 0 := by rw [anchor_v0_eq_cosetSumX]; exact h0
    simp [heq]

/-- Smooth compactly supported core cutoff observable `C₁ ∈ SmoothCompactObs K_shell`. -/
noncomputable def shellC1_obs : SmoothCompactObs K_shell where
  toFun := fun x => ((RealPropLift.shellC1 x : ℝ) : ℂ)
  smooth := by
    have hsm := isSmoothOnX_coset_sum (fun y => 1 - RealPropLift.shellChi y)
      (contDiff_const.sub RealPropLift.shellChi_contDiff)
      (fun y hy => by rw [RealPropLift.shellChi_eq_one hy, sub_self])
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (1 : ℂ) -
        iwasawaPullback (fun x : PhaseSpaceX => ((cosetSumX (fun y => 1 - RealPropLift.shellChi y) x : ℝ) : ℂ)) p)
        {p : ℝ × ℝ × ℝ | 0 < p.2.1} := contDiffOn_const.sub hsm
    exact h1.congr fun p hp => by
      have hpos : 0 < p.2.1 := hp
      simp only [iwasawaPullback, hpos, ↓reduceDIte, shellC1_eq_sub_cosetSumX]
      push_cast; rfl
  continuous_toFun := RealSpectralBridge.isSmoothOnX_continuous _ (by
    have hsm := isSmoothOnX_coset_sum (fun y => 1 - RealPropLift.shellChi y)
      (contDiff_const.sub RealPropLift.shellChi_contDiff)
      (fun y hy => by rw [RealPropLift.shellChi_eq_one hy, sub_self])
    exact (contDiffOn_const.sub hsm).congr fun p hp => by
      have hpos : 0 < p.2.1 := hp
      simp only [iwasawaPullback, hpos, ↓reduceDIte, shellC1_eq_sub_cosetSumX]
      push_cast; rfl)
  support_subset := by
    refine closure_minimal (fun x hx => ?_) isClosed_K_shell
    by_contra hnot
    have hxU : x ∈ U_cusp := by rwa [K_shell, Set.mem_compl_iff, not_not] at hnot
    obtain ⟨g, hg, rfl⟩ := hxU
    have h0 : RealPropLift.shellC1 (projX g) = 0 := by
      obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd (RealPropLift.gToH g)
      let γ : LatticeGamma := QuotientGroup.mk A
      set w : ℍ := RealPropLift.pslSmul γ (RealPropLift.gToH g)
      have hw : w ∈ ModularGroup.fd := by simpa [w, γ, RealPropLift.pslSmul_mk] using hA
      have hgt : 8 < w.im := by
        have hgt' : 8 < RealPropLift.cosetIm (RealPropLift.toGammaInfCoset γ⁻¹) w := by
          rw [RealPropLift.cosetIm_mk]
          have : RealPropLift.pslSmul γ⁻¹ w = RealPropLift.gToH g := by
            dsimp only [w]; rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
          rw [this]; exact hg
        have hγ_one : RealPropLift.toGammaInfCoset γ⁻¹ = RealPropLift.toGammaInfCoset 1 := by
          by_contra hne; linarith [RealPropLift.cosetIm_lt_two_of_ne_one hne hw]
        rwa [hγ_one, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_one] at hgt'
      have hC1_eq : RealPropLift.shellC1 (projX g) = RealPropLift.shellChi w.im := by
        change 1 - (∑' c : RealPropLift.GammaInfCoset, (1 - RealPropLift.shellChi (RealPropLift.cosetIm c (RealPropLift.gToH g)))) = _
        let e := RealPropLift.cosetRightMulEquiv γ
        rw [← e.tsum_eq]
        rw [tsum_eq_single (RealPropLift.toGammaInfCoset 1)]
        · change 1 - (1 - RealPropLift.shellChi (RealPropLift.cosetIm (RealPropLift.cosetRightMul (RealPropLift.toGammaInfCoset 1) γ) (RealPropLift.gToH g))) = _
          rw [RealPropLift.cosetIm_rightMul, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_one]; ring
        · intro c hc
          change 1 - RealPropLift.shellChi (RealPropLift.cosetIm (RealPropLift.cosetRightMul c γ) (RealPropLift.gToH g)) = 0
          rw [RealPropLift.cosetIm_rightMul, RealPropLift.shellChi_eq_one (RealPropLift.cosetIm_lt_two_of_ne_one hc hw).le, sub_self]
      rw [hC1_eq, RealPropLift.shellChi_eq_zero (by linarith)]
    exact hx (by simp [h0])
  derivs_bdd := derivs_bdd_of_support_K_shell _ (by
    have hsm := isSmoothOnX_coset_sum (fun y => 1 - RealPropLift.shellChi y)
      (contDiff_const.sub RealPropLift.shellChi_contDiff)
      (fun y hy => by rw [RealPropLift.shellChi_eq_one hy, sub_self])
    exact (contDiffOn_const.sub hsm).congr fun p hp => by
      have hpos : 0 < p.2.1 := hp
      simp only [iwasawaPullback, hpos, ↓reduceDIte, shellC1_eq_sub_cosetSumX]
      push_cast; rfl) fun x hx => by
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd (RealPropLift.gToH g)
    let γ : LatticeGamma := QuotientGroup.mk A
    set w : ℍ := RealPropLift.pslSmul γ (RealPropLift.gToH g)
    have hw : w ∈ ModularGroup.fd := by simpa [w, γ, RealPropLift.pslSmul_mk] using hA
    have hgt : 8 < w.im := by
      have hgt' : 8 < RealPropLift.cosetIm (RealPropLift.toGammaInfCoset γ⁻¹) w := by
        rw [RealPropLift.cosetIm_mk]
        have : RealPropLift.pslSmul γ⁻¹ w = RealPropLift.gToH g := by
          dsimp only [w]; rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
        rw [this]; exact hg
      have hγ_one : RealPropLift.toGammaInfCoset γ⁻¹ = RealPropLift.toGammaInfCoset 1 := by
        by_contra hne; linarith [RealPropLift.cosetIm_lt_two_of_ne_one hne hw]
      rwa [hγ_one, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_one] at hgt'
    have hC1_eq : RealPropLift.shellC1 (projX g) = RealPropLift.shellChi w.im := by
      change 1 - (∑' c : RealPropLift.GammaInfCoset, (1 - RealPropLift.shellChi (RealPropLift.cosetIm c (RealPropLift.gToH g)))) = _
      let e := RealPropLift.cosetRightMulEquiv γ
      rw [← e.tsum_eq, tsum_eq_single (RealPropLift.toGammaInfCoset 1)]
      · change 1 - (1 - RealPropLift.shellChi (RealPropLift.cosetIm (RealPropLift.cosetRightMul (RealPropLift.toGammaInfCoset 1) γ) (RealPropLift.gToH g))) = _
        rw [RealPropLift.cosetIm_rightMul, RealPropLift.cosetIm_mk, RealPropLift.pslSmul_one]; ring
      · intro c hc
        change 1 - RealPropLift.shellChi (RealPropLift.cosetIm (RealPropLift.cosetRightMul c γ) (RealPropLift.gToH g)) = 0
        rw [RealPropLift.cosetIm_rightMul, RealPropLift.shellChi_eq_one (RealPropLift.cosetIm_lt_two_of_ne_one hc hw).le, sub_self]
    simp [hC1_eq, RealPropLift.shellChi_eq_zero (y := w.im) (by linarith)]

lemma anchor_v0_mF_im_zero : (mF anchor_v0_obs).im = 0 :=
  RealPhaseSpace.mF_im_eq_zero anchor_v0_obs fun _ => rfl

lemma shellC1_mF_im_zero : (mF shellC1_obs).im = 0 :=
  RealPhaseSpace.mF_im_eq_zero shellC1_obs fun _ => rfl

lemma anchor_v0_hasWeight_zero : HasWeight 0 anchor_v0_obs.toFun := by
  intro x θ
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  obtain ⟨g, rfl⟩ := Quot.exists_rep x
  change ((RealPropLift.anchor_v0 (projX (g * rotKG θ)) : ℝ) : ℂ) = _
  congr 1
  unfold RealPropLift.anchor_v0 RealPropLift.shellV
  change (∑' c : RealPropLift.GammaInfCoset,
    RealPropLift.shellChi1 (RealPropLift.cosetIm c (RealPropLift.gToH (g * rotKG θ)) / (2 : ℝ) ^ 0)) = _
  have hH : RealPropLift.gToH (g * rotKG θ) = RealPropLift.gToH g := by
    rw [RealPropLift.gToH_mul]
    have hK : RealPropLift.gToH (rotKG θ) = UpperHalfPlane.I := RealPropLift.slK_smul_I θ
    rw [hK]; rfl
  rw [hH]

lemma shellC1_hasWeight_zero : HasWeight 0 shellC1_obs.toFun := by
  intro x θ
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  obtain ⟨g, rfl⟩ := Quot.exists_rep x
  change ((RealPropLift.shellC1 (projX (g * rotKG θ)) : ℝ) : ℂ) = _
  congr 1
  unfold RealPropLift.shellC1
  change 1 - (∑' c : RealPropLift.GammaInfCoset,
    (1 - RealPropLift.shellChi (RealPropLift.cosetIm c (RealPropLift.gToH (g * rotKG θ))))) = _
  have hH : RealPropLift.gToH (g * rotKG θ) = RealPropLift.gToH g := by
    rw [RealPropLift.gToH_mul]
    have hK : RealPropLift.gToH (rotKG θ) = UpperHalfPlane.I := RealPropLift.slK_smul_I θ
    rw [hK]; rfl
  rw [hH]

/-- Strictly positive Liouville integral `0 < (mF anchor_v0_obs).re`. -/
theorem anchor_v0_mF_pos : 0 < (mF anchor_v0_obs).re := by
  rw [RealPhaseSpace.mF_re_eq_integral]
  -- Evaluate via `fdMeasure` on `ModularGroup.fdo`!
  have hcont_iw : Continuous (fun p : ℍ × AddCircle Real.pi => projX (iwasawaG p.1 p.2)) := by
    have hq : Topology.IsQuotientMap (fun p : ℍ × ℝ => (p.1, (p.2 : AddCircle Real.pi))) :=
      IsOpenMap.isQuotientMap (IsOpenMap.prodMap IsOpenMap.id QuotientAddGroup.isOpenMap_coe)
        (continuous_fst.prodMk ((continuous_quotient_mk').comp continuous_snd))
        (Function.Surjective.prodMap Function.surjective_id Quotient.mk''_surjective)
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
    exact (continuous_quot_mk : Continuous projX).comp (hq.continuous_iff.mpr hraw)
  have hmap : ∫ x, (anchor_v0_obs.toFun x).re ∂liouvilleMeasure =
      ∫ p : ℍ × AddCircle Real.pi, RealPropLift.anchor_v0 (projX (iwasawaG p.1 p.2)) ∂fdMeasure := by
    unfold liouvilleMeasure
    exact integral_map hcont_iw.measurable.aemeasurable
      (Complex.continuous_re.comp anchor_v0_obs.continuous_toFun).aestronglyMeasurable
  rw [hmap]
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hint : Integrable (fun p : ℍ × AddCircle Real.pi => RealPropLift.anchor_v0 (projX (iwasawaG p.1 p.2))) fdMeasure := by
    have hcont_f : Continuous (fun p : ℍ × AddCircle Real.pi => RealPropLift.anchor_v0 (projX (iwasawaG p.1 p.2))) :=
      (Complex.continuous_re.comp anchor_v0_obs.continuous_toFun).comp hcont_iw
    exact Integrable.of_bound hcont_f.aestronglyMeasurable (normC K_shell 0 anchor_v0_obs)
      (Filter.Eventually.of_forall fun p => by
        have h1 := RealSpectralBridge.norm_toFun_le_normC_zero anchor_v0_obs (projX (iwasawaG p.1 p.2))
        simpa [anchor_v0_obs] using h1)
  unfold fdMeasure baseMeasureY at hint ⊢
  rw [MeasureTheory.integral_prod _ hint, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / Real.pi), smul_eq_mul]
  refine mul_pos (by positivity) ?_
  have hinner : ∀ z ∈ ModularGroup.fdo,
      (∫ θ : AddCircle Real.pi, RealPropLift.anchor_v0 (projX (iwasawaG z θ)) ∂AddCircle.haarAddCircle) =
        RealPropLift.shellChi1 z.im := fun z hz => by
    have heq : (fun θ : AddCircle Real.pi => RealPropLift.anchor_v0 (projX (iwasawaG z θ))) =
        fun _ => RealPropLift.shellChi1 z.im := funext fun θ =>
      Quotient.inductionOn' θ fun t => by
        have h1 := RealPropLift.shellV_eq_on_fd 0 (ModularGroup.fdo_subset_fd hz) t
        change RealPropLift.shellV 0 (projX (iwasawaRaw z t)) = RealPropLift.shellChi1 z.im
        simpa using h1
    rw [heq, integral_const]; simp
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet hinner]
  have hmem : {y : ℝ | (1 / 2 : ℝ) < RealPropLift.shellChi1 y} ∈ nhds (4 : ℝ) :=
    (isOpen_lt continuous_const RealPropLift.shellChi1_contDiff.continuous).mem_nhds
      (show (1 / 2 : ℝ) < RealPropLift.shellChi1 4 by rw [RealPropLift.shellChi1_four]; norm_num)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hmem
  set ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  let B : Set ℍ := {z : ℍ | |z.re| ≤ 1 / 4 ∧ 4 - ε ≤ z.im ∧ z.im ≤ 4 + ε}
  have hB_sub : B ⊆ ModularGroup.fdo := by
    intro z ⟨hx, hy1, _⟩
    have hy_gt : 3 < z.im := by have : ε ≤ 1 / 2 := min_le_right _ _; linarith
    refine ⟨?_, by linarith⟩
    rw [Complex.normSq_apply]; change 1 < z.re * z.re + z.im * z.im
    nlinarith [sq_nonneg z.re]
  have hB_meas : MeasurableSet B :=
    ((isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).measurableSet).inter
      ((isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet.inter
        (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet)
  have hchi_int : IntegrableOn RealPropLift.shellChi1 (UpperHalfPlane.im '' ModularGroup.fdo) volume ∨ True := Or.inr trivial
  have hint_fdo : IntegrableOn (fun z : ℍ => RealPropLift.shellChi1 z.im) ModularGroup.fdo volume := by
    have hfin_fdo : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := RealPhaseSpace.volume_fdo_lt_top
    haveI : IsFiniteMeasure ((volume : Measure ℍ).restrict ModularGroup.fdo) := ⟨by simpa using hfin_fdo⟩
    refine Integrable.of_bound
      (RealPropLift.shellChi1_contDiff.continuous.comp UpperHalfPlane.continuous_im).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (RealPropLift.shellChi1_nonneg z.im_pos.le)]
        exact RealPropLift.shellChi1_le_one _)
  have hmono : ∫ z in B, RealPropLift.shellChi1 z.im ∂volume ≤
      ∫ z in ModularGroup.fdo, RealPropLift.shellChi1 z.im ∂volume :=
    setIntegral_mono_set hint_fdo
      (Filter.Eventually.of_forall fun z => RealPropLift.shellChi1_nonneg z.im_pos.le)
      hB_sub.eventuallySubset
  have hB_ge : (1 / 2 : ℝ) * (volume B).toReal ≤ ∫ z in B, RealPropLift.shellChi1 z.im ∂volume := by
    have h1 : ∫ z in B, (1 / 2 : ℝ) ∂volume ≤ ∫ z in B, RealPropLift.shellChi1 z.im ∂volume := by
      refine setIntegral_mono_on ?_ (hint_fdo.mono_set hB_sub) hB_meas fun z hz => ?_
      · have hfinB : (volume : Measure ℍ) B < ⊤ := lt_of_le_of_lt (measure_mono hB_sub) RealPhaseSpace.volume_fdo_lt_top
        exact integrableOn_const hfinB.ne
      · have hdist : dist z.im 4 < δ := by
          rw [Real.dist_eq, abs_lt]
          have : ε ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hz.2.1, hz.2.2]
        exact (hδ_ball hdist).le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hvolB_pos : 0 < (volume B).toReal := by
    have hfinB : (volume : Measure ℍ) B < ⊤ := lt_of_le_of_lt (measure_mono hB_sub) RealPhaseSpace.volume_fdo_lt_top
    refine ENNReal.toReal_pos ?_ hfinB.ne
    -- Compute `volume B > 0` via `UpperHalfPlane.volume_eq_lintegral`!
    rw [UpperHalfPlane.volume_eq_lintegral]
    have hsub_R : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (4 - ε) (4 + ε)) ⊆
        ((↑) : ℍ → ℂ) '' B := by
      intro c hc
      simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Icc] at hc
      have hc_im : 0 < c.im := by have : ε ≤ 1 / 2 := min_le_right _ _; linarith [hc.2.1]
      have hc_re : |({ coe := c, coe_im_pos := hc_im } : ℍ).re| ≤ 1 / 4 :=
        abs_le.mpr ⟨by change -(1 / 4 : ℝ) ≤ c.re; linarith [hc.1.1], hc.1.2⟩
      exact ⟨⟨c, hc_im⟩, ⟨hc_re, hc.2.1, hc.2.2⟩, rfl⟩
    have hmeas_R : MeasurableSet (Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (4 - ε) (4 + ε)) :=
      measurableSet_Icc.prod measurableSet_Icc
    have hpos_int : (0 : ENNReal) < ∫⁻ z in Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (4 - ε) (4 + ε)), ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) := by
      have hge : ∀ z ∈ Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (4 - ε) (4 + ε)),
          ENNReal.ofReal (1 / 25) ≤ (↑((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) := by
        intro z hz
        simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Icc] at hz
        have hz_pos : 0 < z.im := by have : ε ≤ 1 / 2 := min_le_right _ _; linarith [hz.2.1]
        have hz_le5 : z.im ≤ 5 := by have : ε ≤ 1 / 2 := min_le_right _ _; linarith [hz.2.2]
        rw [← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, coe_nnnorm, Real.norm_eq_abs,
          abs_of_pos hz_pos]
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have h1 := setLIntegral_mono' (μ := (volume : Measure ℂ)) (Complex.measurableEquivRealProd.measurable hmeas_R) hge
      rw [setLIntegral_const] at h1
      have hvolR : volume (Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (4 - ε) (4 + ε))) =
          ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (2 * ε) := by
        rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas_R.nullMeasurableSet,
          Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> ring
      rw [hvolR] at h1
      refine lt_of_lt_of_le ?_ h1
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 25)).ne'
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne'
          (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 2 * ε)).ne').ne'
    exact (lt_of_lt_of_le hpos_int (lintegral_mono_set hsub_R)).ne'
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hvolB_pos]

/-! ### 3. Cusp Cutoff Measure & Cusp Escape Bounds (Maass & Holomorphic) -/

private lemma continuous_cuspCutoff (n₀ : ℕ) : Continuous (RealPropLift.cuspCutoff n₀) := by
  have hcd_cd : IsSmoothOnX (fun x => ((RealPropLift.shellCD n₀ x : ℝ) : ℂ)) := by
    unfold RealPropLift.shellCD
    have h1 : IsSmoothOnX shellC1_obs.toFun := shellC1_obs.smooth
    have h2 : ∀ j : ℕ, IsSmoothOnX (fun x => ((RealPropLift.shellV j x : ℝ) : ℂ)) := fun j => by
      have hsm := isSmoothOnX_coset_sum (fun y => RealPropLift.shellChi1 (y / (2 : ℝ) ^ j))
        (RealPropLift.shellChi1_contDiff.comp (contDiff_id.div_const _))
        (fun y hy => RealPropLift.shellChi1_eq_zero_of_le (by
          rw [div_le_iff₀ (by positivity)]; have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith))
      exact hsm.congr fun p _ => by unfold iwasawaPullback; split_ifs <;> simp [shellV_eq_cosetSumX]
    have hsum : IsSmoothOnX (fun x => ∑ j ∈ Finset.range n₀, ((RealPropLift.shellV j x : ℝ) : ℂ)) := by
      unfold IsSmoothOnX
      have heq : iwasawaPullback (fun x => ∑ j ∈ Finset.range n₀, ((RealPropLift.shellV j x : ℝ) : ℂ)) =
          fun p => ∑ j ∈ Finset.range n₀, iwasawaPullback (fun x => ((RealPropLift.shellV j x : ℝ) : ℂ)) p := by
        funext p; unfold iwasawaPullback; split_ifs <;> simp
      rw [heq]; exact ContDiffOn.sum fun j _ => h2 j
    unfold IsSmoothOnX at h1 hsum ⊢
    have heq : iwasawaPullback (fun x => ((RealPropLift.shellC1 x + ∑ j ∈ Finset.range n₀, RealPropLift.shellV j x : ℝ) : ℂ)) =
        fun p => iwasawaPullback shellC1_obs.toFun p +
          iwasawaPullback (fun x => ∑ j ∈ Finset.range n₀, ((RealPropLift.shellV j x : ℝ) : ℂ)) p := by
      funext p; unfold iwasawaPullback shellC1_obs; split_ifs <;> simp
    rw [heq]; exact h1.add hsum
  have hcd_cusp : IsSmoothOnX (fun x => ((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ)) := by
    unfold IsSmoothOnX at hcd_cd ⊢
    unfold RealPropLift.cuspCutoff
    have heq : iwasawaPullback (fun x => ((1 - RealPropLift.shellCD n₀ x : ℝ) : ℂ)) =
        fun p => (if 0 < p.2.1 then (1 : ℂ) else 0) - iwasawaPullback (fun x => ((RealPropLift.shellCD n₀ x : ℝ) : ℂ)) p := by
      funext p; unfold iwasawaPullback; split_ifs <;> simp
    rw [heq]
    exact ((contDiffOn_const (c := (1 : ℂ))).congr fun p hp => by have hpos : 0 < p.2.1 := hp; simp [hpos]).sub hcd_cd
  exact Complex.continuous_re.comp (RealSpectralBridge.isSmoothOnX_continuous _ hcd_cusp)

private lemma setLIntegral_cusp_fdo_eq (D : ℝ) (hD : 1 ≤ D) (g : ℝ × ℝ → ℝ)
    (hg_nn : ∀ p, 0 ≤ g p) (hg_cont : ContinuousOn g (Set.univ ×ˢ Set.Ioi (2 * D)))
    (hg_per : ∀ x y, 2 * D < y → g (x + 1, y) = g (x, y)) :
    (∫⁻ z in {z : ℍ | z ∈ ModularGroup.fdo ∧ 2 * D < z.im}, ENNReal.ofReal (g (z.re, z.im)) ∂volume) =
      ∫⁻ y in Set.Ioi (2 * D), ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, g (x, y)) := by
  let S_H : Set ℍ := {z : ℍ | z ∈ ModularGroup.fdo ∧ 2 * D < z.im}
  let S_R : Set (ℝ × ℝ) := Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (2 * D)
  have hS_H_meas : MeasurableSet S_H :=
    (ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const UpperHalfPlane.continuous_im)).measurableSet
  have hS_R_open : IsOpen S_R := isOpen_Ioo.prod isOpen_Ioi
  have hS_img : Complex.measurableEquivRealProd '' (((↑) : ℍ → ℂ) '' S_H) = S_R := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, S_H, S_R, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioi,
      Complex.measurableEquivRealProd_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨c, ⟨z, ⟨⟨_, hre⟩, hy⟩, rfl⟩, rfl, rfl⟩
      have hre' := abs_lt.mp (by simpa [one_div] using hre)
      exact ⟨⟨by rw [UpperHalfPlane.coe_re]; linarith [hre'.1], by rw [UpperHalfPlane.coe_re]; linarith [hre'.2]⟩, hy⟩
    · rintro ⟨⟨hx1, hx2⟩, hy⟩
      have hy_pos : 0 < y := by linarith
      let z : ℍ := ⟨⟨x, y⟩, hy_pos⟩
      refine ⟨(z : ℂ), ⟨z, ⟨⟨?_, ?_⟩, hy⟩, rfl⟩, rfl, rfl⟩
      · rw [Complex.normSq_apply]; change 1 < x * x + y * y; nlinarith
      · change |x| < 1 / 2; exact abs_lt.mpr ⟨by linarith, hx2⟩
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS_H_meas,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)]
  swap
  · exact Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top
  have hmp_coe : MeasurePreserving UpperHalfPlane.coe
      ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  let wC : ℂ → ENNReal := fun c => ENNReal.ofReal (c.im ^ (-2 : ℤ) * g (c.re, c.im))
  trans (∫⁻ z in S_H, wC (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe))
  · refine setLIntegral_congr_fun hS_H_meas fun z _ => ?_
    dsimp only [wC, Pi.mul_apply]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [NNReal.coe_pow, NNReal.coe_mk, NNReal.coe_inv, one_div, inv_pow,
      zpow_neg, zpow_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  have h2 : ∫⁻ z in S_H, wC (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe) =
      ∫⁻ c in ((↑) : ℍ → ℂ) '' S_H, wC c ∂volume := by
    have := hmp_coe.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe wC S_H
    rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at this
    exact this
  rw [h2]
  have h3 : ∫⁻ c in ((↑) : ℍ → ℂ) '' S_H, wC c ∂volume =
      ∫⁻ p in S_R, ENNReal.ofReal (p.2 ^ (-2 : ℤ) * g p) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [← hS_img]
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-2 : ℤ) * g p)) (((↑) : ℍ → ℂ) '' S_H)
  rw [h3, Measure.volume_eq_prod ℝ ℝ]
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-2 : ℤ) * g p)) S_R := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.mul ?_ (hg_cont.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)))
    exact ContinuousOn.zpow₀ continuous_snd.continuousOn (-2 : ℤ) fun p hp => Or.inl (by have hp2 : 2 * D < p.2 := hp.2; linarith)
  have hw_aem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ (-2 : ℤ) * g p))
      ((volume : Measure ℝ).restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) |>.prod ((volume : Measure ℝ).restrict (Set.Ioi (2 * D)))) := by
    rw [Measure.prod_restrict]
    exact hw_cont.aemeasurable hS_R_open.measurableSet
  rw [← Measure.prod_restrict, lintegral_prod_symm _ hw_aem]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy_pos : 0 < y := by linarith [Set.mem_Ioi.mp hy]
  have hgx_cont : Continuous (fun x : ℝ => g (x, y)) := by
    have hsub : ContinuousOn (fun x : ℝ => g (x, y)) Set.univ :=
      hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩
    rwa [continuousOn_univ] at hsub
  have hper_x : Function.Periodic (fun x : ℝ => g (x, y)) 1 := fun x => hg_per x y hy
  have hint_shift : ∫ x in (-1 / 2 : ℝ)..(1 / 2), g (x, y) = ∫ x in (0 : ℝ)..1, g (x, y) := by
    have h1 := hper_x.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h1
  have h_eq : (∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ENNReal.ofReal (y ^ (-2 : ℤ) * g (x, y))) =
      ENNReal.ofReal (∫ x in (-1 / 2 : ℝ)..(1 / 2), y ^ (-2 : ℤ) * g (x, y)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (f := fun x => y ^ (-2 : ℤ) * g (x, y))
        ((continuous_const.mul hgx_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (hg_nn (x, y)))]
  rw [h_eq, intervalIntegral.integral_const_mul, hint_shift]

/-- **Cusp cutoff measure bound:**
    `0 ≤ ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure ≤ 1 / (2 : ℝ) ^ n₀`. -/
theorem cuspCutoff_measure_bound (n₀ : ℕ) :
    0 ≤ ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure ∧
    ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure ≤ 1 / (2 : ℝ) ^ n₀ := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hD : (1 : ℝ) ≤ (2 : ℝ) ^ n₀ := one_le_pow₀ (by norm_num)
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
  have hcont_c : Continuous (RealPropLift.cuspCutoff n₀) := continuous_cuspCutoff n₀
  have hmap : ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure =
      ∫ p : ℍ × AddCircle Real.pi, RealPropLift.cuspCutoff n₀ (projX (iwasawaG p.1 p.2)) ∂fdMeasure := by
    unfold liouvilleMeasure; exact integral_map continuous_projX_iwasawaG.measurable.aemeasurable hcont_c.aestronglyMeasurable
  rw [hmap]
  have hbd_ae : ∀ᵐ p : ℍ × AddCircle Real.pi ∂fdMeasure,
      0 ≤ RealPropLift.cuspCutoff n₀ (projX (iwasawaG p.1 p.2)) ∧
      RealPropLift.cuspCutoff n₀ (projX (iwasawaG p.1 p.2)) ≤ 1 := by
    filter_upwards [ae_fdMeasure_fdo] with ⟨z, θ⟩ hz
    refine Quotient.inductionOn' θ fun t => ?_
    have hb := RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t
    exact ⟨hb.1, hb.2.1⟩
  have hint : Integrable (fun p : ℍ × AddCircle Real.pi => RealPropLift.cuspCutoff n₀ (projX (iwasawaG p.1 p.2))) fdMeasure :=
    Integrable.of_bound (hcont_c.comp continuous_projX_iwasawaG).aestronglyMeasurable 1
      (by filter_upwards [hbd_ae] with p ⟨h0, h1⟩; rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  refine ⟨integral_nonneg_of_ae (by filter_upwards [hbd_ae] with p hp; exact hp.1), ?_⟩
  unfold fdMeasure baseMeasureY at hint ⊢
  rw [MeasureTheory.integral_prod _ hint, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / Real.pi), smul_eq_mul]
  let S_H : Set ℍ := {z : ℍ | z ∈ ModularGroup.fdo ∧ 2 * (2 : ℝ) ^ n₀ < z.im}
  have hS_H_meas : MeasurableSet S_H :=
    (ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const UpperHalfPlane.continuous_im)).measurableSet
  have hinner_le : ∀ z ∈ ModularGroup.fdo,
      (∫ θ : AddCircle Real.pi, RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) ∂AddCircle.haarAddCircle) ≤
        S_H.indicator (fun _ => (1 : ℝ)) z := fun z hz => by
    by_cases hy : 2 * (2 : ℝ) ^ n₀ < z.im
    · have hmem : z ∈ S_H := ⟨hz, hy⟩
      rw [Set.indicator_of_mem hmem]
      have h1 : ∫ θ : AddCircle Real.pi, RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) ∂AddCircle.haarAddCircle ≤
          ∫ _θ : AddCircle Real.pi, (1 : ℝ) ∂AddCircle.haarAddCircle := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => Quotient.inductionOn' θ fun t =>
          (RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t).1) (integrable_const 1)
          (Filter.Eventually.of_forall fun θ => Quotient.inductionOn' θ fun t =>
            (RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t).2.1)
      simpa using h1
    · rw [Set.indicator_of_notMem (fun hm => hy hm.2)]
      have h0 : ∀ θ : AddCircle Real.pi, RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) = 0 := fun θ =>
        Quotient.inductionOn' θ fun t =>
          (RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t).2.2.1 (not_lt.mp hy)
      simp [h0]
  have hvol_S : (volume S_H).toReal = 1 / (2 * (2 : ℝ) ^ n₀) := by
    have hlin := setLIntegral_cusp_fdo_eq ((2 : ℝ) ^ n₀) hD (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      continuousOn_const (fun _ _ _ => rfl)
    simp only [ENNReal.ofReal_one, setLIntegral_const, one_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one] at hlin
    have hint_y : ∫ y in Set.Ioi (2 * (2 : ℝ) ^ n₀), y ^ (-2 : ℤ) = 1 / (2 * (2 : ℝ) ^ n₀) := by
      have heq : (fun y : ℝ => y ^ (-2 : ℤ)) = fun y => y ^ (-2 : ℝ) := funext fun y => by
        rw [← Real.rpow_intCast]; norm_num
      rw [heq, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity)]
      have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [h1, Real.rpow_neg_one]; ring
    have hnn_y : 0 ≤ᵐ[volume.restrict (Set.Ioi (2 * (2 : ℝ) ^ n₀))] (fun y : ℝ => y ^ (-2 : ℤ)) :=
      Filter.Eventually.of_forall fun y => by positivity
    have hint_on : IntegrableOn (fun y : ℝ => y ^ (-2 : ℤ)) (Set.Ioi (2 * (2 : ℝ) ^ n₀)) volume := by
      have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by positivity : 0 < 2 * (2 : ℝ) ^ n₀)
      have heq : (fun y : ℝ => y ^ (-2 : ℝ)) = fun y => y ^ (-2 : ℤ) := funext fun y => by
        rw [← Real.rpow_intCast]; norm_num
      rwa [heq] at h
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_y, hint_y] at hlin
    rw [hlin, ENNReal.toReal_ofReal (by positivity)]
  have hle_int : (∫ z in ModularGroup.fdo,
      ∫ θ : AddCircle Real.pi, RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) ∂AddCircle.haarAddCircle ∂volume) ≤
      (volume S_H).toReal := by
    have hfin_fdo : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := RealPhaseSpace.volume_fdo_lt_top
    haveI : IsFiniteMeasure ((volume : Measure ℍ).restrict ModularGroup.fdo) := ⟨by simpa using hfin_fdo⟩
    have h1 := setIntegral_mono_on
      (by
        have h' := hint.integral_prod_left
        rw [integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top] at h'
        exact h')
      ((integrableOn_const hfin_fdo.ne).indicator hS_H_meas)
      ModularGroup.isOpen_fdo.measurableSet hinner_le
    rw [integral_indicator hS_H_meas, Measure.restrict_restrict_of_subset (fun z hz => hz.1),
      setIntegral_const, smul_eq_mul, mul_one] at h1
    exact h1
  calc (3 / Real.pi) * (∫ z in ModularGroup.fdo,
        ∫ θ : AddCircle Real.pi, RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) ∂AddCircle.haarAddCircle ∂volume)
      ≤ (3 / Real.pi) * (1 / (2 * (2 : ℝ) ^ n₀)) := by
        rw [← hvol_S]; exact mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ n₀ := by
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have h1 : (3 / Real.pi) * (1 / (2 * (2 : ℝ) ^ n₀)) = (3 / (2 * Real.pi)) * (1 / (2 : ℝ) ^ n₀) := by ring
        rw [h1]
        have h2 : 3 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n₀ by positivity]

/-- Shared cusp-escape upper bound: for any smooth weight-`k` `u ∈ L²(X)`,
    if `∫⁻ y in Ioi (2 * 2^n₀), ENNReal.ofReal (y⁻² * ∫ x in 0..1, ‖u(x, y, 0)‖²) ≤ ENNReal.ofReal B`,
    then `‖∫ x, cuspCutoff n₀ x * (u x * star (u x)) ∂liouvilleMeasure‖ ≤ (3 / π) * B`. -/
private lemma cusp_cutoff_norm_le_lintegral (n₀ : ℕ) (u : PhaseSpaceX → ℂ) (k : ℤ)
    (hu_sm : IsSmoothOnX u) (hu_wt : HasWeight k u) (hu_lp : MemLp u 2 liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B)
    (hlin_le : (∫⁻ y in Set.Ioi (2 * (2 : ℝ) ^ n₀),
        ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0)) ≤
      ENNReal.ofReal B) :
    ‖∫ x, ((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x)) ∂liouvilleMeasure‖ ≤
      (3 / Real.pi) * B := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hD : (1 : ℝ) ≤ (2 : ℝ) ^ n₀ := one_le_pow₀ (by norm_num)
  have hu_cont : Continuous u := RealSpectralBridge.isSmoothOnX_continuous u hu_sm
  have hc_cont : Continuous (RealPropLift.cuspCutoff n₀) := continuous_cuspCutoff n₀
  have hnorm_wt : ∀ (z : ℍ) (θ : ℝ), ‖u (projX (iwasawaRaw z θ))‖ = ‖u (projX (iwasawaRaw z 0))‖ := by
    intro z θ
    rw [projX_iwasawaRaw_rotKG z θ, hu_wt, norm_mul]
    have hexp : ‖Complex.exp (2 * (k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : 2 * (k : ℂ) * (θ : ℂ) * Complex.I = (((2 * (k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  let g : ℝ × ℝ → ℝ := fun p => if hy : 0 < p.2 then ‖u (projX (iwasawaRaw ⟨⟨p.1, p.2⟩, hy⟩ 0))‖ ^ 2 else 0
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by dsimp only [g]; split_ifs <;> positivity
  have hg_cont : ContinuousOn g (Set.univ ×ˢ Set.Ioi (2 * (2 : ℝ) ^ n₀)) := by
    have hsub : Set.univ ×ˢ Set.Ioi (2 * (2 : ℝ) ^ n₀) ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp =>
      lt_trans (by positivity) hp.2
    have hcd : ContinuousOn (fun p : ℝ × ℝ => ‖iwasawaPullback u (p.1, p.2, 0)‖ ^ 2) {p : ℝ × ℝ | 0 < p.2} :=
      (hu_sm.continuousOn.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun p hp => hp).norm.pow 2
    exact (hcd.mono hsub).congr fun p hp => by
      have hp_pos : 0 < p.2 := hsub hp
      simp [g, iwasawaPullback, hp_pos]
  have hg_per : ∀ x y, 2 * (2 : ℝ) ^ n₀ < y → g (x + 1, y) = g (x, y) := fun x y hy => by
    have hy_pos : 0 < y := lt_trans (by positivity) hy
    simp only [g, hy_pos, ↓reduceDIte]
    rw [RealFourierExpansions.projX_iwasawaRaw_add_one]
  -- Bound norm of integral via `lintegral` on `fdMeasure`, then apply `setLIntegral_cusp_fdo_eq`!
  have hbd_ae : ∀ᵐ x : PhaseSpaceX ∂liouvilleMeasure,
      0 ≤ RealPropLift.cuspCutoff n₀ x ∧ RealPropLift.cuspCutoff n₀ x ≤ 1 := by
    unfold liouvilleMeasure
    have hmeas_set : MeasurableSet {x : PhaseSpaceX | 0 ≤ RealPropLift.cuspCutoff n₀ x ∧ RealPropLift.cuspCutoff n₀ x ≤ 1} :=
      (isClosed_le continuous_const hc_cont).measurableSet.inter (isClosed_le hc_cont continuous_const).measurableSet
    rw [ae_map_iff continuous_projX_iwasawaG.measurable.aemeasurable hmeas_set]
    filter_upwards [ae_fdMeasure_fdo] with ⟨z, θ⟩ hz
    exact Quotient.inductionOn' θ fun t =>
      ⟨(RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t).1,
       (RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t).2.1⟩
  have hint_n : Integrable (fun x => ‖((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x))‖) liouvilleMeasure := by
    have hu2 : Integrable (fun x => ‖u x‖ ^ 2) liouvilleMeasure := integrable_norm_sq_of_memLp hu_lp
    refine hu2.mono' ((Complex.continuous_ofReal.comp hc_cont).mul (hu_cont.mul hu_cont.star)).norm.aestronglyMeasurable ?_
    filter_upwards [hbd_ae] with x ⟨h0, h1⟩
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0, norm_star, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hlin_x : (∫⁻ x, ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x))‖ ∂liouvilleMeasure) ≤
      ENNReal.ofReal ((3 / Real.pi) * B) := by
    unfold liouvilleMeasure
    rw [lintegral_map (f := fun x => ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x))‖)
      (ENNReal.measurable_ofReal.comp ((Complex.continuous_ofReal.comp hc_cont).mul (hu_cont.mul hu_cont.star)).norm.measurable)
      continuous_projX_iwasawaG.measurable]
    unfold fdMeasure baseMeasureY
    have hmeas_p : Measurable (fun p : ℍ × AddCircle Real.pi =>
        ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaG p.1 p.2)) : ℝ) : ℂ) *
          (u (projX (iwasawaG p.1 p.2)) * star (u (projX (iwasawaG p.1 p.2))))‖) :=
      ENNReal.measurable_ofReal.comp (((Complex.continuous_ofReal.comp hc_cont).mul (hu_cont.mul hu_cont.star)).norm.comp
        continuous_projX_iwasawaG).measurable
    rw [lintegral_prod _ hmeas_p.aemeasurable, lintegral_smul_measure, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 / Real.pi)]
    gcongr
    let S_H : Set ℍ := {z : ℍ | z ∈ ModularGroup.fdo ∧ 2 * (2 : ℝ) ^ n₀ < z.im}
    have hS_H_meas : MeasurableSet S_H :=
      (ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const UpperHalfPlane.continuous_im)).measurableSet
    have hpt : ∀ z ∈ ModularGroup.fdo,
        (∫⁻ θ : AddCircle Real.pi,
          ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) : ℝ) : ℂ) *
            (u (projX (iwasawaG z θ)) * star (u (projX (iwasawaG z θ))))‖ ∂AddCircle.haarAddCircle) ≤
        S_H.indicator (fun w => ENNReal.ofReal (g (w.re, w.im))) z := by
      intro z hz
      by_cases hy : 2 * (2 : ℝ) ^ n₀ < z.im
      · rw [Set.indicator_of_mem (show z ∈ S_H from ⟨hz, hy⟩)]
        calc ∫⁻ θ : AddCircle Real.pi,
              ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) : ℝ) : ℂ) *
                (u (projX (iwasawaG z θ)) * star (u (projX (iwasawaG z θ))))‖ ∂AddCircle.haarAddCircle
            ≤ ∫⁻ _θ : AddCircle Real.pi, ENNReal.ofReal (g (z.re, z.im)) ∂AddCircle.haarAddCircle := by
              refine lintegral_mono fun θ => Quotient.inductionOn' θ fun t => ?_
              apply ENNReal.ofReal_le_ofReal
              have hb := RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t
              change ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaRaw z t)) : ℝ) : ℂ) *
                (u (projX (iwasawaRaw z t)) * star (u (projX (iwasawaRaw z t))))‖ ≤ g (z.re, z.im)
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1,
                norm_star, ← sq, hnorm_wt z t]
              have hz_eq : (⟨⟨z.re, z.im⟩, z.im_pos⟩ : ℍ) = z := by apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
              simp only [g, z.im_pos, ↓reduceDIte, hz_eq]
              exact mul_le_of_le_one_left (sq_nonneg _) hb.2.1
          _ = ENNReal.ofReal (g (z.re, z.im)) := by simp [lintegral_const]
      · rw [Set.indicator_of_notMem (fun hm => hy hm.2)]
        have h0 : ∀ θ : AddCircle Real.pi,
            ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) : ℝ) : ℂ) *
              (u (projX (iwasawaG z θ)) * star (u (projX (iwasawaG z θ))))‖ = 0 := fun θ =>
          Quotient.inductionOn' θ fun t => by
            have hzero := (RealPropLift.cuspCutoff_bounds_on_fd n₀ (ModularGroup.fdo_subset_fd hz) t).2.2.1 (not_lt.mp hy)
            change ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaRaw z t)) : ℝ) : ℂ) * _‖ = 0
            simp [hzero]
        simp_rw [h0]; simp
    calc ∫⁻ z in ModularGroup.fdo,
          ∫⁻ θ : AddCircle Real.pi,
            ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ (projX (iwasawaG z θ)) : ℝ) : ℂ) *
              (u (projX (iwasawaG z θ)) * star (u (projX (iwasawaG z θ))))‖ ∂AddCircle.haarAddCircle ∂volume
        ≤ ∫⁻ z in ModularGroup.fdo, S_H.indicator (fun w => ENNReal.ofReal (g (w.re, w.im))) z ∂volume :=
          setLIntegral_mono' ModularGroup.isOpen_fdo.measurableSet hpt
      _ = ∫⁻ z in S_H, ENNReal.ofReal (g (z.re, z.im)) ∂volume := by
          rw [lintegral_indicator hS_H_meas, Measure.restrict_restrict_of_subset (fun z hz => hz.1)]
      _ = ∫⁻ y in Set.Ioi (2 * (2 : ℝ) ^ n₀), ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, g (x, y)) :=
          setLIntegral_cusp_fdo_eq ((2 : ℝ) ^ n₀) hD g hg_nn hg_cont hg_per
      _ ≤ ENNReal.ofReal B := hlin_le
  calc ‖∫ x, ((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x)) ∂liouvilleMeasure‖
      ≤ ∫ x, ‖((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x))‖ ∂liouvilleMeasure :=
        norm_integral_le_integral_norm _
    _ = (∫⁻ x, ENNReal.ofReal ‖((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) * (u x * star (u x))‖ ∂liouvilleMeasure).toReal := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall fun _ => norm_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    _ ≤ (ENNReal.ofReal ((3 / Real.pi) * B)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_x
    _ = (3 / Real.pi) * B := ENNReal.toReal_ofReal (by positivity)

private lemma kirillovJ_sq_div_abs_integrable_of_plancherel (t : ℝ) (k : ℤ) (ht : 3 ≤ t) :
    Integrable (fun v : ℝ => ‖kirillovJ t k v‖ ^ 2 / |v|) volume := by
  by_contra hnot
  have h0 := integral_undef hnot
  rw [RealKirillovBridge.kirillovJ_plancherel t k ht] at h0
  exact Real.pi_ne_zero h0

/-- **Maass cusp cutoff escape bound (`maass_cusp_cutoff_bound`):**
    Combines `cusp_cutoff_norm_le_lintegral`, `RealFourierExpansions.maass_horizontal_parseval`,
    and `RealKirillovBridge.maass_cusp_escape_sum_bound`. -/
theorem maass_cusp_cutoff_bound (inp : PublishedAutomorphicInputs) :
    ∃ (T₁ C : ℝ), inp.T₀_tho ≤ T₁ ∧ 0 < C ∧
      ∀ (φ : HeckeMaassForm) (k : ℤ) (n₀ : ℕ),
        T₁ ≤ φ.t → |(k : ℝ)| ≤ φ.t ^ 2 →
        ‖∫ x, ((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) *
          (φ.psiFun k x * star (φ.psiFun k x)) ∂liouvilleMeasure‖ ≤
          C * Real.log φ.t / (2 : ℝ) ^ n₀ := by
  obtain ⟨T₁, C₀, hT₁_tho, hC₀_pos, hsum_bnd⟩ := RealKirillovBridge.maass_cusp_escape_sum_bound inp
  refine ⟨T₁, (3 / (2 * Real.pi)) * C₀, hT₁_tho, by positivity, fun φ k n₀ hT₁ hk => ?_⟩
  set D : ℝ := (2 : ℝ) ^ n₀
  have hD : (1 : ℝ) ≤ D := one_le_pow₀ (by norm_num)
  have hD_pos : 0 < D := by positivity
  have hlog_nn : 0 ≤ Real.log φ.t := Real.log_nonneg (by linarith [φ.ht])
  have hL_pos : 0 < inp.L_ad_maass φ := inp.L_ad_maass_pos φ
  have hbound := cusp_cutoff_norm_le_lintegral n₀ (φ.psiFun k) k (φ.psiFun_smooth k)
    (φ.psiFun_weight k) (φ.psiFun_memLp k) (C₀ * Real.log φ.t / (2 * D)) (by positivity) ?_
  · refine hbound.trans (le_of_eq ?_); ring
  -- Apply `maass_horizontal_parseval` pointwise on `y > 2 D` and Tonelli (`lintegral_tsum`)!
  let term_y : ℤ → ℝ → ℝ := fun n y =>
    if n = 0 then 0 else
      (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
        (Real.pi / (6 * inp.L_ad_maass φ)) *
        ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2
  have hterm_eq_fc : ∀ (n : ℤ) (y : ℝ) (hy : 0 < y),
      term_y n y = ‖RealFourierExpansions.xFourierCoeff (φ.psiFun k) n y‖ ^ 2 := by
    intro n y hy
    obtain ⟨C_φ, hC_sq, hcoeff⟩ := RealFourierExpansions.maass_psiFun_fourier_coeff inp φ
    rw [RealFourierExpansions.xFourierCoeff_eq_integral _ _ _ hy, hcoeff k n y hy]
    dsimp only [term_y]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, norm_mul, φ.phase_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg n.natAbs), hC_sq]
      have hsq1 : ((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ)) ^ 2 = 1 := by
        split_ifs
        · rw [← pow_mul, mul_comm, pow_mul]; norm_num
        · simp
      rw [hsq1, mul_one]
  have hfc_cont : ∀ n : ℤ, ContinuousOn (fun y : ℝ => ‖RealFourierExpansions.xFourierCoeff (φ.psiFun k) n y‖ ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    intro n
    have hcont : ContinuousOn (fun y : ℝ => RealFourierExpansions.xFourierCoeff (φ.psiFun k) n y) (Set.Ioi (0 : ℝ)) := by
      have h1 : ∀ y ∈ Set.Ioi (0 : ℝ), RealFourierExpansions.xFourierCoeff (φ.psiFun k) n y =
          ∫ x in (0 : ℝ)..1, iwasawaPullback (φ.psiFun k) (x, y, 0) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := fun y hy => by
        rw [RealFourierExpansions.xFourierCoeff_eq_integral _ _ _ hy]
        refine intervalIntegral.integral_congr fun x _ => by
          have hy' : 0 < y := hy
          simp [iwasawaPullback, hy']
      refine ContinuousOn.congr ?_ h1
      intro y₀ hy₀
      have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
      refine ContinuousAt.continuousWithinAt ?_
      let g_fn : ℝ → ℝ → ℂ := fun y x =>
        iwasawaPullback (φ.psiFun k) (x, max (y₀ / 2) y, 0) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
      have hg_cont : Continuous (Function.uncurry g_fn) := by
        have h1' : Continuous (fun p : ℝ × ℝ => iwasawaPullback (φ.psiFun k) (p.2, max (y₀ / 2) p.1, 0)) := by
          have hsub : ContinuousOn (iwasawaPullback (φ.psiFun k)) {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
            (φ.psiFun_smooth k).continuousOn
          have hm : Continuous (fun p : ℝ × ℝ => (p.2, max (y₀ / 2) p.1, (0 : ℝ))) :=
            continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)
          exact continuousOn_univ.mp (hsub.comp hm.continuousOn fun p _ =>
            lt_of_lt_of_le (half_pos hy₀) (le_max_left _ _))
        exact h1'.mul (Complex.continuous_exp.comp
          (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).neg))
      have hpar := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg_cont 0 1
      refine hpar.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds (half_lt_self hy₀)] with y hy
      have hy' : y₀ / 2 ≤ y := le_of_lt hy
      refine intervalIntegral.integral_congr fun x _ => by simp [g_fn, max_eq_right hy']
    exact hcont.norm.pow 2
  have hmeas_n : ∀ n : ℤ, AEMeasurable (fun y : ℝ => ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)))
      (volume.restrict (Set.Ioi (2 * D))) := fun n => by
    have hcont1 : ContinuousOn (fun y : ℝ => ENNReal.ofReal ((2 * D)⁻¹ *
        (‖RealFourierExpansions.xFourierCoeff (φ.psiFun k) n y‖ ^ 2 / y))) (Set.Ioi (2 * D)) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (((hfc_cont n).mono (fun y hy => lt_trans (by positivity) hy)).div
          continuousOn_id fun y hy => (lt_trans (by positivity : (0 : ℝ) < 2 * D) hy).ne'))
    have hcont : ContinuousOn (fun y : ℝ => ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y))) (Set.Ioi (2 * D)) :=
      hcont1.congr fun y hy => by rw [hterm_eq_fc n y (lt_trans (by positivity) hy)]
    exact hcont.aemeasurable measurableSet_Ioi
  have hpt_le : ∀ y ∈ Set.Ioi (2 * D),
      ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
        if hy : 0 < y then ‖φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) ≤
      ∑' n : ℤ, ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)) := by
    intro y hy
    have hy_pos : 0 < y := lt_trans (by positivity) hy
    have h1 : (∫ x in (0 : ℝ)..1, if h : 0 < y then ‖φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0) =
        ∑' n : ℤ, term_y n y := by
      simp only [hy_pos, ↓reduceDIte]
      exact RealFourierExpansions.maass_horizontal_parseval inp φ k y hy_pos
    rw [h1]
    have hy2 : y ^ (-2 : ℤ) ≤ (2 * D)⁻¹ * y⁻¹ := by
      rw [zpow_neg, zpow_two, mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hy_pos.le)
      exact inv_anti₀ (by positivity) (Set.mem_Ioi.mp hy).le
    have hsum_nn : 0 ≤ ∑' n : ℤ, term_y n y := tsum_nonneg fun n => by dsimp [term_y]; split_ifs <;> positivity
    have hle1 : y ^ (-2 : ℤ) * ∑' n : ℤ, term_y n y ≤ ∑' n : ℤ, ((2 * D)⁻¹ * (term_y n y / y)) := by
      have hmul : (2 * D)⁻¹ * y⁻¹ * ∑' n : ℤ, term_y n y = ∑' n : ℤ, ((2 * D)⁻¹ * (term_y n y / y)) := by
        rw [← tsum_mul_left]; congr 1; funext n; ring
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hy2 hsum_nn
    exact (ENNReal.ofReal_le_ofReal hle1).trans
      (ofReal_tsum_le_tsum_ofReal fun n => by dsimp [term_y]; split_ifs <;> positivity)
  have hterm_int : ∀ n : ℤ,
      (∫⁻ y in Set.Ioi (2 * D), ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y))) ≤
      ENNReal.ofReal ((2 * D)⁻¹ * (if n = 0 then (0 : ℝ) else
        (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
          ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
            (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, term_y]
    · simp only [hn, ↓reduceIte, term_y]
      have hconst_eq : ∀ y ∈ Set.Ioi (2 * D),
          ENNReal.ofReal ((2 * D)⁻¹ * (((φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
            (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2) / y)) =
          ENNReal.ofReal ((2 * D)⁻¹ * (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ))) *
            ENNReal.ofReal ((Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y) := by
        intro y hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hconst_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← mul_assoc ((2 * D)⁻¹), ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * D)⁻¹ * (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)))]
      gcongr
      -- Change variables `v = n * y` using `Measure.integral_comp_mul_left` directly!
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hn)
      have hnR_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have h_int_v : Integrable (fun v : ℝ => (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|) volume :=
        ((kirillovJ_sq_div_abs_integrable_of_plancherel φ.t k φ.ht).const_mul (Real.pi / (6 * inp.L_ad_maass φ))).congr
          (Filter.Eventually.of_forall fun _ => by ring)
      have h_int_y : IntegrableOn (fun y : ℝ => (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y)
          (Set.Ioi (2 * D)) volume := by
        have hcomp := (h_int_v.comp_mul_left' hnR_ne).const_mul |(n : ℝ)|
        refine hcomp.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hy_pos : 0 < y := lt_trans (by positivity) hy
        dsimp only; rw [abs_mul, abs_of_pos hy_pos]
        field_simp [abs_ne_zero.mpr hnR_ne, hy_pos.ne']
      rw [← ofReal_integral_eq_lintegral_ofReal h_int_y (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
        have hy_pos : 0 < y := lt_trans (by positivity) hy; positivity)]
      apply ENNReal.ofReal_le_ofReal
      let g_v : ℝ → ℝ := fun v => (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|
      have heq_ind : (∫ y in Set.Ioi (2 * D), (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y) =
          |(n : ℝ)| * ∫ y : ℝ, ((fun t => (n : ℝ) * t) '' Set.Ioi (2 * D)).indicator g_v ((n : ℝ) * y) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Set.Ioi (2 * D)
        · have hy_pos : 0 < y := lt_trans (by positivity) hy
          have hmem : (n : ℝ) * y ∈ (fun t => (n : ℝ) * t) '' Set.Ioi (2 * D) := ⟨y, hy, rfl⟩
          dsimp only; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
          dsimp only [g_v]; rw [abs_mul, abs_of_pos hy_pos]
          field_simp [abs_ne_zero.mpr hnR_ne, hy_pos.ne']
        · have hnot : (n : ℝ) * y ∉ (fun t => (n : ℝ) * t) '' Set.Ioi (2 * D) := by
            rintro ⟨y', hy', heq⟩
            exact hy ((mul_left_cancel₀ hnR_ne heq) ▸ hy')
          dsimp only; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot, mul_zero]
      rw [heq_ind, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, ← mul_assoc,
        mul_inv_cancel₀ (abs_ne_zero.mpr hnR_ne), one_mul]
      have himg_meas : MeasurableSet ((fun t : ℝ => (n : ℝ) * t) '' Set.Ioi (2 * D)) :=
        (measurableEmbedding_mulLeft₀ hnR_ne).measurableSet_image.mpr measurableSet_Ioi
      rw [integral_indicator himg_meas]
      have himg : (fun y : ℝ => (n : ℝ) * y) '' Set.Ioi (2 * D) ⊆ {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|} := by
        rintro v ⟨y, hy, rfl⟩; simp only [Set.mem_setOf_eq, abs_mul]
        rw [show |(n : ℝ)| = (n.natAbs : ℝ) by rw [← Int.cast_abs, ← Nat.cast_natAbs],
          abs_of_pos (lt_trans (by positivity) (Set.mem_Ioi.mp hy))]
        nlinarith [Set.mem_Ioi.mp hy]
      exact setIntegral_mono_set h_int_v.integrableOn (Filter.Eventually.of_forall fun _ => by dsimp [g_v]; positivity)
        himg.eventuallySubset
  calc ∫⁻ y in Set.Ioi (2 * D),
        ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0)
      ≤ ∫⁻ y in Set.Ioi (2 * D), ∑' n : ℤ, ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt_le)
    _ = ∑' n : ℤ, ∫⁻ y in Set.Ioi (2 * D), ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)) :=
        lintegral_tsum hmeas_n
    _ ≤ ∑' n : ℤ, ENNReal.ofReal ((2 * D)⁻¹ * (if n = 0 then (0 : ℝ) else
          (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
            ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
              (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|)) :=
        ENNReal.tsum_le_tsum hterm_int
    _ ≤ ENNReal.ofReal ((2 * D)⁻¹ * (C₀ * Real.log φ.t)) := by
        have hreal := hsum_bnd φ k D hT₁ hk hD
        have hnn : ∀ n : ℤ, 0 ≤ (if n = 0 then (0 : ℝ) else
            (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
              ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
                (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|) := fun n => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
        have hsumm : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else
            (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
              ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
                (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|) := by
          obtain ⟨C_hf, hChf_pos, hhf⟩ := RealKirillovBridge.kirillovJ_high_freq 2 (by omega)
          let A_const : ℝ := inp.C_tho ^ 2 * (Real.pi / (6 * inp.L_ad_maass φ)) * C_hf *
            ((1 + φ.t + |(k : ℝ)|) / (2 * D)) ^ (4 : ℕ)
          have hsumm_Z : Summable (fun n : ℤ => A_const * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹) := by
            have hnat : Summable (fun m : ℕ => ((m : ℝ) ^ (2 : ℕ))⁻¹) := by
              simpa [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
            have hZ : Summable (fun n : ℤ => ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹) :=
              summable_int_of_nat (by simpa using hnat)
                (((summable_nat_add_iff 1).mpr hnat).congr fun m => by
                  have hna : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
                  simp only [hna])
            exact hZ.mul_left A_const
          refine Summable.of_nonneg_of_le hnn (fun n => ?_) hsumm_Z
          by_cases hn : n = 0
          · simp only [hn, ↓reduceIte, Int.natAbs_zero, Nat.cast_zero]; positivity
          · simp only [hn, ↓reduceIte]
            have hn1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
            have hnR : (1 : ℝ) ≤ (n.natAbs : ℝ) := Nat.one_le_cast.mpr hn1
            have hnR_pos : (0 : ℝ) < (n.natAbs : ℝ) := by linarith
            have hks : φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ) ≤ inp.C_tho ^ 2 := by
              have h1 := inp.kim_sarnak φ n.natAbs hn1
              have h2 : |φ.heckeEig n.natAbs| ^ 2 ≤ (inp.C_tho * (n.natAbs : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
              rw [sq_abs, mul_pow, ← Real.rpow_natCast ((n.natAbs : ℝ) ^ _), ← Real.rpow_mul hnR_pos.le] at h2
              have hr : (n.natAbs : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)) ≤ (n.natAbs : ℝ) := by
                calc (n.natAbs : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ))
                    ≤ (n.natAbs : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
                  _ = (n.natAbs : ℝ) := Real.rpow_one _
              rw [div_le_iff₀ hnR_pos]
              exact h2.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
            have hint_hf : ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
                (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v| ≤
                (Real.pi / (6 * inp.L_ad_maass φ)) * C_hf * ((1 + φ.t + |(k : ℝ)|) / (2 * D)) ^ (4 : ℕ) *
                  ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹ := by
              have hpull : (fun v : ℝ => (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|) =
                  fun v => (Real.pi / (6 * inp.L_ad_maass φ)) * (‖kirillovJ φ.t k v‖ ^ 2 / |v|) := funext fun _ => by ring
              rw [hpull, integral_const_mul]
              have h1 := hhf φ.t k (2 * (n.natAbs : ℝ) * D) φ.ht (by positivity)
              have hpow4 : ((1 + φ.t + |(k : ℝ)|) / (2 * (n.natAbs : ℝ) * D)) ^ (4 : ℕ) ≤
                  ((1 + φ.t + |(k : ℝ)|) / (2 * D)) ^ (4 : ℕ) * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹ := by
                have hsplit : (1 + φ.t + |(k : ℝ)|) / (2 * (n.natAbs : ℝ) * D) =
                    ((1 + φ.t + |(k : ℝ)|) / (2 * D)) * ((n.natAbs : ℝ)⁻¹) := by
                  field_simp [hnR_pos.ne', hD_pos.ne']
                rw [hsplit, mul_pow, inv_pow]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hnR (by omega))
              calc (Real.pi / (6 * inp.L_ad_maass φ)) *
                      ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|}, ‖kirillovJ φ.t k v‖ ^ 2 / |v|
                  ≤ (Real.pi / (6 * inp.L_ad_maass φ)) * (C_hf * ((1 + φ.t + |(k : ℝ)|) / (2 * (n.natAbs : ℝ) * D)) ^ (4 : ℕ)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ (Real.pi / (6 * inp.L_ad_maass φ)) * (C_hf * (((1 + φ.t + |(k : ℝ)|) / (2 * D)) ^ (4 : ℕ) * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow4 hChf_pos.le) (by positivity)
                _ = _ := by ring
            calc (φ.heckeEig n.natAbs ^ 2 / (n.natAbs : ℝ)) *
                    ∫ v in {v : ℝ | 2 * (n.natAbs : ℝ) * D ≤ |v|},
                      (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k v‖ ^ 2 / |v|
                ≤ inp.C_tho ^ 2 * ((Real.pi / (6 * inp.L_ad_maass φ)) * C_hf *
                    ((1 + φ.t + |(k : ℝ)|) / (2 * D)) ^ (4 : ℕ) * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹) :=
                  mul_le_mul hks hint_hf (integral_nonneg fun _ => by positivity) (sq_nonneg _)
              _ = A_const * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹ := by dsimp [A_const]; ring
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (hnn n)) (hsumm.mul_left _),
          tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hreal (by positivity))
    _ = ENNReal.ofReal (C₀ * Real.log φ.t / (2 * D)) := by congr 1; ring

private lemma deligne_heckeEig_le_self (inp : PublishedAutomorphicInputs) (f : HoloHeckeCuspForm) :
    ∀ n : ℕ, 1 ≤ n → |f.heckeEig n| ≤ (n : ℝ) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one => intro _; rw [f.heckeEig_one]; norm_num
  | prime_pow p k hp hk =>
    intro _
    have h1 := inp.deligne_bound f p k hp
    have h2 : k + 1 ≤ p ^ k := by
      have hp2 : 2 ≤ p := hp.two_le
      calc k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt k.lt_two_pow_self
        _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    have h2R : (k : ℝ) + 1 ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [f.heckeEig_mul hab, abs_mul, Nat.cast_mul]
    exact mul_le_mul (iha (by omega)) (ihb (by omega)) (abs_nonneg _) (Nat.cast_nonneg _)

/-- **Holomorphic cusp cutoff escape bound (`holo_cusp_cutoff_bound`):**
    Combines `cusp_cutoff_norm_le_lintegral`, `RealFourierExpansions.holo_horizontal_parseval`,
    `HoloSieveEngine.holo_euler_bound`, and `RealHoloUnfolding.holo_cusp_escape_sum_bound`. -/
theorem holo_cusp_cutoff_bound (inp : PublishedAutomorphicInputs) :
    ∃ (L₁ : ℕ) (C C' : ℝ), 6 ≤ L₁ ∧ 0 < C ∧ 0 < C' ∧
      ∀ (f : HoloHeckeCuspForm) (j n₀ : ℕ),
        L₁ ≤ f.ℓ → ((f.ℓ + j : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ 2 →
        ‖∫ x, ((RealPropLift.cuspCutoff n₀ x : ℝ) : ℂ) *
          (f.psiPlusFun j x * star (f.psiPlusFun j x)) ∂liouvilleMeasure‖ ≤
          C * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C') / (2 : ℝ) ^ n₀ := by
  obtain ⟨L_eul, C_eul, C', hLeul6, hCeul_pos, hC'_pos, heuler⟩ := HoloSieveEngine.holo_euler_bound inp
  obtain ⟨L_esc, C_esc, hLesc6, hCesc_pos, hesc⟩ := RealHoloUnfolding.holo_cusp_escape_sum_bound inp
  let L₁ : ℕ := max L_eul (max L_esc 100)
  let C : ℝ := (Real.pi / 4) * C_esc * (C_eul + 1)
  refine ⟨L₁, C, C', le_trans hLeul6 (le_max_left _ _), by positivity, hC'_pos, fun f j n₀ hℓ hj => ?_⟩
  have hℓ_eul : L_eul ≤ f.ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_esc : L_esc ≤ f.ℓ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ)
  have hℓ_100 : (100 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ))
  set D : ℝ := (2 : ℝ) ^ n₀
  have hD : (1 : ℝ) ≤ D := one_le_pow₀ (by norm_num)
  have hD_pos : 0 < D := by positivity
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hlog_ge1 : 1 ≤ Real.log (f.ℓ : ℝ) := by
    have : Real.exp 1 ≤ (f.ℓ : ℝ) := by
      have h1 : Real.exp 1 ≤ 4 := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hp : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        have hhalf : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (f.ℓ : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hll_ge1 : 1 ≤ (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C' := by
    have hnn : 0 ≤ Real.log (Real.log (f.ℓ : ℝ)) := Real.log_nonneg hlog_ge1
    exact Real.one_le_rpow (by linarith) hC'_pos.le
  set B_eul : ℝ := C_eul * Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C'
  have hBeul_nn : 0 ≤ B_eul := by
    have : 0 ≤ Real.log (Real.log (f.ℓ : ℝ)) + 3 := by linarith [Real.log_nonneg hlog_ge1]
    dsimp [B_eul]; positivity
  have hesc_f := hesc f j D B_eul hℓ_esc hj hD hBeul_nn (by
    have h1 := heuler f hℓ_eul; dsimp [B_eul]; linarith)
  have hbound := cusp_cutoff_norm_le_lintegral n₀ (f.psiPlusFun j) ((f.ℓ : ℤ) + (j : ℤ))
    (f.psiPlusFun_smooth j) (f.psiPlusFun_weight j) (f.psiPlusFun_memLp j)
    ((Real.pi ^ 2 / 12) * (C_esc * (B_eul + Real.log (f.ℓ : ℝ)) / D)) (by positivity) ?_
  · refine hbound.trans ?_
    have hBeul_add : B_eul + Real.log (f.ℓ : ℝ) ≤
        (C_eul + 1) * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C') := by
      dsimp only [B_eul]
      nlinarith [hll_ge1, hlog_ge1]
    have hsimp : (3 / Real.pi) * ((Real.pi ^ 2 / 12) * (C_esc * (B_eul + Real.log (f.ℓ : ℝ)) / D)) =
        (Real.pi / 4) * C_esc * (B_eul + Real.log (f.ℓ : ℝ)) / D := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hsimp]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    calc (Real.pi / 4) * C_esc * (B_eul + Real.log (f.ℓ : ℝ))
        ≤ (Real.pi / 4) * C_esc * ((C_eul + 1) * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C')) :=
          mul_le_mul_of_nonneg_left hBeul_add (by positivity)
      _ = C * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C') := by dsimp [C]; ring
  -- Tonelli + `holo_horizontal_parseval` + `x = 4 π n y`!
  let term_y : ℕ → ℝ → ℝ := fun n y =>
    if n = 0 then 0 else
      (f.heckeEig n ^ 2 / (n : ℝ)) *
        (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
        RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)
  have hprof_nn : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → 0 ≤ RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) := by
    intro n y hy
    unfold RealHoloUnfolding.holoProfileSq laguerreDensity laguerreNorm
    have hpos : (0 : ℝ) < (Nat.factorial (j + (2 * f.ℓ - 1)) : ℝ) / (Nat.factorial j : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have h4 : 0 ≤ 4 * Real.pi * ((n : ℝ) * y) := by positivity
    exact mul_nonneg h4 (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h4 _) (Real.exp_pos _).le) (sq_nonneg _)) hpos.le)
  have hmeas_n : ∀ n : ℕ, AEMeasurable (fun y : ℝ => ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)))
      (volume.restrict (Set.Ioi (2 * D))) := fun n => by
    have hcont : ContinuousOn (fun y : ℝ => ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y))) (Set.Ioi (2 * D)) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
      dsimp only [term_y]
      split_ifs
      · simp [continuousOn_const]
      · have hcont_p : Continuous (fun y : ℝ => RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) := by
          unfold RealHoloUnfolding.holoProfileSq laguerreDensity genLaguerre
          refine (continuous_const.mul (continuous_const.mul continuous_id)).mul ?_
          refine (((((continuous_const.mul (continuous_const.mul continuous_id)).pow _).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id)).neg)).mul
            ((continuous_finsetSum _ fun i _ =>
              (continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).neg.pow i)).div_const _).pow 2)).div_const _)
        exact (continuous_const.mul hcont_p).continuousOn.div continuousOn_id
          fun y hy => (lt_trans (by positivity : (0 : ℝ) < 2 * D) hy).ne'
    exact hcont.aemeasurable measurableSet_Ioi
  have hpt_le : ∀ y ∈ Set.Ioi (2 * D),
      ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
        if hy : 0 < y then ‖f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) ≤
      ∑' n : ℕ, ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)) := by
    intro y hy
    have hy_pos : 0 < y := lt_trans (by positivity) hy
    have h1 : (∫ x in (0 : ℝ)..1, if h : 0 < y then ‖f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0) =
        ∑' n : ℕ, term_y n y := by
      simp only [hy_pos, ↓reduceDIte]
      exact RealFourierExpansions.holo_horizontal_parseval inp f j y hy_pos
    rw [h1]
    have hy2 : y ^ (-2 : ℤ) ≤ (2 * D)⁻¹ * y⁻¹ := by
      have hy_eq : y ^ (-2 : ℤ) = y⁻¹ * y⁻¹ := by rw [zpow_neg, zpow_two, mul_inv]
      rw [hy_eq]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (Set.mem_Ioi.mp hy).le) (inv_nonneg.mpr hy_pos.le)
    have hnn_term : ∀ n : ℕ, 0 ≤ term_y n y := fun n => by
      dsimp only [term_y]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (hprof_nn n y hy_pos.le)
    have hle1 : y ^ (-2 : ℤ) * ∑' n : ℕ, term_y n y ≤ ∑' n : ℕ, ((2 * D)⁻¹ * (term_y n y / y)) := by
      have hmul : (2 * D)⁻¹ * y⁻¹ * ∑' n : ℕ, term_y n y = ∑' n : ℕ, ((2 * D)⁻¹ * (term_y n y / y)) := by
        rw [← tsum_mul_left]; congr 1; funext n; ring
      rw [← hmul]; exact mul_le_mul_of_nonneg_right hy2 (tsum_nonneg hnn_term)
    exact (ENNReal.ofReal_le_ofReal hle1).trans
      (ofReal_tsum_le_tsum_ofReal fun n => mul_nonneg (by positivity) (div_nonneg (hnn_term n) hy_pos.le))
  have hterm_int : ∀ n : ℕ,
      (∫⁻ y in Set.Ioi (2 * D), ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y))) =
      ENNReal.ofReal ((Real.pi ^ 2 / 12) * (1 / (D * inp.L_ad_holo f)) *
        (if n = 0 then (0 : ℝ) else
          (f.heckeEig n ^ 2 / (n : ℝ)) *
            ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity (2 * f.ℓ - 1) j x)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, term_y]
    · simp only [hn, ↓reduceIte, term_y]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h4pin_pos : (0 : ℝ) < 4 * Real.pi * (n : ℝ) := by positivity
      have hrew : ∀ y ∈ Set.Ioi (2 * D),
          ENNReal.ofReal ((2 * D)⁻¹ * (((f.heckeEig n ^ 2 / (n : ℝ)) *
            (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
            RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) / y)) =
          ENNReal.ofReal ((Real.pi ^ 2 / 12) * (1 / (D * inp.L_ad_holo f)) * (f.heckeEig n ^ 2 / (n : ℝ))) *
            ENNReal.ofReal ((4 * Real.pi * (n : ℝ)) *
              laguerreDensity (2 * f.ℓ - 1) j ((4 * Real.pi * (n : ℝ)) * y)) := by
        intro y hy
        have hy_pos : 0 < y := lt_trans (by positivity) hy
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold RealHoloUnfolding.holoProfileSq
        have h4 : 4 * Real.pi * ((n : ℝ) * y) = (4 * Real.pi * (n : ℝ)) * y := by ring
        rw [h4]
        field_simp [hy_pos.ne', hD_pos.ne', hL_pos.ne', hn_pos.ne']; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_lag : IntegrableOn (laguerreDensity (2 * f.ℓ - 1) j) (Set.Ioi (0 : ℝ)) volume := by
        by_contra hnot
        have h0 := integral_undef hnot
        have horth := target5_laguerre_exact_moments.2.2.2.1 (2 * f.ℓ - 1) j j
        rw [if_pos rfl] at horth
        have hnp : (0 : ℝ) < laguerreNorm (2 * f.ℓ - 1) j := by
          unfold laguerreNorm; exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have heq : ∫ x in Set.Ioi (0 : ℝ), laguerreDensity (2 * f.ℓ - 1) j x = 1 := by
          have : (fun x => laguerreDensity (2 * f.ℓ - 1) j x) =
              fun x => (x ^ (2 * f.ℓ - 1) * Real.exp (-x) * genLaguerre (2 * f.ℓ - 1) j x *
                genLaguerre (2 * f.ℓ - 1) j x) / laguerreNorm (2 * f.ℓ - 1) j := funext fun x => by
            unfold laguerreDensity; ring
          rw [this, integral_div, horth, div_self hnp.ne']
        rw [heq] at h0; norm_num at h0
      have hlag_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ laguerreDensity (2 * f.ℓ - 1) j x := fun x hx0 => by
        unfold laguerreDensity laguerreNorm
        have hpos : (0 : ℝ) < (Nat.factorial (j + (2 * f.ℓ - 1)) : ℝ) / (Nat.factorial j : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le) (sq_nonneg _)) hpos.le
      have hsub_Ioi : Set.Ioi (8 * Real.pi * (n : ℝ) * D) ⊆ Set.Ioi (0 : ℝ) := fun x hx =>
        lt_trans (by positivity) hx
      have hcomp_eq : ∫ y in Set.Ioi (2 * D), (4 * Real.pi * (n : ℝ)) *
            laguerreDensity (2 * f.ℓ - 1) j ((4 * Real.pi * (n : ℝ)) * y) =
          ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity (2 * f.ℓ - 1) j x := by
        rw [integral_const_mul]
        have h1 := integral_comp_mul_left_Ioi' (laguerreDensity (2 * f.ℓ - 1) j) (2 * D) h4pin_pos
        simp only [smul_eq_mul] at h1
        rw [h1]
        congr 1; congr 1; ring
      have hint_y : IntegrableOn (fun y : ℝ => (4 * Real.pi * (n : ℝ)) *
          laguerreDensity (2 * f.ℓ - 1) j ((4 * Real.pi * (n : ℝ)) * y)) (Set.Ioi (2 * D)) volume := by
        have h1 : Integrable (Set.indicator (Set.Ioi (8 * Real.pi * (n : ℝ) * D)) (laguerreDensity (2 * f.ℓ - 1) j)) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr (hint_lag.mono_set hsub_Ioi)
        have h2 := (h1.comp_mul_left' h4pin_pos.ne').const_mul (4 * Real.pi * (n : ℝ))
        refine h2.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
        have hmem : (4 * Real.pi * (n : ℝ)) * y ∈ Set.Ioi (8 * Real.pi * (n : ℝ) * D) := by
          simp only [Set.mem_Ioi] at hy ⊢; nlinarith
        simp [Set.indicator_of_mem hmem]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
        mul_nonneg h4pin_pos.le (hlag_nn _ (mul_nonneg h4pin_pos.le (lt_trans (by positivity) hy).le))),
        hcomp_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  have hsumm_holo : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      (f.heckeEig n ^ 2 / (n : ℝ)) *
        ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity (2 * f.ℓ - 1) j x) := by
    let α : ℕ := 2 * f.ℓ - 1
    let A_c : ℝ := (4 * ((4 + 1 : ℕ) : ℝ)) ^ (4 : ℕ) * (((j + α + 1 : ℕ) : ℝ) / (8 * Real.pi * D)) ^ (4 : ℕ)
    have hnat3 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℕ))⁻¹) := by
      simpa [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    have hsumm_N : Summable (fun n : ℕ => A_c * ((n : ℝ) ^ (3 : ℕ))⁻¹) := hnat3.mul_left A_c
    refine Summable.of_nonneg_of_le (fun n => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx => by
          unfold laguerreDensity laguerreNorm
          have hpos : (0 : ℝ) < (Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ) :=
            div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
          exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (lt_trans (by positivity) hx).le _)
            (Real.exp_pos _).le) (sq_nonneg _)) hpos.le))
      (fun n => ?_) hsumm_N
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, Nat.cast_zero]; positivity
    · simp only [hn, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdel : f.heckeEig n ^ 2 / (n : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have h1 := deligne_heckeEig_le_self inp f n hn1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        calc f.heckeEig n ^ 2 ≤ (n : ℝ) ^ 2 := h2
          _ = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
      have hmk := (target5_laguerre_exact_moments.2.2.2.2.2.2.2 α j 4 (8 * Real.pi * (n : ℝ) * D)
        (by dsimp [α]; have := f.hℓ; omega) (by omega) (by positivity)).2
      have hdiv_eq : ((j + α + 1 : ℕ) : ℝ) / (8 * Real.pi * (n : ℝ) * D) =
          (((j + α + 1 : ℕ) : ℝ) / (8 * Real.pi * D)) * (n : ℝ)⁻¹ := by
        field_simp [hn_pos.ne', hD_pos.ne', Real.pi_ne_zero]
      have hpow_eq : (((j + α + 1 : ℕ) : ℝ) / (8 * Real.pi * (n : ℝ) * D)) ^ (4 : ℕ) =
          (((j + α + 1 : ℕ) : ℝ) / (8 * Real.pi * D)) ^ (4 : ℕ) * ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
        rw [hdiv_eq, mul_pow, inv_pow]
      rw [hpow_eq] at hmk
      calc (f.heckeEig n ^ 2 / (n : ℝ)) *
              ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity (2 * f.ℓ - 1) j x
          ≤ (n : ℝ) * ((4 * ((4 + 1 : ℕ) : ℝ)) ^ (4 : ℕ) *
              ((((j + α + 1 : ℕ) : ℝ) / (8 * Real.pi * D)) ^ (4 : ℕ) * ((n : ℝ) ^ (4 : ℕ))⁻¹)) :=
            mul_le_mul hdel hmk (setIntegral_nonneg measurableSet_Ioi fun x hx => by
              unfold laguerreDensity laguerreNorm
              have hpos : (0 : ℝ) < (Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ) :=
                div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
              exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (lt_trans (by positivity) hx).le _)
                (Real.exp_pos _).le) (sq_nonneg _)) hpos.le) hn_pos.le
        _ = A_c * ((n : ℝ) ^ (3 : ℕ))⁻¹ := by
            dsimp only [A_c]; field_simp [hn_pos.ne']
  calc ∫⁻ y in Set.Ioi (2 * D),
        ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0)
      ≤ ∫⁻ y in Set.Ioi (2 * D), ∑' n : ℕ, ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt_le)
    _ = ∑' n : ℕ, ∫⁻ y in Set.Ioi (2 * D), ENNReal.ofReal ((2 * D)⁻¹ * (term_y n y / y)) :=
        lintegral_tsum hmeas_n
    _ = ∑' n : ℕ, ENNReal.ofReal ((Real.pi ^ 2 / 12) * (1 / (D * inp.L_ad_holo f)) *
          (if n = 0 then (0 : ℝ) else
            (f.heckeEig n ^ 2 / (n : ℝ)) *
              ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity (2 * f.ℓ - 1) j x)) := by
        simp_rw [hterm_int]
    _ = ENNReal.ofReal ((Real.pi ^ 2 / 12) * ((1 / (D * inp.L_ad_holo f)) *
          ∑' n : ℕ, if n = 0 then (0 : ℝ) else
            (f.heckeEig n ^ 2 / (n : ℝ)) *
              ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity (2 * f.ℓ - 1) j x)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun x hx => by
              unfold laguerreDensity laguerreNorm
              have hpos : (0 : ℝ) < (Nat.factorial (j + (2 * f.ℓ - 1)) : ℝ) / (Nat.factorial j : ℝ) :=
                div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
              exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (lt_trans (by positivity) hx).le _)
                (Real.exp_pos _).le) (sq_nonneg _)) hpos.le)))
          (hsumm_holo.mul_left _), tsum_mul_left, mul_assoc]
    _ ≤ ENNReal.ofReal ((Real.pi ^ 2 / 12) * (C_esc * (B_eul + Real.log (f.ℓ : ℝ)) / D)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hesc_f (by positivity))

/-! ### 4. General-Scale `Y` Unfolding Engine (`maass_unfold_from_lift` & `holo_unfold_from_lift`) -/

private lemma paperInner_mulOp_eq_integral {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    {u v : PhaseSpaceX → ℂ} (hu : MemLp u 2 liouvilleMeasure) (hv : MemLp v 2 liouvilleMeasure) :
    paperInner (mulOp F (hu.toLp u)) (hv.toLp v) =
      ∫ x, F.toFun x * u x * star (v x) ∂liouvilleMeasure := by
  unfold paperInner
  rw [L2.inner_def]
  have hmul_ae : (mulOp F (hu.toLp u) : PhaseSpaceX → ℂ) =ᵐ[liouvilleMeasure]
      fun x => F.toFun x * (hu.toLp u) x := by
    unfold mulOp mulOpBounded
    exact MemLp.coeFn_toLp (mul_memLp_of_bdd F.toFun F.continuous_toFun.aestronglyMeasurable
      (max 0 (sSup (Set.range fun x : PhaseSpaceX => ‖F.toFun x‖))) (le_max_left _ _)
      (fun x => le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _)) (hu.toLp u))
  refine integral_congr_ae ?_
  filter_upwards [hmul_ae, hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2 h3
  rw [RCLike.inner_apply, h1, h2, h3]
  simp only [starRingEnd_apply]

/-- `L²` strip-covering bound on `(0, 1) × [a * Y, b * Y]` from `RealPropLift.strip_covering_bound`:
    for any smooth weight-`k` unit-norm `u ∈ L²(X)`,
    `∫ y in [a*Y, b*Y], y⁻² ∫ x in 0..1, ‖u(x, y, 0)‖² ≤ (π / 3) * max 1 (4 / a) * (1 + Y⁻¹)`. -/
private lemma strip_L2_bound {a b Y : ℝ} (ha : 0 < a) (hab : a < b) (hY : 0 < Y)
    (u : PhaseSpaceX → ℂ) (k : ℤ) (hu_sm : IsSmoothOnX u) (hu_wt : HasWeight k u)
    (hu_lp : MemLp u 2 liouvilleMeasure) (hu_norm : ‖hu_lp.toLp u‖ = 1) :
    ∫ y in Set.Icc (a * Y) (b * Y),
      y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
        (if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) ≤
      (Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hnorm_wt : ∀ (z : ℍ) (θ : ℝ), ‖u (projX (iwasawaRaw z θ))‖ = ‖u (projX (iwasawaRaw z 0))‖ := by
    intro z θ
    rw [projX_iwasawaRaw_rotKG z θ, hu_wt, norm_mul]
    have hexp : ‖Complex.exp (2 * (k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : 2 * (k : ℂ) * (θ : ℂ) * Complex.I = (((2 * (k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  let gH : ℍ → ℝ := fun z => ‖u (projX (iwasawaRaw z 0))‖ ^ 2
  have hgH_inv : ∀ (γ : LatticeGamma) (z : ℍ), gH (RealPropLift.pslSmul γ z) = gH z := by
    intro γ z
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    dsimp only [gH]
    rw [RealPropLift.pslSmul_mk]
    have h1 : projX (iwasawaRaw (slZToSLR A • z) (RealPropLift.iwasawaAngle (slZToSLR A) z)) =
        projX (iwasawaRaw z 0) := by
      have h2 := RealPropLift.toG_mul_iwasawaRaw (slZToSLR A) z 0
      rw [add_zero] at h2
      rw [← h2]
      exact Quot.sound ⟨(QuotientGroup.mk A)⁻¹, by
        change gammaToG (QuotientGroup.mk A)⁻¹ * (gammaToG (QuotientGroup.mk A) * iwasawaRaw z 0) = _
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    have h3 := hnorm_wt (slZToSLR A • z) (RealPropLift.iwasawaAngle (slZToSLR A) z)
    change ‖u (projX (iwasawaRaw (slZToSLR A • z) 0))‖ ^ 2 = _
    rw [← h3, h1]
  have hgH_cont : Continuous gH := by
    have h1 := (RealSpectralBridge.isSmoothOnX_continuous u hu_sm).comp
      (continuous_projX_iwasawaG.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℍ => (0 : AddCircle Real.pi))))
    exact h1.norm.pow 2
  -- Step 1: `∫⁻ z in fdo, ENNReal.ofReal (gH z) ∂volume = ENNReal.ofReal (π / 3)` from `‖hu_lp.toLp u‖ = 1`!
  have hfdo_norm : ∫⁻ z in ModularGroup.fdo, ENNReal.ofReal (gH z) ∂volume = ENNReal.ofReal (Real.pi / 3) := by
    have hu_sq_int : Integrable (fun x => ‖u x‖ ^ 2) liouvilleMeasure := integrable_norm_sq_of_memLp hu_lp
    have hsq1 : ∫ x, ‖u x‖ ^ 2 ∂liouvilleMeasure = 1 := by
      have h1 := congr_arg (fun r : ℝ => r ^ 2) hu_norm
      rw [one_pow] at h1
      have h2 : ‖hu_lp.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂liouvilleMeasure := by
        have hin : (inner ℂ (hu_lp.toLp u) (hu_lp.toLp u)).re = ‖hu_lp.toLp u‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← hin, L2.inner_def]
        have hre : (∫ x, inner ℂ ((hu_lp.toLp u) x) ((hu_lp.toLp u) x) ∂liouvilleMeasure) =
            ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂liouvilleMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hu_lp.coeFn_toLp] with x hx
          rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hre, show (fun x => ((‖u x‖ ^ 2 : ℝ) : ℂ)) = fun x => Complex.ofRealCLM (‖u x‖ ^ 2) from rfl,
          Complex.ofRealCLM.integral_comp_comm hu_sq_int]
        rfl
      linarith
    have hlin_X : ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂liouvilleMeasure = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hu_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        hsq1, ENNReal.ofReal_one]
    unfold liouvilleMeasure at hlin_X
    rw [lintegral_map (f := fun x => ENNReal.ofReal (‖u x‖ ^ 2))
      (ENNReal.measurable_ofReal.comp ((RealSpectralBridge.isSmoothOnX_continuous u hu_sm).norm.pow 2).measurable)
      continuous_projX_iwasawaG.measurable] at hlin_X
    unfold fdMeasure baseMeasureY at hlin_X
    have hmeas_p : Measurable (fun p : ℍ × AddCircle Real.pi => ENNReal.ofReal (‖u (projX (iwasawaG p.1 p.2))‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((RealSpectralBridge.isSmoothOnX_continuous u hu_sm).norm.pow 2).comp
        continuous_projX_iwasawaG).measurable
    rw [lintegral_prod _ hmeas_p.aemeasurable, lintegral_smul_measure, smul_eq_mul] at hlin_X
    have hinner : ∀ z : ℍ, (∫⁻ θ : AddCircle Real.pi, ENNReal.ofReal (‖u (projX (iwasawaG z θ))‖ ^ 2)
        ∂AddCircle.haarAddCircle) = ENNReal.ofReal (gH z) := fun z => by
      have heq : (fun θ : AddCircle Real.pi => ENNReal.ofReal (‖u (projX (iwasawaG z θ))‖ ^ 2)) =
          fun _ => ENNReal.ofReal (gH z) := funext fun θ => Quotient.inductionOn' θ fun t => by
        dsimp only [gH]; congr 2; exact hnorm_wt z t
      rw [heq, lintegral_const]; simp
    simp_rw [hinner] at hlin_X
    have hmul := congr_arg (ENNReal.ofReal (Real.pi / 3) * ·) hlin_X
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.pi / 3)] at hmul
    have hcan : (Real.pi / 3) * (3 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hcan, ENNReal.ofReal_one, one_mul, mul_one] at hmul
    exact hmul
  -- Step 2: Strip `S_strip = {z | 0 < z.re < 1 ∧ a*Y ≤ z.im ≤ b*Y}` is covered a.e. by finite `S_γ` from `finite_overlap_box`!
  let S_strip : Set ℍ := {z : ℍ | 0 < z.re ∧ z.re < 1 ∧ a * Y ≤ z.im ∧ z.im ≤ b * Y}
  have hS_strip_meas : MeasurableSet S_strip :=
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).measurableSet.inter
      ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).measurableSet.inter
        ((isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet.inter
          (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet))
  have hS_fin := RealPropLift.finite_overlap_box 1 (a * Y) (b * Y) zero_lt_one (mul_pos ha hY)
  let S_γ : Finset LatticeGamma := hS_fin.toFinset
  have hpsl_mp : ∀ γ : LatticeGamma, MeasurePreserving (RealPropLift.pslSmul γ) (volume : Measure ℍ) (volume : Measure ℍ) := by
    intro γ
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    have heq : RealPropLift.pslSmul (QuotientGroup.mk A) = fun z : ℍ => ((A : GL (Fin 2) ℝ)) • z :=
      funext fun z => RealPropLift.pslSmul_mk A z
    rw [heq]; exact MeasureTheory.measurePreserving_smul (A : GL (Fin 2) ℝ) (volume : Measure ℍ)
  have hpsl_cont : ∀ γ : LatticeGamma, Continuous (RealPropLift.pslSmul γ) := by
    intro γ
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have heq : (fun z : ℍ => ((RealPropLift.pslSmul (QuotientGroup.mk A) z : ℍ) : ℂ)) =
        fun z : ℍ =>
          (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
          (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
      funext z; rw [RealPropLift.pslSmul_mk, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [eq_intCast, Complex.ofReal_intCast]
    change Continuous (fun z : ℍ => ((RealPropLift.pslSmul (QuotientGroup.mk A) z : ℍ) : ℂ))
    rw [heq]
    refine Continuous.div ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const) fun z => ?_
    have hpos := UpperHalfPlane.normSq_denom_pos (A : GL (Fin 2) ℝ) z.im_ne_zero
    intro h0; have : UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z = 0 := by
      simpa [UpperHalfPlane.denom, eq_intCast, Complex.ofReal_intCast] using h0
    rw [this, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hstrip_le_fdo : (∫⁻ w in S_strip, ENNReal.ofReal (gH w) ∂volume) ≤
      ENNReal.ofReal ((Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹)) := by
    have hcov_ae : ∀ᵐ w : ℍ ∂(volume : Measure ℍ),
        w ∈ S_strip → w ∈ ⋃ γ ∈ S_γ, RealPropLift.pslSmul γ '' ModularGroup.fdo := by
      have hcnt : Countable LatticeGamma := by
        have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
          Function.Injective.countable
            (f := fun M : Matrix (Fin 2) (Fin 2) ℤ => (M 0 0, M 0 1, M 1 0, M 1 1))
            fun M₁ M₂ h => by ext i j; fin_cases i <;> fin_cases j <;> simp_all
        have : Countable SL(2, ℤ) := Subtype.countable
        exact Quotient.countable
      have hnull : (volume : Measure ℍ) (⋃ γ : LatticeGamma, RealPropLift.pslSmul γ '' (ModularGroup.fd \ ModularGroup.fdo)) = 0 := by
        refine measure_iUnion_null fun γ => ?_
        have himg : RealPropLift.pslSmul γ '' (ModularGroup.fd \ ModularGroup.fdo) =
            RealPropLift.pslSmul γ⁻¹ ⁻¹' (ModularGroup.fd \ ModularGroup.fdo) := by
          ext w; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one] using hz
          · intro hw; exact ⟨RealPropLift.pslSmul γ⁻¹ w, hw, by rw [← RealPropLift.pslSmul_mul, mul_inv_cancel, RealPropLift.pslSmul_one]⟩
        rw [himg, (hpsl_mp γ⁻¹).measure_preimage
          (ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet).nullMeasurableSet,
          RealPropLift.volume_fd_diff_fdo]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw hwS
      obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd w
      let γ : LatticeGamma := (QuotientGroup.mk A)⁻¹
      set z₀ : ℍ := RealPropLift.pslSmul (QuotientGroup.mk A) w
      have hz₀_fd : z₀ ∈ ModularGroup.fd := by simpa [z₀, RealPropLift.pslSmul_mk] using hA
      have hγz₀ : RealPropLift.pslSmul γ z₀ = w := by
        dsimp only [γ, z₀]; rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
      have hz₀_fdo : z₀ ∈ ModularGroup.fdo := by
        by_contra hnot; exact hw (Set.mem_iUnion.mpr ⟨γ, z₀, ⟨hz₀_fd, hnot⟩, hγz₀⟩)
      have hγS : γ ∈ S_γ := hS_fin.mem_toFinset.mpr ⟨z₀, hz₀_fd, by
        rw [hγz₀]; exact ⟨abs_le.mpr ⟨by linarith [hwS.1], hwS.2.1.le⟩, hwS.2.2.1, hwS.2.2.2⟩⟩
      exact Set.mem_biUnion hγS ⟨z₀, hz₀_fdo, hγz₀⟩
    have hdisj : Pairwise fun γ₁ γ₂ : LatticeGamma =>
        Disjoint (RealPropLift.pslSmul γ₁ '' ModularGroup.fdo) (RealPropLift.pslSmul γ₂ '' ModularGroup.fdo) := by
      intro γ₁ γ₂ hne
      rw [Set.disjoint_left]
      rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      obtain ⟨A₁, rfl⟩ := QuotientGroup.mk_surjective γ₁
      obtain ⟨A₂, rfl⟩ := QuotientGroup.mk_surjective γ₂
      have hsmul : (A₂⁻¹ * A₁) • z₁ = z₂ := by
        rw [mul_smul, inv_smul_eq_iff]; simpa [RealPropLift.pslSmul_mk] using hEq.symm
      have h1 := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz₁ (hsmul.symm ▸ hz₂)
      apply hne; rw [QuotientGroup.eq]
      rcases h1 with h | h
      · have : A₁⁻¹ * A₂ = 1 := by simpa [mul_inv_rev] using congr_arg Inv.inv h
        rw [this]; exact Subgroup.one_mem _
      · have : A₁⁻¹ * A₂ = -1 := by simpa [mul_inv_rev, inv_neg] using congr_arg Inv.inv h
        rw [this]; exact Subgroup.mem_center_iff.mpr fun g => by simp
    have hterm_eq : ∀ γ ∈ S_γ,
        (∫⁻ w in RealPropLift.pslSmul γ '' ModularGroup.fdo,
          S_strip.indicator (fun w => ENNReal.ofReal (gH w)) w ∂volume) =
        ∫⁻ z in ModularGroup.fdo,
          (S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z)) * ENNReal.ofReal (gH z) ∂volume := by
      intro γ _
      let he : ℍ ≃ₜ ℍ :=
        { toFun := RealPropLift.pslSmul γ
          invFun := RealPropLift.pslSmul γ⁻¹
          left_inv := fun z => by rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
          right_inv := fun z => by rw [← RealPropLift.pslSmul_mul, mul_inv_cancel, RealPropLift.pslSmul_one]
          continuous_toFun := hpsl_cont γ
          continuous_invFun := hpsl_cont γ⁻¹ }
      rw [← (hpsl_mp γ).setLIntegral_comp_emb he.measurableEmbedding _ ModularGroup.fdo]
      refine setLIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ => ?_
      change S_strip.indicator (fun w => ENNReal.ofReal (gH w)) (RealPropLift.pslSmul γ z) = _
      by_cases hmem : RealPropLift.pslSmul γ z ∈ S_strip
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul, hgH_inv]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
    have hcount : ∀ z : ℍ,
        (∑ γ ∈ S_γ, S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z)) ≤
          ENNReal.ofReal (max 1 (4 / a) * (1 + Y⁻¹)) := by
      intro z
      classical
      let T_z : Finset LatticeGamma := S_γ.filter fun γ => RealPropLift.pslSmul γ z ∈ S_strip
      have hsum_card : (∑ γ ∈ S_γ, S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z)) =
          (T_z.card : ENNReal) := by
        simp only [Set.indicator_apply, T_z]
        rw [Finset.sum_boole]
      rw [hsum_card]
      obtain ⟨hfin_c, hcard_c⟩ := (RealPropLift.strip_covering_bound a b Y ha hab hY).2.1 z
      have hinj : Set.InjOn RealPropLift.toGammaInfCoset (T_z : Set LatticeGamma) := by
        intro γ₁ h₁ γ₂ h₂ heq
        have hm1 : RealPropLift.pslSmul γ₁ z ∈ S_strip := (Finset.mem_filter.mp h₁).2
        have hm2 : RealPropLift.pslSmul γ₂ z ∈ S_strip := (Finset.mem_filter.mp h₂).2
        have heqv : Relation.EqvGen RealPropLift.gammaInfRel γ₁ γ₂ := Quot.eq.mp heq
        have hex_n : ∃ n : ℤ, RealPropLift.gammaT n * γ₁ = γ₂ := by
          clear heq hm1 hm2 h₁ h₂
          induction heqv with
          | rel _ _ hr => exact hr
          | refl _ => exact ⟨0, by simp [RealPropLift.gammaT]⟩
          | symm _ _ _ ih =>
            rcases ih with ⟨n, hn⟩
            refine ⟨-n, ?_⟩
            rw [← hn, ← mul_assoc]
            have hT : RealPropLift.gammaT (-n) * RealPropLift.gammaT n = 1 := by
              unfold RealPropLift.gammaT; rw [← QuotientGroup.mk_mul, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
            rw [hT, one_mul]
          | trans _ _ _ _ _ ih1 ih2 =>
            rcases ih1 with ⟨n₁, h1⟩; rcases ih2 with ⟨n₂, h2⟩
            refine ⟨n₂ + n₁, ?_⟩
            have hT : RealPropLift.gammaT (n₂ + n₁) = RealPropLift.gammaT n₂ * RealPropLift.gammaT n₁ := by
              unfold RealPropLift.gammaT; rw [← QuotientGroup.mk_mul, zpow_add]
            rw [hT, mul_assoc, h1, h2]
        rcases hex_n with ⟨n, hn⟩
        have hre_shift : (RealPropLift.pslSmul γ₂ z).re = (RealPropLift.pslSmul γ₁ z).re + (n : ℝ) := by
          rw [← hn, RealPropLift.pslSmul_mul]
          exact T_zpow_smul_re (RealPropLift.pslSmul γ₁ z) n
        have hn0 : n = 0 := by
          have h1 : -1 < (n : ℝ) := by linarith [hm1.1, hm1.2.1, hm2.1, hm2.2.1, hre_shift]
          have h2 : (n : ℝ) < 1 := by linarith [hm1.1, hm1.2.1, hm2.1, hm2.2.1, hre_shift]
          have h1Z : (-1 : ℤ) < n := by exact_mod_cast h1
          have h2Z : n < (1 : ℤ) := by exact_mod_cast h2
          omega
        rw [← hn, hn0]; simp [RealPropLift.gammaT]
      have hmaps : (T_z.image RealPropLift.toGammaInfCoset : Set RealPropLift.GammaInfCoset) ⊆
          {c : RealPropLift.GammaInfCoset | RealPropLift.cosetIm c z ∈ Set.Icc (a * Y) (b * Y)} := by
        rintro c hc
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨γ, hγ, rfl⟩
        have hm := (Finset.mem_filter.mp hγ).2
        exact ⟨hm.2.2.1, hm.2.2.2⟩
      have hcard_le : T_z.card ≤ ({c : RealPropLift.GammaInfCoset | RealPropLift.cosetIm c z ∈ Set.Icc (a * Y) (b * Y)}).ncard := by
        rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hmaps hfin_c
      have hreal : (T_z.card : ℝ) ≤ max 1 (4 / a) * (1 + Y⁻¹) :=
        (Nat.cast_le.mpr hcard_le).trans hcard_c
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hreal
    have hmeas_img : ∀ γ ∈ S_γ, MeasurableSet (RealPropLift.pslSmul γ '' ModularGroup.fdo) := fun γ _ => by
      have himg : RealPropLift.pslSmul γ '' ModularGroup.fdo = RealPropLift.pslSmul γ⁻¹ ⁻¹' ModularGroup.fdo := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one] using hz
        · intro hw; exact ⟨RealPropLift.pslSmul γ⁻¹ w, hw, by rw [← RealPropLift.pslSmul_mul, mul_inv_cancel, RealPropLift.pslSmul_one]⟩
      rw [himg]; exact (hpsl_mp γ⁻¹).measurable ModularGroup.isOpen_fdo.measurableSet
    calc ∫⁻ w in S_strip, ENNReal.ofReal (gH w) ∂volume
        = ∫⁻ w, S_strip.indicator (fun w => ENNReal.ofReal (gH w)) w ∂volume :=
          (lintegral_indicator hS_strip_meas _).symm
      _ = ∫⁻ w in ⋃ γ ∈ S_γ, RealPropLift.pslSmul γ '' ModularGroup.fdo,
            S_strip.indicator (fun w => ENNReal.ofReal (gH w)) w ∂volume := by
          rw [← lintegral_indicator (Finset.measurableSet_biUnion S_γ hmeas_img)]
          refine lintegral_congr_ae ?_
          filter_upwards [hcov_ae] with w hw
          by_cases hwS : w ∈ S_strip
          · rw [Set.indicator_of_mem (hw hwS)]
          · rw [Set.indicator_of_notMem hwS]
            by_cases hwU : w ∈ ⋃ γ ∈ S_γ, RealPropLift.pslSmul γ '' ModularGroup.fdo
            · rw [Set.indicator_of_mem hwU, Set.indicator_of_notMem hwS]
            · rw [Set.indicator_of_notMem hwU]
      _ = ∑ γ ∈ S_γ, ∫⁻ w in RealPropLift.pslSmul γ '' ModularGroup.fdo,
            S_strip.indicator (fun w => ENNReal.ofReal (gH w)) w ∂volume :=
          lintegral_biUnion_finset (fun γ₁ _ γ₂ _ hne => hdisj hne) hmeas_img _
      _ = ∑ γ ∈ S_γ, ∫⁻ z in ModularGroup.fdo,
            (S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z)) * ENNReal.ofReal (gH z) ∂volume :=
          Finset.sum_congr rfl hterm_eq
      _ = ∫⁻ z in ModularGroup.fdo,
            (∑ γ ∈ S_γ, S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z)) *
              ENNReal.ofReal (gH z) ∂volume := by
          have hrew : (fun z : ℍ => (∑ γ ∈ S_γ, S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z)) *
              ENNReal.ofReal (gH z)) =
              fun z => ∑ γ ∈ S_γ, S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z) * ENNReal.ofReal (gH z) :=
            funext fun _ => Finset.sum_mul _ _ _
          rw [hrew]
          exact (lintegral_finsetSum S_γ
            (f := fun γ z => S_strip.indicator (fun _ => (1 : ENNReal)) (RealPropLift.pslSmul γ z) * ENNReal.ofReal (gH z))
            fun γ _ => ((measurable_const.indicator hS_strip_meas).comp (hpsl_cont γ).measurable).mul
              (ENNReal.measurable_ofReal.comp hgH_cont.measurable)).symm
      _ ≤ ∫⁻ z in ModularGroup.fdo,
            ENNReal.ofReal (max 1 (4 / a) * (1 + Y⁻¹)) * ENNReal.ofReal (gH z) ∂volume :=
          lintegral_mono fun z => mul_le_mul_of_nonneg_right (hcount z) bot_le
      _ = ENNReal.ofReal (max 1 (4 / a) * (1 + Y⁻¹)) * ∫⁻ z in ModularGroup.fdo, ENNReal.ofReal (gH z) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹)) := by
          rw [hfdo_norm, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Step 3: Identify `∫⁻ w in S_strip, ENNReal.ofReal (gH w)` with `ENNReal.ofReal (∫ y in Icc (a*Y) (b*Y), ...)`!
  have hcoord_eq : (∫⁻ w in S_strip, ENNReal.ofReal (gH w) ∂volume) =
      ENNReal.ofReal (∫ y in Set.Icc (a * Y) (b * Y),
        y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          (if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0)) := by
    let S_R : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (a * Y) (b * Y)
    have hS_img : Complex.measurableEquivRealProd '' (((↑) : ℍ → ℂ) '' S_strip) = S_R := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, S_strip, S_R, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo, Set.mem_Icc,
        Complex.measurableEquivRealProd_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨c, ⟨z, ⟨hx1, hx2, hy1, hy2⟩, rfl⟩, rfl, rfl⟩; exact ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
        exact ⟨(⟨⟨x, y⟩, lt_of_lt_of_le (mul_pos ha hY) hy1⟩ : ℍ),
          ⟨⟨⟨x, y⟩, lt_of_lt_of_le (mul_pos ha hY) hy1⟩, ⟨hx1, hx2, hy1, hy2⟩, rfl⟩, rfl, rfl⟩
    rw [UpperHalfPlane.volume_def, restrict_withDensity hS_strip_meas,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)]
    swap
    · exact Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top
    have hmp_coe : MeasurePreserving UpperHalfPlane.coe
        ((volume : Measure ℂ).comap UpperHalfPlane.coe)
        ((volume : Measure ℂ).restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    let gR : ℝ × ℝ → ℝ := fun p =>
      if hy : 0 < p.2 then p.2 ^ (-2 : ℤ) * ‖u (projX (iwasawaRaw ⟨⟨p.1, p.2⟩, hy⟩ 0))‖ ^ 2 else 0
    have hgR_cont : ContinuousOn gR (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (a * Y) (b * Y)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (-2 : ℤ) * ‖iwasawaPullback u (p.1, p.2, 0)‖ ^ 2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (a * Y) (b * Y)) := by
        refine ContinuousOn.mul (ContinuousOn.zpow₀ continuous_snd.continuousOn (-2 : ℤ) fun p hp =>
          Or.inl (lt_of_lt_of_le (mul_pos ha hY) hp.2.1).ne') ?_
        exact (hu_sm.continuousOn.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          fun p hp => lt_of_lt_of_le (mul_pos ha hY) hp.2.1).norm.pow 2
      exact h1.congr fun p hp => by
        have hp_pos : 0 < p.2 := lt_of_lt_of_le (mul_pos ha hY) hp.2.1
        simp [gR, iwasawaPullback, hp_pos]
    let wC : ℂ → ENNReal := fun c => ENNReal.ofReal (gR (c.re, c.im))
    trans (∫⁻ z in S_strip, wC (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe))
    · refine setLIntegral_congr_fun hS_strip_meas fun z _ => ?_
      dsimp only [wC, gR, gH, Pi.mul_apply]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      have hz_eq : (⟨⟨z.re, z.im⟩, z.im_pos⟩ : ℍ) = z := by apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
      simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, z.im_pos, ↓reduceDIte, hz_eq,
        NNReal.coe_pow, NNReal.coe_mk, NNReal.coe_inv, one_div, inv_pow, zpow_neg, zpow_two]
      congr 1; ring
    have h2 : ∫⁻ z in S_strip, wC (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe) =
        ∫⁻ c in ((↑) : ℍ → ℂ) '' S_strip, wC c ∂volume := by
      have := hmp_coe.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe wC S_strip
      rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at this
      exact this
    rw [h2]
    have h3 : ∫⁻ c in ((↑) : ℍ → ℂ) '' S_strip, wC c ∂volume =
        ∫⁻ p in S_R, ENNReal.ofReal (gR p) ∂(volume : Measure (ℝ × ℝ)) := by
      rw [← hS_img]
      exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gR p)) (((↑) : ℍ → ℂ) '' S_strip)
    rw [h3, Measure.volume_eq_prod ℝ ℝ]
    have hgR_aem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (gR p))
        ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) |>.prod ((volume : Measure ℝ).restrict (Set.Icc (a * Y) (b * Y)))) := by
      rw [Measure.prod_restrict]
      exact (ENNReal.continuous_ofReal.comp_continuousOn (hgR_cont.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl))).aemeasurable
        (measurableSet_Ioo.prod measurableSet_Icc)
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hgR_aem]
    have hinner_eq : ∀ y ∈ Set.Icc (a * Y) (b * Y),
        (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (gR (x, y))) =
        ENNReal.ofReal (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY) hy.1
      have hgx : ContinuousOn (fun x : ℝ => gR (x, y)) (Set.Icc 0 1) :=
        hgR_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, hy⟩
      rw [← ofReal_integral_eq_lintegral_ofReal (hgx.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (Filter.Eventually.of_forall fun x => by dsimp [gR]; split_ifs <;> positivity),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      congr 1
      have hpull : (fun x : ℝ => gR (x, y)) = fun x => y ^ (-2 : ℤ) *
          (if hy' : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy'⟩ 0))‖ ^ 2 else 0) := by
        funext x; simp [gR, hy_pos]
      rw [hpull, intervalIntegral.integral_const_mul]
    rw [setLIntegral_congr_fun measurableSet_Icc hinner_eq]
    have hy_cont : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
        if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) (Set.Icc (a * Y) (b * Y)) := by
      have heq_fn : ∀ y ∈ Set.Icc (a * Y) (b * Y),
          (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) =
          y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖iwasawaPullback u (x, max (a * Y) y, 0)‖ ^ 2 := fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY) hy.1
        congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
        simp [iwasawaPullback, hy_pos, max_eq_right hy.1]
      refine ContinuousOn.congr ?_ heq_fn
      refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy =>
        Or.inl (lt_of_lt_of_le (mul_pos ha hY) hy.1).ne') ?_
      have hg_c : Continuous (Function.uncurry fun (y x : ℝ) => ‖iwasawaPullback u (x, max (a * Y) y, 0)‖ ^ 2) := by
        have h1 : ContinuousOn (iwasawaPullback u) {p : ℝ × ℝ × ℝ | 0 < p.2.1} := hu_sm.continuousOn
        have hm : Continuous (fun p : ℝ × ℝ => (p.2, max (a * Y) p.1, (0 : ℝ))) :=
          continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)
        exact (continuousOn_univ.mp (h1.comp hm.continuousOn fun p _ =>
          lt_of_lt_of_le (mul_pos ha hY) (le_max_left _ _))).norm.pow 2
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_c 0 1).continuousOn
    rw [← ofReal_integral_eq_lintegral_ofReal hy_cont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy =>
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun x _ => by split_ifs <;> positivity))]
  rw [hcoord_eq] at hstrip_le_fdo
  have hnn_lhs : 0 ≤ ∫ y in Set.Icc (a * Y) (b * Y),
      y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
        if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0 :=
    setIntegral_nonneg measurableSet_Icc fun y hy =>
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun x _ => by split_ifs <;> positivity)
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hstrip_le_fdo
  rwa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal (by positivity)] at h1

set_option maxHeartbeats 800000 in
/-- Elementary tail & full sum bounds for `(q + |h|)⁻²` (`1 ≤ q`) over `h ∈ ℤ`:
    `∑_{h ≠ 0} (q + |h|)⁻² ≤ 4 / q` and `∑_{|h| > H} (q + |h|)⁻² ≤ 4 / H`. -/
private lemma sum_int_q_add_abs_sq_bounds (q H : ℝ) (hq : 1 ≤ q) (hH : 1 ≤ H) :
    Summable (fun h : ℤ => (q + |(h : ℝ)|) ^ (-2 : ℤ)) ∧
    (∑' h : ℤ, if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) ≤ 4 / q ∧
    (∑' h : ℤ, if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) ≤ 4 / H := by
  have hq_pos : 0 < q := by linarith
  have hnat_1 : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
      simpa [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr h0
    exact h1.congr fun n => by push_cast; ring_nf
  have hnat_q : Summable (fun n : ℕ => ((q + (n : ℝ)) ^ 2)⁻¹) :=
    hnat_1.of_nonneg_of_le (fun _ => by positivity) fun n =>
      inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hZ_sum : Summable (fun h : ℤ => (q + |(h : ℝ)|) ^ (-2 : ℤ)) :=
    summable_int_of_nat
      (hnat_q.congr fun n => by simp [zpow_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
      (((summable_nat_add_iff 1).mpr hnat_q).congr fun n => by
        simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), zpow_neg, zpow_two]
        push_cast; ring_nf)
  have htele_q : ∀ (r : ℝ) (N : ℕ), 1 ≤ r → 1 ≤ N →
      (∑' n : ℕ, if n < N then (0 : ℝ) else ((r + (n : ℝ)) ^ 2)⁻¹) ≤ 1 / (r + (N : ℝ) - 1) := by
    intro r N hr hN
    refine Real.tsum_le_of_sum_le (fun n => by split_ifs <;> positivity) fun s => ?_
    let K : ℕ := max N (s.sup id + 1)
    have hs_sub : s ⊆ Finset.range K := fun n hn =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) (le_max_right _ _))
    have hpt : ∀ n : ℕ, (if n < N then (0 : ℝ) else ((r + (n : ℝ)) ^ 2)⁻¹) ≤
        if n < N then 0 else (1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ))) := fun n => by
      split_ifs with hlt
      · exact le_rfl
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hd1 : 0 < r + (n : ℝ) - 1 := by linarith
        have hd2 : 0 < r + (n : ℝ) := by linarith
        have hdiff : 1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ)) = ((r + (n : ℝ) - 1) * (r + (n : ℝ)))⁻¹ := by
          field_simp [hd1.ne', hd2.ne']; ring
        rw [hdiff]
        exact inv_anti₀ (by positivity) (by nlinarith)
    calc ∑ n ∈ s, (if n < N then (0 : ℝ) else ((r + (n : ℝ)) ^ 2)⁻¹)
        ≤ ∑ n ∈ Finset.range K, (if n < N then (0 : ℝ) else ((r + (n : ℝ)) ^ 2)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => by split_ifs <;> positivity
      _ ≤ ∑ n ∈ Finset.range K, (if n < N then (0 : ℝ) else (1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ)))) :=
          Finset.sum_le_sum fun n _ => hpt n
      _ = ∑ n ∈ Finset.Ico N K, (1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ))) := by
          have hrew : (∑ n ∈ Finset.range K, if n < N then (0 : ℝ) else (1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ)))) =
              ∑ n ∈ Finset.range K, if ¬(n < N) then (1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ))) else 0 :=
            Finset.sum_congr rfl fun n _ => by split_ifs <;> rfl
          rw [hrew, ← Finset.sum_filter]; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      _ = 1 / (r + (N : ℝ) - 1) - 1 / (r + (K : ℝ) - 1) := by
          have hNK : N ≤ K := le_max_left _ _
          have h := Finset.sum_Ico_sub (f := fun n : ℕ => -(1 / (r + (n : ℝ) - 1))) hNK
          have heq : ∑ n ∈ Finset.Ico N K, (1 / (r + (n : ℝ) - 1) - 1 / (r + (n : ℝ))) =
              ∑ n ∈ Finset.Ico N K, (-(1 / (r + ((n + 1 : ℕ) : ℝ) - 1)) - -(1 / (r + (n : ℝ) - 1))) :=
            Finset.sum_congr rfl fun n _ => by push_cast; ring
          rw [heq, h]; ring
      _ ≤ 1 / (r + (N : ℝ) - 1) := by
          have hK_ge : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (le_trans hN (le_max_left _ _))
          have hden : 0 < r + (K : ℝ) - 1 := by linarith
          have : 0 ≤ 1 / (r + (K : ℝ) - 1) := by positivity
          linarith
  have hinj_neg : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by dsimp only at h; omega
  refine ⟨hZ_sum, ?_, ?_⟩
  · have hsplit : (∑' h : ℤ, if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) =
        2 * (∑' n : ℕ, if n < 1 then (0 : ℝ) else ((q + (n : ℝ)) ^ 2)⁻¹) := by
      have hsumm1 : Summable (fun h : ℤ => if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) :=
        hZ_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl])
      rw [tsum_of_nat_of_neg_add_one (f := fun h : ℤ => if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ))
        (hsumm1.comp_injective Nat.cast_injective) (hsumm1.comp_injective hinj_neg)]
      have hpos : (∑' n : ℕ, if (n : ℤ) = 0 then (0 : ℝ) else (q + |((n : ℤ) : ℝ)|) ^ (-2 : ℤ)) =
          ∑' n : ℕ, if n < 1 then (0 : ℝ) else ((q + (n : ℝ)) ^ 2)⁻¹ := by
        congr 1; funext n; by_cases hn : n = 0 <;> simp [hn, zpow_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have hneg : (∑' n : ℕ, if -((n : ℤ) + 1) = 0 then (0 : ℝ) else (q + |((-((n : ℤ) + 1) : ℤ) : ℝ)|) ^ (-2 : ℤ)) =
          ∑' n : ℕ, if n < 1 then (0 : ℝ) else ((q + (n : ℝ)) ^ 2)⁻¹ := by
        have hs : Summable (fun n : ℕ => if n < 1 then (0 : ℝ) else ((q + (n : ℝ)) ^ 2)⁻¹) :=
          hnat_q.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl])
        rw [hs.tsum_eq_zero_add]; simp only [Nat.zero_lt_one, ↓reduceIte, zero_add]
        congr 1; funext n
        have hne : -((n : ℤ) + 1) ≠ 0 := by omega
        have hlt : ¬(n + 1 < 1) := by omega
        simp only [hne, hlt, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
          abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), zpow_neg, zpow_two]
        push_cast; ring_nf
      rw [hpos, hneg]; ring
    rw [hsplit]
    have h1 := htele_q q 1 hq le_rfl
    simp only [Nat.cast_one, add_sub_cancel_right] at h1
    have hpos : 0 ≤ 1 / q := by positivity
    have h4 : 4 / q = 4 * (1 / q) := by ring
    linarith
  · set N : ℕ := ⌊H⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hH)
    have hN_gt : H / 2 ≤ (N : ℝ) := by
      have h1 : H < (N : ℝ) + 1 := Nat.lt_floor_add_one H
      have h2 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      linarith
    have hle_N : (∑' h : ℤ, if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) ≤
        2 * (∑' n : ℕ, if n < N then (0 : ℝ) else ((1 + (n : ℝ)) ^ 2)⁻¹) := by
      have hsumm1 : Summable (fun h : ℤ => if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) :=
        hZ_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl])
      have hZ1 : Summable (fun h : ℤ => (1 + |(h : ℝ)|) ^ (-2 : ℤ)) :=
        summable_int_of_nat
          (hnat_1.congr fun n => by simp [zpow_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
          (((summable_nat_add_iff 1).mpr hnat_1).congr fun n => by
            simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), zpow_neg, zpow_two]
            push_cast; ring_nf)
      have hsumm2 : Summable (fun h : ℤ => if h.natAbs < N then (0 : ℝ) else (1 + |(h : ℝ)|) ^ (-2 : ℤ)) :=
        hZ1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl])
      have hstep1 : (∑' h : ℤ, if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) ≤
          ∑' h : ℤ, if h.natAbs < N then (0 : ℝ) else (1 + |(h : ℝ)|) ^ (-2 : ℤ) := by
        refine hsumm1.tsum_le_tsum (fun h => ?_) hsumm2
        by_cases h1 : (|h| : ℝ) ≤ H
        · rw [if_pos h1]; split_ifs <;> positivity
        · rw [if_neg h1]
          have hnot : ¬ h.natAbs < N := by
            intro hlt; apply h1
            have hle : (h.natAbs : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hlt.le
            have hfl : (N : ℝ) ≤ H := Nat.floor_le (by linarith)
            have habs : (|h| : ℝ) = (h.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
            linarith
          rw [if_neg hnot, zpow_neg, zpow_two, zpow_neg, zpow_two]
          exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg (h : ℝ)])
      refine hstep1.trans (le_of_eq ?_)
      rw [tsum_of_nat_of_neg_add_one (f := fun h : ℤ => if h.natAbs < N then (0 : ℝ) else (1 + |(h : ℝ)|) ^ (-2 : ℤ))
        (hsumm2.comp_injective Nat.cast_injective) (hsumm2.comp_injective hinj_neg)]
      have hpos : (∑' n : ℕ, if (n : ℤ).natAbs < N then (0 : ℝ) else (1 + |((n : ℤ) : ℝ)|) ^ (-2 : ℤ)) =
          ∑' n : ℕ, if n < N then (0 : ℝ) else ((1 + (n : ℝ)) ^ 2)⁻¹ := by
        congr 1; funext n; simp [zpow_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have hneg : (∑' n : ℕ, if (-((n : ℤ) + 1)).natAbs < N then (0 : ℝ) else (1 + |((-((n : ℤ) + 1) : ℤ) : ℝ)|) ^ (-2 : ℤ)) =
          ∑' n : ℕ, if n < N then (0 : ℝ) else ((1 + (n : ℝ)) ^ 2)⁻¹ := by
        have hs : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ((1 + (n : ℝ)) ^ 2)⁻¹) :=
          hnat_1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [positivity; exact le_rfl])
        rw [hs.tsum_eq_zero_add]
        have h0 : (if (0 : ℕ) < N then (0 : ℝ) else ((1 + ((0 : ℕ) : ℝ)) ^ 2)⁻¹) = 0 := if_pos hN1
        rw [h0, zero_add]
        congr 1; funext n
        have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
        rw [hna]
        by_cases hlt : n + 1 < N
        · simp [hlt]
        · simp only [hlt, ↓reduceIte, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
            abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), zpow_neg, zpow_two]
          push_cast; ring_nf
      rw [hpos, hneg]; ring
    have ht1 := htele_q 1 N le_rfl hN1
    simp only [add_sub_cancel_left] at ht1
    calc (∑' h : ℤ, if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ))
        ≤ 2 * (1 / (N : ℝ)) := hle_N.trans (mul_le_mul_of_nonneg_left ht1 zero_le_two)
      _ ≤ 2 * (1 / (H / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) hN_gt) zero_le_two
      _ = 4 / H := by ring

/-- **Poincaré unfolding for any continuous integrable `G_X : PhaseSpaceX → ℂ`** (same proof as
    `RealPropLift.poincare_unfolding_box`, without needing `SmoothCompactObs` on `G_X`). -/
private lemma poincare_unfolding_box_integrable (G_X : PhaseSpaceX → ℂ)
    (hG_cont : Continuous G_X) (hG_int : Integrable G_X liouvilleMeasure)
    (f : GroupG → ℂ) (R₀ c₁ c₂ : ℝ) (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hf_cont : Continuous (RealPropLift.iwasawaPullbackG f))
    (hf_supp : ∀ g : GroupG,
      (¬(|(RealPropLift.gToH g).re| ≤ R₀ ∧ c₁ ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ c₂)) → f g = 0)
    (hf_sum : ∀ g : GroupG, (∑' γ : LatticeGamma, f (gammaToG γ * g)) = G_X (projX g)) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
      ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
      (((Real.pi ^ 2 / 3 : ℝ) : ℂ)) * ∫ x, G_X x ∂liouvilleMeasure := by
  -- Build a `SmoothCompactObs Set.univ`? No, just reuse `fdMeasure` directly (40 lines, identical to `poincare_unfolding_box`!)
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let μK : Measure (AddCircle Real.pi) := @AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩
  let h : ℍ → ℂ := fun z => ∫ θ : AddCircle Real.pi, f (iwasawaG z θ) ∂μK
  let K_H : Set ℍ := {z : ℍ | |z.re| ≤ R₀ ∧ c₁ ≤ z.im ∧ z.im ≤ c₂}
  have hh_supp : ∀ z : ℍ, z ∉ K_H → h z = 0 := fun z hz => by
    dsimp only [h]
    have h0 : ∀ θ : AddCircle Real.pi, f (iwasawaG z θ) = 0 := fun θ =>
      hf_supp (iwasawaG z θ) (by rwa [RealPropLift.gToH_iwasawaG])
    simp [h0]
  have h_gamma_int : ∀ (γ : LatticeGamma) (z : ℍ),
      (∫ θ : AddCircle Real.pi, f (gammaToG γ * iwasawaG z θ) ∂μK) = h (RealPropLift.pslSmul γ z) := by
    intro γ z
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    let α : AddCircle Real.pi := (RealPropLift.iwasawaAngle (slZToSLR A) z : AddCircle Real.pi)
    have heq : (fun θ : AddCircle Real.pi => f (gammaToG (QuotientGroup.mk A) * iwasawaG z θ)) =
        fun θ : AddCircle Real.pi => f (iwasawaG (RealPropLift.pslSmul (QuotientGroup.mk A) z) (θ + α)) := by
      funext θ; refine Quotient.inductionOn' θ fun t => ?_
      change f (toG (slZToSLR A) * iwasawaRaw z t) =
        f (iwasawaRaw (slZToSLR A • z) (t + RealPropLift.iwasawaAngle (slZToSLR A) z))
      rw [RealPropLift.toG_mul_iwasawaRaw, add_comm]
    rw [heq]
    exact MeasureTheory.integral_add_right_eq_self (μ := μK)
      (fun θ : AddCircle Real.pi => f (iwasawaG (RealPropLift.pslSmul (QuotientGroup.mk A) z) θ)) α
  have h_eval : ∀ z : ℍ,
      h z = ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..Real.pi, RealPropLift.iwasawaPullbackG f (z.re, z.im, t) := by
    intro z; dsimp only [h, μK]
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage Real.pi 0 (fun θ => f (iwasawaG z θ)), zero_add,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, Complex.real_smul]
    congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    have hz_eq : (⟨⟨z.re, z.im⟩, z.im_pos⟩ : ℍ) = z := by apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
    simp only [RealPropLift.iwasawaPullbackG, z.im_pos, ↓reduceDIte, hz_eq]; rfl
  have hh_cont : Continuous h := by
    rw [show h = fun z : ℍ => ((Real.pi⁻¹ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..Real.pi, RealPropLift.iwasawaPullbackG f (z.re, z.im, t) from funext h_eval]
    have hg_un : Continuous (Function.uncurry fun (z : ℍ) (t : ℝ) => RealPropLift.iwasawaPullbackG f (z.re, z.im, t)) :=
      hf_cont.comp ((UpperHalfPlane.continuous_re.comp continuous_fst).prodMk
        ((UpperHalfPlane.continuous_im.comp continuous_fst).prodMk continuous_snd))
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_un 0 Real.pi)
  have hK_H_comp : IsCompact K_H := by
    let ι : ℝ × ℝ → ℍ := fun p => ⟨⟨p.1, max c₁ p.2⟩, lt_of_lt_of_le hc₁ (le_max_left _ _)⟩
    have hι : Continuous ι := by
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk (continuous_const.max continuous_snd))
    have hEq : K_H = ι '' (Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂) := by
      ext z; simp only [K_H, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
      constructor
      · intro ⟨h1, h2, h3⟩; refine ⟨(z.re, z.im), ⟨abs_le.mp h1, h2, h3⟩, ?_⟩
        apply UpperHalfPlane.ext; apply Complex.ext <;> [rfl; exact max_eq_right h2]
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy1, hy2⟩, rfl⟩
        exact ⟨abs_le.mpr ⟨hx1, hx2⟩, le_max_left _ _, max_le hc₁₂.le hy2⟩
    rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image hι
  have hh_int : Integrable h (volume : Measure ℍ) :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK_H_comp fun z hz => by
      by_contra hnot; exact hz (hh_supp z hnot))
  have hS_fin := RealPropLift.finite_overlap_box R₀ c₁ c₂ hR₀ hc₁
  let S : Finset LatticeGamma := hS_fin.toFinset
  have hpsl_mp : ∀ γ : LatticeGamma, MeasurePreserving (RealPropLift.pslSmul γ) (volume : Measure ℍ) (volume : Measure ℍ) := by
    intro γ; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    have heq : RealPropLift.pslSmul (QuotientGroup.mk A) = fun z : ℍ => ((A : GL (Fin 2) ℝ)) • z :=
      funext fun z => RealPropLift.pslSmul_mk A z
    rw [heq]; exact MeasureTheory.measurePreserving_smul (A : GL (Fin 2) ℝ) (volume : Measure ℍ)
  have hpsl_cont : ∀ γ : LatticeGamma, Continuous (RealPropLift.pslSmul γ) := by
    intro γ; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have heq : (fun z : ℍ => ((RealPropLift.pslSmul (QuotientGroup.mk A) z : ℍ) : ℂ)) =
        fun z : ℍ => (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
          (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
      funext z; rw [RealPropLift.pslSmul_mk, UpperHalfPlane.coe_specialLinearGroup_apply]; simp [eq_intCast, Complex.ofReal_intCast]
    change Continuous (fun z : ℍ => ((RealPropLift.pslSmul (QuotientGroup.mk A) z : ℍ) : ℂ)); rw [heq]
    refine Continuous.div ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const) fun z => ?_
    have hpos := UpperHalfPlane.normSq_denom_pos (A : GL (Fin 2) ℝ) z.im_ne_zero
    intro h0; have : UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z = 0 := by
      simpa [UpperHalfPlane.denom, eq_intCast, Complex.ofReal_intCast] using h0
    rw [this, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hint_sum_S : ∫ w : ℍ, h w ∂volume = ∑ γ ∈ S, ∫ z in ModularGroup.fdo, h (RealPropLift.pslSmul γ z) ∂volume := by
    have hcnt : Countable LatticeGamma := by
      have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
        Function.Injective.countable (f := fun M : Matrix (Fin 2) (Fin 2) ℤ => (M 0 0, M 0 1, M 1 0, M 1 1))
          fun M₁ M₂ h => by ext i j; fin_cases i <;> fin_cases j <;> simp_all
      have : Countable SL(2, ℤ) := Subtype.countable
      exact Quotient.countable
    have hnull : (volume : Measure ℍ) (⋃ γ : LatticeGamma, RealPropLift.pslSmul γ '' (ModularGroup.fd \ ModularGroup.fdo)) = 0 := by
      refine measure_iUnion_null fun γ => ?_
      have himg : RealPropLift.pslSmul γ '' (ModularGroup.fd \ ModularGroup.fdo) =
          RealPropLift.pslSmul γ⁻¹ ⁻¹' (ModularGroup.fd \ ModularGroup.fdo) := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one] using hz
        · intro hw; exact ⟨RealPropLift.pslSmul γ⁻¹ w, hw, by rw [← RealPropLift.pslSmul_mul, mul_inv_cancel, RealPropLift.pslSmul_one]⟩
      rw [himg, (hpsl_mp γ⁻¹).measure_preimage
        (ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet).nullMeasurableSet,
        RealPropLift.volume_fd_diff_fdo]
    have hU_ae : ∀ᵐ w : ℍ ∂(volume : Measure ℍ), w ∈ K_H → w ∈ ⋃ γ ∈ S, RealPropLift.pslSmul γ '' ModularGroup.fdo := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw hwK
      obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd w
      let γ : LatticeGamma := (QuotientGroup.mk A)⁻¹
      set z₀ : ℍ := RealPropLift.pslSmul (QuotientGroup.mk A) w
      have hz₀_fd : z₀ ∈ ModularGroup.fd := by simpa [z₀, RealPropLift.pslSmul_mk] using hA
      have hγz₀ : RealPropLift.pslSmul γ z₀ = w := by
        dsimp only [γ, z₀]; rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one]
      have hz₀_fdo : z₀ ∈ ModularGroup.fdo := by
        by_contra hnot; exact hw (Set.mem_iUnion.mpr ⟨γ, z₀, ⟨hz₀_fd, hnot⟩, hγz₀⟩)
      exact Set.mem_biUnion (hS_fin.mem_toFinset.mpr ⟨z₀, hz₀_fd, hγz₀.symm ▸ hwK⟩) ⟨z₀, hz₀_fdo, hγz₀⟩
    have hmeas_img : ∀ γ ∈ S, MeasurableSet (RealPropLift.pslSmul γ '' ModularGroup.fdo) := fun γ _ => by
      have himg : RealPropLift.pslSmul γ '' ModularGroup.fdo = RealPropLift.pslSmul γ⁻¹ ⁻¹' ModularGroup.fdo := by
        ext w; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one] using hz
        · intro hw; exact ⟨RealPropLift.pslSmul γ⁻¹ w, hw, by rw [← RealPropLift.pslSmul_mul, mul_inv_cancel, RealPropLift.pslSmul_one]⟩
      rw [himg]; exact (hpsl_mp γ⁻¹).measurable ModularGroup.isOpen_fdo.measurableSet
    have hint_u : ∫ w : ℍ, h w ∂volume = ∫ w in ⋃ γ ∈ S, RealPropLift.pslSmul γ '' ModularGroup.fdo, h w ∂volume := by
      rw [← integral_indicator (Finset.measurableSet_biUnion S hmeas_img)]
      refine integral_congr_ae ?_
      filter_upwards [hU_ae] with w hw
      by_cases hwK : w ∈ K_H
      · rw [Set.indicator_of_mem (hw hwK)]
      · by_cases hwU : w ∈ ⋃ γ ∈ S, RealPropLift.pslSmul γ '' ModularGroup.fdo
        · rw [Set.indicator_of_mem hwU]
        · rw [Set.indicator_of_notMem hwU, hh_supp w hwK]
    rw [hint_u, integral_biUnion_finset S hmeas_img (fun γ₁ _ γ₂ _ hne => by
      change Disjoint (RealPropLift.pslSmul γ₁ '' ModularGroup.fdo) (RealPropLift.pslSmul γ₂ '' ModularGroup.fdo)
      rw [Set.disjoint_left]; rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      obtain ⟨A₁, rfl⟩ := QuotientGroup.mk_surjective γ₁; obtain ⟨A₂, rfl⟩ := QuotientGroup.mk_surjective γ₂
      have hsmul : (A₂⁻¹ * A₁) • z₁ = z₂ := by rw [mul_smul, inv_smul_eq_iff]; simpa [RealPropLift.pslSmul_mk] using hEq.symm
      have h1 := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz₁ (hsmul.symm ▸ hz₂)
      apply hne; rw [QuotientGroup.eq]
      rcases h1 with h | h
      · rw [show A₁⁻¹ * A₂ = 1 by simpa [mul_inv_rev] using congr_arg Inv.inv h]; exact Subgroup.one_mem _
      · rw [show A₁⁻¹ * A₂ = -1 by simpa [mul_inv_rev, inv_neg] using congr_arg Inv.inv h]; exact Subgroup.mem_center_iff.mpr fun g => by simp)
      (fun γ _ => hh_int.integrableOn)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    let he : ℍ ≃ₜ ℍ :=
      { toFun := RealPropLift.pslSmul γ, invFun := RealPropLift.pslSmul γ⁻¹,
        left_inv := fun z => by rw [← RealPropLift.pslSmul_mul, inv_mul_cancel, RealPropLift.pslSmul_one],
        right_inv := fun z => by rw [← RealPropLift.pslSmul_mul, mul_inv_cancel, RealPropLift.pslSmul_one],
        continuous_toFun := hpsl_cont γ, continuous_invFun := hpsl_cont γ⁻¹ }
    exact (hpsl_mp γ).setIntegral_image_emb he.measurableEmbedding h ModularGroup.fdo
  have hsum_eq_G : ∀ z ∈ ModularGroup.fdo,
      ∑ γ ∈ S, h (RealPropLift.pslSmul γ z) = ∫ θ : AddCircle Real.pi, G_X (projX (iwasawaG z θ)) ∂μK := by
    intro z hz
    rw [Finset.sum_congr rfl (fun γ _ => (h_gamma_int γ z).symm), ← integral_finsetSum S]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      dsimp only
      rw [← hf_sum (iwasawaG z θ), tsum_eq_sum (s := S)]
      intro γ hγS; apply hf_supp; rw [RealPropLift.gToH_gamma_mul, RealPropLift.gToH_iwasawaG]
      intro hm; exact hγS (hS_fin.mem_toFinset.mpr ⟨z, ModularGroup.fdo_subset_fd hz, hm⟩)
    · intro γ _
      have hcont_θ : Continuous (fun θ : AddCircle Real.pi => f (gammaToG γ * iwasawaG z θ)) := by
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ; rw [continuous_coinduced_dom]
        have heq : (fun t : ℝ => f (gammaToG (QuotientGroup.mk A) * iwasawaG z (t : AddCircle Real.pi))) =
            fun t : ℝ => RealPropLift.iwasawaPullbackG f ((A • z).re, (A • z).im, RealPropLift.iwasawaAngle (slZToSLR A) z + t) := by
          funext t; change f (toG (slZToSLR A) * iwasawaRaw z t) = _
          rw [RealPropLift.toG_mul_iwasawaRaw]
          have hAz : (⟨⟨(A • z).re, (A • z).im⟩, (A • z).im_pos⟩ : ℍ) = slZToSLR A • z := by
            apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
          simp only [RealPropLift.iwasawaPullbackG, (A • z).im_pos, ↓reduceDIte, hAz]
        change Continuous (fun t : ℝ => f (gammaToG (QuotientGroup.mk A) * iwasawaG z (t : AddCircle Real.pi)))
        rw [heq]; exact hf_cont.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.add continuous_id)))
      exact hcont_θ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int_eq_G : ∫ w : ℍ, h w ∂volume = ((Real.pi / 3 : ℝ) : ℂ) * ∫ x, G_X x ∂liouvilleMeasure := by
    have hmap : ∫ x, G_X x ∂liouvilleMeasure = ∫ p : ℍ × AddCircle Real.pi, G_X (projX (iwasawaG p.1 p.2)) ∂fdMeasure := by
      unfold liouvilleMeasure; exact integral_map continuous_projX_iwasawaG.measurable.aemeasurable hG_cont.aestronglyMeasurable
    have hint_prod : Integrable (fun p : ℍ × AddCircle Real.pi => G_X (projX (iwasawaG p.1 p.2))) fdMeasure := by
      unfold liouvilleMeasure at hG_int
      exact (integrable_map_measure hG_cont.aestronglyMeasurable continuous_projX_iwasawaG.measurable.aemeasurable).mp hG_int
    have hterm_int : ∀ γ ∈ S, IntegrableOn (fun z => h (RealPropLift.pslSmul γ z)) ModularGroup.fdo volume := fun γ _ =>
      ((hpsl_mp γ).integrable_comp_of_integrable hh_int).integrableOn
    rw [hint_sum_S, ← integral_finsetSum S hterm_int, setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet hsum_eq_G, hmap]
    unfold fdMeasure baseMeasureY at hint_prod ⊢
    rw [MeasureTheory.integral_prod _ hint_prod, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 / Real.pi), Complex.real_smul]
    push_cast; have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    change (∫ z in ModularGroup.fdo, ∫ θ : AddCircle Real.pi, G_X (projX (iwasawaG z θ)) ∂μK ∂volume) =
      ((Real.pi : ℂ) / 3) * ((3 / (Real.pi : ℂ)) *
        ∫ z in ModularGroup.fdo, ∫ θ : AddCircle Real.pi, G_X (projX (iwasawaG z θ)) ∂μK ∂volume)
    rw [← mul_assoc]; field_simp [hpi]
  -- Coordinate expression of `∫ w : ℍ, h w ∂volume` (identical to `poincare_unfolding_box` steps 7–8)!
  have hH_coord : ∫ w : ℍ, h w ∂volume =
      ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ) := by
    rw [UpperHalfPlane.volume_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall fun _ => by simp)]
    have hmp_coe : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
        ((volume : Measure ℂ).restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    let gC : ℂ → ℂ := fun c => if hc : 0 < c.im then ((c.im ^ (-2 : ℤ) : ℝ) : ℂ) * h ⟨c, hc⟩ else 0
    trans (∫ z : ℍ, gC (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe))
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      have hy : 0 < (z : ℂ).im := z.im_pos
      dsimp only [gC]; rw [dif_pos hy, ENNReal.coe_toReal, Complex.real_smul]; congr 2
      simp only [NNReal.coe_pow, NNReal.coe_mk, NNReal.coe_inv, one_div, inv_pow, zpow_neg, zpow_two, UpperHalfPlane.coe_im]; ring
    trans (∫ c in Set.range UpperHalfPlane.coe, gC c ∂volume)
    · exact hmp_coe.integral_comp UpperHalfPlane.measurableEmbedding_coe gC
    have h_univ : ∫ c in Set.range UpperHalfPlane.coe, gC c ∂volume = ∫ c : ℂ, gC c ∂volume := by
      rw [← integral_indicator UpperHalfPlane.measurableEmbedding_coe.measurableSet_range]
      refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
      by_cases hc : c ∈ Set.range UpperHalfPlane.coe
      · rw [Set.indicator_of_mem hc]
      · rw [Set.indicator_of_notMem hc]; have hnot : ¬(0 < c.im) := fun hp => hc ⟨⟨c, hp⟩, rfl⟩; simp [gC, hnot]
    rw [h_univ]
    let gR : ℝ × ℝ → ℂ := fun p => gC (Complex.equivRealProd.symm p)
    have h_prod : ∫ c : ℂ, gC c ∂volume = ∫ p : ℝ × ℝ, gR p ∂(volume : Measure (ℝ × ℝ)) := by
      have h1 := Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding gR
      refine (integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)).trans h1
      dsimp only [gR]; change gC c = gC (Complex.equivRealProd.symm (Complex.equivRealProd c)); rw [Equiv.symm_apply_apply]
    rw [h_prod, Measure.volume_eq_prod ℝ ℝ]
    have hgR_eq : ∀ p : ℝ × ℝ, gR p = if 0 < p.2 then ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) *
        (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, RealPropLift.iwasawaPullbackG f (p.1, p.2, θ)) else 0 := by
      intro ⟨x, y⟩; dsimp only [gR, gC]
      have him : (Complex.equivRealProd.symm (x, y)).im = y := rfl
      by_cases hy : 0 < y
      · have hy' : 0 < (Complex.equivRealProd.symm (x, y)).im := by simpa [him] using hy
        simp only [hy', hy, ↓reduceDIte, ↓reduceIte, h_eval]; rfl
      · have hy' : ¬(0 < (Complex.equivRealProd.symm (x, y)).im) := by simpa [him] using hy
        simp only [hy', hy, ↓reduceDIte, ↓reduceIte]
    have hgR_supp : ∀ p : ℝ × ℝ, p ∉ Set.Icc (-R₀) R₀ ×ˢ Set.Icc c₁ c₂ → gR p = 0 := by
      intro ⟨x, y⟩ hp; rw [hgR_eq]; by_cases hy : 0 < y
      · simp only [hy, ↓reduceIte]
        have h0 : ∀ θ : ℝ, RealPropLift.iwasawaPullbackG f (x, y, θ) = 0 := fun θ => by
          simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte]
          apply hf_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro ⟨h1, h2, h3⟩; exact hp ⟨abs_le.mp h1, h2, h3⟩
        simp [h0]
      · simp only [hy, ↓reduceIte]
    have hgR_cont : Continuous gR := by
      rw [continuous_iff_continuousAt]; intro ⟨x₀, y₀⟩
      by_cases hy₀ : c₁ / 2 < y₀
      · have hev : gR =ᶠ[nhds (x₀, y₀)] fun p : ℝ × ℝ => ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) *
            (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, RealPropLift.iwasawaPullbackG f (p.1, p.2, θ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy₀] with p hp
          rw [hgR_eq, if_pos (lt_trans (half_pos hc₁) hp)]
        refine ContinuousAt.congr ?_ hev.symm
        have hpow : ContinuousAt (fun p : ℝ × ℝ => ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ)) (x₀, y₀) :=
          Complex.continuous_ofReal.continuousAt.comp
            (ContinuousAt.zpow₀ continuous_snd.continuousAt (-2 : ℤ) (Or.inl (lt_trans (half_pos hc₁) hy₀).ne'))
        have hg_un : Continuous (Function.uncurry fun (p : ℝ × ℝ) (θ : ℝ) => RealPropLift.iwasawaPullbackG f (p.1, p.2, θ)) :=
          hf_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
        exact hpow.mul (continuousAt_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_un 0 Real.pi).continuousAt)
      · have hev : gR =ᶠ[nhds (x₀, y₀)] fun _ => (0 : ℂ) := by
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (by linarith : y₀ < c₁)] with p hp
          exact hgR_supp p (fun hm => not_lt.mpr hm.2.1 hp)
        exact continuousAt_const.congr hev.symm
    have hgR_int : Integrable gR ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hgR_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) fun p hp => by
          by_contra hnot; exact hp (hgR_supp p hnot))
    rw [MeasureTheory.integral_prod_symm _ hgR_int]
    have hout : (∫ y : ℝ, ∫ x : ℝ, gR (x, y)) = ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, gR (x, y) := by
      rw [intervalIntegral.integral_of_le hc₁₂.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := c₁))] with y hy_ne
      by_cases hy : y ∈ Set.Ioc c₁ c₂
      · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := -R₀))] with x hx
        by_cases hxI : x ∈ Set.Ioc (-R₀) R₀
        · rw [Set.indicator_of_mem hxI]
        · rw [Set.indicator_of_notMem hxI]
          exact hgR_supp (x, y) (fun hm => hxI ⟨lt_of_le_of_ne hm.1.1 (Ne.symm hx), hm.1.2⟩)
      · rw [Set.indicator_of_notMem hy]
        have h0 : ∀ x : ℝ, gR (x, y) = 0 := fun x => hgR_supp (x, y) (fun hm => hy ⟨lt_of_le_of_ne hm.2.1 (Ne.symm hy_ne), hm.2.2⟩)
        simp [h0]
    rw [hout]
    have hpull : (∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, gR (x, y)) =
        ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
          ∫ θ in (0 : ℝ)..Real.pi, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hc₁₂.le] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hgR_eq, if_pos hy_pos, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hpull]; congr 1
    have hswap1 : ∀ y ∈ Set.Icc c₁ c₂,
        (∫ x in (-R₀)..R₀, ∫ θ in (0 : ℝ)..Real.pi, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R₀)..R₀, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ) := by
      intro y _
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀), intervalIntegral.integral_of_le Real.pi_pos.le]
      have h_int : Integrable (Function.uncurry fun x θ => ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ))
          ((volume.restrict (Set.Ioc (-R₀) R₀)).prod (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
        rw [Measure.prod_restrict]
        exact ((continuousOn_const.mul (hf_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap h_int
    have hswap1_int : (∫ y in c₁..c₂, ∫ x in (-R₀)..R₀, ∫ θ in (0 : ℝ)..Real.pi,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
        ∫ y in c₁..c₂, ∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R₀)..R₀,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ) :=
      intervalIntegral.integral_congr fun y hy => hswap1 y (Set.uIcc_of_le hc₁₂.le ▸ hy)
    rw [hswap1_int]
    simp_rw [intervalIntegral.integral_of_le hc₁₂.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    have hcont_yθ : ContinuousOn (fun p : ℝ × ℝ =>
        ∫ x in (-R₀)..R₀, ((p.1 ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, p.1, p.2))
        (Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi) := by
      have hfac : ∀ p : ℝ × ℝ,
          (∫ x in (-R₀)..R₀, ((p.1 ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, p.1, p.2)) =
          ((p.1 ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R₀)..R₀, RealPropLift.iwasawaPullbackG f (x, p.1, p.2) :=
        fun p => intervalIntegral.integral_const_mul _ _
      simp_rw [hfac]
      refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.zpow₀ continuous_fst.continuousOn (-2 : ℤ)
        fun p hp => Or.inl (lt_of_lt_of_le hc₁ hp.1.1).ne')).mul ?_
      have hg_un : Continuous (Function.uncurry fun (p : ℝ × ℝ) (x : ℝ) => RealPropLift.iwasawaPullbackG f (x, p.1, p.2)) :=
        hf_cont.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_un (-R₀) R₀).continuousOn
    have h_int_yθ : Integrable (Function.uncurry fun y θ =>
        ∫ x in (-R₀)..R₀, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ))
        ((volume.restrict (Set.Ioc c₁ c₂)).prod (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (hcont_yθ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap h_int_yθ
  have hcomb : ((Real.pi⁻¹ : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, ∫ y in c₁..c₂, ∫ x in (-R₀)..R₀,
      ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
      ((Real.pi / 3 : ℝ) : ℂ) * ∫ x, G_X x ∂liouvilleMeasure := by
    rw [← hH_coord, hh_int_eq_G]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmul := congr_arg ((Real.pi : ℂ) * ·) hcomb
  simp only [← mul_assoc] at hmul
  have hcan : (Real.pi : ℂ) * ((Real.pi⁻¹ : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_inv, mul_inv_cancel₀ hpi]
  rw [hcan, one_mul] at hmul; rw [hmul]; congr 1; push_cast; ring

/-- **Shared general-scale `(q, Y)` unfolding + Fourier series + `strip_covering_bound` tail engine:**
    Given `q ≥ 1`, smooth unit-`L²` weight-`2k₁` / weight-`2(k₁ + d)` functions `u, v`, and a compact box lift `Q`
    of `F` supported on `[-R, R] × [a*Y, b*Y]` with `β_Q(0, d, y) = 0` and `(q + |h|)⁻² (1 + |d|)⁻²`
    decay, splits `paperInner (mulOp F u) v` into:
    - Head `1 ≤ |h| ≤ H`: bounded by `(12 / π) * M * (1 + |d|)⁻² * B_head / q`
    - Tail `|h| > H`: bounded by `(4 * max 1 (4 / a)) * M * (1 + |d|)⁻² * (1 + Y⁻¹) / H`! -/
private lemma unfold_strip_fourier_split
    {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    {u v : PhaseSpaceX → ℂ} (k₁ d : ℤ)
    (hu_sm : IsSmoothOnX u) (hv_sm : IsSmoothOnX v)
    (hu_wt : HasWeight k₁ u) (hv_wt : HasWeight (k₁ + d) v)
    (hu_lp : MemLp u 2 liouvilleMeasure) (hv_lp : MemLp v 2 liouvilleMeasure)
    (hu_norm : ‖hu_lp.toLp u‖ = 1) (hv_norm : ‖hv_lp.toLp v‖ = 1)
    (Q : GroupG → ℂ) (R a b Y q M H B_head : ℝ)
    (hR : 0 < R) (ha : 0 < a) (hab : a < b) (hY : 0 < Y) (hq : 1 ≤ q) (hM : 0 ≤ M) (hH : 1 ≤ H) (hBh : 0 ≤ B_head)
    (hQ_cont : Continuous (RealPropLift.iwasawaPullbackG Q))
    (hQ_supp : ∀ g : GroupG,
      ¬(|(RealPropLift.gToH g).re| ≤ R ∧ a * Y ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ b * Y) → Q g = 0)
    (hQ_sum : ∀ g : GroupG, (∑' γ : LatticeGamma, Q (gammaToG γ * g)) = F.toFun (projX g))
    (hβ_zero : ∀ y : ℝ, a * Y ≤ y → y ≤ b * Y → liftFourierMode Q R 0 d y = 0)
    (hβ_bdd : ∀ h : ℤ, ∀ y : ℝ, a * Y ≤ y → y ≤ b * Y →
      ‖liftFourierMode Q R h d y‖ ≤ M * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ))
    (hhead : ∀ h : ℤ, 1 ≤ |h| → (|h| : ℝ) ≤ H →
      ∫ y in Set.Icc (a * Y) (b * Y),
        y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1,
          (if hy : 0 < y then u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
          Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤ B_head) :
    ‖paperInner (mulOp F (hu_lp.toLp u)) (hv_lp.toLp v)‖ ≤
      (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
        ((12 / Real.pi) * (B_head / q) + 4 * max 1 (4 / a) * (1 + Y⁻¹) / H) := by
  have hc₁ : 0 < a * Y := mul_pos ha hY
  have hc₁₂ : a * Y < b * Y := mul_lt_mul_of_pos_right hab hY
  rw [paperInner_mulOp_eq_integral F hu_lp hv_lp]
  -- Step 1: Unfold via `poincare_unfolding_box_integrable` on `f g := Q g * u (projX g) * star (v (projX g))`!
  let G_X : PhaseSpaceX → ℂ := fun x => F.toFun x * u x * star (v x)
  have hu_cont : Continuous u := RealSpectralBridge.isSmoothOnX_continuous u hu_sm
  have hv_cont : Continuous v := RealSpectralBridge.isSmoothOnX_continuous v hv_sm
  have hG_cont : Continuous G_X := (F.continuous_toFun.mul hu_cont).mul hv_cont.star
  have hG_int : Integrable G_X liouvilleMeasure := by
    have huv : Integrable (fun x => u x * star (v x)) liouvilleMeasure := hu_lp.integrable_mul hv_lp.star
    refine (huv.norm.const_mul (normC K₀ 0 F)).mono' hG_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [G_X]; rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero F x) (norm_nonneg _)
  let f : GroupG → ℂ := fun g => Q g * u (projX g) * star (v (projX g))
  have hf_supp : ∀ g : GroupG, ¬(|(RealPropLift.gToH g).re| ≤ R ∧ a * Y ≤ (RealPropLift.gToH g).im ∧
      (RealPropLift.gToH g).im ≤ b * Y) → f g = 0 := fun g hg => by
    dsimp only [f]; rw [hQ_supp g hg, zero_mul, zero_mul]
  have hf_pb : RealPropLift.iwasawaPullbackG f =
      fun p => RealPropLift.iwasawaPullbackG Q p * iwasawaPullback u p * star (iwasawaPullback v p) := by
    funext ⟨x, y, θ⟩; unfold RealPropLift.iwasawaPullbackG iwasawaPullback f
    by_cases hy : 0 < y <;> simp [hy]
  have hf_cont : Continuous (RealPropLift.iwasawaPullbackG f) := by
    rw [hf_pb, continuous_iff_continuousAt]; intro ⟨x₀, y₀, θ₀⟩
    by_cases hy₀ : a * Y / 2 < y₀
    · have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have hp_pos : 0 < y₀ := lt_trans (half_pos hc₁) hy₀
      exact (hQ_cont.continuousAt.mul (hu_sm.continuousOn.continuousAt (hopen.mem_nhds hp_pos))).mul
        (hv_sm.continuousOn.continuousAt (hopen.mem_nhds hp_pos)).star
    · have hev : (fun p => RealPropLift.iwasawaPullbackG Q p * iwasawaPullback u p * star (iwasawaPullback v p)) =ᶠ[nhds (x₀, y₀, θ₀)] fun _ => 0 := by
        filter_upwards [(isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds (by linarith : y₀ < a * Y)] with p hp
        have hQ0 : RealPropLift.iwasawaPullbackG Q p = 0 := by
          unfold RealPropLift.iwasawaPullbackG
          split_ifs with hy
          · apply hQ_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro hm; exact not_lt.mpr hm.2.1 hp
          · rfl
        rw [hQ0, zero_mul, zero_mul]
      exact continuousAt_const.congr hev.symm
  have hf_sum : ∀ g : GroupG, (∑' γ : LatticeGamma, f (gammaToG γ * g)) = G_X (projX g) := by
    intro g
    have hproj : ∀ γ : LatticeGamma, projX (gammaToG γ * g) = projX g := fun γ =>
      Quot.sound ⟨γ⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    have heq : (fun γ : LatticeGamma => f (gammaToG γ * g)) =
        fun γ => Q (gammaToG γ * g) * (u (projX g) * star (v (projX g))) := by
      funext γ; dsimp only [f]; rw [hproj]; ring
    rw [heq, tsum_mul_right, hQ_sum g]; dsimp only [G_X]; ring
  have hunf := poincare_unfolding_box_integrable G_X hG_cont hG_int f R (a * Y) (b * Y) hR hc₁ hc₁₂ hf_cont hf_supp hf_sum
  -- Step 2: Integrate out `θ` using `HasWeight k₁ u` and `HasWeight (k₁ + d) v`!
  let uv0 : ℝ → ℝ → ℂ := fun x y =>
    if hy : 0 < y then u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * star (v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0
  have huv_rot : ∀ x y θ : ℝ, 0 < y →
      iwasawaPullback u (x, y, θ) * star (iwasawaPullback v (x, y, θ)) =
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)) * uv0 x y := by
    intro x y θ hy
    simp only [iwasawaPullback, uv0, hy, ↓reduceDIte]
    rw [projX_iwasawaRaw_rotKG ⟨⟨x, y⟩, hy⟩ θ, hu_wt, hv_wt, star_mul']
    have hst : star (Complex.exp (2 * (((k₁ + d : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)) =
        Complex.exp (-(2 * (((k₁ + d : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
      ring
    rw [hst]
    calc Complex.exp (2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I) * u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
          (Complex.exp (-(2 * (((k₁ + d : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)) *
            star (v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))))
        = (Complex.exp (2 * (k₁ : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-(2 * (((k₁ + d : ℤ) : ℂ)) * (θ : ℂ) * Complex.I))) *
          (u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * star (v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)))) := by ring
      _ = Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)) *
          (u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) * star (v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)))) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  let q_d : ℝ → ℝ → ℂ := fun x y =>
    ((1 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
      RealPropLift.iwasawaPullbackG Q (x, y, θ) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))
  have hqd_cont : Continuous (Function.uncurry q_d) := by
    refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 Real.pi)
    exact (hQ_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).mul
      (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).neg))
  have hqd_supp : ∀ x y : ℝ, (|x| > R ∨ y < a * Y ∨ b * Y < y) → q_d x y = 0 := by
    intro x y h; dsimp only [q_d]
    have h0 : ∀ θ : ℝ, RealPropLift.iwasawaPullbackG Q (x, y, θ) = 0 := fun θ => by
      unfold RealPropLift.iwasawaPullbackG
      split_ifs with hy
      · apply hQ_supp; rw [RealPropLift.gToH_iwasawaRaw]
        intro ⟨h1, h2, h3⟩
        change |x| ≤ R at h1; change a * Y ≤ y at h2; change y ≤ b * Y at h3
        rcases h with h | h | h <;> linarith
      · rfl
    simp [h0]
  have huv0_cont : ContinuousOn (Function.uncurry uv0) (Set.univ ×ˢ Set.Icc (a * Y) (b * Y)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => iwasawaPullback u (p.1, p.2, 0) * star (iwasawaPullback v (p.1, p.2, 0)))
        (Set.univ ×ˢ Set.Icc (a * Y) (b * Y)) :=
      (hu_sm.continuousOn.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun p hp => lt_of_lt_of_le hc₁ hp.2.1).mul
        ((hv_sm.continuousOn.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          fun p hp => lt_of_lt_of_le hc₁ hp.2.1).star)
    exact h1.congr fun p hp => by
      have hp_pos : 0 < p.2 := lt_of_lt_of_le hc₁ hp.2.1
      simp [Function.uncurry, uv0, iwasawaPullback, hp_pos]
  -- Swap `θ` inside `(y, x)` so `∫ x, G_X x = (3 / π) * ∫ y in (a*Y)..(b*Y), y⁻² * ∫ x in (-R)..R, q_d x y * uv0 x y`!
  have hunf_y : ∫ x, G_X x ∂liouvilleMeasure =
      ((3 / Real.pi : ℝ) : ℂ) * ∫ y in (a * Y)..(b * Y),
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    have hswap_yθ : (∫ θ in (0 : ℝ)..Real.pi, ∫ y in (a * Y)..(b * Y), ∫ x in (-R)..R,
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
      ∫ y in (a * Y)..(b * Y), ∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R)..R,
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ) := by
      simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hc₁₂.le]
      have hcont_θy : ContinuousOn (fun p : ℝ × ℝ =>
          ∫ x in (-R)..R, ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, p.2, p.1))
          (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (a * Y) (b * Y)) := by
        have hfac : ∀ p : ℝ × ℝ,
            (∫ x in (-R)..R, ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, p.2, p.1)) =
            ((p.2 ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, RealPropLift.iwasawaPullbackG f (x, p.2, p.1) :=
          fun p => intervalIntegral.integral_const_mul _ _
        simp_rw [hfac]
        refine (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.zpow₀ continuous_snd.continuousOn (-2 : ℤ)
          fun p hp => Or.inl (lt_of_lt_of_le hc₁ hp.2.1).ne')).mul ?_
        have hg_un : Continuous (Function.uncurry fun (p : ℝ × ℝ) (x : ℝ) => RealPropLift.iwasawaPullbackG f (x, p.2, p.1)) :=
          hf_cont.comp (continuous_snd.prodMk (continuous_fst.snd.prodMk continuous_fst.fst))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_un (-R) R).continuousOn
      have hint_θy : Integrable (Function.uncurry fun θ y =>
          ∫ x in (-R)..R, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ))
          ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioc (a * Y) (b * Y)))) := by
        rw [Measure.prod_restrict]
        exact (hcont_θy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap hint_θy
    have hinner_y : ∀ y ∈ Set.uIcc (a * Y) (b * Y),
        (∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R)..R,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
        (Real.pi : ℂ) * (((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y) := by
      intro y hy; rw [Set.uIcc_of_le hc₁₂.le] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
      have hswap_θx : (∫ θ in (0 : ℝ)..Real.pi, ∫ x in (-R)..R,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
        ∫ x in (-R)..R, ∫ θ in (0 : ℝ)..Real.pi,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ) := by
        simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        have h_int : Integrable (Function.uncurry fun θ x =>
            ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ))
            ((volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioc (-R) R))) := by
          rw [Measure.prod_restrict]
          exact ((continuousOn_const.mul (hf_cont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).continuousOn).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        exact MeasureTheory.integral_integral_swap h_int
      rw [hswap_θx]
      have hinner_x : ∀ x : ℝ, (∫ θ in (0 : ℝ)..Real.pi,
            ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG f (x, y, θ)) =
          (Real.pi : ℂ) * (((y ^ (-2 : ℤ) : ℝ) : ℂ) * (q_d x y * uv0 x y)) := by
        intro x
        rw [intervalIntegral.integral_const_mul]
        have hθ_rew : ∀ θ : ℝ, RealPropLift.iwasawaPullbackG f (x, y, θ) =
            (RealPropLift.iwasawaPullbackG Q (x, y, θ) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) * uv0 x y := fun θ => by
          rw [hf_pb]; dsimp only; rw [mul_assoc, huv_rot x y θ hy_pos]; ring
        simp_rw [hθ_rew, intervalIntegral.integral_mul_const]
        dsimp only [q_d]
        have hpi_cancel : (Real.pi : ℂ) * ((1 / Real.pi : ℝ) : ℂ) = 1 := by
          push_cast; field_simp [hpi]
        calc ((y ^ (-2 : ℤ) : ℝ) : ℂ) * ((∫ θ in (0 : ℝ)..Real.pi,
                RealPropLift.iwasawaPullbackG Q (x, y, θ) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) * uv0 x y)
            = ((Real.pi : ℂ) * ((1 / Real.pi : ℝ) : ℂ)) * (((y ^ (-2 : ℤ) : ℝ) : ℂ) *
                ((∫ θ in (0 : ℝ)..Real.pi,
                  RealPropLift.iwasawaPullbackG Q (x, y, θ) * Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))) * uv0 x y)) := by
                rw [hpi_cancel, one_mul]
          _ = _ := by ring
      simp_rw [hinner_x, intervalIntegral.integral_const_mul]
    rw [hswap_yθ, intervalIntegral.integral_congr hinner_y, intervalIntegral.integral_const_mul] at hunf
    have hsolve := congr_arg (fun z : ℂ => ((3 / Real.pi ^ 2 : ℝ) : ℂ) * z) hunf
    simp only [← mul_assoc] at hsolve
    have hcan1 : ((3 / Real.pi ^ 2 : ℝ) : ℂ) * ((Real.pi ^ 2 / 3 : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [hpi, h3]
    rw [hcan1, one_mul] at hsolve
    rw [← hsolve]
    congr 1; push_cast; field_simp [hpi]
  -- Step 3: Periodize `x` from `[-R, R]` to `[0, 1]` and expand in Fourier series via `has_pointwise_sum_fourier_series_of_summable`!
  let N_R : ℕ := ⌈R⌉₊ + 1
  have hNR_gt : R < (N_R : ℝ) := lt_of_le_of_lt (Nat.le_ceil R) (by dsimp [N_R]; push_cast; linarith)
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hper_x_sum : ∀ y ∈ Set.Icc (a * Y) (b * Y),
      (∫ x in (-R)..R, q_d x y * uv0 x y) =
      ∑' h : ℤ, liftFourierMode Q R h d y *
        ∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
    have huv_per : ∀ x : ℝ, uv0 (x + 1) y = uv0 x y := fun x => by
      simp only [uv0, hy_pos, ↓reduceDIte, RealFourierExpansions.projX_iwasawaRaw_add_one]
    have huv_per_z : ∀ (m : ℤ) (x : ℝ), uv0 (x + (m : ℝ)) y = uv0 x y := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
          intro x
          rw [show x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + ((k : ℤ) : ℝ)) + 1 by push_cast; ring, huv_per]
          exact ih x
      | pred k ih =>
          intro x
          rw [← huv_per, show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (((-(k : ℤ) : ℤ) : ℝ)) by push_cast; ring]
          exact ih x
    have hcont_prod : Continuous (fun x : ℝ => q_d x y * uv0 x y) :=
      (hqd_cont.comp (continuous_id.prodMk continuous_const)).mul
        (continuousOn_univ.mp (huv0_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩))
    have hcont_uv : Continuous (fun x : ℝ => uv0 x y) :=
      continuousOn_univ.mp (huv0_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩)
    -- Step 3a: Define the `1`-periodic periodization `β_d x := ∑' m : ℤ, q_d (x + m) y`!
    let β_d : ℝ → ℂ := fun x => ∑' m : ℤ, q_d (x + (m : ℝ)) y
    have hβ_eq_fin : ∀ (A : ℝ) (M_A : ℕ), R + A + 1 < (M_A : ℝ) →
        ∀ x : ℝ, |x| ≤ A → β_d x = ∑ m ∈ Finset.Icc (-(M_A : ℤ)) (M_A : ℤ), q_d (x + (m : ℝ)) y := by
      intro A M_A hMA x hx
      dsimp only [β_d]
      refine tsum_eq_sum fun m hm => ?_
      apply hqd_supp; left
      simp only [Finset.mem_Icc] at hm
      have hmo : m < -(M_A : ℤ) ∨ (M_A : ℤ) < m := by omega
      have hxb := abs_le.mp hx
      rcases hmo with h | h
      · have hle : (m : ℝ) ≤ -(M_A : ℝ) := by exact_mod_cast h.le
        have hlt : x + (m : ℝ) < -R := by linarith
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : (M_A : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.le
        have hgt : R < x + (m : ℝ) := by linarith
        rw [abs_of_pos (by linarith)]; linarith
    have hβ_cont : Continuous β_d := by
      rw [continuous_iff_continuousAt]; intro x₀
      let M₀ : ℕ := ⌈R + (|x₀| + 1) + 1⌉₊ + 1
      have hM₀ : R + (|x₀| + 1) + 1 < (M₀ : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [M₀]; push_cast; linarith)
      have hev : β_d =ᶠ[nhds x₀] fun x => ∑ m ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ), q_d (x + (m : ℝ)) y := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by linarith : |x₀| < |x₀| + 1)] with x hx
        exact hβ_eq_fin (|x₀| + 1) M₀ hM₀ x hx.le
      exact (continuous_finsetSum _ fun m _ =>
        hqd_cont.comp ((continuous_id.add continuous_const).prodMk continuous_const)).continuousAt.congr hev.symm
    have hβ_per : Function.Periodic β_d 1 := fun x => by
      dsimp only [β_d]
      let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
      rw [← e.tsum_eq (fun m => q_d (x + (m : ℝ)) y)]
      congr 1; funext m; congr 1
      change x + 1 + (m : ℝ) = x + ((m + 1 : ℤ) : ℝ)
      push_cast; ring
    -- General periodization integral identity: for any continuous `1`-periodic `w : ℝ → ℂ`,
    -- `∫ x in 0..1, β_d x * w x = ∫ x in (-R)..R, q_d x y * w x`!
    have hper_int : ∀ (w : ℝ → ℂ), Continuous w → Function.Periodic w 1 →
        (∫ x in (0 : ℝ)..1, β_d x * w x) = ∫ x in (-R)..R, q_d x y * w x := by
      intro w hw_cont hw_per
      have hw_per_z : ∀ (m : ℤ) (x : ℝ), w (x + (m : ℝ)) = w x := by
        intro m
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ k ih =>
            intro x
            rw [show x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + ((k : ℤ) : ℝ)) + 1 by push_cast; ring, hw_per]
            exact ih x
        | pred k ih =>
            intro x
            rw [← hw_per, show x + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (((-(k : ℤ) : ℤ) : ℝ)) by push_cast; ring]
            exact ih x
      let M₁ : ℕ := ⌈R + 2⌉₊ + 1
      have hM₁_gt : R + 1 + 1 < (M₁ : ℝ) := by
        have h1 : R + 2 ≤ (⌈R + 2⌉₊ : ℝ) := Nat.le_ceil (R + 2)
        dsimp only [M₁]; push_cast; linarith
      have hM₁_R : R < (M₁ : ℝ) := by linarith
      have hcongr_01 : (∫ x in (0 : ℝ)..1, β_d x * w x) =
          ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ), q_d (x + (m : ℝ)) y * w x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [hβ_eq_fin 1 M₁ hM₁_gt x (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩), Finset.sum_mul]
      rw [hcongr_01, intervalIntegral.integral_finsetSum (f := fun (m : ℤ) (x : ℝ) => q_d (x + (m : ℝ)) y * w x) fun m _ =>
        ((hqd_cont.comp ((continuous_id.add continuous_const).prodMk continuous_const)).mul hw_cont).intervalIntegrable 0 1]
      have hshift_m : ∀ m : ℤ,
          (∫ x in (0 : ℝ)..1, q_d (x + (m : ℝ)) y * w x) =
          ∫ u in (m : ℝ)..((m : ℝ) + 1), q_d u y * w u := fun m => by
        have h1 : (∫ x in (0 : ℝ)..1, q_d (x + (m : ℝ)) y * w x) =
            ∫ x in (0 : ℝ)..1, q_d (x + (m : ℝ)) y * w (x + (m : ℝ)) :=
          intervalIntegral.integral_congr fun x _ => by rw [hw_per_z]
        rw [h1, intervalIntegral.integral_comp_add_right (fun u => q_d u y * w u) (m : ℝ), zero_add, add_comm]
      simp_rw [hshift_m]
      have hsum_adj : ∑ m ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ), ∫ u in (m : ℝ)..((m : ℝ) + 1), q_d u y * w u =
          ∫ u in (-(M₁ : ℝ))..(((M₁ : ℤ) + 1 : ℤ) : ℝ), q_d u y * w u := by
        have hIcc : Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ) =
            (Finset.range (2 * M₁ + 1)).image (fun i : ℕ => -(M₁ : ℤ) + (i : ℤ)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; refine ⟨(m + M₁).toNat, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
        have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (a := fun i : ℕ => (-(M₁ : ℝ)) + (i : ℝ)) (n := 2 * M₁ + 1)
          (f := fun u => q_d u y * w u)
          (fun i _ => ((hqd_cont.comp (continuous_id.prodMk continuous_const)).mul hw_cont).intervalIntegrable _ _)
        have hlhs : ∑ i ∈ Finset.range (2 * M₁ + 1), ∫ u in (-(M₁ : ℤ) + (i : ℤ) : ℤ)..(((-(M₁ : ℤ) + (i : ℤ) : ℤ) : ℝ) + 1), q_d u y * w u =
            ∑ i ∈ Finset.range (2 * M₁ + 1), ∫ u in (-(M₁ : ℝ) + (i : ℝ))..(-(M₁ : ℝ) + ((i + 1 : ℕ) : ℝ)), q_d u y * w u := by
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; congr 1; ring
        rw [hlhs, h1]; push_cast; congr 1 <;> ring
      rw [hsum_adj]
      -- Trim `[-(M₁), M₁ + 1]` down to `[-R, R]` since `q_d u y = 0` for `|u| > R`!
      have hc_qw : Continuous (fun u : ℝ => q_d u y * w u) :=
        (hqd_cont.comp (continuous_id.prodMk continuous_const)).mul hw_cont
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc_qw.intervalIntegrable (-(M₁ : ℝ)) (-R))
          (hc_qw.intervalIntegrable (-R) (((M₁ : ℤ) + 1 : ℤ) : ℝ)),
        ← intervalIntegral.integral_add_adjacent_intervals (hc_qw.intervalIntegrable (-R) R)
          (hc_qw.intervalIntegrable R (((M₁ : ℤ) + 1 : ℤ) : ℝ))]
      have hL0 : ∫ u in (-(M₁ : ℝ))..(-R), q_d u y * w u = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        have habs : R < |u| := by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2]
        rw [hqd_supp u y (Or.inl habs), zero_mul]
      have hR0 : ∫ u in R..(((M₁ : ℤ) + 1 : ℤ) : ℝ), q_d u y * w u = 0 := by
        rw [intervalIntegral.integral_of_le (by push_cast; linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        have habs : R < |u| := by rw [abs_of_pos (by linarith [hu.1])]; exact hu.1
        rw [hqd_supp u y (Or.inl habs), zero_mul]
      rw [hL0, hR0, zero_add, add_zero]
    -- Step 3b: Lift `β_d` to `C(AddCircle (1 : ℝ), ℂ)` and apply `has_pointwise_sum_fourier_series_of_summable`!
    let β_circ : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hβ_per.lift, continuous_coinduced_dom.mpr hβ_cont⟩
    have hfc_eq : ∀ h : ℤ, fourierCoeff (β_circ : AddCircle (1 : ℝ) → ℂ) h = liftFourierMode Q R h d y := by
      intro h
      rw [fourierCoeff_eq_intervalIntegral _ h 0]
      simp only [zero_add, div_one, one_smul]
      have hfourier : ∀ x : ℝ, (fourier (-h) (x : AddCircle (1 : ℝ)) : ℂ) =
          Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := fun x => by
        rw [fourier_coe_apply]; push_cast; congr 1; ring
      have heq1 : (∫ x in (0 : ℝ)..1, (fourier (-h) (x : AddCircle (1 : ℝ)) : ℂ) • β_circ (x : AddCircle (1 : ℝ))) =
          ∫ x in (0 : ℝ)..1, β_d x * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [hfourier, smul_eq_mul, mul_comm]; rfl
      rw [heq1]
      have hexp_per : Function.Periodic (fun x : ℝ => Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))) 1 := by
        intro x
        dsimp only
        have hsplit : -(2 * Real.pi * (h : ℂ) * ((x + 1 : ℝ) : ℂ) * Complex.I) =
            -(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I) + ((-h : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper_int (fun x : ℝ => Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)))
        (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)) hexp_per]
      -- Swap `θ` and `x` integrals in `liftFourierMode`!
      unfold liftFourierMode
      have hswap_xq : (∫ x in (-R)..R, q_d x y * Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))) =
          ((1 / Real.pi : ℝ) : ℂ) * ∫ x in (-R)..R, ∫ θ in (0 : ℝ)..Real.pi,
            RealPropLift.iwasawaPullbackG Q (x, y, θ) *
              Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) *
              Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)) := by
        dsimp only [q_d]
        simp_rw [mul_assoc, intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
        refine intervalIntegral.integral_congr fun θ _ => by ring
      rw [hswap_xq]; congr 1
      simp_rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        intervalIntegral.integral_of_le Real.pi_pos.le]
      have h_int : Integrable (Function.uncurry fun x θ =>
          RealPropLift.iwasawaPullbackG Q (x, y, θ) *
            Complex.exp (-(2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) *
            Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I)))
          ((volume.restrict (Set.Ioc (-R) R)).prod (volume.restrict (Set.Ioc (0 : ℝ) Real.pi))) := by
        rw [Measure.prod_restrict]
        have hc : Continuous (fun p : ℝ × ℝ =>
            RealPropLift.iwasawaPullbackG Q (p.1, y, p.2) *
              Complex.exp (-(2 * Real.pi * (h : ℂ) * (p.1 : ℂ) * Complex.I)) *
              Complex.exp (-(2 * (d : ℂ) * (p.2 : ℂ) * Complex.I))) :=
          ((hQ_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).mul
            (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const).neg))).mul
            (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).neg))
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap h_int
    have hsumm_fc : Summable (fourierCoeff (β_circ : AddCircle (1 : ℝ) → ℂ)) := by
      have hZ := (sum_int_q_add_abs_sq_bounds q H hq hH).1
      refine Summable.of_norm_bounded (g := fun h : ℤ => (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ)) * (q + |(h : ℝ)|) ^ (-2 : ℤ))
        (hZ.mul_left _) fun h => ?_
      rw [hfc_eq h]
      exact (hβ_bdd h y hy.1 hy.2).trans (le_of_eq (by ring))
    have hβ_tsum : ∀ x : ℝ, β_d x = ∑' h : ℤ, liftFourierMode Q R h d y *
        Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I) := by
      intro x
      have hhs := has_pointwise_sum_fourier_series_of_summable hsumm_fc (x : AddCircle (1 : ℝ))
      have hval : β_circ (x : AddCircle (1 : ℝ)) = β_d x := rfl
      rw [hval] at hhs
      rw [← hhs.tsum_eq]
      congr 1; funext h
      rw [hfc_eq h, smul_eq_mul, fourier_coe_apply]; push_cast; congr 2; ring
    rw [← hper_int (fun x => uv0 x y) hcont_uv huv_per]
    have hrew_prod : (fun x : ℝ => β_d x * uv0 x y) =
        fun x => ∑' h : ℤ, liftFourierMode Q R h d y * (uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) := by
      funext x; rw [hβ_tsum x, ← tsum_mul_right]; congr 1; funext h; ring
    rw [hrew_prod, intervalIntegral.integral_of_le zero_le_one]
    -- Swap `∫ x in Ioc 0 1` and `∑' h : ℤ` via `integral_tsum`!
    obtain ⟨B_uv, hB_uv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont_uv.continuousOn
    have hterm_int : ∀ h : ℤ, IntegrableOn
        (fun x : ℝ => liftFourierMode Q R h d y * (uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)))
        (Set.Ioc 0 1) volume := fun h =>
      ((continuous_const.mul (hcont_uv.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hsumm_norm : Summable (fun h : ℤ => ∫ x in Set.Ioc (0 : ℝ) 1,
        ‖liftFourierMode Q R h d y * (uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖) := by
      have hZ := (sum_int_q_add_abs_sq_bounds q H hq hH).1
      refine Summable.of_nonneg_of_le (fun h => integral_nonneg fun _ => norm_nonneg _) (fun h => ?_)
        (hZ.mul_left (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * max 0 B_uv))
      have hle : ∫ x in Set.Ioc (0 : ℝ) 1,
          ‖liftFourierMode Q R h d y * (uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖ ≤
          ∫ _x in Set.Ioc (0 : ℝ) 1, (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * max 0 B_uv) * (q + |(h : ℝ)|) ^ (-2 : ℤ) := by
        refine setIntegral_mono_on (hterm_int h).norm (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => ?_
        rw [norm_mul, norm_mul]
        have hexp : ‖Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
          have : 2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I = (((2 * Real.pi * (h : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        have h1 := hβ_bdd h y hy.1 hy.2
        have h2 : ‖uv0 x y‖ ≤ max 0 B_uv := (hB_uv x (Set.Ioc_subset_Icc_self hx)).trans (le_max_right _ _)
        calc ‖liftFourierMode Q R h d y‖ * ‖uv0 x y‖
            ≤ (M * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ)) * max 0 B_uv :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      simpa [setIntegral_const] using hle
    rw [integral_tsum (fun h => (hterm_int h).aestronglyMeasurable) (by
      have h1 : (∑' h : ℤ, ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ‖liftFourierMode Q R h d y * (uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖ₑ) =
          ∑' h : ℤ, ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1,
            ‖liftFourierMode Q R h d y * (uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))‖) := by
        congr 1; funext h
        rw [ofReal_integral_eq_lintegral_ofReal (hterm_int h).norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
        refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => (ofReal_norm_eq_enorm _).symm
      rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun h => integral_nonneg fun _ => norm_nonneg _) hsumm_norm]
      exact ENNReal.ofReal_ne_top)]
    congr 1; funext h
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  -- Step 4: Bound `‖∫ y in (a*Y)..(b*Y), y⁻² * ∫ x in (-R)..R, q_d x y * uv0 x y‖` via `hper_x_sum` + Head/Tail split!
  have hstrip_u := strip_L2_bound ha hab hY u k₁ hu_sm hu_wt hu_lp hu_norm
  have hstrip_v := strip_L2_bound ha hab hY v (k₁ + d) hv_sm hv_wt hv_lp hv_norm
  -- Cauchy–Schwarz on `[a*Y, b*Y] × [0, 1]` bounds `∫ y in Icc (a*Y) (b*Y), y⁻² * ∫ x in 0..1, ‖uv0 x y‖`:
  have hCS_uv : ∫ y in Set.Icc (a * Y) (b * Y), y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ ≤
      (Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) := by
    have hpt : ∀ y ∈ Set.Icc (a * Y) (b * Y),
        y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ ≤
        (1 / 2 : ℝ) * (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
            if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) +
        (1 / 2 : ℝ) * (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
            if hy : 0 < y then ‖v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
      have hcu : Continuous (fun x : ℝ => if h : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0) := by
        have h1 : Continuous (fun x : ℝ => ‖iwasawaPullback u (x, y, 0)‖ ^ 2) :=
          (continuousOn_univ.mp (hu_sm.continuousOn.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
            fun x _ => hy_pos)).norm.pow 2
        exact h1.congr fun x => by simp [iwasawaPullback, hy_pos]
      have hcv : Continuous (fun x : ℝ => if h : 0 < y then ‖v (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0) := by
        have h1 : Continuous (fun x : ℝ => ‖iwasawaPullback v (x, y, 0)‖ ^ 2) :=
          (continuousOn_univ.mp (hv_sm.continuousOn.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
            fun x _ => hy_pos)).norm.pow 2
        exact h1.congr fun x => by simp [iwasawaPullback, hy_pos]
      have hcuv : Continuous (fun x : ℝ => ‖uv0 x y‖) :=
        (continuousOn_univ.mp (huv0_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩)).norm
      have h1 : ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ ≤
          ∫ x in (0 : ℝ)..1, ((1 / 2 : ℝ) * (if h : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0) +
            (1 / 2 : ℝ) * (if h : 0 < y then ‖v (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0)) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcuv.intervalIntegrable 0 1)
          (((continuous_const.mul hcu).add (continuous_const.mul hcv)).intervalIntegrable 0 1) fun x _ => ?_
        simp only [uv0, hy_pos, ↓reduceDIte, norm_mul, norm_star]
        nlinarith [sq_nonneg (‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy_pos⟩ 0))‖ - ‖v (projX (iwasawaRaw ⟨⟨x, y⟩, hy_pos⟩ 0))‖)]
      rw [intervalIntegral.integral_add
        (f := fun x => (1 / 2 : ℝ) * (if h : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0))
        (g := fun x => (1 / 2 : ℝ) * (if h : 0 < y then ‖v (projX (iwasawaRaw ⟨⟨x, y⟩, h⟩ 0))‖ ^ 2 else 0))
        ((continuous_const.mul hcu).intervalIntegrable 0 1)
        ((continuous_const.mul hcv).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      have hy2_nn : 0 ≤ y ^ (-2 : ℤ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hy2_nn]
    have hc_int : ∀ (w : PhaseSpaceX → ℂ), IsSmoothOnX w →
        IntegrableOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖w (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) (Set.Icc (a * Y) (b * Y)) volume := by
      intro w hw
      have h1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          ‖iwasawaPullback w (x, max (a * Y) y, 0)‖ ^ 2) (Set.Icc (a * Y) (b * Y)) := by
        refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne') ?_
        have hgc : Continuous (Function.uncurry fun (y x : ℝ) => ‖iwasawaPullback w (x, max (a * Y) y, 0)‖ ^ 2) :=
          (continuousOn_univ.mp (hw.continuousOn.comp
            (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
            fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).norm.pow 2
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).continuousOn
      exact (h1.congr fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
        congr 1; refine intervalIntegral.integral_congr fun x _ => by simp [iwasawaPullback, hy_pos, max_eq_right hy.1]).integrableOn_Icc
    have hc_uv : IntegrableOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖) (Set.Icc (a * Y) (b * Y)) volume := by
      have h1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          ‖iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0))‖) (Set.Icc (a * Y) (b * Y)) := by
        refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne') ?_
        have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
            ‖iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0))‖) :=
          ((continuousOn_univ.mp (hu_sm.continuousOn.comp
            (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
            fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
            (continuousOn_univ.mp (hv_sm.continuousOn.comp
              (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
              fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).star).norm
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).continuousOn
      exact (h1.congr fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
        congr 1; refine intervalIntegral.integral_congr fun x _ => by simp [uv0, iwasawaPullback, hy_pos, max_eq_right hy.1]).integrableOn_Icc
    have hle := setIntegral_mono_on hc_uv
      (((hc_int u hu_sm).const_mul (1 / 2 : ℝ)).add ((hc_int v hv_sm).const_mul (1 / 2 : ℝ)))
      measurableSet_Icc hpt
    have hadd_eq : ∫ y in Set.Icc (a * Y) (b * Y),
        (((fun x : ℝ => (1 / 2 : ℝ) * (x ^ (-2 : ℤ) * ∫ x_1 in (0 : ℝ)..1,
            if hy : 0 < x then ‖u (projX (iwasawaRaw ⟨⟨x_1, x⟩, hy⟩ 0))‖ ^ 2 else 0)) +
          fun x : ℝ => (1 / 2 : ℝ) * (x ^ (-2 : ℤ) * ∫ x_1 in (0 : ℝ)..1,
            if hy : 0 < x then ‖v (projX (iwasawaRaw ⟨⟨x_1, x⟩, hy⟩ 0))‖ ^ 2 else 0)) y) =
        (1 / 2 : ℝ) * (∫ y in Set.Icc (a * Y) (b * Y), y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖u (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) +
        (1 / 2 : ℝ) * (∫ y in Set.Icc (a * Y) (b * Y), y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          if hy : 0 < y then ‖v (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))‖ ^ 2 else 0) := by
      simp only [Pi.add_apply]
      rw [integral_add ((hc_int u hu_sm).const_mul _) ((hc_int v hv_sm).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hadd_eq] at hle
    linarith [hstrip_u, hstrip_v]
  -- Pointwise norm bound on `y ∈ [a*Y, b*Y]` and Tonelli (`lintegral_tsum`) over `h : ℤ`!
  let I_h : ℤ → ℝ → ℝ := fun h y =>
    y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖
  have hIh_cont : ∀ h : ℤ, ContinuousOn (I_h h) (Set.Icc (a * Y) (b * Y)) := fun h => by
    have h1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1,
        (iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0))) *
          Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) (Set.Icc (a * Y) (b * Y)) := by
      refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne') ?_
      have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
          (iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0))) *
            Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) :=
        ((continuousOn_univ.mp (hu_sm.continuousOn.comp
          (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
          fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
          (continuousOn_univ.mp (hv_sm.continuousOn.comp
            (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
            fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).star).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).norm.continuousOn
    exact h1.congr fun y hy => by
      have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
      dsimp only [I_h]; congr 2; refine intervalIntegral.integral_congr fun x _ => by
        simp [uv0, iwasawaPullback, hy_pos, max_eq_right hy.1]
  have hIh_tail_le : ∀ h : ℤ, ∫ y in Set.Icc (a * Y) (b * Y), I_h h y ≤
      (Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) := by
    intro h
    have hpt : ∀ y ∈ Set.Icc (a * Y) (b * Y), I_h h y ≤ y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ := by
      intro y hy
      dsimp only [I_h]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
        (f := fun x : ℝ => uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I))
      refine hle.trans (le_of_eq (intervalIntegral.integral_congr fun x _ => ?_))
      rw [norm_mul]
      have hexp : ‖Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
        have : 2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I = (((2 * Real.pi * (h : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    have hc_uv : IntegrableOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖) (Set.Icc (a * Y) (b * Y)) volume := by
      have h1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1,
          ‖iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0))‖) (Set.Icc (a * Y) (b * Y)) := by
        refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne') ?_
        have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
            ‖iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0))‖) :=
          ((continuousOn_univ.mp (hu_sm.continuousOn.comp
            (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
            fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
            (continuousOn_univ.mp (hv_sm.continuousOn.comp
              (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
              fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).star).norm
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).continuousOn
      exact (h1.congr fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
        congr 1; refine intervalIntegral.integral_congr fun x _ => by simp [uv0, iwasawaPullback, hy_pos, max_eq_right hy.1]).integrableOn_Icc
    exact (setIntegral_mono_on (hIh_cont h).integrableOn_Icc hc_uv measurableSet_Icc hpt).trans hCS_uv
  -- Combine into the final norm bound!
  obtain ⟨hZ_sum, hZ_full, hZ_tail⟩ := sum_int_q_add_abs_sq_bounds q H hq hH
  let coeff : ℤ → ℝ := fun h => if h = 0 then 0 else M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ)
  have hpt_y : ∀ y ∈ Set.Icc (a * Y) (b * Y),
      ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖ ≤
        ∑' h : ℤ, coeff h * I_h h y := by
    intro y hy
    rw [hper_x_sum y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsumm_y : Summable (fun h : ℤ => ‖liftFourierMode Q R h d y *
        ∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) := by
      have hbdd_y : ∀ h : ℤ, ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤
          ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ := fun h => by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq (intervalIntegral.integral_congr fun x _ => ?_))
        rw [norm_mul]
        have hexp : ‖Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
          have : 2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I = (((2 * Real.pi * (h : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_)
        (hZ_sum.mul_left (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖))
      rw [norm_mul]
      calc ‖liftFourierMode Q R h d y‖ * ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖
          ≤ (M * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ)) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ :=
            mul_le_mul (hβ_bdd h y hy.1 hy.2) (hbdd_y h) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hnorm_tsum := norm_tsum_le_tsum_norm hsumm_y
    have hmul_le : y ^ (-2 : ℤ) * ‖∑' h : ℤ, liftFourierMode Q R h d y *
          ∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤
        ∑' h : ℤ, y ^ (-2 : ℤ) * ‖liftFourierMode Q R h d y *
          ∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ := by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hnorm_tsum (by positivity)
    refine hmul_le.trans ?_
    have hsumm_rhs : Summable (fun h : ℤ => coeff h * I_h h y) := by
      have huv_nn : 0 ≤ ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
      have hq_pos : 0 < q := by linarith
      refine Summable.of_nonneg_of_le (fun h => mul_nonneg (by dsimp [coeff]; split_ifs <;> positivity) (by dsimp [I_h]; positivity))
        (fun h => ?_) (hZ_sum.mul_left (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖)))
      dsimp only [coeff, I_h]
      split_ifs
      · simp; positivity
      · have hle_x : ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤
            ∫ x in (0 : ℝ)..1, ‖uv0 x y‖ := by
          refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq (intervalIntegral.integral_congr fun x _ => ?_))
          rw [norm_mul]
          have hexp : ‖Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
            have : 2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I = (((2 * Real.pi * (h : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, mul_one]
        calc M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) *
              (y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖)
            ≤ M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (y ^ (-2 : ℤ) * ∫ x in (0 : ℝ)..1, ‖uv0 x y‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_x (by positivity)) (by positivity)
          _ = _ := by ring
    refine (hsumm_y.mul_left _).tsum_le_tsum (fun h => ?_) hsumm_rhs
    by_cases hh : h = 0
    · subst hh; simp [hβ_zero y hy.1 hy.2, coeff]
    · simp only [coeff, hh, ↓reduceIte, I_h, norm_mul]
      calc y ^ (-2 : ℤ) * (‖liftFourierMode Q R h d y‖ *
              ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖)
          ≤ y ^ (-2 : ℤ) * ((M * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ)) *
              ‖∫ x in (0 : ℝ)..1, uv0 x y * Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hβ_bdd h y hy.1 hy.2) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
  -- Integrate `hpt_y` over `y ∈ [a*Y, b*Y]` using `lintegral_tsum`, then split `|h| ≤ H` vs `|h| > H`!
  have hsum_int_le : (∫ y in Set.Icc (a * Y) (b * Y),
        ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖) ≤
      (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
        (4 * (B_head / q) + (4 * Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) / H) := by
    have hcont_lhs : ContinuousOn (fun y : ℝ => ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖)
        (Set.Icc (a * Y) (b * Y)) := by
      have h1 : ContinuousOn (fun y : ℝ => ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R,
          q_d x y * (iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0)))‖)
          (Set.Icc (a * Y) (b * Y)) := by
        refine (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ)
          fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne')) ?_).norm
        have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
            q_d x y * (iwasawaPullback u (x, max (a * Y) y, 0) * star (iwasawaPullback v (x, max (a * Y) y, 0)))) :=
          (hqd_cont.comp (continuous_snd.prodMk continuous_fst)).mul
            ((continuousOn_univ.mp (hu_sm.continuousOn.comp
              (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
              fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
              (continuousOn_univ.mp (hv_sm.continuousOn.comp
                (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
                fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).star)
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc (-R) R).continuousOn
      exact h1.congr fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
        congr 2; refine intervalIntegral.integral_congr fun x _ => by simp [uv0, iwasawaPullback, hy_pos, max_eq_right hy.1]
    have hlin_le : ENNReal.ofReal (∫ y in Set.Icc (a * Y) (b * Y),
          ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖) ≤
        ENNReal.ofReal ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
          (4 * (B_head / q) + (4 * Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) / H)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcont_lhs.integrableOn_Icc (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      have hmeas_h : ∀ h : ℤ, AEMeasurable (fun y : ℝ => ENNReal.ofReal (coeff h * I_h h y))
          (volume.restrict (Set.Icc (a * Y) (b * Y))) := fun h =>
        (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hIh_cont h))).aemeasurable measurableSet_Icc
      have htsum_real_le : (∑' h : ℤ, coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y) ≤
          (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
            (4 * (B_head / q) + (4 * Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) / H) := by
        let K_tail : ℝ := (Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹)
        have hpt_h : ∀ h : ℤ, coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y ≤
            (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * B_head) * (if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) +
            (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * K_tail) * (if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) := by
          intro h
          by_cases hh : h = 0
          · subst hh; simp [coeff]; positivity
          · by_cases hH_le : (|h| : ℝ) ≤ H
            · simp only [coeff, hh, hH_le, ↓reduceIte, mul_zero, add_zero]
              have hh1 : 1 ≤ |h| := Int.one_le_abs hh
              have h1 := hhead h hh1 hH_le
              calc M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) *
                    ∫ y in Set.Icc (a * Y) (b * Y), I_h h y
                  ≤ M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) * B_head :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = _ := by ring
            · simp only [coeff, hh, hH_le, ↓reduceIte]
              have h1 := hIh_tail_le h
              have hnn1 : 0 ≤ M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * B_head * (q + |(h : ℝ)|) ^ (-2 : ℤ) := by positivity
              calc M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) *
                    ∫ y in Set.Icc (a * Y) (b * Y), I_h h y
                  ≤ M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) * K_tail :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ _ := by linarith
        have hs1 : Summable (fun h : ℤ => (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * B_head) *
            (if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ))) :=
          (hZ_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [positivity; exact le_rfl])).mul_left _
        have hs2 : Summable (fun h : ℤ => (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * K_tail) *
            (if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ))) :=
          (hZ_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [positivity; exact le_rfl])).mul_left _
        have hs_lhs : Summable (fun h : ℤ => coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y) :=
          (hs1.add hs2).of_nonneg_of_le (fun h => mul_nonneg (by dsimp [coeff]; split_ifs <;> positivity)
            (setIntegral_nonneg measurableSet_Icc fun y _ => by dsimp [I_h]; positivity)) hpt_h
        calc ∑' h : ℤ, coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y
            ≤ ∑' h : ℤ, ((M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * B_head) *
                  (if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) +
                (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * K_tail) *
                  (if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ))) :=
              hs_lhs.tsum_le_tsum hpt_h (hs1.add hs2)
          _ = (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * B_head) *
                (∑' h : ℤ, if h = 0 then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) +
              (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * K_tail) *
                (∑' h : ℤ, if (|h| : ℝ) ≤ H then (0 : ℝ) else (q + |(h : ℝ)|) ^ (-2 : ℤ)) := by
              rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left]
          _ ≤ (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * B_head) * (4 / q) +
              (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * K_tail) * (4 / H) :=
              add_le_add (mul_le_mul_of_nonneg_left hZ_full (by positivity))
                (mul_le_mul_of_nonneg_left hZ_tail (by positivity))
          _ = (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
                (4 * (B_head / q) + (4 * Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) / H) := by
              dsimp only [K_tail]; ring
      have hsumm_c : Summable (fun h : ℤ => coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y) := by
        let K_tail : ℝ := (Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹)
        refine (hZ_sum.mul_left (M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * K_tail)).of_nonneg_of_le
          (fun h => mul_nonneg (by dsimp [coeff]; split_ifs <;> positivity)
            (setIntegral_nonneg measurableSet_Icc fun y _ => by dsimp [I_h]; positivity)) fun h => ?_
        dsimp only [coeff]; split_ifs
        · simp; positivity
        · calc M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) *
                ∫ y in Set.Icc (a * Y) (b * Y), I_h h y
              ≤ M * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (q + |(h : ℝ)|) ^ (-2 : ℤ) * K_tail :=
                mul_le_mul_of_nonneg_left (hIh_tail_le h) (by positivity)
            _ = _ := by ring
      calc ∫⁻ y in Set.Icc (a * Y) (b * Y),
            ENNReal.ofReal ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖
          ≤ ∫⁻ y in Set.Icc (a * Y) (b * Y), ∑' h : ℤ, ENNReal.ofReal (coeff h * I_h h y) :=
            setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun y hy =>
              (ENNReal.ofReal_le_ofReal (hpt_y y hy)).trans
                (ofReal_tsum_le_tsum_ofReal fun h =>
                  mul_nonneg (by dsimp [coeff]; split_ifs <;> positivity) (by dsimp [I_h]; positivity)))
        _ = ∑' h : ℤ, ∫⁻ y in Set.Icc (a * Y) (b * Y), ENNReal.ofReal (coeff h * I_h h y) :=
            lintegral_tsum hmeas_h
        _ = ∑' h : ℤ, ENNReal.ofReal (coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y) := by
            congr 1; funext h
            rw [← ofReal_integral_eq_lintegral_ofReal ((hIh_cont h).integrableOn_Icc.const_mul (coeff h))
              (ae_restrict_of_forall_mem measurableSet_Icc fun y _ =>
                mul_nonneg (by dsimp [coeff]; split_ifs <;> positivity) (by dsimp [I_h]; positivity)),
              integral_const_mul]
        _ = ENNReal.ofReal (∑' h : ℤ, coeff h * ∫ y in Set.Icc (a * Y) (b * Y), I_h h y) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun h => mul_nonneg (by dsimp [coeff]; split_ifs <;> positivity)
              (setIntegral_nonneg measurableSet_Icc fun y _ => by dsimp [I_h]; positivity)) hsumm_c).symm
        _ ≤ ENNReal.ofReal ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
              (4 * (B_head / q) + (4 * Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) / H)) :=
            ENNReal.ofReal_le_ofReal htsum_real_le
    have hnn_lhs : 0 ≤ ∫ y in Set.Icc (a * Y) (b * Y),
        ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖ :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
    rwa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal (by positivity)] at h1
  rw [hunf_y, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3 / Real.pi)]
  have hint_norm : ‖∫ y in (a * Y)..(b * Y), ((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖ ≤
      ∫ y in Set.Icc (a * Y) (b * Y), ‖((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖ := by
    rw [intervalIntegral.integral_of_le hc₁₂.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  calc (3 / Real.pi) * ‖∫ y in (a * Y)..(b * Y), ((y ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ x in (-R)..R, q_d x y * uv0 x y‖
      ≤ (3 / Real.pi) * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
          (4 * (B_head / q) + (4 * Real.pi / 3) * max 1 (4 / a) * (1 + Y⁻¹) / H)) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans hsum_int_le) (by positivity)
    _ = (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
          ((12 / Real.pi) * (B_head / q) + 4 * max 1 (4 / a) * (1 + Y⁻¹) / H) := by
        field_simp [Real.pi_ne_zero]; ring

set_option maxHeartbeats 800000 in
/-- **Maass general-scale `(q, Y)` unfolding from a compact box lift (`maass_unfold_from_lift`):**
    Combines `unfold_strip_fourier_split`, `RealFourierExpansions.maass_horizontal_cross_bound`,
    and `RealKirillovBridge.maass_unfolded_shifted_sum_bound`. -/
theorem maass_unfold_from_lift (inp : PublishedAutomorphicInputs)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (T₁ C : ℝ), inp.T₀_tho ≤ T₁ ∧ 0 < C ∧
      ∀ {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
        (φ : HeckeMaassForm) (Q : GroupG → ℂ) (R Y q Z M : ℝ) (k d : ℤ),
        0 < R →
        T₁ ≤ φ.t →
        1 ≤ q →
        0 ≤ Z →
        0 ≤ M →
        (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ Y →
        Y ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) →
        |(k : ℝ)| ≤ φ.t ^ 2 →
        (∀ (m : ℕ) (h' : ℤ),
          let N : ℕ := 2 ^ m
          φ.t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ φ.t ^ 3 →
          1 ≤ |h'| → (|h'| : ℝ) ≤ (Real.log φ.t) ^ 2 →
          (1 / ((N : ℝ) * inp.L_ad_maass φ)) *
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h'),
              |φ.heckeEig n * φ.heckeEig ((n : ℤ) + h').toNat| ≤ Z) →
        Continuous (RealPropLift.iwasawaPullbackG Q) →
        (∀ g : GroupG,
          ¬(|(RealPropLift.gToH g).re| ≤ R ∧ a * Y ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ b * Y) →
          Q g = 0) →
        (∀ g : GroupG, (∑' γ : LatticeGamma, Q (gammaToG γ * g)) = F.toFun (projX g)) →
        (∀ y : ℝ, a * Y ≤ y → y ≤ b * Y → liftFourierMode Q R 0 d y = 0) →
        (∀ h : ℤ, ∀ y : ℝ, a * Y ≤ y → y ≤ b * Y →
          ‖liftFourierMode Q R h d y‖ ≤ M * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ)) →
        ‖paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d))‖ ≤
          C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
            ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (q * Y) + (1 + Y⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) := by
  obtain ⟨T₁, C_sh, hT₁_tho, hCsh_pos, hshifted⟩ :=
    RealKirillovBridge.maass_unfolded_shifted_sum_bound inp ha hab
  let C : ℝ := max ((12 / Real.pi) * C_sh) (4 * max 1 (4 / a))
  refine ⟨T₁, C, hT₁_tho, lt_of_lt_of_le (by positivity : 0 < (12 / Real.pi) * C_sh) (le_max_left _ _), ?_⟩
  intro K₀ F φ Q R Y q Z M k d hR hT₁ hq hZ hM hY_lo hY_hi hk hZ_all hQ_cont hQ_supp hQ_sum hβ0 hβ_bdd
  have hlog_ge1 : 1 ≤ Real.log φ.t := by
    have : Real.exp 1 ≤ φ.t := by
      have h10 : (10 : ℝ) ^ (7 : ℕ) ≤ φ.t := le_trans inp.hT₀_tho (hT₁_tho.trans hT₁)
      have he4 : Real.exp 1 ≤ 4 := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hp : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        have hhalf : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log φ.t := Real.log_le_log (Real.exp_pos 1) this
  have hH : 1 ≤ (Real.log φ.t) ^ 2 := by nlinarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hY_lo
  have hL_pos : 0 < inp.L_ad_maass φ := inp.L_ad_maass_pos φ
  have hsplit := unfold_strip_fourier_split F k d (φ.psiFun_smooth k) (φ.psiFun_smooth (k + d))
    (φ.psiFun_weight k) (φ.psiFun_weight (k + d)) (φ.psiFun_memLp k) (φ.psiFun_memLp (k + d))
    (φ.psi_orthonormal.1 k) (φ.psi_orthonormal.1 (k + d))
    Q R a b Y q M ((Real.log φ.t) ^ 2) (C_sh * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y)
    hR ha hab hY_pos hq hM hH (by positivity) hQ_cont hQ_supp hQ_sum hβ0 hβ_bdd ?_
  · refine hsplit.trans ?_
    have hdiv_eq : (1 + Y⁻¹) / (Real.log φ.t) ^ 2 = (1 + Y⁻¹) * (Real.log φ.t) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, div_eq_mul_inv, sq]
    have hC1 : (12 / Real.pi) * C_sh ≤ C := le_max_left _ _
    have hC2 : 4 * max 1 (4 / a) ≤ C := le_max_right _ _
    have hnn_dM : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M := by positivity
    have h1 : (12 / Real.pi) * (C_sh * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y / q) ≤
        C * ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (q * Y)) := by
      have : (12 / Real.pi) * (C_sh * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y / q) =
          ((12 / Real.pi) * C_sh) * ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (q * Y)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC1 (by positivity)
    have h2 : 4 * max 1 (4 / a) * (1 + Y⁻¹) / (Real.log φ.t) ^ 2 ≤
        C * ((1 + Y⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) := by
      have : 4 * max 1 (4 / a) * (1 + Y⁻¹) / (Real.log φ.t) ^ 2 =
          (4 * max 1 (4 / a)) * ((1 + Y⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) := by rw [← hdiv_eq]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC2 (by positivity)
    calc (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
          ((12 / Real.pi) * (C_sh * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y / q) +
            4 * max 1 (4 / a) * (1 + Y⁻¹) / (Real.log φ.t) ^ 2)
        ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
            (C * ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (q * Y)) + C * ((1 + Y⁻¹) * (Real.log φ.t) ^ (-2 : ℤ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hnn_dM
      _ = _ := by ring
  -- Verify head bound for `1 ≤ |h| ≤ (log t)²` using `maass_horizontal_cross_bound` + Tonelli + `maass_unfolded_shifted_sum_bound`!
  intro h hh1 hh_hi
  have hsh := hshifted φ Y Z k d h hT₁ hZ hY_lo hY_hi hk hh1 hh_hi hZ_all
  let term_ny : ℤ → ℝ → ℝ := fun n y =>
    if n = 0 ∨ n + h = 0 then 0 else
      (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
        Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
      ((Real.pi / (6 * inp.L_ad_maass φ)) *
        ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
        ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2)
  have hterm_eq_fc : ∀ (n : ℤ) (y : ℝ) (hy : 0 < y),
      term_ny n y = (‖RealFourierExpansions.xFourierCoeff (φ.psiFun k) n y‖ *
        ‖RealFourierExpansions.xFourierCoeff (φ.psiFun (k + d)) (n + h) y‖) / y ^ 2 := by
    intro n y hy
    obtain ⟨C_φ, hC_sq, hcoeff⟩ := RealFourierExpansions.maass_psiFun_fourier_coeff inp φ
    rw [RealFourierExpansions.xFourierCoeff_eq_integral _ _ _ hy,
      RealFourierExpansions.xFourierCoeff_eq_integral _ _ _ hy,
      hcoeff k n y hy, hcoeff (k + d) (n + h) y hy]
    dsimp only [term_ny]
    by_cases h0 : n = 0 ∨ n + h = 0
    · rw [if_pos h0]; rcases h0 with rfl | hnh
      · simp
      · simp [hnh]
    · rw [if_neg h0]; push Not at h0
      simp only [h0.1, h0.2, ↓reduceIte, norm_mul, φ.phase_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), abs_mul]
      have habs1 : |(if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ)| = 1 := by rw [abs_pow]; split_ifs <;> simp
      have habs2 : |(if ((n + h : ℤ) : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ)| = 1 := by rw [abs_pow]; split_ifs <;> simp
      have hC_mul : ‖C_φ‖ * ‖C_φ‖ = Real.pi / (6 * inp.L_ad_maass φ) := by rw [← sq, hC_sq]
      rw [habs1, habs2, mul_one, mul_one]
      have h1 : (|φ.heckeEig n.natAbs| / Real.sqrt (n.natAbs : ℝ) * ‖C_φ‖ * ‖kirillovJ φ.t k ((n : ℝ) * y)‖) *
            (|φ.heckeEig (n + h).natAbs| / Real.sqrt ((n + h).natAbs : ℝ) * ‖C_φ‖ *
              ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖) =
          (|φ.heckeEig n.natAbs| * |φ.heckeEig (n + h).natAbs| /
            (Real.sqrt (n.natAbs : ℝ) * Real.sqrt ((n + h).natAbs : ℝ))) *
          ((‖C_φ‖ * ‖C_φ‖) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖) := by ring
      rw [h1, hC_mul]; ring
  have hfc_cont : ∀ (k' n : ℤ), ContinuousOn (fun y : ℝ => ‖RealFourierExpansions.xFourierCoeff (φ.psiFun k') n y‖)
      (Set.Icc (a * Y) (b * Y)) := fun k' n => by
    have hc₁ : 0 < a * Y := mul_pos ha hY_pos
    have h1 : ContinuousOn (fun y : ℝ => ‖∫ x in (0 : ℝ)..1, iwasawaPullback (φ.psiFun k') (x, max (a * Y) y, 0) *
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖) (Set.Icc (a * Y) (b * Y)) := by
      have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
          iwasawaPullback (φ.psiFun k') (x, max (a * Y) y, 0) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) :=
        (continuousOn_univ.mp ((φ.psiFun_smooth k').continuousOn.comp
          (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
          fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
          (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const).neg))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).norm.continuousOn
    exact h1.congr fun y hy => by
      have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
      rw [RealFourierExpansions.xFourierCoeff_eq_integral _ _ _ hy_pos]
      congr 1; refine intervalIntegral.integral_congr fun x _ => by simp [iwasawaPullback, hy_pos, max_eq_right hy.1]
  have hterm_cont : ∀ n : ℤ, ContinuousOn (term_ny n) (Set.Icc (a * Y) (b * Y)) := fun n => by
    have hc₁ : 0 < a * Y := mul_pos ha hY_pos
    refine (((hfc_cont k n).mul (hfc_cont (k + d) (n + h))).div (continuousOn_id.pow 2)
      fun y hy => pow_ne_zero 2 (lt_of_lt_of_le hc₁ hy.1).ne').congr fun y hy => ?_
    exact hterm_eq_fc n y (lt_of_lt_of_le hc₁ hy.1)
  have hsumm_sh : Summable (fun n : ℤ => if n = 0 ∨ n + h = 0 then (0 : ℝ) else
      (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
        Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
      ∫ y in Set.Icc (a * Y) (b * Y),
        (Real.pi / (6 * inp.L_ad_maass φ)) *
          ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
          ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2) := by
    obtain ⟨C_hf, hChf_pos, hhf⟩ := RealKirillovBridge.kirillovJ_high_freq 2 (by omega)
    let A_c : ℝ := inp.C_tho ^ 2 * (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
      Real.sqrt Real.pi * Real.sqrt C_hf * ((1 + φ.t + |(k : ℝ)|) / (a * Y)) ^ (2 : ℕ)
    have hnat : Summable (fun m : ℕ => ((m : ℝ) ^ (2 : ℕ))⁻¹) := by
      simpa [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hZ2 : Summable (fun n : ℤ => A_c * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹) :=
      (summable_int_of_nat (by simpa using hnat)
        (((summable_nat_add_iff 1).mpr hnat).congr fun m => by
          have hna : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
          simp only [hna])).mul_left A_c
    refine hZ2.of_nonneg_of_le (fun n => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)) fun n => ?_
    by_cases h0 : n = 0 ∨ n + h = 0
    · rw [if_pos h0]; positivity
    · rw [if_neg h0]; push Not at h0
      have hn1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr h0.1
      have hnh1 : 1 ≤ (n + h).natAbs := Int.natAbs_pos.mpr h0.2
      have hnR : (1 : ℝ) ≤ (n.natAbs : ℝ) := Nat.one_le_cast.mpr hn1
      have hnhR : (1 : ℝ) ≤ ((n + h).natAbs : ℝ) := Nat.one_le_cast.mpr hnh1
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) := by linarith
      have hnh_pos : (0 : ℝ) < ((n + h).natAbs : ℝ) := by linarith
      have hks : |φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
          Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ)) ≤ inp.C_tho ^ 2 := by
        rw [abs_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr hnh_pos))]
        have h1 : |φ.heckeEig n.natAbs| ≤ inp.C_tho * Real.sqrt (n.natAbs : ℝ) :=
          (inp.kim_sarnak φ n.natAbs hn1).trans (mul_le_mul_of_nonneg_left
            (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) inp.hC_tho.le)
        have h2 : |φ.heckeEig (n + h).natAbs| ≤ inp.C_tho * Real.sqrt ((n + h).natAbs : ℝ) :=
          (inp.kim_sarnak φ (n + h).natAbs hnh1).trans (mul_le_mul_of_nonneg_left
            (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hnhR (by norm_num)) inp.hC_tho.le)
        calc |φ.heckeEig n.natAbs| * |φ.heckeEig (n + h).natAbs|
            ≤ (inp.C_tho * Real.sqrt (n.natAbs : ℝ)) * (inp.C_tho * Real.sqrt ((n + h).natAbs : ℝ)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg inp.hC_tho.le (Real.sqrt_nonneg _))
          _ = inp.C_tho ^ 2 * (Real.sqrt (n.natAbs : ℝ) * Real.sqrt ((n + h).natAbs : ℝ)) := by ring
      -- Cauchy–Schwarz on `y ∈ [a*Y, b*Y]`:
      have hint_cs : ∫ y in Set.Icc (a * Y) (b * Y),
          (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
            ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2 ≤
          (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) * Real.sqrt Real.pi *
            Real.sqrt C_hf * ((1 + φ.t + |(k : ℝ)|) / (a * Y)) ^ (2 : ℕ) * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹ := by
        -- Use `‖J_k(n y)‖ * ‖J_{k+d}((n+h)y)‖ / y ≤ (1/2) * (t * ‖J_k(ny)‖² / y + t⁻¹ * ‖J_{k+d}((n+h)y)‖² / y)`
        -- with `t = √(π / (C_hf * ((1+t+|k|)/(|n|aY))^4))`!
        let I1 : ℝ := ∫ y in Set.Icc (a * Y) (b * Y), ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y
        let I2 : ℝ := ∫ y in Set.Icc (a * Y) (b * Y), ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2 / y
        have hI1_le : I1 ≤ C_hf * ((1 + φ.t + |(k : ℝ)|) / ((n.natAbs : ℝ) * a * Y)) ^ (4 : ℕ) := by
          have hnR_ne : (n : ℝ) ≠ 0 := by exact_mod_cast h0.1
          have h_int_v := kirillovJ_sq_div_abs_integrable_of_plancherel φ.t k φ.ht
          have heq_ind : I1 = |(n : ℝ)| * ∫ y : ℝ, ((fun t => (n : ℝ) * t) '' Set.Icc (a * Y) (b * Y)).indicator
              (fun v => ‖kirillovJ φ.t k v‖ ^ 2 / |v|) ((n : ℝ) * y) := by
            dsimp only [I1]; rw [← integral_indicator measurableSet_Icc, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Set.Icc (a * Y) (b * Y)
            · have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
              have hmem : (n : ℝ) * y ∈ (fun t => (n : ℝ) * t) '' Set.Icc (a * Y) (b * Y) := ⟨y, hy, rfl⟩
              dsimp only
              rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem, abs_mul, abs_of_pos hy_pos]
              field_simp [abs_ne_zero.mpr hnR_ne, hy_pos.ne']
            · have hnot : (n : ℝ) * y ∉ (fun t => (n : ℝ) * t) '' Set.Icc (a * Y) (b * Y) := by
                rintro ⟨y', hy', heq⟩; exact hy ((mul_left_cancel₀ hnR_ne heq) ▸ hy')
              dsimp only
              rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot, mul_zero]
          rw [heq_ind, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, ← mul_assoc,
            mul_inv_cancel₀ (abs_ne_zero.mpr hnR_ne), one_mul]
          have himg_meas : MeasurableSet ((fun t : ℝ => (n : ℝ) * t) '' Set.Icc (a * Y) (b * Y)) :=
            (measurableEmbedding_mulLeft₀ hnR_ne).measurableSet_image.mpr measurableSet_Icc
          rw [integral_indicator himg_meas]
          have himg : (fun y : ℝ => (n : ℝ) * y) '' Set.Icc (a * Y) (b * Y) ⊆ {v : ℝ | (n.natAbs : ℝ) * a * Y ≤ |v|} := by
            rintro v ⟨y, hy, rfl⟩; simp only [Set.mem_setOf_eq, abs_mul]
            rw [show |(n : ℝ)| = (n.natAbs : ℝ) by rw [← Int.cast_abs, ← Nat.cast_natAbs],
              abs_of_pos (lt_of_lt_of_le (mul_pos ha hY_pos) hy.1)]
            nlinarith [hy.1]
          exact (setIntegral_mono_set h_int_v.integrableOn (Filter.Eventually.of_forall fun _ => by positivity)
            himg.eventuallySubset).trans (hhf φ.t k ((n.natAbs : ℝ) * a * Y) φ.ht (by positivity))
        have hI2_le : I2 ≤ Real.pi := by
          have hnhR_ne : ((n + h : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0.2
          have h_int_v := kirillovJ_sq_div_abs_integrable_of_plancherel φ.t (k + d) φ.ht
          have heq_ind : I2 = |((n + h : ℤ) : ℝ)| * ∫ y : ℝ, ((fun t => ((n + h : ℤ) : ℝ) * t) '' Set.Icc (a * Y) (b * Y)).indicator
              (fun v => ‖kirillovJ φ.t (k + d) v‖ ^ 2 / |v|) (((n + h : ℤ) : ℝ) * y) := by
            dsimp only [I2]; rw [← integral_indicator measurableSet_Icc, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Set.Icc (a * Y) (b * Y)
            · have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
              have hmem : ((n + h : ℤ) : ℝ) * y ∈ (fun t => ((n + h : ℤ) : ℝ) * t) '' Set.Icc (a * Y) (b * Y) := ⟨y, hy, rfl⟩
              dsimp only
              rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem, abs_mul, abs_of_pos hy_pos]
              field_simp [abs_ne_zero.mpr hnhR_ne, hy_pos.ne']
            · have hnot : ((n + h : ℤ) : ℝ) * y ∉ (fun t => ((n + h : ℤ) : ℝ) * t) '' Set.Icc (a * Y) (b * Y) := by
                rintro ⟨y', hy', heq⟩; exact hy ((mul_left_cancel₀ hnhR_ne heq) ▸ hy')
              dsimp only
              rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot, mul_zero]
          rw [heq_ind, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, ← mul_assoc,
            mul_inv_cancel₀ (abs_ne_zero.mpr hnhR_ne), one_mul]
          have himg_meas : MeasurableSet ((fun t : ℝ => ((n + h : ℤ) : ℝ) * t) '' Set.Icc (a * Y) (b * Y)) :=
            (measurableEmbedding_mulLeft₀ hnhR_ne).measurableSet_image.mpr measurableSet_Icc
          rw [integral_indicator himg_meas, ← RealKirillovBridge.kirillovJ_plancherel φ.t (k + d) φ.ht]
          exact setIntegral_le_integral h_int_v (Filter.Eventually.of_forall fun _ => by positivity)
        set B1 : ℝ := Real.sqrt C_hf * ((1 + φ.t + |(k : ℝ)|) / ((n.natAbs : ℝ) * a * Y)) ^ (2 : ℕ)
        set B2 : ℝ := Real.sqrt Real.pi
        have hB1_pos : 0 < B1 := by
          have ht_pos : 0 < φ.t := by linarith [φ.ht]
          dsimp [B1]; positivity
        have hB2_pos : 0 < B2 := Real.sqrt_pos.mpr Real.pi_pos
        have hB1_sq : B1 ^ 2 = C_hf * ((1 + φ.t + |(k : ℝ)|) / ((n.natAbs : ℝ) * a * Y)) ^ (4 : ℕ) := by
          dsimp [B1]; rw [mul_pow, Real.sq_sqrt hChf_pos.le]; ring
        have hB2_sq : B2 ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have hpt_amgm : ∀ y ∈ Set.Icc (a * Y) (b * Y),
            (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
              ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2 ≤
            (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
              ((B2 / (2 * B1)) * (‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y) +
               (B1 / (2 * B2)) * (‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2 / y)) := by
          intro y hy
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          have h1 : ‖kirillovJ φ.t k ((n : ℝ) * y)‖ * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ≤
              (B2 / (2 * B1)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 +
              (B1 / (2 * B2)) * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2 := by
            have hsq : 0 ≤ (B2 * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ -
                B1 * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖) ^ 2 / (2 * B1 * B2) := by positivity
            have hrew : (B2 * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ -
                B1 * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖) ^ 2 / (2 * B1 * B2) =
                (B2 / (2 * B1)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 +
                (B1 / (2 * B2)) * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2 -
                ‖kirillovJ φ.t k ((n : ℝ) * y)‖ * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ := by
              field_simp [hB1_pos.ne', hB2_pos.ne']; ring
            linarith
          have h2 : (Real.pi / (6 * inp.L_ad_maass φ)) / y ≤ Real.pi / (6 * a * Y * inp.L_ad_maass φ) := by
            have hrew : (Real.pi / (6 * inp.L_ad_maass φ)) / y = Real.pi / (6 * y * inp.L_ad_maass φ) := by ring
            rw [hrew]
            exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith [hy.1])
          have h3 : (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2 =
              ((Real.pi / (6 * inp.L_ad_maass φ)) / y) *
                (‖kirillovJ φ.t k ((n : ℝ) * y)‖ * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y) := by
            field_simp [hy_pos.ne', hL_pos.ne']
          rw [h3]
          calc ((Real.pi / (6 * inp.L_ad_maass φ)) / y) *
                (‖kirillovJ φ.t k ((n : ℝ) * y)‖ * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y)
              ≤ (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
                  (((B2 / (2 * B1)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 +
                    (B1 / (2 * B2)) * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2) / y) :=
                mul_le_mul h2 (div_le_div_of_nonneg_right h1 hy_pos.le) (by positivity) (by positivity)
            _ = _ := by ring
        -- Integrate `hpt_amgm` over `Icc (a * Y) (b * Y)` using `lintegral`!
        have hI1_int : IntegrableOn (fun y : ℝ => ‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y) (Set.Icc (a * Y) (b * Y)) volume := by
          have hnR_ne : (n : ℝ) ≠ 0 := by exact_mod_cast h0.1
          have h_int_v := kirillovJ_sq_div_abs_integrable_of_plancherel φ.t k φ.ht
          have hcomp := (h_int_v.comp_mul_left' hnR_ne).const_mul |(n : ℝ)|
          refine hcomp.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Icc
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          dsimp only; rw [abs_mul, abs_of_pos hy_pos]
          field_simp [abs_ne_zero.mpr hnR_ne, hy_pos.ne']
        have hI2_int : IntegrableOn (fun y : ℝ => ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2 / y) (Set.Icc (a * Y) (b * Y)) volume := by
          have hnhR_ne : ((n + h : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0.2
          have h_int_v := kirillovJ_sq_div_abs_integrable_of_plancherel φ.t (k + d) φ.ht
          have hcomp := (h_int_v.comp_mul_left' hnhR_ne).const_mul |((n + h : ℤ) : ℝ)|
          refine hcomp.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Icc
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          dsimp only; rw [abs_mul, abs_of_pos hy_pos]
          field_simp [abs_ne_zero.mpr hnhR_ne, hy_pos.ne']
        have hlhs_int : IntegrableOn (fun y : ℝ => (Real.pi / (6 * inp.L_ad_maass φ)) *
            ‖kirillovJ φ.t k ((n : ℝ) * y)‖ * ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2)
            (Set.Icc (a * Y) (b * Y)) volume := by
          refine ((hI1_int.const_mul (B2 / (2 * B1))).add (hI2_int.const_mul (B1 / (2 * B2)))).const_mul
            (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) |>.mono' ?_ ?_
          · have hae1 : AEStronglyMeasurable (fun y : ℝ => ‖kirillovJ φ.t k ((n : ℝ) * y)‖) (volume.restrict (Set.Icc (a * Y) (b * Y))) := by
              have hsq : AEStronglyMeasurable (fun y : ℝ => (‖kirillovJ φ.t k ((n : ℝ) * y)‖ ^ 2 / y) * y)
                  (volume.restrict (Set.Icc (a * Y) (b * Y))) := hI1_int.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable
              refine (Real.continuous_sqrt.comp_aestronglyMeasurable hsq).congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
              have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
              rw [div_mul_cancel₀ _ hy_pos.ne', Real.sqrt_sq (norm_nonneg _)]
            have hae2 : AEStronglyMeasurable (fun y : ℝ => ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖)
                (volume.restrict (Set.Icc (a * Y) (b * Y))) := by
              have hsq : AEStronglyMeasurable (fun y : ℝ => (‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ ^ 2 / y) * y)
                  (volume.restrict (Set.Icc (a * Y) (b * Y))) := hI2_int.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable
              refine (Real.continuous_sqrt.comp_aestronglyMeasurable hsq).congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
              have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
              rw [div_mul_cancel₀ _ hy_pos.ne', Real.sqrt_sq (norm_nonneg _)]
            exact (((aestronglyMeasurable_const.mul hae1).mul hae2).aemeasurable.div
              (measurable_id.pow_const 2).aemeasurable).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [Real.norm_of_nonneg (by positivity)]
            exact hpt_amgm y hy
        have hle := setIntegral_mono_on hlhs_int
          (((hI1_int.const_mul (B2 / (2 * B1))).add (hI2_int.const_mul (B1 / (2 * B2)))).const_mul _)
          measurableSet_Icc hpt_amgm
        have hadd_eq : (∫ y in Set.Icc (a * Y) (b * Y),
            (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) *
              ((((fun x : ℝ => (B2 / (2 * B1)) * (‖kirillovJ φ.t k ((n : ℝ) * x)‖ ^ 2 / x)) +
                fun x : ℝ => (B1 / (2 * B2)) * (‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * x)‖ ^ 2 / x)) : ℝ → ℝ) y)) =
            (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) * ((B2 / (2 * B1)) * I1 + (B1 / (2 * B2)) * I2) := by
          simp only [Pi.add_apply]
          rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
            integral_const_mul, integral_const_mul]
        rw [hadd_eq] at hle
        have hcomb : (B2 / (2 * B1)) * I1 + (B1 / (2 * B2)) * I2 ≤ B1 * B2 := by
          have h1 : (B2 / (2 * B1)) * I1 ≤ (B2 / (2 * B1)) * B1 ^ 2 :=
            mul_le_mul_of_nonneg_left (hB1_sq ▸ hI1_le) (by positivity)
          have h2 : (B1 / (2 * B2)) * I2 ≤ (B1 / (2 * B2)) * B2 ^ 2 :=
            mul_le_mul_of_nonneg_left (hB2_sq ▸ hI2_le) (by positivity)
          have heq : (B2 / (2 * B1)) * B1 ^ 2 + (B1 / (2 * B2)) * B2 ^ 2 = B1 * B2 := by
            field_simp [hB1_pos.ne', hB2_pos.ne']; ring
          linarith
        have hB1B2 : B1 * B2 = Real.sqrt Real.pi * Real.sqrt C_hf *
            ((1 + φ.t + |(k : ℝ)|) / (a * Y)) ^ (2 : ℕ) * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹ := by
          dsimp only [B1, B2]
          have hsp : (1 + φ.t + |(k : ℝ)|) / ((n.natAbs : ℝ) * a * Y) =
              ((1 + φ.t + |(k : ℝ)|) / (a * Y)) * (n.natAbs : ℝ)⁻¹ := by
            field_simp [hn_pos.ne', ha.ne', hY_pos.ne']
          rw [hsp, mul_pow, inv_pow]; ring
        exact hle.trans (by
          calc (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) * ((B2 / (2 * B1)) * I1 + (B1 / (2 * B2)) * I2)
              ≤ (Real.pi / (6 * a * Y * inp.L_ad_maass φ)) * (B1 * B2) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = _ := by rw [hB1B2]; ring)
      calc (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
              Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2
          ≤ inp.C_tho ^ 2 * ((Real.pi / (6 * a * Y * inp.L_ad_maass φ)) * Real.sqrt Real.pi *
              Real.sqrt C_hf * ((1 + φ.t + |(k : ℝ)|) / (a * Y)) ^ (2 : ℕ) * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹) :=
            mul_le_mul hks hint_cs (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (sq_nonneg _)
        _ = A_c * ((n.natAbs : ℝ) ^ (2 : ℕ))⁻¹ := by dsimp [A_c]; ring
  -- Tonelli swap on `y ∈ [a*Y, b*Y]` and `n : ℤ`!
  have hlin_head : ENNReal.ofReal (∫ y in Set.Icc (a * Y) (b * Y), y ^ (-2 : ℤ) *
        ‖∫ x in (0 : ℝ)..1,
          (if hy : 0 < y then φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
          Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) ≤
      ENNReal.ofReal (C_sh * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y) := by
    have hcont_y : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) *
        ‖∫ x in (0 : ℝ)..1,
          (if hy : 0 < y then φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
          Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) (Set.Icc (a * Y) (b * Y)) := by
      have hc₁ : 0 < a * Y := mul_pos ha hY_pos
      have h1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1,
          (iwasawaPullback (φ.psiFun k) (x, max (a * Y) y, 0) * star (iwasawaPullback (φ.psiFun (k + d)) (x, max (a * Y) y, 0))) *
            Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) (Set.Icc (a * Y) (b * Y)) := by
        refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne') ?_
        have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
            (iwasawaPullback (φ.psiFun k) (x, max (a * Y) y, 0) * star (iwasawaPullback (φ.psiFun (k + d)) (x, max (a * Y) y, 0))) *
              Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) :=
          ((continuousOn_univ.mp ((φ.psiFun_smooth k).continuousOn.comp
            (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
            fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
            (continuousOn_univ.mp ((φ.psiFun_smooth (k + d)).continuousOn.comp
              (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
              fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).star).mul
            (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).norm.continuousOn
      exact h1.congr fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
        congr 2; refine intervalIntegral.integral_congr fun x _ => by simp [iwasawaPullback, hy_pos, max_eq_right hy.1]
    rw [ofReal_integral_eq_lintegral_ofReal hcont_y.integrableOn_Icc (Filter.Eventually.of_forall fun _ => by positivity)]
    calc ∫⁻ y in Set.Icc (a * Y) (b * Y), ENNReal.ofReal (y ^ (-2 : ℤ) *
          ‖∫ x in (0 : ℝ)..1, (if hy : 0 < y then φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
            Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖)
        ≤ ∫⁻ y in Set.Icc (a * Y) (b * Y), ∑' n : ℤ, ENNReal.ofReal (term_ny n y) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun y hy => ?_)
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          have hcb := RealFourierExpansions.maass_horizontal_cross_bound inp φ k d h y hy_pos
          have h1 : y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1,
                (if h' : 0 < y then φ.psiFun k (projX (iwasawaRaw ⟨⟨x, y⟩, h'⟩ 0)) *
                  star (φ.psiFun (k + d) (projX (iwasawaRaw ⟨⟨x, y⟩, h'⟩ 0))) else 0) *
                Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤ ∑' n : ℤ, term_ny n y := by
            simp only [hy_pos, ↓reduceDIte]
            have hmul := mul_le_mul_of_nonneg_left hcb (by positivity : 0 ≤ y ^ (-2 : ℤ))
            refine hmul.trans (le_of_eq ?_)
            rw [← tsum_mul_left]; congr 1; funext n; dsimp only [term_ny]; split_ifs
            · simp
            · rw [zpow_neg, zpow_two]; ring
          exact (ENNReal.ofReal_le_ofReal h1).trans (ofReal_tsum_le_tsum_ofReal fun n => by
            dsimp [term_ny]; split_ifs <;> positivity)
      _ = ∑' n : ℤ, ∫⁻ y in Set.Icc (a * Y) (b * Y), ENNReal.ofReal (term_ny n y) :=
          lintegral_tsum fun n => (ENNReal.continuous_ofReal.comp_continuousOn (hterm_cont n)).aemeasurable measurableSet_Icc
      _ = ∑' n : ℤ, ENNReal.ofReal (if n = 0 ∨ n + h = 0 then (0 : ℝ) else
            (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
              Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2) := by
          congr 1; funext n
          rw [← ofReal_integral_eq_lintegral_ofReal (hterm_cont n).integrableOn_Icc (Filter.Eventually.of_forall fun y => by
            dsimp [term_ny]; split_ifs <;> positivity)]
          congr 1; dsimp only [term_ny]; split_ifs
          · simp
          · exact integral_const_mul _ _
      _ = ENNReal.ofReal (∑' n : ℤ, if n = 0 ∨ n + h = 0 then (0 : ℝ) else
            (|φ.heckeEig n.natAbs * φ.heckeEig (n + h).natAbs| /
              Real.sqrt ((n.natAbs : ℝ) * ((n + h).natAbs : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi / (6 * inp.L_ad_maass φ)) * ‖kirillovJ φ.t k ((n : ℝ) * y)‖ *
                ‖kirillovJ φ.t (k + d) (((n + h : ℤ) : ℝ) * y)‖ / y ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)) hsumm_sh).symm
      _ ≤ ENNReal.ofReal (C_sh * (Z + (Real.log φ.t) ^ (-3 : ℤ)) / Y) := ENNReal.ofReal_le_ofReal hsh
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_head
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h1

set_option maxHeartbeats 800000 in
/-- **Holomorphic general-scale `(q, Y)` unfolding from a compact box lift (`holo_unfold_from_lift`):**
    Combines `unfold_strip_fourier_split`, `RealFourierExpansions.holo_horizontal_cross_bound`,
    and `RealHoloUnfolding.holo_unfolded_shifted_sum_bound`. -/
theorem holo_unfold_from_lift (inp : PublishedAutomorphicInputs)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (L₁ : ℕ) (C : ℝ), 6 ≤ L₁ ∧ 0 < C ∧
      ∀ {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
        (f : HoloHeckeCuspForm) (Q : GroupG → ℂ) (R Y q Z_holo M : ℝ) (j : ℕ) (d : ℤ),
        0 < R →
        L₁ ≤ f.ℓ →
        1 ≤ q →
        0 ≤ Z_holo →
        0 ≤ M →
        (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) ≤ Y →
        Y ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) →
        ((f.ℓ + j : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ 2 →
        (0 : ℤ) ≤ (j : ℤ) + d →
        (∀ (m : ℕ) (h' : ℤ),
          let N : ℕ := 2 ^ m
          (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 →
          1 ≤ |h'| → (|h'| : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ 2 →
          (1 / ((N : ℝ) * inp.L_ad_holo f)) *
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h'),
              |f.heckeEig n * f.heckeEig ((n : ℤ) + h').toNat| ≤ Z_holo) →
        Continuous (RealPropLift.iwasawaPullbackG Q) →
        (∀ g : GroupG,
          ¬(|(RealPropLift.gToH g).re| ≤ R ∧ a * Y ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ b * Y) →
          Q g = 0) →
        (∀ g : GroupG, (∑' γ : LatticeGamma, Q (gammaToG γ * g)) = F.toFun (projX g)) →
        (∀ y : ℝ, a * Y ≤ y → y ≤ b * Y → liftFourierMode Q R 0 d y = 0) →
        (∀ h : ℤ, ∀ y : ℝ, a * Y ≤ y → y ≤ b * Y →
          ‖liftFourierMode Q R h d y‖ ≤ M * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ)) →
        ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat)‖ ≤
          C * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
            ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (q * Y) + (1 + Y⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := by
  obtain ⟨L₁_sh, C_sh, hL₁6, hCsh_pos, hshifted⟩ :=
    RealHoloUnfolding.holo_unfolded_shifted_sum_bound inp ha hab
  let L₁ : ℕ := max L₁_sh 100
  let C : ℝ := max ((12 / Real.pi) * C_sh) (4 * max 1 (4 / a))
  refine ⟨L₁, C, le_trans hL₁6 (le_max_left _ _), lt_of_lt_of_le (by positivity : 0 < (12 / Real.pi) * C_sh) (le_max_left _ _), ?_⟩
  intro K₀ F f Q R Y q Z_holo M j d hR hℓ hq hZ hM hY_lo hY_hi hj hjd hZ_all hQ_cont hQ_supp hQ_sum hβ0 hβ_bdd
  have hℓ_sh : L₁_sh ≤ f.ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_100 : (100 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hℓ)
  have hlog_ge1 : 1 ≤ Real.log (f.ℓ : ℝ) := by
    have : Real.exp 1 ≤ (f.ℓ : ℝ) := by
      have he4 : Real.exp 1 ≤ 4 := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hp : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        have hhalf : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (f.ℓ : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hH : 1 ≤ (Real.log (f.ℓ : ℝ)) ^ 2 := by nlinarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hY_lo
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  let j' : ℕ := ((j : ℤ) + d).toNat
  have hwt_j' : HasWeight (((f.ℓ : ℤ) + (j : ℤ)) + d) (f.psiPlusFun j') := by
    have heq : (f.ℓ : ℤ) + (j' : ℤ) = ((f.ℓ : ℤ) + (j : ℤ)) + d := by
      dsimp only [j']; rw [Int.toNat_of_nonneg hjd]; ring
    rw [← heq]; exact f.psiPlusFun_weight j'
  have hsplit := unfold_strip_fourier_split F ((f.ℓ : ℤ) + (j : ℤ)) d
    (f.psiPlusFun_smooth j) (f.psiPlusFun_smooth j')
    (f.psiPlusFun_weight j) hwt_j' (f.psiPlusFun_memLp j) (f.psiPlusFun_memLp j')
    (f.psiPlus_orthonormal.1 j) (f.psiPlus_orthonormal.1 j')
    Q R a b Y q M ((Real.log (f.ℓ : ℝ)) ^ 2) (C_sh * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y)
    hR ha hab hY_pos hq hM hH (by positivity) hQ_cont hQ_supp hQ_sum hβ0 hβ_bdd ?_
  · refine hsplit.trans ?_
    have hdiv_eq : (1 + Y⁻¹) / (Real.log (f.ℓ : ℝ)) ^ 2 = (1 + Y⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, div_eq_mul_inv, sq]
    have hC1 : (12 / Real.pi) * C_sh ≤ C := le_max_left _ _
    have hC2 : 4 * max 1 (4 / a) ≤ C := le_max_right _ _
    have hnn_dM : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M := by positivity
    have h1 : (12 / Real.pi) * (C_sh * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y / q) ≤
        C * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (q * Y)) := by
      have : (12 / Real.pi) * (C_sh * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y / q) =
          ((12 / Real.pi) * C_sh) * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (q * Y)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC1 (by positivity)
    have h2 : 4 * max 1 (4 / a) * (1 + Y⁻¹) / (Real.log (f.ℓ : ℝ)) ^ 2 ≤
        C * ((1 + Y⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := by
      have : 4 * max 1 (4 / a) * (1 + Y⁻¹) / (Real.log (f.ℓ : ℝ)) ^ 2 =
          (4 * max 1 (4 / a)) * ((1 + Y⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := by rw [← hdiv_eq]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC2 (by positivity)
    calc (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
          ((12 / Real.pi) * (C_sh * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y / q) +
            4 * max 1 (4 / a) * (1 + Y⁻¹) / (Real.log (f.ℓ : ℝ)) ^ 2)
        ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * M *
            (C * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (q * Y)) +
              C * ((1 + Y⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hnn_dM
      _ = _ := by ring
  -- Verify head bound for `1 ≤ |h| ≤ (log ℓ)²` using `holo_horizontal_cross_bound` + Tonelli + `holo_unfolded_shifted_sum_bound`!
  intro h hh1 hh_hi
  have hsh := hshifted f Y Z_holo j j' h hℓ_sh hZ hY_lo hY_hi hj hh1 hh_hi
    (fun m hm1 hm2 => hZ_all m h hm1 hm2 hh1 hh_hi)
  let term_ny : ℕ → ℝ → ℝ := fun n y =>
    if n = 0 ∨ ¬(0 < (n : ℤ) + h) then 0 else
      (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
        Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
      ((Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
        Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
        Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2)
  have hprof_sq_cont : ∀ (k' n : ℕ), Continuous (fun y : ℝ => RealHoloUnfolding.holoProfileSq f.ℓ k' ((n : ℝ) * y)) := by
    intro k' n
    unfold RealHoloUnfolding.holoProfileSq laguerreDensity genLaguerre
    refine (continuous_const.mul (continuous_const.mul continuous_id)).mul ?_
    refine (((((continuous_const.mul (continuous_const.mul continuous_id)).pow _).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id)).neg)).mul
      ((continuous_finsetSum _ fun i _ =>
        (continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id)).neg.pow i)).div_const _).pow 2)).div_const _)
  have hprof_cont : ∀ (k' n : ℕ), Continuous (fun y : ℝ => Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ k' ((n : ℝ) * y))) :=
    fun k' n => Real.continuous_sqrt.comp (hprof_sq_cont k' n)
  have hterm_cont : ∀ n : ℕ, ContinuousOn (term_ny n) (Set.Icc (a * Y) (b * Y)) := fun n => by
    dsimp only [term_ny]; split_ifs
    · exact continuousOn_const
    · exact continuousOn_const.mul (((continuousOn_const.mul (hprof_cont j n).continuousOn).mul
        (hprof_cont j' ((n : ℤ) + h).toNat).continuousOn).div (continuousOn_id.pow 2)
        fun y hy => pow_ne_zero 2 (lt_of_lt_of_le (mul_pos ha hY_pos) hy.1).ne')
  have hsumm_sh : Summable (fun n : ℕ => if n = 0 ∨ ¬(0 < (n : ℤ) + h) then (0 : ℝ) else
      (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
        Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
      ∫ y in Set.Icc (a * Y) (b * Y),
        (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
          Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2) := by
    let α : ℕ := 2 * f.ℓ - 1
    let C_mk : ℝ := (4 * ((6 + 1 : ℕ) : ℝ)) ^ (6 : ℕ) * (((j + α + 1 : ℕ) : ℝ) / (4 * Real.pi * a * Y)) ^ (6 : ℕ)
    let A_c : ℝ := (Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)) * Real.sqrt C_mk * (1 + |(h : ℝ)|)
    have hnat2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
      simpa [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hsumm_N : Summable (fun n : ℕ => A_c * ((n : ℝ) ^ (2 : ℕ))⁻¹) := hnat2.mul_left A_c
    refine hsumm_N.of_nonneg_of_le (fun n => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)) fun n => ?_
    by_cases h0 : n = 0 ∨ ¬(0 < (n : ℤ) + h)
    · rw [if_pos h0]; positivity
    · rw [if_neg h0]; push Not at h0
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0.1
      have hnh1 : 1 ≤ ((n : ℤ) + h).toNat := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnh_pos : (0 : ℝ) < (((n : ℤ) + h).toNat : ℝ) := Nat.cast_pos.mpr hnh1
      have hdel : |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
          Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ)) ≤ (n : ℝ) * (1 + |(h : ℝ)|) := by
        rw [abs_mul, Real.sqrt_mul hn_pos.le]
        have h1 := deligne_heckeEig_le_self inp f n hn1
        have h2 := deligne_heckeEig_le_self inp f _ hnh1
        have hnh_le : (((n : ℤ) + h).toNat : ℝ) ≤ (n : ℝ) * (1 + |(h : ℝ)|) := by
          have hcast : (((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + (h : ℝ) := by
            have : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
          rw [hcast]; nlinarith [le_abs_self (h : ℝ), abs_nonneg (h : ℝ)]
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (((n : ℤ) + h).toNat : ℝ) := by
          have s1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn1)
          have s2 : (1 : ℝ) ≤ Real.sqrt (((n : ℤ) + h).toNat : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hnh1)
          nlinarith
        have hprod_le : |f.heckeEig n| * |f.heckeEig ((n : ℤ) + h).toNat| ≤
            (n : ℝ) * (n : ℝ) * (1 + |(h : ℝ)|) := by
          calc |f.heckeEig n| * |f.heckeEig ((n : ℤ) + h).toNat|
              ≤ (n : ℝ) * (((n : ℤ) + h).toNat : ℝ) := mul_le_mul h1 h2 (abs_nonneg _) hn_pos.le
            _ ≤ (n : ℝ) * ((n : ℝ) * (1 + |(h : ℝ)|)) := mul_le_mul_of_nonneg_left hnh_le hn_pos.le
            _ = _ := by ring
        -- Actually `|λ(n) λ(n+h)| / √(n (n+h)) ≤ √n * √(n+h) ≤ n * (1 + |h|)`!
        have hsq1 : |f.heckeEig n| / Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), Real.mul_self_sqrt hn_pos.le]; exact h1
        have hsq2 : |f.heckeEig ((n : ℤ) + h).toNat| / Real.sqrt (((n : ℤ) + h).toNat : ℝ) ≤
            Real.sqrt (((n : ℤ) + h).toNat : ℝ) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hnh_pos), Real.mul_self_sqrt hnh_pos.le]; exact h2
        calc |f.heckeEig n| * |f.heckeEig ((n : ℤ) + h).toNat| / (Real.sqrt (n : ℝ) * Real.sqrt (((n : ℤ) + h).toNat : ℝ))
            = (|f.heckeEig n| / Real.sqrt (n : ℝ)) * (|f.heckeEig ((n : ℤ) + h).toNat| / Real.sqrt (((n : ℤ) + h).toNat : ℝ)) := by ring
          _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (((n : ℤ) + h).toNat : ℝ) := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
          _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (1 + |(h : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnh_le) (by positivity)
          _ = (n : ℝ) * Real.sqrt (1 + |(h : ℝ)|) := by
              rw [Real.sqrt_mul hn_pos.le, ← mul_assoc, Real.mul_self_sqrt hn_pos.le]
          _ ≤ (n : ℝ) * (1 + |(h : ℝ)|) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
              have hge1 : (1 : ℝ) ≤ 1 + |(h : ℝ)| := by linarith [abs_nonneg (h : ℝ)]
              nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + |(h : ℝ)|), Real.sqrt_nonneg (1 + |(h : ℝ)|)]
      -- AM-GM on `∫_{aY}^{bY} √(holoProfileSq_j(ny)) √(holoProfileSq_{j'}((n+h)y)) / y dy ≤ √I₁ * √I₂ ≤ √(C_mk / n^6) * 1`!
      let I1 : ℝ := ∫ y in Set.Icc (a * Y) (b * Y), RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) / y
      let I2 : ℝ := ∫ y in Set.Icc (a * Y) (b * Y), RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y) / y
      have hI1_le : I1 ≤ C_mk / (n : ℝ) ^ (6 : ℕ) := by
        have hmk := (target5_laguerre_exact_moments.2.2.2.2.2.2.2 α j 6 (4 * Real.pi * (n : ℝ) * (a * Y))
          (by dsimp [α]; have := f.hℓ; omega) (by omega) (by positivity)).2
        have h4pin : (0 : ℝ) < 4 * Real.pi * (n : ℝ) := by positivity
        have hrew : ∀ y ∈ Set.Icc (a * Y) (b * Y),
            RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) / y =
            (4 * Real.pi * (n : ℝ)) * laguerreDensity α j ((4 * Real.pi * (n : ℝ)) * y) := fun y hy => by
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          unfold RealHoloUnfolding.holoProfileSq; dsimp [α]; field_simp [hy_pos.ne']
        have hI1_eq : I1 = ∫ x in Set.Icc (4 * Real.pi * (n : ℝ) * (a * Y)) (4 * Real.pi * (n : ℝ) * (b * Y)),
            laguerreDensity α j x := by
          dsimp only [I1]
          rw [setIntegral_congr_fun measurableSet_Icc hrew, integral_const_mul]
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hab.le hY_pos.le),
            ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab.le hY_pos.le) h4pin.le)]
          have hc := intervalIntegral.integral_comp_mul_left (f := laguerreDensity α j) (a := a * Y) (b := b * Y) h4pin.ne'
          simp only [smul_eq_mul] at hc
          rw [hc, ← mul_assoc, mul_inv_cancel₀ h4pin.ne', one_mul]
        rw [hI1_eq]
        have hint_lag : IntegrableOn (laguerreDensity α j) (Set.Ioi (0 : ℝ)) volume := by
          by_contra hnot
          have h0 := integral_undef hnot
          have horth := target5_laguerre_exact_moments.2.2.2.1 α j j; rw [if_pos rfl] at horth
          have hnp : 0 < laguerreNorm α j := by
            unfold laguerreNorm; exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
          have h1 : ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j x = 1 := by
            have : (fun x => laguerreDensity α j x) = fun x => (x ^ α * Real.exp (-x) * genLaguerre α j x * genLaguerre α j x) / laguerreNorm α j :=
              funext fun x => by unfold laguerreDensity; ring
            rw [this, integral_div, horth, div_self hnp.ne']
          rw [h1] at h0; norm_num at h0
        have hmono : ∫ x in Set.Icc (4 * Real.pi * (n : ℝ) * (a * Y)) (4 * Real.pi * (n : ℝ) * (b * Y)), laguerreDensity α j x ≤
            ∫ x in Set.Ioi (4 * Real.pi * (n : ℝ) * (a * Y)), laguerreDensity α j x := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
          refine setIntegral_mono_set (hint_lag.mono_set fun x hx => lt_trans (by positivity) hx)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
              unfold laguerreDensity laguerreNorm
              have hpos : (0 : ℝ) < (Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ) :=
                div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
              exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (lt_trans (by positivity) hx).le _) (Real.exp_pos _).le) (sq_nonneg _)) hpos.le)
            (Set.Ioc_subset_Ioi_self.eventuallySubset)
        refine hmono.trans (hmk.trans (le_of_eq ?_))
        dsimp only [C_mk]; field_simp [hn_pos.ne', Real.pi_ne_zero, ha.ne', hY_pos.ne']
      have hI2_le : I2 ≤ 1 := by
        have h4pin : (0 : ℝ) < 4 * Real.pi * (((n : ℤ) + h).toNat : ℝ) := by positivity
        have hrew : ∀ y ∈ Set.Icc (a * Y) (b * Y),
            RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y) / y =
            (4 * Real.pi * (((n : ℤ) + h).toNat : ℝ)) * laguerreDensity α j' ((4 * Real.pi * (((n : ℤ) + h).toNat : ℝ)) * y) := fun y hy => by
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          unfold RealHoloUnfolding.holoProfileSq; dsimp [α]; field_simp [hy_pos.ne']
        have hI2_eq : I2 = ∫ x in Set.Icc (4 * Real.pi * (((n : ℤ) + h).toNat : ℝ) * (a * Y))
            (4 * Real.pi * (((n : ℤ) + h).toNat : ℝ) * (b * Y)), laguerreDensity α j' x := by
          dsimp only [I2]
          rw [setIntegral_congr_fun measurableSet_Icc hrew, integral_const_mul]
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hab.le hY_pos.le),
            ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab.le hY_pos.le) h4pin.le)]
          have hc := intervalIntegral.integral_comp_mul_left (f := laguerreDensity α j') (a := a * Y) (b := b * Y) h4pin.ne'
          simp only [smul_eq_mul] at hc
          rw [hc, ← mul_assoc, mul_inv_cancel₀ h4pin.ne', one_mul]
        rw [hI2_eq]
        have hpl := RealHoloUnfolding.holo_laguerre_profile_plancherel f.ℓ j' f.hℓ
        have hint_lag : IntegrableOn (laguerreDensity α j') (Set.Ioi (0 : ℝ)) volume := by
          by_contra hnot
          have h0 := integral_undef hnot
          have horth := target5_laguerre_exact_moments.2.2.2.1 α j' j'; rw [if_pos rfl] at horth
          have hnp : 0 < laguerreNorm α j' := by
            unfold laguerreNorm; exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
          have h1 : ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j' x = 1 := by
            have : (fun x => laguerreDensity α j' x) = fun x => (x ^ α * Real.exp (-x) * genLaguerre α j' x * genLaguerre α j' x) / laguerreNorm α j' :=
              funext fun x => by unfold laguerreDensity; ring
            rw [this, integral_div, horth, div_self hnp.ne']
          rw [h1] at h0; norm_num at h0
        have horth := target5_laguerre_exact_moments.2.2.2.1 α j' j'; rw [if_pos rfl] at horth
        have hnp : 0 < laguerreNorm α j' := by
          unfold laguerreNorm; exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have htot1 : ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j' x = 1 := by
          have : (fun x => laguerreDensity α j' x) = fun x => (x ^ α * Real.exp (-x) * genLaguerre α j' x * genLaguerre α j' x) / laguerreNorm α j' :=
            funext fun x => by unfold laguerreDensity; ring
          rw [this, integral_div, horth, div_self hnp.ne']
        rw [← htot1]
        refine setIntegral_mono_set hint_lag (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          unfold laguerreDensity laguerreNorm
          have hpos : (0 : ℝ) < (Nat.factorial (j' + α) : ℝ) / (Nat.factorial j' : ℝ) :=
            div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
          exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hx).le _) (Real.exp_pos _).le) (sq_nonneg _)) hpos.le)
          (Filter.Eventually.of_forall fun x hx => lt_of_lt_of_le (by positivity) hx.1)
      set B1 : ℝ := Real.sqrt C_mk / (n : ℝ) ^ (3 : ℕ)
      have hB1_pos : 0 < B1 := by dsimp [B1, C_mk]; positivity
      have hB1_sq : B1 ^ 2 = C_mk / (n : ℝ) ^ (6 : ℕ) := by
        dsimp [B1]; rw [div_pow, Real.sq_sqrt (by dsimp [C_mk]; positivity)]; ring
      have hint_cs : ∫ y in Set.Icc (a * Y) (b * Y),
          (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
            Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
            Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2 ≤
          (Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)) * B1 := by
        have hI1_int : IntegrableOn (fun y : ℝ => RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) / y) (Set.Icc (a * Y) (b * Y)) volume :=
          ((hprof_sq_cont j n).continuousOn.div continuousOn_id fun y hy =>
            (lt_of_lt_of_le (mul_pos ha hY_pos) hy.1).ne').integrableOn_Icc
        have hI2_int : IntegrableOn (fun y : ℝ => RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y) / y)
            (Set.Icc (a * Y) (b * Y)) volume :=
          ((hprof_sq_cont j' ((n : ℤ) + h).toNat).continuousOn.div continuousOn_id fun y hy =>
            (lt_of_lt_of_le (mul_pos ha hY_pos) hy.1).ne').integrableOn_Icc
        have hlhs_int : IntegrableOn (fun y : ℝ => (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
            Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
            Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2)
            (Set.Icc (a * Y) (b * Y)) volume :=
          (((continuousOn_const.mul (hprof_cont j n).continuousOn).mul (hprof_cont j' ((n : ℤ) + h).toNat).continuousOn).div
            (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (lt_of_lt_of_le (mul_pos ha hY_pos) hy.1).ne').integrableOn_Icc
        have hle := setIntegral_mono_on hlhs_int
          (((hI1_int.const_mul (1 / (2 * B1))).add (hI2_int.const_mul (B1 / 2))).const_mul (Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)))
          measurableSet_Icc fun y hy => by
            have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
            have hp1_nn : 0 ≤ RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) := by
              unfold RealHoloUnfolding.holoProfileSq laguerreDensity laguerreNorm
              have hpos : (0 : ℝ) < (Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ) :=
                div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
              exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le) (sq_nonneg _)) hpos.le)
            have hp2_nn : 0 ≤ RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y) := by
              unfold RealHoloUnfolding.holoProfileSq laguerreDensity laguerreNorm
              have hpos : (0 : ℝ) < (Nat.factorial (j' + α) : ℝ) / (Nat.factorial j' : ℝ) :=
                div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
              exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le) (sq_nonneg _)) hpos.le)
            have hamgm : Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) ≤
                (1 / (2 * B1)) * RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) +
                (B1 / 2) * RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y) := by
              have hsq : 0 ≤ (Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) -
                  B1 * Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y))) ^ 2 / (2 * B1) := by positivity
              have hrew : (Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) -
                  B1 * Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y))) ^ 2 / (2 * B1) =
                  (1 / (2 * B1)) * RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) +
                  (B1 / 2) * RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y) -
                  Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                  Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) := by
                rw [sub_sq, mul_pow, Real.sq_sqrt hp1_nn, Real.sq_sqrt hp2_nn]
                field_simp [hB1_pos.ne']; ring
              linarith
            have h2 : (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) / y ≤ Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f) := by
              rw [show (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) / y = Real.pi ^ 2 / (6 * y * inp.L_ad_holo f) by ring]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hy.1])
            have h3 : (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                  Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                  Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2 =
                ((Real.pi ^ 2 / (6 * inp.L_ad_holo f)) / y) *
                  (Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                    Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y) := by
              field_simp [hy_pos.ne', hL_pos.ne']
            rw [h3]
            calc ((Real.pi ^ 2 / (6 * inp.L_ad_holo f)) / y) *
                  (Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                    Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y)
                ≤ (Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)) *
                    (((1 / (2 * B1)) * RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y) +
                      (B1 / 2) * RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y) :=
                  mul_le_mul h2 (div_le_div_of_nonneg_right hamgm hy_pos.le) (by positivity) (by positivity)
              _ = _ := by simp only [Pi.add_apply]; ring
        have hadd_eq : (∫ y in Set.Icc (a * Y) (b * Y),
            (Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)) *
              (((fun x => (1 / (2 * B1)) * (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * x) / x)) +
                fun x => (B1 / 2) * (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * x) / x)) y)) =
            (Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)) * ((1 / (2 * B1)) * I1 + (B1 / 2) * I2) := by
          simp only [Pi.add_apply]
          rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
            integral_const_mul, integral_const_mul]
        rw [hadd_eq] at hle
        refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h1 : (1 / (2 * B1)) * I1 ≤ (1 / (2 * B1)) * B1 ^ 2 :=
          mul_le_mul_of_nonneg_left (hB1_sq ▸ hI1_le) (by positivity)
        have h2 : (B1 / 2) * I2 ≤ (B1 / 2) * 1 := mul_le_mul_of_nonneg_left hI2_le (by positivity)
        have heq : (1 / (2 * B1)) * B1 ^ 2 + (B1 / 2) * 1 = B1 := by field_simp [hB1_pos.ne']; ring
        linarith
      calc (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| / Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2
          ≤ ((n : ℝ) * (1 + |(h : ℝ)|)) * ((Real.pi ^ 2 / (6 * a * Y * inp.L_ad_holo f)) * B1) :=
            mul_le_mul hdel hint_cs (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (by positivity)
        _ = A_c * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by dsimp [A_c, B1]; field_simp [hn_pos.ne']
  -- Tonelli swap on `y ∈ [a*Y, b*Y]` and `n : ℕ`!
  have hlin_head : ENNReal.ofReal (∫ y in Set.Icc (a * Y) (b * Y), y ^ (-2 : ℤ) *
        ‖∫ x in (0 : ℝ)..1,
          (if hy : 0 < y then f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
          Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) ≤
      ENNReal.ofReal (C_sh * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y) := by
    have hcont_y : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) *
        ‖∫ x in (0 : ℝ)..1,
          (if hy : 0 < y then f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
          Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) (Set.Icc (a * Y) (b * Y)) := by
      have hc₁ : 0 < a * Y := mul_pos ha hY_pos
      have h1 : ContinuousOn (fun y : ℝ => y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1,
          (iwasawaPullback (f.psiPlusFun j) (x, max (a * Y) y, 0) * star (iwasawaPullback (f.psiPlusFun j') (x, max (a * Y) y, 0))) *
            Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖) (Set.Icc (a * Y) (b * Y)) := by
        refine ContinuousOn.mul (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (lt_of_lt_of_le hc₁ hy.1).ne') ?_
        have hgc : Continuous (Function.uncurry fun (y x : ℝ) =>
            (iwasawaPullback (f.psiPlusFun j) (x, max (a * Y) y, 0) * star (iwasawaPullback (f.psiPlusFun j') (x, max (a * Y) y, 0))) *
              Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)) :=
          ((continuousOn_univ.mp ((f.psiPlusFun_smooth j).continuousOn.comp
            (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
            fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).mul
            (continuousOn_univ.mp ((f.psiPlusFun_smooth j').continuousOn.comp
              (continuous_snd.prodMk ((continuous_const.max continuous_fst).prodMk continuous_const)).continuousOn
              fun p _ => lt_of_lt_of_le hc₁ (le_max_left _ _))).star).mul
            (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const))
        exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1).norm.continuousOn
      exact h1.congr fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hc₁ hy.1
        congr 2; refine intervalIntegral.integral_congr fun x _ => by simp [iwasawaPullback, hy_pos, max_eq_right hy.1]
    rw [ofReal_integral_eq_lintegral_ofReal hcont_y.integrableOn_Icc (Filter.Eventually.of_forall fun _ => by positivity)]
    calc ∫⁻ y in Set.Icc (a * Y) (b * Y), ENNReal.ofReal (y ^ (-2 : ℤ) *
          ‖∫ x in (0 : ℝ)..1, (if hy : 0 < y then f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) *
            star (f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) else 0) *
            Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖)
        ≤ ∫⁻ y in Set.Icc (a * Y) (b * Y), ∑' n : ℕ, ENNReal.ofReal (term_ny n y) := by
          refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun y hy => ?_)
          have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos ha hY_pos) hy.1
          have hcb := RealFourierExpansions.holo_horizontal_cross_bound inp f j j' h y hy_pos
          have h1 : y ^ (-2 : ℤ) * ‖∫ x in (0 : ℝ)..1,
                (if h' : 0 < y then f.psiPlusFun j (projX (iwasawaRaw ⟨⟨x, y⟩, h'⟩ 0)) *
                  star (f.psiPlusFun j' (projX (iwasawaRaw ⟨⟨x, y⟩, h'⟩ 0))) else 0) *
                Complex.exp (2 * Real.pi * (h : ℂ) * (x : ℂ) * Complex.I)‖ ≤ ∑' n : ℕ, term_ny n y := by
            simp only [hy_pos, ↓reduceDIte]
            have hmul := mul_le_mul_of_nonneg_left hcb (by positivity : 0 ≤ y ^ (-2 : ℤ))
            refine hmul.trans (le_of_eq ?_)
            rw [← tsum_mul_left]; congr 1; funext n; dsimp only [term_ny]; split_ifs
            · simp
            · rw [zpow_neg, zpow_two]; ring
          exact (ENNReal.ofReal_le_ofReal h1).trans (ofReal_tsum_le_tsum_ofReal fun n => by
            dsimp [term_ny]; split_ifs <;> positivity)
      _ = ∑' n : ℕ, ∫⁻ y in Set.Icc (a * Y) (b * Y), ENNReal.ofReal (term_ny n y) :=
          lintegral_tsum fun n => (ENNReal.continuous_ofReal.comp_continuousOn (hterm_cont n)).aemeasurable measurableSet_Icc
      _ = ∑' n : ℕ, ENNReal.ofReal (if n = 0 ∨ ¬(0 < (n : ℤ) + h) then (0 : ℝ) else
            (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
              Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2) := by
          congr 1; funext n
          rw [← ofReal_integral_eq_lintegral_ofReal (hterm_cont n).integrableOn_Icc (Filter.Eventually.of_forall fun y => by
            dsimp [term_ny]; split_ifs <;> positivity)]
          congr 1; dsimp only [term_ny]; split_ifs
          · simp
          · exact integral_const_mul _ _
      _ = ENNReal.ofReal (∑' n : ℕ, if n = 0 ∨ ¬(0 < (n : ℤ) + h) then (0 : ℝ) else
            (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
              Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                Real.sqrt (RealHoloUnfolding.holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)) hsumm_sh).symm
      _ ≤ ENNReal.ofReal (C_sh * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y) := ENNReal.ofReal_le_ofReal hsh
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_head
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h1

end EffectiveQUE.RealObjects.RealUnfoldingBridge
