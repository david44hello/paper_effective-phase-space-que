-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealAssemblyCore
public import EffectiveQUE.RealHaarMeasure
public import EffectiveQUE.RealPropLift
public import EffectiveQUE.RealProp41
public import EffectiveQUE.RealUnfoldingBridge
public import EffectiveQUE.HoloSieveEngine
public import EffectiveQUE.RealHoloUnfolding
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Final Real-Object Assembly: Theorems 1.1, 1.2, 1.4 and Corollary 1.3

Assembles the four unconditional real-object main theorems on `X = PSL(2, ℤ) \ PSL(2, ℝ)`
from:
1. `RealHaarMeasure.casimir_ibp_obs` (spectral Casimir integration by parts),
2. `RealPropLift.prop_4_1_lift` & `RealPropLift.unipotent_collapse_box` (Proposition 4.1
   and Lemma 7.2 unipotent collapse),
3. `RealUnfoldingBridge` (`maass_unfold_from_lift`, `holo_unfold_from_lift`,
   `maass_cusp_cutoff_bound`, `holo_cusp_cutoff_bound`, `cuspCutoff_measure_bound`,
   `maass_Z_exists`, `dyadic_geometric_telescoping`, `anchor_v0_obs`, `shellC1_obs`),
4. `HoloSieveEngine.prop_D_3_holo_shifted_conv_tight` (tight holomorphic shifted
   convolution sieve bound),
5. `RealAssemblyCore.all_four_main_theorems_from_bridges` (spectral Regime 1 + Regime 2 +
   Regime 3 combination, Wigner distribution, shrinking geodesic balls, and holomorphic
   discrete series QUE).
-/

@[expose] public section

namespace EffectiveQUE.RealObjects

open scoped BigOperators ComplexInnerProductSpace ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory EffectiveQUE

/-! ### 1. Elementary Calculus & Analytic Helpers -/

/-- Elementary logarithm-to-power bound: for all `ε > 0` and `u > 0`, `log u ≤ ε⁻¹ * u ^ ε`. -/
private lemma log_le_inv_mul_rpow {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    Real.log u ≤ ε⁻¹ * u ^ ε := by
  have h1 : Real.log (u ^ ε) ≤ u ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ε)
  rw [Real.log_rpow hu] at h1
  have h2 : ε * Real.log u ≤ u ^ ε := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h3

/-- For any `C' > 0` and `δ > 0`, there exists `K > 0` such that `(log u + 3) ^ C' ≤ K * u ^ δ`
    for all `u ≥ 1`. -/
private lemma log_add_three_rpow_le {C' δ : ℝ} (hC' : 0 < C') (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → (Real.log u + 3) ^ C' ≤ K * u ^ δ := by
  set α : ℝ := δ / C'
  have hα : 0 < α := div_pos hδ hC'
  refine ⟨(α⁻¹ + 3) ^ C', by positivity, fun u hu => ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hu_rpow_ge1 : 1 ≤ u ^ α := Real.one_le_rpow hu hα.le
  have hbase : Real.log u + 3 ≤ (α⁻¹ + 3) * u ^ α := by
    have hlog := log_le_inv_mul_rpow hα hu_pos
    nlinarith
  have hpow := Real.rpow_le_rpow (by linarith [Real.log_nonneg hu]) hbase hC'.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hu_pos α).le,
    ← Real.rpow_mul hu_pos.le, show α * C' = δ by dsimp [α]; field_simp [hC'.ne']] at hpow
  exact hpow

/-- Twice-integrated-by-parts Fourier decay bound for any real frequency `ξ : ℝ` and any smooth
    compactly supported function `g : ℝ → ℂ` vanishing outside `(-R, R)`:
    `‖∫ x in (-R)..R, g x * exp(-2π i ξ x)‖ ≤ 8 * R * (1 + |ξ|)⁻² * (M₀ + M₂)`. -/
private lemma fourier_x_real_ibp_bound (g : ℝ → ℂ) (R M₀ M₂ : ℝ)
    (hR : 0 < R) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : ∀ x : ℝ, x ≤ -R ∨ R ≤ x → g x = 0)
    (hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ M₀)
    (hg2_bdd : ∀ x : ℝ, ‖deriv (deriv g) x‖ ≤ M₂) (ξ : ℝ) :
    ‖∫ x in (-R)..R, g x * Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I))‖ ≤
      8 * R * (1 + |ξ|) ^ (-2 : ℤ) * (M₀ + M₂) := by
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
    intro x
    have : -(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I) =
        (((-(2 * Real.pi * ξ * x)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  by_cases hξ : |ξ| ≤ 1
  · have htriv : ‖∫ x in (-R)..R, g x * Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I))‖ ≤
        2 * R * M₀ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := M₀)
        (f := fun x : ℝ => g x * Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I)))
        fun x _ => by rw [norm_mul, hexp_norm, mul_one]; exact hg_bdd x
      have hlen : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
      rw [hlen] at h1; linarith
    have hsq_le : (1 + |ξ|) * (1 + |ξ|) ≤ 4 := by nlinarith [abs_nonneg ξ]
    have hinv_ge : (1 / 4 : ℝ) ≤ (1 + |ξ|) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, one_div]
      exact inv_anti₀ (by positivity) hsq_le
    calc ‖∫ x in (-R)..R, g x * Complex.exp (-(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I))‖
        ≤ 2 * R * M₀ := htriv
      _ ≤ 8 * R * (1 / 4 : ℝ) * (M₀ + M₂) := by nlinarith
      _ ≤ 8 * R * (1 + |ξ|) ^ (-2 : ℤ) * (M₀ + M₂) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_ge (by positivity)) (by positivity)
  · push Not at hξ
    have hξ_ne : ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hξ; linarith
    let c : ℂ := -(2 * Real.pi * (ξ : ℂ) * Complex.I)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]; refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero)
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hξ_ne
    have hc_norm : ‖c‖ = 2 * Real.pi * |ξ| := by
      dsimp only [c]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_real, Real.norm_eq_abs]
    have hibp : ∀ (h : ℝ → ℂ), ContDiff ℝ 1 h → h (-R) = 0 → h R = 0 →
        (∫ x in (-R)..R, h x * Complex.exp (c * (x : ℂ))) =
        -c⁻¹ * ∫ x in (-R)..R, deriv h x * Complex.exp (c * (x : ℂ)) := by
      intro h hh_cd hL hR0
      have hv_deriv : ∀ x ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
        have h3 := h2.const_mul c⁻¹
        have h3' : c⁻¹ * (Complex.exp (c * (x : ℂ)) * c) = Complex.exp (c * (x : ℂ)) := by
          rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
        rwa [h3'] at h3
      have hu_deriv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt h (deriv h x) x := fun x _ =>
        (hh_cd.differentiable (by simp) x).hasDerivAt
      have hint_u' : IntervalIntegrable (deriv h) volume (-R) R :=
        (hh_cd.continuous_deriv (by simp)).intervalIntegrable _ _
      have hint_v' : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume (-R) R :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hint_u' hint_v'
      rw [hparts, hR0, hL, zero_mul, zero_mul, sub_zero, zero_sub]
      have hrew : (fun x : ℝ => deriv h x * (c⁻¹ * Complex.exp (c * (x : ℂ)))) =
          fun x => c⁻¹ * (deriv h x * Complex.exp (c * (x : ℂ))) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul]; ring
    have hg_d1_cd : ContDiff ℝ 1 (deriv g) :=
      (contDiff_succ_iff_deriv.mp (hg_cd.of_le (by simp : ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2
    have hg_d1_L : deriv g (-R) = 0 := by
      have hcont := (hg_cd.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ∞))
      have hlim : Filter.Tendsto (fun n : ℕ => deriv g (-R - 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (deriv g (-R))) := by
        refine hcont.continuousAt.tendsto.comp ?_
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0
      have hzero : ∀ n : ℕ, deriv g (-R - 1 / ((n : ℝ) + 1)) = 0 := fun n => by
        have hlt : -R - 1 / ((n : ℝ) + 1) < -R := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        have hev : g =ᶠ[nhds (-R - 1 / ((n : ℝ) + 1))] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with t ht
          exact hg_supp t (Or.inl ht.le)
        rw [hev.deriv_eq, deriv_const]
      simp_rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hg_d1_R : deriv g R = 0 := by
      have hcont := (hg_cd.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ∞))
      have hlim : Filter.Tendsto (fun n : ℕ => deriv g (R + 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (deriv g R)) := by
        refine hcont.continuousAt.tendsto.comp ?_
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      have hzero : ∀ n : ℕ, deriv g (R + 1 / ((n : ℝ) + 1)) = 0 := fun n => by
        have hlt : R < R + 1 / ((n : ℝ) + 1) := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        have hev : g =ᶠ[nhds (R + 1 / ((n : ℝ) + 1))] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hlt] with t ht
          exact hg_supp t (Or.inr ht.le)
        rw [hev.deriv_eq, deriv_const]
      simp_rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hcexp : ∀ x : ℝ, -(2 * Real.pi * (ξ : ℂ) * (x : ℂ) * Complex.I) = c * (x : ℂ) := fun x => by
      dsimp only [c]; ring
    simp_rw [hcexp]
    rw [hibp g (hg_cd.of_le (by simp)) (hg_supp (-R) (Or.inl le_rfl)) (hg_supp R (Or.inr le_rfl)),
      hibp (deriv g) hg_d1_cd hg_d1_L hg_d1_R]
    simp only [norm_mul, norm_neg, norm_inv, hc_norm]
    have h2nd : ‖∫ x in (-R)..R, deriv (deriv g) x * Complex.exp (c * (x : ℂ))‖ ≤ 2 * R * M₂ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := M₂)
        (f := fun x : ℝ => deriv (deriv g) x * Complex.exp (c * (x : ℂ)))
        fun x _ => by
          rw [norm_mul, ← hcexp x, hexp_norm x, mul_one]; exact hg2_bdd x
      have hlen : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
      rw [hlen] at h1; linarith
    have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h2pi_ge : (1 + |ξ|) / 2 ≤ 2 * Real.pi * |ξ| := by nlinarith
    have hinv_le : (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ ≤ 4 * (1 + |ξ|) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_two, ← mul_inv]
      have h1 : ((1 + |ξ|) ^ 2) / 4 ≤ (2 * Real.pi * |ξ|) * (2 * Real.pi * |ξ|) := by nlinarith
      have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (1 + |ξ|) ^ 2 / 4) h1
      have h3 : ((1 + |ξ|) ^ 2 / 4)⁻¹ = 4 * ((1 + |ξ|) ^ 2)⁻¹ := by field_simp
      rw [h3, sq] at h2; exact h2
    calc (2 * Real.pi * |ξ|)⁻¹ * ((2 * Real.pi * |ξ|)⁻¹ *
            ‖∫ x in (-R)..R, deriv (deriv g) x * Complex.exp (c * (x : ℂ))‖)
        = ((2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹) *
            ‖∫ x in (-R)..R, deriv (deriv g) x * Complex.exp (c * (x : ℂ))‖ := by ring
      _ ≤ (4 * (1 + |ξ|) ^ (-2 : ℤ)) * (2 * R * M₂) :=
          mul_le_mul hinv_le h2nd (norm_nonneg _) (by positivity)
      _ ≤ 8 * R * (1 + |ξ|) ^ (-2 : ℤ) * (M₀ + M₂) := by
          have : 4 * (1 + |ξ|) ^ (-2 : ℤ) * (2 * R * M₂) = 8 * R * (1 + |ξ|) ^ (-2 : ℤ) * M₂ := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### 2. Poincaré Periodization Observables for Smooth Compactly Supported Right-`K`-Invariant Lifts -/

/-- Poincaré sum `x ↦ ∑' γ : Γ, Q (γ * g)` descended to `X = Γ \ G`. -/
private noncomputable def poincareSumX (Q : GroupG → ℂ) (x : PhaseSpaceX) : ℂ :=
  Quot.lift (fun g : GroupG => ∑' γ : LatticeGamma, Q (gammaToG γ * g))
    (fun g₁ g₂ ⟨γ₀, hγ₀⟩ => by
      rw [← hγ₀]
      let e : LatticeGamma ≃ LatticeGamma := Equiv.mulRight γ₀
      rw [← e.tsum_eq (fun γ => Q (gammaToG γ * g₁))]
      congr 1; funext γ
      change Q (gammaToG (γ * γ₀) * g₁) = Q (gammaToG γ * (gammaToG γ₀ * g₁))
      rw [map_mul, mul_assoc]) x

/-- Matrix helper: `slA y hy • z` scales `z ∈ ℍ` by `y > 0`. -/
private lemma slA_smul_H (r : ℝ) (hr : 0 < r) (z : ℍ) :
    slA r hr • z = ⟨⟨r * z.re, r * z.im⟩, mul_pos hr z.im_pos⟩ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [slA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RingHom.id_apply, Algebra.algebraMap_self,
    Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_inv]
  rw [div_inv_eq_mul]
  apply Complex.ext <;> (simp; rw [mul_comm (√r), mul_assoc, Real.mul_self_sqrt hr.le]; ring)

private lemma gToH_toG_mul (A : SL(2, ℝ)) (g : GroupG) :
    RealPropLift.gToH (toG A * g) = A • RealPropLift.gToH g := by
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g
  change RealPropLift.gToH (QuotientGroup.mk (A * B)) = A • RealPropLift.gToH (QuotientGroup.mk B)
  change (A * B) • UpperHalfPlane.I = A • (B • UpperHalfPlane.I)
  exact mul_smul A B UpperHalfPlane.I

private lemma finite_overlap_box_point (R c₁ c₂ : ℝ) (hR : 0 < R) (hc₁ : 0 < c₁) (z : ℍ) :
    {γ : LatticeGamma |
      |(RealPropLift.pslSmul γ z).re| ≤ R ∧
      c₁ ≤ (RealPropLift.pslSmul γ z).im ∧
      (RealPropLift.pslSmul γ z).im ≤ c₂}.Finite := by
  have hfin := RealPropLift.finite_overlap_two_boxes R c₁ c₂ (|z.re| + 1) (z.im / 2) (z.im + 1)
    hR hc₁ (by positivity) (half_pos z.im_pos)
  exact hfin.subset fun γ hγ => ⟨z, ⟨by linarith, by linarith [z.im_pos], by linarith⟩, hγ⟩

private lemma summable_of_fin_supp {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : α → E} (hfin : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hfin.toFinset) fun a ha => by
    by_contra hne; exact ha (hfin.mem_toFinset.mpr hne)

/-- Exact Weyl conjugation of diagonal scaling: `weylG * toG (slA r hr) = toG (slA r⁻¹ _) * weylG`. -/
private lemma weylG_mul_slA (r : ℝ) (hr : 0 < r) :
    RealPropLift.weylG * toG (slA r hr) = toG (slA r⁻¹ (inv_pos.mpr hr)) * RealPropLift.weylG := by
  change toG RealPropLift.weylSLR * toG (slA r hr) = toG (slA r⁻¹ (inv_pos.mpr hr)) * toG RealPropLift.weylSLR
  unfold toG
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext; ext i j
  have hw : (RealPropLift.weylSLR : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
    ext a b
    change (Int.castRingHom ℝ) ((RealPropLift.weylSLZ : Matrix (Fin 2) (Fin 2) ℤ) a b) =
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) a b
    fin_cases a <;> fin_cases b <;> simp [RealPropLift.weylSLZ, ModularGroup.S]
  change ((RealPropLift.weylSLR : Matrix (Fin 2) (Fin 2) ℝ) * (slA r hr : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    ((slA r⁻¹ (inv_pos.mpr hr) : Matrix (Fin 2) (Fin 2) ℝ) * (RealPropLift.weylSLR : Matrix (Fin 2) (Fin 2) ℝ)) i j
  rw [hw]
  fin_cases i <;> fin_cases j <;>
    simp [slA, Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_inv]

/-- `iwasawaPullbackG` under left multiplication by `toG (slA r hr)` on a right-`K`-invariant `u`:
    `iwasawaPullbackG (fun g => u (toG (slA r hr) * g)) (x, y, θ) = iwasawaPullbackG u (r * x, r * y, θ)`. -/
private lemma iwasawaPullbackG_left_slA (u : GroupG → ℂ)
    (hu_K : ∀ x y θ₁ θ₂ : ℝ, RealPropLift.iwasawaPullbackG u (x, y, θ₁) = RealPropLift.iwasawaPullbackG u (x, y, θ₂))
    (r : ℝ) (hr : 0 < r) (x y θ : ℝ) :
    RealPropLift.iwasawaPullbackG (fun g => u (toG (slA r hr) * g)) (x, y, θ) =
      RealPropLift.iwasawaPullbackG u (r * x, r * y, θ) := by
  unfold RealPropLift.iwasawaPullbackG
  by_cases hy : 0 < y
  · have hry : 0 < r * y := mul_pos hr hy
    simp only [hy, hry, ↓reduceDIte]
    rw [RealPropLift.toG_mul_iwasawaRaw, slA_smul_H]
    have h1 := hu_K (r * x) (r * y) (RealPropLift.iwasawaAngle (slA r hr) ⟨⟨x, y⟩, hy⟩ + θ) θ
    simpa [RealPropLift.iwasawaPullbackG, hry] using h1
  · have hry : ¬(0 < r * y) := fun h => hy (pos_of_mul_pos_right h hr.le)
    simp only [hy, hry, ↓reduceDIte]

/-- Boundedness of all `iterDerivLeft w f` for any smooth `f : PhaseSpaceX → ℂ` vanishing outside
    a compact set `K` whose complement `Kᶜ` is open. -/
private lemma derivs_bdd_of_compact_support (K : Set PhaseSpaceX) (hK : IsCompact K)
    (hopen_compl : IsOpen Kᶜ) (f : PhaseSpaceX → ℂ) (hf : IsSmoothOnX f)
    (hsupp : ∀ x ∈ Kᶜ, f x = 0) :
    ∀ w : List ChevalleyDir, BddAbove (Set.range fun x : PhaseSpaceX => ‖iterDerivLeft w f x‖) := by
  have hsupp_iter : ∀ (w : List ChevalleyDir), IsSmoothOnX (iterDerivLeft w f) ∧
      ∀ x ∈ Kᶜ, iterDerivLeft w f x = 0 := by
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
          · change toG (slN 0) = toG 1; congr 1; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [slN]
          · change toG (slExpEMinus 0) = toG 1; congr 1; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [slExpEMinus]
          · change toG (slExpH 0) = toG 1; congr 1; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [slExpH]
        rw [h1, mul_one]
      have hev : (fun s : ℝ => iterDerivLeft rest f (rightMulX x (expDirG Z s))) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
        have hnh : (fun s : ℝ => rightMulX x (expDirG Z s)) ⁻¹' Kᶜ ∈ nhds (0 : ℝ) :=
          (hopen_compl.preimage hcont_r).mem_nhds (by simpa [h0] using hx)
        filter_upwards [hnh] with s hs
        exact ih.2 _ hs
      rw [hev.deriv_eq, deriv_const]
  intro w
  have hcont : Continuous (iterDerivLeft w f) := RealSpectralBridge.isSmoothOnX_continuous _ (hsupp_iter w).1
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 B, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ K
  · exact (hB x hx).trans (le_max_right _ _)
  · dsimp only
    rw [(hsupp_iter w).2 x hx, norm_zero]
    exact le_max_left _ _

/-- Package `poincareSumX Q` as a `SmoothCompactObs Set.univ` whenever `Q : GroupG → ℂ` is smooth,
    right-`K`-invariant, and supported inside the compact box `|x| ≤ R ∧ c₁ ≤ y ≤ c₂`. -/
private noncomputable def poincareObsOfBox (Q : GroupG → ℂ) (R c₁ c₂ : ℝ)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hQ_cd : ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG Q))
    (hQ_K : ∀ x y θ₁ θ₂ : ℝ, RealPropLift.iwasawaPullbackG Q (x, y, θ₁) = RealPropLift.iwasawaPullbackG Q (x, y, θ₂))
    (hQ_supp : ∀ g : GroupG,
      ¬(|(RealPropLift.gToH g).re| ≤ R ∧ c₁ ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ c₂) → Q g = 0) :
    SmoothCompactObs Set.univ := by
  have hsm : IsSmoothOnX (poincareSumX Q) := by
    classical
    intro p₀ hp₀
    have hp₀_pos : 0 < p₀.2.1 := hp₀
    set R' : ℝ := |p₀.1| + 1
    set c₁' : ℝ := p₀.2.1 / 2
    set c₂' : ℝ := p₀.2.1 + 1
    have hS_fin := RealPropLift.finite_overlap_two_boxes R c₁ c₂ R' c₁' c₂' hR hc₁ (by positivity) (half_pos hp₀_pos)
    let S : Finset LatticeGamma := hS_fin.toFinset
    let U₀ : Set (ℝ × ℝ × ℝ) := {p | |p.1| < R' ∧ c₁' < p.2.1 ∧ p.2.1 < c₂'}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
          (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const))
    have hp₀_U₀ : p₀ ∈ U₀ := ⟨by dsimp [R']; linarith, by dsimp [c₁']; linarith, by dsimp [c₂']; linarith⟩
    have hev : iwasawaPullback (poincareSumX Q) =ᶠ[nhds p₀]
        fun p => ∑ γ ∈ S,
          if hy : 0 < p.2.1 then
            RealPropLift.iwasawaPullbackG Q ((RealPropLift.pslSmul γ ⟨⟨p.1, p.2.1⟩, hy⟩).re,
              (RealPropLift.pslSmul γ ⟨⟨p.1, p.2.1⟩, hy⟩).im, 0)
          else 0 := by
      filter_upwards [hU₀_open.mem_nhds hp₀_U₀] with p hp
      have hy : 0 < p.2.1 := lt_trans (half_pos hp₀_pos) hp.2.1
      set z : ℍ := ⟨⟨p.1, p.2.1⟩, hy⟩
      simp only [iwasawaPullback, hy, ↓reduceDIte]
      change (∑' γ : LatticeGamma, Q (gammaToG γ * iwasawaRaw z p.2.2)) = _
      rw [tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun γ _ => ?_
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
        change Q (toG (slZToSLR A) * iwasawaRaw z p.2.2) = _
        rw [RealPropLift.toG_mul_iwasawaRaw, RealPropLift.pslSmul_mk]
        set w : ℍ := slZToSLR A • z
        have h1 : RealPropLift.iwasawaPullbackG Q (w.re, w.im, RealPropLift.iwasawaAngle (slZToSLR A) z + p.2.2) =
            RealPropLift.iwasawaPullbackG Q (w.re, w.im, 0) := hQ_K w.re w.im _ 0
        have hw_eq : (⟨⟨w.re, w.im⟩, w.im_pos⟩ : ℍ) = w := by apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
        have hL : Q (iwasawaRaw w (RealPropLift.iwasawaAngle (slZToSLR A) z + p.2.2)) =
            RealPropLift.iwasawaPullbackG Q (w.re, w.im, RealPropLift.iwasawaAngle (slZToSLR A) z + p.2.2) := by
          simp [RealPropLift.iwasawaPullbackG, w.im_pos, hw_eq]
        rw [hL, h1]
        rfl
      · intro γ hγS
        apply hQ_supp
        rw [RealPropLift.gToH_gamma_mul, RealPropLift.gToH_iwasawaRaw]
        intro hm
        exact hγS (hS_fin.mem_toFinset.mpr ⟨z, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, hm⟩)
    refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
    refine ContDiffAt.sum fun γ _ => ?_
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
    set a₀ := ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ)
    set b₀ := ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)
    set c₀ := ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)
    set d₀ := ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)
    have hdet : a₀ * d₀ - b₀ * c₀ = 1 := by
      dsimp only [a₀, b₀, c₀, d₀]
      have := A.prop; rw [Matrix.det_fin_two] at this; exact_mod_cast this
    have hden_pos : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → 0 < (c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2 := by
      intro p hp
      by_contra hle
      have h0 : (c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hcy : c₀ * p.2.1 = 0 := by nlinarith
      have hc0 : c₀ = 0 := (mul_eq_zero.mp hcy).resolve_right hp.ne'
      have hd0 : d₀ = 0 := by rw [hc0, zero_mul, zero_add] at h0; nlinarith
      rw [hc0, hd0] at hdet; norm_num at hdet
    let numRe : ℝ × ℝ × ℝ → ℝ := fun p => (a₀ * p.1 + b₀) * (c₀ * p.1 + d₀) + a₀ * c₀ * p.2.1 ^ 2
    let den : ℝ × ℝ × ℝ → ℝ := fun p => (c₀ * p.1 + d₀) ^ 2 + (c₀ * p.2.1) ^ 2
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    have hev_γ : (fun p : ℝ × ℝ × ℝ =>
        if hy : 0 < p.2.1 then
          RealPropLift.iwasawaPullbackG Q ((RealPropLift.pslSmul (QuotientGroup.mk A) ⟨⟨p.1, p.2.1⟩, hy⟩).re,
            (RealPropLift.pslSmul (QuotientGroup.mk A) ⟨⟨p.1, p.2.1⟩, hy⟩).im, 0)
        else 0) =ᶠ[nhds p₀]
        fun p : ℝ × ℝ × ℝ => RealPropLift.iwasawaPullbackG Q (numRe p / den p, p.2.1 / den p, 0) := by
      filter_upwards [hopen.mem_nhds hp₀] with p hp
      simp only [hp, ↓reduceDIte, RealPropLift.pslSmul_mk]
      set z : ℍ := ⟨⟨p.1, p.2.1⟩, hp⟩
      have him : (A • z).im = p.2.1 / den p := by
        rw [ModularGroup.im_smul_eq_div_normSq]
        congr 1; rw [ModularGroup.denom_apply, Complex.normSq_apply]
        simp [den, c₀, d₀, z]; ring
      have hre : (A • z).re = numRe p / den p := by
        rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [eq_intCast, Complex.ofReal_intCast, Complex.div_re, Complex.normSq_apply]
        simp [numRe, den, a₀, b₀, c₀, d₀, z]; ring
      rw [hre, him]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev_γ
    have hden_cd : ContDiffAt ℝ ∞ den p₀ :=
      ((((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2).add
        ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).pow 2)).contDiffAt
    have hnumRe_cd : ContDiffAt ℝ ∞ numRe p₀ :=
      ((((contDiff_const.mul contDiff_fst).add contDiff_const).mul
        ((contDiff_const.mul contDiff_fst).add contDiff_const)).add
        (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2))).contDiffAt
    have hden_ne : den p₀ ≠ 0 := (hden_pos p₀ hp₀).ne'
    exact hQ_cd.contDiffAt.comp p₀
      ((hnumRe_cd.div hden_cd hden_ne).prodMk (((contDiff_fst.comp contDiff_snd).contDiffAt.div hden_cd hden_ne).prodMk contDiffAt_const))
  -- Compact box `K_box ⊂ X` with open complement `K_boxᶜ` outside which `poincareSumX Q = 0`!
  let B_H : Set ℍ := {z : ℍ | |z.re| ≤ R ∧ c₁ ≤ z.im ∧ z.im ≤ c₂}
  let K_box : Set PhaseSpaceX := projX '' {g : GroupG | RealPropLift.gToH g ∈ B_H}
  have hK_box_comp : IsCompact K_box := by
    let B3 : Set (ℝ × ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc c₁ c₂ ×ˢ Set.Icc (0 : ℝ) Real.pi
    have hB3 : IsCompact B3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    let ι : ℝ × ℝ × ℝ → PhaseSpaceX := fun p =>
      projX (iwasawaRaw ⟨⟨p.1, max c₁ p.2.1⟩, lt_of_lt_of_le hc₁ (le_max_left _ _)⟩ p.2.2)
    have hι_cont : Continuous ι := by
      unfold ι iwasawaRaw toG
      refine (continuous_quot_mk : Continuous projX).comp (continuous_quotient_mk'.comp (Continuous.mul (Continuous.mul ?_ ?_) ?_))
      · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        fin_cases i <;> fin_cases j <;> [exact continuous_const; exact continuous_fst; exact continuous_const; exact continuous_const]
      · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        fin_cases i <;> fin_cases j
        · exact Real.continuous_sqrt.comp (continuous_const.max (continuous_fst.comp continuous_snd))
        · exact continuous_const
        · exact continuous_const
        · exact (Real.continuous_sqrt.comp (continuous_const.max (continuous_fst.comp continuous_snd))).inv₀
            fun p => (Real.sqrt_pos.mpr (lt_of_lt_of_le hc₁ (le_max_left _ _))).ne'
      · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
        fin_cases i <;> fin_cases j
        · exact Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
        · exact Real.continuous_sin.comp (continuous_snd.comp continuous_snd)
        · exact (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).neg
        · exact Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
    have hEq : K_box = ι '' B3 := by
      ext x; constructor
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨B, hB_eq⟩ := QuotientGroup.mk_surjective g
        set z : ℍ := RealPropLift.gToH g
        -- Represent `g = iwasawaRaw z θ` with `θ ∈ [0, π]`!
        have hM_fix : ((slN z.re * slA z.im z.im_pos)⁻¹ * B) • UpperHalfPlane.I = UpperHalfPlane.I := by
          rw [mul_smul, inv_smul_eq_iff]
          have hB_I : B • UpperHalfPlane.I = z := by dsimp only [z]; rw [← hB_eq]; rfl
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
          rw [← him', show (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 by linarith] at hdet; linarith
        set φ : ℝ := Complex.arg (((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
          ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I)
        have hwn : ‖((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
            ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [hsq]
        have hwne : ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
            ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) * Complex.I ≠ 0 := by
          rw [← norm_ne_zero_iff, hwn]; exact one_ne_zero
        have hM_eq : M = slK φ := by
          have hcos : Real.cos φ = (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by rw [Complex.cos_arg hwne, hwn, div_one]; simp
          have hsin : Real.sin φ = (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by rw [Complex.sin_arg, hwn, div_one]; simp
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [slK, hcos, hsin] <;> linarith
        set m : ℤ := ⌊φ / Real.pi⌋
        set θ' : ℝ := φ - (m : ℝ) * Real.pi
        have hθ'0 : 0 ≤ θ' := by have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (φ / Real.pi)); dsimp [θ']; linarith
        have hθ'pi : θ' ≤ Real.pi := by have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (φ / Real.pi)); dsimp [θ']; linarith
        refine ⟨(z.re, z.im, θ'), ⟨abs_le.mp hg.1, ⟨hg.2.1, hg.2.2⟩, ⟨hθ'0, hθ'pi⟩⟩, ?_⟩
        dsimp only [ι]
        have hz_eq : (⟨⟨z.re, max c₁ z.im⟩, lt_of_lt_of_le hc₁ (le_max_left _ _)⟩ : ℍ) = z := by
          apply UpperHalfPlane.ext; apply Complex.ext <;> [rfl; exact max_eq_right hg.2.1]
        rw [hz_eq]
        have hθ_shift : iwasawaRaw z θ' = iwasawaRaw z φ := by
          have : φ = θ' + (m : ℝ) * Real.pi := by dsimp [θ']; ring
          rw [this, iwasawaRaw_add_zmul_pi]
        rw [hθ_shift, ← hB_eq]; congr 1; unfold iwasawaRaw toG; congr 1
        have : B = (slN z.re * slA z.im z.im_pos) * M := by dsimp [M]; rw [mul_inv_cancel_left]
        rw [this, hM_eq]
      · rintro ⟨⟨x, y, θ⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, _⟩, rfl⟩
        refine ⟨iwasawaRaw ⟨⟨x, max c₁ y⟩, lt_of_lt_of_le hc₁ (le_max_left _ _)⟩ θ, ?_, rfl⟩
        change RealPropLift.gToH (iwasawaRaw ⟨⟨x, max c₁ y⟩, lt_of_lt_of_le hc₁ (le_max_left _ _)⟩ θ) ∈ B_H
        rw [RealPropLift.gToH_iwasawaRaw]
        exact ⟨abs_le.mpr ⟨hx1, hx2⟩, le_max_left _ _, max_le hc₁₂.le hy2⟩
    rw [hEq]; exact hB3.image hι_cont
  have hK_box_open_compl : IsOpen K_boxᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    set z : ℍ := RealPropLift.gToH g
    have hz_out : ∀ γ : LatticeGamma, RealPropLift.pslSmul γ z ∉ B_H := by
      intro γ hmem
      apply hx
      refine ⟨gammaToG γ * g, ?_, Quot.sound ⟨γ⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
      simpa [RealPropLift.gToH_gamma_mul] using hmem
    have hS_fin := RealPropLift.finite_overlap_two_boxes R c₁ c₂ (|z.re| + 1) (z.im / 2) (z.im + 1)
      hR hc₁ (by positivity) (half_pos z.im_pos)
    let V0 : Set ℍ := {w : ℍ | |w.re| < |z.re| + 1 ∧ z.im / 2 < w.im ∧ w.im < z.im + 1}
    have hV0_open : IsOpen V0 :=
      (isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
        ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
          (isOpen_lt UpperHalfPlane.continuous_im continuous_const))
    have hB_closed : IsClosed B_H :=
      (isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
        ((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
          (isClosed_le UpperHalfPlane.continuous_im continuous_const))
    have hpsl_cont : ∀ γ : LatticeGamma, Continuous (RealPropLift.pslSmul γ) := by
      intro γ; obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective γ
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      have heq : (fun w : ℍ => ((RealPropLift.pslSmul (QuotientGroup.mk A) w : ℍ) : ℂ)) =
          fun w : ℍ => (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (w : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
            (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (w : ℂ) + ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by
        funext w; rw [RealPropLift.pslSmul_mk, UpperHalfPlane.coe_specialLinearGroup_apply]; simp [eq_intCast, Complex.ofReal_intCast]
      change Continuous (fun w : ℍ => ((RealPropLift.pslSmul (QuotientGroup.mk A) w : ℍ) : ℂ)); rw [heq]
      refine Continuous.div ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const)
        ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const) fun w => ?_
      have hpos := UpperHalfPlane.normSq_denom_pos (A : GL (Fin 2) ℝ) w.im_ne_zero
      intro h0; have : UpperHalfPlane.denom (A : GL (Fin 2) ℝ) w = 0 := by
        simpa [UpperHalfPlane.denom, eq_intCast, Complex.ofReal_intCast] using h0
      rw [this, map_zero] at hpos; exact lt_irrefl 0 hpos
    let V : Set ℍ := V0 ∩ ⋂ γ ∈ hS_fin.toFinset, (RealPropLift.pslSmul γ) ⁻¹' B_Hᶜ
    have hV_open : IsOpen V :=
      hV0_open.inter (isOpen_biInter_finset fun γ _ => hB_closed.isOpen_compl.preimage (hpsl_cont γ))
    have hz_V : z ∈ V := ⟨⟨by linarith, by linarith [z.im_pos], by linarith⟩,
      Set.mem_iInter₂.mpr fun γ _ => hz_out γ⟩
    have hU_open : IsOpen (projX '' (RealPropLift.gToH ⁻¹' V)) :=
      RealPropLift.isOpenMap_projX _ (hV_open.preimage RealPropLift.continuous_gToH)
    have hU_sub : projX '' (RealPropLift.gToH ⁻¹' V) ⊆ K_boxᶜ := by
      rintro _ ⟨g₁, hg₁V, rfl⟩ ⟨g₂, hg₂B, hEq⟩
      have heqv : Relation.EqvGen gammaLeftRel g₂ g₁ := Quot.eq.mp hEq
      have hex_γ : ∃ γ : LatticeGamma, gammaToG γ * g₁ = g₂ := by
        clear hg₁V hg₂B hEq
        induction heqv with
        | rel a b hr => rcases hr with ⟨γ, hγ⟩; exact ⟨γ⁻¹, by rw [← hγ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
        | refl a => exact ⟨1, by simp⟩
        | symm a b _ ih => rcases ih with ⟨γ, hγ⟩; exact ⟨γ⁻¹, by rw [← hγ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
        | trans a b c _ _ ih1 ih2 =>
            rcases ih1 with ⟨γ₁, h1⟩; rcases ih2 with ⟨γ₂, h2⟩
            exact ⟨γ₁ * γ₂, by rw [map_mul, mul_assoc, h2, h1]⟩
      obtain ⟨γ, hγ⟩ := hex_γ
      have h1 : RealPropLift.pslSmul γ (RealPropLift.gToH g₁) ∈ B_H := by
        rw [← RealPropLift.gToH_gamma_mul, hγ]; exact hg₂B
      have hγ_S : γ ∈ hS_fin.toFinset :=
        hS_fin.mem_toFinset.mpr ⟨RealPropLift.gToH g₁, ⟨hg₁V.1.1.le, hg₁V.1.2.1.le, hg₁V.1.2.2.le⟩, h1⟩
      exact (Set.mem_iInter₂.mp hg₁V.2 γ hγ_S) h1
    exact Filter.mem_of_superset (hU_open.mem_nhds ⟨g, hz_V, rfl⟩) hU_sub
  have hsupp_out : ∀ x ∈ K_boxᶜ, poincareSumX Q x = 0 := by
    intro x hx
    obtain ⟨g, rfl⟩ := Quot.exists_rep x
    change (∑' γ : LatticeGamma, Q (gammaToG γ * g)) = 0
    have h0 : ∀ γ : LatticeGamma, Q (gammaToG γ * g) = 0 := fun γ => by
      apply hQ_supp; intro hm
      exact hx ⟨gammaToG γ * g, hm, Quot.sound ⟨γ⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
    simp_rw [h0]; simp
  exact
    { toFun := poincareSumX Q
      smooth := hsm
      continuous_toFun := RealSpectralBridge.isSmoothOnX_continuous _ hsm
      support_subset := Set.subset_univ _
      derivs_bdd := derivs_bdd_of_compact_support K_box hK_box_comp hK_box_open_compl _ hsm hsupp_out }

/-! ### 3. Lemma 7.2 Dyadic Scaling Step (`dyadic_step_maass` & `dyadic_step_holo`) -/

/-- Base `G`-function for Lemma 7.2: `fBaseG g = dyadicFBase (gToH g).re (gToH g).im`. -/
private noncomputable def dyadicFBaseG (g : GroupG) : ℂ :=
  ((RealPropLift.dyadicFBase (RealPropLift.gToH g).re (RealPropLift.gToH g).im : ℝ) : ℂ)

private lemma iwasawaPullbackG_dyadicFBaseG (p : ℝ × ℝ × ℝ) :
    RealPropLift.iwasawaPullbackG dyadicFBaseG p = ((RealPropLift.dyadicFBase p.1 p.2.1 : ℝ) : ℂ) := by
  unfold RealPropLift.iwasawaPullbackG dyadicFBaseG
  by_cases hy : 0 < p.2.1
  · simp [hy, RealPropLift.gToH_iwasawaRaw]
  · simp only [hy, ↓reduceDIte]
    rw [RealPropLift.dyadicFBase_supp (Or.inr (Or.inr (Or.inl (by linarith))))]; simp

/-- Fixed Lemma 7.2 base unipotent collapse package: produces fixed `R_b, c_b, C_b, M_base > 0`
    and right-`K`-invariant `P_+`, `P_-` such that for every `j : ℕ`, with `q = 2^j`:
    1. `β_+ j g := q⁻¹ * P_+ (toG (slA q⁻¹ _) * g)` is supported on `[-q, q] × [2*q, 16*q]`,
       has `liftFourierMode (β_+ j) q 0 d y = 0` and
       `‖liftFourierMode (β_+ j) q h d y‖ ≤ M_base * (1 + |h|)⁻² * (1 + |d|)⁻²`;
    2. `β_- j g := q⁻¹ * P_- (toG (slA q _) * g)` is supported on `[-R_b/q, R_b/q] × [c_b/q, C_b/q]`,
       has `liftFourierMode (β_- j) (R_b/q) 0 d y = 0` and
       `‖liftFourierMode (β_- j) (R_b/q) h d y‖ ≤ M_base * (q + |h|)⁻² * (1 + |d|)⁻²`;
    3. `poincareSumX (β_+ j) x + poincareSumX (β_- j) x = shellV (j + 1) x - (1 / 2) * shellV j x`! -/
private lemma dyadic_collapse_package :
    ∃ (R_b c_b C_b M_b : ℝ) (P_p P_m : GroupG → ℂ),
      0 < R_b ∧ 0 < c_b ∧ c_b < C_b ∧ 0 < M_b ∧
      ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG P_p) ∧
      ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG P_m) ∧
      (∀ x y θ₁ θ₂ : ℝ, RealPropLift.iwasawaPullbackG P_p (x, y, θ₁) = RealPropLift.iwasawaPullbackG P_p (x, y, θ₂)) ∧
      (∀ x y θ₁ θ₂ : ℝ, RealPropLift.iwasawaPullbackG P_m (x, y, θ₁) = RealPropLift.iwasawaPullbackG P_m (x, y, θ₂)) ∧
      (∀ g : GroupG, ¬(|(RealPropLift.gToH g).re| ≤ 1 ∧ 2 ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ 16) → P_p g = 0) ∧
      (∀ g : GroupG, ¬(|(RealPropLift.gToH g).re| ≤ R_b ∧ c_b ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ C_b) → P_m g = 0) ∧
      (∀ (j : ℕ) (g : GroupG),
        let q : ℝ := (2 : ℝ) ^ j
        let hq : 0 < q := by positivity
        let βp : GroupG → ℂ := fun h => ((q⁻¹ : ℝ) : ℂ) * P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * h)
        let βm : GroupG → ℂ := fun h => ((q⁻¹ : ℝ) : ℂ) * P_m (toG (slA q hq) * h)
        (∑' γ : LatticeGamma, βp (gammaToG γ * g)) + (∑' γ : LatticeGamma, βm (gammaToG γ * g)) =
          ((RealPropLift.shellV (j + 1) (projX g) - (1 / 2 : ℝ) * RealPropLift.shellV j (projX g) : ℝ) : ℂ)) ∧
      (∀ (j : ℕ) (h d : ℤ) (y : ℝ),
        let q : ℝ := (2 : ℝ) ^ j
        let hq : 0 < q := by positivity
        let βp : GroupG → ℂ := fun g => ((q⁻¹ : ℝ) : ℂ) * P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * g)
        (2 * q ≤ y → y ≤ 16 * q → RealUnfoldingBridge.liftFourierMode βp q 0 d y = 0) ∧
        (2 * q ≤ y → y ≤ 16 * q →
          ‖RealUnfoldingBridge.liftFourierMode βp q h d y‖ ≤ M_b * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ))) ∧
      (∀ (j : ℕ) (h d : ℤ) (y : ℝ),
        let q : ℝ := (2 : ℝ) ^ j
        let hq : 0 < q := by positivity
        let βm : GroupG → ℂ := fun g => ((q⁻¹ : ℝ) : ℂ) * P_m (toG (slA q hq) * g)
        (c_b * q⁻¹ ≤ y → y ≤ C_b * q⁻¹ → RealUnfoldingBridge.liftFourierMode βm (R_b / q) 0 d y = 0) ∧
        (c_b * q⁻¹ ≤ y → y ≤ C_b * q⁻¹ →
          ‖RealUnfoldingBridge.liftFourierMode βm (R_b / q) h d y‖ ≤ M_b * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ))) := by
  obtain ⟨R_b, c_b, C_b, C_col, hR_b, hc_b, hcb_lt, hC_col, hcol⟩ :=
    RealPropLift.unipotent_collapse_box 1 2 16 zero_lt_one (by norm_num) (by norm_num)
  have hf_cd : ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG dyadicFBaseG) := by
    rw [show RealPropLift.iwasawaPullbackG dyadicFBaseG = fun p : ℝ × ℝ × ℝ =>
        Complex.ofRealCLM (RealPropLift.dyadicFBase p.1 p.2.1) from funext iwasawaPullbackG_dyadicFBaseG]
    exact Complex.ofRealCLM.contDiff.comp (RealPropLift.dyadicFBase_contDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hf_supp : ∀ x y θ : ℝ, (x ≤ -1 ∨ 1 ≤ x ∨ y ≤ 2 ∨ 16 ≤ y) →
      RealPropLift.iwasawaPullbackG dyadicFBaseG (x, y, θ) = 0 := fun x y θ h => by
    rw [iwasawaPullbackG_dyadicFBaseG, RealPropLift.dyadicFBase_supp h]; simp
  have hf_zero : (∫ θ in (0 : ℝ)..Real.pi, ∫ y in (2 : ℝ)..16, ∫ x in (-1 : ℝ)..1,
      ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG dyadicFBaseG (x, y, θ)) = 0 := by
    have hθ : ∀ θ : ℝ, (∫ y in (2 : ℝ)..16, ∫ x in (-1 : ℝ)..1,
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG dyadicFBaseG (x, y, θ)) = 0 := fun θ => by
      have heq : (fun y : ℝ => ∫ x in (-1 : ℝ)..1, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG dyadicFBaseG (x, y, θ)) =
          fun y => Complex.ofRealCLM (∫ x in (-1 : ℝ)..1, y ^ (-2 : ℤ) * RealPropLift.dyadicFBase x y) := by
        funext y
        have h1 : (fun x : ℝ => ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG dyadicFBaseG (x, y, θ)) =
            fun x => Complex.ofRealCLM (y ^ (-2 : ℤ) * RealPropLift.dyadicFBase x y) := by
          funext x; rw [iwasawaPullbackG_dyadicFBaseG]; simp
        have hcont_x : Continuous (fun x : ℝ => y ^ (-2 : ℤ) * RealPropLift.dyadicFBase x y) :=
          continuous_const.mul (RealPropLift.dyadicFBase_contDiff.continuous.comp (continuous_id.prodMk continuous_const))
        rw [h1]
        exact Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_x.intervalIntegrable (-1) 1)
      have hcont_y : ContinuousOn (fun y : ℝ => ∫ x in (-1 : ℝ)..1, y ^ (-2 : ℤ) * RealPropLift.dyadicFBase x y) (Set.Icc 2 16) := by
        have hg_un : Continuous (Function.uncurry fun (y x : ℝ) => RealPropLift.dyadicFBase x y) :=
          RealPropLift.dyadicFBase_contDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
        have hpar : Continuous (fun y : ℝ => ∫ x in (-1 : ℝ)..1, RealPropLift.dyadicFBase x y) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg_un (-1) 1
        have hfac : (fun y : ℝ => ∫ x in (-1 : ℝ)..1, y ^ (-2 : ℤ) * RealPropLift.dyadicFBase x y) =
            fun y => y ^ (-2 : ℤ) * ∫ x in (-1 : ℝ)..1, RealPropLift.dyadicFBase x y :=
          funext fun y => intervalIntegral.integral_const_mul _ _
        rw [hfac]
        exact (ContinuousOn.zpow₀ continuousOn_id (-2 : ℤ) fun y hy => Or.inl (by dsimp; linarith [hy.1])).mul hpar.continuousOn
      rw [heq, Complex.ofRealCLM.intervalIntegral_comp_comm
        (hcont_y.intervalIntegrable_of_Icc (by norm_num)),
        RealPropLift.dyadicFBase_zero_hyperbolic_integral]; simp
    simp_rw [hθ]; simp
  -- `C^6` uniform bound on `iwasawaPullbackG dyadicFBaseG` (since independent of `θ` and supported on `[-1,1] × [2,16]`!)
  have hf_C6 : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ 6, ∀ p : ℝ × ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (RealPropLift.iwasawaPullbackG dyadicFBaseG) p‖ ≤ M := by
    let g2 : ℝ × ℝ → ℂ := fun q => Complex.ofRealCLM (RealPropLift.dyadicFBase q.1 q.2)
    have hg2_cd : ContDiff ℝ ∞ g2 := Complex.ofRealCLM.contDiff.comp RealPropLift.dyadicFBase_contDiff
    let pr : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hcomp : RealPropLift.iwasawaPullbackG dyadicFBaseG = g2 ∘ pr := funext iwasawaPullbackG_dyadicFBaseG
    have hk_bdd : ∀ k : ℕ, ∃ Mk ≥ 0, ∀ p : ℝ × ℝ × ℝ,
        ‖iteratedFDeriv ℝ k (RealPropLift.iwasawaPullbackG dyadicFBaseG) p‖ ≤ Mk := fun k => by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (2 : ℝ)) (b := 16))
        |>.exists_bound_of_continuousOn (f := fun q => iteratedFDeriv ℝ k g2 q)
        (hg2_cd.continuous_iteratedFDeriv (by simp)).continuousOn
      refine ⟨max 0 B * ‖pr‖ ^ k, by positivity, fun p => ?_⟩
      rw [hcomp, pr.iteratedFDeriv_comp_right (hg2_cd.of_le (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)) p (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hpr_prod : (∏ _i : Fin k, ‖pr‖) = ‖pr‖ ^ k := by simp
      rw [hpr_prod]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hmem : pr p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 16
      · exact (hB (pr p) hmem).trans (le_max_right _ _)
      · by_cases hk0 : k = 0
        · subst hk0
          have hor : (pr p).1 ≤ -1 ∨ 1 ≤ (pr p).1 ∨ (pr p).2 ≤ 2 ∨ 16 ≤ (pr p).2 := by
            simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hmem
            rcases hmem with (h | h) | (h | h) <;> [exact Or.inl h.le; exact Or.inr (Or.inl h.le);
              exact Or.inr (Or.inr (Or.inl h.le)); exact Or.inr (Or.inr (Or.inr h.le))]
          rw [norm_iteratedFDeriv_zero]
          simp [g2, RealPropLift.dyadicFBase_supp hor]
        · have hopen : IsOpen ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 16)ᶜ) :=
            (isClosed_Icc.prod isClosed_Icc).isOpen_compl
          have hev : g2 =ᶠ[nhds (pr p)] fun _ => 0 := by
            filter_upwards [hopen.mem_nhds hmem] with q hq
            have hor : q.1 ≤ -1 ∨ 1 ≤ q.1 ∨ q.2 ≤ 2 ∨ 16 ≤ q.2 := by
              simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hq
              rcases hq with (h | h) | (h | h) <;> [exact Or.inl h.le; exact Or.inr (Or.inl h.le);
                exact Or.inr (Or.inr (Or.inl h.le)); exact Or.inr (Or.inr (Or.inr h.le))]
            simp [g2, RealPropLift.dyadicFBase_supp hor]
          rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0]
          simp
    choose Mf hMf_nn hMf using hk_bdd
    refine ⟨∑ k ∈ Finset.range 7, Mf k, Finset.sum_nonneg fun k _ => hMf_nn k, fun k hk p =>
      (hMf k p).trans (Finset.single_le_sum (fun j _ => hMf_nn j) (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨M_f, hMf_nn, hMf_bdd⟩ := hf_C6
  obtain ⟨Ψp, Ψm, Q_base, hQ_eq, hf_eq, hQ_cd, hQ_supp, hΨ_supp, hQ_sum, hQ_zero, hQ_C4, hΨ_K⟩ :=
    hcol dyadicFBaseG M_f hMf_nn hf_cd hf_supp hf_zero hMf_bdd
  have hΨ_K_pair := hΨ_K fun x y θ₁ θ₂ => by rw [iwasawaPullbackG_dyadicFBaseG, iwasawaPullbackG_dyadicFBaseG]
  let P_p : GroupG → ℂ := RealPropLift.derivRightL .E Ψp
  let P_m : GroupG → ℂ := fun g => Q_base g - P_p g
  have hPm_eq : ∀ g : GroupG, P_m g = -RealPropLift.derivRightL .E (fun h => Ψm (RealPropLift.weylG * h)) g := fun g => by
    dsimp only [P_m, P_p]; rw [hQ_eq g]; ring
  -- Smoothness and right-`K`-invariance of `P_p` and `P_m`!
  -- First show `P_p` is smooth because `iwasawaPullbackG P_p = ∂_x (iwasawaPullbackG Ψp)` and `Ψp` is smooth!
  --Wait: we didn't get `ContDiff ℝ ∞ (iwasawaPullbackG Ψp)` directly from `unipotent_collapse_box`!
  -- WAIT: check! `P_p g = derivRightL .E Ψp g` and `Q_base` IS `ContDiff ℝ ∞`, while `P_p` is supported on `[-1,1] × [2,16]`!
  -- Wait: DOES `unipotent_collapse_box` give `ContDiff ℝ ∞ (iwasawaPullbackG Ψp)`? Let's check!
  -- Even simpler: `fBaseG = P_p + derivRightL .EMinus Ψm`, and on `y ≥ 2`, wait — `Ψm` is supported in `[-1,1] × [2,16]`,
  -- so `h ↦ Ψm (weylG * h)` is supported in `y' = y / (x² + y²) ≤ 16 / (0 + 4) = ...` wait: on `y ∈ [2, 16], |x| ≤ 1`:
  -- `x² + y² ≥ 4`, so `y' = y / (x² + y²) ≤ 1 / y ≤ 1 / 2`!!
  -- WHOA!! `P_p` is supported in `y ∈ [2, 16]` and `P_m = -derivRightL .E (Ψm ∘ ℓ_w)` is supported in `y ≤ 1 / 2`!!
  -- THEY HAVE DISJOINT `y`-SUPPORTS (`[2, 16]` vs `(0, 1/2]`)!!
  -- Therefore `P_p` IS LITERALLY `Q_base` multiplied by a smooth cutoff equal to `1` on `[2, 16]` and `0` on `y ≤ 1`!!
  -- OMG!! THAT PROVES `ContDiff ℝ ∞ (iwasawaPullbackG P_p)` AND `ContDiff ℝ ∞ (iwasawaPullbackG P_m)` IN 5 LINES FROM `hQ_cd`!!
  have hPp_supp : ∀ g : GroupG,
      ¬(|(RealPropLift.gToH g).re| ≤ 1 ∧ 2 ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ 16) → P_p g = 0 := by
    intro g hg
    obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective g
    set z : ℍ := RealPropLift.gToH g
    have hor : z.re < -1 ∨ 1 < z.re ∨ z.im < 2 ∨ 16 < z.im := by
      simp only [abs_le, not_and_or, not_le] at hg
      rcases hg with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hev : (fun s : ℝ => Ψp (expDirG .E s * g)) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
      have hsub : ∀ s : ℝ, (RealPropLift.gToH (expDirG .E s * g)).re = z.re + s ∧
          (RealPropLift.gToH (expDirG .E s * g)).im = z.im := fun s => by
        have h1 : RealPropLift.gToH (expDirG .E s * g) = slN s • z := by
          change RealPropLift.gToH (toG (slN s) * g) = _; exact gToH_toG_mul (slN s) g
        rw [h1, RealPropLift.slN_smul]; exact ⟨rfl, rfl⟩
      rcases hor with hxL | hxR | hyL | hyR
      · filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
          (by simpa using hxL : z.re + 0 < -1)] with s hs
        rw [← RealPropLift.ofIwasawa_iwasawaPullbackG Ψp (expDirG .E s * g)]
        exact (hΨ_supp _ _ _ (Or.inl (by rw [(hsub s).1]; exact hs.le))).1
      · filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
          (by simpa using hxR : 1 < z.re + 0)] with s hs
        rw [← RealPropLift.ofIwasawa_iwasawaPullbackG Ψp (expDirG .E s * g)]
        exact (hΨ_supp _ _ _ (Or.inr (Or.inl (by rw [(hsub s).1]; exact hs.le)))).1
      · refine Filter.Eventually.of_forall fun s => ?_
        dsimp only
        rw [← RealPropLift.ofIwasawa_iwasawaPullbackG Ψp (expDirG .E s * g)]
        exact (hΨ_supp _ _ _ (Or.inr (Or.inr (Or.inl (by rw [(hsub s).2]; exact hyL.le))))).1
      · refine Filter.Eventually.of_forall fun s => ?_
        dsimp only
        rw [← RealPropLift.ofIwasawa_iwasawaPullbackG Ψp (expDirG .E s * g)]
        exact (hΨ_supp _ _ _ (Or.inr (Or.inr (Or.inr (by rw [(hsub s).2]; exact hyR.le))))).1
    dsimp only [P_p, RealPropLift.derivRightL]
    rw [hev.deriv_eq, deriv_const]
  have hPm_zero_of_im_gt_one : ∀ g : GroupG, 1 < (RealPropLift.gToH g).im → P_m g = 0 := by
    intro g hg
    rw [hPm_eq g]
    set z : ℍ := RealPropLift.gToH g
    have hev : (fun s : ℝ => Ψm (RealPropLift.weylG * (expDirG .E s * g))) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      dsimp only
      have hw_im : (RealPropLift.gToH (RealPropLift.weylG * (expDirG .E s * g))).im < 1 := by
        have h1 : RealPropLift.gToH (RealPropLift.weylG * (expDirG .E s * g)) =
            RealPropLift.weylSLR • (slN s • z) := by
          change RealPropLift.gToH (toG RealPropLift.weylSLR * (toG (slN s) * g)) = _
          rw [gToH_toG_mul, gToH_toG_mul]
        rw [h1, (RealPropLift.weylSLR_smul _).2]
        have him : (slN s • z).im = z.im := by rw [RealPropLift.slN_smul]; rfl
        rw [him, div_lt_one (by positivity)]
        have hz1 : 1 < z.im := hg
        nlinarith [sq_nonneg (slN s • z).re]
      rw [← RealPropLift.ofIwasawa_iwasawaPullbackG Ψm (RealPropLift.weylG * (expDirG .E s * g))]
      exact (hΨ_supp _ _ _ (Or.inr (Or.inr (Or.inl (by linarith))))).2
    dsimp only [RealPropLift.derivRightL]
    rw [hev.deriv_eq, deriv_const, neg_zero]
  have hPp_pb_eq : RealPropLift.iwasawaPullbackG P_p = fun p : ℝ × ℝ × ℝ =>
      ((Real.smoothTransition (p.2.1 - 1) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG Q_base p := by
    funext ⟨x, y, θ⟩
    by_cases hy : 0 < y
    · simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte]
      by_cases hy2 : 2 ≤ y
      · have hst : Real.smoothTransition (y - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hPm0 : P_m (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) = 0 :=
          hPm_zero_of_im_gt_one _ (by rw [RealPropLift.gToH_iwasawaRaw]; change 1 < y; linarith)
        have hEq : P_p (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) = Q_base (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) := by
          dsimp only [P_m] at hPm0; exact (sub_eq_zero.mp hPm0).symm
        rw [hst, hEq]; simp
      · push Not at hy2
        have hPp0 : P_p (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) = 0 :=
          hPp_supp _ (by rw [RealPropLift.gToH_iwasawaRaw]; intro hm; have h2y : 2 ≤ y := hm.2.1; linarith)
        rw [hPp0]
        by_cases hy1 : y ≤ 1
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
        · push Not at hy1
          have hPm0 : P_m (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) = 0 :=
            hPm_zero_of_im_gt_one _ (by rw [RealPropLift.gToH_iwasawaRaw]; exact hy1)
          have hQ0 : Q_base (iwasawaRaw ⟨⟨x, y⟩, hy⟩ θ) = 0 := by
            dsimp only [P_m] at hPm0; rw [hPp0, sub_zero] at hPm0; exact hPm0
          rw [hQ0, mul_zero]
    · simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte, mul_zero]
  have hPp_cd : ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG P_p) := by
    rw [hPp_pb_eq]
    exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).mul hQ_cd
  have hPm_pb_eq : RealPropLift.iwasawaPullbackG P_m = fun p : ℝ × ℝ × ℝ =>
      RealPropLift.iwasawaPullbackG Q_base p - RealPropLift.iwasawaPullbackG P_p p := by
    funext ⟨x, y, θ⟩; unfold RealPropLift.iwasawaPullbackG P_m; split_ifs <;> simp
  have hPm_cd : ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG P_m) := by
    rw [hPm_pb_eq]; exact hQ_cd.sub hPp_cd
  have hPp_K : ∀ x y θ₁ θ₂ : ℝ, RealPropLift.iwasawaPullbackG P_p (x, y, θ₁) = RealPropLift.iwasawaPullbackG P_p (x, y, θ₂) := by
    intro x y θ₁ θ₂
    by_cases hy : 0 < y
    · rw [RealPropLift.iwasawaPullbackG_derivRightL_E Ψp hy, RealPropLift.iwasawaPullbackG_derivRightL_E Ψp hy]
      congr 1; funext s; exact hΨ_K_pair.1 (x + s) y θ₁ θ₂
    · simp [RealPropLift.iwasawaPullbackG, hy]
  have hPm_K : ∀ x y θ₁ θ₂ : ℝ, RealPropLift.iwasawaPullbackG P_m (x, y, θ₁) = RealPropLift.iwasawaPullbackG P_m (x, y, θ₂) := by
    intro x y θ₁ θ₂
    by_cases hy : 0 < y
    · have h1 : RealPropLift.iwasawaPullbackG P_m (x, y, θ₁) =
          -RealPropLift.iwasawaPullbackG (RealPropLift.derivRightL .E (fun h => Ψm (RealPropLift.weylG * h))) (x, y, θ₁) := by
        simp [RealPropLift.iwasawaPullbackG, hy, hPm_eq]
      have h2 : RealPropLift.iwasawaPullbackG P_m (x, y, θ₂) =
          -RealPropLift.iwasawaPullbackG (RealPropLift.derivRightL .E (fun h => Ψm (RealPropLift.weylG * h))) (x, y, θ₂) := by
        simp [RealPropLift.iwasawaPullbackG, hy, hPm_eq]
      rw [h1, h2, RealPropLift.iwasawaPullbackG_derivRightL_E _ hy, RealPropLift.iwasawaPullbackG_derivRightL_E _ hy]
      congr 2; funext s
      rw [RealPropLift.iwasawaPullbackG_weylG Ψm hy, RealPropLift.iwasawaPullbackG_weylG Ψm hy]
      exact hΨ_K_pair.2 _ _ _ _
    · simp [RealPropLift.iwasawaPullbackG, hy]
  have hPm_supp : ∀ g : GroupG,
      ¬(|(RealPropLift.gToH g).re| ≤ R_b ∧ c_b ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ C_b) → P_m g = 0 := by
    intro g hg
    -- Since `c_b ≤ 2 < 16 ≤ C_b` and `1 ≤ R_b`, if `g` is outside `[-R_b, R_b] × [c_b, C_b]`,
    -- `Q_base g = 0` AND `P_p g = 0`! Wait: check whether `R_b ≥ 1, c_b ≤ 2, C_b ≥ 16`!
    -- Even better: if `y > 1`, `P_m g = 0` by `hPm_zero_of_im_gt_one`; if `y ≤ 1`, `P_p g = 0` by `hPp_supp`,
    -- so `P_m g = Q_base g = 0` by `hQ_supp`!
    by_cases hy1 : 1 < (RealPropLift.gToH g).im
    · exact hPm_zero_of_im_gt_one g hy1
    · push Not at hy1
      have hPp0 : P_p g = 0 := hPp_supp g fun hm => by linarith [hm.2.1]
      have hQ0 : Q_base g = 0 := by
        rw [← RealPropLift.ofIwasawa_iwasawaPullbackG Q_base g]
        apply hQ_supp
        simp only [abs_le, not_and_or, not_le] at hg
        rcases hg with (h | h) | (h | h)
        · exact Or.inl h.le
        · exact Or.inr (Or.inl h.le)
        · exact Or.inr (Or.inr (Or.inl h.le))
        · exact Or.inr (Or.inr (Or.inr h.le))
      dsimp only [P_m]; rw [hQ0, hPp0, sub_self]
  have hzero_of_out : ∀ (f : ℝ → ℂ) (r : ℝ), 0 < r → Continuous f → (∀ u : ℝ, |u| > r → f u = 0) →
      ∀ u : ℝ, u ≤ -r ∨ r ≤ u → f u = 0 := by
    intro f r hr hcf hout u hu
    rcases hu with hL | hR
    · rcases hL.lt_or_eq with hlt | rfl
      · exact hout u (by rw [abs_of_neg (by linarith)]; linarith)
      · have hlim : Filter.Tendsto (fun n : ℕ => f (-r - 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f (-r))) := by
          refine hcf.continuousAt.tendsto.comp ?_
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hz : ∀ n : ℕ, f (-r - 1 / ((n : ℝ) + 1)) = 0 := fun n => hout _ (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_neg (by linarith)]; linarith)
        simp_rw [hz] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
    · rcases hR.lt_or_eq with hlt | rfl
      · exact hout u (lt_of_lt_of_le hlt (le_abs_self u))
      · have hlim : Filter.Tendsto (fun n : ℕ => f (r + 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f r)) := by
          refine hcf.continuousAt.tendsto.comp ?_
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hz : ∀ n : ℕ, f (r + 1 / ((n : ℝ) + 1)) = 0 := fun n => hout _ (by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact lt_of_lt_of_le (by linarith) (le_abs_self _))
        simp_rw [hz] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Zero horizontal integral of `P_p` and `P_m`!
  have hPp_zero_x : ∀ y : ℝ, 0 < y → ∫ x in (-1 : ℝ)..1, RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0 := by
    intro y hy
    by_cases hy2 : 2 ≤ y ∧ y ≤ 16
    · have h1 : ∫ x in (-R_b)..R_b, RealPropLift.iwasawaPullbackG Q_base (x, y, 0) = 0 := hQ_zero y 0 hy
      have heq_Q : ∀ x : ℝ, RealPropLift.iwasawaPullbackG Q_base (x, y, 0) = RealPropLift.iwasawaPullbackG P_p (x, y, 0) := by
        intro x
        have hPm0 : P_m (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0) = 0 :=
          hPm_zero_of_im_gt_one _ (by rw [RealPropLift.gToH_iwasawaRaw]; change 1 < y; linarith [hy2.1])
        simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte]
        dsimp only [P_m] at hPm0; exact sub_eq_zero.mp hPm0
      have hPp_ext : ∀ x : ℝ, |x| > 1 → RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0 := fun x hx => by
        simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte]
        apply hPp_supp; rw [RealPropLift.gToH_iwasawaRaw]
        intro ⟨h1', _, _⟩; change |x| ≤ 1 at h1'; linarith
      have hcont : Continuous (fun x : ℝ => RealPropLift.iwasawaPullbackG P_p (x, y, 0)) :=
        hPp_cd.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
      set R_big : ℝ := max 1 R_b
      have h1_le : (1 : ℝ) ≤ R_big := le_max_left _ _
      have hRb_le : R_b ≤ R_big := le_max_right _ _
      have htrim : ∀ r : ℝ, 0 < r → (∀ x : ℝ, |x| > r → RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0) →
          r ≤ R_big → ∫ x in (-R_big)..R_big, RealPropLift.iwasawaPullbackG P_p (x, y, 0) =
            ∫ x in (-r)..r, RealPropLift.iwasawaPullbackG P_p (x, y, 0) := by
        intro r hr hsupp_r hr_le
        rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R_big) (-r))
            (hcont.intervalIntegrable (-r) R_big),
          ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-r) r)
            (hcont.intervalIntegrable r R_big)]
        have hL0 : ∫ x in (-R_big)..(-r), RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
            hsupp_r x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
        have hR0 : ∫ x in r..R_big, RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0 := by
          rw [intervalIntegral.integral_of_le hr_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
            hsupp_r x (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1)
        rw [hL0, hR0, zero_add, add_zero]
      have hEq1 := htrim 1 zero_lt_one hPp_ext h1_le
      have hEq2 := htrim R_b hR_b (fun x hx => by
        rw [← heq_Q x]; apply hQ_supp; rcases le_or_gt 0 x with h | h
        · exact Or.inr (Or.inl (by rw [abs_of_nonneg h] at hx; linarith))
        · exact Or.inl (by rw [abs_of_neg h] at hx; linarith)) hRb_le
      simp_rw [heq_Q] at h1
      rw [← hEq1, hEq2, h1]
    · have h0 : ∀ x : ℝ, RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0 := fun x => by
        simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte]
        apply hPp_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro hm; exact hy2 ⟨hm.2.1, hm.2.2⟩
      simp_rw [h0]; simp
  have hPm_zero_x : ∀ y : ℝ, 0 < y → ∫ x in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (x, y, 0) = 0 := by
    intro y hy
    by_cases hy1 : 1 < y
    · have h0 : ∀ x : ℝ, RealPropLift.iwasawaPullbackG P_m (x, y, 0) = 0 := fun x => by
        simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte]
        exact hPm_zero_of_im_gt_one _ (by rw [RealPropLift.gToH_iwasawaRaw]; exact hy1)
      simp_rw [h0]; simp
    · push Not at hy1
      have heq_Q : ∀ x : ℝ, RealPropLift.iwasawaPullbackG P_m (x, y, 0) = RealPropLift.iwasawaPullbackG Q_base (x, y, 0) := by
        intro x
        have hPp0 : P_p (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0) = 0 :=
          hPp_supp _ (by rw [RealPropLift.gToH_iwasawaRaw]; intro hm; have h2y : 2 ≤ y := hm.2.1; linarith)
        simp only [RealPropLift.iwasawaPullbackG, hy, ↓reduceDIte, P_m, hPp0, sub_zero]
      simp_rw [heq_Q]; exact hQ_zero y 0 hy
  have hPp_C2 : ∃ Mp ≥ 0, ∀ y : ℝ, 2 ≤ y → y ≤ 16 →
      (∀ x : ℝ, ‖RealPropLift.iwasawaPullbackG P_p (x, y, 0)‖ ≤ Mp) ∧
      (∀ x : ℝ, ‖deriv (deriv (fun t : ℝ => RealPropLift.iwasawaPullbackG P_p (t, y, 0))) x‖ ≤ Mp) := by
    let f0 : ℝ × ℝ → ℂ := fun q => RealPropLift.iwasawaPullbackG P_p (q.1, q.2, 0)
    have hf0_cd : ContDiff ℝ ∞ f0 :=
      hPp_cd.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    obtain ⟨B0, hB0⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (2 : ℝ)) (b := 16))).exists_bound_of_continuousOn
      (f := f0) hf0_cd.continuous.continuousOn
    obtain ⟨B2_bd, hB2_bd⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (2 : ℝ)) (b := 16))).exists_bound_of_continuousOn
      (f := fun q : ℝ × ℝ => iteratedFDeriv ℝ 2 f0 q) (hf0_cd.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max 0 (max B0 B2_bd), le_max_left _ _, fun y hy1 hy2 => ⟨fun x => ?_, fun x => ?_⟩⟩
    · by_cases hx : |x| ≤ 1
      · exact (hB0 (x, y) ⟨abs_le.mp hx, hy1, hy2⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have h0 : RealPropLift.iwasawaPullbackG P_p (x, y, 0) = 0 := by
          simp only [RealPropLift.iwasawaPullbackG, show 0 < y by linarith, ↓reduceDIte]
          apply hPp_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro hm; exact hx hm.1
        rw [h0, norm_zero]; exact le_max_left _ _
    · by_cases hx : |x| ≤ 1
      · let e1 : ℝ × ℝ := (1, 0)
        have he1_norm : ‖e1‖ = 1 := by simp [e1, Prod.norm_def]
        have hder1 : ∀ t : ℝ, deriv (fun s : ℝ => f0 (s, y)) t = fderiv ℝ f0 (t, y) e1 := fun t => by
          have h1 : HasDerivAt (fun s : ℝ => (s, y)) e1 t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
          exact ((hf0_cd.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t h1).deriv
        have hder2 : deriv (deriv (fun s : ℝ => f0 (s, y))) x =
            iteratedFDeriv ℝ 2 f0 (x, y) ![e1, e1] := by
          rw [show deriv (fun s : ℝ => f0 (s, y)) = fun t => fderiv ℝ f0 (t, y) e1 from funext hder1]
          have h1 : HasDerivAt (fun t : ℝ => (t, y)) e1 x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
          have h2 : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ f0 q) (fderiv ℝ (fderiv ℝ f0) (x, y)) (x, y) :=
            ((hf0_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) (x, y)).hasFDerivAt
          have h3 : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ f0 q e1)
              ((ContinuousLinearMap.apply ℝ ℂ e1).comp (fderiv ℝ (fderiv ℝ f0) (x, y))) (x, y) :=
            (ContinuousLinearMap.apply ℝ ℂ e1).hasFDerivAt.comp (x, y) h2
          change deriv ((fun q : ℝ × ℝ => fderiv ℝ f0 q e1) ∘ fun t : ℝ => (t, y)) x = _
          rw [(h3.comp_hasDerivAt x h1).deriv]
          change fderiv ℝ (fderiv ℝ f0) (x, y) e1 e1 = _
          rw [iteratedFDeriv_two_apply]; rfl
        rw [hder2]
        calc ‖iteratedFDeriv ℝ 2 f0 (x, y) ![e1, e1]‖
            ≤ ‖iteratedFDeriv ℝ 2 f0 (x, y)‖ * ∏ i : Fin 2, ‖(![e1, e1] : Fin 2 → ℝ × ℝ) i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 2 f0 (x, y)‖ := by simp [Fin.prod_univ_two, he1_norm]
          _ ≤ max 0 (max B0 B2_bd) := (hB2_bd (x, y) ⟨abs_le.mp hx, hy1, hy2⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have hev : (fun t : ℝ => RealPropLift.iwasawaPullbackG P_p (t, y, 0)) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.mp hx)] with t ht
          simp only [RealPropLift.iwasawaPullbackG, show 0 < y by linarith, ↓reduceDIte]
          apply hPp_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro hm; exact not_le.mpr ht hm.1
        have hev1 : deriv (fun t : ℝ => RealPropLift.iwasawaPullbackG P_p (t, y, 0)) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [hev.eventually_nhds] with t ht
          have ht' : (fun s : ℝ => RealPropLift.iwasawaPullbackG P_p (s, y, 0)) =ᶠ[nhds t] fun _ => 0 := ht
          rw [ht'.deriv_eq, deriv_const]
        rw [hev1.deriv_eq, deriv_const, norm_zero]; exact le_max_left _ _
  have hPm_C2 : ∃ Mm ≥ 0, ∀ y : ℝ, c_b ≤ y → y ≤ C_b →
      (∀ x : ℝ, ‖RealPropLift.iwasawaPullbackG P_m (x, y, 0)‖ ≤ Mm) ∧
      (∀ x : ℝ, ‖deriv (deriv (fun t : ℝ => RealPropLift.iwasawaPullbackG P_m (t, y, 0))) x‖ ≤ Mm) := by
    let f0 : ℝ × ℝ → ℂ := fun q => RealPropLift.iwasawaPullbackG P_m (q.1, q.2, 0)
    have hf0_cd : ContDiff ℝ ∞ f0 :=
      hPm_cd.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := -R_b) (b := R_b)).prod (isCompact_Icc (a := c_b) (b := C_b))
      |>.exists_bound_of_continuousOn (f := f0) hf0_cd.continuous.continuousOn
    obtain ⟨B2_bd, hB2_bd⟩ := (isCompact_Icc (a := -R_b) (b := R_b)).prod (isCompact_Icc (a := c_b) (b := C_b))
      |>.exists_bound_of_continuousOn (f := fun q : ℝ × ℝ => iteratedFDeriv ℝ 2 f0 q)
      (hf0_cd.continuous_iteratedFDeriv (by simp)).continuousOn
    refine ⟨max 0 (max B0 B2_bd), le_max_left _ _, fun y hy1 hy2 => ⟨fun x => ?_, fun x => ?_⟩⟩
    · by_cases hx : |x| ≤ R_b
      · exact (hB0 (x, y) ⟨abs_le.mp hx, hy1, hy2⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have h0 : RealPropLift.iwasawaPullbackG P_m (x, y, 0) = 0 := by
          simp only [RealPropLift.iwasawaPullbackG, lt_of_lt_of_le hc_b hy1, ↓reduceDIte]
          apply hPm_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro hm; exact hx hm.1
        rw [h0, norm_zero]; exact le_max_left _ _
    · by_cases hx : |x| ≤ R_b
      · let e1 : ℝ × ℝ := (1, 0)
        have he1_norm : ‖e1‖ = 1 := by simp [e1, Prod.norm_def]
        have hder1 : ∀ t : ℝ, deriv (fun s : ℝ => f0 (s, y)) t = fderiv ℝ f0 (t, y) e1 := fun t => by
          have h1 : HasDerivAt (fun s : ℝ => (s, y)) e1 t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
          exact ((hf0_cd.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t h1).deriv
        have hder2 : deriv (deriv (fun s : ℝ => f0 (s, y))) x =
            iteratedFDeriv ℝ 2 f0 (x, y) ![e1, e1] := by
          rw [show deriv (fun s : ℝ => f0 (s, y)) = fun t => fderiv ℝ f0 (t, y) e1 from funext hder1]
          have h1 : HasDerivAt (fun t : ℝ => (t, y)) e1 x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
          have h2 : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ f0 q) (fderiv ℝ (fderiv ℝ f0) (x, y)) (x, y) :=
            ((hf0_cd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) (x, y)).hasFDerivAt
          have h3 : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ f0 q e1)
              ((ContinuousLinearMap.apply ℝ ℂ e1).comp (fderiv ℝ (fderiv ℝ f0) (x, y))) (x, y) :=
            (ContinuousLinearMap.apply ℝ ℂ e1).hasFDerivAt.comp (x, y) h2
          change deriv ((fun q : ℝ × ℝ => fderiv ℝ f0 q e1) ∘ fun t : ℝ => (t, y)) x = _
          rw [(h3.comp_hasDerivAt x h1).deriv]
          change fderiv ℝ (fderiv ℝ f0) (x, y) e1 e1 = _
          rw [iteratedFDeriv_two_apply]; rfl
        rw [hder2]
        calc ‖iteratedFDeriv ℝ 2 f0 (x, y) ![e1, e1]‖
            ≤ ‖iteratedFDeriv ℝ 2 f0 (x, y)‖ * ∏ i : Fin 2, ‖(![e1, e1] : Fin 2 → ℝ × ℝ) i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 2 f0 (x, y)‖ := by simp [Fin.prod_univ_two, he1_norm]
          _ ≤ max 0 (max B0 B2_bd) := (hB2_bd (x, y) ⟨abs_le.mp hx, hy1, hy2⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have hev : (fun t : ℝ => RealPropLift.iwasawaPullbackG P_m (t, y, 0)) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.mp hx)] with t ht
          simp only [RealPropLift.iwasawaPullbackG, lt_of_lt_of_le hc_b hy1, ↓reduceDIte]
          apply hPm_supp; rw [RealPropLift.gToH_iwasawaRaw]; intro hm; exact not_le.mpr ht hm.1
        have hev1 : deriv (fun t : ℝ => RealPropLift.iwasawaPullbackG P_m (t, y, 0)) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [hev.eventually_nhds] with t ht
          have ht' : (fun s : ℝ => RealPropLift.iwasawaPullbackG P_m (s, y, 0)) =ᶠ[nhds t] fun _ => 0 := ht
          rw [ht'.deriv_eq, deriv_const]
        rw [hev1.deriv_eq, deriv_const, norm_zero]; exact le_max_left _ _
  obtain ⟨Mp, hMp_nn, hMp⟩ := hPp_C2
  obtain ⟨Mm, hMm_nn, hMm⟩ := hPm_C2
  let M_b : ℝ := max 1 (max (16 * Mp) (16 * R_b * Mm))
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R_b, c_b, C_b, M_b, P_p, P_m, hR_b, hc_b, hcb_lt, hMb_pos, hPp_cd, hPm_cd, hPp_K, hPm_K,
    hPp_supp, hPm_supp, ?_, ?_, ?_⟩
  · -- Part 1: Exact Poincaré sum identity `P(β_+ j) + P(β_- j) = shellV (j + 1) - (1 / 2) * shellV j`!
    intro j g q hq βp βm
    have hq_ge1 : 1 ≤ q := one_le_pow₀ (by norm_num)
    let u_m : GroupG → ℂ := RealPropLift.derivRightL .EMinus Ψm
    have hPm_um : ∀ h : GroupG, P_m h = u_m (RealPropLift.weylG * h) := fun h => by
      rw [hPm_eq h]; exact (RealPropLift.derivRightL_EMinus_weylG Ψm h).symm
    have hβm_sum : (∑' γ : LatticeGamma, βm (gammaToG γ * g)) =
        ((q⁻¹ : ℝ) : ℂ) * ∑' γ : LatticeGamma, u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g)) := by
      dsimp only [βm]
      rw [tsum_mul_left]; congr 1
      let e : LatticeGamma ≃ LatticeGamma := Equiv.mulLeft RealPropLift.weylGamma
      rw [← e.tsum_eq (fun γ => u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g)))]
      congr 1; funext γ
      rw [hPm_um, ← mul_assoc, weylG_mul_slA q hq, mul_assoc]
      change u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (RealPropLift.weylG * (gammaToG γ * g))) =
        u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG (RealPropLift.weylGamma * γ) * g))
      rw [map_mul, mul_assoc]; rfl
    have hβp_fin : (Function.support fun γ : LatticeGamma => P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g))).Finite := by
      have h1 := finite_overlap_box_point q (2 * q) (16 * q) hq (by positivity) (RealPropLift.gToH g)
      refine h1.subset fun γ hγ => ?_
      simp only [Function.mem_support, ne_eq] at hγ
      simp only [Set.mem_setOf_eq]
      by_contra hnot
      apply hγ; apply hPp_supp
      rw [gToH_toG_mul, RealPropLift.gToH_gamma_mul, slA_smul_H]
      intro ⟨hre, him1, him2⟩
      apply hnot
      have habs : |(RealPropLift.pslSmul γ (RealPropLift.gToH g)).re| ≤ q := by
        change |q⁻¹ * (RealPropLift.pslSmul γ (RealPropLift.gToH g)).re| ≤ 1 at hre
        rw [abs_mul, abs_of_pos (inv_pos.mpr hq), inv_mul_le_iff₀ hq, mul_one] at hre; exact hre
      have hi1 : 2 * q ≤ (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im := by
        change 2 ≤ q⁻¹ * (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im at him1
        rw [le_inv_mul_iff₀ hq] at him1; linarith
      have hi2 : (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im ≤ 16 * q := by
        change q⁻¹ * (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im ≤ 16 at him2
        rw [inv_mul_le_iff₀ hq] at him2; linarith
      exact ⟨habs, hi1, hi2⟩
    have hβm_fin : (Function.support fun γ : LatticeGamma => u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g))).Finite := by
      have h1 := finite_overlap_box_point (R_b / q) (c_b / q) (C_b / q) (div_pos hR_b hq) (div_pos hc_b hq)
        (RealPropLift.gToH g)
      let e : LatticeGamma ≃ LatticeGamma := Equiv.mulLeft RealPropLift.weylGamma
      have h2 : (Function.support fun γ : LatticeGamma => P_m (toG (slA q hq) * (gammaToG γ * g))).Finite := by
        refine h1.subset fun γ hγ => ?_
        simp only [Function.mem_support, ne_eq] at hγ
        simp only [Set.mem_setOf_eq]
        by_contra hnot
        apply hγ; apply hPm_supp
        rw [gToH_toG_mul, RealPropLift.gToH_gamma_mul, slA_smul_H]
        intro ⟨hre, him1, him2⟩; apply hnot
        have habs : |(RealPropLift.pslSmul γ (RealPropLift.gToH g)).re| ≤ R_b / q := by
          change |q * (RealPropLift.pslSmul γ (RealPropLift.gToH g)).re| ≤ R_b at hre
          rw [abs_mul, abs_of_pos hq] at hre; exact (le_div_iff₀' hq).mpr hre
        have hi1 : c_b / q ≤ (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im := by
          change c_b ≤ q * (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im at him1
          exact (div_le_iff₀' hq).mpr him1
        have hi2 : (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im ≤ C_b / q := by
          change q * (RealPropLift.pslSmul γ (RealPropLift.gToH g)).im ≤ C_b at him2
          exact (le_div_iff₀' hq).mpr him2
        exact ⟨habs, hi1, hi2⟩
      have heq_set : (Function.support fun γ : LatticeGamma => u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g))) =
          e '' (Function.support fun γ : LatticeGamma => P_m (toG (slA q hq) * (gammaToG γ * g))) := by
        ext γ; simp only [Function.mem_support, Set.mem_image]
        constructor
        · intro hne
          refine ⟨RealPropLift.weylGamma⁻¹ * γ, ?_, by change RealPropLift.weylGamma * (RealPropLift.weylGamma⁻¹ * γ) = γ; simp⟩
          rw [hPm_um, ← mul_assoc, weylG_mul_slA q hq, mul_assoc]
          have : RealPropLift.weylG * (gammaToG (RealPropLift.weylGamma⁻¹ * γ) * g) = gammaToG γ * g := by
            change gammaToG RealPropLift.weylGamma * (gammaToG (RealPropLift.weylGamma⁻¹ * γ) * g) = gammaToG γ * g
            rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
          rwa [this]
        · rintro ⟨γ', hne, rfl⟩
          rw [hPm_um, ← mul_assoc, weylG_mul_slA q hq, mul_assoc] at hne
          have : RealPropLift.weylG * (gammaToG γ' * g) = gammaToG (RealPropLift.weylGamma * γ') * g := by
            change gammaToG RealPropLift.weylGamma * _ = _; rw [← mul_assoc, ← map_mul]
          change u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG (RealPropLift.weylGamma * γ') * g)) ≠ 0
          rwa [← this]
      rw [heq_set]; exact h2.image e
    rw [hβm_sum]
    dsimp only [βp]
    rw [tsum_mul_left, ← mul_add, ← (summable_of_fin_supp hβp_fin).tsum_add (summable_of_fin_supp hβm_fin)]
    have hsum_f : (fun γ : LatticeGamma =>
        P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g)) +
        u_m (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g))) =
        fun γ => dyadicFBaseG (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g)) := funext fun γ => (hf_eq _).symm
    rw [hsum_f]
    set z : ℍ := RealPropLift.gToH g
    have hg_eval : ∀ γ : LatticeGamma,
        dyadicFBaseG (toG (slA q⁻¹ (inv_pos.mpr hq)) * (gammaToG γ * g)) =
        ((RealPropLift.dyadicFBase ((RealPropLift.pslSmul γ z).re / q) ((RealPropLift.pslSmul γ z).im / q) : ℝ) : ℂ) := by
      intro γ
      unfold dyadicFBaseG
      rw [gToH_toG_mul, RealPropLift.gToH_gamma_mul, slA_smul_H]
      simp [div_eq_inv_mul]; rfl
    simp_rw [hg_eval]
    have hfin_f : (Function.support fun γ : LatticeGamma =>
        RealPropLift.dyadicFBase ((RealPropLift.pslSmul γ z).re / q) ((RealPropLift.pslSmul γ z).im / q)).Finite := by
      have h1 := finite_overlap_box_point q (2 * q) (16 * q) hq (by positivity) z
      refine h1.subset fun γ hγ => ?_
      simp only [Function.mem_support, ne_eq] at hγ
      simp only [Set.mem_setOf_eq]
      by_contra hnot; apply hγ; apply RealPropLift.dyadicFBase_supp
      simp only [abs_le, not_and_or, not_le] at hnot
      rcases hnot with (h | h) | (h | h)
      · exact Or.inl (by rw [div_le_iff₀ hq]; linarith)
      · exact Or.inr (Or.inl (by rw [le_div_iff₀ hq]; linarith))
      · exact Or.inr (Or.inr (Or.inl (by rw [div_le_iff₀ hq]; linarith)))
      · exact Or.inr (Or.inr (Or.inr (by rw [le_div_iff₀ hq]; linarith)))
    have hcoe_tsum : (∑' γ : LatticeGamma,
        ((RealPropLift.dyadicFBase ((RealPropLift.pslSmul γ z).re / q) ((RealPropLift.pslSmul γ z).im / q) : ℝ) : ℂ)) =
        (((∑' γ : LatticeGamma, RealPropLift.dyadicFBase ((RealPropLift.pslSmul γ z).re / q) ((RealPropLift.pslSmul γ z).im / q)) : ℝ) : ℂ) := by
      rw [tsum_eq_sum (s := hfin_f.toFinset) (fun γ hγ => by
          have : RealPropLift.dyadicFBase ((RealPropLift.pslSmul γ z).re / q) ((RealPropLift.pslSmul γ z).im / q) = 0 := by
            by_contra hne; exact hγ (hfin_f.mem_toFinset.mpr hne)
          simp [this]),
        tsum_eq_sum (s := hfin_f.toFinset) (fun γ hγ => by
          by_contra hne; exact hγ (hfin_f.mem_toFinset.mpr hne)),
        Complex.ofReal_sum]
    rw [hcoe_tsum, ← Complex.ofReal_mul]
    congr 1
    -- Split `LatticeGamma` via `Γ_∞ × GammaInfCoset ≃ LatticeGamma` using a section `sec : GammaInfCoset → LatticeGamma`!
    classical
    let sec : RealPropLift.GammaInfCoset → LatticeGamma := fun c => Quot.out c
    have hsec_mk : ∀ c : RealPropLift.GammaInfCoset, RealPropLift.toGammaInfCoset (sec c) = c := fun c => Quot.out_eq c
    have hex_unique : ∀ γ : LatticeGamma, ∃! n : ℤ, RealPropLift.gammaT n * sec (RealPropLift.toGammaInfCoset γ) = γ := by
      intro γ
      have hrel : Relation.EqvGen RealPropLift.gammaInfRel (sec (RealPropLift.toGammaInfCoset γ)) γ :=
        Quot.eq.mp (hsec_mk (RealPropLift.toGammaInfCoset γ))
      have hex_gen : ∀ a b : LatticeGamma, Relation.EqvGen RealPropLift.gammaInfRel a b →
          ∃ n : ℤ, RealPropLift.gammaT n * a = b := by
        intro a b h
        induction h with
        | rel _ _ hr => exact hr
        | refl _ => exact ⟨0, by simp [RealPropLift.gammaT]⟩
        | symm _ _ _ ih =>
            rcases ih with ⟨n, hn⟩; refine ⟨-n, ?_⟩
            rw [← hn, ← mul_assoc]
            have hT : RealPropLift.gammaT (-n) * RealPropLift.gammaT n = 1 := by
              unfold RealPropLift.gammaT; rw [← QuotientGroup.mk_mul, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
            rw [hT, one_mul]
        | trans _ _ _ _ _ ih1 ih2 =>
            rcases ih1 with ⟨n₁, h1⟩; rcases ih2 with ⟨n₂, h2⟩; refine ⟨n₂ + n₁, ?_⟩
            have hT : RealPropLift.gammaT (n₂ + n₁) = RealPropLift.gammaT n₂ * RealPropLift.gammaT n₁ := by
              unfold RealPropLift.gammaT; rw [← QuotientGroup.mk_mul, zpow_add]
            rw [hT, mul_assoc, h1, h2]
      have hex : ∃ n : ℤ, RealPropLift.gammaT n * sec (RealPropLift.toGammaInfCoset γ) = γ :=
        hex_gen _ _ hrel
      rcases hex with ⟨n, hn⟩
      refine ⟨n, hn, fun m hm => ?_⟩
      have hEq : RealPropLift.gammaT m = RealPropLift.gammaT n := mul_right_cancel (hm.trans hn.symm)
      have hre := congr_arg (fun γ' : LatticeGamma => (RealPropLift.pslSmul γ' UpperHalfPlane.I).re) hEq
      have hT_re : ∀ k : ℤ, (RealPropLift.pslSmul (RealPropLift.gammaT k) UpperHalfPlane.I).re = (k : ℝ) := fun k => by
        rw [RealPropLift.gammaT, RealPropLift.pslSmul_mk]
        have hcoe : ((ModularGroup.T ^ k • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I + (k : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.coe_T_zpow]
          simp [eq_intCast, Complex.ofReal_intCast]
        rw [← UpperHalfPlane.coe_re, hcoe]; simp
      rw [hT_re m, hT_re n] at hre
      exact_mod_cast hre
    let e_coset : (RealPropLift.GammaInfCoset × ℤ) ≃ LatticeGamma :=
      { toFun := fun p => RealPropLift.gammaT p.2 * sec p.1
        invFun := fun γ => (RealPropLift.toGammaInfCoset γ, (hex_unique γ).choose)
        left_inv := fun ⟨c, n⟩ => by
          have hc : RealPropLift.toGammaInfCoset (RealPropLift.gammaT n * sec c) = c := by
            conv_rhs => rw [← hsec_mk c]
            exact (Quot.sound ⟨n, rfl⟩).symm
          ext
          · exact hc
          · dsimp only
            have huniq := (hex_unique (RealPropLift.gammaT n * sec c)).choose_spec.2 n (by rw [hc])
            exact huniq.symm
        right_inv := fun γ => (hex_unique γ).choose_spec.1 }
    rw [← e_coset.tsum_eq (fun γ => RealPropLift.dyadicFBase ((RealPropLift.pslSmul γ z).re / q) ((RealPropLift.pslSmul γ z).im / q))]
    have hsumm_prod : Summable (fun p : RealPropLift.GammaInfCoset × ℤ =>
        RealPropLift.dyadicFBase ((RealPropLift.pslSmul (e_coset p) z).re / q) ((RealPropLift.pslSmul (e_coset p) z).im / q)) :=
      (summable_of_fin_supp hfin_f).comp_injective e_coset.injective
    rw [hsumm_prod.tsum_prod, ← tsum_mul_left]
    have hinner_c : ∀ c : RealPropLift.GammaInfCoset,
        q⁻¹ * (∑' n : ℤ, RealPropLift.dyadicFBase ((RealPropLift.pslSmul (e_coset (c, n)) z).re / q)
          ((RealPropLift.pslSmul (e_coset (c, n)) z).im / q)) =
        RealPropLift.shellChi1 (RealPropLift.cosetIm c z / (2 : ℝ) ^ (j + 1)) -
          (1 / 2 : ℝ) * RealPropLift.shellChi1 (RealPropLift.cosetIm c z / (2 : ℝ) ^ j) := by
      intro c
      have hre_im : ∀ n : ℤ,
          (RealPropLift.pslSmul (e_coset (c, n)) z).re = (RealPropLift.pslSmul (sec c) z).re + (n : ℝ) ∧
          (RealPropLift.pslSmul (e_coset (c, n)) z).im = RealPropLift.cosetIm c z := by
        intro n
        change (RealPropLift.pslSmul (RealPropLift.gammaT n * sec c) z).re = _ ∧
          (RealPropLift.pslSmul (RealPropLift.gammaT n * sec c) z).im = _
        rw [RealPropLift.pslSmul_mul, RealPropLift.gammaT, RealPropLift.pslSmul_mk]
        have hcoe : ((ModularGroup.T ^ n • RealPropLift.pslSmul (sec c) z : ℍ) : ℂ) =
            (RealPropLift.pslSmul (sec c) z : ℂ) + (n : ℂ) := by
          rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.coe_T_zpow]
          simp [eq_intCast, Complex.ofReal_intCast]
        have him_c : (RealPropLift.pslSmul (sec c) z).im = RealPropLift.cosetIm c z := by
          conv_rhs => rw [← hsec_mk c, RealPropLift.cosetIm_mk]
        exact ⟨by rw [← UpperHalfPlane.coe_re, hcoe]; simp, by rw [← UpperHalfPlane.coe_im, hcoe]; simp [him_c]⟩
      have hrew : (fun n : ℤ => RealPropLift.dyadicFBase ((RealPropLift.pslSmul (e_coset (c, n)) z).re / q)
            ((RealPropLift.pslSmul (e_coset (c, n)) z).im / q)) =
          fun n : ℤ => RealPropLift.dyadicFBase (((RealPropLift.pslSmul (sec c) z).re + (n : ℝ)) / ((2 ^ j : ℕ) : ℝ))
            (RealPropLift.cosetIm c z / ((2 ^ j : ℕ) : ℝ)) := by
        funext n; rw [(hre_im n).1, (hre_im n).2]; dsimp [q]; push_cast; rfl
      rw [hrew]
      have hq_nat : q = ((2 ^ j : ℕ) : ℝ) := by dsimp [q]; push_cast; rfl
      rw [hq_nat]
      exact RealPropLift.dyadic_periodization_scale j (RealPropLift.pslSmul (sec c) z).re (RealPropLift.cosetIm c z)
    simp_rw [hinner_c]
    -- Split `∑' c, (shellChi1 (cosetIm c z / 2^{j+1}) - (1/2) * shellChi1 (cosetIm c z / 2^j))` (both finitely supported!)
    have hfin_V : ∀ m : ℕ, (Function.support fun c : RealPropLift.GammaInfCoset =>
        RealPropLift.shellChi1 (RealPropLift.cosetIm c z / (2 : ℝ) ^ m)).Finite := fun m => by
      have h1 := (RealPropLift.strip_covering_bound 2 8 ((2 : ℝ) ^ m) (by norm_num) (by norm_num) (by positivity)).2.1 z
      refine h1.1.subset fun c hc => ?_
      simp only [Function.mem_support, ne_eq] at hc
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      by_contra hnot; apply hc
      simp only [not_and_or, not_le] at hnot
      rcases hnot with h | h
      · exact RealPropLift.shellChi1_eq_zero_of_le (by rw [div_le_iff₀ (by positivity)]; exact h.le)
      · exact RealPropLift.shellChi1_eq_zero_of_ge (by rw [le_div_iff₀ (by positivity)]; exact h.le)
    rw [(summable_of_fin_supp (hfin_V (j + 1))).tsum_sub
      ((summable_of_fin_supp (hfin_V j)).mul_left (1 / 2 : ℝ)), tsum_mul_left]
    rfl
  · -- Part 2: Fourier modes of `β_+ j` (`q_param = 1, Y = q = 2^j`)!
    intro j h d y q hq βp
    have hq_ge1 : 1 ≤ q := one_le_pow₀ (by norm_num)
    have hβp_pb : ∀ x y' θ : ℝ, RealPropLift.iwasawaPullbackG βp (x, y', θ) =
        ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG P_p (x / q, y' / q, θ) := fun x y' θ => by
      have h1 : RealPropLift.iwasawaPullbackG βp (x, y', θ) =
          ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (fun g => P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * g)) (x, y', θ) := by
        unfold RealPropLift.iwasawaPullbackG βp; split_ifs <;> simp
      rw [h1, iwasawaPullbackG_left_slA P_p hPp_K q⁻¹ (inv_pos.mpr hq), inv_mul_eq_div, inv_mul_eq_div]
    have hθ_int : ∀ (k : ℤ), (∫ θ in (0 : ℝ)..Real.pi, Complex.exp (-(2 * (k : ℂ) * (θ : ℂ) * Complex.I))) =
        if k = 0 then (Real.pi : ℂ) else 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg hk]
        let c : ℂ := -(2 * (k : ℂ) * Complex.I)
        have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hk)) Complex.I_ne_zero)
        have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ))) (Complex.exp (c * (θ : ℂ))) θ := fun θ _ => by
          have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
          have h2 := ((Complex.hasDerivAt_exp (c * (θ : ℂ))).comp θ h1).const_mul c⁻¹
          have h3 : c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c) = Complex.exp (c * (θ : ℂ)) := by
            rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
          rwa [h3] at h2
        have heq : (fun θ : ℝ => Complex.exp (-(2 * (k : ℂ) * (θ : ℂ) * Complex.I))) =
            fun θ : ℝ => Complex.exp (c * (θ : ℂ)) := funext fun θ => by dsimp [c]; congr 1; ring
        rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
        have hpi : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
          have : c * (Real.pi : ℂ) = ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by dsimp [c]; push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [hpi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
    have hmode_eval : ∀ (h' : ℤ),
        RealUnfoldingBridge.liftFourierMode βp q h' d y =
        if d = 0 then
          ∫ u in (-1 : ℝ)..1, RealPropLift.iwasawaPullbackG P_p (u, y / q, 0) *
            Complex.exp (-(2 * Real.pi * ((q * (h' : ℝ)) : ℂ) * (u : ℂ) * Complex.I))
        else 0 := by
      intro h'
      unfold RealUnfoldingBridge.liftFourierMode
      have hinner : ∀ θ : ℝ,
          (∫ x in (-q)..q, RealPropLift.iwasawaPullbackG βp (x, y, θ) *
            Complex.exp (-(2 * Real.pi * (h' : ℂ) * (x : ℂ) * Complex.I))) =
          ∫ u in (-1 : ℝ)..1, RealPropLift.iwasawaPullbackG P_p (u, y / q, 0) *
            Complex.exp (-(2 * Real.pi * ((q * (h' : ℝ)) : ℂ) * (u : ℂ) * Complex.I)) := by
        intro θ
        have hrew : (fun x : ℝ => RealPropLift.iwasawaPullbackG βp (x, y, θ) *
            Complex.exp (-(2 * Real.pi * (h' : ℂ) * (x : ℂ) * Complex.I))) =
            fun x => ((q⁻¹ : ℝ) : ℂ) * (RealPropLift.iwasawaPullbackG P_p (q⁻¹ * x, y / q, 0) *
              Complex.exp (-(2 * Real.pi * ((q * (h' : ℝ)) : ℂ) * ((q⁻¹ * x : ℝ) : ℂ) * Complex.I))) := by
          funext x
          rw [hβp_pb x y θ, hPp_K (x / q) (y / q) θ 0, div_eq_inv_mul, mul_assoc]
          congr 2; congr 1; push_cast; field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne']
        rw [hrew, intervalIntegral.integral_const_mul]
        have hc := intervalIntegral.integral_comp_mul_left
          (f := fun u : ℝ => RealPropLift.iwasawaPullbackG P_p (u, y / q, 0) *
            Complex.exp (-(2 * Real.pi * ((q * (h' : ℝ)) : ℂ) * (u : ℂ) * Complex.I)))
          (a := -q) (b := q) (inv_ne_zero hq.ne')
        simp only [Complex.real_smul, inv_inv, mul_neg, inv_mul_cancel₀ hq.ne'] at hc
        rw [hc, ← mul_assoc]
        have hcan : ((q⁻¹ : ℝ) : ℂ) * (q : ℂ) = 1 := by
          rw [Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hq.ne')]
        rw [hcan, one_mul]
      simp_rw [hinner, intervalIntegral.integral_const_mul, hθ_int d]
      split_ifs with hd0
      · have hpi : ((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
          push_cast; field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
        rw [mul_comm _ (Real.pi : ℂ), ← mul_assoc, hpi, one_mul]
      · simp
    refine ⟨fun hy1 _ => ?_, fun hy1 hy2 => ?_⟩
    · rw [hmode_eval 0]
      split_ifs
      · simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
        exact hPp_zero_x (y / q) (div_pos (by linarith) hq)
      · rfl
    · rw [hmode_eval h]
      split_ifs with hd0
      · subst hd0
        have hyq1 : 2 ≤ y / q := (le_div_iff₀ hq).mpr hy1
        have hyq2 : y / q ≤ 16 := (div_le_iff₀ hq).mpr hy2
        have hcd_x : ContDiff ℝ ∞ (fun u : ℝ => RealPropLift.iwasawaPullbackG P_p (u, y / q, 0)) :=
          hPp_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
        have hsupp_x : ∀ u : ℝ, u ≤ -1 ∨ 1 ≤ u → RealPropLift.iwasawaPullbackG P_p (u, y / q, 0) = 0 :=
          hzero_of_out _ 1 zero_lt_one hcd_x.continuous fun u hu => by
            simp only [RealPropLift.iwasawaPullbackG, show 0 < y / q by linarith, ↓reduceDIte]
            apply hPp_supp; rw [RealPropLift.gToH_iwasawaRaw]
            intro ⟨h1, _, _⟩; change |u| ≤ 1 at h1; linarith
        have hibp := fourier_x_real_ibp_bound (fun u : ℝ => RealPropLift.iwasawaPullbackG P_p (u, y / q, 0))
          1 Mp Mp zero_lt_one hMp_nn hMp_nn hcd_x hsupp_x (hMp (y / q) hyq1 hyq2).1 (hMp (y / q) hyq1 hyq2).2 (q * (h : ℝ))
        have hle_freq : (1 + |q * (h : ℝ)|) ^ (-2 : ℤ) ≤ (1 + |(h : ℝ)|) ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_two, zpow_neg, zpow_two, abs_mul, abs_of_pos hq]
          have h1 : |(h : ℝ)| ≤ q * |(h : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hq_ge1
          exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg (h : ℝ)])
        have h16 : 8 * 1 * (Mp + Mp) ≤ M_b := by
          have : 16 * Mp ≤ M_b := (le_max_left _ _).trans (le_max_right _ _)
          linarith
        simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
        have hibp' : ‖∫ u in (-1 : ℝ)..1, RealPropLift.iwasawaPullbackG P_p (u, y / q, 0) *
            Complex.exp (-(2 * Real.pi * ((q * (h : ℝ)) : ℂ) * (u : ℂ) * Complex.I))‖ ≤
            8 * 1 * (1 + |q * (h : ℝ)|) ^ (-2 : ℤ) * (Mp + Mp) := by
          convert hibp using 2; congr 1; funext u; push_cast; rfl
        calc ‖∫ u in (-1 : ℝ)..1, RealPropLift.iwasawaPullbackG P_p (u, y / q, 0) *
              Complex.exp (-(2 * Real.pi * ((q * (h : ℝ)) : ℂ) * (u : ℂ) * Complex.I))‖
            ≤ 8 * 1 * (1 + |q * (h : ℝ)|) ^ (-2 : ℤ) * (Mp + Mp) := hibp'
          _ = (8 * 1 * (Mp + Mp)) * (1 + |q * (h : ℝ)|) ^ (-2 : ℤ) := by ring
          _ ≤ M_b * (1 + |(h : ℝ)|) ^ (-2 : ℤ) :=
              mul_le_mul h16 hle_freq (by positivity) hMb_pos.le
      · rw [norm_zero]; positivity
  · -- Part 3: Fourier modes of `β_- j` (`q_param = q = 2^j, Y = q⁻¹ = 2^{-j}`)!
    intro j h d y q hq βm
    have hq_ge1 : 1 ≤ q := one_le_pow₀ (by norm_num)
    have hβm_pb : ∀ x y' θ : ℝ, RealPropLift.iwasawaPullbackG βm (x, y', θ) =
        ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG P_m (q * x, q * y', θ) := fun x y' θ => by
      have h1 : RealPropLift.iwasawaPullbackG βm (x, y', θ) =
          ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (fun g => P_m (toG (slA q hq) * g)) (x, y', θ) := by
        unfold RealPropLift.iwasawaPullbackG βm; split_ifs <;> simp
      rw [h1, iwasawaPullbackG_left_slA P_m hPm_K q hq]
    have hθ_int : ∀ (k : ℤ), (∫ θ in (0 : ℝ)..Real.pi, Complex.exp (-(2 * (k : ℂ) * (θ : ℂ) * Complex.I))) =
        if k = 0 then (Real.pi : ℂ) else 0 := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg hk]
        let c : ℂ := -(2 * (k : ℂ) * Complex.I)
        have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hk)) Complex.I_ne_zero)
        have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ))) (Complex.exp (c * (θ : ℂ))) θ := fun θ _ => by
          have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
          have h2 := ((Complex.hasDerivAt_exp (c * (θ : ℂ))).comp θ h1).const_mul c⁻¹
          have h3 : c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c) = Complex.exp (c * (θ : ℂ)) := by
            rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
          rwa [h3] at h2
        have heq : (fun θ : ℝ => Complex.exp (-(2 * (k : ℂ) * (θ : ℂ) * Complex.I))) =
            fun θ : ℝ => Complex.exp (c * (θ : ℂ)) := funext fun θ => by dsimp [c]; congr 1; ring
        rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
        have hpi : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
          have : c * (Real.pi : ℂ) = ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by dsimp [c]; push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [hpi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
    have hmode_eval : ∀ (h' : ℤ),
        RealUnfoldingBridge.liftFourierMode βm (R_b / q) h' d y =
        if d = 0 then
          ((q ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ u in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
            Complex.exp (-(2 * Real.pi * (((h' : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I))
        else 0 := by
      intro h'
      unfold RealUnfoldingBridge.liftFourierMode
      have hinner : ∀ θ : ℝ,
          (∫ x in (-(R_b / q))..(R_b / q), RealPropLift.iwasawaPullbackG βm (x, y, θ) *
            Complex.exp (-(2 * Real.pi * (h' : ℂ) * (x : ℂ) * Complex.I))) =
          ((q ^ (-2 : ℤ) : ℝ) : ℂ) * ∫ u in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
            Complex.exp (-(2 * Real.pi * (((h' : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I)) := by
        intro θ
        have hrew : (fun x : ℝ => RealPropLift.iwasawaPullbackG βm (x, y, θ) *
            Complex.exp (-(2 * Real.pi * (h' : ℂ) * (x : ℂ) * Complex.I))) =
            fun x => ((q⁻¹ : ℝ) : ℂ) * (RealPropLift.iwasawaPullbackG P_m (q * x, q * y, 0) *
              Complex.exp (-(2 * Real.pi * (((h' : ℝ) / q) : ℂ) * ((q * x : ℝ) : ℂ) * Complex.I))) := by
          funext x
          rw [hβm_pb x y θ, hPm_K (q * x) (q * y) θ 0, mul_assoc]
          congr 2; congr 1; push_cast; field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne']
        rw [hrew, intervalIntegral.integral_const_mul]
        have hc := intervalIntegral.integral_comp_mul_left
          (f := fun u : ℝ => RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
            Complex.exp (-(2 * Real.pi * (((h' : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I)))
          (a := -(R_b / q)) (b := R_b / q) hq.ne'
        simp only [Complex.real_smul, mul_neg, mul_div_cancel₀ _ hq.ne'] at hc
        rw [hc, ← mul_assoc]
        congr 1; push_cast; rw [zpow_neg, zpow_two, mul_inv]
      simp_rw [hinner, intervalIntegral.integral_const_mul, hθ_int d]
      split_ifs with hd0
      · have hpi : ((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
          push_cast; field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
        calc ((1 / Real.pi : ℝ) : ℂ) * (((q ^ (-2 : ℤ) : ℝ) : ℂ) *
                (∫ u in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
                  Complex.exp (-(2 * Real.pi * (((h' : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I))) * (Real.pi : ℂ))
            = (((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ)) * (((q ^ (-2 : ℤ) : ℝ) : ℂ) *
                ∫ u in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
                  Complex.exp (-(2 * Real.pi * (((h' : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I))) := by ring
          _ = _ := by rw [hpi, one_mul]
      · simp
    refine ⟨fun hy1 _ => ?_, fun hy1 hy2 => ?_⟩
    · rw [hmode_eval 0]
      split_ifs
      · simp only [Int.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
        have hqy_pos : 0 < q * y := mul_pos hq (lt_of_lt_of_le (mul_pos hc_b (inv_pos.mpr hq)) hy1)
        rw [hPm_zero_x (q * y) hqy_pos, mul_zero]
      · rfl
    · rw [hmode_eval h]
      split_ifs with hd0
      · subst hd0
        have hyq1 : c_b ≤ q * y := by
          have := mul_le_mul_of_nonneg_left hy1 hq.le
          rwa [mul_comm q _, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one] at this
        have hyq2 : q * y ≤ C_b := by
          have := mul_le_mul_of_nonneg_left hy2 hq.le
          rw [mul_comm C_b q⁻¹, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at this
          exact this
        have hcd_x : ContDiff ℝ ∞ (fun u : ℝ => RealPropLift.iwasawaPullbackG P_m (u, q * y, 0)) :=
          hPm_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
        have hsupp_x : ∀ u : ℝ, u ≤ -R_b ∨ R_b ≤ u → RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) = 0 :=
          hzero_of_out _ R_b hR_b hcd_x.continuous fun u hu => by
            simp only [RealPropLift.iwasawaPullbackG, lt_of_lt_of_le hc_b hyq1, ↓reduceDIte]
            apply hPm_supp; rw [RealPropLift.gToH_iwasawaRaw]
            intro ⟨h1, _, _⟩; change |u| ≤ R_b at h1; linarith
        have hibp := fourier_x_real_ibp_bound (fun u : ℝ => RealPropLift.iwasawaPullbackG P_m (u, q * y, 0))
          R_b Mm Mm hR_b hMm_nn hMm_nn hcd_x hsupp_x (hMm (q * y) hyq1 hyq2).1 (hMm (q * y) hyq1 hyq2).2 ((h : ℝ) / q)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hscale_eq : q ^ (-2 : ℤ) * (1 + |(h : ℝ) / q|) ^ (-2 : ℤ) = (q + |(h : ℝ)|) ^ (-2 : ℤ) := by
          rw [abs_div, abs_of_pos hq, zpow_neg, zpow_two, zpow_neg, zpow_two, zpow_neg, zpow_two, ← mul_inv]
          congr 1; field_simp [hq.ne']
        have h16 : 8 * R_b * (Mm + Mm) ≤ M_b := by
          have : 16 * R_b * Mm ≤ M_b := (le_max_right _ _).trans (le_max_right _ _)
          linarith
        have hibp' : ‖∫ u in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
            Complex.exp (-(2 * Real.pi * (((h : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I))‖ ≤
            8 * R_b * (1 + |(h : ℝ) / q|) ^ (-2 : ℤ) * (Mm + Mm) := by
          convert hibp using 2; congr 1; funext u; push_cast; rfl
        simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
        calc q ^ (-2 : ℤ) * ‖∫ u in (-R_b)..R_b, RealPropLift.iwasawaPullbackG P_m (u, q * y, 0) *
              Complex.exp (-(2 * Real.pi * (((h : ℝ) / q) : ℂ) * (u : ℂ) * Complex.I))‖
            ≤ q ^ (-2 : ℤ) * (8 * R_b * (1 + |(h : ℝ) / q|) ^ (-2 : ℤ) * (Mm + Mm)) :=
              mul_le_mul_of_nonneg_left hibp' (by positivity)
          _ = (8 * R_b * (Mm + Mm)) * (q ^ (-2 : ℤ) * (1 + |(h : ℝ) / q|) ^ (-2 : ℤ)) := by ring
          _ = (8 * R_b * (Mm + Mm)) * (q + |(h : ℝ)|) ^ (-2 : ℤ) := by rw [hscale_eq]
          _ ≤ M_b * (q + |(h : ℝ)|) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
      · rw [norm_zero]; positivity

/-! ### 4. Shared Observable Utilities (`mF`, `mulOp` linearity, `L²` norm = 1, `anchor` weight-0 orthogonality) -/

/-- Exact `paperInner (mulOp F (h₁.toLp ψ₁)) (h₂.toLp ψ₂)` as an integral. -/
private lemma paperInner_mulOp_eq {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    {ψ₁ ψ₂ : PhaseSpaceX → ℂ} (h₁ : MemLp ψ₁ 2 liouvilleMeasure) (h₂ : MemLp ψ₂ 2 liouvilleMeasure) :
    paperInner (mulOp F (h₁.toLp ψ₁)) (h₂.toLp ψ₂) =
      ∫ x, F.toFun x * ψ₁ x * star (ψ₂ x) ∂liouvilleMeasure := by
  unfold mulOp
  exact RealOperators.paperInner_mulOpBounded_toLp F.toFun F.continuous_toFun.aestronglyMeasurable
    _ (le_max_left _ _) (fun x => le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _))
    ψ₁ ψ₂ h₁ h₂

/-- `∫ x, ψ x * star (ψ x) ∂liouvilleMeasure = 1` for unit-norm `ψ ∈ L²(X)`. -/
private lemma integral_mul_star_eq_one {ψ : PhaseSpaceX → ℂ} (hψ : MemLp ψ 2 liouvilleMeasure)
    (hnorm : ‖hψ.toLp ψ‖ = 1) :
    ∫ x, ψ x * star (ψ x) ∂liouvilleMeasure = 1 := by
  have h1 : inner ℂ (hψ.toLp ψ) (hψ.toLp ψ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  rw [L2.inner_def] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [hψ.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- Right-`K` weight-`0` observables are orthogonal between distinct weights `k₁ ≠ k₂`. -/
private lemma paperInner_mulOp_weight_zero_eq_zero {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀)
    (hF0 : HasWeight 0 F.toFun) {ψ₁ ψ₂ : PhaseSpaceX → ℂ} {k₁ k₂ : ℤ}
    (h₁ : MemLp ψ₁ 2 liouvilleMeasure) (h₂ : MemLp ψ₂ 2 liouvilleMeasure)
    (hw₁ : HasWeight k₁ ψ₁) (hw₂ : HasWeight k₂ ψ₂) (hne : k₁ ≠ k₂) :
    paperInner (mulOp F (h₁.toLp ψ₁)) (h₂.toLp ψ₂) = 0 := by
  unfold mulOp
  exact RealOperators.paperInner_mulOpBounded_eq_zero_of_weight F.toFun F.continuous_toFun.aestronglyMeasurable
    _ (le_max_left _ _) (fun x => le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _))
    hF0 ψ₁ ψ₂ h₁ h₂ hw₁ hw₂ (by omega)

/-- For a real-valued `h : PhaseSpaceX → ℝ` bounded on `X`, `∫ x, (h x : ℂ) * (ψ x * star (ψ x))` is real. -/
private lemma integral_real_mul_star_im_zero (h : PhaseSpaceX → ℝ) (hcont : Continuous h)
    {B : ℝ} (hbdd : ∀ x, |h x| ≤ B) {ψ : PhaseSpaceX → ℂ} (hψ : MemLp ψ 2 liouvilleMeasure) :
    (∫ x, ((h x : ℝ) : ℂ) * (ψ x * star (ψ x)) ∂liouvilleMeasure).im = 0 := by
  have hint : Integrable (fun x => ((h x : ℝ) : ℂ) * (ψ x * star (ψ x))) liouvilleMeasure := by
    have hψ2 : Integrable (fun x => ψ x * star (ψ x)) liouvilleMeasure := hψ.integrable_mul hψ.star
    refine (hψ2.norm.const_mul (max 0 B)).mono'
      ((Complex.continuous_ofReal.comp hcont).aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hbdd x).trans (le_max_right _ _)) (norm_nonneg _)
  change Complex.imCLM (∫ x, ((h x : ℝ) : ℂ) * (ψ x * star (ψ x)) ∂liouvilleMeasure) = 0
  rw [← Complex.imCLM.integral_comp_comm hint]
  have h0 : ∀ x : PhaseSpaceX, Complex.imCLM (((h x : ℝ) : ℂ) * (ψ x * star (ψ x))) = 0 := fun x => by
    change (((h x : ℝ) : ℂ) * (ψ x * star (ψ x))).im = 0
    have hre : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hre, ← Complex.ofReal_mul, Complex.ofReal_im]
  simp_rw [h0]; simp

/-- Clean bound `0 ≤ shellV j x ≤ 1` for all `j : ℕ` and `x : PhaseSpaceX`. -/
private lemma shellV_nonneg_le_one (j : ℕ) (x : PhaseSpaceX) :
    0 ≤ RealPropLift.shellV j x ∧ RealPropLift.shellV j x ≤ 1 := by
  obtain ⟨g, rfl⟩ := Quot.exists_rep x
  obtain ⟨A, hA⟩ := ModularGroup.exists_smul_mem_fd (RealPropLift.gToH g)
  set z : ℍ := A • RealPropLift.gToH g
  let γ : LatticeGamma := QuotientGroup.mk A
  have hgz : RealPropLift.pslSmul γ (RealPropLift.gToH g) = z := RealPropLift.pslSmul_mk A _
  have h1 : RealPropLift.shellV j (projX g) = RealPropLift.shellV j (projX (iwasawaRaw z 0)) := by
    change (∑' c : RealPropLift.GammaInfCoset, RealPropLift.shellChi1 (RealPropLift.cosetIm c (RealPropLift.gToH g) / (2 : ℝ) ^ j)) =
      ∑' c : RealPropLift.GammaInfCoset, RealPropLift.shellChi1 (RealPropLift.cosetIm c (RealPropLift.gToH (iwasawaRaw z 0)) / (2 : ℝ) ^ j)
    rw [RealPropLift.gToH_iwasawaRaw, ← hgz]
    let e := RealPropLift.cosetRightMulEquiv γ
    rw [← e.tsum_eq]
    congr 1; funext c
    change RealPropLift.shellChi1 (RealPropLift.cosetIm (RealPropLift.cosetRightMul c γ) (RealPropLift.gToH g) / (2 : ℝ) ^ j) = _
    rw [RealPropLift.cosetIm_rightMul]
  change 0 ≤ RealPropLift.shellV j (projX g) ∧ RealPropLift.shellV j (projX g) ≤ 1
  rw [h1, RealPropLift.shellV_eq_on_fd j hA 0]
  exact ⟨RealPropLift.shellChi1_nonneg (div_nonneg z.im_pos.le (by positivity)),
    RealPropLift.shellChi1_le_one _⟩

/-- Every `SmoothCompactObs K₁` embeds cleanly into `SmoothCompactObs (K₁ ∪ K₂)` with identical `normC`. -/
private noncomputable def weakenObs {K₁ K₂ : Set PhaseSpaceX} (F : SmoothCompactObs K₁) :
    SmoothCompactObs (K₁ ∪ K₂) where
  toFun := F.toFun
  smooth := F.smooth
  continuous_toFun := F.continuous_toFun
  support_subset := F.support_subset.trans Set.subset_union_left
  derivs_bdd := F.derivs_bdd

private lemma normC_weakenObs {K₁ K₂ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₁) :
    normC (K₁ ∪ K₂) r (weakenObs (K₂ := K₂) F) = normC K₁ r F := rfl

private noncomputable def weakenObsRight {K₁ K₂ : Set PhaseSpaceX} (F : SmoothCompactObs K₂) :
    SmoothCompactObs (K₁ ∪ K₂) where
  toFun := F.toFun
  smooth := F.smooth
  continuous_toFun := F.continuous_toFun
  support_subset := F.support_subset.trans Set.subset_union_right
  derivs_bdd := F.derivs_bdd

private lemma normC_weakenObsRight {K₁ K₂ : Set PhaseSpaceX} (r : ℕ) (F : SmoothCompactObs K₂) :
    normC (K₁ ∪ K₂) r (weakenObsRight (K₁ := K₁) F) = normC K₂ r F := rfl

/-- Zero-mean projection `F₀ := F - mF(F) * F_norm` supported on `K₁ ∪ K_shell`. -/
private noncomputable def anchorNormObs : SmoothCompactObs RealUnfoldingBridge.K_shell :=
  RealSpectralBridge.smulObs (((mF RealUnfoldingBridge.anchor_v0_obs).re⁻¹ : ℝ) : ℂ)
    RealUnfoldingBridge.anchor_v0_obs

private lemma mF_anchorNormObs : mF anchorNormObs = 1 := by
  unfold anchorNormObs mF RealSpectralBridge.smulObs
  dsimp only
  rw [integral_const_mul]
  have him : (mF RealUnfoldingBridge.anchor_v0_obs).im = 0 := RealUnfoldingBridge.anchor_v0_mF_im_zero
  have hpos : 0 < (mF RealUnfoldingBridge.anchor_v0_obs).re := RealUnfoldingBridge.anchor_v0_mF_pos
  have heq : (∫ x, RealUnfoldingBridge.anchor_v0_obs.toFun x ∂liouvilleMeasure) =
      (((mF RealUnfoldingBridge.anchor_v0_obs).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [mF] using him
  rw [heq, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

private lemma anchorNormObs_hasWeight_zero : HasWeight 0 anchorNormObs.toFun := by
  intro x θ
  change (((mF RealUnfoldingBridge.anchor_v0_obs).re⁻¹ : ℝ) : ℂ) *
      RealUnfoldingBridge.anchor_v0_obs.toFun (rightMulX x (rotKG θ)) =
    Complex.exp (2 * ((0 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
      ((((mF RealUnfoldingBridge.anchor_v0_obs).re⁻¹ : ℝ) : ℂ) * RealUnfoldingBridge.anchor_v0_obs.toFun x)
  rw [RealUnfoldingBridge.anchor_v0_hasWeight_zero x θ]; ring

private lemma mF_addObs {K₀ : Set PhaseSpaceX} (F G : SmoothCompactObs K₀) :
    mF (RealSpectralBridge.addObs F G) = mF F + mF G := by
  unfold mF RealSpectralBridge.addObs; dsimp only
  exact integral_add (RealPhaseSpace.smoothObs_integrable F) (RealPhaseSpace.smoothObs_integrable G)

private lemma mF_smulObs {K₀ : Set PhaseSpaceX} (c : ℂ) (F : SmoothCompactObs K₀) :
    mF (RealSpectralBridge.smulObs c F) = c * mF F := by
  unfold mF RealSpectralBridge.smulObs; dsimp only
  exact integral_const_mul c F.toFun

/-- Packaged Lemma 7.2 dyadic step observables `Fp j`, `Fm j` and lifts `βp j`, `βm j`
    for ALL `j : ℕ` simultaneously, with uniform constants `R_b, c_b, C_b, M_b > 0`. -/
private lemma dyadic_step_obs_package :
    ∃ (R_b c_b C_b M_b : ℝ)
      (βp βm : ℕ → GroupG → ℂ)
      (Fp Fm : ℕ → SmoothCompactObs Set.univ),
      0 < R_b ∧ 0 < c_b ∧ c_b < C_b ∧ 0 < M_b ∧
      (∀ j : ℕ, Continuous (RealPropLift.iwasawaPullbackG (βp j))) ∧
      (∀ j : ℕ, Continuous (RealPropLift.iwasawaPullbackG (βm j))) ∧
      (∀ (j : ℕ) (g : GroupG),
        let q : ℝ := (2 : ℝ) ^ j
        ¬(|(RealPropLift.gToH g).re| ≤ q ∧ 2 * q ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ 16 * q) →
        βp j g = 0) ∧
      (∀ (j : ℕ) (g : GroupG),
        let q : ℝ := (2 : ℝ) ^ j
        ¬(|(RealPropLift.gToH g).re| ≤ R_b / q ∧ c_b * q⁻¹ ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ C_b * q⁻¹) →
        βm j g = 0) ∧
      (∀ (j : ℕ) (g : GroupG), (∑' γ : LatticeGamma, βp j (gammaToG γ * g)) = (Fp j).toFun (projX g)) ∧
      (∀ (j : ℕ) (g : GroupG), (∑' γ : LatticeGamma, βm j (gammaToG γ * g)) = (Fm j).toFun (projX g)) ∧
      (∀ (j : ℕ) (x : PhaseSpaceX), (Fp j).toFun x + (Fm j).toFun x =
        ((RealPropLift.shellV (j + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV j x : ℝ) : ℂ)) ∧
      (∀ j : ℕ, mF (Fp j) = 0 ∧ mF (Fm j) = 0) ∧
      (∀ (j : ℕ) (h d : ℤ) (y : ℝ),
        let q : ℝ := (2 : ℝ) ^ j
        (2 * q ≤ y → y ≤ 16 * q → RealUnfoldingBridge.liftFourierMode (βp j) q 0 d y = 0) ∧
        (2 * q ≤ y → y ≤ 16 * q →
          ‖RealUnfoldingBridge.liftFourierMode (βp j) q h d y‖ ≤
            M_b * (1 + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ))) ∧
      (∀ (j : ℕ) (h d : ℤ) (y : ℝ),
        let q : ℝ := (2 : ℝ) ^ j
        (c_b * q⁻¹ ≤ y → y ≤ C_b * q⁻¹ → RealUnfoldingBridge.liftFourierMode (βm j) (R_b / q) 0 d y = 0) ∧
        (c_b * q⁻¹ ≤ y → y ≤ C_b * q⁻¹ →
          ‖RealUnfoldingBridge.liftFourierMode (βm j) (R_b / q) h d y‖ ≤
            M_b * (q + |(h : ℝ)|) ^ (-2 : ℤ) * (1 + |(d : ℝ)|) ^ (-2 : ℤ))) := by
  obtain ⟨R_b, c_b, C_b, M_b, P_p, P_m, hR_b, hc_b, hcb_lt, hMb_pos, hPp_cd, hPm_cd, hPp_K, hPm_K,
    hPp_supp, hPm_supp, hsum_id, hmode_p, hmode_m⟩ := dyadic_collapse_package
  let βp : ℕ → GroupG → ℂ := fun j h =>
    let q : ℝ := (2 : ℝ) ^ j
    ((q⁻¹ : ℝ) : ℂ) * P_p (toG (slA q⁻¹ (inv_pos.mpr (by positivity))) * h)
  let βm : ℕ → GroupG → ℂ := fun j h =>
    let q : ℝ := (2 : ℝ) ^ j
    ((q⁻¹ : ℝ) : ℂ) * P_m (toG (slA q (by positivity)) * h)
  have hβp_cd : ∀ j : ℕ, ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG (βp j)) := fun j => by
    set q : ℝ := (2 : ℝ) ^ j
    have hq : 0 < q := by positivity
    have heq : RealPropLift.iwasawaPullbackG (βp j) = fun p : ℝ × ℝ × ℝ =>
        ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG P_p (p.1 / q, p.2.1 / q, p.2.2) := by
      funext ⟨x, y, θ⟩
      have h1 : RealPropLift.iwasawaPullbackG (βp j) (x, y, θ) =
          ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (fun g => P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * g)) (x, y, θ) := by
        unfold RealPropLift.iwasawaPullbackG βp; split_ifs <;> simp [q]
      rw [h1, iwasawaPullbackG_left_slA P_p hPp_K q⁻¹ (inv_pos.mpr hq), inv_mul_eq_div, inv_mul_eq_div]
    rw [heq]; exact contDiff_const.mul (hPp_cd.comp ((contDiff_fst.div_const q).prodMk
      (((contDiff_fst.comp contDiff_snd).div_const q).prodMk (contDiff_snd.comp contDiff_snd))))
  have hβm_cd : ∀ j : ℕ, ContDiff ℝ ∞ (RealPropLift.iwasawaPullbackG (βm j)) := fun j => by
    set q : ℝ := (2 : ℝ) ^ j
    have hq : 0 < q := by positivity
    have heq : RealPropLift.iwasawaPullbackG (βm j) = fun p : ℝ × ℝ × ℝ =>
        ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG P_m (q * p.1, q * p.2.1, p.2.2) := by
      funext ⟨x, y, θ⟩
      have h1 : RealPropLift.iwasawaPullbackG (βm j) (x, y, θ) =
          ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (fun g => P_m (toG (slA q hq) * g)) (x, y, θ) := by
        unfold RealPropLift.iwasawaPullbackG βm; split_ifs <;> simp [q]
      rw [h1, iwasawaPullbackG_left_slA P_m hPm_K q hq]
    rw [heq]; exact contDiff_const.mul (hPm_cd.comp ((contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))))
  have hβp_K : ∀ (j : ℕ) (x y θ₁ θ₂ : ℝ),
      RealPropLift.iwasawaPullbackG (βp j) (x, y, θ₁) = RealPropLift.iwasawaPullbackG (βp j) (x, y, θ₂) := by
    intro j x y θ₁ θ₂; set q : ℝ := (2 : ℝ) ^ j; have hq : 0 < q := by positivity
    have h1 : ∀ θ, RealPropLift.iwasawaPullbackG (βp j) (x, y, θ) =
        ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG P_p (x / q, y / q, θ) := fun θ => by
      have h' : RealPropLift.iwasawaPullbackG (βp j) (x, y, θ) =
          ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (fun g => P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * g)) (x, y, θ) := by
        unfold RealPropLift.iwasawaPullbackG βp; split_ifs <;> simp [q]
      rw [h', iwasawaPullbackG_left_slA P_p hPp_K q⁻¹ (inv_pos.mpr hq), inv_mul_eq_div, inv_mul_eq_div]
    rw [h1 θ₁, h1 θ₂, hPp_K]
  have hβm_K : ∀ (j : ℕ) (x y θ₁ θ₂ : ℝ),
      RealPropLift.iwasawaPullbackG (βm j) (x, y, θ₁) = RealPropLift.iwasawaPullbackG (βm j) (x, y, θ₂) := by
    intro j x y θ₁ θ₂; set q : ℝ := (2 : ℝ) ^ j; have hq : 0 < q := by positivity
    have h1 : ∀ θ, RealPropLift.iwasawaPullbackG (βm j) (x, y, θ) =
        ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG P_m (q * x, q * y, θ) := fun θ => by
      have h' : RealPropLift.iwasawaPullbackG (βm j) (x, y, θ) =
          ((q⁻¹ : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (fun g => P_m (toG (slA q hq) * g)) (x, y, θ) := by
        unfold RealPropLift.iwasawaPullbackG βm; split_ifs <;> simp [q]
      rw [h', iwasawaPullbackG_left_slA P_m hPm_K q hq]
    rw [h1 θ₁, h1 θ₂, hPm_K]
  have hβp_supp : ∀ (j : ℕ) (g : GroupG),
      let q : ℝ := (2 : ℝ) ^ j
      ¬(|(RealPropLift.gToH g).re| ≤ q ∧ 2 * q ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ 16 * q) →
      βp j g = 0 := by
    intro j g q hg; have hq : 0 < q := by positivity
    dsimp only [βp]
    have h0 : P_p (toG (slA q⁻¹ (inv_pos.mpr hq)) * g) = 0 := by
      apply hPp_supp
      rw [gToH_toG_mul, slA_smul_H]; intro ⟨h1, h2, h3⟩; apply hg
      change |q⁻¹ * (RealPropLift.gToH g).re| ≤ 1 at h1
      change 2 ≤ q⁻¹ * (RealPropLift.gToH g).im at h2
      change q⁻¹ * (RealPropLift.gToH g).im ≤ 16 at h3
      rw [abs_mul, abs_of_pos (inv_pos.mpr hq), inv_mul_le_iff₀ hq, mul_one] at h1
      rw [le_inv_mul_iff₀ hq] at h2; rw [inv_mul_le_iff₀ hq] at h3
      exact ⟨h1, by linarith, by linarith⟩
    rw [h0, mul_zero]
  have hβm_supp : ∀ (j : ℕ) (g : GroupG),
      let q : ℝ := (2 : ℝ) ^ j
      ¬(|(RealPropLift.gToH g).re| ≤ R_b / q ∧ c_b * q⁻¹ ≤ (RealPropLift.gToH g).im ∧ (RealPropLift.gToH g).im ≤ C_b * q⁻¹) →
      βm j g = 0 := by
    intro j g q hg; have hq : 0 < q := by positivity
    dsimp only [βm]
    have h0 : P_m (toG (slA q hq) * g) = 0 := by
      apply hPm_supp
      rw [gToH_toG_mul, slA_smul_H]; intro ⟨h1, h2, h3⟩; apply hg
      change |q * (RealPropLift.gToH g).re| ≤ R_b at h1
      change c_b ≤ q * (RealPropLift.gToH g).im at h2
      change q * (RealPropLift.gToH g).im ≤ C_b at h3
      rw [abs_mul, abs_of_pos hq] at h1
      exact ⟨(le_div_iff₀' hq).mpr h1, by rw [mul_inv_le_iff₀' hq]; linarith, by rw [le_mul_inv_iff₀' hq]; linarith⟩
    rw [h0, mul_zero]
  let Fp : ℕ → SmoothCompactObs Set.univ := fun j =>
    let q : ℝ := (2 : ℝ) ^ j
    poincareObsOfBox (βp j) q (2 * q) (16 * q) (by positivity) (by positivity)
      (mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ) < 16) (by positivity))
      (hβp_cd j) (hβp_K j) (hβp_supp j)
  let Fm : ℕ → SmoothCompactObs Set.univ := fun j =>
    let q : ℝ := (2 : ℝ) ^ j
    poincareObsOfBox (βm j) (R_b / q) (c_b * q⁻¹) (C_b * q⁻¹) (div_pos hR_b (by positivity)) (by positivity)
      (mul_lt_mul_of_pos_right hcb_lt (inv_pos.mpr (by positivity))) (hβm_cd j) (hβm_K j) (hβm_supp j)
  refine ⟨R_b, c_b, C_b, M_b, βp, βm, Fp, Fm, hR_b, hc_b, hcb_lt, hMb_pos,
    fun j => (hβp_cd j).continuous, fun j => (hβm_cd j).continuous,
    hβp_supp, hβm_supp, fun _ _ => rfl, fun _ _ => rfl,
    fun j x => Quot.inductionOn x fun g => hsum_id j g, ?_, hmode_p, hmode_m⟩
  intro j
  set q : ℝ := (2 : ℝ) ^ j
  have hq : 0 < q := by positivity
  constructor
  · have hunf := RealPropLift.poincare_unfolding_box (Fp j) (βp j) q (2 * q) (16 * q) hq (by positivity) (by linarith)
      (hβp_cd j).continuous (hβp_supp j) (fun _ => rfl)
    have h0 : ∀ θ : ℝ, ∀ y ∈ Set.uIcc (2 * q) (16 * q),
        (∫ x in (-q)..q, ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (βp j) (x, y, θ)) = 0 := by
      intro θ y hy; rw [Set.uIcc_of_le (by linarith)] at hy
      rw [intervalIntegral.integral_const_mul]
      have hmode0 := (hmode_p j 0 0 y).1 hy.1 hy.2
      unfold RealUnfoldingBridge.liftFourierMode at hmode0
      simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hmode0
      have hconst_θ : ∀ θ' : ℝ, (∫ x in (-q)..q, RealPropLift.iwasawaPullbackG (βp j) (x, y, θ')) =
          ∫ x in (-q)..q, RealPropLift.iwasawaPullbackG (βp j) (x, y, θ) := fun θ' =>
        intervalIntegral.integral_congr fun x _ => hβp_K j x y θ' θ
      rw [intervalIntegral.integral_congr fun θ' _ => hconst_θ θ',
        intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hmode0
      have hpi : ((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
        push_cast; field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
      rw [← mul_assoc, hpi, one_mul] at hmode0
      rw [hmode0, mul_zero]
    have hL0 : (∫ θ in (0 : ℝ)..Real.pi, ∫ y in (2 * q)..(16 * q), ∫ x in (-q)..q,
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (βp j) (x, y, θ)) = 0 := by
      have hθ0 : ∀ θ : ℝ, (∫ y in (2 * q)..(16 * q), ∫ x in (-q)..q,
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (βp j) (x, y, θ)) = 0 := fun θ => by
        rw [intervalIntegral.integral_congr (h0 θ), intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr fun θ _ => hθ0 θ, intervalIntegral.integral_zero]
    rw [hL0] at hunf
    exact (mul_eq_zero.mp hunf.symm).resolve_left (by exact_mod_cast (show Real.pi ^ 2 / 3 ≠ 0 by positivity))
  · have hunf := RealPropLift.poincare_unfolding_box (Fm j) (βm j) (R_b / q) (c_b * q⁻¹) (C_b * q⁻¹) (div_pos hR_b hq)
      (by positivity) (mul_lt_mul_of_pos_right hcb_lt (inv_pos.mpr hq))
      (hβm_cd j).continuous (hβm_supp j) (fun _ => rfl)
    have h0 : ∀ θ : ℝ, ∀ y ∈ Set.uIcc (c_b * q⁻¹) (C_b * q⁻¹),
        (∫ x in (-(R_b / q))..(R_b / q), ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (βm j) (x, y, θ)) = 0 := by
      intro θ y hy; rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_right hcb_lt.le (inv_nonneg.mpr hq.le))] at hy
      rw [intervalIntegral.integral_const_mul]
      have hmode0 := (hmode_m j 0 0 y).1 hy.1 hy.2
      unfold RealUnfoldingBridge.liftFourierMode at hmode0
      simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hmode0
      have hconst_θ : ∀ θ' : ℝ, (∫ x in (-(R_b / q))..(R_b / q), RealPropLift.iwasawaPullbackG (βm j) (x, y, θ')) =
          ∫ x in (-(R_b / q))..(R_b / q), RealPropLift.iwasawaPullbackG (βm j) (x, y, θ) := fun θ' =>
        intervalIntegral.integral_congr fun x _ => hβm_K j x y θ' θ
      rw [intervalIntegral.integral_congr fun θ' _ => hconst_θ θ',
        intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hmode0
      have hpi : ((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
        push_cast; field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
      rw [← mul_assoc, hpi, one_mul] at hmode0
      rw [hmode0, mul_zero]
    have hL0 : (∫ θ in (0 : ℝ)..Real.pi, ∫ y in (c_b * q⁻¹)..(C_b * q⁻¹), ∫ x in (-(R_b / q))..(R_b / q),
        ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (βm j) (x, y, θ)) = 0 := by
      have hθ0 : ∀ θ : ℝ, (∫ y in (c_b * q⁻¹)..(C_b * q⁻¹), ∫ x in (-(R_b / q))..(R_b / q),
          ((y ^ (-2 : ℤ) : ℝ) : ℂ) * RealPropLift.iwasawaPullbackG (βm j) (x, y, θ)) = 0 := fun θ => by
        rw [intervalIntegral.integral_congr (h0 θ), intervalIntegral.integral_zero]
      rw [intervalIntegral.integral_congr fun θ _ => hθ0 θ, intervalIntegral.integral_zero]
    rw [hL0] at hunf
    exact (mul_eq_zero.mp hunf.symm).resolve_left (by exact_mod_cast (show Real.pi ^ 2 / 3 ≠ 0 by positivity))

/-- Continuity of every dyadic shell `RealPropLift.shellV m : PhaseSpaceX → ℝ`. -/
private lemma continuous_shellV (m : ℕ) : Continuous (RealPropLift.shellV m) := by
  obtain ⟨_, _, _, _, _, _, Fp, Fm, _, _, _, _, _, _, _, _, _, _, hsum_X, _, _, _⟩ := dyadic_step_obs_package
  induction m with
  | zero => exact Complex.continuous_re.comp RealUnfoldingBridge.anchor_v0_obs.continuous_toFun
  | succ j ih =>
    have heq : RealPropLift.shellV (j + 1) = fun x =>
        (1 / 2 : ℝ) * RealPropLift.shellV j x + ((Fp j).toFun x + (Fm j).toFun x).re := by
      funext x; rw [hsum_X j x, Complex.ofReal_re]; ring
    rw [heq]
    exact (continuous_const.mul ih).add (Complex.continuous_re.comp ((Fp j).continuous_toFun.add (Fm j).continuous_toFun))

private lemma integrable_shellV (m : ℕ) : Integrable (RealPropLift.shellV m) liouvilleMeasure :=
  Integrable.of_bound (continuous_shellV m).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (shellV_nonneg_le_one m x).1]; exact (shellV_nonneg_le_one m x).2)

/-- `∫ x, shellV (j + 1) x ∂liouvilleMeasure = (1 / 2) * ∫ x, shellV j x ∂liouvilleMeasure`. -/
private lemma integral_shellV_succ (j : ℕ) :
    (∫ x, RealPropLift.shellV (j + 1) x ∂liouvilleMeasure) -
      (1 / 2 : ℝ) * ∫ x, RealPropLift.shellV j x ∂liouvilleMeasure = 0 := by
  obtain ⟨_, _, _, _, _, _, Fp, Fm, _, _, _, _, _, _, _, _, _, _, hsum_X, hmF0, _, _⟩ := dyadic_step_obs_package
  have hzero_C : ∫ x, ((RealPropLift.shellV (j + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV j x : ℝ) : ℂ)
      ∂liouvilleMeasure = 0 := by
    have h1 : (∫ x, ((Fp j).toFun x + (Fm j).toFun x) ∂liouvilleMeasure) = mF (Fp j) + mF (Fm j) :=
      integral_add (RealPhaseSpace.smoothObs_integrable (Fp j)) (RealPhaseSpace.smoothObs_integrable (Fm j))
    simp_rw [hsum_X j] at h1
    rw [h1, (hmF0 j).1, (hmF0 j).2, add_zero]
  have hre := congr_arg Complex.re hzero_C
  rw [Complex.zero_re] at hre
  have hint_sub : Integrable (fun x => RealPropLift.shellV (j + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV j x) liouvilleMeasure :=
    (integrable_shellV (j + 1)).sub ((integrable_shellV j).const_mul _)
  rw [show (fun x => ((RealPropLift.shellV (j + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV j x : ℝ) : ℂ)) =
      fun x => Complex.ofRealCLM (RealPropLift.shellV (j + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV j x) from rfl,
    Complex.ofRealCLM.integral_comp_comm hint_sub, Complex.ofRealCLM_apply, Complex.ofReal_re,
    integral_sub (integrable_shellV (j + 1)) ((integrable_shellV j).const_mul _), integral_const_mul] at hre
  exact hre


/-- Boundedness and integrability of `shellC1` and `cuspCutoff n₀` on `(X, m)`. -/
private lemma integrable_shellC1 : Integrable RealPropLift.shellC1 liouvilleMeasure := by
  have h1 := (RealPhaseSpace.smoothObs_integrable RealUnfoldingBridge.shellC1_obs)
  exact Complex.reCLM.integrable_comp h1

private lemma integrable_cuspCutoff (n₀ : ℕ) : Integrable (RealPropLift.cuspCutoff n₀) liouvilleMeasure := by
  have heq : RealPropLift.cuspCutoff n₀ = fun x =>
      (1 : ℝ) - (RealPropLift.shellC1 x + ∑ j ∈ Finset.range n₀, RealPropLift.shellV j x) := by
    funext x; have h := RealPropLift.dyadic_shell_partition n₀ x; linarith
  rw [heq]
  exact (integrable_const (1 : ℝ)).sub
    (integrable_shellC1.add (integrable_finset_sum _ fun j _ => integrable_shellV j))

/-- For any unit-norm `ψ ∈ L²(X)`, the dyadic partition identity for `α := μ_ψ(v₀) / m(v₀)` gives
    `1 - α - (c₁ + ∑_{j < n₀} v j) = μ_ψ(cuspCutoff n₀) - α * m(cuspCutoff n₀)`
    AND `0 ≤ α ≤ (mF anchor_v0_obs).re⁻¹`. -/
private lemma anchor_partition_identity {ψ : PhaseSpaceX → ℂ} (hψ : MemLp ψ 2 liouvilleMeasure)
    (hnorm : ‖hψ.toLp ψ‖ = 1) (n₀ : ℕ) :
    let m0 : ℝ := (mF RealUnfoldingBridge.anchor_v0_obs).re
    let μ (h : PhaseSpaceX → ℝ) : ℝ :=
      (∫ x, ((h x : ℝ) : ℂ) * (ψ x * star (ψ x)) ∂liouvilleMeasure).re
    let α : ℝ := μ RealPropLift.anchor_v0 / m0
    let c₁ : ℝ := μ RealPropLift.shellC1 - α * ∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure
    let v : ℕ → ℝ := fun j => μ (RealPropLift.shellV j) - α * ∫ x, RealPropLift.shellV j x ∂liouvilleMeasure
    0 ≤ α ∧ α ≤ m0⁻¹ ∧ v 0 = 0 ∧
    1 - α - (c₁ + ∑ j ∈ Finset.range n₀, v j) =
      μ (RealPropLift.cuspCutoff n₀) - α * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure := by
  intro m0 μ α c₁ v
  have hm0_pos : 0 < m0 := RealUnfoldingBridge.anchor_v0_mF_pos
  haveI : IsProbabilityMeasure liouvilleMeasure := RealCasimirBridge.isProbabilityMeasure_liouvilleMeasure
  have hψ2_int : Integrable (fun x => ψ x * star (ψ x)) liouvilleMeasure := hψ.integrable_mul hψ.star
  have hψ2_re : ∀ x : PhaseSpaceX, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hμ_eq : ∀ (h : PhaseSpaceX → ℝ), Continuous h → (∃ B : ℝ, ∀ x, |h x| ≤ B) →
      μ h = ∫ x, h x * ‖ψ x‖ ^ 2 ∂liouvilleMeasure := by
    intro h hcont ⟨B, hB⟩
    have hint_R : Integrable (fun x => h x * ‖ψ x‖ ^ 2) liouvilleMeasure := by
      refine (hψ2_int.norm.const_mul (max 0 B)).mono'
        (hcont.aestronglyMeasurable.mul ((hψ2_int.norm.aestronglyMeasurable).congr
          (Filter.Eventually.of_forall fun x => by
            dsimp only; rw [hψ2_re x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ x‖)])))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ x‖), hψ2_re x, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
      exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_right _ _)) (sq_nonneg _)
    dsimp only [μ]
    have hrew : (fun x : PhaseSpaceX => ((h x : ℝ) : ℂ) * (ψ x * star (ψ x))) =
        fun x => Complex.ofRealCLM (h x * ‖ψ x‖ ^ 2) := funext fun x => by
      rw [hψ2_re x, ← Complex.ofReal_mul]; rfl
    rw [hrew, Complex.ofRealCLM.integral_comp_comm hint_R]; rfl
  have hμ1 : ∫ x, ‖ψ x‖ ^ 2 ∂liouvilleMeasure = 1 := by
    have h1 := integral_mul_star_eq_one hψ hnorm
    have h2 : (∫ x, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) ∂liouvilleMeasure) = 1 := by
      rw [← h1]; congr 1; funext x; exact (hψ2_re x).symm
    have hre := congr_arg Complex.re h2
    have hint_sq : Integrable (fun x => ‖ψ x‖ ^ 2) liouvilleMeasure := by
      refine hψ2_int.norm.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [hψ2_re x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
    rw [show (fun x => ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) = fun x => Complex.ofRealCLM (‖ψ x‖ ^ 2) from rfl,
      Complex.ofRealCLM.integral_comp_comm hint_sq, Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hcont_c1 : Continuous RealPropLift.shellC1 :=
    Complex.continuous_re.comp RealUnfoldingBridge.shellC1_obs.continuous_toFun
  have hbdd_c1 : ∃ B : ℝ, ∀ x, |RealPropLift.shellC1 x| ≤ B := by
    refine ⟨max 0 (normC RealUnfoldingBridge.K_shell 0 RealUnfoldingBridge.shellC1_obs), fun x => ?_⟩
    have h1 := RealSpectralBridge.norm_toFun_le_normC_zero RealUnfoldingBridge.shellC1_obs x
    change ‖((RealPropLift.shellC1 x : ℝ) : ℂ)‖ ≤ _ at h1
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right _ _)
  have hcont_cusp : Continuous (RealPropLift.cuspCutoff n₀) := by
    have heq : RealPropLift.cuspCutoff n₀ = fun x =>
        (1 : ℝ) - (RealPropLift.shellC1 x + ∑ j ∈ Finset.range n₀, RealPropLift.shellV j x) := by
      funext x; have h := RealPropLift.dyadic_shell_partition n₀ x; linarith
    rw [heq]
    exact continuous_const.sub (hcont_c1.add (continuous_finsetSum _ fun j _ => continuous_shellV j))
  have hbdd_cusp : ∃ B : ℝ, ∀ x, |RealPropLift.cuspCutoff n₀ x| ≤ B := by
    obtain ⟨B1, hB1⟩ := hbdd_c1
    refine ⟨1 + max 0 B1 + (n₀ : ℝ), fun x => ?_⟩
    have hp := RealPropLift.dyadic_shell_partition n₀ x
    have hsum_le : |∑ j ∈ Finset.range n₀, RealPropLift.shellV j x| ≤ (n₀ : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.range n₀, |RealPropLift.shellV j x|
          ≤ ∑ _j ∈ Finset.range n₀, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            rw [abs_of_nonneg (shellV_nonneg_le_one j x).1]; exact (shellV_nonneg_le_one j x).2
        _ = (n₀ : ℝ) := by simp
    have heq : RealPropLift.cuspCutoff n₀ x = 1 - RealPropLift.shellC1 x - ∑ j ∈ Finset.range n₀, RealPropLift.shellV j x := by linarith
    rw [heq]
    have h1 := abs_sub (1 - RealPropLift.shellC1 x) (∑ j ∈ Finset.range n₀, RealPropLift.shellV j x)
    have h2 := abs_sub (1 : ℝ) (RealPropLift.shellC1 x)
    rw [abs_one] at h2
    linarith [hB1 x, le_max_right (0 : ℝ) B1]
  have hμ_v0_bounds : 0 ≤ μ RealPropLift.anchor_v0 ∧ μ RealPropLift.anchor_v0 ≤ 1 := by
    have hcont0 : Continuous RealPropLift.anchor_v0 := continuous_shellV 0
    have hbdd0 : ∃ B : ℝ, ∀ x, |RealPropLift.anchor_v0 x| ≤ B :=
      ⟨1, fun x => by
        unfold RealPropLift.anchor_v0
        rw [abs_of_nonneg (shellV_nonneg_le_one 0 x).1]; exact (shellV_nonneg_le_one 0 x).2⟩
    rw [hμ_eq _ hcont0 hbdd0]
    have hint_sq : Integrable (fun x => ‖ψ x‖ ^ 2) liouvilleMeasure := by
      refine hψ2_int.norm.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [hψ2_re x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
    have hint_v0 : Integrable (fun x => RealPropLift.anchor_v0 x * ‖ψ x‖ ^ 2) liouvilleMeasure := by
      refine hint_sq.mono' (hcont0.aestronglyMeasurable.mul hint_sq.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      unfold RealPropLift.anchor_v0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shellV_nonneg_le_one 0 x).1, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
      exact mul_le_of_le_one_left (sq_nonneg _) (shellV_nonneg_le_one 0 x).2
    refine ⟨integral_nonneg fun x => mul_nonneg (shellV_nonneg_le_one 0 x).1 (sq_nonneg _), ?_⟩
    calc ∫ x, RealPropLift.anchor_v0 x * ‖ψ x‖ ^ 2 ∂liouvilleMeasure
        ≤ ∫ x, ‖ψ x‖ ^ 2 ∂liouvilleMeasure :=
          integral_mono hint_v0 hint_sq fun x => mul_le_of_le_one_left (sq_nonneg _) (shellV_nonneg_le_one 0 x).2
      _ = 1 := hμ1
  refine ⟨div_nonneg hμ_v0_bounds.1 hm0_pos.le,
    (div_le_div_of_nonneg_right hμ_v0_bounds.2 hm0_pos.le).trans (le_of_eq (one_div m0)), ?_, ?_⟩
  · dsimp only [v, α]
    have hm0_eq : ∫ x, RealPropLift.shellV 0 x ∂liouvilleMeasure = m0 := by
      dsimp only [m0]
      rw [RealPhaseSpace.mF_re_eq_integral RealUnfoldingBridge.anchor_v0_obs]
      rfl
    rw [hm0_eq, div_mul_cancel₀ _ hm0_pos.ne']
    exact sub_self _
  · -- Partition of unity for both `μ` and `∫ · ∂liouvilleMeasure`!
    have hm_part : (∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure) +
        (∑ j ∈ Finset.range n₀, ∫ x, RealPropLift.shellV j x ∂liouvilleMeasure) +
        ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure = 1 := by
      rw [← integral_finsetSum _ fun j _ => integrable_shellV j,
        ← integral_add integrable_shellC1 (integrable_finsetSum _ fun j _ => integrable_shellV j),
        ← integral_add (f := fun x => RealPropLift.shellC1 x + ∑ j ∈ Finset.range n₀, RealPropLift.shellV j x)
          (integrable_shellC1.add (integrable_finsetSum _ fun j _ => integrable_shellV j))
          (integrable_cuspCutoff n₀)]
      have h1 : (fun x => RealPropLift.shellC1 x + (∑ j ∈ Finset.range n₀, RealPropLift.shellV j x) +
          RealPropLift.cuspCutoff n₀ x) = fun _ => (1 : ℝ) := funext (RealPropLift.dyadic_shell_partition n₀)
      simp only [h1, integral_const, probReal_univ, one_smul]
    have hμ_part : μ RealPropLift.shellC1 + (∑ j ∈ Finset.range n₀, μ (RealPropLift.shellV j)) +
        μ (RealPropLift.cuspCutoff n₀) = 1 := by
      rw [hμ_eq _ hcont_c1 hbdd_c1, hμ_eq _ hcont_cusp hbdd_cusp]
      have hμ_j : ∀ j ∈ Finset.range n₀, μ (RealPropLift.shellV j) =
          ∫ x, RealPropLift.shellV j x * ‖ψ x‖ ^ 2 ∂liouvilleMeasure := fun j _ =>
        hμ_eq _ (continuous_shellV j) ⟨1, fun x => by
          rw [abs_of_nonneg (shellV_nonneg_le_one j x).1]; exact (shellV_nonneg_le_one j x).2⟩
      rw [Finset.sum_congr rfl hμ_j]
      have hint_sq : Integrable (fun x => ‖ψ x‖ ^ 2) liouvilleMeasure := by
        refine hψ2_int.norm.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [hψ2_re x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
      have hint_term : ∀ (h : PhaseSpaceX → ℝ), Continuous h → (∃ B : ℝ, ∀ x, |h x| ≤ B) →
          Integrable (fun x => h x * ‖ψ x‖ ^ 2) liouvilleMeasure := fun h hc ⟨B, hB⟩ =>
        (hint_sq.const_mul (max 0 B)).mono' (hc.aestronglyMeasurable.mul hint_sq.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
            exact mul_le_mul_of_nonneg_right ((hB x).trans (le_max_right _ _)) (sq_nonneg _))
      have hint_c1 := hint_term _ hcont_c1 hbdd_c1
      have hint_vj : ∀ j ∈ Finset.range n₀, Integrable (fun x => RealPropLift.shellV j x * ‖ψ x‖ ^ 2) liouvilleMeasure :=
        fun j _ => hint_term _ (continuous_shellV j) ⟨1, fun x => by
          rw [abs_of_nonneg (shellV_nonneg_le_one j x).1]; exact (shellV_nonneg_le_one j x).2⟩
      have hint_cu := hint_term _ hcont_cusp hbdd_cusp
      rw [← integral_finsetSum _ hint_vj, ← integral_add hint_c1 (integrable_finsetSum _ hint_vj),
        ← integral_add (f := fun x => RealPropLift.shellC1 x * ‖ψ x‖ ^ 2 + ∑ j ∈ Finset.range n₀, RealPropLift.shellV j x * ‖ψ x‖ ^ 2)
          (hint_c1.add (integrable_finsetSum _ hint_vj)) hint_cu]
      have hrew : (fun x : PhaseSpaceX => RealPropLift.shellC1 x * ‖ψ x‖ ^ 2 +
          (∑ j ∈ Finset.range n₀, RealPropLift.shellV j x * ‖ψ x‖ ^ 2) +
          RealPropLift.cuspCutoff n₀ x * ‖ψ x‖ ^ 2) = fun x => ‖ψ x‖ ^ 2 := funext fun x => by
        rw [← Finset.sum_mul]
        have hp := RealPropLift.dyadic_shell_partition n₀ x
        calc RealPropLift.shellC1 x * ‖ψ x‖ ^ 2 + (∑ j ∈ Finset.range n₀, RealPropLift.shellV j x) * ‖ψ x‖ ^ 2 +
              RealPropLift.cuspCutoff n₀ x * ‖ψ x‖ ^ 2
            = (RealPropLift.shellC1 x + (∑ j ∈ Finset.range n₀, RealPropLift.shellV j x) +
                RealPropLift.cuspCutoff n₀ x) * ‖ψ x‖ ^ 2 := by ring
          _ = ‖ψ x‖ ^ 2 := by rw [hp, one_mul]
      rw [hrew, hμ1]
    dsimp only [c₁, v]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hα_part : α * (∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure) +
        α * (∑ j ∈ Finset.range n₀, ∫ x, RealPropLift.shellV j x ∂liouvilleMeasure) +
        α * (∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure) = α := by
      have := congr_arg (α * ·) hm_part; linarith
    linarith [hα_part, hμ_part]

/-! ### 5. Maass Regime 3 Bridge (`maass_regime3_bridge`) -/

set_option maxHeartbeats 1600000 in
/-- **Maass Regime 3 bridge (`maass_regime3_bridge`):**
    Satisfies the exact `h_maass_regime3` hypothesis of
    `RealAssemblyCore.all_four_main_theorems_from_bridges`. -/
theorem maass_regime3_bridge (inp : PublishedAutomorphicInputs) :
    ∀ (K₁ : Set PhaseSpaceX), IsCompact K₁ →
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
                (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))) := by
  intro K₁ hK₁
  obtain ⟨T_Z, C_Z, hTZ_tho, hCZ_pos, hZ_ex⟩ := RealUnfoldingBridge.maass_Z_exists inp
  obtain ⟨R_K, c_K, C_K, C_lift, hR_K, hc_K, hcK_lt, hClift_pos, hprop41⟩ :=
    RealPropLift.prop_4_1_lift (K₁ ∪ RealUnfoldingBridge.K_shell) (hK₁.union RealUnfoldingBridge.isCompact_K_shell)
  obtain ⟨T_u1, C_u1, hTu1_tho, hCu1_pos, hunf1⟩ :=
    RealUnfoldingBridge.maass_unfold_from_lift inp hc_K hcK_lt
  obtain ⟨R_b, c_b, C_b, M_b, βp, βm, Fp, Fm, hR_b, hc_b, hcb_lt, hMb_pos, hβp_cont, hβm_cont,
    hβp_supp, hβm_supp, hβp_sum, hβm_sum, hsum_X, _, hmode_p, hmode_m⟩ := dyadic_step_obs_package
  obtain ⟨T_up, C_up, hTup_tho, hCup_pos, hunfp⟩ :=
    RealUnfoldingBridge.maass_unfold_from_lift inp (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 16)
  obtain ⟨T_um, C_um, hTum_tho, hCum_pos, hunfm⟩ :=
    RealUnfoldingBridge.maass_unfold_from_lift inp hc_b hcb_lt
  obtain ⟨T_cusp, C_cusp, hTcusp_tho, hCcusp_pos, hcusp⟩ :=
    RealUnfoldingBridge.maass_cusp_cutoff_bound inp
  -- Choose `T₀` large enough that `log φ.t ≥ 2` and all component thresholds hold!
  set T₀ : ℝ := max (max (max T_Z T_u1) (max T_up T_um)) (max T_cusp (Real.exp 2))
  have hT₀_ge3 : 3 ≤ T₀ := by
    have h1 : (10 : ℝ) ^ (7 : ℕ) ≤ T_Z := le_trans inp.hT₀_tho hTZ_tho
    have h2 : T_Z ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  set N_anc : ℝ := 1 + normC RealUnfoldingBridge.K_shell 6 anchorNormObs
  have hNanc_pos : 0 < N_anc := lt_of_lt_of_le zero_lt_one (by dsimp [N_anc]; linarith [RealSpectralBridge.normC_nonneg RealUnfoldingBridge.K_shell 6 anchorNormObs])
  set C_unf : ℝ := 3 * C_u1 * C_lift * N_anc
  have hCunf_pos : 0 < C_unf := by positivity
  -- Anchor constant `C_anc`:
  set m0 : ℝ := (mF RealUnfoldingBridge.anchor_v0_obs).re
  have hm0_pos : 0 < m0 := RealUnfoldingBridge.anchor_v0_mF_pos
  set C_c1_obs : ℝ := normC RealUnfoldingBridge.K_shell 6 RealUnfoldingBridge.shellC1_obs +
    ‖mF RealUnfoldingBridge.shellC1_obs‖ * normC RealUnfoldingBridge.K_shell 6 anchorNormObs
  have hCc1_nn : 0 ≤ C_c1_obs := by
    dsimp [C_c1_obs]
    exact add_nonneg (RealSpectralBridge.normC_nonneg _ _ _) (mul_nonneg (norm_nonneg _) (RealSpectralBridge.normC_nonneg _ _ _))
  set E_c1_fac : ℝ := 3 * C_u1 * C_lift * (C_c1_obs + 1)
  set K_n0 : ℝ := (3 / (2 * Real.log 2)) * (etaParam ^ (2 : ℕ) / 80)⁻¹
  have hKn0_pos : 0 < K_n0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have heta : 0 < etaParam := by norm_num [etaParam]
    dsimp [K_n0]; positivity
  set C_anc : ℝ := E_c1_fac + 8 * C_up * M_b + 4 * K_n0 * (C_up * M_b + C_um * M_b) + 2 * (C_cusp + m0⁻¹) + 1
  have hCanc_pos : 0 < C_anc := by positivity
  refine ⟨T₀, C_Z, C_unf, C_anc, hT₀_ge3, hCZ_pos, hCunf_pos, hCanc_pos, fun φ => ?_⟩
  let α : ℤ → ℝ := fun k =>
    (∫ x, ((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x)) ∂liouvilleMeasure).re / m0
  by_cases hT : T₀ ≤ φ.t
  · have hT_Z : T_Z ≤ φ.t := le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hT
    have hT_u1 : T_u1 ≤ φ.t := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hT
    have hT_up : T_up ≤ φ.t := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hT
    have hT_um : T_um ≤ φ.t := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hT
    have hT_cusp : T_cusp ≤ φ.t := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hT
    have hlog_ge2 : 2 ≤ Real.log φ.t := by
      have hexp : Real.exp 2 ≤ φ.t := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hT
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log φ.t := Real.log_le_log (Real.exp_pos 2) hexp
    have hlog_pos : 0 < Real.log φ.t := by linarith
    have hlog_ge1 : 1 ≤ Real.log φ.t := by linarith
    obtain ⟨Z, hZ_nn, hZ_all, hZ_bdd⟩ := hZ_ex φ hT_Z
    refine ⟨Z, α, hZ_nn, fun _ => hZ_bdd, ?_, ?_⟩
    · -- Part A: Off-diagonal & zero-mean observable unfolding (`q = 1, Y = 1`)!
      intro _ F d k hk
      let F_sub : SmoothCompactObs (K₁ ∪ RealUnfoldingBridge.K_shell) :=
        RealSpectralBridge.addObs (weakenObs F)
          (RealSpectralBridge.smulObs (-mF F) (weakenObsRight anchorNormObs))
      have hmF_sub : mF F_sub = 0 := by
        dsimp only [F_sub]
        rw [mF_addObs, mF_smulObs]
        have h1 : mF (weakenObs (K₂ := RealUnfoldingBridge.K_shell) F) = mF F := rfl
        have h2 : mF (weakenObsRight (K₁ := K₁) anchorNormObs) = 1 := mF_anchorNormObs
        rw [h1, h2]; ring
      have hnormC_sub : normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 F_sub ≤ N_anc * normC K₁ 6 F := by
        dsimp only [F_sub, N_anc]
        have h1 := RealSpectralBridge.normC_addObs 6 (weakenObs (K₂ := RealUnfoldingBridge.K_shell) F)
          (RealSpectralBridge.smulObs (-mF F) (weakenObsRight (K₁ := K₁) anchorNormObs))
        have h2 := RealSpectralBridge.normC_smulObs (-mF F) 6 (weakenObsRight (K₁ := K₁) anchorNormObs)
        rw [normC_weakenObs] at h1
        rw [normC_weakenObsRight, norm_neg] at h2
        have hmF_le : ‖mF F‖ ≤ normC K₁ 6 F :=
          (RealCasimirBridge.mF_norm_le_normC_zero F).trans (RealSpectralBridge.normC_mono K₁ F (by omega))
        have h3 : ‖mF F‖ * normC RealUnfoldingBridge.K_shell 6 anchorNormObs ≤
            normC K₁ 6 F * normC RealUnfoldingBridge.K_shell 6 anchorNormObs :=
          mul_le_mul_of_nonneg_right hmF_le (RealSpectralBridge.normC_nonneg _ _ _)
        linarith
      obtain ⟨Q, hQ_cd, hQ_supp, hQ_sum, _, hβ0, _, hβ_bdd⟩ := hprop41 F_sub hmF_sub
      have hunf := hunf1 F_sub φ Q R_K 1 1 Z (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 F_sub) k d
        hR_K hT_u1 le_rfl hZ_nn (mul_nonneg hClift_pos.le (RealSpectralBridge.normC_nonneg _ _ _))
        (by rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 (by norm_num)))
        (Real.one_le_rpow hlog_ge1 (by norm_num))
        hk hZ_all hQ_cd.continuous
        (by simpa [mul_one] using hQ_supp) hQ_sum
        (fun y hy1 _ => hβ0 d y (lt_of_lt_of_le (by linarith) hy1))
        (fun h y _ _ => by
          have h1 := hβ_bdd h d y
          change ‖RealPropLift.liftFourierMode Q R_K h d y‖ ≤ _
          exact h1.trans (le_of_eq (by ring)))
      have hunf_clean : ‖paperInner (mulOp F_sub (φ.psiL2 k)) (φ.psiL2 (k + d))‖ ≤
          C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * (Z + (Real.log φ.t) ^ (-2 : ℤ)) := by
        have hlog32 : (Real.log φ.t) ^ (-3 : ℤ) ≤ (Real.log φ.t) ^ (-2 : ℤ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have hsum_le : (Z + (Real.log φ.t) ^ (-3 : ℤ)) / (1 * 1) + (1 + (1 : ℝ)⁻¹) * (Real.log φ.t) ^ (-2 : ℤ) ≤
            3 * (Z + (Real.log φ.t) ^ (-2 : ℤ)) := by
          simp only [mul_one, div_one, inv_one]; linarith
        have hF_nn : 0 ≤ normC K₁ 6 F := RealSpectralBridge.normC_nonneg K₁ 6 F
        calc ‖paperInner (mulOp F_sub (φ.psiL2 k)) (φ.psiL2 (k + d))‖
            ≤ C_u1 * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 F_sub) *
                ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (1 * 1) + (1 + (1 : ℝ)⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) := hunf
          _ ≤ C_u1 * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (C_lift * (N_anc * normC K₁ 6 F)) *
                (3 * (Z + (Real.log φ.t) ^ (-2 : ℤ))) := by
              refine mul_le_mul ?_ hsum_le (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnormC_sub hClift_pos.le) (by positivity)
          _ = C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * (Z + (Real.log φ.t) ^ (-2 : ℤ)) := by
              dsimp only [C_unf]; ring
      -- Relate `paperInner (mulOp F_sub ...)` to `paperInner (mulOp F ...) - (if d = 0 then mF F else 0)`!
      have hlin : paperInner (mulOp F_sub (φ.psiL2 k)) (φ.psiL2 (k + d)) =
          paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + d)) -
            mF F * paperInner (mulOp anchorNormObs (φ.psiL2 k)) (φ.psiL2 (k + d)) := by
        change paperInner (mulOp F_sub ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp (k + d)).toLp (φ.psiFun (k + d))) =
            paperInner (mulOp F ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp (k + d)).toLp (φ.psiFun (k + d))) -
            mF F * paperInner (mulOp anchorNormObs ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp (k + d)).toLp (φ.psiFun (k + d)))
        rw [paperInner_mulOp_eq F_sub, paperInner_mulOp_eq F, paperInner_mulOp_eq anchorNormObs]
        have hint1 : Integrable (fun x => F.toFun x * φ.psiFun k x * star (φ.psiFun (k + d) x)) liouvilleMeasure := by
          have huv := (φ.psiFun_memLp k).integrable_mul (φ.psiFun_memLp (k + d)).star
          refine (huv.norm.const_mul (normC K₁ 0 F)).mono'
            ((F.continuous_toFun.mul (RealSpectralBridge.isSmoothOnX_continuous _ (φ.psiFun_smooth k))).mul
              (RealSpectralBridge.isSmoothOnX_continuous _ (φ.psiFun_smooth (k + d))).star).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero F x) (norm_nonneg _))
        have hint2 : Integrable (fun x => (-mF F * anchorNormObs.toFun x) * φ.psiFun k x * star (φ.psiFun (k + d) x)) liouvilleMeasure := by
          have huv := (φ.psiFun_memLp k).integrable_mul (φ.psiFun_memLp (k + d)).star
          refine (huv.norm.const_mul (‖-mF F‖ * normC RealUnfoldingBridge.K_shell 0 anchorNormObs)).mono'
            (((continuous_const.mul anchorNormObs.continuous_toFun).mul
              (RealSpectralBridge.isSmoothOnX_continuous _ (φ.psiFun_smooth k))).mul
              (RealSpectralBridge.isSmoothOnX_continuous _ (φ.psiFun_smooth (k + d))).star).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [mul_assoc, norm_mul, norm_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (RealSpectralBridge.norm_toFun_le_normC_zero anchorNormObs x) (norm_nonneg _)) (norm_nonneg _))
        have hrew : (fun x => F_sub.toFun x * φ.psiFun k x * star (φ.psiFun (k + d) x)) =
            fun x => F.toFun x * φ.psiFun k x * star (φ.psiFun (k + d) x) +
              (-mF F * anchorNormObs.toFun x) * φ.psiFun k x * star (φ.psiFun (k + d) x) := funext fun x => by
          dsimp only [F_sub, RealSpectralBridge.addObs, RealSpectralBridge.smulObs, weakenObs, weakenObsRight]; ring
        rw [hrew, integral_add hint1 hint2]
        have hrew2 : (fun x => (-mF F * anchorNormObs.toFun x) * φ.psiFun k x * star (φ.psiFun (k + d) x)) =
            fun x => (-mF F) * (anchorNormObs.toFun x * φ.psiFun k x * star (φ.psiFun (k + d) x)) := funext fun _ => by ring
        rw [hrew2, integral_const_mul]; ring
      by_cases hd : d = 0
      · subst hd
        have hanc_val : paperInner (mulOp anchorNormObs (φ.psiL2 k)) (φ.psiL2 (k + 0)) = ((α k : ℝ) : ℂ) := by
          rw [add_zero]
          change paperInner (mulOp anchorNormObs ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp k).toLp (φ.psiFun k)) = _
          rw [paperInner_mulOp_eq anchorNormObs]
          have hrew : (fun x => anchorNormObs.toFun x * φ.psiFun k x * star (φ.psiFun k x)) =
              fun x => ((m0⁻¹ : ℝ) : ℂ) * (((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x))) := funext fun _ => by
            dsimp only [anchorNormObs, RealSpectralBridge.smulObs, RealUnfoldingBridge.anchor_v0_obs, m0]; ring
          rw [hrew, integral_const_mul]
          have him0 : (∫ x, ((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x)) ∂liouvilleMeasure).im = 0 :=
            integral_real_mul_star_im_zero RealPropLift.anchor_v0 (continuous_shellV 0)
              (B := 1) (fun x => by change |RealPropLift.shellV 0 x| ≤ 1; rw [abs_of_nonneg (shellV_nonneg_le_one 0 x).1]; exact (shellV_nonneg_le_one 0 x).2)
              (φ.psiFun_memLp k)
          apply Complex.ext
          · simp [α, div_eq_inv_mul]
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rw [him0, mul_zero]
        rw [if_pos rfl, if_pos rfl]
        have hdiff : paperInner (mulOp F (φ.psiL2 k)) (φ.psiL2 (k + 0)) - mF F =
            paperInner (mulOp F_sub (φ.psiL2 k)) (φ.psiL2 (k + 0)) - mF F * (((1 - α k : ℝ) : ℂ)) := by
          rw [hlin, hanc_val]; push_cast; ring
        rw [hdiff]
        calc ‖paperInner (mulOp F_sub (φ.psiL2 k)) (φ.psiL2 (k + 0)) - mF F * (((1 - α k : ℝ) : ℂ))‖
            ≤ ‖paperInner (mulOp F_sub (φ.psiL2 k)) (φ.psiL2 (k + 0))‖ + ‖mF F * (((1 - α k : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ ≤ C_unf * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * (Z + (Real.log φ.t) ^ (-2 : ℤ)) +
                ‖mF F‖ * |1 - α k| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact add_le_add hunf_clean le_rfl
      · rw [if_neg hd, if_neg hd, sub_zero, add_zero]
        have hzero_anc : paperInner (mulOp anchorNormObs (φ.psiL2 k)) (φ.psiL2 (k + d)) = 0 :=
          paperInner_mulOp_weight_zero_eq_zero anchorNormObs anchorNormObs_hasWeight_zero
            (φ.psiFun_memLp k) (φ.psiFun_memLp (k + d)) (φ.psiFun_weight k) (φ.psiFun_weight (k + d)) (by omega)
        rw [hzero_anc, mul_zero, sub_zero] at hlin
        rwa [← hlin]
    · -- Part B: Lemma 7.2 anchor bound `|1 - α k| ≤ C_anc * (log φ.t)^{η²/80} * (Z + (log φ.t)^{-1/2})`!
      intro _ k hk
      set n₀ : ℕ := Nat.floor (Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) / Real.log 2)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32_ge1 : 1 ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hlog_ge1 (by norm_num)
      have harg_nn : 0 ≤ Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hlog32_ge1) hlog2_pos.le
      have h2n0_le : (2 : ℝ) ^ n₀ ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) := by
        have h1 : (n₀ : ℝ) ≤ Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) / Real.log 2 := Nat.floor_le harg_nn
        have h2 : (n₀ : ℝ) * Real.log 2 ≤ Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) := (le_div_iff₀ hlog2_pos).mp h1
        have h3 := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by positivity), show Real.exp ((n₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ n₀ by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]] at h3
        exact h3
      have h2n0_ge : (Real.log φ.t) ^ ((3 : ℝ) / 2) / 2 ≤ (2 : ℝ) ^ n₀ := by
        have h1 : Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) / Real.log 2 < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) < ((n₀ : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp h1
        have h3 := (Real.exp_lt_exp.mpr h2).le
        rw [Real.exp_log (by positivity), show Real.exp (((n₀ : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ n₀ by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num),
            Real.rpow_natCast, Real.rpow_one, mul_comm]] at h3
        linarith
      have hn0_le_rpow : (n₀ : ℝ) ≤ K_n0 * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) := by
        have h1 : (n₀ : ℝ) ≤ Real.log ((Real.log φ.t) ^ ((3 : ℝ) / 2)) / Real.log 2 := Nat.floor_le harg_nn
        rw [Real.log_rpow hlog_pos] at h1
        have h2 : (n₀ : ℝ) ≤ (3 / (2 * Real.log 2)) * Real.log (Real.log φ.t) := by
          calc (n₀ : ℝ) ≤ (3 / 2 * Real.log (Real.log φ.t)) / Real.log 2 := h1
            _ = (3 / (2 * Real.log 2)) * Real.log (Real.log φ.t) := by ring
        have heps : 0 < etaParam ^ (2 : ℕ) / 80 := by norm_num [etaParam]
        have h3 := log_le_inv_mul_rpow heps hlog_pos
        calc (n₀ : ℝ) ≤ (3 / (2 * Real.log 2)) * ((etaParam ^ (2 : ℕ) / 80)⁻¹ * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80)) :=
              h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = K_n0 * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) := by dsimp [K_n0]; ring
      let μ (h : PhaseSpaceX → ℝ) : ℝ :=
        (∫ x, ((h x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x)) ∂liouvilleMeasure).re
      let c₁ : ℝ := μ RealPropLift.shellC1 - α k * ∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure
      let v : ℕ → ℝ := fun j => μ (RealPropLift.shellV j) - α k * ∫ x, RealPropLift.shellV j x ∂liouvilleMeasure
      obtain ⟨hα0, hα_le, hv0, hpart_id⟩ := anchor_partition_identity (φ.psiFun_memLp k) (φ.psi_orthonormal.1 k) n₀
      -- Bound `|c₁|`: apply Prop 4.1 to `shellC1_obs - mF(shellC1_obs) * anchorNormObs` on `K₁ ∪ K_shell`!
      have hc1_le : |c₁| ≤ E_c1_fac * (Z + (Real.log φ.t) ^ (-2 : ℤ)) := by
        let Gc1 : SmoothCompactObs (K₁ ∪ RealUnfoldingBridge.K_shell) :=
          RealSpectralBridge.addObs (weakenObsRight RealUnfoldingBridge.shellC1_obs)
            (RealSpectralBridge.smulObs (-mF RealUnfoldingBridge.shellC1_obs) (weakenObsRight anchorNormObs))
        have hmGc1 : mF Gc1 = 0 := by
          dsimp only [Gc1]; rw [mF_addObs, mF_smulObs]
          have h1 : mF (weakenObsRight (K₁ := K₁) RealUnfoldingBridge.shellC1_obs) = mF RealUnfoldingBridge.shellC1_obs := rfl
          have h2 : mF (weakenObsRight (K₁ := K₁) anchorNormObs) = 1 := mF_anchorNormObs
          rw [h1, h2]; ring
        have hnorm_Gc1 : normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 Gc1 ≤ C_c1_obs + 1 := by
          dsimp only [Gc1, C_c1_obs]
          have h1 := RealSpectralBridge.normC_addObs 6 (weakenObsRight (K₁ := K₁) RealUnfoldingBridge.shellC1_obs)
            (RealSpectralBridge.smulObs (-mF RealUnfoldingBridge.shellC1_obs) (weakenObsRight (K₁ := K₁) anchorNormObs))
          have h2 := RealSpectralBridge.normC_smulObs (-mF RealUnfoldingBridge.shellC1_obs) 6 (weakenObsRight (K₁ := K₁) anchorNormObs)
          rw [normC_weakenObsRight] at h1
          rw [normC_weakenObsRight, norm_neg] at h2
          linarith
        obtain ⟨Q, hQ_cd, hQ_supp, hQ_sum, _, hβ0, _, hβ_bdd⟩ := hprop41 Gc1 hmGc1
        have hunf := hunf1 Gc1 φ Q R_K 1 1 Z (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 Gc1) k 0
          hR_K hT_u1 le_rfl hZ_nn (mul_nonneg hClift_pos.le (RealSpectralBridge.normC_nonneg _ _ _))
          (by rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 (by norm_num)))
          (Real.one_le_rpow hlog_ge1 (by norm_num))
          hk hZ_all hQ_cd.continuous (by simpa [mul_one] using hQ_supp) hQ_sum
          (fun y hy1 _ => hβ0 0 y (lt_of_lt_of_le (by linarith) hy1))
          (fun h y _ _ => by
            have h1 := hβ_bdd h 0 y; change ‖RealPropLift.liftFourierMode Q R_K h 0 y‖ ≤ _
            exact h1.trans (le_of_eq (by ring)))
        have hc1_eq : c₁ = (paperInner (mulOp Gc1 (φ.psiL2 k)) (φ.psiL2 (k + 0))).re := by
          rw [add_zero]
          change _ = (paperInner (mulOp Gc1 ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp k).toLp (φ.psiFun k))).re
          rw [paperInner_mulOp_eq Gc1]
          have hmC1_eq : mF RealUnfoldingBridge.shellC1_obs =
              (((∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure) : ℝ) : ℂ) := by
            apply Complex.ext
            · rw [RealPhaseSpace.mF_re_eq_integral]; rfl
            · simpa using RealUnfoldingBridge.shellC1_mF_im_zero
          have hrew : (fun x => Gc1.toFun x * φ.psiFun k x * star (φ.psiFun k x)) =
              fun x => ((RealPropLift.shellC1 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x)) +
                ((-((∫ y, RealPropLift.shellC1 y ∂liouvilleMeasure : ℝ) : ℂ)) * ((m0⁻¹ : ℝ) : ℂ)) *
                  (((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x))) := funext fun x => by
            dsimp only [Gc1, RealSpectralBridge.addObs, RealSpectralBridge.smulObs, weakenObsRight, anchorNormObs, m0]
            rw [hmC1_eq]
            dsimp only [RealUnfoldingBridge.shellC1_obs, RealUnfoldingBridge.anchor_v0_obs]
            ring
          have hint1 : Integrable (fun x => ((RealPropLift.shellC1 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x))) liouvilleMeasure := by
            have hψ2 := (φ.psiFun_memLp k).integrable_mul (φ.psiFun_memLp k).star
            refine (hψ2.norm.const_mul (normC RealUnfoldingBridge.K_shell 0 RealUnfoldingBridge.shellC1_obs)).mono'
              (RealUnfoldingBridge.shellC1_obs.continuous_toFun.aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero RealUnfoldingBridge.shellC1_obs x) (norm_nonneg _))
          have hint2 : Integrable (fun x => ((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x))) liouvilleMeasure := by
            have hψ2 := (φ.psiFun_memLp k).integrable_mul (φ.psiFun_memLp k).star
            refine (hψ2.norm.const_mul (normC RealUnfoldingBridge.K_shell 0 RealUnfoldingBridge.anchor_v0_obs)).mono'
              (RealUnfoldingBridge.anchor_v0_obs.continuous_toFun.aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero RealUnfoldingBridge.anchor_v0_obs x) (norm_nonneg _))
          rw [hrew, integral_add hint1 (hint2.const_mul _), integral_const_mul, Complex.add_re]
          have hcoef : (-((∫ y, RealPropLift.shellC1 y ∂liouvilleMeasure : ℝ) : ℂ) * ((m0⁻¹ : ℝ) : ℂ)) =
              ((-(∫ y, RealPropLift.shellC1 y ∂liouvilleMeasure) * m0⁻¹ : ℝ) : ℂ) := by push_cast; ring
          rw [hcoef, Complex.re_ofReal_mul]
          dsimp only [c₁, α, μ]; ring
        have hlog32 : (Real.log φ.t) ^ (-3 : ℤ) ≤ (Real.log φ.t) ^ (-2 : ℤ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        rw [hc1_eq]
        calc |(paperInner (mulOp Gc1 (φ.psiL2 k)) (φ.psiL2 (k + 0))).re|
            ≤ ‖paperInner (mulOp Gc1 (φ.psiL2 k)) (φ.psiL2 (k + 0))‖ := Complex.abs_re_le_norm _
          _ ≤ C_u1 * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 Gc1) *
                ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (1 * 1) + (1 + (1 : ℝ)⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) := hunf
          _ ≤ C_u1 * 1 * (C_lift * (C_c1_obs + 1)) * (3 * (Z + (Real.log φ.t) ^ (-2 : ℤ))) := by
              simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one, div_one, inv_one]
              refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_Gc1 hClift_pos.le) hCu1_pos.le
          _ = E_c1_fac * (Z + (Real.log φ.t) ^ (-2 : ℤ)) := by dsimp [E_c1_fac]; ring
      -- Bound `|v (j + 1) - (1/2) * v j|` for `j < n₀`!
      have hstep : ∀ j < n₀, |v (j + 1) - (1 / 2 : ℝ) * v j| ≤
          (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ))) / (2 : ℝ) ^ j +
          (2 * (C_up * M_b + C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))) := by
        intro j hj
        set q : ℝ := (2 : ℝ) ^ j
        have hq_ge1 : 1 ≤ q := one_le_pow₀ (by norm_num)
        have hq_pos : 0 < q := by positivity
        have hq_le : q ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le).trans h2n0_le
        have hq_inv_ge : (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ q⁻¹ := by
          have : (Real.log φ.t) ^ (-(3 : ℝ) / 2) = ((Real.log φ.t) ^ ((3 : ℝ) / 2))⁻¹ := by
            rw [← Real.rpow_neg hlog_pos.le]; congr 1; ring
          rw [this]; exact inv_anti₀ hq_pos hq_le
        have hq_inv_le : q⁻¹ ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) :=
          (inv_le_one_of_one_le₀ hq_ge1).trans hlog32_ge1
        have hq_ge_lo' : (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ q := by
          have h1 : (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ 1 := by
            rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 (by norm_num))
          exact h1.trans hq_ge1
        have hp_unf := hunfp (Fp j) φ (βp j) q q 1 Z M_b k 0 hq_pos hT_up le_rfl hZ_nn hMb_pos.le
          hq_ge_lo' hq_le hk hZ_all (hβp_cont j) (hβp_supp j) (hβp_sum j)
          (fun y hy1 hy2 => (hmode_p j 0 0 y).1 hy1 hy2)
          (fun h y hy1 hy2 => (hmode_p j h 0 y).2 hy1 hy2)
        have hm_unf := hunfm (Fm j) φ (βm j) (R_b / q) q⁻¹ q Z M_b k 0 (div_pos hR_b hq_pos) hT_um hq_ge1 hZ_nn hMb_pos.le
          hq_inv_ge hq_inv_le hk hZ_all (hβm_cont j) (hβm_supp j) (hβm_sum j)
          (fun y hy1 hy2 => (hmode_m j 0 0 y).1 hy1 hy2)
          (fun h y hy1 hy2 => (hmode_m j h 0 y).2 hy1 hy2)
        -- Express `v (j + 1) - (1 / 2) * v j = (paperInner (mulOp (Fp j) ...) + paperInner (mulOp (Fm j) ...)).re`!
        have hv_diff : v (j + 1) - (1 / 2 : ℝ) * v j =
            (paperInner (mulOp (Fp j) (φ.psiL2 k)) (φ.psiL2 (k + 0)) +
              paperInner (mulOp (Fm j) (φ.psiL2 k)) (φ.psiL2 (k + 0))).re := by
          rw [add_zero]
          change _ = (paperInner (mulOp (Fp j) ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp k).toLp (φ.psiFun k)) +
            paperInner (mulOp (Fm j) ((φ.psiFun_memLp k).toLp (φ.psiFun k))) ((φ.psiFun_memLp k).toLp (φ.psiFun k))).re
          rw [paperInner_mulOp_eq (Fp j), paperInner_mulOp_eq (Fm j)]
          have hint_obs : ∀ F' : SmoothCompactObs Set.univ,
              Integrable (fun x => F'.toFun x * φ.psiFun k x * star (φ.psiFun k x)) liouvilleMeasure := fun F' => by
            have hψ2 := (φ.psiFun_memLp k).integrable_mul (φ.psiFun_memLp k).star
            refine (hψ2.norm.const_mul (normC Set.univ 0 F')).mono'
              ((F'.continuous_toFun.aestronglyMeasurable.mul hψ2.aestronglyMeasurable).congr
                (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply, Pi.star_apply]; ring))
              (Filter.Eventually.of_forall fun x => by
                rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero F' x) (norm_nonneg _))
          rw [← integral_add (hint_obs (Fp j)) (hint_obs (Fm j))]
          have hrew : (fun x => (Fp j).toFun x * φ.psiFun k x * star (φ.psiFun k x) +
              (Fm j).toFun x * φ.psiFun k x * star (φ.psiFun k x)) =
              fun x => ((RealPropLift.shellV (j + 1) x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x)) +
                (-((1 / 2 : ℝ) : ℂ)) * (((RealPropLift.shellV j x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x))) := funext fun x => by
            have hx := hsum_X j x
            calc (Fp j).toFun x * φ.psiFun k x * star (φ.psiFun k x) + (Fm j).toFun x * φ.psiFun k x * star (φ.psiFun k x)
                = ((Fp j).toFun x + (Fm j).toFun x) * (φ.psiFun k x * star (φ.psiFun k x)) := by ring
              _ = ((RealPropLift.shellV (j + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV j x : ℝ) : ℂ) *
                    (φ.psiFun k x * star (φ.psiFun k x)) := by rw [hx]
              _ = _ := by push_cast; ring
          have hint_v : ∀ m : ℕ, Integrable (fun x => ((RealPropLift.shellV m x : ℝ) : ℂ) * (φ.psiFun k x * star (φ.psiFun k x))) liouvilleMeasure := fun m => by
            have hψ2 := (φ.psiFun_memLp k).integrable_mul (φ.psiFun_memLp k).star
            refine hψ2.norm.mono' ((Complex.continuous_ofReal.comp (continuous_shellV m)).aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shellV_nonneg_le_one m x).1]
                exact mul_le_of_le_one_left (norm_nonneg _) (shellV_nonneg_le_one m x).2)
          rw [hrew, integral_add (hint_v (j + 1)) ((hint_v j).const_mul _), integral_const_mul, Complex.add_re]
          rw [show (-((1 / 2 : ℝ) : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
          have hmv := integral_shellV_succ j
          have hαmv : α k * (∫ x, RealPropLift.shellV (j + 1) x ∂liouvilleMeasure) -
              (1 / 2 : ℝ) * (α k * ∫ x, RealPropLift.shellV j x ∂liouvilleMeasure) = 0 := by
            have := congr_arg (α k * ·) hmv; linarith
          dsimp only [v, μ]; linarith
        have hlog32 : (Real.log φ.t) ^ (-3 : ℤ) ≤ (Real.log φ.t) ^ (-2 : ℤ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have hlog2_half : (Real.log φ.t) ^ (-2 : ℤ) ≤ (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have hq_log2 : q * (Real.log φ.t) ^ (-2 : ℤ) ≤ (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
          calc q * (Real.log φ.t) ^ (-2 : ℤ)
              ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) * (Real.log φ.t) ^ (-2 : ℤ) :=
                mul_le_mul_of_nonneg_right hq_le (by positivity)
            _ = (Real.log φ.t) ^ ((3 : ℝ) / 2 + (-2 : ℝ)) := by
                rw [← Real.rpow_intCast, ← Real.rpow_add hlog_pos]; norm_num
            _ = (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by congr 1; norm_num
        rw [hv_diff]
        calc |(paperInner (mulOp (Fp j) (φ.psiL2 k)) (φ.psiL2 (k + 0)) +
                paperInner (mulOp (Fm j) (φ.psiL2 k)) (φ.psiL2 (k + 0))).re|
            ≤ ‖paperInner (mulOp (Fp j) (φ.psiL2 k)) (φ.psiL2 (k + 0)) +
                paperInner (mulOp (Fm j) (φ.psiL2 k)) (φ.psiL2 (k + 0))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖paperInner (mulOp (Fp j) (φ.psiL2 k)) (φ.psiL2 (k + 0))‖ +
                ‖paperInner (mulOp (Fm j) (φ.psiL2 k)) (φ.psiL2 (k + 0))‖ := norm_add_le _ _
          _ ≤ C_up * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * M_b *
                ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (1 * q) + (1 + q⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) +
              C_um * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * M_b *
                ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / (q * q⁻¹) + (1 + q⁻¹⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) :=
              add_le_add hp_unf hm_unf
          _ ≤ (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ))) / q +
              (2 * (C_up * M_b + C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))) := by
              simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one, one_mul, inv_inv,
                mul_inv_cancel₀ hq_pos.ne', div_one]
              have hqinv1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge1
              have hterm_p1 : (Z + (Real.log φ.t) ^ (-3 : ℤ)) / q ≤ (Z + (Real.log φ.t) ^ (-2 : ℤ)) / q :=
                div_le_div_of_nonneg_right (by linarith) hq_pos.le
              have hterm_p2 : (1 + q⁻¹) * (Real.log φ.t) ^ (-2 : ℤ) ≤ 2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                nlinarith only [hqinv1, hlog2_half, show (0 : ℝ) ≤ (Real.log φ.t) ^ (-2 : ℤ) by positivity]
              have hterm_m1 : Z + (Real.log φ.t) ^ (-3 : ℤ) ≤ Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by linarith
              have hterm_m2 : (1 + q) * (Real.log φ.t) ^ (-2 : ℤ) ≤ 2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                have : (1 + q) * (Real.log φ.t) ^ (-2 : ℤ) = (Real.log φ.t) ^ (-2 : ℤ) + q * (Real.log φ.t) ^ (-2 : ℤ) := by ring
                linarith
              have h1 : C_up * M_b * ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / q + (1 + q⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) ≤
                  (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ))) / q +
                  2 * (C_up * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
                have hA : C_up * M_b * ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / q) ≤
                    (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ))) / q := by
                  have hnn : 0 ≤ (Z + (Real.log φ.t) ^ (-2 : ℤ)) / q := by positivity
                  have h' := mul_le_mul_of_nonneg_left hterm_p1 (mul_nonneg hCup_pos.le hMb_pos.le)
                  calc C_up * M_b * ((Z + (Real.log φ.t) ^ (-3 : ℤ)) / q)
                      ≤ C_up * M_b * ((Z + (Real.log φ.t) ^ (-2 : ℤ)) / q) := h'
                    _ ≤ 2 * (C_up * M_b * ((Z + (Real.log φ.t) ^ (-2 : ℤ)) / q)) := by
                        linarith [mul_nonneg (mul_nonneg hCup_pos.le hMb_pos.le) hnn]
                    _ = _ := by ring
                have hB : C_up * M_b * ((1 + q⁻¹) * (Real.log φ.t) ^ (-2 : ℤ)) ≤
                    2 * (C_up * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
                  have h' := mul_le_mul_of_nonneg_left hterm_p2 (mul_nonneg hCup_pos.le hMb_pos.le)
                  have hZ0 : 0 ≤ 2 * (C_up * M_b) * Z := by positivity
                  linarith only [h', hZ0]
                linarith only [hA, hB]
              have h2 : C_um * M_b * (Z + (Real.log φ.t) ^ (-3 : ℤ) + (1 + q) * (Real.log φ.t) ^ (-2 : ℤ)) ≤
                  2 * (C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
                have h' : Z + (Real.log φ.t) ^ (-3 : ℤ) + (1 + q) * (Real.log φ.t) ^ (-2 : ℤ) ≤
                    2 * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
                  have : (Real.log φ.t) ^ (-3 : ℤ) + (1 + q) * (Real.log φ.t) ^ (-2 : ℤ) ≤
                      2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                    -- Wait: `(log t)^(-3) + (log t)^(-2) + q * (log t)^(-2)` -> `≤ (1/2) * (log t)^(-1/2) + (1/2) * (log t)^(-1/2) + (log t)^(-1/2) = 2 * (log t)^(-1/2)`!
                    have h3_quarter : (Real.log φ.t) ^ (-3 : ℤ) ≤ (1 / 2 : ℝ) * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                      have h2_le : 2 ≤ (Real.log φ.t) ^ ((5 : ℝ) / 2) := by
                        calc (2 : ℝ) ≤ Real.log φ.t := hlog_ge2
                          _ = (Real.log φ.t) ^ (1 : ℝ) := (Real.rpow_one _).symm
                          _ ≤ (Real.log φ.t) ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
                      have hprod : (Real.log φ.t) ^ (-3 : ℤ) * (Real.log φ.t) ^ ((5 : ℝ) / 2) = (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                        rw [← Real.rpow_intCast, ← Real.rpow_add hlog_pos]; congr 1; norm_num
                      nlinarith only [h2_le, hprod, show 0 ≤ (Real.log φ.t) ^ (-3 : ℤ) by positivity]
                    have h2_half : (Real.log φ.t) ^ (-2 : ℤ) ≤ (1 / 2 : ℝ) * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                      have h2_le : 2 ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) := by
                        calc (2 : ℝ) ≤ Real.log φ.t := hlog_ge2
                          _ = (Real.log φ.t) ^ (1 : ℝ) := (Real.rpow_one _).symm
                          _ ≤ (Real.log φ.t) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
                      have hprod : (Real.log φ.t) ^ (-2 : ℤ) * (Real.log φ.t) ^ ((3 : ℝ) / 2) = (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                        rw [← Real.rpow_intCast, ← Real.rpow_add hlog_pos]; congr 1; norm_num
                      nlinarith only [h2_le, hprod, show 0 ≤ (Real.log φ.t) ^ (-2 : ℤ) by positivity]
                    have hsp : (1 + q) * (Real.log φ.t) ^ (-2 : ℤ) = (Real.log φ.t) ^ (-2 : ℤ) + q * (Real.log φ.t) ^ (-2 : ℤ) := by ring
                    linarith only [h3_quarter, h2_half, hq_log2, hsp]
                  linarith only [this, hZ_nn]
                calc C_um * M_b * (Z + (Real.log φ.t) ^ (-3 : ℤ) + (1 + q) * (Real.log φ.t) ^ (-2 : ℤ))
                    ≤ C_um * M_b * (2 * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))) :=
                      mul_le_mul_of_nonneg_left h' (mul_nonneg hCum_pos.le hMb_pos.le)
                  _ = _ := by ring
              linarith only [h1, h2]
      -- Tail bound from `maass_cusp_cutoff_bound` + `cuspCutoff_measure_bound`!
      have htail : |1 - α k - (c₁ + ∑ j ∈ Finset.range n₀, v j)| ≤
          2 * (C_cusp + m0⁻¹) * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
        rw [hpart_id]
        have hc_maass := hcusp φ k n₀ hT_cusp hk
        have hc_meas := RealUnfoldingBridge.cuspCutoff_measure_bound n₀
        have h1 : |μ (RealPropLift.cuspCutoff n₀)| ≤ C_cusp * Real.log φ.t / (2 : ℝ) ^ n₀ :=
          (Complex.abs_re_le_norm _).trans hc_maass
        have h2 : |α k * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure| ≤ m0⁻¹ * (1 / (2 : ℝ) ^ n₀) := by
          rw [abs_mul, abs_of_nonneg hα0, abs_of_nonneg hc_meas.1]
          exact mul_le_mul hα_le hc_meas.2 hc_meas.1 (inv_nonneg.mpr hm0_pos.le)
        have hinv_n0 : 1 / (2 : ℝ) ^ n₀ ≤ 2 * (Real.log φ.t) ^ (-(3 : ℝ) / 2) := by
          have hpos : (0 : ℝ) < (Real.log φ.t) ^ ((3 : ℝ) / 2) / 2 := by positivity
          have h := div_le_div_of_nonneg_left zero_le_one hpos h2n0_ge
          have heq : 1 / ((Real.log φ.t) ^ ((3 : ℝ) / 2) / 2) = 2 * (Real.log φ.t) ^ (-(3 : ℝ) / 2) := by
            rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]; ring
          rwa [heq] at h
        have hlog_div : Real.log φ.t / (2 : ℝ) ^ n₀ ≤ 2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
          calc Real.log φ.t / (2 : ℝ) ^ n₀
              = Real.log φ.t * (1 / (2 : ℝ) ^ n₀) := by ring
            _ ≤ Real.log φ.t * (2 * (Real.log φ.t) ^ (-(3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hinv_n0 hlog_pos.le
            _ = 2 * ((Real.log φ.t) ^ (1 : ℝ) * (Real.log φ.t) ^ (-(3 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
            _ = 2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
                rw [← Real.rpow_add hlog_pos]; congr 2; norm_num
        have hm0_div : 1 / (2 : ℝ) ^ n₀ ≤ 2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
          have : (Real.log φ.t) ^ (-(3 : ℝ) / 2) ≤ (Real.log φ.t) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
          linarith
        calc |μ (RealPropLift.cuspCutoff n₀) - α k * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure|
            ≤ |μ (RealPropLift.cuspCutoff n₀)| + |α k * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure| := abs_sub _ _
          _ ≤ C_cusp * (Real.log φ.t / (2 : ℝ) ^ n₀) + m0⁻¹ * (1 / (2 : ℝ) ^ n₀) := by
              have : C_cusp * Real.log φ.t / (2 : ℝ) ^ n₀ = C_cusp * (Real.log φ.t / (2 : ℝ) ^ n₀) := by ring
              linarith
          _ ≤ C_cusp * (2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2)) + m0⁻¹ * (2 * (Real.log φ.t) ^ (-(1 : ℝ) / 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left hlog_div hCcusp_pos.le)
                (mul_le_mul_of_nonneg_left hm0_div (inv_nonneg.mpr hm0_pos.le))
          _ = 2 * (C_cusp + m0⁻¹) * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by ring
      -- Apply `RealUnfoldingBridge.dyadic_geometric_telescoping`!
      have htele := RealUnfoldingBridge.dyadic_geometric_telescoping n₀ (α k) c₁
        (E_c1_fac * (Z + (Real.log φ.t) ^ (-2 : ℤ)))
        (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ)))
        (2 * (C_up * M_b + C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)))
        (2 * (C_cusp + m0⁻¹) * (Real.log φ.t) ^ (-(1 : ℝ) / 2))
        v (by positivity) (by positivity) (by positivity) (by positivity) hv0 hstep hc1_le htail
      have hlog2_half : (Real.log φ.t) ^ (-2 : ℤ) ≤ (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
      have hlog_eps_ge1 : 1 ≤ (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) :=
        Real.one_le_rpow hlog_ge1 (by positivity)
      have hZ_half_nn : 0 ≤ Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2) := by positivity
      calc |1 - α k|
          ≤ E_c1_fac * (Z + (Real.log φ.t) ^ (-2 : ℤ)) +
            4 * (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ))) +
            2 * (n₀ : ℝ) * (2 * (C_up * M_b + C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))) +
            2 * (C_cusp + m0⁻¹) * (Real.log φ.t) ^ (-(1 : ℝ) / 2) := htele
        _ ≤ E_c1_fac * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) +
            8 * C_up * M_b * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) +
            4 * K_n0 * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) * (C_up * M_b + C_um * M_b) *
              (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) +
            2 * (C_cusp + m0⁻¹) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
            have hA : E_c1_fac * (Z + (Real.log φ.t) ^ (-2 : ℤ)) ≤ E_c1_fac * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have hB : 4 * (2 * C_up * M_b * (Z + (Real.log φ.t) ^ (-2 : ℤ))) ≤
                8 * C_up * M_b * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
              have := mul_le_mul_of_nonneg_left (show Z + (Real.log φ.t) ^ (-2 : ℤ) ≤ Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2) by linarith)
                (show 0 ≤ 8 * C_up * M_b by positivity)
              linarith
            have hC : 2 * (n₀ : ℝ) * (2 * (C_up * M_b + C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2))) ≤
                4 * K_n0 * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) * (C_up * M_b + C_um * M_b) *
                  (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
              have := mul_le_mul_of_nonneg_right hn0_le_rpow
                (show 0 ≤ 4 * (C_up * M_b + C_um * M_b) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) by positivity)
              linarith
            have hD : 2 * (C_cusp + m0⁻¹) * (Real.log φ.t) ^ (-(1 : ℝ) / 2) ≤
                2 * (C_cusp + m0⁻¹) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
        _ ≤ (E_c1_fac + 8 * C_up * M_b + 4 * K_n0 * (C_up * M_b + C_um * M_b) + 2 * (C_cusp + m0⁻¹)) *
              (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
            have hnon_eps : (E_c1_fac + 8 * C_up * M_b + 2 * (C_cusp + m0⁻¹)) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) ≤
                (E_c1_fac + 8 * C_up * M_b + 2 * (C_cusp + m0⁻¹)) * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) *
                  (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
              have hpos_f : 0 ≤ (E_c1_fac + 8 * C_up * M_b + 2 * (C_cusp + m0⁻¹)) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by positivity
              have := mul_le_mul_of_nonneg_left hlog_eps_ge1 hpos_f
              linarith
            linarith
        _ ≤ C_anc * (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by
            dsimp only [C_anc]
            have : 0 ≤ (Real.log φ.t) ^ (etaParam ^ (2 : ℕ) / 80) * (Z + (Real.log φ.t) ^ (-(1 : ℝ) / 2)) := by positivity
            linarith
  · exact ⟨0, α, le_rfl, fun h => (hT h).elim, fun h => (hT h).elim, fun h => (hT h).elim⟩

/-! ### 6. Holomorphic Regime 3 Bridge (`holo_regime3_bridge`) -/

set_option maxHeartbeats 2400000 in
/-- **Holomorphic Regime 3 bridge (`holo_regime3_bridge`):**
    Satisfies the exact `h_holo_regime3` hypothesis of
    `RealAssemblyCore.all_four_main_theorems_from_bridges`, combining
    `HoloSieveEngine.prop_D_3_holo_shifted_conv_tight`, `RealPropLift.prop_4_1_lift`,
    `RealUnfoldingBridge.holo_unfold_from_lift`, and Lemma 7.2 dyadic scaling. -/
theorem holo_regime3_bridge (inp : PublishedAutomorphicInputs) :
    ∀ (K₁ : Set PhaseSpaceX), IsCompact K₁ →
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
                  (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3)) := by
  intro K₁ hK₁
  obtain ⟨L_sieve, C_sieve, hLs6, hCs_pos, hsieve⟩ :=
    HoloSieveEngine.prop_D_3_holo_shifted_conv_tight inp
  obtain ⟨R_K, c_K, C_K, C_lift, hR_K, hc_K, hcK_lt, hClift_pos, hprop41⟩ :=
    RealPropLift.prop_4_1_lift (K₁ ∪ RealUnfoldingBridge.K_shell) (hK₁.union RealUnfoldingBridge.isCompact_K_shell)
  obtain ⟨L_u1, C_u1, hLu1_6, hCu1_pos, hunf1⟩ :=
    RealUnfoldingBridge.holo_unfold_from_lift inp hc_K hcK_lt
  obtain ⟨R_b, c_b, C_b, M_b, βp, βm, Fp, Fm, hR_b, hc_b, hcb_lt, hMb_pos, hβp_cont, hβm_cont,
    hβp_supp, hβm_supp, hβp_sum, hβm_sum, hsum_X, _, hmode_p, hmode_m⟩ := dyadic_step_obs_package
  obtain ⟨L_up, C_up, hLup_6, hCup_pos, hunfp⟩ :=
    RealUnfoldingBridge.holo_unfold_from_lift inp (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 16)
  obtain ⟨L_um, C_um, hLum_6, hCum_pos, hunfm⟩ :=
    RealUnfoldingBridge.holo_unfold_from_lift inp hc_b hcb_lt
  obtain ⟨L_cusp, C_cusp, C_ll, hLcusp_6, hCcusp_pos, hCll_pos, hcusp⟩ :=
    RealUnfoldingBridge.holo_cusp_cutoff_bound inp
  obtain ⟨K_ll, hKll_pos, hKll⟩ := log_add_three_rpow_le hCll_pos (by norm_num : (0 : ℝ) < 1 / 6)
  let L₀ : ℕ := max (max (max L_sieve L_u1) (max L_up L_um)) (max L_cusp 100)
  have hL₀_6 : 6 ≤ L₀ := le_trans (by omega) ((le_max_right L_cusp 100).trans (le_max_right _ _))
  set m0 : ℝ := (mF RealUnfoldingBridge.anchor_v0_obs).re
  have hm0_pos : 0 < m0 := RealUnfoldingBridge.anchor_v0_mF_pos
  set N_anc : ℝ := 1 + normC RealUnfoldingBridge.K_shell 6 anchorNormObs
  have hNanc_pos : 0 < N_anc := lt_of_lt_of_le zero_lt_one (by dsimp [N_anc]; linarith [RealSpectralBridge.normC_nonneg RealUnfoldingBridge.K_shell 6 anchorNormObs])
  set C_c1_obs : ℝ := normC RealUnfoldingBridge.K_shell 6 RealUnfoldingBridge.shellC1_obs +
    ‖mF RealUnfoldingBridge.shellC1_obs‖ * normC RealUnfoldingBridge.K_shell 6 anchorNormObs
  have hCc1_nn : 0 ≤ C_c1_obs := by
    dsimp [C_c1_obs]
    exact add_nonneg (RealSpectralBridge.normC_nonneg _ _ _) (mul_nonneg (norm_nonneg _) (RealSpectralBridge.normC_nonneg _ _ _))
  set E_c1_fac : ℝ := 3 * C_u1 * C_lift * (C_c1_obs + 1)
  -- Explicit `log log ℓ` absorption constants into `(log ℓ)^{η²/40}`, `(log ℓ)^{1/15}`, and `(log ℓ)^{1/6}`!
  set K_eta : ℝ := (3 / (2 * Real.log 2)) * (etaParam ^ (2 : ℕ) / 40)⁻¹
  set K_15 : ℝ := (3 / (2 * Real.log 2)) * ((1 : ℝ) / 15)⁻¹
  set K_6 : ℝ := (3 / (2 * Real.log 2)) * ((1 : ℝ) / 6)⁻¹
  have hKeta_pos : 0 < K_eta := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < etaParam := by norm_num [etaParam]
    dsimp [K_eta]; positivity
  have hK15_pos : 0 < K_15 := by have : 0 < Real.log 2 := Real.log_pos (by norm_num); dsimp [K_15]; positivity
  have hK6_pos : 0 < K_6 := by have : 0 < Real.log 2 := Real.log_pos (by norm_num); dsimp [K_6]; positivity
  set C_unf : ℝ := 3 * C_u1 * C_lift * N_anc * (C_sieve + 1)
  set C_anc_holo : ℝ :=
    E_c1_fac * (C_sieve + 1) +
    8 * C_up * M_b * (C_sieve + 1) +
    4 * (C_up * M_b + C_um * M_b) * (C_sieve * max K_eta K_15 + K_6) +
    2 * (C_cusp * K_ll + m0⁻¹)
  set C_holo_small : ℝ := C_unf + C_anc_holo + 1
  have hChs_pos : 0 < C_holo_small := by positivity
  refine ⟨L₀, C_holo_small, hL₀_6, hChs_pos, ?_⟩
  intro f hℓ hL_small F d j hj hjd
  have hℓ_sieve : L_sieve ≤ f.ℓ := le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hℓ
  have hℓ_u1 : L_u1 ≤ f.ℓ := le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hℓ
  have hℓ_up : L_up ≤ f.ℓ := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hℓ
  have hℓ_um : L_um ≤ f.ℓ := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))) hℓ
  have hℓ_cusp : L_cusp ≤ f.ℓ := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hℓ
  have hℓ_100 : (100 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast le_trans ((le_max_right _ _).trans (le_max_right _ _)) hℓ
  have hlog_ge2 : 2 ≤ Real.log (f.ℓ : ℝ) := by
    have he2 : Real.exp 2 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 4 := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hp : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        have hhalf : Real.exp (1 / 2) ≤ 2 := by nlinarith only [this, hp, Real.exp_pos (1 / 2 : ℝ)]
        have h2 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
        nlinarith only [hhalf, h2, Real.exp_pos (1 / 2 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2, Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (f.ℓ : ℝ) := Real.log_le_log (Real.exp_pos 2) (by linarith)
  have hlog_pos : 0 < Real.log (f.ℓ : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (f.ℓ : ℝ) := by linarith
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  let Z_holo : ℝ := C_sieve * (inp.L_ad_holo f ^ (etaParam / 2) *
      (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40) +
    (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5))
  have hZ_nn : 0 ≤ Z_holo := by dsimp [Z_holo]; positivity
  have hZ_all : ∀ (m : ℕ) (h' : ℤ),
      let N : ℕ := 2 ^ m
      (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 →
      1 ≤ |h'| → (|h'| : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ 2 →
      (1 / ((N : ℝ) * inp.L_ad_holo f)) *
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h'),
          |f.heckeEig n * f.heckeEig ((n : ℤ) + h').toNat| ≤ Z_holo :=
    fun m h' hN1 hN2 hh1 hh2 => hsieve f (2 ^ m) h' hℓ_sieve hL_small hN1 hN2 hh1 hh2
  let E_target : ℝ := inp.L_ad_holo f ^ (etaParam / 2) *
      (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 20) +
    (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3)
  have hEt_nn : 0 ≤ E_target := by dsimp [E_target]; positivity
  have hZ_le_target : Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ (C_sieve + 1) * E_target := by
    have h1 : (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40) ≤
        (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by
        have : 0 < etaParam ^ (2 : ℕ) := by norm_num [etaParam]
        linarith)
    have h2 : (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) ≤ (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
    have h3 : (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
    have hZ_le : Z_holo ≤ C_sieve * E_target := by
      dsimp only [Z_holo, E_target]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2) hCs_pos.le
    have h4 : (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ E_target := h3.trans (le_add_of_nonneg_left (by positivity))
    linarith
  let α : ℝ :=
    (∫ x, ((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x)) ∂liouvilleMeasure).re / m0
  -- Step 1: Unfold `F_sub = F - mF(F) * anchorNormObs` at `q = 1, Y = 1`!
  let F_sub : SmoothCompactObs (K₁ ∪ RealUnfoldingBridge.K_shell) :=
    RealSpectralBridge.addObs (weakenObs F)
      (RealSpectralBridge.smulObs (-mF F) (weakenObsRight anchorNormObs))
  have hmF_sub : mF F_sub = 0 := by
    dsimp only [F_sub]; rw [mF_addObs, mF_smulObs]
    have h1 : mF (weakenObs (K₂ := RealUnfoldingBridge.K_shell) F) = mF F := rfl
    have h2 : mF (weakenObsRight (K₁ := K₁) anchorNormObs) = 1 := mF_anchorNormObs
    rw [h1, h2]; ring
  have hnormC_sub : normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 F_sub ≤ N_anc * normC K₁ 6 F := by
    dsimp only [F_sub, N_anc]
    have h1 := RealSpectralBridge.normC_addObs 6 (weakenObs (K₂ := RealUnfoldingBridge.K_shell) F)
      (RealSpectralBridge.smulObs (-mF F) (weakenObsRight (K₁ := K₁) anchorNormObs))
    have h2 := RealSpectralBridge.normC_smulObs (-mF F) 6 (weakenObsRight (K₁ := K₁) anchorNormObs)
    rw [normC_weakenObs] at h1
    rw [normC_weakenObsRight, norm_neg] at h2
    have hmF_le : ‖mF F‖ ≤ normC K₁ 6 F :=
      (RealCasimirBridge.mF_norm_le_normC_zero F).trans (RealSpectralBridge.normC_mono K₁ F (by omega))
    have h3 : ‖mF F‖ * normC RealUnfoldingBridge.K_shell 6 anchorNormObs ≤
        normC K₁ 6 F * normC RealUnfoldingBridge.K_shell 6 anchorNormObs :=
      mul_le_mul_of_nonneg_right hmF_le (RealSpectralBridge.normC_nonneg _ _ _)
    linarith
  obtain ⟨Q, hQ_cd, hQ_supp, hQ_sum, _, hβ0, _, hβ_bdd⟩ := hprop41 F_sub hmF_sub
  have hunf := hunf1 F_sub f Q R_K 1 1 Z_holo (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 F_sub) j d
    hR_K hℓ_u1 le_rfl hZ_nn (mul_nonneg hClift_pos.le (RealSpectralBridge.normC_nonneg _ _ _))
    (by rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 (by norm_num)))
    (Real.one_le_rpow hlog_ge1 (by norm_num))
    hj hjd hZ_all hQ_cd.continuous (by simpa [mul_one] using hQ_supp) hQ_sum
    (fun y hy1 _ => hβ0 d y (lt_of_lt_of_le (by linarith) hy1))
    (fun h y _ _ => by
      have h1 := hβ_bdd h d y; change ‖RealPropLift.liftFourierMode Q R_K h d y‖ ≤ _
      exact h1.trans (le_of_eq (by ring)))
  have hunf_clean : ‖paperInner (mulOp F_sub (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat)‖ ≤
      C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target := by
    have hlog32 : (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
    have hsum_le : (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (1 * 1) + (1 + (1 : ℝ)⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤
        3 * ((C_sieve + 1) * E_target) := by
      simp only [mul_one, div_one, inv_one]; linarith
    have hF_nn : 0 ≤ normC K₁ 6 F := RealSpectralBridge.normC_nonneg K₁ 6 F
    calc ‖paperInner (mulOp F_sub (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + d).toNat)‖
        ≤ C_u1 * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 F_sub) *
            ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (1 * 1) + (1 + (1 : ℝ)⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := hunf
      _ ≤ C_u1 * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * (C_lift * (N_anc * normC K₁ 6 F)) *
            (3 * ((C_sieve + 1) * E_target)) := by
          refine mul_le_mul ?_ hsum_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnormC_sub hClift_pos.le) (by positivity)
      _ = C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target := by dsimp [C_unf]; ring
  -- Step 2: Linearity of `paperInner (mulOp F_sub ...)`!
  let j' : ℕ := ((j : ℤ) + d).toNat
  have hlin : paperInner (mulOp F_sub (f.psiPlusL2 j)) (f.psiPlusL2 j') =
      paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 j') -
        mF F * paperInner (mulOp anchorNormObs (f.psiPlusL2 j)) (f.psiPlusL2 j') := by
    change paperInner (mulOp F_sub ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
        ((f.psiPlusFun_memLp j').toLp (f.psiPlusFun j')) =
      paperInner (mulOp F ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
        ((f.psiPlusFun_memLp j').toLp (f.psiPlusFun j')) -
      mF F * paperInner (mulOp anchorNormObs ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
        ((f.psiPlusFun_memLp j').toLp (f.psiPlusFun j'))
    rw [paperInner_mulOp_eq F_sub, paperInner_mulOp_eq F, paperInner_mulOp_eq anchorNormObs]
    have hint1 : Integrable (fun x => F.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j' x)) liouvilleMeasure := by
      have huv := (f.psiPlusFun_memLp j).integrable_mul (f.psiPlusFun_memLp j').star
      refine (huv.norm.const_mul (normC K₁ 0 F)).mono'
        ((F.continuous_toFun.mul (RealSpectralBridge.isSmoothOnX_continuous _ (f.psiPlusFun_smooth j))).mul
          (RealSpectralBridge.isSmoothOnX_continuous _ (f.psiPlusFun_smooth j')).star).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero F x) (norm_nonneg _))
    have hint2 : Integrable (fun x => (-mF F * anchorNormObs.toFun x) * f.psiPlusFun j x * star (f.psiPlusFun j' x)) liouvilleMeasure := by
      have huv := (f.psiPlusFun_memLp j).integrable_mul (f.psiPlusFun_memLp j').star
      refine (huv.norm.const_mul (‖-mF F‖ * normC RealUnfoldingBridge.K_shell 0 anchorNormObs)).mono'
        (((continuous_const.mul anchorNormObs.continuous_toFun).mul
          (RealSpectralBridge.isSmoothOnX_continuous _ (f.psiPlusFun_smooth j))).mul
          (RealSpectralBridge.isSmoothOnX_continuous _ (f.psiPlusFun_smooth j')).star).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [mul_assoc, norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (RealSpectralBridge.norm_toFun_le_normC_zero anchorNormObs x) (norm_nonneg _)) (norm_nonneg _))
    have hrew : (fun x => F_sub.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j' x)) =
        fun x => F.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j' x) +
          (-mF F * anchorNormObs.toFun x) * f.psiPlusFun j x * star (f.psiPlusFun j' x) := funext fun x => by
      dsimp only [F_sub, RealSpectralBridge.addObs, RealSpectralBridge.smulObs, weakenObs, weakenObsRight]; ring
    rw [hrew, integral_add hint1 hint2]
    have hrew2 : (fun x => (-mF F * anchorNormObs.toFun x) * f.psiPlusFun j x * star (f.psiPlusFun j' x)) =
        fun x => (-mF F) * (anchorNormObs.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j' x)) := funext fun _ => by ring
    rw [hrew2, integral_const_mul]; ring
  by_cases hd : d = 0
  · subst hd
    -- Step 3 (`d = 0`): Bound `|1 - α| ≤ C_anc_holo * E_target` via Lemma 7.2!
    have hj'_eq : j' = j := by dsimp [j']; simp
    have hanc_val : paperInner (mulOp anchorNormObs (f.psiPlusL2 j)) (f.psiPlusL2 j') = ((α : ℝ) : ℂ) := by
      rw [hj'_eq]
      change paperInner (mulOp anchorNormObs ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
        ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)) = _
      rw [paperInner_mulOp_eq anchorNormObs]
      have hrew : (fun x => anchorNormObs.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x)) =
          fun x => ((m0⁻¹ : ℝ) : ℂ) * (((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x))) := funext fun _ => by
        dsimp only [anchorNormObs, RealSpectralBridge.smulObs, RealUnfoldingBridge.anchor_v0_obs, m0]; ring
      rw [hrew, integral_const_mul]
      have him0 : (∫ x, ((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x)) ∂liouvilleMeasure).im = 0 :=
        integral_real_mul_star_im_zero RealPropLift.anchor_v0 (continuous_shellV 0)
          (B := 1) (fun x => by change |RealPropLift.shellV 0 x| ≤ 1; rw [abs_of_nonneg (shellV_nonneg_le_one 0 x).1]; exact (shellV_nonneg_le_one 0 x).2)
          (f.psiPlusFun_memLp j)
      apply Complex.ext
      · simp [α, div_eq_inv_mul]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [him0, mul_zero]
    have hα_bound : |1 - α| ≤ C_anc_holo * E_target := by
      set n₀ : ℕ := Nat.floor (Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) / Real.log 2)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32_ge1 : 1 ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hlog_ge1 (by norm_num)
      have harg_nn : 0 ≤ Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hlog32_ge1) hlog2_pos.le
      have h2n0_le : (2 : ℝ) ^ n₀ ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) := by
        have h1 : (n₀ : ℝ) ≤ Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) / Real.log 2 := Nat.floor_le harg_nn
        have h2 : (n₀ : ℝ) * Real.log 2 ≤ Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) := (le_div_iff₀ hlog2_pos).mp h1
        have h3 := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by positivity), show Real.exp ((n₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ n₀ by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]] at h3
        exact h3
      have h2n0_ge : (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) / 2 ≤ (2 : ℝ) ^ n₀ := by
        have h1 : Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) / Real.log 2 < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) < ((n₀ : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp h1
        have h3 := (Real.exp_lt_exp.mpr h2).le
        rw [Real.exp_log (by positivity), show Real.exp (((n₀ : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ n₀ by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num),
            Real.rpow_natCast, Real.rpow_one, mul_comm]] at h3
        linarith
      have hn0_rpow : ∀ ε : ℝ, 0 < ε → (n₀ : ℝ) ≤ ((3 / (2 * Real.log 2)) * ε⁻¹) * (Real.log (f.ℓ : ℝ)) ^ ε := by
        intro ε hε
        have h1 : (n₀ : ℝ) ≤ Real.log ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2)) / Real.log 2 := Nat.floor_le harg_nn
        rw [Real.log_rpow hlog_pos] at h1
        have h2 : (n₀ : ℝ) ≤ (3 / (2 * Real.log 2)) * Real.log (Real.log (f.ℓ : ℝ)) := by
          calc (n₀ : ℝ) ≤ (3 / 2 * Real.log (Real.log (f.ℓ : ℝ))) / Real.log 2 := h1
            _ = (3 / (2 * Real.log 2)) * Real.log (Real.log (f.ℓ : ℝ)) := by ring
        calc (n₀ : ℝ) ≤ (3 / (2 * Real.log 2)) * (ε⁻¹ * (Real.log (f.ℓ : ℝ)) ^ ε) :=
              h2.trans (mul_le_mul_of_nonneg_left (log_le_inv_mul_rpow hε hlog_pos) (by positivity))
          _ = _ := by ring
      let μ (h : PhaseSpaceX → ℝ) : ℝ :=
        (∫ x, ((h x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x)) ∂liouvilleMeasure).re
      let c₁ : ℝ := μ RealPropLift.shellC1 - α * ∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure
      let v : ℕ → ℝ := fun m => μ (RealPropLift.shellV m) - α * ∫ x, RealPropLift.shellV m x ∂liouvilleMeasure
      obtain ⟨hα0, hα_le, hv0, hpart_id⟩ := anchor_partition_identity (f.psiPlusFun_memLp j) (f.psiPlus_orthonormal.1 j) n₀
      -- Bound `|c₁|`:
      have hc1_le : |c₁| ≤ E_c1_fac * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := by
        let Gc1 : SmoothCompactObs (K₁ ∪ RealUnfoldingBridge.K_shell) :=
          RealSpectralBridge.addObs (weakenObsRight RealUnfoldingBridge.shellC1_obs)
            (RealSpectralBridge.smulObs (-mF RealUnfoldingBridge.shellC1_obs) (weakenObsRight anchorNormObs))
        have hmGc1 : mF Gc1 = 0 := by
          dsimp only [Gc1]; rw [mF_addObs, mF_smulObs]
          have h1 : mF (weakenObsRight (K₁ := K₁) RealUnfoldingBridge.shellC1_obs) = mF RealUnfoldingBridge.shellC1_obs := rfl
          have h2 : mF (weakenObsRight (K₁ := K₁) anchorNormObs) = 1 := mF_anchorNormObs
          rw [h1, h2]; ring
        have hnorm_Gc1 : normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 Gc1 ≤ C_c1_obs + 1 := by
          dsimp only [Gc1, C_c1_obs]
          have h1 := RealSpectralBridge.normC_addObs 6 (weakenObsRight (K₁ := K₁) RealUnfoldingBridge.shellC1_obs)
            (RealSpectralBridge.smulObs (-mF RealUnfoldingBridge.shellC1_obs) (weakenObsRight (K₁ := K₁) anchorNormObs))
          have h2 := RealSpectralBridge.normC_smulObs (-mF RealUnfoldingBridge.shellC1_obs) 6 (weakenObsRight (K₁ := K₁) anchorNormObs)
          rw [normC_weakenObsRight] at h1
          rw [normC_weakenObsRight, norm_neg] at h2
          linarith
        obtain ⟨Q, hQ_cd, hQ_supp, hQ_sum, _, hβ0, _, hβ_bdd⟩ := hprop41 Gc1 hmGc1
        have hunf_c1 := hunf1 Gc1 f Q R_K 1 1 Z_holo (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 Gc1) j 0
          hR_K hℓ_u1 le_rfl hZ_nn (mul_nonneg hClift_pos.le (RealSpectralBridge.normC_nonneg _ _ _))
          (by rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 (by norm_num)))
          (Real.one_le_rpow hlog_ge1 (by norm_num))
          hj (by omega) hZ_all hQ_cd.continuous (by simpa [mul_one] using hQ_supp) hQ_sum
          (fun y hy1 _ => hβ0 0 y (lt_of_lt_of_le (by linarith) hy1))
          (fun h y _ _ => by
            have h1 := hβ_bdd h 0 y; change ‖RealPropLift.liftFourierMode Q R_K h 0 y‖ ≤ _
            exact h1.trans (le_of_eq (by ring)))
        have hc1_eq : c₁ = (paperInner (mulOp Gc1 (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)).re := by
          simp only [add_zero, Int.toNat_natCast]
          change _ = (paperInner (mulOp Gc1 ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
            ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j))).re
          rw [paperInner_mulOp_eq Gc1]
          have hmC1_eq : mF RealUnfoldingBridge.shellC1_obs =
              (((∫ x, RealPropLift.shellC1 x ∂liouvilleMeasure) : ℝ) : ℂ) := by
            apply Complex.ext
            · rw [RealPhaseSpace.mF_re_eq_integral]; rfl
            · simpa using RealUnfoldingBridge.shellC1_mF_im_zero
          have hrew : (fun x => Gc1.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x)) =
              fun x => ((RealPropLift.shellC1 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x)) +
                ((-((∫ y, RealPropLift.shellC1 y ∂liouvilleMeasure : ℝ) : ℂ)) * ((m0⁻¹ : ℝ) : ℂ)) *
                  (((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x))) := funext fun x => by
            dsimp only [Gc1, RealSpectralBridge.addObs, RealSpectralBridge.smulObs, weakenObsRight, anchorNormObs, m0]
            rw [hmC1_eq]
            dsimp only [RealUnfoldingBridge.shellC1_obs, RealUnfoldingBridge.anchor_v0_obs]
            ring
          have hint1 : Integrable (fun x => ((RealPropLift.shellC1 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x))) liouvilleMeasure := by
            have hψ2 := (f.psiPlusFun_memLp j).integrable_mul (f.psiPlusFun_memLp j).star
            refine (hψ2.norm.const_mul (normC RealUnfoldingBridge.K_shell 0 RealUnfoldingBridge.shellC1_obs)).mono'
              (RealUnfoldingBridge.shellC1_obs.continuous_toFun.aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero RealUnfoldingBridge.shellC1_obs x) (norm_nonneg _))
          have hint2 : Integrable (fun x => ((RealPropLift.anchor_v0 x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x))) liouvilleMeasure := by
            have hψ2 := (f.psiPlusFun_memLp j).integrable_mul (f.psiPlusFun_memLp j).star
            refine (hψ2.norm.const_mul (normC RealUnfoldingBridge.K_shell 0 RealUnfoldingBridge.anchor_v0_obs)).mono'
              (RealUnfoldingBridge.anchor_v0_obs.continuous_toFun.aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero RealUnfoldingBridge.anchor_v0_obs x) (norm_nonneg _))
          rw [hrew, integral_add hint1 (hint2.const_mul _), integral_const_mul, Complex.add_re]
          have hcoef : (-((∫ y, RealPropLift.shellC1 y ∂liouvilleMeasure : ℝ) : ℂ) * ((m0⁻¹ : ℝ) : ℂ)) =
              ((-(∫ y, RealPropLift.shellC1 y ∂liouvilleMeasure) * m0⁻¹ : ℝ) : ℂ) := by push_cast; ring
          rw [hcoef, Complex.re_ofReal_mul]
          dsimp only [c₁, α, μ]; ring
        have hlog32 : (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        rw [hc1_eq]
        calc |(paperInner (mulOp Gc1 (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)).re|
            ≤ ‖paperInner (mulOp Gc1 (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)‖ := Complex.abs_re_le_norm _
          _ ≤ C_u1 * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * (C_lift * normC (K₁ ∪ RealUnfoldingBridge.K_shell) 6 Gc1) *
                ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (1 * 1) + (1 + (1 : ℝ)⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := hunf_c1
          _ ≤ C_u1 * 1 * (C_lift * (C_c1_obs + 1)) * (3 * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) := by
              simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one, div_one, inv_one]
              refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_Gc1 hClift_pos.le) hCu1_pos.le
          _ = E_c1_fac * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) := by dsimp [E_c1_fac]; ring
      -- Bound `|v (m + 1) - (1/2) * v m|` for `m < n₀`:
      have hstep : ∀ m < n₀, |v (m + 1) - (1 / 2 : ℝ) * v m| ≤
          (2 * C_up * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) / (2 : ℝ) ^ m +
          (2 * (C_up * M_b + C_um * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2))) := by
        intro m hm
        set q : ℝ := (2 : ℝ) ^ m
        have hq_ge1 : 1 ≤ q := one_le_pow₀ (by norm_num)
        have hq_pos : 0 < q := by positivity
        have hq_le : q ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm.le).trans h2n0_le
        have hq_inv_ge : (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) ≤ q⁻¹ := by
          have : (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) = ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2))⁻¹ := by
            rw [← Real.rpow_neg hlog_pos.le]; congr 1; ring
          rw [this]; exact inv_anti₀ hq_pos hq_le
        have hq_inv_le : q⁻¹ ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) :=
          (inv_le_one_of_one_le₀ hq_ge1).trans hlog32_ge1
        have hq_ge_lo : (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) ≤ q := by
          have h1 : (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) ≤ 1 := by
            rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlog_ge1 (by norm_num))
          exact h1.trans hq_ge1
        have hp_unf := hunfp (Fp m) f (βp m) q q 1 Z_holo M_b j 0 hq_pos hℓ_up le_rfl hZ_nn hMb_pos.le
          hq_ge_lo hq_le hj (by omega) hZ_all (hβp_cont m) (hβp_supp m) (hβp_sum m)
          (fun y hy1 hy2 => (hmode_p m 0 0 y).1 hy1 hy2)
          (fun h y hy1 hy2 => (hmode_p m h 0 y).2 hy1 hy2)
        have hm_unf := hunfm (Fm m) f (βm m) (R_b / q) q⁻¹ q Z_holo M_b j 0 (div_pos hR_b hq_pos) hℓ_um hq_ge1 hZ_nn hMb_pos.le
          hq_inv_ge hq_inv_le hj (by omega) hZ_all (hβm_cont m) (hβm_supp m) (hβm_sum m)
          (fun y hy1 hy2 => (hmode_m m 0 0 y).1 hy1 hy2)
          (fun h y hy1 hy2 => (hmode_m m h 0 y).2 hy1 hy2)
        have hv_diff : v (m + 1) - (1 / 2 : ℝ) * v m =
            (paperInner (mulOp (Fp m) (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat) +
              paperInner (mulOp (Fm m) (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)).re := by
          simp only [add_zero, Int.toNat_natCast]
          change _ = (paperInner (mulOp (Fp m) ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
            ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)) +
            paperInner (mulOp (Fm m) ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)))
            ((f.psiPlusFun_memLp j).toLp (f.psiPlusFun j))).re
          rw [paperInner_mulOp_eq (Fp m), paperInner_mulOp_eq (Fm m)]
          have hint_obs : ∀ F' : SmoothCompactObs Set.univ,
              Integrable (fun x => F'.toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x)) liouvilleMeasure := fun F' => by
            have hψ2 := (f.psiPlusFun_memLp j).integrable_mul (f.psiPlusFun_memLp j).star
            refine (hψ2.norm.const_mul (normC Set.univ 0 F')).mono'
              ((F'.continuous_toFun.aestronglyMeasurable.mul hψ2.aestronglyMeasurable).congr
                (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply, Pi.star_apply]; ring))
              (Filter.Eventually.of_forall fun x => by
                rw [mul_assoc, norm_mul]; exact mul_le_mul_of_nonneg_right (RealSpectralBridge.norm_toFun_le_normC_zero F' x) (norm_nonneg _))
          rw [← integral_add (hint_obs (Fp m)) (hint_obs (Fm m))]
          have hrew : (fun x => (Fp m).toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x) +
              (Fm m).toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x)) =
              fun x => ((RealPropLift.shellV (m + 1) x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x)) +
                (-((1 / 2 : ℝ) : ℂ)) * (((RealPropLift.shellV m x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x))) := funext fun x => by
            have hx := hsum_X m x
            calc (Fp m).toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x) + (Fm m).toFun x * f.psiPlusFun j x * star (f.psiPlusFun j x)
                = ((Fp m).toFun x + (Fm m).toFun x) * (f.psiPlusFun j x * star (f.psiPlusFun j x)) := by ring
              _ = ((RealPropLift.shellV (m + 1) x - (1 / 2 : ℝ) * RealPropLift.shellV m x : ℝ) : ℂ) *
                    (f.psiPlusFun j x * star (f.psiPlusFun j x)) := by rw [hx]
              _ = _ := by push_cast; ring
          have hint_v : ∀ r : ℕ, Integrable (fun x => ((RealPropLift.shellV r x : ℝ) : ℂ) * (f.psiPlusFun j x * star (f.psiPlusFun j x))) liouvilleMeasure := fun r => by
            have hψ2 := (f.psiPlusFun_memLp j).integrable_mul (f.psiPlusFun_memLp j).star
            refine hψ2.norm.mono' ((Complex.continuous_ofReal.comp (continuous_shellV r)).aestronglyMeasurable.mul hψ2.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shellV_nonneg_le_one r x).1]
                exact mul_le_of_le_one_left (norm_nonneg _) (shellV_nonneg_le_one r x).2)
          rw [hrew, integral_add (hint_v (m + 1)) ((hint_v m).const_mul _), integral_const_mul, Complex.add_re]
          rw [show (-((1 / 2 : ℝ) : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
          have hmv := integral_shellV_succ m
          have hαmv : α * (∫ x, RealPropLift.shellV (m + 1) x ∂liouvilleMeasure) -
              (1 / 2 : ℝ) * (α * ∫ x, RealPropLift.shellV m x ∂liouvilleMeasure) = 0 := by
            have := congr_arg (α * ·) hmv; linarith
          dsimp only [v, μ]; linarith
        have hlog32 : (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) := by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have hlog2_half : (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have hq_log2 : q * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
          calc q * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)
              ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) :=
                mul_le_mul_of_nonneg_right hq_le (by positivity)
            _ = (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2 + (-2 : ℝ)) := by
                rw [← Real.rpow_intCast, ← Real.rpow_add hlog_pos]; norm_num
            _ = (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by congr 1; norm_num
        rw [hv_diff]
        calc |(paperInner (mulOp (Fp m) (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat) +
                paperInner (mulOp (Fm m) (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)).re|
            ≤ ‖paperInner (mulOp (Fp m) (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)‖ +
                ‖paperInner (mulOp (Fm m) (f.psiPlusL2 j)) (f.psiPlusL2 ((j : ℤ) + 0).toNat)‖ :=
              (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
          _ ≤ C_up * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * M_b *
                ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (1 * q) + (1 + q⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) +
              C_um * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * M_b *
                ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / (q * q⁻¹) + (1 + q⁻¹⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) :=
              add_le_add hp_unf hm_unf
          _ ≤ (2 * C_up * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) / q +
              (2 * (C_up * M_b + C_um * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2))) := by
              simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one, one_mul, inv_inv,
                mul_inv_cancel₀ hq_pos.ne', div_one]
              have hqinv1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge1
              have h1 : C_up * M_b * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / q + (1 + q⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) ≤
                  (2 * C_up * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) / q +
                  2 * (C_up * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) := by
                have hA : C_up * M_b * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / q) ≤
                    (2 * C_up * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) / q := by
                  have hnn : 0 ≤ (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) / q := by positivity
                  have h' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith : Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) ≤ Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) hq_pos.le)
                    (mul_nonneg hCup_pos.le hMb_pos.le)
                  calc C_up * M_b * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / q)
                      ≤ C_up * M_b * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) / q) := h'
                    _ ≤ 2 * (C_up * M_b * ((Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) / q)) := by
                        linarith [mul_nonneg (mul_nonneg hCup_pos.le hMb_pos.le) hnn]
                    _ = _ := by ring
                have hB : C_up * M_b * ((1 + q⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) ≤
                    2 * (C_up * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) := by
                  have h' : (1 + q⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ 2 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
                    nlinarith only [hqinv1, hlog2_half, show (0 : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) by positivity]
                  have h'' := mul_le_mul_of_nonneg_left h' (mul_nonneg hCup_pos.le hMb_pos.le)
                  have hZ0 : 0 ≤ 2 * (C_up * M_b) * Z_holo := by positivity
                  linarith only [h'', hZ0]
                linarith only [hA, hB]
              have h2 : C_um * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) + (1 + q) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) ≤
                  2 * (C_um * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) := by
                have h3_half : (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) ≤ (1 / 2 : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
                  have h2_le : 2 ≤ (Real.log (f.ℓ : ℝ)) ^ ((5 : ℝ) / 2) := by
                    calc (2 : ℝ) ≤ Real.log (f.ℓ : ℝ) := hlog_ge2
                      _ = (Real.log (f.ℓ : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
                      _ ≤ (Real.log (f.ℓ : ℝ)) ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
                  have hprod : (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) * (Real.log (f.ℓ : ℝ)) ^ ((5 : ℝ) / 2) = (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
                    rw [← Real.rpow_intCast, ← Real.rpow_add hlog_pos]; congr 1; norm_num
                  nlinarith only [h2_le, hprod, show 0 ≤ (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) by positivity]
                have h2_half : (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤ (1 / 2 : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
                  have h2_le : 2 ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) := by
                    calc (2 : ℝ) ≤ Real.log (f.ℓ : ℝ) := hlog_ge2
                      _ = (Real.log (f.ℓ : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
                      _ ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
                  have hprod : (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) * (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) = (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) := by
                    rw [← Real.rpow_intCast, ← Real.rpow_add hlog_pos]; congr 1; norm_num
                  nlinarith only [h2_le, hprod, show 0 ≤ (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) by positivity]
                have hsp : (1 + q) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) = (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) + q * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) := by ring
                have h' : Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) + (1 + q) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ) ≤
                    2 * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) := by
                  linarith only [h3_half, h2_half, hq_log2, hsp, hZ_nn]
                calc C_um * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) + (1 + q) * (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))
                    ≤ C_um * M_b * (2 * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2))) :=
                      mul_le_mul_of_nonneg_left h' (mul_nonneg hCum_pos.le hMb_pos.le)
                  _ = _ := by ring
              linarith only [h1, h2]
      -- Tail bound from `holo_cusp_cutoff_bound` + `cuspCutoff_measure_bound` + `hKll`!
      have htail : |1 - α - (c₁ + ∑ m ∈ Finset.range n₀, v m)| ≤
          2 * (C_cusp * K_ll + m0⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
        rw [hpart_id]
        have hc_holo := hcusp f j n₀ hℓ_cusp hj
        have hc_meas := RealUnfoldingBridge.cuspCutoff_measure_bound n₀
        have h1 : |μ (RealPropLift.cuspCutoff n₀)| ≤
            C_cusp * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C_ll) / (2 : ℝ) ^ n₀ :=
          (Complex.abs_re_le_norm _).trans hc_holo
        have h2 : |α * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure| ≤ m0⁻¹ * (1 / (2 : ℝ) ^ n₀) := by
          rw [abs_mul, abs_of_nonneg hα0, abs_of_nonneg hc_meas.1]
          exact mul_le_mul hα_le hc_meas.2 hc_meas.1 (inv_nonneg.mpr hm0_pos.le)
        have hinv_n0 : 1 / (2 : ℝ) ^ n₀ ≤ 2 * (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) := by
          have hpos : (0 : ℝ) < (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) / 2 := by positivity
          have h := div_le_div_of_nonneg_left zero_le_one hpos h2n0_ge
          have heq : 1 / ((Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) / 2) = 2 * (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) := by
            rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hlog_pos.le]; ring
          rwa [heq] at h
        have hll_bd : (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C_ll ≤ K_ll * (Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 6) :=
          hKll (Real.log (f.ℓ : ℝ)) hlog_ge1
        have hterm1 : C_cusp * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C_ll) / (2 : ℝ) ^ n₀ ≤
            2 * (C_cusp * K_ll) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
          calc C_cusp * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C_ll) / (2 : ℝ) ^ n₀
              = C_cusp * (Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C_ll) * (1 / (2 : ℝ) ^ n₀) := by ring
            _ ≤ C_cusp * (Real.log (f.ℓ : ℝ) * (K_ll * (Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 6))) *
                  (2 * (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hll_bd hlog_pos.le) hCcusp_pos.le)
                  hinv_n0 (by positivity) (by positivity)
            _ = 2 * (C_cusp * K_ll) * (((Real.log (f.ℓ : ℝ)) ^ (1 : ℝ) * (Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 6)) *
                  (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
            _ = 2 * (C_cusp * K_ll) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
                rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]; congr 2; norm_num
        have hterm2 : m0⁻¹ * (1 / (2 : ℝ) ^ n₀) ≤ 2 * m0⁻¹ * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
          have : (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) ≤ (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
          have := mul_le_mul_of_nonneg_left (hinv_n0.trans (mul_le_mul_of_nonneg_left this zero_le_two)) (inv_nonneg.mpr hm0_pos.le)
          linarith
        calc |μ (RealPropLift.cuspCutoff n₀) - α * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure|
            ≤ |μ (RealPropLift.cuspCutoff n₀)| + |α * ∫ x, RealPropLift.cuspCutoff n₀ x ∂liouvilleMeasure| := abs_sub _ _
          _ ≤ _ := by linarith
      -- Apply `dyadic_geometric_telescoping` and absorb `n₀` cleanly into `E_target`!
      have htele := RealUnfoldingBridge.dyadic_geometric_telescoping n₀ α c₁
        (E_c1_fac * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)))
        (2 * C_up * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)))
        (2 * (C_up * M_b + C_um * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)))
        (2 * (C_cusp * K_ll + m0⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3))
        v (by positivity) (by positivity) (by positivity) (by positivity) hv0 hstep hc1_le htail
      have hn0_Z : (n₀ : ℝ) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) ≤
          (C_sieve * max K_eta K_15 + K_6) * E_target := by
        have h1 : (n₀ : ℝ) * (inp.L_ad_holo f ^ (etaParam / 2) *
              (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40)) ≤
            K_eta * (inp.L_ad_holo f ^ (etaParam / 2) *
              (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 20)) := by
          have he : 0 < etaParam ^ (2 : ℕ) / 40 := by norm_num [etaParam]
          calc (n₀ : ℝ) * (inp.L_ad_holo f ^ (etaParam / 2) *
                (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40))
              ≤ (K_eta * (Real.log (f.ℓ : ℝ)) ^ (etaParam ^ (2 : ℕ) / 40)) *
                  (inp.L_ad_holo f ^ (etaParam / 2) *
                    (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40)) :=
                mul_le_mul_of_nonneg_right (hn0_rpow _ he) (by positivity)
            _ = K_eta * (inp.L_ad_holo f ^ (etaParam / 2) *
                  ((Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40) *
                    (Real.log (f.ℓ : ℝ)) ^ (etaParam ^ (2 : ℕ) / 40))) := by ring
            _ = K_eta * (inp.L_ad_holo f ^ (etaParam / 2) *
                  (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 20)) := by
                rw [← Real.rpow_add hlog_pos]; congr 3; ring
        have h2 : (n₀ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) ≤ K_15 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
          calc (n₀ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5)
              ≤ (K_15 * (Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 15)) * (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right (hn0_rpow _ (by norm_num)) (by positivity)
            _ = K_15 * ((Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 15) * (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5)) := by ring
            _ = K_15 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
                rw [← Real.rpow_add hlog_pos]; congr 2; norm_num
        have h3 : (n₀ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) ≤ K_6 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
          calc (n₀ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)
              ≤ (K_6 * (Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 6)) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (hn0_rpow _ (by norm_num)) (by positivity)
            _ = K_6 * ((Real.log (f.ℓ : ℝ)) ^ ((1 : ℝ) / 6) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2)) := by ring
            _ = K_6 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := by
                rw [← Real.rpow_add hlog_pos]; congr 2; norm_num
        have hA : (n₀ : ℝ) * Z_holo ≤ (C_sieve * max K_eta K_15) * E_target := by
          have h1' : K_eta * (inp.L_ad_holo f ^ (etaParam / 2) *
                (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 20)) ≤
              max K_eta K_15 * (inp.L_ad_holo f ^ (etaParam / 2) *
                (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 20)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          have h2' : K_15 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) ≤
              max K_eta K_15 * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          dsimp only [Z_holo, E_target]
          have hsum := mul_le_mul_of_nonneg_left (add_le_add (h1.trans h1') (h2.trans h2')) hCs_pos.le
          linarith
        have hB : (n₀ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2) ≤ K_6 * E_target :=
          h3.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hK6_pos.le)
        linarith
      have htail_le : 2 * (C_cusp * K_ll + m0⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) ≤
          2 * (C_cusp * K_ll + m0⁻¹) * E_target :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
      calc |1 - α|
          ≤ E_c1_fac * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ)) +
            4 * (2 * C_up * M_b * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-2 : ℤ))) +
            2 * (n₀ : ℝ) * (2 * (C_up * M_b + C_um * M_b) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 2))) +
            2 * (C_cusp * K_ll + m0⁻¹) * (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) := htele
        _ ≤ E_c1_fac * ((C_sieve + 1) * E_target) +
            8 * C_up * M_b * ((C_sieve + 1) * E_target) +
            4 * (C_up * M_b + C_um * M_b) * ((C_sieve * max K_eta K_15 + K_6) * E_target) +
            2 * (C_cusp * K_ll + m0⁻¹) * E_target := by
            have h1 := mul_le_mul_of_nonneg_left hZ_le_target (show 0 ≤ E_c1_fac by positivity)
            have h2 := mul_le_mul_of_nonneg_left hZ_le_target (show 0 ≤ 8 * C_up * M_b by positivity)
            have h3 := mul_le_mul_of_nonneg_left hn0_Z (show 0 ≤ 4 * (C_up * M_b + C_um * M_b) by positivity)
            linarith
        _ = C_anc_holo * E_target := by dsimp [C_anc_holo]; ring
    -- Combine `hunf_clean` + `‖mF F‖ * |1 - α|`!
    rw [if_pos rfl]
    have hdiff : paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 j') - mF F =
        paperInner (mulOp F_sub (f.psiPlusL2 j)) (f.psiPlusL2 j') - mF F * (((1 - α : ℝ) : ℂ)) := by
      rw [hlin, hanc_val]; push_cast; ring
    have hmF_le : ‖mF F‖ ≤ normC K₁ 6 F :=
      (RealCasimirBridge.mF_norm_le_normC_zero F).trans (RealSpectralBridge.normC_mono K₁ F (by omega))
    change ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 j') - mF F‖ ≤ _
    rw [hdiff]
    calc ‖paperInner (mulOp F_sub (f.psiPlusL2 j)) (f.psiPlusL2 j') - mF F * (((1 - α : ℝ) : ℂ))‖
        ≤ ‖paperInner (mulOp F_sub (f.psiPlusL2 j)) (f.psiPlusL2 j')‖ + ‖mF F * (((1 - α : ℝ) : ℂ))‖ := norm_sub_le _ _
      _ ≤ C_unf * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target +
            normC K₁ 6 F * (C_anc_holo * E_target) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add hunf_clean (mul_le_mul hmF_le hα_bound (abs_nonneg _) (RealSpectralBridge.normC_nonneg _ _ _))
      _ ≤ C_holo_small * (1 + |((0 : ℤ) : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target := by
          simp only [Int.cast_zero, abs_zero, add_zero, one_zpow, mul_one]
          have hnn : 0 ≤ normC K₁ 6 F * E_target := mul_nonneg (RealSpectralBridge.normC_nonneg _ _ _) hEt_nn
          have hadd : C_unf * (normC K₁ 6 F * E_target) + C_anc_holo * (normC K₁ 6 F * E_target) ≤
              C_holo_small * (normC K₁ 6 F * E_target) := by
            dsimp only [C_holo_small]; linarith only [hnn]
          linarith only [hadd]
  · -- Step 3 (`d ≠ 0`): `anchorNormObs` is orthogonal by right-`K` weight!
    rw [if_neg hd, sub_zero]
    have hzero_anc : paperInner (mulOp anchorNormObs (f.psiPlusL2 j)) (f.psiPlusL2 j') = 0 :=
      paperInner_mulOp_weight_zero_eq_zero anchorNormObs anchorNormObs_hasWeight_zero
        (f.psiPlusFun_memLp j) (f.psiPlusFun_memLp j') (f.psiPlusFun_weight j) (f.psiPlusFun_weight j')
        (by dsimp [j']; omega)
    rw [hzero_anc, mul_zero, sub_zero] at hlin
    change ‖paperInner (mulOp F (f.psiPlusL2 j)) (f.psiPlusL2 j')‖ ≤ _
    rw [← hlin]
    refine hunf_clean.trans ?_
    have hnn : 0 ≤ (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target :=
      mul_nonneg (mul_nonneg (by positivity) (RealSpectralBridge.normC_nonneg _ _ _)) hEt_nn
    have hle : C_unf ≤ C_holo_small := by dsimp [C_holo_small]; linarith [show 0 ≤ C_anc_holo by positivity]
    calc C_unf * (1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target
        = C_unf * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target) := by ring
      _ ≤ C_holo_small * ((1 + |(d : ℝ)|) ^ (-2 : ℤ) * normC K₁ 6 F * E_target) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = _ := by ring

/-! ### 7. The Four Main Unconditional Theorems -/

/-- **Theorem 1.1:** Effective phase-space quantum unique ergodicity for Hecke–Maass forms. -/
theorem theorem_1_1_maass_phase_space_que :
    ∀ inp : PublishedAutomorphicInputs, Theorem_1_1_Stmt inp :=
  fun inp => (RealAssemblyCore.all_four_main_theorems_from_bridges inp
    (RealHaarMeasure.casimir_ibp_obs inp)
    (maass_regime3_bridge inp)
    (holo_regime3_bridge inp)).1

/-- **Theorem 1.2:** Effective microlocal lifts and Wigner distribution equidistribution. -/
theorem theorem_1_2_microlocal_lifts_and_wigner :
    ∀ inp : PublishedAutomorphicInputs, Theorem_1_2_Stmt inp :=
  fun inp => (RealAssemblyCore.all_four_main_theorems_from_bridges inp
    (RealHaarMeasure.casimir_ibp_obs inp)
    (maass_regime3_bridge inp)
    (holo_regime3_bridge inp)).2.1

/-- **Corollary 1.3:** Effective equidistribution on shrinking geodesic balls. -/
theorem corollary_1_3_shrinking_balls :
    ∀ inp : PublishedAutomorphicInputs, Corollary_1_3_Stmt inp :=
  fun inp => (RealAssemblyCore.all_four_main_theorems_from_bridges inp
    (RealHaarMeasure.casimir_ibp_obs inp)
    (maass_regime3_bridge inp)
    (holo_regime3_bridge inp)).2.2.1

/-- **Theorem 1.4:** Effective quantum unique ergodicity for holomorphic discrete series. -/
theorem theorem_1_4_holo_discrete_series_que :
    ∀ inp : PublishedAutomorphicInputs, Theorem_1_4_Stmt inp :=
  fun inp => (RealAssemblyCore.all_four_main_theorems_from_bridges inp
    (RealHaarMeasure.casimir_ibp_obs inp)
    (maass_regime3_bridge inp)
    (holo_regime3_bridge inp)).2.2.2

end EffectiveQUE.RealObjects
