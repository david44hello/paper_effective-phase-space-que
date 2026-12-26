-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule

/-!
# Base-Weight Holomorphic and Maass Fourier Expansions (Lemma 5.1(2) at `k = 0`, §9.2 eq. (9.5) at `j = 0`)

Proves both base-weight Fourier expansions directly inside Lean from the cited external theorems
(`bhm24_holo_petersson` = `[BHM24, eq. (23)]`, and `tho26_maass_fourier` = `[Tho26, eq. (2.2) & §4.2]`):
1. `holo_base_fourier_proved`: combines Mathlib's `UpperHalfPlane.hasSum_qExpansion` for `CuspForm`,
   `f.psiPlusFun_zero_eq`, `f.qCoeff_eq_hecke`, and `inp.bhm24_holo_petersson` (`√(π/3)` rescaling
   and phase selection).
2. `norm_sq_gamma_half_add_mul_I`: proves `‖Γ(1/2 + it)‖² = π / cosh(πt)` via Euler's reflection
   formula (`Complex.Gamma_mul_Gamma_one_sub`) and `Complex.Gamma_conj`.
3. `basset_fourier_integral`: proves Basset's Fourier integral
   `kirillovHat t 0 v = (2√π / Γ(1/2 + it)) (π|v|)^{it} K_{it}(2π|v|)` via the Gamma representation,
   Fubini with the Gaussian Fourier transform, change of variables `u = π|v| e^w`, integration by
   parts, and dominated convergence as `σ → 1/2⁺`.
4. `maass_base_fourier_proved`: deduces the base `k = 0` Kirillov–Fourier expansion with
   `‖C_φ‖² = π / (6 L(1, ad φ))` from `inp.tho26_maass_fourier`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealBaseFourier

open MeasureTheory Complex
open scoped BigOperators Real UpperHalfPlane ModularForm

/-! ## Part 1: Holomorphic base-weight Fourier expansion (`j = 0`, eq. (9.5)) -/

private lemma one_mem_levelOneGroup_strictPeriods : (1 : ℝ) ∈ levelOneGroup.strictPeriods := by
  have hSL : levelOneGroup = (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range := by
    ext g; simp [levelOneGroup, MonoidHom.mem_range]
  rw [hSL]
  exact one_mem_strictPeriods_SL

private lemma cuspForm_qExpansion_coeff_zero (f : HoloHeckeCuspForm) :
    (UpperHalfPlane.qExpansion 1 f.cuspForm).coeff 0 = 0 := by
  have h1 : (1 : ℝ) ∈ levelOneGroup.strictPeriods := one_mem_levelOneGroup_strictPeriods
  have : Fact (IsCusp OnePoint.infty levelOneGroup) :=
    ⟨levelOneGroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hlim1 : Filter.Tendsto f.cuspForm UpperHalfPlane.atImInfty
      (nhds ((UpperHalfPlane.qExpansion 1 f.cuspForm).coeff 0)) :=
    ModularFormClass.tendsto_atImInfty f.cuspForm one_pos h1
  have hlim2 : Filter.Tendsto f.cuspForm UpperHalfPlane.atImInfty (nhds 0) :=
    CuspFormClass.zero_at_infty f.cuspForm
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Holomorphic lowest-weight (`j = 0`) Fourier expansion (`eq. (9.5)`):**
    Proved from Mathlib's `UpperHalfPlane.hasSum_qExpansion` on `f.cuspForm`,
    `f.psiPlusFun_zero_eq`, `f.qCoeff_eq_hecke`, and the cited Petersson normalization
    `inp.bhm24_holo_petersson` (`[BHM24, eq. (23)]`). -/
theorem holo_base_fourier_proved (inp : PublishedAutomorphicInputs) (f : HoloHeckeCuspForm) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ (x y : ℝ) (hy : 0 < y),
      HasSum
        (fun n : ℕ =>
          if n = 0 then (0 : ℂ) else
            u * ((f.heckeEig n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
              (((Real.pi / Real.sqrt (6 * inp.L_ad_holo f) *
                Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) *
                (4 * Real.pi * (n : ℝ) * y) ^ f.ℓ *
                Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)))
        (f.psiPlusFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) := by
  set c₁ : ℂ := f.lift_scale * (UpperHalfPlane.qExpansion 1 f.cuspForm).coeff 1
  have hc₁_ne : c₁ ≠ 0 := mul_ne_zero f.lift_scale_ne_zero f.qCoeff_one_ne_zero
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁_ne
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * f.ℓ - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hpet := inp.bhm24_holo_petersson f
  have hnorm_sq : ‖c₁‖ ^ 2 =
      (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
        ((4 * Real.pi) ^ (2 * f.ℓ) / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) := by
    have hmul : ‖((Real.sqrt (3 / Real.pi) : ℝ) : ℂ) * c₁‖ ^ 2 = (3 / Real.pi) * ‖c₁‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hpet' : (3 / Real.pi) * ‖c₁‖ ^ 2 =
        (Real.pi / (2 * inp.L_ad_holo f)) *
          ((4 * Real.pi) ^ (2 * f.ℓ) / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) := by
      rw [← hmul]; simpa [c₁, mul_assoc] using hpet
    have h1 : (Real.pi / 3) * ((3 / Real.pi) * ‖c₁‖ ^ 2) = ‖c₁‖ ^ 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
    have h2 : (Real.pi / 3) * ((Real.pi / (2 * inp.L_ad_holo f)) *
        ((4 * Real.pi) ^ (2 * f.ℓ) / (Nat.factorial (2 * f.ℓ - 1) : ℝ))) =
        (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
          ((4 * Real.pi) ^ (2 * f.ℓ) / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) := by
      have hL : inp.L_ad_holo f ≠ 0 := hL_pos.ne'
      have hfac : (Nat.factorial (2 * f.ℓ - 1) : ℝ) ≠ 0 := hfac_pos.ne'
      field_simp; ring
    rw [← h1, hpet', h2]
  have hnorm_eq : ‖c₁‖ =
      (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
        Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) * (4 * Real.pi) ^ f.ℓ := by
    have hrhs_nn : 0 ≤ (Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
        Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) * (4 * Real.pi) ^ f.ℓ := by
      positivity
    have hsq_eq : ‖c₁‖ ^ 2 =
        ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
          Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) * (4 * Real.pi) ^ f.ℓ) ^ 2 := by
      rw [hnorm_sq]
      have h1 : ((Real.pi / Real.sqrt (6 * inp.L_ad_holo f)) *
          Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) * (4 * Real.pi) ^ f.ℓ) ^ 2 =
          (Real.pi ^ 2 / (Real.sqrt (6 * inp.L_ad_holo f)) ^ 2) *
          (Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ))) ^ 2 *
          ((4 * Real.pi) ^ f.ℓ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        ← pow_mul, mul_comm f.ℓ 2]
      ring
    nlinarith
  set u : ℂ := c₁ / ((‖c₁‖ : ℝ) : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc₁_pos.le, div_self hc₁_pos.ne']
  have hc₁_eq : c₁ = u * ((‖c₁‖ : ℝ) : ℂ) := by
    dsimp [u]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc₁_pos.ne')]
  refine ⟨u, hu_norm, fun x y hy => ?_⟩
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  have h1 : (1 : ℝ) ∈ levelOneGroup.strictPeriods := one_mem_levelOneGroup_strictPeriods
  have : Fact (IsCusp OnePoint.infty levelOneGroup) :=
    ⟨levelOneGroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hq : HasSum (fun n : ℕ =>
      (UpperHalfPlane.qExpansion 1 f.cuspForm).coeff n * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (f.cuspForm z) := by
    have := UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f.cuspForm h1)
      (ModularFormClass.holo f.cuspForm)
      (ModularFormClass.bdd_at_infty f.cuspForm) z
    simpa using this
  have hscaled := hq.mul_left (f.lift_scale * (((y : ℝ) ^ f.ℓ : ℝ) : ℂ))
  have hpsi0 : f.psiPlusFun 0 (projX (iwasawaRaw z 0)) =
      f.lift_scale * (((y : ℝ) ^ f.ℓ : ℝ) : ℂ) * f.cuspForm z := by
    have h0 := f.psiPlusFun_zero_eq z 0
    simpa [z] using h0
  rw [hpsi0]
  refine hscaled.congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [cuspForm_qExpansion_coeff_zero f]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [hn, ↓reduceIte]
    rw [f.qCoeff_eq_hecke n hn1]
    have hqpow : Function.Periodic.qParam 1 (z : ℂ) ^ n =
        ((Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I) := by
      unfold Function.Periodic.qParam
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hz_eq : (z : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [z]
      rw [hz_eq]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    have hrpow : (n : ℝ) ^ ((2 * (f.ℓ : ℝ) - 1) / 2) = (n : ℝ) ^ f.ℓ / Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_natCast (n : ℝ) f.ℓ, ← Real.rpow_sub hn_pos]
      congr 1; ring
    rw [hqpow, hrpow]
    have h4pi : (4 * Real.pi * (n : ℝ) * y) ^ f.ℓ =
        (4 * Real.pi) ^ f.ℓ * (n : ℝ) ^ f.ℓ * y ^ f.ℓ := by
      rw [← mul_pow, ← mul_pow]
    have hc1_sub : f.lift_scale * (UpperHalfPlane.qExpansion 1 f.cuspForm).coeff 1 =
        u * ((‖c₁‖ : ℝ) : ℂ) := hc₁_eq
    rw [h4pi]
    calc u * ((f.heckeEig n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (((Real.pi / Real.sqrt (6 * inp.L_ad_holo f) *
              Real.sqrt (1 / (Nat.factorial (2 * f.ℓ - 1) : ℝ)) *
              ((4 * Real.pi) ^ f.ℓ * (n : ℝ) ^ f.ℓ * y ^ f.ℓ) *
              Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
        = (u * ((‖c₁‖ : ℝ) : ℂ)) * (((y : ℝ) ^ f.ℓ : ℝ) : ℂ) *
            (((n : ℝ) ^ f.ℓ / Real.sqrt (n : ℝ) * f.heckeEig n : ℝ) : ℂ) *
            (((Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
          rw [hnorm_eq]; push_cast; ring
      _ = f.lift_scale * (((y : ℝ) ^ f.ℓ : ℝ) : ℂ) *
            ((UpperHalfPlane.qExpansion 1 f.cuspForm).coeff 1 *
              (((n : ℝ) ^ f.ℓ / Real.sqrt (n : ℝ) * f.heckeEig n : ℝ) : ℂ) *
              (((Real.exp (-(2 * Real.pi * (n : ℝ) * y)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) := by
          rw [← hc1_sub]; ring

/-! ## Part 2: Euler reflection formula `‖Γ(1/2 + it)‖² = π / cosh(πt)` -/

theorem norm_sq_gamma_half_add_mul_I (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have h1s : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [s] <;> ring
  have hprod : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    rw [← Complex.Gamma_conj, ← h1s]
    exact Complex.Gamma_mul_Gamma_one_sub s
  have hsin : Complex.sin ((Real.pi : ℂ) * s) = ((Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) * s = ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 := by
      dsimp [s]; push_cast; ring
    rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hnorm_c : ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hprod, hsin]
    push_cast; rfl
  exact Complex.ofReal_injective hnorm_c

lemma gamma_half_add_mul_I_ne_zero (t : ℝ) :
    Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have hsq := norm_sq_gamma_half_add_mul_I t
  rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
  have hpos : 0 < Real.pi / Real.cosh (Real.pi * t) := div_pos Real.pi_pos (Real.cosh_pos _)
  linarith

/-! ## Part 3: Basset's Fourier integral for `kirillovHat t 0 v` -/

private lemma cpow_ofReal_pos_eq_exp {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a : ℂ) ^ z) = Complex.exp (z * ((Real.log a : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha.le, mul_comm]

private lemma gamma_mul_cpow_neg_eq_integral {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    Complex.Gamma s * ((a : ℂ) ^ (-s)) =
      ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ (s - 1)) * Complex.exp (-((u * a : ℝ) : ℂ)) := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hexp_rw : (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * ((x : ℂ) ^ (s - 1))) =
      fun x : ℝ => Complex.exp (-(x : ℂ)) * ((x : ℂ) ^ (s - 1)) := by
    funext x; rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hexp_rw]
  have hsub : ∫ w in Set.Ioi (0 : ℝ), Complex.exp (-(w : ℂ)) * ((w : ℂ) ^ (s - 1)) =
      a • ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-((a * u : ℝ) : ℂ)) * (((a * u : ℝ) : ℂ) ^ (s - 1)) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun w : ℝ => Complex.exp (-(w : ℂ)) * ((w : ℂ) ^ (s - 1))) (0 : ℝ) ha
    simp only [mul_zero] at hcomp
    have hcomp' : a • ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-((a * u : ℝ) : ℂ)) * (((a * u : ℝ) : ℂ) ^ (s - 1)) =
        ∫ w in Set.Ioi (0 : ℝ), Complex.exp (-(w : ℂ)) * ((w : ℂ) ^ (s - 1)) := by
      have h1 := congrArg (fun z : ℂ => a • z) hcomp
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at h1
      exact h1
    exact hcomp'.symm
  have hcongr : ∫ u in Set.Ioi (0 : ℝ),
      Complex.exp (-((a * u : ℝ) : ℂ)) * (((a * u : ℝ) : ℂ) ^ (s - 1)) =
      ((a : ℂ) ^ (s - 1)) *
        ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ (s - 1)) * Complex.exp (-((u * a : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hmul_cpow : (((a * u : ℝ) : ℂ) ^ (s - 1)) =
        ((a : ℂ) ^ (s - 1)) * ((u : ℂ) ^ (s - 1)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hu_pos.le]
    rw [hmul_cpow, mul_comm a u]
    ring
  rw [hsub, hcongr]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_pow : ((a : ℂ) ^ (-s)) * ((a : ℂ) * ((a : ℂ) ^ (s - 1))) = 1 := by
    nth_rw 2 [← Complex.cpow_one (a : ℂ)]
    rw [← Complex.cpow_add _ _ ha_ne, ← Complex.cpow_add _ _ ha_ne]
    simp
  rw [Complex.real_smul]
  calc ((a : ℂ) * (((a : ℂ) ^ (s - 1)) *
          ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ (s - 1)) * Complex.exp (-((u * a : ℝ) : ℂ)))) *
          ((a : ℂ) ^ (-s))
      = (((a : ℂ) ^ (-s)) * ((a : ℂ) * ((a : ℂ) ^ (s - 1)))) *
          ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ (s - 1)) * Complex.exp (-((u * a : ℝ) : ℂ)) := by ring
    _ = ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ (s - 1)) * Complex.exp (-((u * a : ℝ) : ℂ)) := by
        rw [ha_pow, one_mul]

private lemma gaussian_fourier_real {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ∫ x : ℝ, Complex.exp (-((u : ℂ) * (x : ℂ) ^ 2) - 2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I) =
      ((Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 * v ^ 2 / u)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((u : ℂ)).re := by simpa using hu
  have hfg := fourierIntegral_gaussian (b := (u : ℂ)) hb (t := -(2 * Real.pi * v))
  have hfn : (fun x : ℝ =>
      Complex.exp (-((u : ℂ) * (x : ℂ) ^ 2) - 2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ => Complex.exp (Complex.I * -(2 * (Real.pi : ℂ) * (v : ℂ)) * (x : ℂ)) *
        Complex.exp (-(u : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    rw [← Complex.exp_add]
    congr 1; ring
  have hsqrt : ((Real.pi : ℂ) / (u : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / u) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hexp_eq : Complex.exp (-(-(2 * (Real.pi : ℂ) * (v : ℂ))) ^ 2 / (4 * (u : ℂ))) =
      ((Real.exp (-(Real.pi ^ 2 * v ^ 2 / u)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    push_cast; field_simp [hu_ne]; ring
  rw [hfn, hfg, hsqrt, hexp_eq, Complex.ofReal_mul]

private lemma integrable_exp_neg_abs : Integrable (fun w : ℝ => Real.exp (-|w|)) volume := by
  have h1 : IntegrableOn (fun w : ℝ => Real.exp (-|w|)) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun (fun w hw => ?_)
      measurableSet_Ioi
    simp [abs_of_pos (Set.mem_Ioi.mp hw)]
  have h2 : IntegrableOn (fun w : ℝ => Real.exp (-|w|)) (Set.Iic (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).congr_fun (fun w hw => ?_)
      measurableSet_Iic
    simp [abs_of_nonpos (Set.mem_Iic.mp hw)]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

private lemma integrable_exp_neg_cosh_add_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : ℝ => Real.exp (-(c * Real.cosh w) + |w|)) volume := by
  have hcont : Continuous (fun w : ℝ => Real.exp (-(c * Real.cosh w) + |w|)) := by fun_prop
  refine (integrable_exp_neg_abs.const_mul (Real.exp (4 / c))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcosh : Real.exp |w| / 2 ≤ Real.cosh w := by
    rw [Real.cosh_eq]
    by_cases hw : 0 ≤ w
    · rw [abs_of_nonneg hw]; linarith [Real.exp_pos (-w)]
    · rw [abs_of_neg (lt_of_not_ge hw)]; linarith [Real.exp_pos w]
  have hsq : |w| ^ 2 / 2 ≤ Real.exp |w| := by
    have h := Real.sum_le_exp_of_nonneg (abs_nonneg w) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    rw [sq_abs]
    linarith [abs_nonneg w]
  have hquad : 2 * |w| ≤ c * (|w| ^ 2 / 4) + 4 / c := by
    have hnn : 0 ≤ (c / 4) * (|w| - 4 / c) ^ 2 := by positivity
    have hne : c ≠ 0 := hc.ne'
    have hexp : (c / 4) * (|w| - 4 / c) ^ 2 = c * (|w| ^ 2 / 4) - 2 * |w| + 4 / c := by
      field_simp; ring
    linarith
  have hmul : c * (|w| ^ 2 / 4) ≤ c * Real.cosh w := by nlinarith
  linarith

private lemma hasDerivAt_one_add_sq_cpow (s : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s))
      (-2 * s * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s - 1)) x := by
  have hfn : (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s)) =
      fun y : ℝ => Complex.exp (-s * ((Real.log (1 + y ^ 2) : ℝ) : ℂ)) :=
    funext fun y => cpow_ofReal_pos_eq_exp (by positivity) (-s)
  rw [hfn]
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa [pow_one] using hasDerivAt_pow 2 x
    convert (hasDerivAt_const x (1 : ℝ)).add hp using 1
    ring
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2)) ((2 * x) / (1 + x ^ 2)) x :=
    h1.log hpos.ne'
  have hlogC : HasDerivAt (fun y : ℝ => ((Real.log (1 + y ^ 2) : ℝ) : ℂ))
      (((2 * x / (1 + x ^ 2) : ℝ) : ℂ)) x := hlog.ofReal_comp
  have hexp := (hlogC.const_mul (-s)).cexp
  convert hexp using 1
  rw [cpow_ofReal_pos_eq_exp hpos (-s - 1)]
  have hsub : Complex.exp ((-s - 1) * ((Real.log (1 + x ^ 2) : ℝ) : ℂ)) =
      Complex.exp (-s * ((Real.log (1 + x ^ 2) : ℝ) : ℂ)) * (((1 + x ^ 2 : ℝ) : ℂ)⁻¹) := by
    rw [sub_mul, one_mul, Complex.exp_sub, Complex.ofReal_log hpos.le,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr hpos.ne'), div_eq_mul_inv]
  rw [hsub]
  have hne : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast; field_simp [hne]

private lemma continuous_one_add_sq_cpow (z : ℂ) :
    Continuous (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ z) := by
  have hfn : (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ z) =
      fun y : ℝ => Complex.exp (z * ((Real.log (1 + y ^ 2) : ℝ) : ℂ)) :=
    funext fun y => cpow_ofReal_pos_eq_exp (by positivity) z
  rw [hfn]
  have hlog : Continuous (fun y : ℝ => Real.log (1 + y ^ 2)) :=
    (by fun_prop : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2)).log (fun y => by positivity)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlog))

private lemma kirillovG_zero_eq_cpow (t x : ℝ) :
    kirillovG t 0 x = ((1 + x ^ 2 : ℝ) : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold kirillovG
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [zpow_zero, mul_one, cpow_ofReal_pos_eq_exp hpos]
  have h1 : ((1 / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) =
      Complex.exp (-((1 / 2 : ℂ) * ((Real.log (1 + x ^ 2) : ℝ) : ℂ))) := by
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos,
      Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [h1, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma integrable_one_add_sq_rpow_neg {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-σ)) volume := by
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-σ)) :=
    Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity : (1 + x ^ 2) ≠ 0))
  have hdom : ∀ x : ℝ, ‖(1 + x ^ 2) ^ (-σ)‖ ≤
      (if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-(2 * σ))) := by
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    split_ifs with hx
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
    · have hgt : 1 < |x| := lt_of_not_ge hx
      have hpos : 0 < |x| := by linarith
      have hsq : |x| ^ (2 : ℕ) ≤ 1 + x ^ 2 := by rw [sq_abs]; linarith
      calc (1 + x ^ 2) ^ (-σ)
          ≤ (|x| ^ (2 : ℕ)) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (pow_pos hpos 2) hsq (by linarith)
        _ = |x| ^ (-(2 * σ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
  have hint_dom : Integrable (fun x : ℝ => if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-(2 * σ))) volume := by
    have hIcc : IntegrableOn (fun x : ℝ => if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-(2 * σ)))
        (Set.Icc (-1 : ℝ) 1) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).congr_fun (fun x hx => ?_)
        measurableSet_Icc
      exact (ite_eq_left (abs_le.mpr hx)).symm
    have hIoi : IntegrableOn (fun x : ℝ => if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-(2 * σ)))
        (Set.Ioi (1 : ℝ)) volume := by
      have hp : IntegrableOn (fun x : ℝ => x ^ (-(2 * σ))) (Set.Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      refine hp.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have h1 : 1 < x := Set.mem_Ioi.mp hx
      rw [abs_of_pos (by linarith), ite_eq_right (not_le.mpr h1)]
    have hIio : IntegrableOn (fun x : ℝ => if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-(2 * σ)))
        (Set.Iio (-1 : ℝ)) volume := by
      have h1 : IntegrableOn (fun x : ℝ => (-x) ^ (-(2 * σ))) (Set.Iio (-1 : ℝ)) volume := by
        have hcomp := (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * σ) < -1) one_pos).comp_neg
        have hpre : -Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
          ext x; simp [Set.mem_neg, lt_neg]
        rwa [hpre] at hcomp
      refine h1.congr_fun (fun x hx => ?_) measurableSet_Iio
      have hm : x < -1 := Set.mem_Iio.mp hx
      have habs : |x| = -x := abs_of_neg (by linarith)
      rw [habs, ite_eq_right (by linarith)]
    rw [← integrableOn_univ]
    have huniv : (Set.univ : Set ℝ) = (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) := by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
      by_cases h1 : x < -1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x ≤ 1
        · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
        · exact Or.inr (not_le.mp h2)
    rw [huniv]
    exact (hIio.union hIcc).union hIoi
  exact hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom)

private lemma norm_one_add_sq_cpow (σ t x : ℝ) :
    ‖((1 + x ^ 2 : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ = (1 + x ^ 2) ^ (-σ) := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

private lemma ibp_cpow_fourier {σ t v : ℝ} (hσ : 1 / 2 < σ) (hv : v ≠ 0) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let h : ℝ → ℂ := fun x => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s)
    ∫ x : ℝ, h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) =
      ((2 * Real.pi * (v : ℂ) * Complex.I)⁻¹) *
        ∫ x : ℝ, deriv h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) := by
  intro s h
  have hc_ne : (2 * Real.pi * (v : ℂ) * Complex.I) ≠ 0 := by
    have : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ‹_›) ‹_›) Complex.I_ne_zero
  let c : ℂ := -(2 * Real.pi * (v : ℂ) * Complex.I)⁻¹
  let F : ℝ → ℂ := fun x => h x * (c * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)))
  let F' : ℝ → ℂ := fun x =>
    deriv h x * (c * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) +
      h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))
  have hderiv_eq : ∀ x : ℝ, deriv h x = -2 * s * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s - 1) :=
    fun x => (hasDerivAt_one_add_sq_cpow s x).deriv
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x => by
    have hh : HasDerivAt h (deriv h x) x := by
      rw [hderiv_eq x]; exact hasDerivAt_one_add_sq_cpow s x
    have hexp : HasDerivAt (fun y : ℝ => c * Complex.exp (-(2 * Real.pi * (v : ℂ) * (y : ℂ) * Complex.I)))
        (Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) x := by
      have hlin : HasDerivAt (fun y : ℝ => -(2 * Real.pi * (v : ℂ) * (y : ℂ) * Complex.I))
          (-(2 * Real.pi * (v : ℂ) * Complex.I)) x := by
        have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have hmul := hid.const_mul (-(2 * Real.pi * (v : ℂ) * Complex.I))
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      have hcexp := hlin.cexp.const_mul c
      convert hcexp using 1
      dsimp only [c]
      calc Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))
          = 1 * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) := (one_mul _).symm
        _ = (-(2 * Real.pi * (v : ℂ) * Complex.I)⁻¹ * -(2 * Real.pi * (v : ℂ) * Complex.I)) *
              Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) := by
            rw [neg_mul_neg, inv_mul_cancel₀ hc_ne]
        _ = -(2 * Real.pi * (v : ℂ) * Complex.I)⁻¹ *
              (Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) *
                -(2 * Real.pi * (v : ℂ) * Complex.I)) := by ring
    exact hh.mul hexp
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := fun x => by
    have : -(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I) =
        ((-(2 * Real.pi * v * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hint1 : Integrable (fun x : ℝ => h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) volume := by
    have hcont : Continuous (fun x : ℝ => h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) :=
      (continuous_one_add_sq_cpow (-s)).mul (by fun_prop)
    refine (integrable_one_add_sq_rpow_neg hσ).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, hexp_norm, mul_one, norm_one_add_sq_cpow]
  have hint2 : Integrable (fun x : ℝ => deriv h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) volume := by
    have hcont : Continuous (fun x : ℝ => deriv h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) := by
      simp_rw [hderiv_eq]
      exact ((by fun_prop : Continuous (fun x : ℝ => -2 * s * (x : ℂ))).mul
        (continuous_one_add_sq_cpow (-s - 1))).mul (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul (2 * ‖s‖)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, hexp_norm, mul_one, hderiv_eq, norm_mul, norm_mul, norm_mul]
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hcp : ‖((1 + x ^ 2 : ℝ) : ℂ) ^ (-s - 1)‖ = (1 + x ^ 2) ^ (-(σ + 1)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp [s]; ring_nf
    rw [hcp, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hx_le : |x| * (1 + x ^ 2) ^ (-(σ + 1)) ≤ (1 + x ^ 2)⁻¹ := by
      have h1 : |x| ≤ (1 + x ^ 2) ^ ((1 / 2 : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]
        exact le_trans (by rw [Real.sqrt_sq_eq_abs]) (Real.sqrt_le_sqrt (by linarith))
      have h2 : (1 + x ^ 2) ^ (-(σ + 1)) ≤ (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
      calc |x| * (1 + x ^ 2) ^ (-(σ + 1))
          ≤ (1 + x ^ 2) ^ ((1 / 2 : ℝ)) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hpos.le _)
        _ = (1 + x ^ 2) ^ ((1 / 2 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hpos _ _).symm
        _ = (1 + x ^ 2)⁻¹ := by norm_num; rw [Real.rpow_neg_one]
    have hsnn : 0 ≤ 2 * ‖s‖ := by positivity
    calc 2 * ‖s‖ * |x| * (1 + x ^ 2) ^ (-(σ + 1))
        = (2 * ‖s‖) * (|x| * (1 + x ^ 2) ^ (-(σ + 1))) := by ring
      _ ≤ (2 * ‖s‖) * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hx_le hsnn
  have hintF' : Integrable F' volume := by
    have h2c : Integrable (fun x : ℝ => deriv h x * (c * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)))) volume := by
      simpa [mul_left_comm] using hint2.const_mul c
    exact h2c.add hint1
  have htend_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnormF : ∀ x : ℝ, ‖F x‖ = ‖c‖ * (1 + x ^ 2) ^ (-σ) := fun x => by
      dsimp only [F]
      rw [norm_mul, norm_mul, hexp_norm, mul_one, norm_one_add_sq_cpow, mul_comm]
    simp_rw [hnormF]
    have hpow : Filter.Tendsto (fun x : ℝ => (1 + x ^ 2) ^ (-σ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => 1 + x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop (by norm_num))
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp h1
    simpa using hpow.const_mul ‖c‖
  have htend_bot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnormF : ∀ x : ℝ, ‖F x‖ = ‖c‖ * (1 + x ^ 2) ^ (-σ) := fun x => by
      dsimp only [F]
      rw [norm_mul, norm_mul, hexp_norm, mul_one, norm_one_add_sq_cpow, mul_comm]
    simp_rw [hnormF]
    have hpow : Filter.Tendsto (fun x : ℝ => (1 + x ^ 2) ^ (-σ)) Filter.atBot (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => 1 + x ^ 2) Filter.atBot Filter.atTop := by
        have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atBot Filter.atTop := by
          have hneg : Filter.Tendsto (fun x : ℝ => -x) Filter.atBot Filter.atTop :=
            Filter.tendsto_neg_atBot_atTop
          have := (Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp hneg
          exact this.congr fun x => by simp [Function.comp_apply]
        exact Filter.tendsto_atTop_add_const_left Filter.atBot (1 : ℝ) hsq
      exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp h1
    simpa using hpow.const_mul ‖c‖
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hintF' htend_bot htend_top
  rw [sub_self] at hzero
  have h2c : Integrable (fun x : ℝ => deriv h x * (c * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)))) volume := by
    simpa [mul_left_comm] using hint2.const_mul c
  rw [MeasureTheory.integral_add h2c hint1] at hzero
  have hpull : ∫ x : ℝ, deriv h x * (c * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) =
      c * ∫ x : ℝ, deriv h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x; ring
  rw [hpull] at hzero
  have heq : ∫ x : ℝ, h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) =
      -(c * ∫ x : ℝ, deriv h x * Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) :=
    eq_neg_of_add_eq_zero_right hzero
  rw [heq]; dsimp only [c]; ring

private lemma basset_gt_half {σ t v : ℝ} (hσ : 1 / 2 < σ) (hv : v ≠ 0) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    Complex.Gamma s * ∫ x : ℝ, ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) *
        Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi * |v| : ℝ) : ℂ) ^ (s - 1 / 2) *
        ∫ w : ℝ, Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
          Complex.exp ((s - 1 / 2) * (w : ℂ)) := by
  intro s
  have hs_re : 0 < s.re := by simp [s]; linarith
  have hgam_eq : ∀ x : ℝ,
      Complex.Gamma s * (((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) =
        ∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) ^ (s - 1)) * Complex.exp (-((u * (1 + x ^ 2) : ℝ) : ℂ)) *
            Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) := fun x => by
    rw [← mul_assoc, gamma_mul_cpow_neg_eq_integral hs_re (by positivity : (0 : ℝ) < 1 + x ^ 2),
      ← MeasureTheory.integral_mul_const]
  rw [← MeasureTheory.integral_const_mul]
  simp_rw [hgam_eq]
  -- Fubini on `ℝ × Ioi 0`
  let F : ℝ × ℝ → ℂ := fun p =>
    ((p.2 : ℂ) ^ (s - 1)) * Complex.exp (-((p.2 * (1 + p.1 ^ 2) : ℝ) : ℂ)) *
      Complex.exp (-(2 * Real.pi * (v : ℂ) * (p.1 : ℂ) * Complex.I))
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := fun x => by
    have : -(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I) =
        ((-(2 * Real.pi * v * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hF_norm : ∀ x u : ℝ, 0 < u →
      ‖F (x, u)‖ = (u ^ (σ - 1) * Real.exp (-u)) * Real.exp (-u * x ^ 2) := fun x u hu => by
    dsimp only [F]
    rw [norm_mul, norm_mul, hexp_norm, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
    have hre : (s - 1).re = σ - 1 := by simp [s]
    have hre2 : (-((u * (1 + x ^ 2) : ℝ) : ℂ)).re = -u + (-u * x ^ 2) := by
      rw [Complex.neg_re, Complex.ofReal_re]; ring
    rw [hre, hre2, Real.exp_add]; ring
  have hF_aesm : AEStronglyMeasurable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hmeas_cpow : Measurable (fun p : ℝ × ℝ => ((p.2 : ℂ) ^ (s - 1))) :=
      (Complex.continuous_ofReal.measurable.comp measurable_snd).pow_const _
    have hmeas_rest : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-((p.2 * (1 + p.1 ^ 2) : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (p.1 : ℂ) * Complex.I))) := by fun_prop
    have hF_eq : F = fun p => ((p.2 : ℂ) ^ (s - 1)) *
        (Complex.exp (-((p.2 * (1 + p.1 ^ 2) : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (p.1 : ℂ) * Complex.I))) := by
      funext p; dsimp [F]; ring
    rw [hF_eq]
    exact (hmeas_cpow.mul hmeas_rest.measurable).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [MeasureTheory.integrable_prod_iff' hF_aesm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have hcont_x : Continuous (fun x : ℝ => F (x, u)) := by
        dsimp only [F]; fun_prop
      refine ((integrable_exp_neg_mul_sq hu_pos).const_mul (u ^ (σ - 1) * Real.exp (-u))).mono'
        hcont_x.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [hF_norm x u hu_pos]
    · have hgam_int : IntegrableOn (fun u : ℝ => Real.sqrt Real.pi * (Real.exp (-u) * u ^ ((σ - 1 / 2) - 1)))
          (Set.Ioi (0 : ℝ)) volume :=
        (Real.GammaIntegral_convergent (by linarith : 0 < σ - 1 / 2)).const_mul (Real.sqrt Real.pi)
      refine hgam_int.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hu_pos : 0 < u := hu
      have hfn_eq : (fun x : ℝ => ‖F (x, u)‖) =
          fun x : ℝ => (u ^ (σ - 1) * Real.exp (-u)) * Real.exp (-u * x ^ 2) :=
        funext fun x => hF_norm x u hu_pos
      rw [hfn_eq, MeasureTheory.integral_const_mul, integral_gaussian u]
      have hpow : u ^ (σ - 1) * Real.sqrt (Real.pi / u) =
          Real.sqrt Real.pi * u ^ ((σ - 1 / 2) - 1) := by
        rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow u,
          ← Real.rpow_neg hu_pos.le, mul_left_comm, ← Real.rpow_add hu_pos]
        congr 2; ring
      calc Real.sqrt Real.pi * (Real.exp (-u) * u ^ ((σ - 1 / 2) - 1))
          = Real.exp (-u) * (Real.sqrt Real.pi * u ^ ((σ - 1 / 2) - 1)) := by ring
        _ = Real.exp (-u) * (u ^ (σ - 1) * Real.sqrt (Real.pi / u)) := by rw [hpow]
        _ = u ^ (σ - 1) * Real.exp (-u) * Real.sqrt (Real.pi / u) := by ring
  have hswap := MeasureTheory.integral_integral_swap (f := fun x u => F (x, u)) hF_int
  change ∫ x : ℝ, ∫ u in Set.Ioi (0 : ℝ), F (x, u) = _
  rw [hswap]
  have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫ x : ℝ, F (x, u) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
          (((u : ℂ) ^ (s - 3 / 2)) * Complex.exp (-((u + Real.pi ^ 2 * v ^ 2 / u : ℝ) : ℂ))) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hpull : (fun x : ℝ => F (x, u)) =
        fun x : ℝ => (((u : ℂ) ^ (s - 1)) * Complex.exp (-(u : ℂ))) *
          Complex.exp (-((u : ℂ) * (x : ℂ) ^ 2) - 2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I) := by
      funext x; dsimp only [F]
      rw [mul_assoc ((u : ℂ) ^ (s - 1)), mul_assoc ((u : ℂ) ^ (s - 1)), ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hpull, MeasureTheory.integral_const_mul, gaussian_fourier_real hu_pos v]
    have hsqrt_div : ((Real.sqrt (Real.pi / u) : ℝ) : ℂ) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ((u : ℂ) ^ (-(1 / 2 : ℂ))) := by
      rw [Real.sqrt_div Real.pi_pos.le, Complex.ofReal_div, div_eq_mul_inv,
        Real.sqrt_eq_rpow u, Complex.ofReal_cpow hu_pos.le, ← Complex.cpow_neg]
      push_cast; rfl
    have hcp_comb : ((u : ℂ) ^ (s - 1)) * ((u : ℂ) ^ (-(1 / 2 : ℂ))) = (u : ℂ) ^ (s - 3 / 2) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne')]
      congr 1; ring
    have hexp_comb : Complex.exp (-(u : ℂ)) * ((Real.exp (-(Real.pi ^ 2 * v ^ 2 / u)) : ℝ) : ℂ) =
        Complex.exp (-((u + Real.pi ^ 2 * v ^ 2 / u : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.ofReal_mul, hsqrt_div]
    calc ((u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) *
            (((Real.sqrt Real.pi : ℝ) : ℂ) * (u : ℂ) ^ (-(1 / 2 : ℂ)) *
              ((Real.exp (-(Real.pi ^ 2 * v ^ 2 / u)) : ℝ) : ℂ))
        = ((Real.sqrt Real.pi : ℝ) : ℂ) *
            (((u : ℂ) ^ (s - 1) * (u : ℂ) ^ (-(1 / 2 : ℂ))) *
              (Complex.exp (-(u : ℂ)) * ((Real.exp (-(Real.pi ^ 2 * v ^ 2 / u)) : ℝ) : ℂ))) := by ring
      _ = ((Real.sqrt Real.pi : ℝ) : ℂ) *
            ((u : ℂ) ^ (s - 3 / 2) * Complex.exp (-((u + Real.pi ^ 2 * v ^ 2 / u : ℝ) : ℂ))) := by
          rw [hcp_comb, hexp_comb]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner, MeasureTheory.integral_const_mul]
  set c : ℝ := Real.pi * |v|
  have hc_pos : 0 < c := mul_pos Real.pi_pos (abs_pos.mpr hv)
  let φ : ℝ → ℝ := fun w => c * Real.exp w
  have himg : φ '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨w, rfl⟩; positivity
    · intro hu; exact ⟨Real.log (u / c), by rw [Real.exp_log (div_pos hu hc_pos)]; field_simp⟩
  have hinj : Set.InjOn φ Set.univ := fun w₁ _ w₂ _ h =>
    Real.exp_injective (mul_left_cancel₀ hc_pos.ne' h)
  have hderivφ : ∀ w ∈ Set.univ, HasDerivWithinAt φ (φ w) Set.univ w := fun w _ =>
    ((Real.hasDerivAt_exp w).const_mul c).hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderivφ hinj
    (fun u : ℝ => ((u : ℂ) ^ (s - 3 / 2)) * Complex.exp (-((u + Real.pi ^ 2 * v ^ 2 / u : ℝ) : ℂ)))
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov]
  have hterm : ∀ w : ℝ,
      |φ w| • (((φ w : ℂ) ^ (s - 3 / 2)) *
          Complex.exp (-((φ w + Real.pi ^ 2 * v ^ 2 / φ w : ℝ) : ℂ))) =
        ((c : ℂ) ^ (s - 1 / 2)) *
          (Complex.exp (-((2 * c * Real.cosh w : ℝ) : ℂ)) * Complex.exp ((s - 1 / 2) * (w : ℂ))) := by
    intro w
    have hφ_pos : 0 < φ w := mul_pos hc_pos (Real.exp_pos w)
    rw [abs_of_pos hφ_pos, Complex.real_smul]
    have hpow1 : ((φ w : ℂ)) * ((φ w : ℂ) ^ (s - 3 / 2)) = (φ w : ℂ) ^ (s - 1 / 2) := by
      have hne : (φ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ_pos.ne'
      nth_rw 1 [← Complex.cpow_one (φ w : ℂ)]
      rw [← Complex.cpow_add _ _ hne]; congr 1; ring
    have hpow2 : (φ w : ℂ) ^ (s - 1 / 2) = ((c : ℂ) ^ (s - 1 / 2)) * Complex.exp ((s - 1 / 2) * (w : ℂ)) := by
      dsimp only [φ]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc_pos.le (Real.exp_pos w).le,
        cpow_ofReal_pos_eq_exp (Real.exp_pos w), Real.log_exp]
    have hcosh : φ w + Real.pi ^ 2 * v ^ 2 / φ w = 2 * c * Real.cosh w := by
      have hcsq : Real.pi ^ 2 * v ^ 2 = c ^ 2 := by dsimp [c]; rw [mul_pow, sq_abs]
      rw [hcsq, Real.cosh_eq, Real.exp_neg]
      dsimp only [φ]
      have hne1 : c ≠ 0 := hc_pos.ne'
      have hne2 : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
      field_simp
    rw [← mul_assoc, hpow1, hpow2, hcosh]; ring
  simp_rw [hterm]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc]
  congr 1
  congr 1; funext w; dsimp only [c]; ring_nf

/-- **Basset's Fourier integral (Appendix B, eq. (B.6)):**
    `kirillovHat t 0 v = (2√π / Γ(1/2 + it)) * (π|v|)^{it} * K_{it}(2π|v|)` for `v ≠ 0`. -/
theorem basset_fourier_integral (t v : ℝ) (hv : v ≠ 0) :
    kirillovHat t 0 v =
      ((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I) *
        ((besselK t (2 * Real.pi * |v|) : ℝ) : ℂ) := by
  let s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let σ : ℕ → ℝ := fun n => 1 / 2 + 1 / ((n : ℝ) + 2)
  let sn : ℕ → ℂ := fun n => ((σ n : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hσ_gt : ∀ n, 1 / 2 < σ n := fun n => by
    dsimp [σ]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hσ_le : ∀ n, σ n ≤ 1 := fun n => by
    dsimp [σ]
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have hσ_lim : Filter.Tendsto σ Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hcomp := h.comp (Filter.tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n => ?_
      simp [Function.comp_apply, Nat.cast_add]; ring
    simpa [σ] using hinv.const_add (1 / 2 : ℝ)
  have hsn_lim : Filter.Tendsto sn Filter.atTop (nhds s₀) := by
    have hre : Filter.Tendsto (fun n : ℕ => ((σ n : ℝ) : ℂ)) Filter.atTop (nhds ((1 / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (1 / 2)).comp hσ_lim
    simpa [sn, s₀] using hre.add_const ((t : ℂ) * Complex.I)
  have hseq : ∀ n : ℕ,
      Complex.Gamma (sn n) * (((2 * Real.pi * (v : ℂ) * Complex.I)⁻¹) *
        ∫ x : ℝ, (-2 * sn n * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1)) *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi * |v| : ℝ) : ℂ) ^ (sn n - 1 / 2) *
        ∫ w : ℝ, Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
          Complex.exp ((sn n - 1 / 2) * (w : ℂ)) := fun n => by
    have h1 := basset_gt_half (t := t) (hσ_gt n) hv
    have h2 := ibp_cpow_fourier (t := t) (hσ_gt n) hv
    dsimp only at h1 h2
    have hderiv_eq : ∀ x : ℝ, deriv (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(((σ n : ℝ) : ℂ) + (t : ℂ) * Complex.I))) x =
        -2 * sn n * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1) :=
      fun x => (hasDerivAt_one_add_sq_cpow (sn n) x).deriv
    rw [h2] at h1
    simpa only [hderiv_eq] using h1
  have hLHS_lim : Filter.Tendsto (fun n : ℕ =>
      Complex.Gamma (sn n) * (((2 * Real.pi * (v : ℂ) * Complex.I)⁻¹) *
        ∫ x : ℝ, (-2 * sn n * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1)) *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))))
      Filter.atTop (nhds (Complex.Gamma s₀ * kirillovHat t 0 v)) := by
    have hgam_lim : Filter.Tendsto (fun n => Complex.Gamma (sn n)) Filter.atTop (nhds (Complex.Gamma s₀)) := by
      have hdiff : DifferentiableAt ℂ Complex.Gamma s₀ := by
        apply Complex.differentiableAt_Gamma
        intro m hm
        have hre : s₀.re = -(m : ℝ) := by rw [hm]; simp
        have hre2 : s₀.re = 1 / 2 := by simp [s₀]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact hdiff.continuousAt.tendsto.comp hsn_lim
    have hint_lim : Filter.Tendsto (fun n : ℕ =>
        ∫ x : ℝ, (-2 * sn n * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1)) *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)))
        Filter.atTop (nhds (∫ x : ℝ, deriv (kirillovG t 0) x *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)))) := by
      have hbound : Integrable (fun x : ℝ => (2 * (1 + |t|)) * (1 + x ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.const_mul _
      refine MeasureTheory.tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbound (fun n => ?_) ?_
      · exact (((by fun_prop : Continuous (fun x : ℝ => -2 * sn n * (x : ℂ))).mul
          (continuous_one_add_sq_cpow (-sn n - 1))).mul (by fun_prop)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x => ?_
        have hexp1 : ‖Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
          have : -(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I) =
              ((-(2 * Real.pi * v * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp1, mul_one, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs]
        have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
        have hcp : ‖((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1)‖ = (1 + x ^ 2) ^ (-(σ n + 1)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp [sn]; ring_nf
        have hsn_bd : ‖sn n‖ ≤ 1 + |t| := by
          dsimp only [sn]
          calc ‖((σ n : ℝ) : ℂ) + (t : ℂ) * Complex.I‖
              ≤ ‖((σ n : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |σ n| + |t| := by simp
            _ ≤ 1 + |t| := by rw [abs_of_pos (by linarith [hσ_gt n])]; linarith [hσ_le n]
        have hx_bd : |x| * (1 + x ^ 2) ^ (-(σ n + 1)) ≤ (1 + x ^ 2)⁻¹ := by
          have h1 : |x| ≤ (1 + x ^ 2) ^ ((1 / 2 : ℝ)) := by
            rw [← Real.sqrt_eq_rpow]
            exact le_trans (by rw [Real.sqrt_sq_eq_abs]) (Real.sqrt_le_sqrt (by linarith))
          have h2 : (1 + x ^ 2) ^ (-(σ n + 1)) ≤ (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith [hσ_gt n])
          calc |x| * (1 + x ^ 2) ^ (-(σ n + 1))
              ≤ (1 + x ^ 2) ^ ((1 / 2 : ℝ)) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul h1 h2 (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hpos.le _)
            _ = (1 + x ^ 2) ^ ((1 / 2 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hpos _ _).symm
            _ = (1 + x ^ 2)⁻¹ := by norm_num; rw [Real.rpow_neg_one]
        rw [hcp]
        calc 2 * ‖sn n‖ * |x| * (1 + x ^ 2) ^ (-(σ n + 1))
            = (2 * ‖sn n‖) * (|x| * (1 + x ^ 2) ^ (-(σ n + 1))) := by ring
          _ ≤ (2 * (1 + |t|)) * (1 + x ^ 2)⁻¹ :=
              mul_le_mul (by linarith) hx_bd (by positivity) (by positivity)
      · refine Filter.Eventually.of_forall fun x => ?_
        have hderiv0 : deriv (kirillovG t 0) x =
            -2 * s₀ * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s₀ - 1) := by
          have hfun : kirillovG t 0 = fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (-s₀) :=
            funext fun y => kirillovG_zero_eq_cpow t y
          rw [hfun]
          exact (hasDerivAt_one_add_sq_cpow s₀ x).deriv
        rw [hderiv0]
        have hcp_lim : Filter.Tendsto (fun n : ℕ => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1))
            Filter.atTop (nhds (((1 + x ^ 2 : ℝ) : ℂ) ^ (-s₀ - 1))) := by
          have hne : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          have hcont : Continuous (fun z : ℂ => ((1 + x ^ 2 : ℝ) : ℂ) ^ z) :=
            Continuous.const_cpow continuous_id (Or.inl hne)
          exact (hcont.tendsto _).comp (hsn_lim.neg.sub_const 1)
        exact (((hsn_lim.const_mul (-2)).mul_const (x : ℂ)).mul hcp_lim).mul_const _
    have hhat : kirillovHat t 0 v = ((2 * Real.pi * (v : ℂ) * Complex.I)⁻¹) *
        ∫ x : ℝ, deriv (kirillovG t 0) x *
          Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I)) := by
      unfold kirillovHat; simp [hv]
    rw [hhat]
    exact hgam_lim.mul (hint_lim.const_mul _)
  have hRHS_lim : Filter.Tendsto (fun n : ℕ =>
      ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi * |v| : ℝ) : ℂ) ^ (sn n - 1 / 2) *
        ∫ w : ℝ, Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
          Complex.exp ((sn n - 1 / 2) * (w : ℂ)))
      Filter.atTop (nhds (((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I) *
        ((besselK t (2 * Real.pi * |v|) : ℝ) : ℂ))) := by
    have hc_pos : 0 < Real.pi * |v| := mul_pos Real.pi_pos (abs_pos.mpr hv)
    have h2c_pos : 0 < 2 * Real.pi * |v| := by positivity
    have hpow_lim : Filter.Tendsto (fun n : ℕ => ((Real.pi * |v| : ℝ) : ℂ) ^ (sn n - 1 / 2))
        Filter.atTop (nhds (Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I))) := by
      have hne : ((Real.pi * |v| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hcont : Continuous (fun z : ℂ => ((Real.pi * |v| : ℝ) : ℂ) ^ z) :=
        Continuous.const_cpow continuous_id (Or.inl hne)
      have hlim := (hcont.tendsto _).comp (hsn_lim.sub_const (1 / 2 : ℂ))
      have heq : ((Real.pi * |v| : ℝ) : ℂ) ^ (s₀ - 1 / 2) =
          Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I) := by
        rw [cpow_ofReal_pos_eq_exp hc_pos]
        congr 1; dsimp [s₀]; ring
      rwa [heq] at hlim
    have hw_lim : Filter.Tendsto (fun n : ℕ =>
        ∫ w : ℝ, Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
          Complex.exp ((sn n - 1 / 2) * (w : ℂ)))
        Filter.atTop (nhds (∫ w : ℝ, Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
          Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))) := by
      have hbound := integrable_exp_neg_cosh_add_abs h2c_pos
      refine MeasureTheory.tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbound (fun n => ?_) ?_
      · exact (by fun_prop : Continuous _).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun w => ?_
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hre1 : (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)).re = -(2 * Real.pi * |v| * Real.cosh w) := by simp
        have hre2 : ((sn n - 1 / 2) * (w : ℂ)).re = (σ n - 1 / 2) * w := by simp [sn]
        rw [hre1, hre2]
        have hcoeff : 0 ≤ σ n - 1 / 2 := by linarith [hσ_gt n]
        have hcoeff1 : σ n - 1 / 2 ≤ 1 := by linarith [hσ_le n]
        have hmul : (σ n - 1 / 2) * w ≤ |w| :=
          (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hcoeff]; nlinarith [abs_nonneg w])
        linarith
      · refine Filter.Eventually.of_forall fun w => ?_
        have hlim_exp : Filter.Tendsto (fun n : ℕ => Complex.exp ((sn n - 1 / 2) * (w : ℂ)))
            Filter.atTop (nhds (Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))) := by
          have harg : Filter.Tendsto (fun n : ℕ => (sn n - 1 / 2) * (w : ℂ))
              Filter.atTop (nhds ((s₀ - 1 / 2) * (w : ℂ))) := (hsn_lim.sub_const _).mul_const _
          have heq : (s₀ - 1 / 2) * (w : ℂ) = (t : ℂ) * (w : ℂ) * Complex.I := by dsimp [s₀]; ring
          rw [heq] at harg
          exact (Complex.continuous_exp.tendsto _).comp harg
        exact hlim_exp.const_mul _
    have heval_bessel :
        ∫ w : ℝ, Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
          Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) =
        ((2 * besselK t (2 * Real.pi * |v|) : ℝ) : ℂ) := by
      have hdecomp : ∀ w : ℝ,
          Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) *
            Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) =
          ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.cos (t * w) : ℝ) : ℂ) +
            Complex.I * ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w) : ℝ) : ℂ) := by
        intro w
        have harg : (t : ℂ) * (w : ℂ) * Complex.I = ((t * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have hexp_re : Complex.exp (-((2 * Real.pi * |v| * Real.cosh w : ℝ) : ℂ)) =
            ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp, Complex.ofReal_neg]
        rw [harg, Complex.exp_mul_I, hexp_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      have hint_cos : Integrable (fun w : ℝ =>
          Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.cos (t * w)) volume := by
        refine (integrable_exp_neg_cosh_add_abs h2c_pos).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * |Real.cos (t * w)|
            ≤ Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
          _ ≤ Real.exp (-(2 * Real.pi * |v| * Real.cosh w) + |w|) := by
              rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith [abs_nonneg w])
      have hint_sin : Integrable (fun w : ℝ =>
          Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w)) volume := by
        refine (integrable_exp_neg_cosh_add_abs h2c_pos).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * |Real.sin (t * w)|
            ≤ Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
          _ ≤ Real.exp (-(2 * Real.pi * |v| * Real.cosh w) + |w|) := by
              rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith [abs_nonneg w])
      have hsin_zero : ∫ w : ℝ, Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w) = 0 := by
        let g : ℝ → ℝ := fun w => Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w)
        have hodd : ∫ w : ℝ, g w = ∫ w : ℝ, g (-w) := by
          have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            (f := Neg.neg) (f' := fun _ : ℝ => (-1 : ℝ)) MeasurableSet.univ
            (fun w _ => (hasDerivAt_neg w).hasDerivWithinAt)
            (fun _ _ _ _ h => neg_injective h) g
          have himg : (Neg.neg : ℝ → ℝ) '' Set.univ = Set.univ := by
            ext w; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨-w, neg_neg w⟩
          rw [himg, Measure.restrict_univ] at hcov
          simpa using hcov
        have hneg : (fun w : ℝ => g (-w)) = fun w : ℝ => -(g w) := by
          funext w; dsimp [g]; rw [Real.cosh_neg, mul_neg, Real.sin_neg]; ring
        rw [hneg, MeasureTheory.integral_neg] at hodd
        linarith
      simp_rw [hdecomp]
      have h1 : Integrable (fun w : ℝ =>
          ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.cos (t * w) : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hint_cos
      have h2 : Integrable (fun w : ℝ =>
          Complex.I * ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w) : ℝ) : ℂ)) volume :=
        (Complex.ofRealCLM.integrable_comp hint_sin).const_mul Complex.I
      rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul]
      have hre1 : (∫ w : ℝ, ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.cos (t * w) : ℝ) : ℂ)) =
          ((∫ w : ℝ, Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.cos (t * w) : ℝ) : ℂ) :=
        integral_ofReal
      have hre2 : (∫ w : ℝ, ((Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w) : ℝ) : ℂ)) =
          ((∫ w : ℝ, Real.exp (-(2 * Real.pi * |v| * Real.cosh w)) * Real.sin (t * w) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hre1, hre2, hsin_zero]
      unfold besselK
      push_cast; ring
    rw [heval_bessel] at hw_lim
    have hprod := (hpow_lim.const_mul ((Real.sqrt Real.pi : ℝ) : ℂ)).mul hw_lim
    convert hprod using 1
    push_cast; ring
  have hlim_eq : Complex.Gamma s₀ * kirillovHat t 0 v =
      ((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I) *
        ((besselK t (2 * Real.pi * |v|) : ℝ) : ℂ) := by
    have hRHS_lim' : Filter.Tendsto (fun n : ℕ =>
        Complex.Gamma (sn n) * (((2 * Real.pi * (v : ℂ) * Complex.I)⁻¹) *
          ∫ x : ℝ, (-2 * sn n * (x : ℂ) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-sn n - 1)) *
            Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))))
        Filter.atTop (nhds (((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I) *
          ((besselK t (2 * Real.pi * |v|) : ℝ) : ℂ))) := by
      simpa only [hseq] using hRHS_lim
    exact tendsto_nhds_unique hLHS_lim hRHS_lim'
  have hgam_ne : Complex.Gamma s₀ ≠ 0 := gamma_half_add_mul_I_ne_zero t
  change kirillovHat t 0 v =
    ((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
      Complex.exp ((t : ℂ) * ((Real.log (Real.pi * |v|) : ℝ) : ℂ) * Complex.I) *
      ((besselK t (2 * Real.pi * |v|) : ℝ) : ℂ)
  apply mul_left_cancel₀ hgam_ne
  rw [hlim_eq]
  field_simp [hgam_ne]

/-! ## Part 4: Maass base-weight (`k = 0`) Kirillov–Fourier expansion (Lemma 5.1(2)) -/

/-- **Maass base-weight (`k = 0`) Fourier expansion (Lemma 5.1(2) at `k = 0`, Appendix B eq. (B.6)):**
    Proved from the cited `[Tho26, eq. (2.2) & §4.2]` `K_{it}` expansion (`inp.tho26_maass_fourier`),
    `basset_fourier_integral`, and `norm_sq_gamma_half_add_mul_I`. -/
theorem maass_base_fourier_proved (inp : PublishedAutomorphicInputs) (φ : HeckeMaassForm) :
    ∃ C_φ : ℂ,
      ‖C_φ‖ ^ 2 = Real.pi / (6 * inp.L_ad_maass φ) ∧
      ∀ (x y : ℝ) (hy : 0 < y),
        HasSum
          (fun n : ℤ =>
            if n = 0 then (0 : ℂ) else
              ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
                (C_φ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
                  kirillovJ φ.t 0 ((n : ℝ) * y)) *
                Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
          (φ.psiFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) := by
  obtain ⟨ρ, hρ_sq, htho⟩ := inp.tho26_maass_fourier φ
  let s₀ : ℂ := (1 / 2 : ℂ) + (φ.t : ℂ) * Complex.I
  let C_φ : ℂ :=
    ρ * ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
      (Complex.Gamma s₀ / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
      Complex.exp (-((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I))
  have hC_sq : ‖C_φ‖ ^ 2 = Real.pi / (6 * inp.L_ad_maass φ) := by
    have hexp1 : ‖Complex.exp (-((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I))‖ = 1 := by
      have : -((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I) =
          ((-(φ.t * Real.log Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    dsimp only [C_φ]
    rw [norm_mul, norm_mul, norm_mul, hexp1, mul_one, norm_div,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le,
      hρ_sq, norm_sq_gamma_half_add_mul_I φ.t]
    have hcosh_ne : Real.cosh (Real.pi * φ.t) ≠ 0 := (Real.cosh_pos _).ne'
    have hL_ne : inp.L_ad_maass φ ≠ 0 := (inp.L_ad_maass_pos φ).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  refine ⟨C_φ, hC_sq, fun x y hy => ?_⟩
  have hscaled := (htho x y hy).mul_left ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ)
  have hscale_id : ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
      (((Real.sqrt (3 / Real.pi) : ℝ) : ℂ) * φ.psiFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))) =
      φ.psiFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    have h1 : Real.pi / 3 * (3 / Real.pi) = 1 := by field_simp
    rw [h1, Real.sqrt_one]; simp
  rw [hscale_id] at hscaled
  refine hscaled.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    set v : ℝ := (n : ℝ) * y
    have hv : v ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) hy.ne'
    have hv_abs : |v| = |(n : ℝ)| * y := by rw [abs_mul, abs_of_pos hy]
    have hJ : kirillovJ φ.t 0 v =
        ((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
          Complex.exp ((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I) *
          ((Real.sqrt |v| * besselK φ.t (2 * Real.pi * |v|) : ℝ) : ℂ) := by
      unfold kirillovJ
      rw [ite_eq_right hv, basset_fourier_integral φ.t v hv]
      have hlog : Real.log (Real.pi * |v|) = Real.log Real.pi + Real.log |v| :=
        Real.log_mul Real.pi_pos.ne' (abs_pos.mpr hv).ne'
      rw [hlog]
      have hexp_cancel :
          Complex.exp (-(φ.t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ.t : ℂ) * (((Real.log Real.pi + Real.log |v| : ℝ) : ℂ)) * Complex.I) =
          Complex.exp ((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      change ((Real.sqrt |v| : ℝ) : ℂ) *
          Complex.exp (-(φ.t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
            Complex.exp ((φ.t : ℂ) * (((Real.log Real.pi + Real.log |v| : ℝ) : ℂ)) * Complex.I) *
            ((besselK φ.t (2 * Real.pi * |v|) : ℝ) : ℂ)) = _
      calc ((Real.sqrt |v| : ℝ) : ℂ) *
              Complex.exp (-(φ.t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
                Complex.exp ((φ.t : ℂ) * (((Real.log Real.pi + Real.log |v| : ℝ) : ℂ)) * Complex.I) *
                ((besselK φ.t (2 * Real.pi * |v|) : ℝ) : ℂ))
          = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
              (Complex.exp (-(φ.t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((φ.t : ℂ) * (((Real.log Real.pi + Real.log |v| : ℝ) : ℂ)) * Complex.I)) *
              (((Real.sqrt |v| : ℝ) : ℂ) * ((besselK φ.t (2 * Real.pi * |v|) : ℝ) : ℂ)) := by ring
        _ = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
              Complex.exp ((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I) *
              ((Real.sqrt |v| * besselK φ.t (2 * Real.pi * |v|) : ℝ) : ℂ) := by
            rw [hexp_cancel, Complex.ofReal_mul (Real.sqrt |v|)]
    have hCJ : C_φ * kirillovJ φ.t 0 v =
        2 * ρ * ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
          ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ) := by
      rw [hJ]
      have hgam_ne : Complex.Gamma s₀ ≠ 0 := gamma_half_add_mul_I_ne_zero φ.t
      have hsq_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hexp_one :
          Complex.exp (-((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      dsimp only [C_φ]
      rw [hv_abs, show 2 * Real.pi * (|(n : ℝ)| * y) = 2 * Real.pi * |(n : ℝ)| * y by ring]
      calc (ρ * ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
              (Complex.Gamma s₀ / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
              Complex.exp (-((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I))) *
            (((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀ *
              Complex.exp ((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I) *
              ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ))
          = ρ * ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
              ((Complex.Gamma s₀ / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                (((2 * Real.sqrt Real.pi : ℝ) : ℂ) / Complex.Gamma s₀)) *
              (Complex.exp (-((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((φ.t : ℂ) * ((Real.log Real.pi : ℝ) : ℂ) * Complex.I)) *
              ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ) := by ring
        _ = 2 * ρ * ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
              ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ) := by
            rw [hexp_one, mul_one]
            push_cast
            field_simp [hgam_ne, hsq_ne]
    symm
    calc ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
            (((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
              (2 * ρ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
                ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
        = ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
            ((2 * ρ * ((Real.sqrt (Real.pi / 3) : ℝ) : ℂ) *
              ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ)) *
              (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I) := by ring
      _ = ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
            (C_φ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
              kirillovJ φ.t 0 v) *
            Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I) := by
          rw [← hCJ]; ring

end EffectiveQUE.RealObjects.RealBaseFourier
