-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.KirillovPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Oscillatory strip estimate

On each of the two intervals away from stationarity, divide the amplitude
by the exact phase derivative. The derivative of this quotient admits an
elementary integrable majorant with a rational primitive. This avoids a
further partition at the roots of the second derivative.
-/

noncomputable section
namespace EffectiveQUE.Kirillov
open MeasureTheory Set Complex

private def den (t : ℝ) (k : ℤ) (v x : ℝ) :=
  (k:ℝ)-t*x-Real.pi*v*(1+x^2)

private def amp (t : ℝ) (k : ℤ) (v x : ℝ) :=
  Real.sqrt (1+x^2)/(2*den t k v x)

private def ampD (t : ℝ) (k : ℤ) (v x : ℝ) :=
  (x / Real.sqrt (1+x^2)) / (2*den t k v x) +
  Real.sqrt (1+x^2) * (t+2*Real.pi*v*x) / (2*(den t k v x)^2)

private def major (t : ℝ) (k : ℤ) (M B x : ℝ) :=
  5*x/B + 4*M/((k:ℝ)-t*x)

private def majorD (t : ℝ) (k : ℤ) (M B x : ℝ) :=
  5/B + 4*M*t/((k:ℝ)-t*x)^2

private theorem den_aux {M B v x : ℝ} (hM : 10 ≤ M) (hv : |v| * M^4 ≤ B)
    (hx : |x| ≤ M) :
    |Real.pi*v*(1+x^2)| ≤ B/2 ∧ |2*Real.pi*v*x| ≤ B/M := by
  have mp : 0 < M := by linarith
  have h1 : |Real.pi * v| ≤ 4*|v| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg _)
  have h2 : 1+x^2 ≤ 2*M^2 := by
    nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]
  have h3 : 16*M^2 ≤ M^4 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 16 ≤ M^2 by nlinarith) (sq_nonneg M)]
  have h4 := (mul_le_mul_of_nonneg_left h3 (abs_nonneg v)).trans hv
  constructor
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 1+x^2)]
    linarith only [h4, mul_le_mul h1 h2 (by positivity) (by positivity)]
  · rw [le_div_iff₀ mp, mul_assoc 2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
      hx (abs_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h mp.le, h4, show 0 ≤ |v| * M^2 by positivity]

private theorem den_lower {t M B v x : ℝ} {k : ℤ} (hM : 10 ≤ M) (hv : |v| * M^4 ≤ B)
    (hx : |x| ≤ M) (hb : B ≤ |(k:ℝ)-t*x|) : |(k:ℝ)-t*x| ≤ 2*|den t k v x| := by
  have h := (den_aux hM hv hx).1
  have hh := abs_add_le (den t k v x) (Real.pi*v*(1+x^2))
  unfold den at *
  rw [sub_add_cancel] at hh
  linarith

private theorem amp_est {t M B v x : ℝ} {k : ℤ}
    (ht : 0 < t) (hM : 10 ≤ M) (bp : 0 < B) (hv : |v| * M^4 ≤ B)
    (hx : |x| ≤ M) (hb : B ≤ |(k:ℝ)-t*x|) :
    |amp t k v x| ≤ 2*M/B ∧ |major t k M B x| ≤ 9*M/B ∧
      |ampD t k v x| ≤ majorD t k M B x := by
  let u := (k:ℝ)-t*x
  let D := den t k v x
  let R := Real.sqrt (1+x^2)
  have mp : 0 < M := by linarith
  have rp : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have ur : 0 < |u| := bp.trans_le hb
  have rlo : |x| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have rhi : R ≤ 2*M :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]⟩
  have dd : |u| ≤ 2*|D| := den_lower hM hv hx hb
  have db := hb.trans dd
  have dp : 0 < 2 * |D| := bp.trans_le db
  have up : 0 < u^2 := sq_pos_of_ne_zero (abs_pos.mp ur)
  have ds : u^2 ≤ 4*D^2 := by
    have aux := pow_le_pow_left₀ ur.le dd 2
    rw [sq_abs, mul_pow, sq_abs] at aux
    linarith
  have ddp : 0 < 2*D^2 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · unfold amp
    rw [abs_div, abs_of_pos rp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div₀ (by positivity) rhi bp db
  · unfold major
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5),
      abs_of_pos bp, abs_of_pos (by positivity : 0 < 4*M)]
    have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
      (by norm_num : (0:ℝ) ≤ 5)) bp.le
    have b := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*M) bp hb
    exact (add_le_add a b).trans (le_of_eq (by ring))
  · have h1 : |(x/R)/(2*D)| ≤ 1/B := by
      rw [abs_div, abs_div, abs_of_pos rp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div₀ zero_le_one ((div_le_one rp).mpr rlo) bp db
    have h2 : |t+2*Real.pi*v*x| ≤ t+B/M :=
      (abs_add_le _ _).trans (add_le_add (abs_of_pos ht).le (den_aux hM hv hx).2)
    have h3 : |R*(t+2*Real.pi*v*x)/(2*D^2)| ≤ 4*M*t/u^2 + 4/B := by
      rw [abs_div, abs_mul, abs_of_pos rp, abs_of_pos ddp]
      have h4 : B^2 ≤ u^2 := by simpa using pow_le_pow_left₀ bp.le hb 2
      calc
        _ ≤ (2*M*t+2*B)/(u^2/2) := by
          apply div_le_div₀ (by positivity) _ (by positivity) (by linarith only [ds])
          apply le_trans (mul_le_mul rhi h2 (abs_nonneg _) (by positivity))
          apply le_of_eq
          field_simp
        _ = 4*M*t/u^2 + 4*B/u^2 := by field_simp; ring
        _ ≤ _ := add_le_add le_rfl ((div_le_div_iff₀ up bp).mpr (by linarith only [h4]))
    unfold ampD majorD
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add h1 h3)
    unfold u
    exact le_of_eq (by ring)


private def wave (t : ℝ) (k : ℤ) (v x : ℝ) :=
  (-1 : ℂ)^k * exp (I * (kirillovPhase t k v x:ℂ))

private def osc (t : ℝ) (k : ℤ) (v x : ℝ) :=
  kirillovG t k x * exp (-2 * Real.pi * I * (v:ℂ) * (x:ℂ))

private theorem wave_norm (t : ℝ) (k : ℤ) (v x : ℝ) : ‖wave t k v x‖ = 1 := by
  unfold wave
  rw [mul_comm I, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    norm_exp_ofReal_mul_I, one_mul]

private theorem deriv_amp (t : ℝ) (k : ℤ) (v x : ℝ) (hd : den t k v x ≠ 0) :
    HasDerivAt (amp t k v) (ampD t k v x) x := by
  have hx : 0 < 1+x^2 := by positivity
  have dx := (hasDerivAt_id' x)
  have q := ((dx.pow 2).const_add 1)
  have h : HasDerivAt (den t k v) (-(t+2*Real.pi*v*x)) x := by
    convert ((dx.const_mul t).const_sub (k:ℝ)).fun_sub (q.const_mul (Real.pi*v)) using 1
    · rfl
    · dsimp; ring
  have hs := Real.sqrt_pos.mpr hx
  convert (q.sqrt hx.ne').fun_div (h.const_mul 2) (by dsimp; exact mul_ne_zero (by norm_num) hd)
    using 1
  · rfl
  · dsimp
    unfold ampD
    field_simp
    ring

private theorem deriv_major (t : ℝ) (k : ℤ) (M B x : ℝ) (hu : (k:ℝ)-t*x ≠ 0) :
    HasDerivAt (major t k M B) (majorD t k M B x) x := by
  have dx := hasDerivAt_id' x
  convert ((dx.const_mul 5).div_const B).fun_add
    ((hasDerivAt_const x (4*M)).fun_div ((dx.const_mul t).const_sub (k:ℝ)) hu) using 1
  · rfl
  · unfold majorD; ring

private def boundary (t : ℝ) (k : ℤ) (v x : ℝ) : ℂ :=
  (-I * (amp t k v x:ℂ))*wave t k v x

private def err (t : ℝ) (k : ℤ) (v x : ℝ) : ℂ :=
  (-I * (ampD t k v x:ℂ))*wave t k v x

private theorem deriv_boundary (t : ℝ) (k : ℤ) (v x : ℝ) (hd : den t k v x ≠ 0) :
    HasDerivAt (boundary t k v) (err t k v x + osc t k v x) x := by
  let c := 2*((k:ℝ)-t*x)/(1+x^2)-2*Real.pi*v
  have hp : HasDerivAt (wave t k v) (wave t k v x * (I * (c:ℂ))) x := by
    convert (((phase_deriv t k v x).ofReal_comp.const_mul I).cexp).const_mul ((-1:ℂ)^k) using 1
    · rfl
    · unfold wave c; ring
  have hx : 0 < 1+x^2 := by positivity
  have hs := Real.sqrt_pos.mpr hx
  have key : amp t k v x * c = 1/Real.sqrt (1+x^2) := by
    have h : c = 2*den t k v x/(1+x^2) := by unfold c den; field_simp
    unfold amp
    rw [h]
    field_simp
    linarith only [Real.sq_sqrt hx.le]
  have eq : osc t k v x = ((amp t k v x * c:ℝ):ℂ) * wave t k v x := by
    unfold osc wave
    rw [key, phase_formula]
    ring
  unfold boundary err
  rw [eq, ofReal_mul]
  convert ((deriv_amp t k v x hd).ofReal_comp.const_mul (-I)).fun_mul hp using 1
  linear_combination (amp t k v x:ℂ) * (c:ℂ) * wave t k v x * I_sq


private theorem continuous_osc (t : ℝ) (k : ℤ) (v : ℝ) : Continuous (osc t k v) :=
  (continuous_kirillovG t k).mul (by fun_prop)

private theorem interval_bound {t M B v a b : ℝ} {k : ℤ}
    (ht : 0 < t) (hM : 10 ≤ M) (bp : 0 < B) (hv : |v| * M^4 ≤ B)
    (hs : ∀ x ∈ Icc a b, |x| ≤ M ∧ B ≤ |(k:ℝ)-t*x|) :
    ‖∫ x in Icc a b, osc t k v x‖ ≤ 22*M/B := by
  have mp : 0 < M := by linarith
  rcases le_or_gt a b with hab|hab
  case inr => rw [Icc_eq_empty_of_lt hab]; simp; positivity
  have lower (x : ℝ) (hx : x ∈ Icc a b) : (k:ℝ)-t*x ≠ 0 :=
    abs_pos.mp (bp.trans_le (hs x hx).2)
  have safe (x : ℝ) (hx : x ∈ Icc a b) : den t k v x ≠ 0 := by
    obtain ⟨hu,hb⟩ := hs x hx
    have hg := den_lower hM hv hu hb
    apply abs_pos.mp
    linarith
  have estimates (x : ℝ) (hx : x ∈ Icc a b) :=
    amp_est ht hM bp hv (hs x hx).1 (hs x hx).2
  have mi : IntervalIntegrable (majorD t k M B) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hu := lower x hx
    unfold majorD
    fun_prop (disch := positivity)
  have ei : IntervalIntegrable (err t k v) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hd := safe x hx
    have hc : Continuous (den t k v) := by unfold den; fun_prop
    have hw : ContinuousAt (wave t k v) x := by
      have hg := (phase_deriv t k v x).continuousAt
      unfold wave
      fun_prop
    unfold err ampD
    fun_prop (disch := positivity)
  have oi : IntervalIntegrable (osc t k v) volume a b := (continuous_osc t k v).intervalIntegrable ..
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => err t k v x + osc t k v x)
    (fun x hx => deriv_boundary t k v x (safe x ((uIcc_of_le hab) ▸ hx))) (ei.add oi)
  rw [intervalIntegral.integral_add ei oi] at eq
  have ebd : ‖∫ x in a..b, err t k v x‖ ≤ major t k M B b - major t k M B a := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => deriv_major t k M B x (lower x ((uIcc_of_le hab) ▸ hx))) mi]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ mi
    refine Filter.Eventually.of_forall fun x hx => ?_
    unfold err
    rw [norm_mul, wave_norm, mul_one, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact (estimates x (Ioc_subset_Icc_self hx)).2.2
  have ends (x : ℝ) (hx : x ∈ Icc a b) : ‖boundary t k v x‖ ≤ 2*M/B := by
    unfold boundary
    rw [norm_mul, wave_norm, mul_one, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact (estimates x hx).1
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    show (∫ x in a..b, osc t k v x) =
      boundary t k v b - boundary t k v a - (∫ x in a..b, err t k v x) from
        eq_sub_of_add_eq (by rw [add_comm]; exact eq)]
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (ends b hb) (ends a ha))) ebd)
  have m := sub_le_sub (abs_le.mp (estimates b hb).2.1).2 (abs_le.mp (estimates a ha).2.1).1
  apply le_trans (add_le_add le_rfl m)
  exact le_of_eq (by ring)


public theorem tail_length {M : ℝ} (mp : 0 < M) :
    (∫ x in {x : ℝ | M < |x|}, (1+x^2)⁻¹) ≤ 2/M := by
  have eq : {x : ℝ | M < |x|} = Iio (-M) ∪ Ioi M := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hd : Disjoint (Iio (-M)) (Ioi M) := disjoint_left.mpr (by
    intro x hx hy
    change x < -M at hx
    change M < x at hy
    linarith)
  rw [eq, setIntegral_union hd measurableSet_Ioi integrable_inv_one_add_sq.integrableOn
    integrable_inv_one_add_sq.integrableOn, ← integral_Iic_eq_integral_Iio,
    integral_Iic_inv_one_add_sq, integral_Ioi_inv_one_add_sq, Real.arctan_neg]
  have h := Real.arctan_le_self (inv_pos.mpr mp).le
  rw [Real.arctan_inv_of_pos mp] at h
  rw [div_eq_mul_inv (2:ℝ) M]
  linarith

public theorem stationary {t M : ℝ} {k : ℤ} (ht : 0 < t) (hM : 10 ≤ M) :
    volume {x : ℝ | x ∈ Icc (-M) M ∧ |(k:ℝ)-t*x| < (t+|(k:ℝ)|)/M^2} ≤
      ENNReal.ofReal (4/M) := by
  let T := t+|(k:ℝ)|
  let B := T/M^2
  have tp : 0 < T := by unfold T; positivity
  have mp : 0 < M := by linarith
  have bp : 0 < B := by unfold B; positivity
  have hB : B ≤ T/4 := div_le_div_of_nonneg_left tp.le (by norm_num) (by nlinarith)
  by_cases hc : T ≤ 2*M*t
  · apply le_trans (b := volume (Ioo (((k:ℝ)-B)/t) (((k:ℝ)+B)/t)))
    · apply measure_mono
      intro x hx
      change x ∈ Icc (-M) M ∧ |(k:ℝ)-t*x| < B at hx
      have ho := abs_lt.mp hx.2
      exact ⟨(div_lt_iff₀ ht).mpr (by linarith), (lt_div_iff₀ ht).mpr (by linarith)⟩
    rw [Real.volume_Ioo]
    apply ENNReal.ofReal_le_ofReal
    unfold B
    field_simp
    linarith
  · have he : {x : ℝ | x ∈ Icc (-M) M ∧ |(k:ℝ)-t*x| < B} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hx' : |x| ≤ M := abs_le.mpr hx.1
      have hu : |(k:ℝ)-t*x| < B := hx.2
      have h1 := abs_add_le ((k:ℝ)-t*x) (t*x)
      rw [sub_add_cancel, abs_mul, abs_of_pos ht] at h1
      have h2 : 10*t ≤ M*t := mul_le_mul_of_nonneg_right hM ht.le
      have h3 := mul_le_mul_of_nonneg_left hx' ht.le
      unfold T at hc hB
      linarith
    rw [he, measure_empty]
    exact bot_le

private theorem interval_pair {t M B v : ℝ} {k : ℤ}
    (ht : 0 < t) (hM : 10 ≤ M) (bp : 0 < B) (hv : |v| * M^4 ≤ B) :
    ‖∫ x in {x : ℝ | x ∈ Icc (-M) M ∧ B ≤ |(k:ℝ)-t*x|}, osc t k v x‖ ≤ 44*M/B := by
  let a := min M (((k:ℝ)-B)/t)
  let b := max (-M) (((k:ℝ)+B)/t)
  have cut : {x : ℝ | x ∈ Icc (-M) M ∧ B ≤ |(k:ℝ)-t*x|} = Icc (-M) a ∪ Icc b M := by
    ext x
    simp only [a, b, mem_ofPred_eq, mem_union, mem_Icc, le_abs, le_min_iff,
      max_le_iff, le_div_iff₀ ht, div_le_iff₀ ht]
    constructor
    · rintro ⟨⟨hx,hy⟩, h|h⟩
      · exact Or.inl ⟨hx,hy,by linarith⟩
      · exact Or.inr ⟨⟨hx,by linarith⟩,hy⟩
    · rintro (⟨hx,hy,h⟩ | ⟨⟨hx,h⟩,hy⟩)
      · exact ⟨⟨hx,hy⟩, Or.inl (by linarith)⟩
      · exact ⟨⟨hx,hy⟩, Or.inr (by linarith)⟩
  have dis : Disjoint (Icc (-M) a) (Icc b M) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hl := (le_div_iff₀ ht).mp (le_trans hx.2 (min_le_right _ _))
    have hr := (div_le_iff₀ ht).mp (le_trans (le_max_right _ _) hy.1)
    linarith
  have hI (u w : ℝ) (h : Icc u w ⊆ Icc (-M) a ∪ Icc b M) :
      ‖∫ x in Icc u w, osc t k v x‖ ≤ 22*M/B := by
    rw [← cut] at h
    exact interval_bound ht hM bp hv fun x hx => ⟨abs_le.mpr (h hx).1, (h hx).2⟩
  rw [cut, setIntegral_union dis measurableSet_Icc
    ((continuous_osc ..).integrableOn_Icc) ((continuous_osc ..).integrableOn_Icc)]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (hI _ _ subset_union_left) (hI _ _ subset_union_right))
  exact le_of_eq (by ring)

public theorem osc_strip {t M T V : ℝ} {k : ℤ}
    (ht : 0 < t) (hM : 10 ≤ M) (vp : 0 < V) (he : T = V*M^6)
    (v : ℝ) (hv : |v| ≤ V) :
    ‖∫ x in {x : ℝ | x ∈ Icc (-M) M ∧ T / M^2 ≤ |(k:ℝ)-t*x|},
      kirillovG t k x * exp (-2*Real.pi*I*(v:ℂ)*(x:ℂ))‖ ≤ 60*M^4/T := by
  have mp : 0 < M := by linarith
  have tp : 0 < T := by rw [he]; positivity
  have hv' : |v| * M^4 ≤ T/M^2 := by
    rw [he, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ M^6 by positivity)]
  apply le_trans (interval_pair (k := k) ht hM (by positivity) hv')
  field_simp
  linarith

end EffectiveQUE.Kirillov
