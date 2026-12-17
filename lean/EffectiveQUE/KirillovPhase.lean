-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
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
# Phase and ladder identities for the Kirillov profile
-/

noncomputable section
namespace EffectiveQUE.Kirillov

open Complex MeasureTheory

private theorem im_ne (x : ℝ) : (x:ℂ)+I ≠ 0 ∧ (x:ℂ)-I ≠ 0 := by
  constructor <;> intro h <;> have e := congrArg Complex.im h <;> simp at e

private theorem ratio (x : ℝ) : ((x:ℂ)-I)/((x:ℂ)+I) =
    (-1:ℂ) * exp (2*(Real.arctan x:ℂ)*I) := by
  let a := Real.arctan x
  have e : exp (2*(a:ℂ)*I) * exp ((↑(-a):ℂ)*I) = exp ((a:ℂ)*I) := by
    rw [← exp_add, Complex.ofReal_neg]
    ring_nf
  apply (div_eq_iff (im_ne x).1).mpr
  apply mul_right_cancel₀ (exp_ne_zero (↑(-a) * I))
  calc
    _ = (-1:ℂ) * exp ((a:ℂ)*I) * ((x:ℂ)+I) := by
      rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      unfold a
      rw [Real.cos_arctan, Real.sin_arctan, div_eq_mul_one_div x]
      push_cast
      linear_combination 2*(x:ℂ)*(1/(Real.sqrt (1+x^2):ℂ)) * I_sq
    _ = _ := by rw [← e]; unfold a; ring

public theorem phase_formula (t : ℝ) (k : ℤ) (v x : ℝ) :
    kirillovG t k x * exp (-2 * Real.pi * I * (v:ℂ) * (x:ℂ)) =
      (-1:ℂ)^k * ((1 / Real.sqrt (1+x^2) : ℝ):ℂ) *
        exp (I * (kirillovPhase t k v x : ℂ)) := by
  unfold kirillovG kirillovPhase
  rw [ratio, mul_zpow, ← exp_int_mul]
  generalize ((1 / Real.sqrt (1+x^2) : ℝ):ℂ) = b
  rw [show b * _ * ((-1:ℂ)^k * _) * _ =
    (-1:ℂ)^k * b * (exp (-((t * Real.log (1 + x ^ 2) : ℝ) : ℂ) * I) *
      exp (k*(2*(Real.arctan x:ℂ)*I)) * exp (-2*Real.pi*I*(v:ℂ)*(x:ℂ))) by ring]
  rw [← exp_add, ← exp_add]
  push_cast
  ring_nf

public theorem phase_deriv (t : ℝ) (k : ℤ) (v x : ℝ) :
    HasDerivAt (kirillovPhase t k v) (2*((k:ℝ)-t*x)/(1+x^2)-2*Real.pi*v) x := by
  have h := ((Real.hasDerivAt_arctan x).const_mul (2*(k:ℝ))).sub
    ((((hasDerivAt_id' x).pow 2).const_add 1).log (by dsimp; positivity) |>.const_mul t)
  convert h.sub ((hasDerivAt_id' x).const_mul (2*Real.pi*v)) using 1
  · rfl
  dsimp
  ring

public theorem phase_second (t : ℝ) (k : ℤ) (v x : ℝ) :
    HasDerivAt (fun y => 2*((k:ℝ)-t*y)/(1+y^2)-2*Real.pi*v)
      (2*(t*x^2-2*(k:ℝ)*x-t)/(1+x^2)^2) x := by
  have h := (((hasDerivAt_id' x).const_mul t).const_sub (k:ℝ)).const_mul 2
  convert (h.div (((hasDerivAt_id' x).pow 2).const_add 1)
    (by dsimp; positivity)).sub_const (2*Real.pi*v) using 1
  dsimp
  ring

public theorem amplitude_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 / Real.sqrt (1+y^2))
      (-x/(1+x^2) * (1/Real.sqrt (1+x^2))) x := by
  have hx : 0 < 1+x^2 := by positivity
  have hs := Real.sqrt_pos.mpr hx
  have g := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt hx.ne'
  convert (hasDerivAt_const x (1:ℝ)).div g hs.ne' using 1
  dsimp
  rw [Real.sq_sqrt hx.le]
  ring

public theorem profile_deriv (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovG t k)
      (((-(x:ℂ)+2*I*((k:ℂ)-(t:ℂ)*(x:ℂ)))/(1+(x:ℂ)^2)) * kirillovG t k x) x := by
  have eq (y : ℝ) : kirillovG t k y =
      (-1:ℂ)^k * ((1 / Real.sqrt (1+y^2) : ℝ):ℂ) *
        exp (I * (kirillovPhase t k 0 y : ℂ)) := by simpa using phase_formula t k 0 y
  have h := ((amplitude_deriv x).ofReal_comp.const_mul ((-1:ℂ)^k)).fun_mul
    (((phase_deriv t k 0 x).ofReal_comp.const_mul I).cexp)
  rw [show kirillovG t k = _ from funext eq]
  convert h using 1
  push_cast
  ring


public theorem ladder (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ((y:ℂ)-I)*kirillovG t k y)
      (((k:ℂ)+1-(1/2+(t:ℂ)*I))*kirillovG t k x -
        ((k:ℂ)+(1/2+(t:ℂ)*I))*kirillovG t (k+1) x) x ∧
    HasDerivAt (fun y : ℝ => ((y:ℂ)+I)*kirillovG t k y)
      (((k:ℂ)-(1/2+(t:ℂ)*I))*kirillovG t (k-1) x +
        (1-(1/2+(t:ℂ)*I)-(k:ℂ))*kirillovG t k x) x := by
  obtain ⟨hp,hm⟩ := im_ne x
  have hn := div_ne_zero hm hp
  have g1 : kirillovG t (k+1) x = kirillovG t k x * (((x:ℂ)-I)/((x:ℂ)+I)) := by
    unfold kirillovG; rw [zpow_add₀ hn, zpow_one]; ring
  have g2 : kirillovG t (k-1) x = kirillovG t k x * (((x:ℂ)+I)/((x:ℂ)-I)) := by
    unfold kirillovG; rw [sub_eq_add_neg k, zpow_add₀ hn, zpow_neg, zpow_one, inv_div]; ring
  have h := profile_deriv t k x
  have hsq : 1+(x:ℂ)^2 = ((x:ℂ)-I)*((x:ℂ)+I) := by linear_combination I_sq
  rw [hsq] at h
  have i := (hasDerivAt_id' x).ofReal_comp
  rw [g1,g2]
  constructor
  · convert (i.sub_const I).fun_mul h using 1
    dsimp; field_simp; ring
  · convert (i.add_const I).fun_mul h using 1
    dsimp; field_simp; ring

/- Differentiate the two neighboring ladder relations by subtraction.
This expresses each derivative in the original family of profiles. -/
private def down (t : ℝ) (k : ℤ) : ℂ := -I/2*((k:ℂ)-(1/2+(t:ℂ)*I))
private def diag (k : ℤ) : ℂ := I*(k:ℂ)
private def up (t : ℝ) (k : ℤ) : ℂ := -I/2*((k:ℂ)+(1/2+(t:ℂ)*I))

private theorem three (t : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (kirillovG t k)
      (down t k * kirillovG t (k-1) x + diag k * kirillovG t k x +
        up t k * kirillovG t (k+1) x) x := by
  obtain ⟨ha,hb⟩ := ladder t k x
  have eq : kirillovG t k = fun y : ℝ => -I/2 *
      (((y:ℂ)+I)*kirillovG t k y - ((y:ℂ)-I)*kirillovG t k y) := by
    funext y
    linear_combination kirillovG t k y * I_sq
  nth_rw 1 [eq]
  convert (hb.fun_sub ha).const_mul (-I/2) using 1
  unfold down diag up
  ring


private theorem iter_step (t : ℝ) (j : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j (kirillovG t k))
      (down t k * iteratedDeriv j (kirillovG t (k-1)) x +
        diag k * iteratedDeriv j (kirillovG t k) x +
        up t k * iteratedDeriv j (kirillovG t (k+1)) x) x := by
  induction j generalizing k x with
  | zero => simpa using three t k x
  | succ j ih =>
    have eq (m : ℤ) : iteratedDeriv (j+1) (kirillovG t m) = fun y =>
        down t m * iteratedDeriv j (kirillovG t (m-1)) y +
        diag m * iteratedDeriv j (kirillovG t m) y +
        up t m * iteratedDeriv j (kirillovG t (m+1)) y := by
      rw [iteratedDeriv_succ]
      exact funext fun y => (ih m y).deriv
    rw [eq k, eq (k-1), eq (k+1)]
    exact (((ih (k-1) x).const_mul (down t k)).fun_add
      ((ih k x).const_mul (diag k))).fun_add ((ih (k+1) x).const_mul (up t k))

private theorem coeff_norm {t : ℝ} (ht : 3 ≤ t) (k : ℤ) :
    ‖down t k‖ ≤ 1 + t + |(k:ℝ)| ∧ ‖diag k‖ ≤ 1 + t + |(k:ℝ)| ∧
    ‖up t k‖ ≤ 1 + t + |(k:ℝ)| := by
  have hk : ‖(k:ℂ)‖ = |(k:ℝ)| := by rw [← Complex.ofReal_intCast, norm_real, Real.norm_eq_abs]
  have ha : ‖1/2+(t:ℂ)*I‖ ≤ 1/2+t := by
    apply le_trans (norm_add_le _ _)
    rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    norm_num
  have hb := norm_sub_le (k:ℂ) (1/2+(t:ℂ)*I)
  have hc := norm_add_le (k:ℂ) (1/2+(t:ℂ)*I)
  unfold down diag up
  simp only [norm_mul, norm_div, norm_neg, norm_I, hk, one_mul]
  norm_num
  constructor
  · linarith [abs_nonneg (k:ℝ)]
  constructor <;> linarith [abs_nonneg (k:ℝ)]

private theorem iter_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℤ), 3 ≤ t → ∀ x : ℝ,
      ‖iteratedDeriv j (kirillovG t k) x‖ ≤ C*(1+t+|(k:ℝ)|)^j / Real.sqrt (1+x^2) := by
  induction j with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro t k _ x
    simp [norm_kirillovG, one_div]
  | succ j ih =>
    obtain ⟨C,hc,ih⟩ := ih
    refine ⟨3*C*2^j, by positivity, ?_⟩
    intro t k ht x
    let A := 1+t+|(k:ℝ)|
    have ap : 0 < A := by unfold A; linarith [abs_nonneg (k:ℝ)]
    have tp : 0 < t := by linarith
    let B := A * (C * (2*A)^j / Real.sqrt (1+x^2))
    have block (m : ℤ) (w : ℂ) (hw : ‖w‖ ≤ A) (hm : |(m:ℝ)| ≤ |(k:ℝ)|+1) :
        ‖w * iteratedDeriv j (kirillovG t m) x‖ ≤ B := by
      rw [norm_mul]
      refine mul_le_mul hw ((ih t m ht x).trans ?_) (norm_nonneg _) ap.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by unfold A; linarith [abs_nonneg (k:ℝ)]) j) hc.le)
        (Real.sqrt_nonneg _)
    obtain ⟨hd,hm,hu⟩ := coeff_norm ht k
    have h1 := block (k-1) (down t k) hd (by
      push_cast; simpa using abs_sub (k:ℝ) (1:ℝ))
    have h2 := block k (diag k) hm (by linarith)
    have h3 := block (k+1) (up t k) hu (by
      push_cast; simpa using abs_add_le (k:ℝ) 1)
    rw [iteratedDeriv_succ, (iter_step t j k x).deriv]
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    unfold B
    apply le_of_eq
    rw [mul_pow]
    unfold A
    ring

public theorem high (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ) (k : ℤ), 3 ≤ t →
      (∀ x : ℝ, ‖iteratedDeriv j (kirillovG t k) x‖ ≤
        C * (1 + t + |(k : ℝ)|) ^ j / Real.sqrt (1 + x ^ 2)) ∧
      ∫ x : ℝ, ‖iteratedDeriv j (kirillovG t k) x‖ ^ 2 ≤
        C ^ 2 * Real.pi * (1 + t + |(k : ℝ)|) ^ (2 * j) := by
  obtain ⟨C,hc,h⟩ := iter_bound j
  refine ⟨C,hc,?_⟩
  intro t k ht
  refine ⟨h t k ht, ?_⟩
  let B := C*(1+t+|(k:ℝ)|)^j
  calc
    _ ≤ ∫ x : ℝ, B^2 * (1+x^2)⁻¹ := by
      refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
        (integrable_inv_one_add_sq.const_mul _) (.of_forall fun x => ?_)
      apply (pow_le_pow_left₀ (norm_nonneg _) (h t k ht x) 2).trans
      rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    _ = _ := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      unfold B
      ring

end EffectiveQUE.Kirillov
