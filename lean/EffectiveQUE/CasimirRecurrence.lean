-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Casimir recurrence estimates for principal and discrete series

A bounded complex solution is estimated one real component at a time.
At the positive end, control the initial flux on [N,2N]. For μ ≥ 1/4 a
coercive quadratic form yields a contraction, including the repeated root.
For μ ≤ -30 use a finite-interval maximum principle with rational barriers.
The signed-square identity treats both families with N linear in the spectral
parameter. Reflection supplies the negative tail of the principal series.
-/

namespace EffectiveQUE

noncomputable section

namespace CasimirDecay

/- A quadratic Lyapunov function, coercive even at the double root.
   We evaluate its differential at the new state. The quadratic remainder
   then has a favorable sign and no matrix exponentials are needed. -/
private def energy (μ x w : ℝ) := (16 * μ + 1) * x ^ 2 + 16 * x * w + 16 * w ^ 2

private theorem lower {μ : ℝ} (hμ : 1/4 ≤ μ) (x w : ℝ) :
    x^2 ≤ energy μ x w ∧ x^2 + w^2 ≤ 2 * energy μ x w := by
  unfold energy
  have ht := mul_le_mul_of_nonneg_right hμ (sq_nonneg x)
  constructor
  · linarith only [ht, sq_nonneg (2*x + 4*w)]
  · linarith only [ht, sq_nonneg (3*x + 16/3*w), sq_nonneg w]

private theorem differential {μ d e f : ℝ} (hμ : 1/4 ≤ μ)
    (hd : |d| ≤ 1/1000) (hmd : |μ*d| ≤ 1/1000)
    (he : |e| ≤ 1/1000) (hf : |f| ≤ 1/1000) (x w : ℝ) :
    ((32*μ + 2)*x + 16*w) * ((1+d)*w) +
      (16*x + 32*w) * (-w - μ*x + f*w - e*x) ≤ -(energy μ x w)/2 := by
  let a := (32*μ+2)*d + 16*f - 32*e
  have ha : |a| ≤ 1/10 := by
    unfold a
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hd).1, (abs_le.mp hd).2,
      (abs_le.mp hmd).1, (abs_le.mp hmd).2, (abs_le.mp he).1, (abs_le.mp he).2,
      (abs_le.mp hf).1, (abs_le.mp hf).2]
  have ha' : a * (x*w) ≤ (x^2 + w^2)/20 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hxw : |x*w| ≤ (x^2 + w^2)/2 :=
      abs_le.mpr (by constructor <;> linarith only [sq_nonneg (x+w), sq_nonneg (x-w)])
    linarith only [mul_le_mul ha hxw (abs_nonneg _) (by norm_num)]
  have hw := mul_le_mul_of_nonneg_right
    (show 16*d + 32*f ≤ 1/20 by linarith only [(abs_le.mp hd).2, (abs_le.mp hf).2])
    (sq_nonneg w)
  have hx := mul_le_mul_of_nonneg_right
    (show -16*e ≤ 1/20 by linarith only [(abs_le.mp he).1]) (sq_nonneg x)
  have ht := mul_le_mul_of_nonneg_right hμ (sq_nonneg x)
  have hb := (lower hμ x w).2
  unfold a at ha'
  unfold energy at *
  linarith only [ht, hb, ha', hx, hw, sq_nonneg (x - (2*x + 4*w)), sq_nonneg x, sq_nonneg w]

private theorem backwards {μ k x w y z d e f : ℝ}
    (hμ : 1/4 ≤ μ) (hk : 0 ≤ k)
    (hd : |d| ≤ 1/1000) (hmd : |μ*d| ≤ 1/1000)
    (he : |e| ≤ 1/1000) (hf : |f| ≤ 1/1000)
    (hx : k * (y-x) = (1+d)*z) (hw : k * (z-w) = -z - μ*y + f*z - e*y) :
    (k + 1/2) * energy μ y z ≤ k * energy μ x w := by
  have h := differential hμ hd hmd he hf y z
  rw [← hx, ← hw] at h
  have hr := mul_nonneg hk ((sq_nonneg _).trans (lower hμ (y-x) (z-w)).1)
  unfold energy at *
  linarith only [h, hr]

private theorem scale_errors {μ k U b e : ℝ} (hU : 2 ≤ U) (hm : |μ| ≤ U)
    (hk : 1000000 * U^2 ≤ k) (hb : |b-k^2| * (10000 * U) ≤ k^2)
    (he : |e| ≤ 1/10000) :
    0 < b ∧ |k*(k+1)/b - 1| ≤ 1/1000 ∧ |μ*(k*(k+1)/b - 1)| ≤ 1/1000 ∧
      |(μ+e)*(k+1)/b| ≤ 1/1000 := by
  have uk : 1000000 * U ≤ k := by nlinarith
  have kp : 0 < k := by linarith
  have up : 0 < U := by linarith
  have h1 := mul_le_mul_of_nonneg_left hU (abs_nonneg (b-k^2))
  have half : k^2 / 2 ≤ b := by
    linarith only [h1, hb, neg_le_abs (b-k^2), sq_nonneg k]
  have bp : 0 < b := lt_of_lt_of_le (by positivity) half
  have h2 := mul_le_mul_of_nonneg_right uk kp.le
  have h3 : U * |k*(k+1)-b| ≤ b / 1000 := by
    have hx : |k*(k+1)-b| ≤ |b-k^2| + k := by
      rw [abs_le]
      constructor <;> linarith only [le_abs_self (b-k^2), neg_le_abs (b-k^2), kp]
    linarith only [mul_le_mul_of_nonneg_left hx up.le, hb, h2, half, sq_nonneg k]
  have h4 : U * |k*(k+1)/b-1| ≤ 1/1000 := by
    rw [div_sub_one bp.ne', abs_div, abs_of_pos bp, ← mul_div_assoc, div_le_iff₀ bp]
    linarith only [h3]
  refine ⟨bp, ?_, ?_, ?_⟩
  · linarith only [h4, mul_le_mul_of_nonneg_right hU (abs_nonneg (k*(k+1)/b-1))]
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans h4
  · rw [abs_div, abs_of_pos bp, abs_mul, abs_of_pos (show 0 < k + 1 by linarith),
        div_le_iff₀ bp]
    have h5 : |μ+e| ≤ 2 * U := by linarith [abs_add_le μ e]
    have h6 : k+1 ≤ 2*k := by linarith
    linarith only [mul_le_mul h5 h6 (by linarith : 0 ≤ k+1) (by positivity), half, h2, sq_nonneg k]

private theorem step_energy {μ k U b e x w y z : ℝ} (hU : 2 ≤ U) (hm : |μ| ≤ U)
    (hμ : 1/4 ≤ μ) (hk : 1000000 * U^2 ≤ k) (hb : |b-k^2| * (10000 * U) ≤ k^2)
    (he : |e| ≤ 1/10000)
    (hx : b * (y-x) = (k+1) * z) (hw : (k+1) * z = k * w - (μ+e) * x) :
    (k + 1) * (energy μ y z)^2 ≤ k * (energy μ x w)^2 := by
  obtain ⟨bp, hd, hmd, hf⟩ := scale_errors hU hm hk hb he
  have kp : 0 < k := by nlinarith
  have h := backwards (x := x) (w := w) (y := y) (z := z)
    hμ kp.le hd hmd (show |e| ≤ 1/1000 by linarith) hf
    (by field_simp; linarith only [congrArg (k * ·) hx])
    (by field_simp; linarith only [congrArg (b * ·) hw, congrArg ((μ+e) * ·) hx])
  have np : 0 ≤ energy μ y z := (sq_nonneg _).trans (lower hμ y z).1
  have hs := pow_le_pow_left₀ (by positivity) h 2
  apply le_of_mul_le_mul_left _ kp
  linarith only [hs, sq_nonneg (energy μ y z)]

/- Recover a bound for the initial flux from bounded displacement on [N,2N].
   It suffices to find a single small signed increment, in each direction. -/
private theorem small_increment {N : ℕ} (hN : 0 < N) {M : ℝ} {x : ℕ → ℝ}
    (h : ∀ j ≥ N, |x j| ≤ M) :
    ∃ j ≥ N, j < N + N ∧ (N : ℝ) * (x (j+1) - x j) ≤ 2*M := by
  by_contra! hn
  have aux (j : ℕ) (hj : N ≤ j) (hj' : j < N + N) :
      ((j:ℝ)+1-N)*(2*M) < N * (x (j+1)-x N) := by
    induction j, hj using Nat.le_induction with
    | base => linarith only [hn N (le_refl _) hj']
    | succ i hi ih =>
      push_cast
      linarith only [ih (by omega), hn (i+1) (by omega) hj']
  have hfinal := aux (N+N-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega)] at hfinal
  push_cast at hfinal
  have H : x (N+N) - x N ≤ 2*M := by
    linarith only [(abs_le.mp (h (N+N) (by omega))).2, (abs_le.mp (h N le_rfl)).1]
  linarith only [hfinal, mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) N)]

private theorem flux_upper {N : ℕ} {M U : ℝ} {b x J : ℕ → ℝ}
    (hN : 0 < N) (hM : 0 ≤ M) (hU : 2 ≤ U) (h : ∀ j ≥ N, |x j| ≤ M)
    (hb : ∀ j ≥ N, 0 < b j ∧ b j ≤ 2 * (j:ℝ)^2)
    (hx : ∀ j ≥ N, b j * (x (j+1)-x j) = J (j+1))
    (hJ : ∀ j ≥ N, J j - J (j+1) ≤ 2*U*M) :
    J N ≤ N * (20*U*M) := by
  obtain ⟨j, hj, hj', hi⟩ := small_increment hN h
  have jp : (j:ℝ)+1 ≤ N+N := by exact_mod_cast (show j+1 ≤ N+N by omega)
  have np : (0:ℝ) < N := by exact_mod_cast hN
  have bj : b j ≤ 8*(N:ℝ)^2 := by
    nlinarith only [(hb j hj).2, pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j)
      (show (j:ℝ) ≤ N+N by linarith) 2]
  have aj : J (j+1) ≤ 16*N*M := by
    apply le_of_mul_le_mul_left _ np
    rw [← hx j hj]
    linarith only [mul_le_mul_of_nonneg_left hi (hb j hj).1.le,
      mul_le_mul_of_nonneg_right bj hM]
  have prior (i : ℕ) (hi : N ≤ i) : J N ≤ J i + ((i:ℝ)-N)*(2*U*M) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ k hk ih => push_cast; linarith only [hJ k hk, ih]
  have hp := prior (j+1) (by omega)
  push_cast at hp
  have up : 0 ≤ U := by linarith
  linarith only [aj, hp, mul_le_mul_of_nonneg_right jp (show 0 ≤ 2*U*M by positivity),
    mul_le_mul_of_nonneg_right hU (show 0 ≤ (N:ℝ)*M by positivity),
    show 0 ≤ (N:ℝ)*M by positivity]

private theorem b_close {k U b : ℝ} (hU : 2 ≤ U) (hk : 0 < k)
    (hb : |b-k^2| * (10000 * U) ≤ k^2) : 0 < b ∧ b ≤ 2*k^2 := by
  have hp := mul_le_mul_of_nonneg_left hU (abs_nonneg (b-k^2))
  constructor <;> linarith only [hp, hb, neg_le_abs (b-k^2), le_abs_self (b-k^2),
    pow_pos hk 2]

private theorem flux_bound {N : ℕ} {M U μ : ℝ} {b e x J : ℕ → ℝ}
    (hN : 0 < N) (hU : 2 ≤ U) (hm : |μ| ≤ U) (h : ∀ j ≥ N, |x j| ≤ M)
    (hb : ∀ j ≥ N, |b j - (j:ℝ)^2| * (10000*U) ≤ (j:ℝ)^2)
    (he : ∀ j ≥ N, |e j| ≤ 1/10000)
    (hx : ∀ j ≥ N, b j * (x (j+1)-x j) = J (j+1))
    (hJ : ∀ j ≥ N, J (j+1) = J j - (μ + e j)*x j) :
    |J N| ≤ N * (20*U*M) := by
  have hM := (abs_nonneg _).trans (h N le_rfl)
  have hb' := fun j (hj : j ≥ N) => b_close hU
    (show (0:ℝ) < j by exact_mod_cast hN.trans_le hj) (hb j hj)
  have hp (j : ℕ) (hj : N ≤ j) : |J j - J (j+1)| ≤ 2*U*M := by
    rw [hJ j hj, sub_sub_cancel, abs_mul]
    have ht : |μ + e j| ≤ 2*U := by linarith [he j hj, abs_add_le μ (e j)]
    exact mul_le_mul ht (h j hj) (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [abs_le]
  refine ⟨?_, flux_upper hN hM hU h hb' hx (fun j hj => (abs_le.mp (hp j hj)).2)⟩
  have hu := flux_upper (J := fun j => -J j) (x := fun j => -x j) hN hM hU
    (by simpa only [abs_neg] using h) hb'
    (fun j hj => by linarith only [hx j hj])
    (fun j hj => by linarith only [(abs_le.mp (hp j hj)).1])
  linarith only [hu]

private theorem initial {μ U M x w : ℝ} (hU : 2 ≤ U) (hm : |μ| ≤ U)
    (hx : |x| ≤ M) (hw : |w| ≤ 20*U*M) : energy μ x w ≤ (100*U*M)^2 := by
  have hx2 : x^2 ≤ M^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hw2 : w^2 ≤ (20*U*M)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hm' : 16*μ+9 ≤ 100*U^2 := by nlinarith [(abs_le.mp hm).2]
  have hu := mul_le_mul hm' hx2 (sq_nonneg _) (by positivity)
  unfold energy
  linarith only [hu, hw2, sq_nonneg (x-w), sq_nonneg (U*M)]

private theorem positive_tail {N : ℕ} {M U μ : ℝ} {b e x : ℕ → ℝ}
    (hU : 2 ≤ U) (hm : |μ| ≤ U) (hμ : 1/4 ≤ μ) (hn : 1000000*U^2 ≤ N)
    (h : ∀ j ≥ N, |x j| ≤ M)
    (hb : ∀ j ≥ N, |b j - (j:ℝ)^2| * (10000*U) ≤ (j:ℝ)^2)
    (he : ∀ j ≥ N, |e j| ≤ 1/10000)
    (hr : ∀ j ≥ N, b j * (x (j+1)-x j) = b (j-1) * (x j - x (j-1)) - (μ+e j)*x j)
    {k : ℕ} (hk : N ≤ k) : (k:ℝ) * |x k|^4 ≤ N * (100*U*M)^4 := by
  let J := fun j : ℕ => b (j-1) * (x j - x (j-1))
  let W := fun j : ℕ => J j / (j:ℝ)
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ) < N by nlinarith)
  have hJ (j : ℕ) : b j * (x (j+1)-x j) = J (j+1) := by simp [J]
  have hW (j : ℕ) (hj : N ≤ j) : (j:ℝ) * W j = J j :=
    mul_div_cancel₀ _ (by exact_mod_cast (hN.trans_le hj).ne')
  have recJ (j : ℕ) (hj : N ≤ j) : J (j+1) = J j - (μ + e j)*x j := by
    rw [← hJ]
    exact hr j hj
  have hw : |W N| ≤ 20*U*M := by
    have bound := flux_bound hN hU hm h hb he (fun j _ => hJ j) recJ
    rw [← hW N le_rfl, abs_mul, abs_of_pos (show (0:ℝ) < N by positivity)] at bound
    exact le_of_mul_le_mul_left bound (by positivity)
  let F := fun j : ℕ => (j:ℝ) * (energy μ (x j) (W j))^2
  have mono : AntitoneOn F {j | N ≤ j} := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro j hj
    have hj' : 1000000 * U^2 ≤ (j:ℝ) := hn.trans (by exact_mod_cast hj)
    have r := recJ j hj
    have g := hJ j
    rw [← hW (j+1) (by omega), ← hW j hj] at r
    rw [← hW (j+1) (by omega)] at g
    simp only [F, Nat.cast_add, Nat.cast_one] at g r ⊢
    exact step_energy hU hm hμ hj' (hb j hj) (he j hj) g r
  calc
    _ ≤ F k := by
      have hl := pow_le_pow_left₀ (sq_nonneg _) (lower hμ (x k) (W k)).1 2
      rw [show |x k|^4 = ((x k)^2)^2 by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs]]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ F N := mono (show N ≤ N from le_rfl) hk hk
    _ ≤ _ := by
      have hi := pow_le_pow_left₀ ((sq_nonneg _).trans (lower hμ (x N) (W N)).1)
        (initial hU hm (h N le_rfl) hw) 2
      rw [← pow_mul (100*U*M)] at hi
      exact mul_le_mul_of_nonneg_left hi (by positivity)

/- Exact barriers avoid asymptotic power expansions. -/
private def barrier (A B k : ℝ) := A/k + B*k

private theorem barrier_step {A B k p q : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : 2 ≤ k) (hp : p ≤ 2*k^2) (hq : q ≤ 2*k^2) (hd : |p-q| ≤ 4*k) :
    p*(barrier A B (k+1)-barrier A B k) + q*(barrier A B (k-1)-barrier A B k)
      ≤ 20 * barrier A B k := by
  have kp : 0 < k := by linarith
  have km : 0 < k-1 := by linarith
  have inv : p*(1/(k+1)-1/k) + q*(1/(k-1)-1/k) ≤ 20/k := by
    field_simp
    nlinarith only [hp, hq, hk, mul_le_mul_of_nonneg_right (abs_le.mp hd).1 kp.le]
  have lin : p-q ≤ 20*k := by linarith only [(abs_le.mp hd).2, kp]
  unfold barrier
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_left inv ha, mul_le_mul_of_nonneg_left lin hb]

private theorem maximum {N K : ℕ} {U μ A B : ℝ} {b e x : ℕ → ℝ}
    (hU : 2 ≤ U) (hμ : μ ≤ -30) (hN : 2 ≤ N)
    (hb : ∀ j ≥ N, |b j - (j:ℝ)^2| * (10000*U) ≤ (j:ℝ)^2)
    (hd : ∀ j ≥ N, |b j - b (j-1)| ≤ 4 * (j:ℝ))
    (he : ∀ j ≥ N, |e j| ≤ 1/10000)
    (hr : ∀ j ≥ N, b j * (x (j+1)-x j) = b (j-1) * (x j - x (j-1)) - (μ+e j)*x j)
    (ha : 0 ≤ A) (hp : 0 ≤ B)
    (hleft : x N ≤ barrier A B N) (hright : x K ≤ barrier A B K)
    {k : ℕ} (hk : N ≤ k) (hk' : k ≤ K) : x k ≤ barrier A B k := by
  let g := fun i : ℕ => x i - barrier A B i
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc N K).exists_max_image g
    ⟨k, Finset.mem_Icc.mpr ⟨hk, hk'⟩⟩
  suffices g j ≤ 0 from sub_nonpos.mp ((hmax k (Finset.mem_Icc.mpr ⟨hk, hk'⟩)).trans this)
  obtain ⟨hj, hj'⟩ := Finset.mem_Icc.mp hj
  rcases hj.eq_or_lt with rfl|hj
  · exact sub_nonpos.mpr hleft
  rcases hj'.eq_or_lt with rfl|hj'
  · exact sub_nonpos.mpr hright
  have jp : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  have jk : N ≤ j-1 := by omega
  obtain ⟨pj, uj⟩ := b_close hU (by linarith : (0:ℝ) < j) (hb j hj.le)
  obtain ⟨qj, vj⟩ := b_close hU (show (0:ℝ) < ↑(j-1:ℕ) by
    exact_mod_cast (show 0 < j-1 by omega)) (hb (j-1) jk)
  have bj := barrier_step ha hp jp uj (vj.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le j 1) 2) (by norm_num)))
    (hd j hj.le)
  have hp' := hmax (j+1) (Finset.mem_Icc.mpr (by omega))
  have hq' := hmax (j-1) (Finset.mem_Icc.mpr (by omega))
  unfold g at hp' hq' ⊢
  rw [Nat.cast_sub (by omega)] at hq'
  push_cast at hp' hq'
  by_contra! h
  have pos : 0 < x j := lt_of_le_of_lt
    (show 0 ≤ barrier A B j by unfold barrier; positivity) (by linarith)
  have hμe : μ+e j ≤ -29 := by linarith [(abs_le.mp (he j hj.le)).2]
  linarith only [bj, mul_le_mul_of_nonneg_left hp' pj.le, mul_le_mul_of_nonneg_left hq' qj.le,
    hr j hj.le, mul_le_mul_of_nonneg_right hμe pos.le, pos, h]

private theorem negative_upper {N : ℕ} {M U μ : ℝ} {b e x : ℕ → ℝ}
    (hU : 2 ≤ U) (hμ : μ ≤ -30) (hN : 2 ≤ N) (h : ∀ j ≥ N, |x j| ≤ M)
    (hb : ∀ j ≥ N, |b j - (j:ℝ)^2| * (10000*U) ≤ (j:ℝ)^2)
    (hd : ∀ j ≥ N, |b j - b (j-1)| ≤ 4 * (j:ℝ))
    (he : ∀ j ≥ N, |e j| ≤ 1/10000)
    (hr : ∀ j ≥ N, b j * (x (j+1)-x j) = b (j-1) * (x j - x (j-1)) - (μ+e j)*x j)
    {k : ℕ} (hk : N ≤ k) : x k ≤ M*N/k := by
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm := (abs_nonneg _).trans (h N le_rfl)
  by_contra! hh
  let B := (x k - M*N/k) / (2*k)
  have bp : 0 < B := div_pos (sub_pos.mpr hh) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (M/B) (k:ℝ))
  have hK' : M < B*K := by
    rw [mul_comm]
    exact (div_lt_iff₀ bp).mp ((le_max_left _ _).trans_lt hK)
  have kk : k ≤ K := by exact_mod_cast ((le_max_right _ _).trans_lt hK).le
  have hl : x N ≤ barrier (M*N) B N := by
    unfold barrier
    rw [mul_div_cancel_right₀ _ np.ne']
    exact (le_abs_self _).trans ((h _ le_rfl).trans (le_add_of_nonneg_right (by positivity)))
  have hr' : x K ≤ barrier (M*N) B K := by
    unfold barrier
    exact (le_abs_self _).trans ((h K (hk.trans kk)).trans
      (hK'.le.trans (le_add_of_nonneg_left (by positivity))))
  have step := maximum hU hμ hN hb hd he hr (by positivity) bp.le hl hr' hk kk
  have eq : B*k = (x k - M*N/k)/2 := by unfold B; field_simp
  unfold barrier at step
  linarith only [eq, step, hh]

private theorem tail_real {N : ℕ} {M U μ : ℝ} {b e x : ℕ → ℝ}
    (hU : 2 ≤ U) (hm : |μ| ≤ U) (hs : 1/4 ≤ μ ∨ μ ≤ -30) (hn : 1000000*U^2 ≤ N)
    (h : ∀ j ≥ N, |x j| ≤ M)
    (hb : ∀ j ≥ N, |b j - (j:ℝ)^2| * (10000*U) ≤ (j:ℝ)^2)
    (hd : ∀ j ≥ N, |b j - b (j-1)| ≤ 4 * (j:ℝ))
    (he : ∀ j ≥ N, |e j| ≤ 1/10000)
    (hr : ∀ j ≥ N, b j * (x (j+1)-x j) = b (j-1) * (x j - x (j-1)) - (μ+e j)*x j)
    {k : ℕ} (hk : N ≤ k) : (k:ℝ) * |x k|^4 ≤ N * (100*U*M)^4 := by
  rcases hs with hμ|hμ
  · exact positive_tail hU hm hμ hn h hb he hr hk
  have hN : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by nlinarith)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp := negative_upper hU hμ hN h hb hd he hr hk
  have hq := negative_upper (x := fun j => -x j) hU hμ hN
    (by simpa only [abs_neg] using h) hb hd he
    (fun j hj => by linarith only [hr j hj]) hk
  have hx : |x k| * (k:ℝ) ≤ M*N := (le_div_iff₀ kp).mp
    (abs_le.mpr ⟨by linarith only [hq], hp⟩)
  have hM := (abs_nonneg _).trans (h k hk)
  calc
    _ = |x k| * (k:ℝ) * |x k|^3 := by ring
    _ ≤ M*N * M^3 := mul_le_mul hx (pow_le_pow_left₀ (abs_nonneg _) (h k hk) 3)
      (by positivity) (by positivity)
    _ = N * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hM (by nlinarith : M ≤ 100*U*M) 4) (by positivity)

/-- Uniform high-weight estimate for the perturbed Casimir recurrence, for both
spectral ranges. The fourth power encodes a decay factor of (N/k)^(1/4). -/
private theorem tail {N : ℕ} {M U μ : ℝ} {b e : ℕ → ℝ} {I : ℕ → ℂ}
    (hU : 2 ≤ U) (hm : |μ| ≤ U) (hs : 1/4 ≤ μ ∨ μ ≤ -30) (hn : 1000000*U^2 ≤ N)
    (h : ∀ j ≥ N, ‖I j‖ ≤ M)
    (hb : ∀ j ≥ N, |b j - (j:ℝ)^2| * (10000*U) ≤ (j:ℝ)^2)
    (hd : ∀ j ≥ N, |b j - b (j-1)| ≤ 4 * (j:ℝ))
    (he : ∀ j ≥ N, |e j| ≤ 1/10000)
    (hr : ∀ j ≥ N, (b j:ℂ) * (I (j+1)-I j) =
      (b (j-1):ℂ) * (I j - I (j-1)) - ((μ+e j:ℝ):ℂ)*I j)
    {k : ℕ} (hk : N ≤ k) : (k:ℝ) * ‖I k‖^4 ≤ N * (200*U*M)^4 := by
  have re := tail_real (x := fun j => (I j).re) hU hm hs hn
    (fun j hj => (Complex.abs_re_le_norm _).trans (h j hj)) hb hd he
    (fun j hj => by simpa [Complex.mul_re] using congrArg Complex.re (hr j hj)) hk
  have im := tail_real (x := fun j => (I j).im) hU hm hs hn
    (fun j hj => (Complex.abs_im_le_norm _).trans (h j hj)) hb hd he
    (fun j hj => by simpa [Complex.mul_im] using congrArg Complex.im (hr j hj)) hk
  have aux (a : ℝ) (ha : ‖I k‖ ≤ 2*a) (hu : (k:ℝ) * a^4 ≤ N * (100*U*M)^4) :
      (k:ℝ) * ‖I k‖^4 ≤ N * (200*U*M)^4 := by
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 4)
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [ht, hu]
  have hh := Complex.norm_le_abs_re_add_abs_im (I k)
  rcases le_total |(I k).re| |(I k).im| with hj|hj
  · exact aux _ (by linarith) im
  · exact aux _ (by linarith) re

/- The signed square s covers both series. For each edge, a positive
   polynomial approximation allows us to rationalize the square root. -/
private theorem sqrt_approx {a L D : ℝ} (hl : 0 < L) (ha : L ≤ a)
    (hd : |D| ≤ L/20000) (hl' : 1 ≤ L) :
    |Real.sqrt (a^2 + D) - a| ≤ 1/20000 := by
  have hh : 0 ≤ a^2 + D := by nlinarith [(abs_le.mp hd).1]
  have hy : |Real.sqrt (a^2 + D) - a| * L ≤ L/20000 := by
    calc
      _ ≤ |Real.sqrt (a^2+D) - a| * |Real.sqrt (a^2+D) + a| :=
        mul_le_mul_of_nonneg_left (le_trans (by linarith [Real.sqrt_nonneg (a^2+D)])
          (le_abs_self _)) (abs_nonneg _)
      _ = |D| := by rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hh, add_sub_cancel_left]
      _ ≤ _ := hd
  apply le_of_mul_le_mul_right _ hl
  linarith only [hy]

private theorem edge {T U d s k v b : ℝ} (hT : 1 ≤ T) (hU : 2 ≤ U)
    (hd : |d| ≤ U) (hs : |s| ≤ T^2) (hk : 1000000*T*U^2 ≤ k)
    (hv : |v| ≤ 1) (hb : b = Real.sqrt (((k+v)^2+s)*((k+d+v)^2+s))) :
    |b - ((k+v)*(k+d+v)+s)| ≤ 1/20000 ∧ |b-k^2| * (10000*U) ≤ k^2 := by
  have up : 0 < U := by linarith
  have tp : 0 < T := by linarith
  have kt : 1000000*T*U ≤ k := by
    linarith only [mul_le_mul_of_nonneg_left (show U ≤ U^2 by nlinarith) tp.le, hk]
  have ku : 1000000*U ≤ k := by
    linarith only [kt, mul_le_mul_of_nonneg_right hT up.le]
  have tk : T ≤ k := by nlinarith
  have kp : 0 < k := tp.trans_le tk
  have kk : 1 ≤ k^2/2 := by nlinarith
  let a := (k+v)*(k+d+v)+s
  have ha : |a-k^2| ≤ 2*U*k + 2*U + T^2 := by
    have h1 : |d+2*v| ≤ 2*U := by
      rw [abs_le]; constructor <;>
        linarith only [(abs_le.mp hd).1, (abs_le.mp hd).2,
          (abs_le.mp hv).1, (abs_le.mp hv).2, hU]
    have h2 : |v*(d+v)| ≤ 2*U := by
      rw [abs_mul]
      have ht : |d+v| ≤ 2*U := by linarith [abs_add_le d v]
      simpa using mul_le_mul hv ht (abs_nonneg _) (by positivity)
    have h3 : |(d+2*v)*k| ≤ 2*U*k := by
      rw [abs_mul, abs_of_pos kp]
      exact mul_le_mul_of_nonneg_right h1 kp.le
    unfold a
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h3).1, (abs_le.mp h3).2,
      (abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp hs).1, (abs_le.mp hs).2]
  have ha' : (|a-k^2|+1) * (10000*U) ≤ k^2 := by
    have ku2 : 1000000*U^2 ≤ k := by
      linarith only [hk, mul_le_mul_of_nonneg_right hT (sq_nonneg U)]
    linarith only [mul_le_mul_of_nonneg_right ha up.le,
      mul_le_mul_of_nonneg_right ku2 kp.le, mul_le_mul_of_nonneg_right kt tp.le,
      mul_le_mul_of_nonneg_left tk kp.le, ku2, ku, sq_nonneg k, show 1 ≤ k by linarith,
      show k ≤ k^2 by nlinarith]
  have al : k^2/2 ≤ a := by
    linarith only [ha', neg_le_abs (a-k^2), mul_le_mul_of_nonneg_left hU
      (show 0 ≤ |a-k^2|+1 by positivity), sq_nonneg k]
  have hx : |d^2*s| ≤ k^2/2/20000 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
    have dd : d^2 ≤ U^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
    linarith only [mul_le_mul dd hs (abs_nonneg _) (sq_nonneg _),
      pow_le_pow_left₀ (by positivity) kt 2, sq_nonneg k]
  have prod : ((k+v)^2+s)*((k+d+v)^2+s) = a^2 + d^2*s := by unfold a; ring
  rw [prod] at hb
  have ht : |b-a| ≤ 1/20000 := by
    rw [hb]
    exact sqrt_approx (by linarith) al hx kk
  refine ⟨ht, ?_⟩
  apply le_trans _ ha'
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show b - k^2 = (b-a)+(a-k^2) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Decay for the exact signed-square Casimir coefficients on a positive
tail. Take s = t² or s = -(ℓ-1/2)², respectively, and T = t or T = ℓ. -/
private theorem signed_tail {N : ℕ} {T M U μ d s : ℝ} {b : ℕ → ℝ} {I : ℕ → ℂ}
    (hT : 1 ≤ T) (hU : 2 ≤ U) (hm : |μ| ≤ U) (hd : |d| ≤ U)
    (hs : |s| ≤ T^2) (hμ : 1/4 ≤ μ ∨ μ ≤ -30) (hn : 1000000*T*U^2 ≤ N)
    (h : ∀ j ≥ N, ‖I j‖ ≤ M)
    (hb : ∀ j : ℕ, N ≤ j+1 → b j =
      Real.sqrt ((((j:ℝ)+1/2)^2+s)*(((j:ℝ)+d+1/2)^2+s)))
    (hr : ∀ j ≥ N, (b j:ℂ)*I (j+1) + (b (j-1):ℂ)*I (j-1) =
      ((2*(j:ℝ)*(j+d)+2*(s+1/4)-μ : ℝ):ℂ)*I j)
    {k : ℕ} (hk : N ≤ k) : (k:ℝ) * ‖I k‖^4 ≤ N * (200*U*M)^4 := by
  have hn' : 1000000*U^2 ≤ N := by
    linarith only [hn, mul_le_mul_of_nonneg_right hT (sq_nonneg U)]
  have gen (j : ℕ) (hj : N ≤ j) : 1000000*T*U^2 ≤ (j:ℝ) :=
    hn.trans (by exact_mod_cast hj)
  have pos (j : ℕ) (hj : N ≤ j) :=
    edge hT hU hd hs (gen j hj) (by norm_num : |(1:ℝ)/2| ≤ 1) (hb j (by omega))
  have neg (j : ℕ) (hj : N ≤ j) :
      |b (j-1) - (((j:ℝ)+ -(1/2))*((j:ℝ)+d+ -(1/2))+s)| ≤ 1/20000 := by
    have jp : 1 ≤ j := by
      have : (1:ℝ) ≤ N := by nlinarith
      exact le_trans (by exact_mod_cast this : 1 ≤ N) hj
    apply (edge (b := b (j-1)) hT hU hd hs (gen j hj)
      (by norm_num : |-(1/2 : ℝ)| ≤ 1) ?_).1
    rw [hb _ (by omega), Nat.cast_sub jp]
    push_cast
    ring_nf
  let e := fun j : ℕ => b j + b (j-1) - 2*(j:ℝ)*(j+d) - 2*(s+1/4)
  apply tail (b := b) (e := e) hU hm hμ hn' h (fun j hj => (pos j hj).2) _ _ _ hk
  · intro j hj
    have bj := (pos j hj).1
    have cj := neg j hj
    have ju : 1000000*U^2 ≤ (j:ℝ) := hn'.trans (by exact_mod_cast hj)
    have uj : 2*U ≤ (j:ℝ) := by nlinarith
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp bj).1, (abs_le.mp bj).2, (abs_le.mp cj).1,
      (abs_le.mp cj).2, (abs_le.mp hd).1, (abs_le.mp hd).2, uj, hU]
  · intro j hj
    have bj := (pos j hj).1
    have cj := neg j hj
    unfold e
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp bj).1, (abs_le.mp bj).2,
      (abs_le.mp cj).1, (abs_le.mp cj).2]
  · intro j hj
    have r := hr j hj
    unfold e
    push_cast at r ⊢
    linear_combination r

private theorem maass_sq (t : ℝ) (k : ℤ) :
    maassA t k ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem maass_id (t : ℝ) (d k : ℤ) :
    maassA t k ^ 2 + maassA t (k + d - 1) ^ 2 - (d : ℝ) * ((d : ℝ) - 1) =
      2 * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * maassLambda t ∧
    maassB t d k ^ 2 =
      (((k : ℝ) + 1 / 2) * ((k : ℝ) + (d : ℝ) + 1 / 2) + t ^ 2) ^ 2 +
        (d : ℝ) ^ 2 * t ^ 2 := by
  unfold maassB maassLambda
  rw [mul_pow, maass_sq, maass_sq, maass_sq]
  push_cast
  constructor <;> ring

private theorem reflected_edge (t : ℝ) (d k : ℤ) :
    maassB t d (-k-d) = maassB t d (k-1) := by
  have flip (m : ℤ) : maassA t (-m) = maassA t (m-1) := by
    unfold maassA
    push_cast
    ring_nf
  unfold maassB
  rw [show -k-d+d = -k by ring, flip, show -k-d = -(k+d) by ring, flip,
    show k-1+d = k+d-1 by ring, mul_comm]

private theorem reflect (t : ℝ) (d : ℤ) (μ : ℝ) (I : ℤ → ℂ)
    (hr : SatisfiesMaassCasimirRec t d μ I) :
    SatisfiesMaassCasimirRec t d μ (fun k => I (-k-d)) := by
  intro k
  have h := hr (-k-d)
  have hm : maassB t d (-k-d-1) = maassB t d k := by
    rw [show -k-d-1 = -(k+1)-d by ring, reflected_edge, add_sub_cancel_right]
  rw [reflected_edge, hm, show -k-d+1 = -(k-1)-d by ring,
    show -k-d-1 = -(k+1)-d by ring, add_comm] at h
  have hh : (2:ℝ)*((-k-d:ℤ):ℝ)*(((-k-d:ℤ):ℝ)+d) = 2*k*((k:ℝ)+d) := by
    push_cast
    ring
  rw [hh] at h
  exact h

private theorem rationalize {b x D k : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hk : 0 < k)
    (hx : k^2/2 ≤ x) (he : b^2 = x^2 + D) :
    0 ≤ b-x ∧ b-x ≤ D/k^2 := by
  have bx : x ≤ b := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hb (by linarith)
  refine ⟨sub_nonneg.mpr bx, (le_div_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ ≤ (b-x)*(b+x) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr bx)
    _ = D := by linarith

private theorem defect (t : ℝ) (d k : ℤ) (hk : 2 * |d| + 2 ≤ k) :
    0 ≤ maassDefect t d k ∧
    maassDefect t d k ≤ 2 * (d : ℝ) ^ 2 * t ^ 2 / (k : ℝ) ^ 2 := by
  have h : (2:ℝ) * |(d:ℝ)| + 2 ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith [abs_nonneg (d:ℝ)]
  have pos (j : ℤ) : 0 ≤ maassB t d j := by unfold maassB maassA; positivity
  have lo : (k:ℝ)/2+1/2 ≤ (k:ℝ)+d-1/2 := by linarith [neg_le_abs (d:ℝ)]
  have aux (j : ℤ) (hj : k-1 ≤ j) :
      (k:ℝ)^2/2 ≤ ((j:ℝ)+1/2)*((j:ℝ)+d+1/2) + t^2 := by
    have hj' : (k:ℝ)-1 ≤ j := by exact_mod_cast hj
    have ku : 2 ≤ (k:ℝ) := by linarith [abs_nonneg (d:ℝ)]
    have hu : (k:ℝ)-1/2 ≤ (j:ℝ)+1/2 := by linarith
    have hv : (k:ℝ)/2+1/2 ≤ (j:ℝ)+d+1/2 := by linarith
    linarith only [mul_le_mul hu hv (by linarith) (by linarith), ku, sq_nonneg t]
  have hj (j : ℤ) (hj : k-1 ≤ j) :=
    rationalize (pos j) (by positivity) kp (aux j hj) (maass_id t d j).2
  obtain ⟨ha, ha'⟩ := hj k (by omega)
  obtain ⟨hb, hb'⟩ := hj (k-1) le_rfl
  unfold maassDefect maassLambda
  push_cast at hb hb'
  rw [show 2 * (d:ℝ)^2 * t^2 / (k:ℝ)^2 = 2 * ((d:ℝ)^2 * t^2 / (k:ℝ)^2) by ring]
  constructor <;> linarith only [ha, ha', hb, hb']

private theorem holo_id (ℓ : ℕ) (d k : ℤ) (hk : (ℓ : ℤ) ≤ k) (hkd : (ℓ : ℤ) ≤ k + d) :
    holoB ℓ d k ^ 2 =
      (((k : ℝ) + 1 / 2) * ((k : ℝ) + (d : ℝ) + 1 / 2) - ((ℓ : ℝ) - 1 / 2) ^ 2) ^ 2 -
        (d : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ^ 2 := by
  have h (i : ℤ) (hi : (ℓ : ℤ) ≤ i) :
      holoA ℓ i ^ 2 = ((i : ℝ) + ℓ) * ((i : ℝ) - ℓ + 1) := by
    have hi' : (ℓ:ℝ) ≤ i := by exact_mod_cast hi
    exact Real.sq_sqrt (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) (by linarith))
  unfold holoB
  rw [mul_pow, h k hk, h _ hkd]
  push_cast
  ring

private theorem envelope {T U M x y : ℝ} (hT : 1 ≤ T) (hU : 2 ≤ U)
    (hx : 0 ≤ x) (hm : x ≤ M) (hy : 0 < y)
    (ht : ∀ N : ℕ, 1000000*T*U^2 ≤ N → 2*(N:ℝ) < y →
      y*x^4 ≤ 2*N*(200*U*M)^4) :
    x ≤ 1000 * U^3 * M * (T/y)^((1:ℝ)/8) := by
  let N := ⌈1000000*T*U^2⌉₊
  have up : 0 < U := by linarith
  have tp : 0 < T := by linarith
  have mp : 0 ≤ M := hx.trans hm
  have hn : 1000000*T*U^2 ≤ N := Nat.le_ceil _
  have hg : 1 ≤ T*U^2 := one_le_mul_of_one_le_of_one_le hT (by nlinarith)
  have hN : 2*(N:ℝ) ≤ 4000000*T*U^2 := by
    have hlt : (N:ℝ) < 1000000*T*U^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, hg]
  have h4 : y*x^4 ≤ 2*N*(200*U*M)^4 := by
    rcases le_or_gt y (2*(N:ℝ)) with h|h
    · exact mul_le_mul h (pow_le_pow_left₀ hx (show x ≤ 200*U*M by nlinarith) 4)
        (by positivity) (by positivity)
    exact ht N hn h
  have h8 : y*x^8 ≤ T * (1000*U^3*M)^8 := by
    calc
      _ = (y*x^4) * x^4 := by ring
      _ ≤ (4000000*T*U^2*(200*U*M)^4)*M^4 := mul_le_mul
        (h4.trans (mul_le_mul_of_nonneg_right hN (by positivity)))
        (pow_le_pow_left₀ hx hm 4) (by positivity) (by positivity)
      _ = (4000000*200^4 : ℝ) * U^6 * (T*M^8) := by ring
      _ ≤ (1000:ℝ)^8 * U^24 * (T*M^8) := by
        have hu : U^6 ≤ U^24 := pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by norm_num) hu (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ T/y),
    show (1:ℝ)/8*(↑(8:ℕ):ℝ) = 1 by norm_num, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ hy]
  linarith only [h8]

private theorem threshold {T U : ℝ} {d : ℤ} {N : ℕ}
    (hT : 1 ≤ T) (hU : 2 ≤ U) (hd : |(d:ℝ)| ≤ U) (hn : 1000000*T*U^2 ≤ N) :
    T + |(d:ℝ)| + 2 ≤ (N:ℝ) := by
  have aux : T*U^2 ≥ U^2 := by nlinarith [mul_le_mul_of_nonneg_right hT (sq_nonneg U)]
  have aux' : T*U^2 ≥ T := le_mul_of_one_le_right (by linarith) (by nlinarith)
  nlinarith

private theorem positive {N : ℕ} {T M U μ s : ℝ} {d : ℤ} {b : ℤ → ℝ} {I : ℤ → ℂ}
    (hT : 1 ≤ T) (hU : 2 ≤ U) (hm : |μ| ≤ U) (hd : |(d:ℝ)| ≤ U)
    (hs : |s| ≤ T^2) (hμ : 1/4 ≤ μ ∨ μ ≤ -30) (hn : 1000000*T*U^2 ≤ N)
    (h : ∀ j : ℤ, (N:ℤ) ≤ j → ‖I j‖ ≤ M)
    (hb : ∀ j : ℤ, (N:ℤ) ≤ j+1 → b j =
      Real.sqrt ((((j:ℝ)+1/2)^2+s)*(((j:ℝ)+d+1/2)^2+s)))
    (hr : ∀ j : ℤ, (N:ℤ) ≤ j → (b j:ℂ)*I (j+1) + (b (j-1):ℂ)*I (j-1) =
      ((2*(j:ℝ)*(j+d)+2*(s+1/4)-μ : ℝ):ℂ)*I j)
    {k : ℤ} (hk : (N:ℤ) ≤ k) : (k:ℝ) * ‖I k‖^4 ≤ N * (200*U*M)^4 := by
  have npos : 0 < N := by
    have := threshold hT hU hd hn
    exact_mod_cast (show (0:ℝ) < N by linarith [abs_nonneg (d:ℝ)])
  have step (j : ℕ) (hj : N ≤ j) :
      (b j : ℂ)*I ↑(j+1:ℕ) + (b ↑(j-1:ℕ):ℂ)*I ↑(j-1:ℕ) =
        ((2*(j:ℝ)*(j+d)+2*(s+1/4)-μ : ℝ):ℂ)*I j := by
    have hh := hr j (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast at hh ⊢
    exact hh
  have bd (j : ℕ) (hj : N ≤ j+1) : b j =
      Real.sqrt ((((j:ℝ)+1/2)^2+s)*(((j:ℝ)+d+1/2)^2+s)) := by
    simpa using hb j (by omega)
  have r := signed_tail (b := fun j => b j) (I := fun j => I j)
    hT hU hm hd hs hμ hn (fun j hj => h j (by omega)) bd step
    (by omega : N ≤ k.toNat)
  rw [Int.toNat_of_nonneg (by omega)] at r
  have hcast : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)
  rw [hcast] at r
  exact r

private theorem maass_tail {t μ M U : ℝ} {d : ℤ} {I : ℤ → ℂ} {N : ℕ}
    (ht : 1 ≤ t) (hU : 2 ≤ U) (hm : |μ| ≤ U) (hd : |(d:ℝ)| ≤ U)
    (hs : 1/4 ≤ μ ∨ μ ≤ -30) (hn : 1000000*t*U^2 ≤ N)
    (hr : SatisfiesMaassCasimirRec t d μ I) (hI : ∀ j, ‖I j‖ ≤ M)
    {k : ℤ} (hk : (N:ℤ) ≤ k) : (k:ℝ) * ‖I k‖^4 ≤ N * (200*U*M)^4 := by
  apply positive (b := maassB t d) (s := t^2) ht hU hm hd (by simp) hs hn
    (fun j _ => hI j) _ _ hk
  · intro j _
    unfold maassB maassA
    rw [Real.sqrt_mul (by positivity)]
    push_cast
    rfl
  · intro j _
    simpa only [maassLambda, add_comm ((1:ℝ)/4) (t^2)] using hr j

private theorem maass_decay (t : ℝ) (d : ℤ) (μ M : ℝ) (I : ℤ → ℂ)
    (ht : 3 ≤ t) (hs : 1/4 ≤ μ ∨ μ ≤ -30) (_hM : 0 ≤ M)
    (hr : SatisfiesMaassCasimirRec t d μ I) (hI : ∀ j, ‖I j‖ ≤ M)
    (k : ℤ) (hk : k ≠ 0) :
    ‖I k‖ ≤ 1000 * (2 + |μ| + |(d : ℝ)|)^3 * M * (t / |(k : ℝ)|)^((1:ℝ)/8) := by
  let U := 2 + |μ| + |(d:ℝ)|
  have hU : 2 ≤ U := by unfold U; linarith [abs_nonneg μ, abs_nonneg (d:ℝ)]
  have hm : |μ| ≤ U := by unfold U; linarith [abs_nonneg (d:ℝ)]
  have hd : |(d:ℝ)| ≤ U := by unfold U; linarith [abs_nonneg μ]
  have hT : 1 ≤ t := by linarith
  refine envelope hT hU (norm_nonneg _) (hI k)
    (abs_pos.mpr (by exact_mod_cast hk)) ?_
  intro N hn hy
  have hNd := threshold hT hU hd hn
  have np := Nat.cast_nonneg (α := ℝ) N
  rcases lt_or_gt_of_ne hk with hk|hk
  · rw [abs_of_neg (by exact_mod_cast hk : (k:ℝ) < 0)] at hy ⊢
    have hj : (N:ℝ) ≤ ((-k-d:ℤ):ℝ) := by
      push_cast
      linarith [le_abs_self (d:ℝ)]
    have h := maass_tail hT hU hm hd hs hn (reflect t d μ I hr)
      (fun j => hI (-j-d)) (by exact_mod_cast hj : (N:ℤ) ≤ -k-d)
    rw [show -(-k-d)-d = k by ring] at h
    push_cast at h
    have hu : -(k:ℝ) ≤ 2*(-(k:ℝ)-d) := by linarith [le_abs_self (d:ℝ)]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ ‖I k‖^4 by positivity), h]
  · rw [abs_of_pos (by exact_mod_cast hk : 0 < (k:ℝ))] at hy ⊢
    have hj : (N:ℤ) ≤ k := by exact_mod_cast (show (N:ℝ) ≤ k by linarith)
    have h := maass_tail hT hU hm hd hs hn hr hI hj
    linarith only [h, show 0 ≤ N*(200*U*M)^4 by positivity]

private theorem holo_decay (ℓ : ℕ) (d : ℤ) (μ M : ℝ) (I : ℤ → ℂ)
    (hl : 6 ≤ ℓ) (hs : 1/4 ≤ μ ∨ μ ≤ -30) (_hM : 0 ≤ M)
    (hr : SatisfiesHoloCasimirRec ℓ d μ I)
    (hI : ∀ j : ℤ, (ℓ:ℤ) ≤ j → (ℓ:ℤ) ≤ j+d → ‖I j‖ ≤ M)
    (k : ℤ) (hk : (ℓ:ℤ) ≤ k) (hkd : (ℓ:ℤ) ≤ k+d) :
    ‖I k‖ ≤ 1000 * (2 + |μ| + |(d : ℝ)|)^3 * M * ((ℓ:ℝ) / (k : ℝ))^((1:ℝ)/8) := by
  let U := 2 + |μ| + |(d:ℝ)|
  have hU : 2 ≤ U := by unfold U; linarith [abs_nonneg μ, abs_nonneg (d:ℝ)]
  have hm : |μ| ≤ U := by unfold U; linarith [abs_nonneg (d:ℝ)]
  have hd : |(d:ℝ)| ≤ U := by unfold U; linarith [abs_nonneg μ]
  have hT : 1 ≤ (ℓ:ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
  refine envelope hT hU (norm_nonneg _) (hI k hk hkd)
    (by exact_mod_cast (show 0 < k by omega)) ?_
  intro N hn hy
  have hNd := threshold hT hU hd hn
  have hlN : (ℓ:ℤ) + 1 ≤ N := by
    exact_mod_cast (show (ℓ:ℝ) + 1 ≤ N by linarith [abs_nonneg (d:ℝ)])
  have hdN : (ℓ:ℤ) + 1 ≤ N + d := by
    exact_mod_cast (show (ℓ:ℝ)+1 ≤ (N:ℝ)+d by linarith [neg_le_abs (d:ℝ)])
  have upper : (N:ℤ) ≤ k := by
    exact_mod_cast (show (N:ℝ) ≤ k by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hq : |-((ℓ:ℝ)-1/2)^2| ≤ (ℓ:ℝ)^2 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have major : (k:ℝ) * ‖I k‖^4 ≤ N * (200*U*M)^4 := by
    apply positive (b := holoB ℓ d) hT hU hm hd hq hs hn
      (fun j hj => hI j (by omega) (by omega)) _ _ upper
    · intro j hj
      have hj' : (ℓ:ℝ) ≤ j := by exact_mod_cast (show (ℓ:ℤ) ≤ j by omega)
      have se : 0 ≤ ((j:ℝ)+1/2)^2 + -((ℓ:ℝ)-1/2)^2 := by
        nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2]
      rw [Real.sqrt_mul se]
      unfold holoB holoA
      push_cast
      congr 2 <;> ring
    · intro j hj
      rw [hr j (by omega) (by omega)]
      unfold holoLambda
      push_cast
      ring
  linarith only [major, show 0 ≤ N*(200*U*M)^4 by positivity]

end CasimirDecay

open EffectiveQUE.CasimirDecay

/-- Exact algebraic identities, reflection, a defect estimate, and decay for
bounded solutions of both Casimir recurrences. The decay constants are 1000. -/
public theorem target1_casimir_recurrence_decay :
    (∀ (t : ℝ) (d k : ℤ),
      maassA t k ^ 2 + maassA t (k + d - 1) ^ 2 - (d : ℝ) * ((d : ℝ) - 1) =
        2 * (k : ℝ) * ((k : ℝ) + (d : ℝ)) + 2 * maassLambda t ∧
      maassB t d k ^ 2 =
        (((k : ℝ) + 1 / 2) * ((k : ℝ) + (d : ℝ) + 1 / 2) + t ^ 2) ^ 2 +
          (d : ℝ) ^ 2 * t ^ 2) ∧
    (∀ (t : ℝ) (d : ℤ) (μ : ℝ) (I : ℤ → ℂ),
      SatisfiesMaassCasimirRec t d μ I →
      SatisfiesMaassCasimirRec t d μ (fun k' => I (-k' - d))) ∧
    (∀ (t : ℝ) (d k : ℤ), 2 * |d| + 2 ≤ k →
      0 ≤ maassDefect t d k ∧
      maassDefect t d k ≤ 2 * (d : ℝ) ^ 2 * t ^ 2 / (k : ℝ) ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (t : ℝ) (d : ℤ) (μ M : ℝ) (I : ℤ → ℂ),
        3 ≤ t → (1 / 4 ≤ μ ∨ μ ≤ -30) → 0 ≤ M →
        SatisfiesMaassCasimirRec t d μ I →
        (∀ k : ℤ, ‖I k‖ ≤ M) →
        ∀ k : ℤ, k ≠ 0 →
          ‖I k‖ ≤ C * (2 + |μ| + |(d : ℝ)|) ^ 3 * M * (t / |(k : ℝ)|) ^ ((1 : ℝ) / 8)) ∧
    (∀ (ℓ : ℕ) (d k : ℤ), (ℓ : ℤ) ≤ k → (ℓ : ℤ) ≤ k + d →
      holoB ℓ d k ^ 2 =
        (((k : ℝ) + 1 / 2) * ((k : ℝ) + (d : ℝ) + 1 / 2) - ((ℓ : ℝ) - 1 / 2) ^ 2) ^ 2 -
          (d : ℝ) ^ 2 * ((ℓ : ℝ) - 1 / 2) ^ 2) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℕ) (d : ℤ) (μ M : ℝ) (I : ℤ → ℂ),
        6 ≤ ℓ → (1 / 4 ≤ μ ∨ μ ≤ -30) → 0 ≤ M →
        SatisfiesHoloCasimirRec ℓ d μ I →
        (∀ k : ℤ, (ℓ : ℤ) ≤ k → (ℓ : ℤ) ≤ k + d → ‖I k‖ ≤ M) →
        ∀ k : ℤ, (ℓ : ℤ) ≤ k → (ℓ : ℤ) ≤ k + d →
          ‖I k‖ ≤ C * (2 + |μ| + |(d : ℝ)|) ^ 3 * M * ((ℓ : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / 8)) := by
  exact ⟨maass_id, reflect, defect, ⟨1000, by norm_num, maass_decay⟩,
    holo_id, ⟨1000, by norm_num, holo_decay⟩⟩

end
end EffectiveQUE
