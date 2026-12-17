-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.SievePeriods
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logarithmic first moment for the sieve weights

Legendre's formula bounds the local prime sum using the factorial. The
first moment then shows that moduli at most z⁸ retain at least half the
mass. This argument does not require a prime number theorem.
-/

noncomputable section
namespace EffectiveQUE.PairSieve
open Finset Real

private theorem prime_bound (P : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ P, 2 * log p / p ≤ 4 * log n := by
  let f := fun p : ℕ => (↑((n.factorial).factorization p):ℝ) * log p
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have sub : P ⊆ n.factorial.primeFactors := by
    intro p hq
    obtain ⟨hpr,hnp⟩ := hp p hq
    exact Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_factorial hpr.pos hnp, Nat.factorial_ne_zero n⟩
  have fac : ∑ p ∈ n.factorial.primeFactors, f p = log (n.factorial:ℝ) := by
    have hcast : (n.factorial:ℝ) = ∏ p ∈ n.factorial.primeFactors,
        (p:ℝ)^((n.factorial).factorization p) := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
    rw [hcast, Real.log_prod]
    · simp only [f, Real.log_pow]
    · intro p hq
      have := (Nat.mem_primeFactors.mp hq).1.pos
      positivity
  have ub : ∑ p ∈ P, f p ≤ (n:ℝ)*log n := by
    calc
      _ ≤ ∑ p ∈ n.factorial.primeFactors, f p := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro p hp' _
        exact mul_nonneg (by positivity)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from (Nat.mem_primeFactors.mp hp').1.pos)))
      _ = _ := fac
      _ ≤ log ((n:ℝ)^n) := by
        apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
        exact_mod_cast Nat.factorial_le_pow n
      _ = _ := Real.log_pow _ _
  apply le_of_mul_le_mul_left _ np
  rw [mul_sum]
  apply le_trans _ (show 4 * ∑ p ∈ P, f p ≤ (n:ℝ)*(4*log n) by linarith only [ub])
  rw [mul_sum]
  refine sum_le_sum fun p hq => ?_
  obtain ⟨hpr, hpn⟩ := hp p hq
  have pp : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have lp : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hpr.pos))
  have low : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hpr (Nat.lt_add_of_pos_right (by decide : 0 < 2))]
    simpa only [pow_one] using (single_le_sum
      (f := fun i => n/p^i) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < Nat.log p n + 2 by omega)))
  have aux : n ≤ 2 * (n.factorial.factorization p) * p := by
    have hv := Nat.mod_lt n hpr.pos
    have hd : 1 ≤ n/p := Nat.div_pos hpn hpr.pos
    nlinarith [Nat.div_add_mod n p, Nat.mul_le_mul_left p low, Nat.mul_le_mul_left p hd]
  have aux' : (n:ℝ) ≤ 2 * ((n.factorial.factorization p):ℝ) * p := by exact_mod_cast aux
  unfold f
  rw [← mul_div_assoc, div_le_iff₀ pp]
  linarith only [mul_le_mul_of_nonneg_right aux' lp]

private theorem local_balance {p : ℕ} (h : 2 < p) :
    localMass p * log p = (1 + localMass p) * (2 * log p / p) := by
  have hp : 0 < (p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast h)
  have ht : (0:ℝ) < p := by linarith
  unfold localMass
  field_simp
  ring

private theorem moment (P : Finset ℕ) (hp : ∀ p ∈ P, 2 < p) :
    ∑ s ∈ P.powerset, mass s * log (modulus s) =
      (∏ p ∈ P, (1 + localMass p)) * ∑ p ∈ P, 2 * log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [mass, modulus]
  | @insert p P h ih =>
    have hp' (q : ℕ) (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have h0 := hp p (mem_insert_self ..)
    have ins (s : Finset ℕ) (hs : s ∈ P.powerset) :
        mass (insert p s) * log (modulus (insert p s)) =
          localMass p * (mass s * log (modulus s)) + localMass p * log p * mass s := by
      have hn : p ∉ s := fun hq => h (mem_powerset.mp hs hq)
      have hp0 : 0 < p := by omega
      have mo : 0 < modulus s := prod_pos fun q hq => lt_trans (by decide : 0 < 2)
        (hp' q (mem_powerset.mp hs hq))
      rw [show mass (insert p s) = localMass p * mass s by simp [mass,hn],
        show modulus (insert p s) = p * modulus s by simp [modulus, hn],
        Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert h, sum_congr rfl ins, sum_add_distrib, ← mul_sum, ← mul_sum,
      ih hp', prod_insert h, sum_insert h]
    rw [local_balance h0, show ∑ s ∈ P.powerset, mass s = ∏ p ∈ P, (1 + localMass p)
      from (prod_one_add P).symm]
    ring


private theorem mass_one {P : Finset ℕ} {Q : ℝ} (hp : ∀ p ∈ P, 2 < p) (hq : 1 ≤ Q) :
    1 ≤ ∑ s ∈ short P Q, mass s := by
  have empty : (∅ : Finset ℕ) ∈ short P Q := by simp [short, modulus, hq]
  rw [show (1:ℝ) = mass ∅ by simp [mass]]
  exact single_le_sum (fun s hs => prod_nonneg fun p h =>
    (local_pos (hp p (mem_powerset.mp (mem_filter.mp hs).1 h))).le) empty

private theorem rankin {P : Finset ℕ} {z : ℝ}
    (hz : 1 < z) (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ (p:ℝ) ≤ z) :
    ∏ p ∈ P, (1 + localMass p) ≤ 2 * ∑ s ∈ short P (z^8), mass s := by
  let W := ∏ p ∈ P, (1 + localMass p)
  have hp' (p : ℕ) (h : p ∈ P) := (hp p h).2.1
  have hw : 0 ≤ W := prod_nonneg fun p h => add_nonneg zero_le_one (local_pos (hp' p h)).le
  have hn : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz.le)
  have hl : 0 < log z := Real.log_pos hz
  have hh : ∑ s ∈ P.powerset, mass s * log (modulus s) ≤ W * (4*log z) := by
    rw [moment P hp']
    apply mul_le_mul_of_nonneg_left _ hw
    apply le_trans (prime_bound P hn (fun p h => ⟨(hp p h).1, Nat.le_floor (hp p h).2.2⟩))
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.floor_le (by linarith))) (by norm_num)
  have step (s : Finset ℕ) (hs : s ∈ P.powerset) :
      8*log z * mass s ≤ mass s * log (modulus s) +
        8*log z * (if (modulus s:ℝ) ≤ z^8 then mass s else 0) := by
    have hm : 0 ≤ mass s := prod_nonneg fun p h =>
      (local_pos (hp' p (mem_powerset.mp hs h))).le
    split
    · have h1 : 0 < modulus s := prod_pos fun p h => (hp p (mem_powerset.mp hs h)).1.pos
      exact le_add_of_nonneg_left (mul_nonneg hm
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ modulus s from h1))))
    · rename_i h
      have hlog := Real.log_le_log (by positivity : 0 < z^8) (le_of_not_ge h)
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith only [mul_le_mul_of_nonneg_left hlog hm]
  have hsum := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter] at hsum
  have hw' : ∑ s ∈ P.powerset, mass s = W := (prod_one_add P).symm
  rw [hw'] at hsum
  apply le_of_mul_le_mul_left _ hl
  change log z * W ≤ log z * (2 * ∑ s ∈ short P (z^8), mass s)
  unfold short
  linarith only [hh, hsum]

private theorem cancel_product {P : Finset ℕ} (hp : ∀ p ∈ P, 2 < p) :
    (∏ p ∈ P, (1 + localMass p)) * (∏ p ∈ P, (1 - 2/(p:ℝ))) = 1 := by
  rw [← prod_mul_distrib]
  refine prod_eq_one fun p h => ?_
  have pp : 0 < (p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hp p h)
  have hp' : (0:ℝ) < p := by linarith
  unfold localMass
  field_simp
  ring

/-- Count of simultaneous survivors on a progression. V bounds the interval
length up to a factor of two, and absorbs the last-period error z⁴⁸. -/
public theorem count {P : Finset ℕ} {L : ℕ} {h : ℤ} {z V : ℝ} (hz : 1 < z)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ L ∧ ¬ (p:ℤ) ∣ h ∧ (p:ℝ) ≤ z)
    (hv : (z^8)^6 ≤ V) (x n : ℕ) (hn : (n:ℝ) ≤ 2*V)
    (A : Finset ℕ) (ha : A ⊆ range n)
    (hav : ∀ i ∈ A, ∀ p ∈ P, ¬ p ∣ x+L*i ∧ ¬ (p:ℤ) ∣ ↑(x+L*i:ℕ) + h) :
    (A.card:ℝ) ≤ 6*V*∏ p ∈ P, (1 - 2/(p:ℝ)) := by
  let S := ∑ s ∈ short P (z^8), mass s
  let W := ∏ p ∈ P, (1+localMass p)
  have hq : 1 ≤ z^8 := one_le_pow₀ hz.le
  have h2 := fun p (h : p ∈ P) => (hp p h).2.1
  have h1 : 1 ≤ S := mass_one h2 hq
  have hw : 0 < W := prod_pos fun p h => add_pos zero_lt_one (local_pos (h2 p h))
  have hw' : W ≤ 2*S := rankin hz (fun p h =>
    ⟨(hp p h).1, h2 p h, (hp p h).2.2.2.2⟩)
  have hs : (A.card:ℝ) * S^2 ≤ n*S + (z^8)^6 := sift
    (fun p h => ⟨(hp p h).1, h2 p h, (hp p h).2.2.1, (hp p h).2.2.2.1⟩)
    hq x n A ha hav
  have vp : 0 ≤ V := (by positivity : 0 ≤ (z^8)^6).trans hv
  have h3 : (A.card:ℝ)*S ≤ 3*V := by
    apply le_of_mul_le_mul_right _ (show 0 < S by linarith)
    linarith only [hs, hv, mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ S),
      mul_le_mul_of_nonneg_left h1 vp]
  apply le_of_mul_le_mul_left _ hw
  rw [mul_left_comm, show W * _ = 1 from cancel_product h2, mul_one]
  linarith only [h3, mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) A.card)]

end EffectiveQUE.PairSieve
