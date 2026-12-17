-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target 5 — Generalized Laguerre Polynomials, Exact Inverse Moment, and Markov Bounds (Section 9.2)

Proves the raising operator identity, Pascal summation, three-term recurrence, exact
`L²((0, ∞), x^α e^{-x} dx)` orthogonality, exact `j`-independent inverse moment `1/α`, exact mean
and variance (Appendix A Table 2), uniform `m`-th positive moment bounds, and Markov tail bounds.
-/

@[expose] public section

namespace EffectiveQUE

open scoped BigOperators
open MeasureTheory

/-! #### Part 1: Gamma-factorial integrals and binomial helper -/

private lemma choose_mul_succ_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h2
    have hfac_pos : 0 < Nat.factorial k * Nat.factorial (n - k) :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    have hmul : ((n + 1) * Nat.choose n k) * (Nat.factorial k * Nat.factorial (n - k)) =
        ((k + 1) * Nat.choose (n + 1) (k + 1)) * (Nat.factorial k * Nat.factorial (n - k)) := by
      calc
        ((n + 1) * Nat.choose n k) * (Nat.factorial k * Nat.factorial (n - k))
            = (n + 1) * (Nat.choose n k * Nat.factorial k * Nat.factorial (n - k)) := by ring
        _ = (n + 1) * Nat.factorial n := by rw [h1]
        _ = Nat.factorial (n + 1) := (Nat.factorial_succ n).symm
        _ = Nat.choose (n + 1) (k + 1) * Nat.factorial (k + 1) * Nat.factorial (n - k) := h2.symm
        _ = Nat.choose (n + 1) (k + 1) * ((k + 1) * Nat.factorial k) * Nat.factorial (n - k) := by
              rw [Nat.factorial_succ]
        _ = ((k + 1) * Nat.choose (n + 1) (k + 1)) * (Nat.factorial k * Nat.factorial (n - k)) := by
              ring
    exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
  · have hlt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
    simp

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-x)) (Set.Ioi 0) volume := by
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((n : ℝ) + 1 - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine hconv.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  have hexp : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [hexp, Real.rpow_natCast, mul_comm]

private lemma integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x) = (Nat.factorial n : ℝ) := by
  have hG := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial n] at hG
  rw [hG]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have hexp : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [hexp, Real.rpow_natCast, mul_comm]

/-! #### Part 2: Finite-difference identity for Laguerre orthogonality -/

private lemma alt_choose_sum_pow (j m : ℕ) (hm : m ≤ j) :
    ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (i : ℝ) ^ m =
      if m = j then (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) else 0 := by
  induction j generalizing m with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    simp
  | succ j ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hne0 : (0 : ℕ) ≠ j + 1 := Nat.zero_ne_add_one j
      simp only [pow_zero, mul_one, hne0, ↓reduceIte]
      have hbin : ∑ i ∈ Finset.range (j + 1 + 1),
          (-1 : ℝ) ^ i * (1 : ℝ) ^ (j + 1 - i) * (Nat.choose (j + 1) i : ℝ) =
            ((-1 : ℝ) + 1) ^ (j + 1) := by
        rw [add_pow]
      have h0 : ((-1 : ℝ) + 1) ^ (j + 1) = 0 := by simp
      rw [← h0, ← hbin]
      refine Finset.sum_congr rfl fun i _ => by ring
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hm' : m' ≤ j := Nat.le_of_succ_le_succ hm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m'), mul_zero, add_zero]
      have hrew : ∀ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (i + 1) * (Nat.choose (j + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (m' + 1) =
            -(((j + 1 : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ m') := by
        intro i _
        have hchoose : (Nat.choose (j + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
            ((j + 1 : ℕ) : ℝ) * (Nat.choose j i : ℝ) := by
          have hnat : Nat.choose (j + 1) (i + 1) * (i + 1) = (j + 1) * Nat.choose j i := by
            linarith [choose_mul_succ_eq j i]
          exact_mod_cast hnat
        calc
          (-1 : ℝ) ^ (i + 1) * (Nat.choose (j + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (m' + 1)
              = (-1) * (-1 : ℝ) ^ i * ((Nat.choose (j + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
                  ((i + 1 : ℕ) : ℝ) ^ m' := by rw [pow_succ', pow_succ]; ring
          _ = (-1) * (-1 : ℝ) ^ i * (((j + 1 : ℕ) : ℝ) * (Nat.choose j i : ℝ)) *
                  ((i + 1 : ℕ) : ℝ) ^ m' := by rw [hchoose]
          _ = -(((j + 1 : ℕ) : ℝ)) *
                  ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ m') := by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      have hexp : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) ^ m' =
          ∑ r ∈ Finset.range (m' + 1), (Nat.choose m' r : ℝ) * (i : ℝ) ^ r := by
        intro i
        rw [Nat.cast_add, Nat.cast_one, add_pow]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hinner : ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * ((i + 1 : ℕ) : ℝ) ^ m' =
            ∑ r ∈ Finset.range (m' + 1), (Nat.choose m' r : ℝ) *
              (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (i : ℝ) ^ r) := by
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hinner]
      have hsum_r : ∑ r ∈ Finset.range (m' + 1), (Nat.choose m' r : ℝ) *
          (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (i : ℝ) ^ r) =
            if m' = j then (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) else 0 := by
        have hterm : ∀ r ∈ Finset.range (m' + 1),
            (Nat.choose m' r : ℝ) *
              (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (i : ℝ) ^ r) =
            if r = j then (Nat.choose m' j : ℝ) * ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ)) else 0 := by
          intro r hr
          have hr_le : r ≤ j := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hm'
          rw [ih r hr_le]
          by_cases hrj : r = j
          · simp [hrj]
          · simp [hrj]
        rw [Finset.sum_congr rfl hterm]
        by_cases hmj : m' = j
        · subst hmj
          rw [Finset.sum_ite_eq' (Finset.range (m' + 1)) m']
          simp
        · have hnot : j ∉ Finset.range (m' + 1) := by
            rw [Finset.mem_range]; omega
          rw [Finset.sum_ite_eq' (Finset.range (m' + 1)) j]
          simp [hnot, hmj]
      rw [hsum_r]
      by_cases hmj : m' = j
      · subst hmj
        simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, pow_succ']
        ring
      · simp [hmj]

/-! #### Part 3: Polynomial & recurrence identities for `genLaguerre` -/

private lemma genLaguerre_raising (α j : ℕ) (x : ℝ) :
    x * deriv (genLaguerre α j) x + ((α + 1 + j : ℕ) : ℝ) * genLaguerre α j x -
      x * genLaguerre α j x = ((j + 1 : ℕ) : ℝ) * genLaguerre α (j + 1) x := by
  have hderiv : HasDerivAt (genLaguerre α j)
      (∑ i ∈ Finset.range (j + 1),
        (Nat.choose (j + α) (j - i) : ℝ) *
          (if i = 0 then 0 else -((-x) ^ (i - 1) / (Nat.factorial (i - 1) : ℝ)))) x := by
    unfold genLaguerre
    have hfun : (fun y : ℝ => ∑ i ∈ Finset.range (j + 1),
        (Nat.choose (j + α) (j - i) : ℝ) * (-y) ^ i / (Nat.factorial i : ℝ)) =
        fun y => ∑ i ∈ Finset.range (j + 1),
          (Nat.choose (j + α) (j - i) : ℝ) * ((-y) ^ i / (Nat.factorial i : ℝ)) := by
      funext y; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine HasDerivAt.const_mul _ ?_
    cases i with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const x (1 : ℝ)
    | succ i' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun y : ℝ => (-y) ^ (i' + 1))
          (((i' + 1 : ℕ) : ℝ) * (-x) ^ i' * (-1 : ℝ)) x := by
        have hneg : HasDerivAt (fun y : ℝ => -y) (-1 : ℝ) x := (hasDerivAt_id x).neg
        simpa using hneg.fun_pow (i' + 1)
      have h2 := h1.div_const (Nat.factorial (i' + 1) : ℝ)
      convert h2 using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((i' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  rw [hderiv.deriv]
  have hmul_deriv : x * ∑ i ∈ Finset.range (j + 1),
      (Nat.choose (j + α) (j - i) : ℝ) *
        (if i = 0 then 0 else -((-x) ^ (i - 1) / (Nat.factorial (i - 1) : ℝ))) =
      ∑ i ∈ Finset.range (j + 2),
        (if i ≤ j then (i : ℝ) * (Nat.choose (j + α) (j - i) : ℝ) else 0) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : (if j + 1 ≤ j then ((j + 1 : ℕ) : ℝ) * (Nat.choose (j + α) (j - (j + 1)) : ℝ) else 0) *
        ((-x) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) = 0 := by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hij, ↓reduceIte]
    cases i with
    | zero => simp
    | succ i' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul, pow_succ']
      have hne : ((i' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  have hterm2 : ((α + 1 + j : ℕ) : ℝ) * genLaguerre α j x =
      ∑ i ∈ Finset.range (j + 2),
        (if i ≤ j then ((α + 1 + j : ℕ) : ℝ) * (Nat.choose (j + α) (j - i) : ℝ) else 0) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : (if j + 1 ≤ j then ((α + 1 + j : ℕ) : ℝ) * (Nat.choose (j + α) (j - (j + 1)) : ℝ) else 0) *
        ((-x) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) = 0 := by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hij, ↓reduceIte]; ring
  have hterm3 : -(x * genLaguerre α j x) =
      ∑ i ∈ Finset.range (j + 2),
        (if 1 ≤ i then (i : ℝ) * (Nat.choose (j + α) (j + 1 - i) : ℝ) else 0) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : (if 1 ≤ 0 then ((0 : ℕ) : ℝ) * (Nat.choose (j + α) (j + 1 - 0) : ℝ) else 0) *
        ((-x) ^ 0 / (Nat.factorial 0 : ℝ)) = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    simp only [hge1, ↓reduceIte, Nat.add_sub_add_right, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hrhs : ((j + 1 : ℕ) : ℝ) * genLaguerre α (j + 1) x =
      ∑ i ∈ Finset.range (j + 2),
        (((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 1 - i) : ℝ)) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [sub_eq_add_neg, hmul_deriv, hterm2, hterm3, hrhs, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  suffices hcoeff :
      (if i ≤ j then (i : ℝ) * (Nat.choose (j + α) (j - i) : ℝ) else 0) +
      (if i ≤ j then ((α + 1 + j : ℕ) : ℝ) * (Nat.choose (j + α) (j - i) : ℝ) else 0) +
      (if 1 ≤ i then (i : ℝ) * (Nat.choose (j + α) (j + 1 - i) : ℝ) else 0) =
      ((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 1 - i) : ℝ) by
    rw [← add_mul, ← add_mul, hcoeff]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero,
      show ¬ (1 : ℕ) ≤ 0 by omega, add_zero]
    have hc : (j + 1 + α) * Nat.choose (j + α) j = (j + 1) * Nat.choose (j + 1 + α) (j + 1) := by
      have h1 := choose_mul_succ_eq (j + α) j
      have h2 : j + α + 1 = j + 1 + α := by omega
      rw [h2] at h1
      exact h1
    have h3 : α + 1 + j = j + 1 + α := by omega
    rw [h3]; exact_mod_cast hc
  · have hge1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    by_cases hij : i ≤ j
    · simp only [hij, hge1, ↓reduceIte]
      set r : ℕ := j - i
      have hr : j + 1 - i = r + 1 := by omega
      rw [hr]
      have hpas : Nat.choose (j + 1 + α) (r + 1) =
          Nat.choose (j + α) r + Nat.choose (j + α) (r + 1) := by
        have : j + 1 + α = (j + α) + 1 := by omega
        rw [this, Nat.choose_succ_succ]
      have hmul : (j + 1 + α) * Nat.choose (j + α) r =
          (r + 1) * Nat.choose (j + 1 + α) (r + 1) := by
        have h1 := choose_mul_succ_eq (j + α) r
        have h2 : j + α + 1 = j + 1 + α := by omega
        rw [h2] at h1
        exact h1
      have hpasR : (Nat.choose (j + 1 + α) (r + 1) : ℝ) =
          (Nat.choose (j + α) r : ℝ) + (Nat.choose (j + α) (r + 1) : ℝ) := by exact_mod_cast hpas
      have hmulR : ((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) r : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (r + 1) : ℝ) := by exact_mod_cast hmul
      have hαeq : ((α + 1 + j : ℕ) : ℝ) = ((j + 1 + α : ℕ) : ℝ) := by push_cast; ring
      have hreq : ((r + 1 : ℕ) : ℝ) + (i : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        have : r + 1 + i = j + 1 := by omega
        exact_mod_cast this
      rw [hαeq]
      calc
        (i : ℝ) * (Nat.choose (j + α) r : ℝ) +
          ((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) r : ℝ) +
          (i : ℝ) * (Nat.choose (j + α) (r + 1) : ℝ)
            = ((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) r : ℝ) +
              (i : ℝ) * ((Nat.choose (j + α) r : ℝ) + (Nat.choose (j + α) (r + 1) : ℝ)) := by ring
        _ = ((r + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (r + 1) : ℝ) +
              (i : ℝ) * (Nat.choose (j + 1 + α) (r + 1) : ℝ) := by rw [hmulR, ← hpasR]
        _ = (((r + 1 : ℕ) : ℝ) + (i : ℝ)) * (Nat.choose (j + 1 + α) (r + 1) : ℝ) := by ring
        _ = ((j + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (r + 1) : ℝ) := by rw [hreq]
    · have hieq : i = j + 1 := by omega
      subst hieq
      simp

private lemma hockey_stick_choose (α j i : ℕ) (hα : 1 ≤ α) (hi : i ≤ j) :
    ∑ m ∈ Finset.Icc i j, Nat.choose (m + (α - 1)) (m - i) = Nat.choose (j + α) (j - i) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij; simp
    · have hi' : i ≤ j := by omega
      have hIcc : Finset.Icc i (j + 1) = insert (j + 1) (Finset.Icc i j) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : j + 1 ∉ Finset.Icc i j := by simp
      rw [hIcc, Finset.sum_insert hnot, ih hi']
      have heq1 : j + 1 + α = (j + α) + 1 := by omega
      have heq2 : j + 1 - i = (j - i) + 1 := by omega
      have heq3 : j + 1 + (α - 1) = j + α := by omega
      rw [heq1, heq2, heq3, Nat.choose_succ_succ]
      ring

private lemma genLaguerre_pascal_sum (α j : ℕ) (x : ℝ) (hα : 1 ≤ α) :
    genLaguerre α j x = ∑ m ∈ Finset.range (j + 1), genLaguerre (α - 1) m x := by
  unfold genLaguerre
  have hrhs : ∑ m ∈ Finset.range (j + 1),
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose (m + (α - 1)) (m - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ) =
      ∑ m ∈ Finset.range (j + 1),
        ∑ i ∈ Finset.range (j + 1),
          if i ≤ m then
            (Nat.choose (m + (α - 1)) (m - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ)
          else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (j + 1)).filter (fun m => i ≤ m) = Finset.Icc i j := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilt]
  have hpull : ∑ m ∈ Finset.Icc i j,
      (Nat.choose (m + (α - 1)) (m - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ) =
      ((∑ m ∈ Finset.Icc i j, Nat.choose (m + (α - 1)) (m - i) : ℕ) : ℝ) *
        (-x) ^ i / (Nat.factorial i : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  rw [hpull, hockey_stick_choose α j i hα hi_le]

private lemma genLaguerre_three_term_zero (α : ℕ) (x : ℝ) :
    x * genLaguerre α 0 x =
      -genLaguerre α 1 x + ((α + 1 : ℕ) : ℝ) * genLaguerre α 0 x := by
  unfold genLaguerre
  simp [Finset.sum_range_succ]
  ring

private lemma genLaguerre_three_term (α j : ℕ) (x : ℝ) :
    x * genLaguerre α (j + 1) x =
      -((j + 2 : ℕ) : ℝ) * genLaguerre α (j + 2) x +
      ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * genLaguerre α (j + 1) x -
      ((j + 1 + α : ℕ) : ℝ) * genLaguerre α j x := by
  have hlhs : x * genLaguerre α (j + 1) x =
      ∑ i ∈ Finset.range (j + 3),
        (if 1 ≤ i then -(i : ℝ) * (Nat.choose (j + 1 + α) (j + 2 - i) : ℝ) else 0) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : (if 1 ≤ 0 then -((0 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 2 - 0) : ℝ) else 0) *
        ((-x) ^ 0 / (Nat.factorial 0 : ℝ)) = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hsub : j + 2 - (i + 1) = j + 1 - i := by omega
    simp only [hge1, ↓reduceIte, hsub, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h1 : -((j + 2 : ℕ) : ℝ) * genLaguerre α (j + 2) x =
      ∑ i ∈ Finset.range (j + 3),
        (-((j + 2 : ℕ) : ℝ) * (Nat.choose (j + 2 + α) (j + 2 - i) : ℝ)) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * genLaguerre α (j + 1) x =
      ∑ i ∈ Finset.range (j + 3),
        (if i ≤ j + 1 then ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 1 - i) : ℝ) else 0) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre; rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : (if j + 2 ≤ j + 1 then ((2 * (j + 1) + α + 1 : ℕ) : ℝ) *
        (Nat.choose (j + 1 + α) (j + 1 - (j + 2)) : ℝ) else 0) *
        ((-x) ^ (j + 2) / (Nat.factorial (j + 2) : ℝ)) = 0 := by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hle, ↓reduceIte]; ring
  have h3 : -(((j + 1 + α : ℕ) : ℝ) * genLaguerre α j x) =
      ∑ i ∈ Finset.range (j + 3),
        (if i ≤ j then -((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) (j - i) : ℝ) else 0) *
          ((-x) ^ i / (Nat.factorial i : ℝ)) := by
    unfold genLaguerre; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast1 : (if j + 2 ≤ j then -((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) (j - (j + 2)) : ℝ) else 0) *
        ((-x) ^ (j + 2) / (Nat.factorial (j + 2) : ℝ)) = 0 := by simp
    have hlast2 : (if j + 1 ≤ j then -((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) (j - (j + 1)) : ℝ) else 0) *
        ((-x) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) = 0 := by simp
    rw [hlast1, hlast2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hle, ↓reduceIte]; ring
  rw [hlhs, sub_eq_add_neg, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ j + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  suffices hcoeff :
      (if 1 ≤ i then -(i : ℝ) * (Nat.choose (j + 1 + α) (j + 2 - i) : ℝ) else 0) =
      (-((j + 2 : ℕ) : ℝ) * (Nat.choose (j + 2 + α) (j + 2 - i) : ℝ)) +
      (if i ≤ j + 1 then ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 1 - i) : ℝ) else 0) +
      (if i ≤ j then -((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) (j - i) : ℝ) else 0) by
    rw [← add_mul, ← add_mul, hcoeff]
  have hC : ∀ (n k : ℕ), k ≤ n →
      (Nat.choose n k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) =
        (Nat.factorial n : ℝ) := by
    intro n k hkn
    have hnat : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkn
    exact_mod_cast hnat
  by_cases hi0 : i = 0
  · subst hi0
    simp only [show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte, Nat.zero_le, Nat.sub_zero]
    have hfac1 : (Nat.choose (j + 2 + α) (j + 2) : ℝ) *
        ((Nat.factorial (j + 2) : ℝ) * (Nat.factorial α : ℝ)) = (Nat.factorial (j + 2 + α) : ℝ) := by
      have := hC (j + 2 + α) (j + 2) (by omega)
      simpa [show j + 2 + α - (j + 2) = α by omega] using this
    have hfac2 : (Nat.choose (j + 1 + α) (j + 1) : ℝ) *
        ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) = (Nat.factorial (j + 1 + α) : ℝ) := by
      have := hC (j + 1 + α) (j + 1) (by omega)
      simpa [show j + 1 + α - (j + 1) = α by omega] using this
    have hfac3 : (Nat.choose (j + α) j : ℝ) *
        ((Nat.factorial j : ℝ) * (Nat.factorial α : ℝ)) = (Nat.factorial (j + α) : ℝ) := by
      have := hC (j + α) j (by omega)
      simpa [show j + α - j = α by omega] using this
    have hne : (Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    have hf1 : (Nat.factorial (j + 2) : ℝ) = ((j + 2 : ℕ) : ℝ) * (Nat.factorial (j + 1) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hf2 : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfa1 : (Nat.factorial (j + 2 + α) : ℝ) =
        ((j + 2 + α : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
      have : j + 2 + α = (j + 1 + α) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    have hfa2 : (Nat.factorial (j + 1 + α) : ℝ) =
        ((j + 1 + α : ℕ) : ℝ) * (Nat.factorial (j + α) : ℝ) := by
      have : j + 1 + α = (j + α) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    have hA : ((j + 2 : ℕ) : ℝ) * (Nat.choose (j + 2 + α) (j + 2) : ℝ) *
        ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) = (Nat.factorial (j + 2 + α) : ℝ) := by
      calc
        _ = (Nat.choose (j + 2 + α) (j + 2) : ℝ) *
              (((j + 2 : ℕ) : ℝ) * (Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) := by ring
        _ = (Nat.choose (j + 2 + α) (j + 2) : ℝ) *
              ((Nat.factorial (j + 2) : ℝ) * (Nat.factorial α : ℝ)) := by rw [← hf1]
        _ = (Nat.factorial (j + 2 + α) : ℝ) := hfac1
    have hC' : ((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) j : ℝ) *
        ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) =
        ((j + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
      calc
        _ = ((j + 1 : ℕ) : ℝ) * (((j + 1 + α : ℕ) : ℝ) *
              ((Nat.choose (j + α) j : ℝ) * ((Nat.factorial j : ℝ) * (Nat.factorial α : ℝ)))) := by
              rw [hf2]; ring
        _ = ((j + 1 : ℕ) : ℝ) * (((j + 1 + α : ℕ) : ℝ) * (Nat.factorial (j + α) : ℝ)) := by rw [hfac3]
        _ = ((j + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by rw [← hfa2]
    calc
      0 * ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) = 0 := zero_mul _
      _ = -((Nat.factorial (j + 2 + α) : ℝ)) +
          ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) -
          ((j + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
            rw [hfa1]; push_cast; ring
      _ = (-((j + 2 : ℕ) : ℝ) * (Nat.choose (j + 2 + α) (j + 2) : ℝ) +
          ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 1) : ℝ) +
          -((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) j : ℝ)) *
          ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) := by
            have hB : ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (j + 1) : ℝ) *
                ((Nat.factorial (j + 1) : ℝ) * (Nat.factorial α : ℝ)) =
                ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
              rw [mul_assoc, hfac2]
            linarith [hA, hB, hC']
  · have hge1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    by_cases hij : i ≤ j
    · have hij1 : i ≤ j + 1 := by omega
      simp only [hge1, hij, hij1, ↓reduceIte]
      set r : ℕ := j - i
      have hr1 : j + 1 - i = r + 1 := by omega
      have hr2 : j + 2 - i = r + 2 := by omega
      rw [hr1, hr2]
      have hfac0 : (Nat.choose (j + 1 + α) (r + 2) : ℝ) *
          ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i - 1) : ℝ)) =
            (Nat.factorial (j + 1 + α) : ℝ) := by
        have := hC (j + 1 + α) (r + 2) (by omega)
        simpa [show j + 1 + α - (r + 2) = α + i - 1 by omega] using this
      have hfac1 : (Nat.choose (j + 2 + α) (r + 2) : ℝ) *
          ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
            (Nat.factorial (j + 2 + α) : ℝ) := by
        have := hC (j + 2 + α) (r + 2) (by omega)
        simpa [show j + 2 + α - (r + 2) = α + i by omega] using this
      have hfac2 : (Nat.choose (j + 1 + α) (r + 1) : ℝ) *
          ((Nat.factorial (r + 1) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
            (Nat.factorial (j + 1 + α) : ℝ) := by
        have := hC (j + 1 + α) (r + 1) (by omega)
        simpa [show j + 1 + α - (r + 1) = α + i by omega] using this
      have hfac3 : (Nat.choose (j + α) r : ℝ) *
          ((Nat.factorial r : ℝ) * (Nat.factorial (α + i) : ℝ)) =
            (Nat.factorial (j + α) : ℝ) := by
        have := hC (j + α) r (by omega)
        simpa [show j + α - r = α + i by omega] using this
      have hne : (Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i) : ℝ) ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      have hfr2 : (Nat.factorial (r + 2) : ℝ) = ((r + 2 : ℕ) : ℝ) * (Nat.factorial (r + 1) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfr1 : (Nat.factorial (r + 1) : ℝ) = ((r + 1 : ℕ) : ℝ) * (Nat.factorial r : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfi : (Nat.factorial (α + i) : ℝ) = ((α + i : ℕ) : ℝ) * (Nat.factorial (α + i - 1) : ℝ) := by
        have : α + i = (α + i - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul]
        congr 1; exact_mod_cast this.symm
      have hfa1 : (Nat.factorial (j + 2 + α) : ℝ) =
          ((j + 2 + α : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
        have : j + 2 + α = (j + 1 + α) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.cast_mul]
      have hfa2 : (Nat.factorial (j + 1 + α) : ℝ) =
          ((j + 1 + α : ℕ) : ℝ) * (Nat.factorial (j + α) : ℝ) := by
        have : j + 1 + α = (j + α) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.cast_mul]
      have hL : -(i : ℝ) * (Nat.choose (j + 1 + α) (r + 2) : ℝ) *
          ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
          -(i : ℝ) * ((α + i : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
        calc
          _ = -(i : ℝ) * ((α + i : ℕ) : ℝ) *
                ((Nat.choose (j + 1 + α) (r + 2) : ℝ) *
                  ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i - 1) : ℝ))) := by
                rw [hfi]; ring
          _ = -(i : ℝ) * ((α + i : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by rw [hfac0]
      have hR1 : -((j + 2 : ℕ) : ℝ) * (Nat.choose (j + 2 + α) (r + 2) : ℝ) *
          ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
          -((j + 2 : ℕ) : ℝ) * ((j + 2 + α : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
        rw [mul_assoc, hfac1, hfa1]; ring
      have hR2 : ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * (Nat.choose (j + 1 + α) (r + 1) : ℝ) *
          ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
          ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
        calc
          _ = ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) *
                ((Nat.choose (j + 1 + α) (r + 1) : ℝ) *
                  ((Nat.factorial (r + 1) : ℝ) * (Nat.factorial (α + i) : ℝ))) := by
                rw [hfr2]; ring
          _ = _ := by rw [hfac2]
      have hR3 : -((j + 1 + α : ℕ) : ℝ) * (Nat.choose (j + α) r : ℝ) *
          ((Nat.factorial (r + 2) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
          -((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
        calc
          _ = -((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) *
                (((j + 1 + α : ℕ) : ℝ) * ((Nat.choose (j + α) r : ℝ) *
                  ((Nat.factorial r : ℝ) * (Nat.factorial (α + i) : ℝ)))) := by
                rw [hfr2, hfr1]; ring
          _ = -((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.factorial (j + 1 + α) : ℝ) := by
                rw [hfac3, ← hfa2]
      have hj_eq : (j : ℝ) = (r : ℝ) + (i : ℝ) := by
        have : j = r + i := by omega
        exact_mod_cast this
      rw [hL, add_mul, add_mul, hR1, hR2, hR3]
      push_cast
      rw [hj_eq]
      ring
    · by_cases hij1 : i = j + 1
      · subst hij1
        simp only [hge1, le_refl, show ¬ j + 1 ≤ j by omega, ↓reduceIte, add_zero,
          Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have heq1 : j + 2 - (j + 1) = 1 := by omega
        rw [heq1, Nat.choose_one_right, Nat.choose_one_right]
        push_cast; ring
      · have hieq : i = j + 2 := by omega
        subst hieq
        simp [show ¬ j + 2 ≤ j + 1 by omega, show ¬ j + 2 ≤ j by omega]

/-! #### Part 4: Exact `L²((0, ∞), x^α e^{-x} dx)` orthogonality and norm -/

private lemma integral_monomial_mul_genLaguerre (α j m : ℕ) (hm : m ≤ j) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (α + m) * Real.exp (-x) * genLaguerre α j x =
      if m = j then (-1 : ℝ) ^ j * (Nat.factorial (j + α) : ℝ) else 0 := by
  unfold genLaguerre
  have hrew : (fun x : ℝ => x ^ (α + m) * Real.exp (-x) *
      ∑ i ∈ Finset.range (j + 1),
        (Nat.choose (j + α) (j - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ)) =
      fun x => ∑ i ∈ Finset.range (j + 1),
        ((-1 : ℝ) ^ i * (Nat.choose (j + α) (j - i) : ℝ) / (Nat.factorial i : ℝ)) *
          (x ^ (α + m + i) * Real.exp (-x)) := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  rw [hrew, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        ((-1 : ℝ) ^ i * (Nat.choose (j + α) (j - i) : ℝ) / (Nat.factorial i : ℝ)) *
          (Nat.factorial (α + m + i) : ℝ) =
        ((Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ)) *
          ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ) *
            ((Nat.factorial (α + m + i) : ℝ) / (Nat.factorial (α + i) : ℝ))) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc1 : (Nat.choose (j + α) (j - i) : ℝ) *
          ((Nat.factorial (j - i) : ℝ) * (Nat.factorial (α + i) : ℝ)) =
            (Nat.factorial (j + α) : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (n := j + α) (k := j - i) (by omega)
        have heq : j + α - (j - i) = α + i := by omega
        rw [heq, mul_assoc] at hnat
        exact_mod_cast hnat
      have hc2 : (Nat.choose j i : ℝ) *
          ((Nat.factorial i : ℝ) * (Nat.factorial (j - i) : ℝ)) = (Nat.factorial j : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hij
        rw [mul_assoc] at hnat
        exact_mod_cast hnat
      have hne1 : (Nat.factorial i : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      have hne3 : (Nat.factorial (j - i) : ℝ) ≠ 0 := by positivity
      have hne4 : (Nat.factorial (α + i) : ℝ) ≠ 0 := by positivity
      have hratio : (Nat.choose (j + α) (j - i) : ℝ) / (Nat.factorial i : ℝ) =
          ((Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ)) *
            ((Nat.choose j i : ℝ) / (Nat.factorial (α + i) : ℝ)) := by
        field_simp
        calc
          (Nat.choose (j + α) (j - i) : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (α + i) : ℝ)
              = (Nat.choose (j + α) (j - i) : ℝ) *
                  ((Nat.choose j i : ℝ) * ((Nat.factorial i : ℝ) * (Nat.factorial (j - i) : ℝ))) *
                  (Nat.factorial (α + i) : ℝ) := by rw [← hc2]
          _ = ((Nat.choose (j + α) (j - i) : ℝ) *
                ((Nat.factorial (j - i) : ℝ) * (Nat.factorial (α + i) : ℝ))) *
                (Nat.choose j i : ℝ) * (Nat.factorial i : ℝ) := by ring
          _ = (Nat.factorial (j + α) : ℝ) * (Nat.choose j i : ℝ) * (Nat.factorial i : ℝ) := by
                rw [hc1]
          _ = (Nat.factorial i : ℝ) * (Nat.factorial (j + α) : ℝ) * (Nat.choose j i : ℝ) := by ring
      calc
        ((-1 : ℝ) ^ i * (Nat.choose (j + α) (j - i) : ℝ) / (Nat.factorial i : ℝ)) *
            (Nat.factorial (α + m + i) : ℝ)
            = (-1 : ℝ) ^ i * ((Nat.choose (j + α) (j - i) : ℝ) / (Nat.factorial i : ℝ)) *
                (Nat.factorial (α + m + i) : ℝ) := by ring
        _ = (-1 : ℝ) ^ i * (((Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ)) *
              ((Nat.choose j i : ℝ) / (Nat.factorial (α + i) : ℝ))) *
              (Nat.factorial (α + m + i) : ℝ) := by rw [hratio]
        _ = ((Nat.factorial (j + α) : ℝ) / (Nat.factorial j : ℝ)) *
              ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ) *
                ((Nat.factorial (α + m + i) : ℝ) / (Nat.factorial (α + i) : ℝ))) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hpoly : ∀ n : ℕ, ∃ c : ℕ → ℝ, ∀ i : ℕ,
        ((Nat.factorial (α + n + i) : ℝ) / (Nat.factorial (α + i) : ℝ)) =
          (i : ℝ) ^ n + ∑ r ∈ Finset.range n, c r * (i : ℝ) ^ r := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ => 0, fun i => ?_⟩
        simp only [add_zero, pow_zero, Finset.range_zero, Finset.sum_empty]
        exact div_self (by positivity)
      | succ n ihn =>
        obtain ⟨c, hc⟩ := ihn
        refine ⟨fun r =>
          (if r = n then ((α + n + 1 : ℕ) : ℝ) else 0) +
          (if 1 ≤ r then c (r - 1) else 0) +
          (if r < n then ((α + n + 1 : ℕ) : ℝ) * c r else 0), fun i => ?_⟩
        have hstep : (Nat.factorial (α + (n + 1) + i) : ℝ) / (Nat.factorial (α + i) : ℝ) =
            ((i : ℝ) + ((α + n + 1 : ℕ) : ℝ)) *
              ((Nat.factorial (α + n + i) : ℝ) / (Nat.factorial (α + i) : ℝ)) := by
          have heq : α + (n + 1) + i = (α + n + i) + 1 := by omega
          rw [heq, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]
          congr 1
          push_cast; ring
        rw [hstep, hc i, add_mul, mul_add, mul_add, ← pow_succ']
        have hs1 : (i : ℝ) * ∑ r ∈ Finset.range n, c r * (i : ℝ) ^ r =
            ∑ r ∈ Finset.range (n + 1), (if 1 ≤ r then c (r - 1) else 0) * (i : ℝ) ^ r := by
          rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ']
          have h0 : (if 1 ≤ 0 then c (0 - 1) else 0) * (i : ℝ) ^ 0 = 0 := by simp
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Nat.succ_le_succ (Nat.zero_le r), ↓reduceIte, Nat.add_sub_cancel, pow_succ']
          ring
        have hs2 : ((α + n + 1 : ℕ) : ℝ) * (i : ℝ) ^ n =
            ∑ r ∈ Finset.range (n + 1),
              (if r = n then ((α + n + 1 : ℕ) : ℝ) else 0) * (i : ℝ) ^ r := by
          have hite : ∑ r ∈ Finset.range (n + 1),
              (if r = n then ((α + n + 1 : ℕ) : ℝ) else 0) * (i : ℝ) ^ r =
              ∑ r ∈ Finset.range (n + 1),
                if r = n then ((α + n + 1 : ℕ) : ℝ) * (i : ℝ) ^ r else 0 :=
            Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
          rw [hite, Finset.sum_ite_eq' (Finset.range (n + 1)) n]
          simp [Finset.mem_range]
        have hs3 : ((α + n + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range n, c r * (i : ℝ) ^ r =
            ∑ r ∈ Finset.range (n + 1),
              (if r < n then ((α + n + 1 : ℕ) : ℝ) * c r else 0) * (i : ℝ) ^ r := by
          rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ]
          simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hlt : r < n := Finset.mem_range.mp hr
          simp only [hlt, ↓reduceIte]; ring
        have hsum_comb :
            ((α + n + 1 : ℕ) : ℝ) * (i : ℝ) ^ n +
            (i : ℝ) * ∑ r ∈ Finset.range n, c r * (i : ℝ) ^ r +
            ((α + n + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range n, c r * (i : ℝ) ^ r =
            ∑ r ∈ Finset.range (n + 1),
              ((if r = n then ((α + n + 1 : ℕ) : ℝ) else 0) +
                (if 1 ≤ r then c (r - 1) else 0) +
                (if r < n then ((α + n + 1 : ℕ) : ℝ) * c r else 0)) * (i : ℝ) ^ r := by
          rw [hs2, hs1, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        linarith
    obtain ⟨c, hc⟩ := hpoly m
    simp_rw [hc, mul_add, Finset.sum_add_distrib]
    have hlow : ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (∑ r ∈ Finset.range m, c r * (i : ℝ) ^ r) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hlt : r < m := Finset.mem_range.mp hr
      have hrj : r ≤ j := le_trans hlt.le hm
      have hne : r ≠ j := by omega
      have hrew2 : ∑ i ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (c r * (i : ℝ) ^ r) =
          c r * ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * (i : ℝ) ^ r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew2, alt_choose_sum_pow j r hrj]
      simp [hne]
    rw [hlow, add_zero, alt_choose_sum_pow j m hm]
    split_ifs with hmj
    · field_simp
    · ring
  · intro i _
    exact (integrableOn_pow_mul_exp_neg_Ioi (α + m + i)).const_mul _

private lemma integrableOn_pow_mul_laguerre_sq (α j m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (α + m) * Real.exp (-x) * (genLaguerre α j x) ^ 2)
      (Set.Ioi 0) volume := by
  unfold genLaguerre
  have hrew : (fun x : ℝ => x ^ (α + m) * Real.exp (-x) *
      (∑ i ∈ Finset.range (j + 1),
        (Nat.choose (j + α) (j - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ)) ^ 2) =
      fun x => ∑ p ∈ (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1)),
        (((-1 : ℝ) ^ p.1 * (Nat.choose (j + α) (j - p.1) : ℝ) / (Nat.factorial p.1 : ℝ)) *
         ((-1 : ℝ) ^ p.2 * (Nat.choose (j + α) (j - p.2) : ℝ) / (Nat.factorial p.2 : ℝ))) *
          (x ^ (α + m + p.1 + p.2) * Real.exp (-x)) := by
    funext x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add, pow_add]
    ring
  rw [hrew]
  refine integrable_finsetSum _ fun p _ => ?_
  exact (integrableOn_pow_mul_exp_neg_Ioi (α + m + p.1 + p.2)).const_mul _

private lemma integrableOn_laguerre_prod (α i j : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ α * Real.exp (-x) * genLaguerre α i x * genLaguerre α j x)
      (Set.Ioi 0) volume := by
  unfold genLaguerre
  have hrew : (fun x : ℝ => x ^ α * Real.exp (-x) *
      (∑ a ∈ Finset.range (i + 1),
        (Nat.choose (i + α) (i - a) : ℝ) * (-x) ^ a / (Nat.factorial a : ℝ)) *
      (∑ b ∈ Finset.range (j + 1),
        (Nat.choose (j + α) (j - b) : ℝ) * (-x) ^ b / (Nat.factorial b : ℝ))) =
      fun x => ∑ p ∈ (Finset.range (i + 1)) ×ˢ (Finset.range (j + 1)),
        (((-1 : ℝ) ^ p.1 * (Nat.choose (i + α) (i - p.1) : ℝ) / (Nat.factorial p.1 : ℝ)) *
         ((-1 : ℝ) ^ p.2 * (Nat.choose (j + α) (j - p.2) : ℝ) / (Nat.factorial p.2 : ℝ))) *
          (x ^ (α + p.1 + p.2) * Real.exp (-x)) := by
    funext x
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add, pow_add]
    ring
  rw [hrew]
  refine integrable_finsetSum _ fun p _ => ?_
  exact (integrableOn_pow_mul_exp_neg_Ioi (α + p.1 + p.2)).const_mul _

private lemma genLaguerre_orthogonality (α i j : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      x ^ α * Real.exp (-x) * genLaguerre α i x * genLaguerre α j x =
        if i = j then laguerreNorm α j else 0 := by
  suffices hle : ∀ a b : ℕ, a ≤ b →
      ∫ x in Set.Ioi (0 : ℝ),
        x ^ α * Real.exp (-x) * genLaguerre α a x * genLaguerre α b x =
          if a = b then laguerreNorm α b else 0 by
    rcases le_total i j with hij | hji
    · exact hle i j hij
    · have hcomm : (fun x : ℝ => x ^ α * Real.exp (-x) * genLaguerre α i x * genLaguerre α j x) =
          fun x => x ^ α * Real.exp (-x) * genLaguerre α j x * genLaguerre α i x := by
        funext x; ring
      rw [hcomm, hle j i hji]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  intro a b hab
  have hrew : (fun x : ℝ => x ^ α * Real.exp (-x) * genLaguerre α a x * genLaguerre α b x) =
      fun x => ∑ m ∈ Finset.range (a + 1),
        ((-1 : ℝ) ^ m * (Nat.choose (a + α) (a - m) : ℝ) / (Nat.factorial m : ℝ)) *
          (x ^ (α + m) * Real.exp (-x) * genLaguerre α b x) := by
    funext x
    conv_lhs => rw [genLaguerre]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  rw [hrew, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm : ∀ m ∈ Finset.range (a + 1),
        ((-1 : ℝ) ^ m * (Nat.choose (a + α) (a - m) : ℝ) / (Nat.factorial m : ℝ)) *
          (∫ x in Set.Ioi (0 : ℝ), x ^ (α + m) * Real.exp (-x) * genLaguerre α b x) =
        if m = b then laguerreNorm α b else 0 := by
      intro m hm
      have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmb : m ≤ b := le_trans hma hab
      rw [integral_monomial_mul_genLaguerre α b m hmb]
      split_ifs with hmeq
      · subst hmeq
        have hab_eq : a = m := le_antisymm hab hma
        subst hab_eq
        unfold laguerreNorm
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have hsq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℝ) ^ a / (Nat.factorial a : ℝ) * ((-1 : ℝ) ^ a * (Nat.factorial (a + α) : ℝ))
              = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) * ((Nat.factorial (a + α) : ℝ) / (Nat.factorial a : ℝ)) := by ring
          _ = (Nat.factorial (a + α) : ℝ) / (Nat.factorial a : ℝ) := by rw [hsq, one_mul]
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (a + 1)) b]
    by_cases heq : a = b
    · subst heq; simp [Finset.mem_range]
    · have hnot : b ∉ Finset.range (a + 1) := by rw [Finset.mem_range]; omega
      simp [hnot, heq]
  · intro m _
    have hrew2 : (fun x : ℝ =>
        ((-1 : ℝ) ^ m * (Nat.choose (a + α) (a - m) : ℝ) / (Nat.factorial m : ℝ)) *
          (x ^ (α + m) * Real.exp (-x) * genLaguerre α b x)) =
        fun x => ∑ k ∈ Finset.range (b + 1),
          (((-1 : ℝ) ^ m * (Nat.choose (a + α) (a - m) : ℝ) / (Nat.factorial m : ℝ)) *
           ((-1 : ℝ) ^ k * (Nat.choose (b + α) (b - k) : ℝ) / (Nat.factorial k : ℝ))) *
            (x ^ (α + m + k) * Real.exp (-x)) := by
      funext x
      conv_lhs => rw [genLaguerre]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow, pow_add]
      ring
    rw [hrew2]
    refine integrable_finsetSum _ fun k _ => ?_
    exact (integrableOn_pow_mul_exp_neg_Ioi (α + m + k)).const_mul _

/-! #### Part 5: Exact inverse moment, mean, variance, uniform positive moments, and Markov tails -/

private lemma laguerre_inverse_moment (α j : ℕ) (hα : 1 ≤ α) :
    ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * laguerreDensity α j x = 1 / (α : ℝ) := by
  have hrew : Set.EqOn (fun x : ℝ => x⁻¹ * laguerreDensity α j x)
      (fun x : ℝ => (laguerreNorm α j)⁻¹ *
        ∑ p ∈ (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1)),
          x ^ (α - 1) * Real.exp (-x) * genLaguerre (α - 1) p.1 x * genLaguerre (α - 1) p.2 x)
      (Set.Ioi 0) := by
    intro x hx
    dsimp only
    have hx0 : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
    have hαeq : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
    have hpow : x⁻¹ * x ^ α = x ^ (α - 1) := by
      conv_lhs => rw [hαeq, pow_succ]
      field_simp
    unfold laguerreDensity
    rw [genLaguerre_pascal_sum α j x hα, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    calc
      x⁻¹ * (x ^ α * Real.exp (-x) *
          (∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1),
            genLaguerre (α - 1) p.1 x * genLaguerre (α - 1) p.2 x) / laguerreNorm α j)
          = (laguerreNorm α j)⁻¹ * ((x⁻¹ * x ^ α) * Real.exp (-x) *
              ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1),
                genLaguerre (α - 1) p.1 x * genLaguerre (α - 1) p.2 x) := by ring
      _ = (laguerreNorm α j)⁻¹ * ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1),
            (x ^ (α - 1) * Real.exp (-x) * genLaguerre (α - 1) p.1 x *
              genLaguerre (α - 1) p.2 x) := by
            rw [hpow, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, integral_finsetSum]
  · simp_rw [genLaguerre_orthogonality (α - 1)]
    have hdiag : ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1),
        (if p.1 = p.2 then laguerreNorm (α - 1) p.2 else 0) =
        ∑ i ∈ Finset.range (j + 1), laguerreNorm (α - 1) i := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq (Finset.range (j + 1)) i]
      simp [hi]
    rw [hdiag]
    have hsum_norm : ∑ i ∈ Finset.range (j + 1), laguerreNorm (α - 1) i =
        laguerreNorm α j / (α : ℝ) := by
      have hterm : ∀ i : ℕ, laguerreNorm (α - 1) i =
          (Nat.factorial (α - 1) : ℝ) * (Nat.choose (i + (α - 1)) i : ℝ) := by
        intro i
        unfold laguerreNorm
        have hc : (Nat.choose (i + (α - 1)) i : ℝ) *
            ((Nat.factorial i : ℝ) * (Nat.factorial (α - 1) : ℝ)) =
            (Nat.factorial (i + (α - 1)) : ℝ) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial (n := i + (α - 1)) (k := i) (by omega)
          rw [Nat.add_sub_cancel_left, mul_assoc] at hnat
          exact_mod_cast hnat
        have hne : (Nat.factorial i : ℝ) ≠ 0 := by positivity
        field_simp
        linarith
      simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum]
      have hhs : ∑ i ∈ Finset.range (j + 1), Nat.choose (i + (α - 1)) i =
          Nat.choose (j + α) j := by
        have := hockey_stick_choose α j 0 hα (Nat.zero_le j)
        have hIcc : Finset.Icc 0 j = Finset.range (j + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_range]; omega
        simpa [hIcc] using this
      rw [hhs]
      unfold laguerreNorm
      have hc : (Nat.choose (j + α) j : ℝ) *
          ((Nat.factorial j : ℝ) * (Nat.factorial α : ℝ)) = (Nat.factorial (j + α) : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (n := j + α) (k := j) (by omega)
        rw [Nat.add_sub_cancel_left, mul_assoc] at hnat
        exact_mod_cast hnat
      have hαfac : (Nat.factorial α : ℝ) = (α : ℝ) * (Nat.factorial (α - 1) : ℝ) := by
        have : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
        conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul]
        congr 1; exact_mod_cast this.symm
      have hne1 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      have hne2 : (α : ℝ) ≠ 0 := by positivity
      field_simp
      calc
        (Nat.factorial (α - 1) : ℝ) * (Nat.choose (j + α) j : ℝ) * (Nat.factorial j : ℝ) * (α : ℝ)
            = (Nat.choose (j + α) j : ℝ) *
                ((Nat.factorial j : ℝ) * ((α : ℝ) * (Nat.factorial (α - 1) : ℝ))) := by ring
        _ = (Nat.choose (j + α) j : ℝ) *
                ((Nat.factorial j : ℝ) * (Nat.factorial α : ℝ)) := by rw [← hαfac]
        _ = (Nat.factorial (j + α) : ℝ) := hc
    rw [hsum_norm]
    have hnorm_pos : 0 < laguerreNorm α j := by unfold laguerreNorm; positivity
    field_simp
  · intro p _
    exact integrableOn_laguerre_prod (α - 1) p.1 p.2

private lemma laguerre_mean_and_var (α j : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x * laguerreDensity α j x = ((2 * j + α + 1 : ℕ) : ℝ)) ∧
    (∫ x in Set.Ioi (0 : ℝ),
      (x - ((2 * j + α + 1 : ℕ) : ℝ)) ^ 2 * laguerreDensity α j x =
        (((j + 1) * (j + α + 1) + j * (j + α) : ℕ) : ℝ)) := by
  have hnorm_pos : ∀ k : ℕ, 0 < laguerreNorm α k := fun k => by unfold laguerreNorm; positivity
  have hnorm_succ : ∀ k : ℕ, laguerreNorm α (k + 1) / laguerreNorm α k =
      ((k + 1 + α : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    intro k
    unfold laguerreNorm
    have h1 : (Nat.factorial (k + 1 + α) : ℝ) = ((k + 1 + α : ℕ) : ℝ) * (Nat.factorial (k + α) : ℝ) := by
      have : k + 1 + α = (k + α) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    have h2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [h1, h2]
    have : (Nat.factorial (k + α) : ℝ) ≠ 0 := by positivity
    have : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  set aPlus : ℝ := -((j + 1 : ℕ) : ℝ)
  set aMid : ℝ := ((2 * j + α + 1 : ℕ) : ℝ)
  set aMinus : ℝ := if j = 0 then 0 else -((j + α : ℕ) : ℝ)
  have hxL : ∀ x : ℝ, x * genLaguerre α j x =
      aPlus * genLaguerre α (j + 1) x + aMid * genLaguerre α j x +
        aMinus * genLaguerre α (j - 1) x := by
    intro x
    cases j with
    | zero =>
      simp only [aPlus, aMid, aMinus, ↓reduceIte, zero_mul, add_zero, Nat.zero_add, Nat.cast_one,
        mul_zero]
      linarith [genLaguerre_three_term_zero α x]
    | succ j' =>
      simp only [aPlus, aMid, aMinus, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h := genLaguerre_three_term α j' x
      linarith
  have hmean : ∫ x in Set.Ioi (0 : ℝ), x * laguerreDensity α j x = aMid := by
    have hrew : (fun x : ℝ => x * laguerreDensity α j x) =
        fun x => (laguerreNorm α j)⁻¹ *
          (aPlus * (x ^ α * Real.exp (-x) * genLaguerre α (j + 1) x * genLaguerre α j x) +
           aMid * (x ^ α * Real.exp (-x) * genLaguerre α j x * genLaguerre α j x) +
           aMinus * (x ^ α * Real.exp (-x) * genLaguerre α (j - 1) x * genLaguerre α j x)) := by
      funext x
      unfold laguerreDensity
      have h := hxL x
      calc
        x * (x ^ α * Real.exp (-x) * genLaguerre α j x ^ 2 / laguerreNorm α j)
            = (laguerreNorm α j)⁻¹ * (x ^ α * Real.exp (-x) * (x * genLaguerre α j x) *
                genLaguerre α j x) := by ring
        _ = (laguerreNorm α j)⁻¹ * (x ^ α * Real.exp (-x) *
              (aPlus * genLaguerre α (j + 1) x + aMid * genLaguerre α j x +
                aMinus * genLaguerre α (j - 1) x) * genLaguerre α j x) := by rw [h]
        _ = _ := by ring
    rw [hrew, integral_const_mul, integral_add, integral_add,
      integral_const_mul, integral_const_mul, integral_const_mul,
      genLaguerre_orthogonality, genLaguerre_orthogonality, genLaguerre_orthogonality]
    · have hne1 : j + 1 ≠ j := by omega
      have hlast : aMinus * (if j - 1 = j then laguerreNorm α j else 0) = 0 := by
        cases j with
        | zero => simp [aMinus]
        | succ j' => simp
      simp only [hne1, ↓reduceIte, hlast, mul_zero, zero_add, add_zero]
      have hnp := ne_of_gt (hnorm_pos j)
      field_simp
    · exact (integrableOn_laguerre_prod α (j + 1) j).const_mul _
    · exact (integrableOn_laguerre_prod α j j).const_mul _
    · exact ((integrableOn_laguerre_prod α (j + 1) j).const_mul _).add
        ((integrableOn_laguerre_prod α j j).const_mul _)
    · exact (integrableOn_laguerre_prod α (j - 1) j).const_mul _
  have hvar : ∫ x in Set.Ioi (0 : ℝ), (x - aMid) ^ 2 * laguerreDensity α j x =
      (((j + 1) * (j + α + 1) + j * (j + α) : ℕ) : ℝ) := by
    have hdiff : ∀ x : ℝ, (x - aMid) * genLaguerre α j x =
        aPlus * genLaguerre α (j + 1) x + aMinus * genLaguerre α (j - 1) x := by
      intro x; linarith [hxL x]
    have hrew : (fun x : ℝ => (x - aMid) ^ 2 * laguerreDensity α j x) =
        fun x => (laguerreNorm α j)⁻¹ *
          (aPlus ^ 2 * (x ^ α * Real.exp (-x) * genLaguerre α (j + 1) x * genLaguerre α (j + 1) x) +
           (2 * aPlus * aMinus) * (x ^ α * Real.exp (-x) * genLaguerre α (j + 1) x * genLaguerre α (j - 1) x) +
           aMinus ^ 2 * (x ^ α * Real.exp (-x) * genLaguerre α (j - 1) x * genLaguerre α (j - 1) x)) := by
      funext x
      unfold laguerreDensity
      have h := hdiff x
      calc
        (x - aMid) ^ 2 * (x ^ α * Real.exp (-x) * genLaguerre α j x ^ 2 / laguerreNorm α j)
            = (laguerreNorm α j)⁻¹ * (x ^ α * Real.exp (-x) * ((x - aMid) * genLaguerre α j x) ^ 2) := by ring
        _ = (laguerreNorm α j)⁻¹ * (x ^ α * Real.exp (-x) *
              (aPlus * genLaguerre α (j + 1) x + aMinus * genLaguerre α (j - 1) x) ^ 2) := by rw [h]
        _ = _ := by ring
    rw [hrew, integral_const_mul, integral_add, integral_add,
      integral_const_mul, integral_const_mul, integral_const_mul,
      genLaguerre_orthogonality, genLaguerre_orthogonality, genLaguerre_orthogonality]
    · have hne12 : j + 1 ≠ j - 1 := by omega
      simp only [↓reduceIte, hne12, mul_zero, add_zero]
      have hterm1 : (laguerreNorm α j)⁻¹ * (aPlus ^ 2 * laguerreNorm α (j + 1)) =
          ((j + 1 : ℕ) : ℝ) * ((j + α + 1 : ℕ) : ℝ) := by
        have hrat := hnorm_succ j
        have hnp := ne_of_gt (hnorm_pos j)
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        calc
          (laguerreNorm α j)⁻¹ * (aPlus ^ 2 * laguerreNorm α (j + 1))
              = aPlus ^ 2 * (laguerreNorm α (j + 1) / laguerreNorm α j) := by ring
          _ = (-((j + 1 : ℕ) : ℝ)) ^ 2 * (((j + 1 + α : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
                rw [hrat]
          _ = ((j + 1 : ℕ) : ℝ) * ((j + α + 1 : ℕ) : ℝ) := by
                have : j + 1 + α = j + α + 1 := by omega
                rw [this]; field_simp
      have hterm2 : (laguerreNorm α j)⁻¹ * (aMinus ^ 2 * laguerreNorm α (j - 1)) =
          (j : ℝ) * ((j + α : ℕ) : ℝ) := by
        cases j with
        | zero => simp [aMinus]
        | succ j' =>
          simp only [aMinus, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hrat := hnorm_succ j'
          have hnp := ne_of_gt (hnorm_pos (j' + 1))
          have hnp' := ne_of_gt (hnorm_pos j')
          have hjα : ((j' + 1 + α : ℕ) : ℝ) ≠ 0 := by positivity
          have hinv : laguerreNorm α j' / laguerreNorm α (j' + 1) =
              ((j' + 1 : ℕ) : ℝ) / ((j' + 1 + α : ℕ) : ℝ) := by
            rw [← inv_div, hrat, inv_div]
          calc
            (laguerreNorm α (j' + 1))⁻¹ * ((-((j' + 1 + α : ℕ) : ℝ)) ^ 2 * laguerreNorm α j')
                = (-((j' + 1 + α : ℕ) : ℝ)) ^ 2 * (laguerreNorm α j' / laguerreNorm α (j' + 1)) := by ring
            _ = (-((j' + 1 + α : ℕ) : ℝ)) ^ 2 * (((j' + 1 : ℕ) : ℝ) / ((j' + 1 + α : ℕ) : ℝ)) := by
                  rw [hinv]
            _ = ((j' + 1 : ℕ) : ℝ) * ((j' + 1 + α : ℕ) : ℝ) := by field_simp
      rw [mul_add, hterm1, hterm2]
      push_cast; ring
    · exact (integrableOn_laguerre_prod α (j + 1) (j + 1)).const_mul _
    · exact (integrableOn_laguerre_prod α (j + 1) (j - 1)).const_mul _
    · exact ((integrableOn_laguerre_prod α (j + 1) (j + 1)).const_mul _).add
        ((integrableOn_laguerre_prod α (j + 1) (j - 1)).const_mul _)
    · exact (integrableOn_laguerre_prod α (j - 1) (j - 1)).const_mul _
  exact ⟨hmean, hvar⟩

private lemma laguerre_mul_x_step (α R : ℕ) (c : ℕ → ℝ) :
    ∃ c' : ℕ → ℝ,
      (∀ x : ℝ, x * (∑ r ∈ Finset.range (R + 1), c r * (genLaguerre α r x / Real.sqrt (laguerreNorm α r))) =
        ∑ r ∈ Finset.range (R + 2), c' r * (genLaguerre α r x / Real.sqrt (laguerreNorm α r))) ∧
      (∑ r ∈ Finset.range (R + 2), (c' r) ^ 2 ≤
        (4 * ((R + α + 1 : ℕ) : ℝ)) ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2) := by
  have hnorm_pos : ∀ k : ℕ, 0 < laguerreNorm α k := fun k => by unfold laguerreNorm; positivity
  let β : ℕ → ℝ := fun r => Real.sqrt ((r : ℝ) * ((r + α : ℕ) : ℝ))
  let γ : ℕ → ℝ := fun r => ((2 * r + α + 1 : ℕ) : ℝ)
  have hrec_e : ∀ (r : ℕ) (x : ℝ),
      x * (genLaguerre α r x / Real.sqrt (laguerreNorm α r)) =
        -(β (r + 1)) * (genLaguerre α (r + 1) x / Real.sqrt (laguerreNorm α (r + 1))) +
        γ r * (genLaguerre α r x / Real.sqrt (laguerreNorm α r)) -
        (if r = 0 then 0 else β r * (genLaguerre α (r - 1) x / Real.sqrt (laguerreNorm α (r - 1)))) := by
    intro r x
    have hnorm_succ : ∀ k : ℕ, Real.sqrt (laguerreNorm α (k + 1)) / Real.sqrt (laguerreNorm α k) =
        Real.sqrt (((k + 1 + α : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      intro k
      rw [← Real.sqrt_div (hnorm_pos (k + 1)).le]
      congr 1
      unfold laguerreNorm
      have h1 : (Nat.factorial (k + 1 + α) : ℝ) = ((k + 1 + α : ℕ) : ℝ) * (Nat.factorial (k + α) : ℝ) := by
        have : k + 1 + α = (k + α) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.cast_mul]
      have h2 : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [h1, h2]
      have : (Nat.factorial (k + α) : ℝ) ≠ 0 := by positivity
      have : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hβ_plus : ((r + 1 : ℕ) : ℝ) * (Real.sqrt (laguerreNorm α (r + 1)) / Real.sqrt (laguerreNorm α r)) =
        β (r + 1) := by
      rw [hnorm_succ r]
      dsimp only [β]
      have hpos1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hs : ((r + 1 : ℕ) : ℝ) = Real.sqrt (((r + 1 : ℕ) : ℝ) ^ 2) := (Real.sqrt_sq hpos1.le).symm
      conv_lhs => arg 1; rw [hs]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp
    cases r with
    | zero =>
      simp only [↓reduceIte, sub_zero]
      have h0 := genLaguerre_three_term_zero α x
      have hne0 : Real.sqrt (laguerreNorm α 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hnorm_pos 0))
      have hne1 : Real.sqrt (laguerreNorm α 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hnorm_pos 1))
      have hβ1 : Real.sqrt (laguerreNorm α 1) / Real.sqrt (laguerreNorm α 0) = β 1 := by
        simpa using hβ_plus
      have h1 : x * genLaguerre α 0 x / Real.sqrt (laguerreNorm α 0) =
          -(Real.sqrt (laguerreNorm α 1) / Real.sqrt (laguerreNorm α 0)) *
            (genLaguerre α 1 x / Real.sqrt (laguerreNorm α 1)) +
          γ 0 * (genLaguerre α 0 x / Real.sqrt (laguerreNorm α 0)) := by
        dsimp only [γ]
        rw [h0]
        field_simp
        push_cast; ring
      rw [mul_div_assoc', h1, hβ1]
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hstep := genLaguerre_three_term α r' x
      have hne0 : Real.sqrt (laguerreNorm α r') ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hnorm_pos r'))
      have hne1 : Real.sqrt (laguerreNorm α (r' + 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hnorm_pos (r' + 1)))
      have hne2 : Real.sqrt (laguerreNorm α (r' + 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hnorm_pos (r' + 2)))
      have hβ_minus : ((r' + 1 + α : ℕ) : ℝ) *
          (Real.sqrt (laguerreNorm α r') / Real.sqrt (laguerreNorm α (r' + 1))) = β (r' + 1) := by
        have hrat := hnorm_succ r'
        have hinv : Real.sqrt (laguerreNorm α r') / Real.sqrt (laguerreNorm α (r' + 1)) =
            Real.sqrt (((r' + 1 : ℕ) : ℝ) / ((r' + 1 + α : ℕ) : ℝ)) := by
          rw [← inv_div, hrat, ← Real.sqrt_inv, inv_div]
        rw [hinv]
        dsimp only [β]
        have hpos1 : (0 : ℝ) < ((r' + 1 + α : ℕ) : ℝ) := by positivity
        have hs : ((r' + 1 + α : ℕ) : ℝ) = Real.sqrt (((r' + 1 + α : ℕ) : ℝ) ^ 2) :=
          (Real.sqrt_sq hpos1.le).symm
        conv_lhs => arg 1; rw [hs]
        rw [← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        field_simp
      calc
        x * (genLaguerre α (r' + 1) x / Real.sqrt (laguerreNorm α (r' + 1)))
            = (x * genLaguerre α (r' + 1) x) / Real.sqrt (laguerreNorm α (r' + 1)) := by ring
        _ = (-((r' + 2 : ℕ) : ℝ) * genLaguerre α (r' + 2) x +
              ((2 * (r' + 1) + α + 1 : ℕ) : ℝ) * genLaguerre α (r' + 1) x -
              ((r' + 1 + α : ℕ) : ℝ) * genLaguerre α r' x) /
              Real.sqrt (laguerreNorm α (r' + 1)) := by rw [hstep]
        _ = -(((r' + 2 : ℕ) : ℝ) * (Real.sqrt (laguerreNorm α (r' + 2)) / Real.sqrt (laguerreNorm α (r' + 1)))) *
              (genLaguerre α (r' + 2) x / Real.sqrt (laguerreNorm α (r' + 2))) +
            γ (r' + 1) * (genLaguerre α (r' + 1) x / Real.sqrt (laguerreNorm α (r' + 1))) -
            (((r' + 1 + α : ℕ) : ℝ) * (Real.sqrt (laguerreNorm α r') / Real.sqrt (laguerreNorm α (r' + 1)))) *
              (genLaguerre α r' x / Real.sqrt (laguerreNorm α r')) := by
              dsimp only [γ]; field_simp
        _ = -(β (r' + 2)) * (genLaguerre α (r' + 2) x / Real.sqrt (laguerreNorm α (r' + 2))) +
            γ (r' + 1) * (genLaguerre α (r' + 1) x / Real.sqrt (laguerreNorm α (r' + 1))) -
            β (r' + 1) * (genLaguerre α r' x / Real.sqrt (laguerreNorm α r')) := by
              rw [hβ_plus, hβ_minus]
  let c1 : ℕ → ℝ := fun k => if 1 ≤ k then -(β k) * c (k - 1) else 0
  let c2 : ℕ → ℝ := fun k => if k ≤ R then γ k * c k else 0
  let c3 : ℕ → ℝ := fun k => if k + 1 ≤ R then -(β (k + 1)) * c (k + 1) else 0
  refine ⟨fun k => c1 k + c2 k + c3 k, ?_, ?_⟩
  · intro x
    let e : ℕ → ℝ := fun k => genLaguerre α k x / Real.sqrt (laguerreNorm α k)
    rw [Finset.mul_sum]
    have hstep_sum : ∑ r ∈ Finset.range (R + 1), c r * (x * e r) =
        (∑ r ∈ Finset.range (R + 1), c r * (-(β (r + 1)) * e (r + 1))) +
        (∑ r ∈ Finset.range (R + 1), c r * (γ r * e r)) +
        (∑ r ∈ Finset.range (R + 1),
          c r * (if r = 0 then 0 else -(β r * e (r - 1)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := hrec_e r x
      dsimp only [e]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte, sub_zero] at h ⊢
        rw [h]; ring
      · simp only [hr0, ↓reduceIte] at h ⊢
        rw [h]; ring
    have hmul_comm : ∑ r ∈ Finset.range (R + 1), x * (c r * e r) =
        ∑ r ∈ Finset.range (R + 1), c r * (x * e r) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hmul_comm, hstep_sum]
    have hS1 : ∑ r ∈ Finset.range (R + 1), c r * (-(β (r + 1)) * e (r + 1)) =
        ∑ k ∈ Finset.range (R + 2), c1 k * e k := by
      conv_rhs => rw [Finset.sum_range_succ']
      have h0 : c1 0 * e 0 = 0 := by simp [c1]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [c1, Nat.succ_le_succ (Nat.zero_le r), ↓reduceIte, Nat.add_sub_cancel]; ring
    have hS2 : ∑ r ∈ Finset.range (R + 1), c r * (γ r * e r) =
        ∑ k ∈ Finset.range (R + 2), c2 k * e k := by
      conv_rhs => rw [Finset.sum_range_succ]
      have hlast : c2 (R + 1) * e (R + 1) = 0 := by simp [c2]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [c2, hle, ↓reduceIte]; ring
    have hS3 : ∑ r ∈ Finset.range (R + 1), c r * (if r = 0 then 0 else -(β r * e (r - 1))) =
        ∑ k ∈ Finset.range (R + 2), c3 k * e k := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hlast1 : c3 (R + 1) * e (R + 1) = 0 := by simp [c3]
      have hlast2 : c3 R * e R = 0 := by simp [c3]
      rw [hlast1, hlast2, add_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k + 1 ≤ R := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, c3, hle]; ring
    rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  · set B : ℝ := ((R + α + 1 : ℕ) : ℝ)
    have hB : 0 ≤ B := by positivity
    have hβ_le : ∀ k : ℕ, k ≤ R + 1 → (β k) ^ 2 ≤ B ^ 2 := by
      intro k hk
      dsimp only [β]
      rw [Real.sq_sqrt (by positivity)]
      have h1 : (k : ℝ) ≤ B := by
        dsimp only [B]; exact_mod_cast (show k ≤ R + α + 1 by omega)
      have h2 : ((k + α : ℕ) : ℝ) ≤ B := by
        dsimp only [B]; exact_mod_cast (show k + α ≤ R + α + 1 by omega)
      nlinarith
    have hγ_le : ∀ k : ℕ, k ≤ R → (γ k) ^ 2 ≤ 4 * B ^ 2 := by
      intro k hk
      dsimp only [γ]
      have h1 : ((2 * k + α + 1 : ℕ) : ℝ) ≤ 2 * B := by
        have : 2 * k + α + 1 ≤ 2 * (R + α + 1) := by omega
        have h' : ((2 * k + α + 1 : ℕ) : ℝ) ≤ ((2 * (R + α + 1) : ℕ) : ℝ) := by exact_mod_cast this
        simpa [B] using h'
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (2 * B) ^ 2 = 4 * B ^ 2 by ring]
    have hcs : ∀ a b d : ℝ, (a + b + d) ^ 2 ≤ 4 * a ^ 2 + 2 * b ^ 2 + 4 * d ^ 2 := by
      intro a b d
      nlinarith [sq_nonneg (b - a - d), sq_nonneg (a - d)]
    have hsum1 : ∑ k ∈ Finset.range (R + 2), (c1 k) ^ 2 ≤ B ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have h0 : (c1 0) ^ 2 = 0 := by simp [c1]
      rw [h0, add_zero]
      refine Finset.sum_le_sum fun r hr => ?_
      have hle : r + 1 ≤ R + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      simp only [c1, Nat.succ_le_succ (Nat.zero_le r), ↓reduceIte, Nat.add_sub_cancel, neg_mul,
        neg_sq, mul_pow]
      nlinarith [hβ_le (r + 1) hle, sq_nonneg (c r)]
    have hsum2 : ∑ k ∈ Finset.range (R + 2), (c2 k) ^ 2 ≤ 4 * B ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hlast : (c2 (R + 1)) ^ 2 = 0 := by simp [c2]
      rw [hlast, add_zero]
      refine Finset.sum_le_sum fun r hr => ?_
      have hle : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [c2, hle, ↓reduceIte, mul_pow]
      nlinarith [hγ_le r hle, sq_nonneg (c r)]
    have hsum3 : ∑ k ∈ Finset.range (R + 2), (c3 k) ^ 2 ≤ B ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.mul_sum]
      have hlast1 : (c3 (R + 1)) ^ 2 = 0 := by simp [c3]
      have hlast2 : (c3 R) ^ 2 = 0 := by simp [c3]
      rw [hlast1, hlast2, add_zero, add_zero]
      calc
        ∑ k ∈ Finset.range R, (c3 k) ^ 2
            ≤ ∑ k ∈ Finset.range R, B ^ 2 * (c (k + 1)) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hle : k + 1 ≤ R := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
              simp only [c3, hle, ↓reduceIte, neg_mul, neg_sq, mul_pow]
              nlinarith [hβ_le (k + 1) (by omega), sq_nonneg (c (k + 1))]
        _ ≤ B ^ 2 * (c 0) ^ 2 + ∑ k ∈ Finset.range R, B ^ 2 * (c (k + 1)) ^ 2 := by
              linarith [mul_nonneg (sq_nonneg B) (sq_nonneg (c 0))]
        _ = ∑ r ∈ Finset.range (R + 1), B ^ 2 * (c r) ^ 2 := by
              rw [Finset.sum_range_succ']; ring
    calc
      ∑ k ∈ Finset.range (R + 2), (c1 k + c2 k + c3 k) ^ 2
          ≤ ∑ k ∈ Finset.range (R + 2), (4 * (c1 k) ^ 2 + 2 * (c2 k) ^ 2 + 4 * (c3 k) ^ 2) :=
            Finset.sum_le_sum fun k _ => hcs (c1 k) (c2 k) (c3 k)
      _ = 4 * (∑ k ∈ Finset.range (R + 2), (c1 k) ^ 2) +
          2 * (∑ k ∈ Finset.range (R + 2), (c2 k) ^ 2) +
          4 * (∑ k ∈ Finset.range (R + 2), (c3 k) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 4 * (B ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2) +
          2 * (4 * B ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2) +
          4 * (B ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2) := by linarith
      _ = (4 * B) ^ 2 * ∑ r ∈ Finset.range (R + 1), (c r) ^ 2 := by ring

private lemma laguerre_positive_moment (α j m : ℕ) (hα : 1 ≤ α) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m * laguerreDensity α j x ≤
      (4 * ((m + 1 : ℕ) : ℝ)) ^ m * ((j + α + 1 : ℕ) : ℝ) ^ m := by
  have hnorm_pos : ∀ k : ℕ, 0 < laguerreNorm α k := fun k => by unfold laguerreNorm; positivity
  have hrepr : ∀ k : ℕ, ∃ c : ℕ → ℝ,
      (∀ x : ℝ, x ^ k * (genLaguerre α j x / Real.sqrt (laguerreNorm α j)) =
        ∑ r ∈ Finset.range (j + k + 1), c r * (genLaguerre α r x / Real.sqrt (laguerreNorm α r))) ∧
      (∑ r ∈ Finset.range (j + k + 1), (c r) ^ 2 ≤
        ((4 * ((k + 1 : ℕ) : ℝ)) ^ k * ((j + α + 1 : ℕ) : ℝ) ^ k) ^ 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun r => if r = j then 1 else 0, ?_, ?_⟩
      · intro x
        rw [pow_zero, one_mul, add_zero]
        have hsum : ∑ r ∈ Finset.range (j + 1),
            (if r = j then (1 : ℝ) else 0) * (genLaguerre α r x / Real.sqrt (laguerreNorm α r)) =
            ∑ r ∈ Finset.range (j + 1),
              if r = j then (genLaguerre α r x / Real.sqrt (laguerreNorm α r)) else 0 :=
          Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
        rw [hsum, Finset.sum_ite_eq' (Finset.range (j + 1)) j]
        simp [Finset.mem_range]
      · rw [add_zero, pow_zero, pow_zero, mul_one, one_pow]
        have hsum : ∑ r ∈ Finset.range (j + 1), (if r = j then (1 : ℝ) else 0) ^ 2 =
            ∑ r ∈ Finset.range (j + 1), if r = j then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun r _ => by split_ifs <;> norm_num
        rw [hsum, Finset.sum_ite_eq' (Finset.range (j + 1)) j]
        simp [Finset.mem_range]
    | succ k ih =>
      obtain ⟨c, hc_eq, hc_norm⟩ := ih
      obtain ⟨c', hc'_eq, hc'_norm⟩ := laguerre_mul_x_step α (j + k) c
      have hidx : j + (k + 1) + 1 = (j + k) + 2 := by omega
      refine ⟨c', ?_, ?_⟩
      · intro x
        rw [hidx, pow_succ', mul_assoc, hc_eq x, hc'_eq x]
      · rw [hidx]
        have hstep_B : ((j + k + α + 1 : ℕ) : ℝ) ≤
            ((k + 2 : ℕ) : ℝ) * ((j + α + 1 : ℕ) : ℝ) := by
          have : j + k + α + 1 ≤ (k + 2) * (j + α + 1) := by nlinarith
          have h' : ((j + k + α + 1 : ℕ) : ℝ) ≤ (((k + 2) * (j + α + 1) : ℕ) : ℝ) := by
            exact_mod_cast this
          simpa using h'
        have hmono_k : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        have hB1 : (4 * ((j + k + α + 1 : ℕ) : ℝ)) ^ 2 ≤
            (4 * ((k + 2 : ℕ) : ℝ) * ((j + α + 1 : ℕ) : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        have hB2 : ((4 * ((k + 1 : ℕ) : ℝ)) ^ k * ((j + α + 1 : ℕ) : ℝ) ^ k) ^ 2 ≤
            ((4 * ((k + 2 : ℕ) : ℝ)) ^ k * ((j + α + 1 : ℕ) : ℝ) ^ k) ^ 2 := by
          gcongr
        calc
          ∑ r ∈ Finset.range (j + k + 2), (c' r) ^ 2
              ≤ (4 * ((j + k + α + 1 : ℕ) : ℝ)) ^ 2 * ∑ r ∈ Finset.range (j + k + 1), (c r) ^ 2 :=
                hc'_norm
          _ ≤ (4 * ((k + 2 : ℕ) : ℝ) * ((j + α + 1 : ℕ) : ℝ)) ^ 2 *
                ((4 * ((k + 2 : ℕ) : ℝ)) ^ k * ((j + α + 1 : ℕ) : ℝ) ^ k) ^ 2 := by
                have hnn : 0 ≤ ∑ r ∈ Finset.range (j + k + 1), (c r) ^ 2 :=
                  Finset.sum_nonneg fun _ _ => sq_nonneg _
                exact mul_le_mul hB1 (hc_norm.trans hB2) hnn (by positivity)
          _ = ((4 * ((k + 1 + 1 : ℕ) : ℝ)) ^ (k + 1) * ((j + α + 1 : ℕ) : ℝ) ^ (k + 1)) ^ 2 := by
                rw [pow_succ', pow_succ']; ring
  obtain ⟨c, hc_eq, hc_norm⟩ := hrepr m
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), x ^ m * laguerreDensity α j x = c j := by
    have hrew : (fun x : ℝ => x ^ m * laguerreDensity α j x) =
        fun x => ∑ r ∈ Finset.range (j + m + 1),
          (c r / (Real.sqrt (laguerreNorm α r) * Real.sqrt (laguerreNorm α j))) *
            (x ^ α * Real.exp (-x) * genLaguerre α r x * genLaguerre α j x) := by
      funext x
      unfold laguerreDensity
      have hsq : Real.sqrt (laguerreNorm α j) * Real.sqrt (laguerreNorm α j) = laguerreNorm α j :=
        Real.mul_self_sqrt (hnorm_pos j).le
      have h1 : x ^ m * (x ^ α * Real.exp (-x) * (genLaguerre α j x) ^ 2 / laguerreNorm α j) =
          x ^ α * Real.exp (-x) *
            (x ^ m * (genLaguerre α j x / Real.sqrt (laguerreNorm α j))) *
            (genLaguerre α j x / Real.sqrt (laguerreNorm α j)) := by
        conv_lhs => rw [← hsq]
        ring
      rw [h1, hc_eq x, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, integral_finsetSum]
    · simp_rw [integral_const_mul, genLaguerre_orthogonality]
      have hterm : ∀ r ∈ Finset.range (j + m + 1),
          (c r / (Real.sqrt (laguerreNorm α r) * Real.sqrt (laguerreNorm α j))) *
            (if r = j then laguerreNorm α j else 0) =
          if r = j then c j else 0 := by
        intro r _
        split_ifs with hrj
        · subst hrj
          rw [Real.mul_self_sqrt (hnorm_pos r).le]
          have hnp := ne_of_gt (hnorm_pos r)
          field_simp
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (j + m + 1)) j]
      simp [Finset.mem_range]
    · intro r _
      exact (integrableOn_laguerre_prod α r j).const_mul _
  rw [hint_eq]
  have hcj_sq : (c j) ^ 2 ≤ ∑ r ∈ Finset.range (j + m + 1), (c r) ^ 2 :=
    Finset.single_le_sum (f := fun r => (c r) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hsq_le := hcj_sq.trans hc_norm
  have hrhs_nn : 0 ≤ (4 * ((m + 1 : ℕ) : ℝ)) ^ m * ((j + α + 1 : ℕ) : ℝ) ^ m := by positivity
  nlinarith

private lemma laguerreDensity_nonneg (α j : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ laguerreDensity α j x := by
  unfold laguerreDensity laguerreNorm
  positivity

theorem target5_laguerre_exact_moments :
    (∀ (α j : ℕ) (x : ℝ),
      x * deriv (genLaguerre α j) x + ((α + 1 + j : ℕ) : ℝ) * genLaguerre α j x -
        x * genLaguerre α j x = ((j + 1 : ℕ) : ℝ) * genLaguerre α (j + 1) x) ∧
    (∀ (α j : ℕ) (x : ℝ), 1 ≤ α →
      genLaguerre α j x = ∑ i ∈ Finset.range (j + 1), genLaguerre (α - 1) i x) ∧
    (∀ (α j : ℕ) (x : ℝ),
      x * genLaguerre α (j + 1) x =
        -((j + 2 : ℕ) : ℝ) * genLaguerre α (j + 2) x +
        ((2 * (j + 1) + α + 1 : ℕ) : ℝ) * genLaguerre α (j + 1) x -
        ((j + 1 + α : ℕ) : ℝ) * genLaguerre α j x) ∧
    (∀ (α i j : ℕ),
      ∫ x in Set.Ioi (0 : ℝ),
        x ^ α * Real.exp (-x) * genLaguerre α i x * genLaguerre α j x =
          if i = j then laguerreNorm α j else 0) ∧
    (∀ (α j : ℕ), 1 ≤ α →
      ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * laguerreDensity α j x = 1 / (α : ℝ)) ∧
    (∀ (α j : ℕ),
      (∫ x in Set.Ioi (0 : ℝ), x * laguerreDensity α j x = ((2 * j + α + 1 : ℕ) : ℝ)) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        (x - ((2 * j + α + 1 : ℕ) : ℝ)) ^ 2 * laguerreDensity α j x =
          (((j + 1) * (j + α + 1) + j * (j + α) : ℕ) : ℝ))) ∧
    (∀ (α j m : ℕ), 1 ≤ α →
      ∫ x in Set.Ioi (0 : ℝ), x ^ m * laguerreDensity α j x ≤
        (4 * ((m + 1 : ℕ) : ℝ)) ^ m * ((j + α + 1 : ℕ) : ℝ) ^ m) ∧
    (∀ (α j m : ℕ) (Y : ℝ), 1 ≤ α → 1 ≤ m → 0 < Y →
      (∫ x in Set.Ioo (0 : ℝ) Y, laguerreDensity α j x ≤ Y / (α : ℝ)) ∧
      (∫ x in Set.Ioi Y, laguerreDensity α j x ≤
        (4 * ((m + 1 : ℕ) : ℝ)) ^ m * (((j + α + 1 : ℕ) : ℝ) / Y) ^ m)) := by
  refine ⟨genLaguerre_raising, genLaguerre_pascal_sum, genLaguerre_three_term,
    genLaguerre_orthogonality, laguerre_inverse_moment, laguerre_mean_and_var,
    laguerre_positive_moment, ?_⟩
  intro α j m Y hα hm hY
  have hint_dens : IntegrableOn (laguerreDensity α j) (Set.Ioi 0) volume := by
    have h : IntegrableOn (fun x : ℝ => x ^ (α + 0) * Real.exp (-x) * (genLaguerre α j x) ^ 2 / laguerreNorm α j)
        (Set.Ioi 0) volume := (integrableOn_pow_mul_laguerre_sq α j 0).div_const (laguerreNorm α j)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [laguerreDensity]
  have hint_inv : IntegrableOn (fun x : ℝ => x⁻¹ * laguerreDensity α j x) (Set.Ioi 0) volume := by
    have hαeq : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
    have h2 : IntegrableOn (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) * (genLaguerre α j x) ^ 2 / laguerreNorm α j)
        (Set.Ioi 0) volume := by
      unfold genLaguerre
      have hrew : (fun x : ℝ => x ^ (α - 1) * Real.exp (-x) *
          (∑ i ∈ Finset.range (j + 1),
            (Nat.choose (j + α) (j - i) : ℝ) * (-x) ^ i / (Nat.factorial i : ℝ)) ^ 2 / laguerreNorm α j) =
          fun x => ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (j + 1),
            (((-1 : ℝ) ^ p.1 * (Nat.choose (j + α) (j - p.1) : ℝ) / (Nat.factorial p.1 : ℝ)) *
             ((-1 : ℝ) ^ p.2 * (Nat.choose (j + α) (j - p.2) : ℝ) / (Nat.factorial p.2 : ℝ)) / laguerreNorm α j) *
              (x ^ ((α - 1) + p.1 + p.2) * Real.exp (-x)) := by
        funext x
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product', Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add, pow_add]
        ring
      rw [hrew]
      refine integrable_finsetSum _ fun p _ => ?_
      exact (integrableOn_pow_mul_exp_neg_Ioi ((α - 1) + p.1 + p.2)).const_mul _
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    have hx0 : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
    unfold laguerreDensity
    have hpow : x⁻¹ * x ^ α = x ^ (α - 1) := by
      conv_lhs => rw [hαeq, pow_succ]
      field_simp
    calc
      x ^ (α - 1) * Real.exp (-x) * genLaguerre α j x ^ 2 / laguerreNorm α j
          = (x⁻¹ * x ^ α) * Real.exp (-x) * genLaguerre α j x ^ 2 / laguerreNorm α j := by rw [hpow]
      _ = x⁻¹ * (x ^ α * Real.exp (-x) * genLaguerre α j x ^ 2 / laguerreNorm α j) := by ring
  have hint_pow : IntegrableOn (fun x : ℝ => x ^ m * laguerreDensity α j x) (Set.Ioi 0) volume := by
    have h : IntegrableOn (fun x : ℝ => x ^ (α + m) * Real.exp (-x) * (genLaguerre α j x) ^ 2 / laguerreNorm α j)
        (Set.Ioi 0) volume := (integrableOn_pow_mul_laguerre_sq α j m).div_const (laguerreNorm α j)
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    unfold laguerreDensity
    rw [pow_add]
    ring
  refine ⟨?_, ?_⟩
  · have hsub : Set.Ioo (0 : ℝ) Y ⊆ Set.Ioi (0 : ℝ) := fun _ hx => hx.1
    have hint_invY : IntegrableOn (fun x : ℝ => Y * (x⁻¹ * laguerreDensity α j x)) (Set.Ioi 0) volume :=
      hint_inv.const_mul Y
    calc
      ∫ x in Set.Ioo (0 : ℝ) Y, laguerreDensity α j x
          ≤ ∫ x in Set.Ioo (0 : ℝ) Y, Y * (x⁻¹ * laguerreDensity α j x) := by
            refine setIntegral_mono_on (hint_dens.mono_set hsub)
              (hint_invY.mono_set hsub) measurableSet_Ioo fun x hx => ?_
            have hx0 : 0 < x := hx.1
            have hle : 1 ≤ Y * x⁻¹ := by
              rw [le_mul_inv_iff₀ hx0, one_mul]; exact hx.2.le
            have hd := laguerreDensity_nonneg α j hx0
            calc
              laguerreDensity α j x = 1 * laguerreDensity α j x := (one_mul _).symm
              _ ≤ (Y * x⁻¹) * laguerreDensity α j x := mul_le_mul_of_nonneg_right hle hd
              _ = Y * (x⁻¹ * laguerreDensity α j x) := by ring
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), Y * (x⁻¹ * laguerreDensity α j x) := by
            refine setIntegral_mono_set hint_invY ?_ (Filter.Eventually.of_forall hsub)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx0 : 0 < x := Set.mem_Ioi.mp hx
            exact mul_nonneg hY.le (mul_nonneg (inv_nonneg.mpr hx0.le) (laguerreDensity_nonneg α j hx0))
      _ = Y * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * laguerreDensity α j x := integral_const_mul _ _
      _ = Y * (1 / (α : ℝ)) := by rw [laguerre_inverse_moment α j hα]
      _ = Y / (α : ℝ) := by ring
  · have hsub : Set.Ioi Y ⊆ Set.Ioi (0 : ℝ) := fun _ hx => lt_trans hY hx
    have hint_powY : IntegrableOn (fun x : ℝ => (Y ^ m)⁻¹ * (x ^ m * laguerreDensity α j x))
        (Set.Ioi 0) volume := hint_pow.const_mul (Y ^ m)⁻¹
    calc
      ∫ x in Set.Ioi Y, laguerreDensity α j x
          ≤ ∫ x in Set.Ioi Y, (Y ^ m)⁻¹ * (x ^ m * laguerreDensity α j x) := by
            refine setIntegral_mono_on (hint_dens.mono_set hsub)
              (hint_powY.mono_set hsub) measurableSet_Ioi fun x hx => ?_
            have hxY : Y < x := Set.mem_Ioi.mp hx
            have hx0 : 0 < x := lt_trans hY hxY
            have hpow : Y ^ m ≤ x ^ m := pow_le_pow_left₀ hY.le hxY.le m
            have hle : 1 ≤ (Y ^ m)⁻¹ * x ^ m := by
              rw [← div_eq_inv_mul, one_le_div (pow_pos hY m)]
              exact hpow
            have hd := laguerreDensity_nonneg α j hx0
            calc
              laguerreDensity α j x = 1 * laguerreDensity α j x := (one_mul _).symm
              _ ≤ ((Y ^ m)⁻¹ * x ^ m) * laguerreDensity α j x := mul_le_mul_of_nonneg_right hle hd
              _ = (Y ^ m)⁻¹ * (x ^ m * laguerreDensity α j x) := by ring
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), (Y ^ m)⁻¹ * (x ^ m * laguerreDensity α j x) := by
            refine setIntegral_mono_set hint_powY ?_ (Filter.Eventually.of_forall hsub)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx0 : 0 < x := Set.mem_Ioi.mp hx
            exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hY.le m))
              (mul_nonneg (pow_nonneg hx0.le m) (laguerreDensity_nonneg α j hx0))
      _ = (Y ^ m)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ m * laguerreDensity α j x := integral_const_mul _ _
      _ ≤ (Y ^ m)⁻¹ * ((4 * ((m + 1 : ℕ) : ℝ)) ^ m * ((j + α + 1 : ℕ) : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left (laguerre_positive_moment α j m hα)
              (inv_nonneg.mpr (pow_nonneg hY.le m))
      _ = (4 * ((m + 1 : ℕ) : ℝ)) ^ m * (((j + α + 1 : ℕ) : ℝ) / Y) ^ m := by
            rw [div_pow]; ring

end EffectiveQUE
