-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
public import EffectiveQUE.SelbergSieve
public import EffectiveQUE.Mertens
public import EffectiveQUE.MaassSieveEngine
public import EffectiveQUE.RealDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix D.3 (Eqs. (9.9)–(9.10)): Holomorphic Shifted-Convolution Sieve & Euler Product Bounds

Proves this paper's arithmetic deductions for level-one holomorphic Hecke cusp forms
`f ∈ S_{2ℓ}(SL₂(ℤ))` from Deligne's bound `|λ_f(p^a)| ≤ a + 1`, Holowinsky–Soundararajan
`[HS10, Lemma 2]`, Mertens' first and second theorems (`Mertens.lean`), the finite positive
Euler product (`MaassSieveEngine.multiplicative_sum_le_euler_prod`), and the elementary
smooth-pair Selberg upper sieve (`SelbergSieve.target4_selberg_smooth_pair_sieve`):

1. `holo_prime_sum_shift` (`eq. (9.10)`, first inequality): shifts `[HS10, Lem 2]` from `2ℓ` to
   any `v ∈ [sieveZ N, 3N]` (`ℓ^{1/5} ≤ N ≤ ℓ^3`) at cost `O(log log log (2ℓ + 3))`.
2. `holo_euler_bound` (`eq. (9.10)`, second inequality): bounds `∑_{1 ≤ n ≤ ⌊ℓ^3⌋₊} λ_f(n)² / n`
   by `C * L(1, ad f) * log ℓ * (log log ℓ + 3)^C'`.
3. `prop_D_3_holo_shifted_conv` (`eq. (9.9)`): Rankin's trick for `a(n) > N^{1/8}`, rough-part
   stripping (`2^{4 R_N}`), smooth-pair Selberg sieve `target4`, 2-variable Euler product, and
   `2(|x| - 1) ≤ (1 + κ)(x² - 1) + κ²/(1 + κ)` at `κ = η / 2`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.HoloSieveEngine

open scoped BigOperators
open EffectiveQUE

/-! ### 1. Elementary Real, Exponential, Logarithmic, and Finite-Product Helpers -/

private lemma Icc_one_eq_Ioc_zero (K : ℕ) : Finset.Icc 1 K = Finset.Ioc 0 K := by
  ext p
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

private lemma Icc_two_filter_prime_eq (K : ℕ) :
    (Finset.Icc 2 K).filter Nat.Prime = (Finset.Icc 1 K).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨by omega, h2⟩, hp⟩
  · rintro ⟨⟨_, h2⟩, hp⟩
    exact ⟨⟨hp.two_le, h2⟩, hp⟩

private lemma pow_div_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 0 < k) :
    (x / (k : ℝ)) ^ k ≤ Real.exp x := by
  have h1 : 0 ≤ x / (k : ℝ) := div_nonneg hx (Nat.cast_nonneg k)
  have h2 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (k : ℝ))]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  calc (x / (k : ℝ)) ^ k
      ≤ (Real.exp (x / (k : ℝ))) ^ k := pow_le_pow_left₀ h1 h2 k
    _ = Real.exp ((k : ℝ) * (x / (k : ℝ))) := (Real.exp_nat_mul (x / (k : ℝ)) k).symm
    _ = Real.exp x := by rw [mul_div_cancel₀ _ hk0]

private lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp ((1 : ℝ) / 2)) ^ (2 : ℕ) < 4 := by
    rw [← Real.exp_nat_mul ((1 : ℝ) / 2) 2]
    norm_num
    exact h1
  have h3 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  calc (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h3

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : (Real.sqrt x) ^ (2 : ℕ) = x := Real.sq_sqrt (le_of_lt hx)
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log ((Real.sqrt x) ^ (2 : ℕ)) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
  linarith [log_le_self_of_pos hs]

private lemma exp_sub_one_le_mul_exp {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  have h2 : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  have h4 : x * Real.exp x ≤ x * Real.exp M :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxM) hx
  linarith

private lemma geom_three_quarters_sum_eq (M : ℕ) :
    (∑ k ∈ Finset.range M, ((3 : ℝ) / 4) ^ k) = 4 * (1 - ((3 : ℝ) / 4) ^ M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_three_quarters_sum_le (M : ℕ) :
    (∑ k ∈ Finset.range M, ((3 : ℝ) / 4) ^ k) ≤ 4 := by
  rw [geom_three_quarters_sum_eq]
  have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ M := by positivity
  linarith

private lemma geom_seven_eighths_sum_eq (M : ℕ) :
    (∑ k ∈ Finset.range M, ((7 : ℝ) / 8) ^ k) = 8 * (1 - ((7 : ℝ) / 8) ^ M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_seven_eighths_sum_le (M : ℕ) :
    (∑ k ∈ Finset.range M, ((7 : ℝ) / 8) ^ k) ≤ 8 := by
  rw [geom_seven_eighths_sum_eq]
  have hnn : (0 : ℝ) ≤ ((7 : ℝ) / 8) ^ M := by positivity
  linarith

private lemma add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private lemma sq_add_three_le (k : ℕ) :
    ((k : ℝ) + 3) ^ (2 : ℕ) ≤ 16 * ((3 : ℝ) / 2) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hih : (((k + 2 : ℕ) : ℝ) + 3) ^ (2 : ℕ) ≤ 16 * ((3 : ℝ) / 2) ^ (k + 2) := ih
      have hstep :
          (((k + 2 : ℕ) : ℝ) + 1 + 3) ^ (2 : ℕ) ≤
            ((3 : ℝ) / 2) * (((k + 2 : ℕ) : ℝ) + 3) ^ (2 : ℕ) := by
        nlinarith
      calc (((k + 2 + 1 : ℕ) : ℝ) + 3) ^ (2 : ℕ)
          = (((k + 2 : ℕ) : ℝ) + 1 + 3) ^ (2 : ℕ) := by push_cast; ring
        _ ≤ ((3 : ℝ) / 2) * (((k + 2 : ℕ) : ℝ) + 3) ^ (2 : ℕ) := hstep
        _ ≤ ((3 : ℝ) / 2) * (16 * ((3 : ℝ) / 2) ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hih (by norm_num)
        _ = 16 * ((3 : ℝ) / 2) ^ (k + 2 + 1) := by rw [pow_succ]; ring

private lemma sq_add_three_le_seven_fifths (k : ℕ) :
    ((k : ℝ) + 3) ^ (2 : ℕ) ≤ 25 * ((7 : ℝ) / 5) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hk : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
      have hih : (((k + 3 : ℕ) : ℝ) + 3) ^ (2 : ℕ) ≤ 25 * ((7 : ℝ) / 5) ^ (k + 3) := ih
      have hstep :
          (((k + 3 : ℕ) : ℝ) + 1 + 3) ^ (2 : ℕ) ≤
            ((7 : ℝ) / 5) * (((k + 3 : ℕ) : ℝ) + 3) ^ (2 : ℕ) := by
        nlinarith
      calc (((k + 3 + 1 : ℕ) : ℝ) + 3) ^ (2 : ℕ)
          = (((k + 3 : ℕ) : ℝ) + 1 + 3) ^ (2 : ℕ) := by push_cast; ring
        _ ≤ ((7 : ℝ) / 5) * (((k + 3 : ℕ) : ℝ) + 3) ^ (2 : ℕ) := hstep
        _ ≤ ((7 : ℝ) / 5) * (25 * ((7 : ℝ) / 5) ^ (k + 3)) :=
            mul_le_mul_of_nonneg_left hih (by norm_num)
        _ = 25 * ((7 : ℝ) / 5) ^ (k + 3 + 1) := by rw [pow_succ]; ring

private lemma cube_add_two_le (k : ℕ) :
    ((k : ℝ) + 2) ^ (3 : ℕ) ≤ 64 * ((3 : ℝ) / 2) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hk : (0 : ℝ) ≤ (((k + 6 : ℕ) : ℝ) - 6) := by
        have h6 : (6 : ℝ) ≤ ((k + 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ k + 6)
        linarith
      set x : ℝ := ((k + 6 : ℕ) : ℝ)
      have hih : (x + 2) ^ (3 : ℕ) ≤ 64 * ((3 : ℝ) / 2) ^ (k + 6) := ih
      have hx_nn : 0 ≤ x := Nat.cast_nonneg _
      have hid :
          ((3 : ℝ) / 2) * (x + 2) ^ (3 : ℕ) - (x + 1 + 2) ^ (3 : ℕ) =
            ((1 : ℝ) / 2) * (x - 6) * (x ^ (2 : ℕ) + 6 * x + 18) + 39 := by
        ring
      have hquad : 0 ≤ x ^ (2 : ℕ) + 6 * x + 18 := by positivity
      have hprod : 0 ≤ ((1 : ℝ) / 2) * (x - 6) * (x ^ (2 : ℕ) + 6 * x + 18) :=
        mul_nonneg (mul_nonneg (by norm_num) hk) hquad
      have hstep : (x + 1 + 2) ^ (3 : ℕ) ≤ ((3 : ℝ) / 2) * (x + 2) ^ (3 : ℕ) := by linarith
      calc (((k + 6 + 1 : ℕ) : ℝ) + 2) ^ (3 : ℕ)
          = (x + 1 + 2) ^ (3 : ℕ) := by dsimp [x]; push_cast; ring
        _ ≤ ((3 : ℝ) / 2) * (x + 2) ^ (3 : ℕ) := hstep
        _ ≤ ((3 : ℝ) / 2) * (64 * ((3 : ℝ) / 2) ^ (k + 6)) :=
            mul_le_mul_of_nonneg_left hih (by norm_num)
        _ = 64 * ((3 : ℝ) / 2) ^ (k + 6 + 1) := by rw [pow_succ]; ring

private lemma eight_fifths_le_two_rpow_three_quarters :
    (8 : ℝ) / 5 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := by
  rw [← Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 8 / 5)
    (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) < 4)]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : ((3 : ℝ) / 4) * 4 = (3 : ℝ) := by norm_num
  rw [h1, Real.rpow_ofNat, Real.rpow_ofNat]
  norm_num

private lemma sum_inv_sq_le_three (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) ≤ 3 := by
  refine le_trans (Finset.sum_le_sum (fun n hn => ?_))
    (MaassSieveEngine.sum_rpow_neg_three_halves_le X)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [Real.rpow_ofNat] at hpow
  rw [one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hpow

private lemma sum_range_le_zero_one_tail (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a) (X : ℕ) :
    (∑ a ∈ Finset.range (X + 1), F a) ≤ F 0 + F 1 + ∑ k ∈ Finset.range X, F (k + 2) := by
  have hsub : Finset.range (X + 1) ⊆ Finset.range (X + 2) :=
    Finset.range_mono (by omega)
  have h1 : (∑ a ∈ Finset.range (X + 1), F a) ≤ ∑ a ∈ Finset.range (X + 2), F a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hF a)
  rw [Finset.sum_range_succ' F (X + 1), Finset.sum_range_succ' (fun k => F (k + 1)) X] at h1
  linarith

private lemma sum_prod_le_prod_sum {α : Type*} [DecidableEq α]
    (T : Finset (ℕ × ℕ)) (w : ℕ → ℕ × ℕ → ℝ) (φ : α → ℕ → ℕ × ℕ) (P : Finset ℕ) :
    ∀ (S : Finset α),
      (∀ p ∈ P, ∀ x ∈ T, 0 ≤ w p x) →
      (∀ s ∈ S, ∀ p ∈ P, φ s p ∈ T) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, (∀ p ∈ P, φ s₁ p = φ s₂ p) → s₁ = s₂) →
      (∑ s ∈ S, ∏ p ∈ P, w p (φ s p)) ≤ ∏ p ∈ P, ∑ x ∈ T, w p x := by
  induction P using Finset.induction_on with
  | empty =>
    intro S _ _ hinj
    simp only [Finset.prod_empty]
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (fun s₁ hs₁ s₂ hs₂ =>
      hinj s₁ hs₁ s₂ hs₂ (fun p hp => False.elim (Finset.notMem_empty p hp)))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  | @insert q P' hq ih =>
    intro S hw hmap hinj
    rw [Finset.prod_insert hq]
    have hstep1 :
        (∑ s ∈ S, ∏ p ∈ insert q P', w p (φ s p)) =
          ∑ s ∈ S, w q (φ s q) * (∏ p ∈ P', w p (φ s p)) :=
      Finset.sum_congr rfl (fun s _ => Finset.prod_insert hq)
    rw [hstep1]
    have hmap_q : ∀ s ∈ S, φ s q ∈ T :=
      fun s hs => hmap s hs q (Finset.mem_insert_self q P')
    rw [← Finset.sum_fiberwise_of_maps_to hmap_q (fun s => w q (φ s q) * (∏ p ∈ P', w p (φ s p)))]
    have hstep2 :
        (∑ x ∈ T, ∑ s ∈ S.filter (fun s => φ s q = x), w q (φ s q) * (∏ p ∈ P', w p (φ s p))) ≤
          ∑ x ∈ T, w q x * (∏ p ∈ P', ∑ y ∈ T, w p y) := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      have hrew :
          (∑ s ∈ S.filter (fun s => φ s q = x), w q (φ s q) * (∏ p ∈ P', w p (φ s p))) =
            w q x * (∑ s ∈ S.filter (fun s => φ s q = x), ∏ p ∈ P', w p (φ s p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s hs => ?_)
        rw [(Finset.mem_filter.mp hs).2]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (hw q (Finset.mem_insert_self q P') x hx)
      refine ih (S.filter (fun s => φ s q = x))
        (fun p hp y hy => hw p (Finset.mem_insert_of_mem hp) y hy)
        (fun s hs p hp => hmap s (Finset.mem_filter.mp hs).1 p (Finset.mem_insert_of_mem hp))
        (fun s₁ hs₁ s₂ hs₂ hEq => ?_)
      refine hinj s₁ (Finset.mem_filter.mp hs₁).1 s₂ (Finset.mem_filter.mp hs₂).1 (fun p hp => ?_)
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rw [(Finset.mem_filter.mp hs₁).2, (Finset.mem_filter.mp hs₂).2]
      · exact hEq p hp'
    refine le_trans hstep2 ?_
    rw [← Finset.sum_mul]

/-! ### 2. Deligne Prime & Prime-Power Tail Estimates -/

private lemma hecke_prime_abs_le_two (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) :
    |f.heckeEig p| ≤ 2 := by
  have h := inp.deligne_bound f p 1 hp
  rw [pow_one] at h
  norm_num at h
  exact h

private lemma hecke_prime_sq_le_four (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) :
    f.heckeEig p ^ (2 : ℕ) ≤ 4 := by
  have h := hecke_prime_abs_le_two inp f hp
  have h2 : |f.heckeEig p| ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  linarith

private lemma hecke_prime_sq_sub_one_abs_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) :
    |f.heckeEig p ^ (2 : ℕ) - 1| ≤ 3 := by
  have h1 : 0 ≤ f.heckeEig p ^ (2 : ℕ) := sq_nonneg _
  have h2 : f.heckeEig p ^ (2 : ℕ) ≤ 4 := hecke_prime_sq_le_four inp f hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hecke_prime_pow_tail_sq_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) (X : ℕ) :
    (∑ k ∈ Finset.range X, f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) / ((p ^ (k + 2) : ℕ) : ℝ)) ≤
      64 / (p : ℝ) ^ (2 : ℕ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  calc (∑ k ∈ Finset.range X, f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) / ((p ^ (k + 2) : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range X, (16 / (p : ℝ) ^ (2 : ℕ)) * ((3 : ℝ) / 4) ^ k := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hd := inp.deligne_bound f p (k + 2) hp
        have hsq : f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) ≤ ((k : ℝ) + 3) ^ (2 : ℕ) := by
          have h1 : |f.heckeEig (p ^ (k + 2))| ≤ (k : ℝ) + 3 := by
            push_cast at hd
            linarith
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
        have hnum : f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) ≤ 16 * ((3 : ℝ) / 2) ^ k :=
          le_trans hsq (sq_add_three_le k)
        have hden : (p : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ k ≤ ((p ^ (k + 2) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, pow_add, mul_comm ((p : ℝ) ^ k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 k) (by positivity)
        have hden_pos : 0 < (p : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ k := by positivity
        calc f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) / ((p ^ (k + 2) : ℕ) : ℝ)
            ≤ (16 * ((3 : ℝ) / 2) ^ k) / ((p ^ (k + 2) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (16 * ((3 : ℝ) / 2) ^ k) / ((p : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ k) := by
              refine mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden) (by positivity)
          _ = (16 / (p : ℝ) ^ (2 : ℕ)) * (((3 : ℝ) / 2) ^ k / (2 : ℝ) ^ k) := by ring
          _ = (16 / (p : ℝ) ^ (2 : ℕ)) * ((3 : ℝ) / 4) ^ k := by
              rw [← div_pow]
              norm_num
    _ = (16 / (p : ℝ) ^ (2 : ℕ)) * ∑ k ∈ Finset.range X, ((3 : ℝ) / 4) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (16 / (p : ℝ) ^ (2 : ℕ)) * 4 :=
        mul_le_mul_of_nonneg_left (geom_three_quarters_sum_le X) (by positivity)
    _ = 64 / (p : ℝ) ^ (2 : ℕ) := by ring

private lemma hecke_prime_pow_tail_abs_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) (X : ℕ) :
    (∑ k ∈ Finset.range X, |f.heckeEig (p ^ (k + 2))| / ((p ^ (k + 2) : ℕ) : ℝ)) ≤
      64 / (p : ℝ) ^ (2 : ℕ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  calc (∑ k ∈ Finset.range X, |f.heckeEig (p ^ (k + 2))| / ((p ^ (k + 2) : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range X, (16 / (p : ℝ) ^ (2 : ℕ)) * ((3 : ℝ) / 4) ^ k := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hd := inp.deligne_bound f p (k + 2) hp
        have h1 : |f.heckeEig (p ^ (k + 2))| ≤ (k : ℝ) + 3 := by
          push_cast at hd
          linarith
        have hsq : (k : ℝ) + 3 ≤ ((k : ℝ) + 3) ^ (2 : ℕ) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith
        have hnum : |f.heckeEig (p ^ (k + 2))| ≤ 16 * ((3 : ℝ) / 2) ^ k :=
          le_trans (le_trans h1 hsq) (sq_add_three_le k)
        have hden : (p : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ k ≤ ((p ^ (k + 2) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, pow_add, mul_comm ((p : ℝ) ^ k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 k) (by positivity)
        have hden_pos : 0 < (p : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ k := by positivity
        calc |f.heckeEig (p ^ (k + 2))| / ((p ^ (k + 2) : ℕ) : ℝ)
            ≤ (16 * ((3 : ℝ) / 2) ^ k) / ((p ^ (k + 2) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (16 * ((3 : ℝ) / 2) ^ k) / ((p : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden) (by positivity)
          _ = (16 / (p : ℝ) ^ (2 : ℕ)) * (((3 : ℝ) / 2) ^ k / (2 : ℝ) ^ k) := by ring
          _ = (16 / (p : ℝ) ^ (2 : ℕ)) * ((3 : ℝ) / 4) ^ k := by
              rw [← div_pow]
              norm_num
    _ = (16 / (p : ℝ) ^ (2 : ℕ)) * ∑ k ∈ Finset.range X, ((3 : ℝ) / 4) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (16 / (p : ℝ) ^ (2 : ℕ)) * 4 :=
        mul_le_mul_of_nonneg_left (geom_three_quarters_sum_le X) (by positivity)
    _ = 64 / (p : ℝ) ^ (2 : ℕ) := by ring

private lemma hecke_prime_pow_tail_rpow_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) {τ : ℝ} (_hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 4)
    (X : ℕ) :
    (∑ k ∈ Finset.range X,
        f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) * ((p ^ (k + 2) : ℕ) : ℝ) ^ τ /
          ((p ^ (k + 2) : ℕ) : ℝ)) ≤
      200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_base : (p : ℝ) ^ (-((3 : ℝ) / 4)) ≤ (5 : ℝ) / 8 := by
    rw [Real.rpow_neg (le_of_lt hp_pos)]
    have hge : (8 : ℝ) / 5 ≤ (p : ℝ) ^ ((3 : ℝ) / 4) :=
      le_trans eight_fifths_le_two_rpow_three_quarters
        (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
    calc ((p : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤ ((8 : ℝ) / 5)⁻¹ := inv_anti₀ (by norm_num) hge
      _ = (5 : ℝ) / 8 := by norm_num
  calc (∑ k ∈ Finset.range X,
          f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) * ((p ^ (k + 2) : ℕ) : ℝ) ^ τ /
            ((p ^ (k + 2) : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range X, (25 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) * ((7 : ℝ) / 8) ^ k := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hd := inp.deligne_bound f p (k + 2) hp
        have hsq : f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) ≤ 25 * ((7 : ℝ) / 5) ^ k := by
          have h1 : |f.heckeEig (p ^ (k + 2))| ≤ (k : ℝ) + 3 := by
            push_cast at hd
            linarith
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          exact le_trans h2 (sq_add_three_le_seven_fifths k)
        have hpow_eq :
            ((p ^ (k + 2) : ℕ) : ℝ) ^ τ / ((p ^ (k + 2) : ℕ) : ℝ) =
              (p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (τ - 1)) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (k + 2),
            ← Real.rpow_mul (le_of_lt hp_pos), ← Real.rpow_sub hp_pos]
          congr 1
          ring
        have hexp_le :
            ((k + 2 : ℕ) : ℝ) * (τ - 1) ≤
              -((3 : ℝ) / 2) + (-((3 : ℝ) / 4)) * (k : ℝ) := by
          have hk_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
          nlinarith
        have hrpow_le :
            ((p ^ (k + 2) : ℕ) : ℝ) ^ τ / ((p ^ (k + 2) : ℕ) : ℝ) ≤
              ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((5 : ℝ) / 8) ^ k := by
          rw [hpow_eq]
          calc (p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (τ - 1))
              ≤ (p : ℝ) ^ (-((3 : ℝ) / 2) + (-((3 : ℝ) / 4)) * (k : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
            _ = (p : ℝ) ^ (-((3 : ℝ) / 2)) * (p : ℝ) ^ ((-((3 : ℝ) / 4)) * (k : ℝ)) :=
                Real.rpow_add hp_pos _ _
            _ = ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((p : ℝ) ^ (-((3 : ℝ) / 4))) ^ k := by
                rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_mul (le_of_lt hp_pos),
                  Real.rpow_natCast]
            _ ≤ ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((5 : ℝ) / 8) ^ k := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hp_pos) _) hp_base k
        calc f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) * ((p ^ (k + 2) : ℕ) : ℝ) ^ τ /
              ((p ^ (k + 2) : ℕ) : ℝ)
            = f.heckeEig (p ^ (k + 2)) ^ (2 : ℕ) *
                (((p ^ (k + 2) : ℕ) : ℝ) ^ τ / ((p ^ (k + 2) : ℕ) : ℝ)) :=
              mul_div_assoc _ _ _
          _ ≤ (25 * ((7 : ℝ) / 5) ^ k) *
                (((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ((5 : ℝ) / 8) ^ k) :=
              mul_le_mul hsq hrpow_le (by positivity) (by positivity)
          _ = (25 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) *
                (((7 : ℝ) / 5) ^ k * ((5 : ℝ) / 8) ^ k) := by ring
          _ = (25 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) * ((7 : ℝ) / 8) ^ k := by
              rw [← mul_pow]
              norm_num
    _ = (25 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) * ∑ k ∈ Finset.range X, ((7 : ℝ) / 8) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (25 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) * 8 :=
        mul_le_mul_of_nonneg_left (geom_seven_eighths_sum_le X) (by positivity)
    _ = 200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by ring

private lemma hecke_two_var_bad_prime_shell (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ j)| / ((p : ℝ) ^ (max i j))) ≤
      1 + 2 * ∑ k ∈ Finset.range m, ((k : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (k + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  induction m with
  | zero =>
    simp [f.heckeEig_one]
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1)]
    have hsplit :
        (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
            |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ j)| / ((p : ℝ) ^ (max i j))) =
          (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
              |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ j)| / ((p : ℝ) ^ (max i j))) +
            (∑ i ∈ Finset.range (m + 1),
              |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ (m + 1))| /
                ((p : ℝ) ^ (max i (m + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_range_succ _ (m + 1))
    rw [hsplit]
    have hshell1 :
        (∑ i ∈ Finset.range (m + 1),
            |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ (m + 1))| /
              ((p : ℝ) ^ (max i (m + 1)))) ≤
          ((m : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (m + 1) := by
      calc (∑ i ∈ Finset.range (m + 1),
              |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ (m + 1))| /
                ((p : ℝ) ^ (max i (m + 1))))
          ≤ ∑ _i ∈ Finset.range (m + 1), ((m : ℝ) + 2) ^ (2 : ℕ) / (p : ℝ) ^ (m + 1) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hi_le : i ≤ m + 1 := by
              have := Finset.mem_range.mp hi
              omega
            rw [Nat.max_eq_right hi_le]
            have hdi := inp.deligne_bound f p i hp
            have hdm := inp.deligne_bound f p (m + 1) hp
            have hi_real : (i : ℝ) + 1 ≤ (m : ℝ) + 2 := by
              have : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hi_le
              linarith
            have hm_real : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
            rw [hm_real] at hdm
            have hprod :
                |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ (m + 1))| ≤ ((m : ℝ) + 2) ^ (2 : ℕ) := by
              have := mul_le_mul (le_trans hdi hi_real) hdm (abs_nonneg _) (by positivity)
              linarith [show ((m : ℝ) + 2) * ((m : ℝ) + 2) = ((m : ℝ) + 2) ^ (2 : ℕ) by ring]
            exact div_le_div_of_nonneg_right hprod (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * (((m : ℝ) + 2) ^ (2 : ℕ) / (p : ℝ) ^ (m + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((m : ℝ) + 2) * (((m : ℝ) + 2) ^ (2 : ℕ) / (p : ℝ) ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            push_cast
            linarith
        _ = ((m : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (m + 1) := by ring
    have hshell2 :
        (∑ j ∈ Finset.range (m + 2),
            |f.heckeEig (p ^ (m + 1))| * |f.heckeEig (p ^ j)| /
              ((p : ℝ) ^ (max (m + 1) j))) ≤
          ((m : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (m + 1) := by
      calc (∑ j ∈ Finset.range (m + 2),
              |f.heckeEig (p ^ (m + 1))| * |f.heckeEig (p ^ j)| /
                ((p : ℝ) ^ (max (m + 1) j)))
          ≤ ∑ _j ∈ Finset.range (m + 2), ((m : ℝ) + 2) ^ (2 : ℕ) / (p : ℝ) ^ (m + 1) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hj_le : j ≤ m + 1 := by
              have := Finset.mem_range.mp hj
              omega
            rw [Nat.max_eq_left hj_le]
            have hdj := inp.deligne_bound f p j hp
            have hdm := inp.deligne_bound f p (m + 1) hp
            have hj_real : (j : ℝ) + 1 ≤ (m : ℝ) + 2 := by
              have : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj_le
              linarith
            have hm_real : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
            rw [hm_real] at hdm
            have hprod :
                |f.heckeEig (p ^ (m + 1))| * |f.heckeEig (p ^ j)| ≤ ((m : ℝ) + 2) ^ (2 : ℕ) := by
              have := mul_le_mul hdm (le_trans hdj hj_real) (abs_nonneg _) (by positivity)
              linarith [show ((m : ℝ) + 2) * ((m : ℝ) + 2) = ((m : ℝ) + 2) ^ (2 : ℕ) by ring]
            exact div_le_div_of_nonneg_right hprod (by positivity)
        _ = ((m + 2 : ℕ) : ℝ) * (((m : ℝ) + 2) ^ (2 : ℕ) / (p : ℝ) ^ (m + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((m : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (m + 1) := by
            push_cast
            ring
    rw [Finset.sum_range_succ (fun k => ((k : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (k + 1)) m]
    linarith

private lemma hecke_two_var_bad_prime_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ j)| / ((p : ℝ) ^ (max i j))) ≤
      1 + 512 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  refine le_trans (hecke_two_var_bad_prime_shell inp f hp m) ?_
  have htail :
      (∑ k ∈ Finset.range m, ((k : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (k + 1)) ≤ 256 / (p : ℝ) := by
    calc (∑ k ∈ Finset.range m, ((k : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (k + 1))
        ≤ ∑ k ∈ Finset.range m, (64 / (p : ℝ)) * ((3 : ℝ) / 4) ^ k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hnum := cube_add_two_le k
          have hden : (p : ℝ) * (2 : ℝ) ^ k ≤ (p : ℝ) ^ (k + 1) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 k) (by positivity)
          have hden_pos : 0 < (p : ℝ) * (2 : ℝ) ^ k := by positivity
          calc ((k : ℝ) + 2) ^ (3 : ℕ) / (p : ℝ) ^ (k + 1)
              ≤ (64 * ((3 : ℝ) / 2) ^ k) / (p : ℝ) ^ (k + 1) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (64 * ((3 : ℝ) / 2) ^ k) / ((p : ℝ) * (2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden) (by positivity)
            _ = (64 / (p : ℝ)) * (((3 : ℝ) / 2) ^ k / (2 : ℝ) ^ k) := by ring
            _ = (64 / (p : ℝ)) * ((3 : ℝ) / 4) ^ k := by
                rw [← div_pow]
                norm_num
      _ = (64 / (p : ℝ)) * ∑ k ∈ Finset.range m, ((3 : ℝ) / 4) ^ k := by rw [← Finset.mul_sum]
      _ ≤ (64 / (p : ℝ)) * 4 :=
          mul_le_mul_of_nonneg_left (geom_three_quarters_sum_le m) (by positivity)
      _ = 256 / (p : ℝ) := by ring
  have h256 : 2 * (256 / (p : ℝ)) = 512 / (p : ℝ) := by ring
  linarith

/-! ### 3. Sieve Scale Estimates & Theorems 1 and 2 (`holo_prime_sum_shift`, `holo_euler_bound`) -/

private lemma prime_sum_diff_le_of_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {A B : ℕ} (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) -
     (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ))| ≤
    3 * ((∑ p ∈ (Finset.Ioc 0 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
         (∑ p ∈ (Finset.Ioc 0 A).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) := by
  have hsub : (Finset.Icc 1 A).filter Nat.Prime ⊆ (Finset.Icc 1 B).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hAB⟩, hp.2⟩
  have hdiff1 :
      (∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) =
      ∑ p ∈ ((Finset.Icc 1 B).filter Nat.Prime) \ ((Finset.Icc 1 A).filter Nat.Prime),
        (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ) := by
    linarith [Finset.sum_sdiff hsub (f := fun p : ℕ => (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ))]
  have hdiff2 :
      (∑ p ∈ (Finset.Ioc 0 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.Ioc 0 A).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ p ∈ ((Finset.Icc 1 B).filter Nat.Prime) \ ((Finset.Icc 1 A).filter Nat.Prime),
        (1 : ℝ) / (p : ℝ) := by
    rw [← Icc_one_eq_Ioc_zero B, ← Icc_one_eq_Ioc_zero A]
    linarith [Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))]
  rw [hdiff1, hdiff2, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  rw [abs_div, abs_of_pos hp_pos]
  have h3 := hecke_prime_sq_sub_one_abs_le inp f hp_prime
  calc |f.heckeEig p ^ (2 : ℕ) - 1| / (p : ℝ)
      ≤ 3 / (p : ℝ) := div_le_div_of_nonneg_right h3 (le_of_lt hp_pos)
    _ = 3 * ((1 : ℝ) / (p : ℝ)) := by ring

private lemma prime_sum_diff_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (A B : ℕ) :
    |(∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) -
     (∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ))| ≤
    3 * |(∑ p ∈ (Finset.Ioc 0 A).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
         (∑ p ∈ (Finset.Ioc 0 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ))| := by
  rcases le_total A B with hAB | hBA
  · rw [abs_sub_comm, abs_sub_comm (∑ p ∈ (Finset.Ioc 0 A).filter Nat.Prime, (1 : ℝ) / (p : ℝ))]
    refine le_trans (prime_sum_diff_le_of_le inp f hAB) ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  · refine le_trans (prime_sum_diff_le_of_le inp f hBA) ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

private structure SieveScaleData (ℓ N : ℕ) (K : ℝ) : Prop where
  hlog_ℓ : 5 * Real.exp (Real.exp K) ≤ Real.log (ℓ : ℝ)
  hlog_N : Real.exp (Real.exp K) ≤ Real.log (N : ℝ)
  hJJ_ge : Real.exp K ≤ Real.log (Real.log (ℓ : ℝ))
  hJ_ge : Real.exp K ≤ sieveJ N
  hlogJ_ge : K ≤ Real.log (sieveJ N)
  hJ_le_JJ : sieveJ N ≤ 2 * Real.log (Real.log (ℓ : ℝ))
  hJ_ge_JJ : Real.log (Real.log (ℓ : ℝ)) - 5 ≤ sieveJ N
  hR_ge : 256 ≤ sieveR N
  hR_le_J : sieveR N ≤ 128 * sieveJ N
  hR_le_div : sieveR N ≤ (128 / K) * sieveJ N
  hlogZ_eq : Real.log (sieveZ N) = Real.log (N : ℝ) / sieveR N
  hlogZ_ge : sieveJ N ^ (2 : ℕ) / 3456 ≤ Real.log (sieveZ N)
  hz_ge_two : 2 ≤ sieveZ N
  hz_le_N : sieveZ N ≤ (N : ℝ)

private lemma get_sieve_scales {ℓ N : ℕ} {K : ℝ} (hK : 40 ≤ K)
    (hℓ_exp : Real.exp (5 * Real.exp (Real.exp K)) ≤ (ℓ : ℝ))
    (hN_lo : (ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ (ℓ : ℝ) ^ (3 : ℕ)) :
    SieveScaleData ℓ N K := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hℓ_exp
  have hlog_ℓ : 5 * Real.exp (Real.exp K) ≤ Real.log (ℓ : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hℓ_exp
    rwa [Real.log_exp] at this
  have hexpK_ge : 10000 ≤ Real.exp K := by
    calc (10000 : ℝ) = (40 / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) := by norm_num
      _ ≤ (K / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 4
      _ ≤ Real.exp K := pow_div_le_exp (by linarith) 4 (by omega)
  have hexp_expK_ge : 10000 ≤ Real.exp (Real.exp K) := by
    linarith [Real.add_one_le_exp (Real.exp K)]
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hℓ_pos _) hN_lo
  have hlog_N : Real.exp (Real.exp K) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hℓ_pos _) hN_lo
    rw [Real.log_rpow hℓ_pos] at h1
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := by linarith
  have hJ_ge : Real.exp K ≤ sieveJ N := by
    unfold sieveJ
    have h1 := Real.log_le_log (Real.exp_pos _) hlog_N
    rwa [Real.log_exp] at h1
  have hJ_pos : 0 < sieveJ N := by linarith
  have hlogJ_ge : K ≤ Real.log (sieveJ N) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hJ_ge
    rwa [Real.log_exp] at h1
  have hJJ_ge : Real.exp K ≤ Real.log (Real.log (ℓ : ℝ)) := by
    have hle : Real.exp (Real.exp K) ≤ Real.log (ℓ : ℝ) := by
      have := Real.exp_pos (Real.exp K)
      linarith
    have h1 := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at h1
  have hlog_N_hi : Real.log (N : ℝ) ≤ 3 * Real.log (ℓ : ℝ) := by
    have h1 := Real.log_le_log hN_pos hN_hi
    rwa [Real.log_pow] at h1
  have hJ_le_JJ : sieveJ N ≤ 2 * Real.log (Real.log (ℓ : ℝ)) := by
    unfold sieveJ
    have h1 := Real.log_le_log hlogN_pos hlog_N_hi
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogℓ_pos)] at h1
    have hlog3 : Real.log 3 ≤ 3 := log_le_self_of_pos (by norm_num)
    linarith
  have hJ_ge_JJ : Real.log (Real.log (ℓ : ℝ)) - 5 ≤ sieveJ N := by
    unfold sieveJ
    have hlo : ((1 : ℝ) / 5) * Real.log (ℓ : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hℓ_pos _) hN_lo
      rwa [Real.log_rpow hℓ_pos] at h1
    have h2 := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogℓ_pos)] at h2
    have hlog_inv5 : -5 ≤ Real.log ((1 : ℝ) / 5) := by
      rw [one_div, Real.log_inv]
      linarith [log_le_self_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  have hR_ge : 256 ≤ sieveR N := by
    unfold sieveR
    have hsqrtJ : 100 ≤ Real.sqrt (sieveJ N) := by
      have h100 : (100 : ℝ) ^ (2 : ℕ) ≤ sieveJ N := by linarith
      have hsq := Real.sqrt_le_sqrt h100
      rwa [Real.sqrt_sq (by norm_num)] at hsq
    have hlogJ_le : 2 * Real.log (sieveJ N) ≤ sieveJ N := by
      have h1 := log_le_two_sqrt hJ_pos
      have hsq : (Real.sqrt (sieveJ N)) ^ (2 : ℕ) = sieveJ N := Real.sq_sqrt (le_of_lt hJ_pos)
      nlinarith
    have hlogJ_pos : 0 < Real.log (sieveJ N) := by linarith
    rw [le_div_iff₀ hlogJ_pos]
    linarith
  have hR_le_div : sieveR N ≤ (128 / K) * sieveJ N := by
    unfold sieveR
    have hlogJ_pos : 0 < Real.log (sieveJ N) := by linarith
    have hK_pos : 0 < K := by linarith
    calc 128 * sieveJ N / Real.log (sieveJ N)
        = (128 * sieveJ N) * (Real.log (sieveJ N))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (128 * sieveJ N) * K⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hK_pos hlogJ_ge) (by positivity)
      _ = (128 / K) * sieveJ N := by ring
  have hR_le_J : sieveR N ≤ 128 * sieveJ N := by
    have h1 : 128 / K ≤ 128 := by
      rw [div_le_iff₀ (by linarith : 0 < K)]
      nlinarith
    nlinarith
  have hR_pos : 0 < sieveR N := by linarith
  have hlogZ_eq : Real.log (sieveZ N) = Real.log (N : ℝ) / sieveR N := by
    unfold sieveZ
    rw [Real.log_rpow hN_pos]
    ring
  have hlogZ_ge : sieveJ N ^ (2 : ℕ) / 3456 ≤ Real.log (sieveZ N) := by
    rw [hlogZ_eq]
    have hexpJ : Real.exp (sieveJ N) = Real.log (N : ℝ) := by
      unfold sieveJ
      exact Real.exp_log hlogN_pos
    have hcube : (sieveJ N / ((3 : ℕ) : ℝ)) ^ (3 : ℕ) ≤ Real.log (N : ℝ) := by
      rw [← hexpJ]
      exact pow_div_le_exp (le_of_lt hJ_pos) 3 (by omega)
    have hden_pos : 0 < 128 * sieveJ N := by positivity
    calc sieveJ N ^ (2 : ℕ) / 3456
        = ((sieveJ N / ((3 : ℕ) : ℝ)) ^ (3 : ℕ)) / (128 * sieveJ N) := by
          field_simp [ne_of_gt hJ_pos]
          ring
      _ ≤ Real.log (N : ℝ) / (128 * sieveJ N) :=
          div_le_div_of_nonneg_right hcube (le_of_lt hden_pos)
      _ ≤ Real.log (N : ℝ) / sieveR N :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hR_pos hR_le_J) (le_of_lt hlogN_pos)
  have hz_pos : 0 < sieveZ N := by
    unfold sieveZ
    exact Real.rpow_pos_of_pos hN_pos _
  have hz_ge_two : 2 ≤ sieveZ N := by
    have hlogZ_big : 10 ≤ Real.log (sieveZ N) := by
      have : (10000 : ℝ) ^ (2 : ℕ) / 3456 ≤ sieveJ N ^ (2 : ℕ) / 3456 := by
        have hsq : (10000 : ℝ) ^ (2 : ℕ) ≤ sieveJ N ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (le_trans hexpK_ge hJ_ge) 2
        linarith
      linarith
    have hexpZ : Real.exp (Real.log (sieveZ N)) = sieveZ N := Real.exp_log hz_pos
    linarith [Real.add_one_le_exp (Real.log (sieveZ N))]
  have hz_le_N : sieveZ N ≤ (N : ℝ) := by
    unfold sieveZ
    have hN1 : 1 ≤ (N : ℝ) := by
      have : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log hN_pos
      linarith [Real.add_one_le_exp (Real.log (N : ℝ))]
    have hinv_le : 1 / sieveR N ≤ 1 := by
      rw [div_le_iff₀ hR_pos]
      linarith
    calc (N : ℝ) ^ (1 / sieveR N) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hinv_le
      _ = (N : ℝ) := Real.rpow_one _
  exact
    { hlog_ℓ := hlog_ℓ
      hlog_N := hlog_N
      hJJ_ge := hJJ_ge
      hJ_ge := hJ_ge
      hlogJ_ge := hlogJ_ge
      hJ_le_JJ := hJ_le_JJ
      hJ_ge_JJ := hJ_ge_JJ
      hR_ge := hR_ge
      hR_le_J := hR_le_J
      hR_le_div := hR_le_div
      hlogZ_eq := hlogZ_eq
      hlogZ_ge := hlogZ_ge
      hz_ge_two := hz_ge_two
      hz_le_N := hz_le_N }

private lemma triple_log_two_le_two_triple_log {ℓ : ℕ}
    (hlog_ℓ : 100 ≤ Real.log (ℓ : ℝ))
    (hJJ : 100 ≤ Real.log (Real.log (ℓ : ℝ))) :
    Real.log (Real.log (Real.log (2 * (ℓ : ℝ)) + 3) + 3) ≤
      2 * Real.log (Real.log (Real.log (ℓ : ℝ)) + 3) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (ℓ : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg ℓ)
    rw [h0, Real.log_zero] at hlog_ℓ
    linarith
  set JJ : ℝ := Real.log (Real.log (ℓ : ℝ))
  have h1 : Real.log (2 * (ℓ : ℝ)) + 3 ≤ (Real.log (ℓ : ℝ)) ^ (2 : ℕ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hℓ_pos)]
    have hlog2 : Real.log 2 ≤ 2 := log_le_self_of_pos (by norm_num)
    nlinarith
  have hpos1 : 0 < Real.log (2 * (ℓ : ℝ)) + 3 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hℓ_pos)]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have h2 : Real.log (Real.log (2 * (ℓ : ℝ)) + 3) ≤ 2 * JJ := by
    have := Real.log_le_log hpos1 h1
    rwa [Real.log_pow] at this
  have h3 : Real.log (Real.log (2 * (ℓ : ℝ)) + 3) + 3 ≤ (JJ + 3) ^ (2 : ℕ) := by
    nlinarith
  have hpos2 : 0 < Real.log (Real.log (2 * (ℓ : ℝ)) + 3) + 3 := by
    have hge1 : 1 ≤ Real.log (2 * (ℓ : ℝ)) + 3 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hℓ_pos)]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have : 0 ≤ Real.log (Real.log (2 * (ℓ : ℝ)) + 3) := Real.log_nonneg hge1
    linarith
  have h4 := Real.log_le_log hpos2 h3
  rwa [Real.log_pow] at h4

/-- **Appendix D.3 (`eq. (9.10)`, prime-sum endpoint shift):**
    Shifting `[HS10, Lemma 2]` from `2ℓ` to any `v ∈ [sieveZ N, 3N]` (`ℓ^{1/5} ≤ N ≤ ℓ^3`)
    via `|λ_f(p)| ≤ 2` (Deligne) and Mertens' second theorem costs `O(log(log(log(2ℓ) + 3) + 3))`. -/
theorem holo_prime_sum_shift (inp : PublishedAutomorphicInputs) :
    ∃ (L₀ : ℕ) (C : ℝ), 6 ≤ L₀ ∧ 0 < C ∧
      ∀ (f : HoloHeckeCuspForm) (N : ℕ) (v : ℝ),
        L₀ ≤ f.ℓ →
        (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) →
        (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 →
        sieveZ N ≤ v →
        v ≤ 3 * (N : ℝ) →
        (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime,
            (f.heckeEig p ^ 2 - 1) / (p : ℝ)) ≤
          Real.log (inp.L_ad_holo f) +
            C * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) := by
  rcases Mertens.sum_prime_div_eq_log_log with ⟨C_M_raw, hC_M_raw⟩
  let C_M : ℝ := max 1 C_M_raw
  have hC_M_pos : 0 < C_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L_real : ℝ := Real.exp (5 * Real.exp (Real.exp 40))
  let L₀ : ℕ := max 6 ⌈L_real⌉₊
  let C : ℝ := inp.C_HS + 3 * (2 * C_M + 1283)
  have hC_pos : 0 < C := by
    have := inp.hC_HS
    positivity
  refine ⟨L₀, C, le_max_left _ _, hC_pos, ?_⟩
  intro f N v hℓ hN_lo hN_hi hv_lo hv_hi
  have hℓ_exp : L_real ≤ (f.ℓ : ℝ) := by
    have h1 : L_real ≤ (⌈L_real⌉₊ : ℝ) := Nat.le_ceil L_real
    have h2 : (⌈L_real⌉₊ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast le_max_right 6 ⌈L_real⌉₊
    have h3 : (L₀ : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have sc := get_sieve_scales (by norm_num : (40 : ℝ) ≤ 40) hℓ_exp hN_lo hN_hi
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hℓ_pos : (0 : ℝ) < (f.ℓ : ℝ) := by linarith
  have hv_ge2 : 2 ≤ v := le_trans sc.hz_ge_two hv_lo
  have h2ℓ_ge2 : (2 : ℝ) ≤ ((2 * f.ℓ : ℕ) : ℝ) := by
    push_cast
    linarith
  have hM_v :
      |(∑ p ∈ (Finset.Ioc 0 ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log v)| ≤ C_M :=
    le_trans (hC_M_raw v hv_ge2) (le_max_right _ _)
  have hM_2ℓ :
      |(∑ p ∈ (Finset.Ioc 0 (2 * f.ℓ)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log (2 * (f.ℓ : ℝ)))| ≤ C_M := by
    have hraw := le_trans (hC_M_raw ((2 * f.ℓ : ℕ) : ℝ) h2ℓ_ge2) (le_max_right 1 C_M_raw)
    rw [Nat.floor_natCast] at hraw
    push_cast at hraw
    exact hraw
  set JJ : ℝ := Real.log (Real.log (f.ℓ : ℝ))
  have hJJ_ge10 : 10 ≤ JJ := by
    have := Real.add_one_le_exp (40 : ℝ)
    linarith [sc.hJJ_ge]
  have hlogℓ_pos : 0 < Real.log (f.ℓ : ℝ) := by
    have := Real.exp_pos (Real.exp (40 : ℝ))
    linarith [sc.hlog_ℓ]
  have hv_le_pow4 : v ≤ (f.ℓ : ℝ) ^ (4 : ℕ) := by
    have h3N : 3 * (N : ℝ) ≤ 3 * (f.ℓ : ℝ) ^ (3 : ℕ) := by linarith
    have h3ℓ : 3 * (f.ℓ : ℝ) ^ (3 : ℕ) ≤ (f.ℓ : ℝ) ^ (4 : ℕ) := by
      have : (f.ℓ : ℝ) ^ (4 : ℕ) = (f.ℓ : ℝ) * (f.ℓ : ℝ) ^ (3 : ℕ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hloglogv_hi : Real.log (Real.log v) ≤ 4 + JJ := by
    have h1 : Real.log v ≤ 4 * Real.log (f.ℓ : ℝ) := by
      have := Real.log_le_log (by linarith : 0 < v) hv_le_pow4
      rwa [Real.log_pow] at this
    have h2 := Real.log_le_log hlogv_pos h1
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogℓ_pos)] at h2
    have hlog4 : Real.log 4 ≤ 4 := log_le_self_of_pos (by norm_num)
    linarith
  have hloglogv_lo : JJ - 1280 - Real.log JJ ≤ Real.log (Real.log v) := by
    have hR_pos : 0 < sieveR N := by linarith [sc.hR_ge]
    have hR_le_256JJ : sieveR N ≤ 256 * JJ := by linarith [sc.hR_le_J, sc.hJ_le_JJ]
    have hlogN_lo : ((1 : ℝ) / 5) * Real.log (f.ℓ : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hℓ_pos _) hN_lo
      rwa [Real.log_rpow hℓ_pos] at h1
    have hlogZ_lo : Real.log (f.ℓ : ℝ) / (1280 * JJ) ≤ Real.log (sieveZ N) := by
      rw [sc.hlogZ_eq]
      calc Real.log (f.ℓ : ℝ) / (1280 * JJ)
          = (((1 : ℝ) / 5) * Real.log (f.ℓ : ℝ)) / (256 * JJ) := by ring
        _ ≤ Real.log (N : ℝ) / (256 * JJ) :=
            div_le_div_of_nonneg_right hlogN_lo (by positivity)
        _ ≤ Real.log (N : ℝ) / sieveR N :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hR_pos hR_le_256JJ) (by linarith [sc.hlog_N])
    have hlogZ_le_v : Real.log (sieveZ N) ≤ Real.log v :=
      Real.log_le_log (by linarith [sc.hz_ge_two]) hv_lo
    have hdiv_pos : 0 < Real.log (f.ℓ : ℝ) / (1280 * JJ) := by positivity
    have hlog2 := Real.log_le_log hdiv_pos (le_trans hlogZ_lo hlogZ_le_v)
    rw [Real.log_div (ne_of_gt hlogℓ_pos) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at hlog2
    have hlog1280 : Real.log 1280 ≤ 1280 := log_le_self_of_pos (by norm_num)
    linarith
  have hlog2ℓ_pos : 0 < Real.log (2 * (f.ℓ : ℝ)) := Real.log_pos (by linarith)
  have hloglog2ℓ_lo : JJ ≤ Real.log (Real.log (2 * (f.ℓ : ℝ))) := by
    have h1 : Real.log (f.ℓ : ℝ) ≤ Real.log (2 * (f.ℓ : ℝ)) :=
      Real.log_le_log hℓ_pos (by linarith)
    exact Real.log_le_log hlogℓ_pos h1
  have hloglog2ℓ_hi : Real.log (Real.log (2 * (f.ℓ : ℝ))) ≤ 2 + JJ := by
    have h1 : 2 * (f.ℓ : ℝ) ≤ (f.ℓ : ℝ) ^ (2 : ℕ) := by nlinarith
    have h2 : Real.log (2 * (f.ℓ : ℝ)) ≤ 2 * Real.log (f.ℓ : ℝ) := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have h3 := Real.log_le_log hlog2ℓ_pos h2
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogℓ_pos)] at h3
    have hlog2 : Real.log 2 ≤ 2 := log_le_self_of_pos (by norm_num)
    linarith
  have hlogJJ_nn : 0 ≤ Real.log JJ := Real.log_nonneg (by linarith)
  have habs_logs :
      |Real.log (Real.log v) - Real.log (Real.log (2 * (f.ℓ : ℝ)))| ≤ 1282 + Real.log JJ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hR_diff :
      |(∑ p ∈ (Finset.Ioc 0 ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.Ioc 0 (2 * f.ℓ)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))| ≤
        2 * C_M + 1282 + Real.log JJ := by
    set R1 := ∑ p ∈ (Finset.Ioc 0 ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    set R2 := ∑ p ∈ (Finset.Ioc 0 (2 * f.ℓ)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    have h1 := abs_le.mp hM_v
    have h2 := abs_le.mp hM_2ℓ
    have h3 := abs_le.mp habs_logs
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hshift_abs := prime_sum_diff_le inp f ⌊v⌋₊ (2 * f.ℓ)
  have hHS := inp.hs10_lemma2 f
  set T : ℝ := Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3)
  have hlogJJ_le_T : Real.log JJ ≤ T := by
    have h1 : JJ ≤ Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3 := by
      have : Real.log (Real.log (2 * (f.ℓ : ℝ))) ≤
          Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) :=
        Real.log_le_log hlog2ℓ_pos (by linarith)
      linarith
    exact Real.log_le_log (by linarith) h1
  have h1_le_T : 1 ≤ T := by
    have he1 : Real.exp 1 ≤ JJ :=
      le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 40)) sc.hJJ_ge
    have : 1 ≤ Real.log JJ := by
      have := Real.log_le_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at this
    linarith
  have hS_diff :
      (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 (2 * f.ℓ)).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        3 * (2 * C_M + 1283) * T := by
    have hle1 := (abs_le.mp hshift_abs).2
    have hle2 : 3 * (2 * C_M + 1282 + Real.log JJ) ≤ 3 * (2 * C_M + 1283) * T := by
      have hpos_coef : 0 ≤ 2 * C_M + 1282 := by positivity
      nlinarith
    linarith
  have hfinal :
      (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) + C * T := by
    dsimp only [C]
    linarith
  exact hfinal

/-- **Appendix D.3 (`eq. (9.10)`, positive Euler product for holomorphic cusp escape):**
    Using `multiplicative_sum_le_euler_prod`, Deligne's bound `|λ_f(p^a)| ≤ a + 1`,
    `holo_prime_sum_shift`, and Mertens' second theorem,
    `∑_{1 ≤ n ≤ ⌊ℓ^3⌋₊} λ_f(n)² / n ≤ C * L(1, ad f) * log ℓ * (log(log ℓ) + 3)^C'`. -/
theorem holo_euler_bound (inp : PublishedAutomorphicInputs) :
    ∃ (L₀ : ℕ) (C C' : ℝ), 6 ≤ L₀ ∧ 0 < C ∧ 0 < C' ∧
      ∀ (f : HoloHeckeCuspForm),
        L₀ ≤ f.ℓ →
        (∑ n ∈ Finset.Icc 1 ⌊(f.ℓ : ℝ) ^ 3⌋₊, f.heckeEig n ^ 2 / (n : ℝ)) ≤
          C * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) *
            (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C' := by
  rcases holo_prime_sum_shift inp with ⟨L₀_shift, C₁, hL₀_shift, hC₁, h_shift⟩
  rcases Mertens.sum_prime_div_eq_log_log with ⟨C_M_raw, hC_M_raw⟩
  let C_M : ℝ := max 1 C_M_raw
  have hC_M_pos : 0 < C_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let L_real : ℝ := Real.exp (5 * Real.exp (Real.exp 40))
  let L₀ : ℕ := max L₀_shift ⌈L_real⌉₊
  let C : ℝ := Real.exp (Real.log 3 + C_M + 192)
  let C' : ℝ := 2 * C₁
  refine ⟨L₀, C, C', le_trans hL₀_shift (le_max_left _ _), Real.exp_pos _, by positivity, ?_⟩
  intro f hℓ
  have hℓ_shift : L₀_shift ≤ f.ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_exp : L_real ≤ (f.ℓ : ℝ) := by
    have h1 : L_real ≤ (⌈L_real⌉₊ : ℝ) := Nat.le_ceil L_real
    have h2 : (⌈L_real⌉₊ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast le_max_right L₀_shift ⌈L_real⌉₊
    have h3 : (L₀ : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  set X : ℕ := ⌊(f.ℓ : ℝ) ^ (3 : ℕ)⌋₊
  have hX_eq : X = f.ℓ ^ (3 : ℕ) := by
    dsimp only [X]
    rw [← Nat.cast_pow, Nat.floor_natCast]
  have hX_cast : (X : ℝ) = (f.ℓ : ℝ) ^ (3 : ℕ) := by
    rw [hX_eq, Nat.cast_pow]
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hℓ_pos : (0 : ℝ) < (f.ℓ : ℝ) := by linarith
  have hX_lo : (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (X : ℝ) := by
    rw [hX_cast, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hX_hi : (X : ℝ) ≤ (f.ℓ : ℝ) ^ (3 : ℕ) := le_of_eq hX_cast
  have sc := get_sieve_scales (by norm_num : (40 : ℝ) ≤ 40) hℓ_exp hX_lo hX_hi
  let g : ℕ → ℝ := fun n => f.heckeEig n ^ (2 : ℕ)
  have hg_nn : ∀ n, 0 ≤ g n := fun n => sq_nonneg _
  have hg_one : g 1 = 1 := by simp [g, f.heckeEig_one]
  have hg_mul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n hmn
    dsimp only [g]
    rw [f.heckeEig_mul hmn, mul_pow]
  have heuler := MaassSieveEngine.multiplicative_sum_le_euler_prod g hg_nn hg_one hg_mul X
  have hprod_le :
      (∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          ∑ a ∈ Finset.range (X + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ)) ≤
        Real.exp (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) + 64 / (p : ℝ) ^ (2 : ℕ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀
      (fun p _ => Finset.sum_nonneg (fun a _ => div_nonneg (hg_nn _) (Nat.cast_nonneg _)))
      (fun p hp => ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hsplit := sum_range_le_zero_one_tail
      (fun a => g (p ^ a) / ((p ^ a : ℕ) : ℝ))
      (fun a => div_nonneg (hg_nn _) (Nat.cast_nonneg _)) X
    have h0 : g (p ^ 0) / ((p ^ 0 : ℕ) : ℝ) = 1 := by simp [g, f.heckeEig_one]
    have h1 : g (p ^ 1) / ((p ^ 1 : ℕ) : ℝ) = f.heckeEig p ^ (2 : ℕ) / (p : ℝ) := by simp [g]
    have htail := hecke_prime_pow_tail_sq_le inp f hp_prime X
    have hle1 :
        (∑ a ∈ Finset.range (X + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ)) ≤
          1 + (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) + 64 / (p : ℝ) ^ (2 : ℕ)) := by
      dsimp only [g] at hsplit h0 h1
      linarith
    have hexp := Real.add_one_le_exp
      (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) + 64 / (p : ℝ) ^ (2 : ℕ))
    linarith
  have hexp_split :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) + 64 / (p : ℝ) ^ (2 : ℕ))) =
        (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        64 * (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
    rw [← Icc_one_eq_Ioc_zero X, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  have hS1 :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) +
          C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) := by
    have hv_lo : sieveZ X ≤ (f.ℓ : ℝ) ^ (3 : ℕ) := by
      rw [← hX_cast]
      exact sc.hz_le_N
    have hv_hi : (f.ℓ : ℝ) ^ (3 : ℕ) ≤ 3 * (X : ℝ) := by
      rw [hX_cast]
      have : (0 : ℝ) ≤ (f.ℓ : ℝ) ^ (3 : ℕ) := by positivity
      linarith
    exact h_shift f X ((f.ℓ : ℝ) ^ (3 : ℕ)) hℓ_shift hX_lo hX_hi hv_lo hv_hi
  have hlogℓ_pos : 0 < Real.log (f.ℓ : ℝ) := by
    have := Real.exp_pos (Real.exp (40 : ℝ))
    linarith [sc.hlog_ℓ]
  have hS2 :
      (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log 3 + Real.log (Real.log (f.ℓ : ℝ)) + C_M := by
    have hv2 : (2 : ℝ) ≤ (f.ℓ : ℝ) ^ (3 : ℕ) := by
      calc (2 : ℝ) ≤ (6 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (f.ℓ : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hℓ6 3
    have hm := le_trans (hC_M_raw ((f.ℓ : ℝ) ^ (3 : ℕ)) hv2) (le_max_right 1 C_M_raw)
    have hle := (abs_le.mp hm).2
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hlogℓ_pos)] at hle
    linarith
  have hS3 :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) ≤ 3 := by
    refine le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      (sum_inv_sq_le_three X)
  have hJJ_100 : 100 ≤ Real.log (Real.log (f.ℓ : ℝ)) := by
    have := Real.add_one_le_exp (40 : ℝ)
    have hexp40 : (100 : ℝ) ≤ Real.exp 40 := by
      calc (100 : ℝ) ≤ (40 / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) := by norm_num
        _ ≤ Real.exp 40 := pow_div_le_exp (by norm_num) 4 (by omega)
    linarith [sc.hJJ_ge]
  have hlogℓ_100 : 100 ≤ Real.log (f.ℓ : ℝ) := by
    have := Real.add_one_le_exp (40 : ℝ)
    have := Real.add_one_le_exp (Real.exp (40 : ℝ))
    linarith [sc.hlog_ℓ, hJJ_100]
  have htriple := triple_log_two_le_two_triple_log hlogℓ_100 hJJ_100
  have hexp_bound :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) + 64 / (p : ℝ) ^ (2 : ℕ))) ≤
        (Real.log 3 + C_M + 192) + Real.log (inp.L_ad_holo f) +
          Real.log (Real.log (f.ℓ : ℝ)) +
          C' * Real.log (Real.log (Real.log (f.ℓ : ℝ)) + 3) := by
    rw [hexp_split]
    dsimp only [C']
    nlinarith
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hU_pos : 0 < Real.log (Real.log (f.ℓ : ℝ)) + 3 := by linarith
  calc (∑ n ∈ Finset.Icc 1 X, g n / (n : ℝ))
      ≤ Real.exp ((Real.log 3 + C_M + 192) + Real.log (inp.L_ad_holo f) +
          Real.log (Real.log (f.ℓ : ℝ)) +
          C' * Real.log (Real.log (Real.log (f.ℓ : ℝ)) + 3)) :=
        le_trans heuler (le_trans hprod_le (Real.exp_le_exp.mpr hexp_bound))
    _ = Real.exp (Real.log 3 + C_M + 192) * Real.exp (Real.log (inp.L_ad_holo f)) *
          Real.exp (Real.log (Real.log (f.ℓ : ℝ))) *
          Real.exp (Real.log (Real.log (Real.log (f.ℓ : ℝ)) + 3) * C') := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, mul_comm C']
    _ = C * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) *
          (Real.log (Real.log (f.ℓ : ℝ)) + 3) ^ C' := by
        rw [Real.exp_log hL_pos, Real.exp_log hlogℓ_pos, ← Real.rpow_def_of_pos hU_pos]

/-! ### 4. Smooth/Rough Factorization & 2-Variable Smooth-Pair Sieve Helpers -/

private lemma largestSmoothDivisor_eq_filter (z : ℝ) (m : ℕ) :
    largestSmoothDivisor z m =
      ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (m.factorization p) := by
  unfold largestSmoothDivisor
  convert rfl

private lemma smoothPairCount_eq_card (N : ℕ) (h : ℤ) (z : ℝ) (a c : ℕ) :
    smoothPairCount N h z a c =
      ((Finset.Ioc N (2 * N)).filter (fun n : ℕ =>
        0 < (n : ℤ) + h ∧ largestSmoothDivisor z n = a ∧
          largestSmoothDivisor z ((n : ℤ) + h).toNat = c)).card := by
  unfold smoothPairCount
  convert rfl

private lemma largestSmoothDivisor_zero (z : ℝ) : largestSmoothDivisor z 0 = 1 := by
  rw [largestSmoothDivisor_eq_filter, Nat.primeFactors_zero, Finset.filter_empty, Finset.prod_empty]

private lemma largestSmoothDivisor_one (z : ℝ) : largestSmoothDivisor z 1 = 1 := by
  rw [largestSmoothDivisor_eq_filter, Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty]

private lemma largestSmoothDivisor_pos (z : ℝ) (m : ℕ) : 0 < largestSmoothDivisor z m := by
  rw [largestSmoothDivisor_eq_filter]
  exact Finset.prod_pos (fun p hp =>
    Nat.pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1))

private lemma largestSmoothDivisor_mul_of_coprime (z : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    largestSmoothDivisor z (m * n) = largestSmoothDivisor z m * largestSmoothDivisor z n := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hmn
    subst hn1
    simp [largestSmoothDivisor_zero, largestSmoothDivisor_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hmn
    subst hm1
    simp [largestSmoothDivisor_zero, largestSmoothDivisor_one]
  simp only [largestSmoothDivisor_eq_filter]
  rw [hmn.primeFactors_mul, Finset.filter_union]
  have hdisj : Disjoint
      (m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z))
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)) :=
    hmn.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hpm
    have hfn : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul_apply_of_coprime hmn, hfn, add_zero]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpn : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hpn
    have hfm : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul_apply_of_coprime hmn, hfm, zero_add]

private lemma largestSmoothDivisor_prime_pow (z : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    largestSmoothDivisor z (p ^ a) = if (p : ℝ) ≤ z then p ^ a else 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [largestSmoothDivisor_one]
  · rw [largestSmoothDivisor_eq_filter, Nat.primeFactors_prime_pow ha hp, Finset.filter_singleton]
    split_ifs with hpz
    · simp [hp.factorization_self]
    · simp

private lemma prime_dvd_prod_exists {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (g : ι → ℕ) (s : Finset ι) :
    q ∣ ∏ i ∈ s, g i → ∃ i ∈ s, q ∣ g i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro hdvd
    exact absurd hdvd hq.not_dvd_one
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s', hqa⟩
    · rcases ih hqs with ⟨i, hi, hqi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private lemma isSmooth_largestSmoothDivisor (z : ℝ) (m : ℕ) :
    IsSmooth z (largestSmoothDivisor z m) := by
  refine ⟨largestSmoothDivisor_pos z m, ?_⟩
  intro q hq_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ largestSmoothDivisor z m := Nat.dvd_of_mem_primeFactors hq_mem
  rw [largestSmoothDivisor_eq_filter] at hq_dvd
  rcases prime_dvd_prod_exists hq_prime (fun p => p ^ (m.factorization p)) _ hq_dvd with
    ⟨p, hp_mem, hqp⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1
  have hqp_eq : q = p := Nat.prime_eq_prime_of_dvd_pow hq_prime hp_prime hqp
  subst hqp_eq
  exact (Finset.mem_filter.mp hp_mem).2

private noncomputable def roughPart (z : ℝ) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ z)), p ^ (m.factorization p)

private lemma mul_roughPart_eq_self (z : ℝ) {m : ℕ} (hm : m ≠ 0) :
    largestSmoothDivisor z m * roughPart z m = m := by
  rw [largestSmoothDivisor_eq_filter, roughPart,
    Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ => (p : ℝ) ≤ z)
      (fun p => p ^ (m.factorization p)),
    ← Nat.prod_primeFactors_pow_factorization hm]

private lemma coprime_largestSmoothDivisor_roughPart (z : ℝ) (m : ℕ) :
    Nat.Coprime (largestSmoothDivisor z m) (roughPart z m) := by
  rw [largestSmoothDivisor_eq_filter, roughPart]
  refine Nat.coprime_prod_left_iff.mpr (fun p hp => Nat.coprime_prod_right_iff.mpr (fun q hq => ?_))
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hpz : (p : ℝ) ≤ z := (Finset.mem_filter.mp hp).2
  have hqz : ¬ ((q : ℝ) ≤ z) := (Finset.mem_filter.mp hq).2
  have hne : p ≠ q := fun heq => hqz (heq ▸ hpz)
  exact Nat.coprime_pow_primes _ _ hp_prime hq_prime hne

private lemma heckeEig_prod_prime_pow (f : HoloHeckeCuspForm) (e : ℕ → ℕ) (S : Finset ℕ) :
    (∀ p ∈ S, p.Prime) →
      f.heckeEig (∏ p ∈ S, p ^ (e p)) = ∏ p ∈ S, f.heckeEig (p ^ (e p)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [f.heckeEig_one]
  | @insert q S' hq ih =>
    intro hprimes
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hq_prime : q.Prime := hprimes q (Finset.mem_insert_self q S')
    have hS'_primes : ∀ p ∈ S', p.Prime :=
      fun p hp => hprimes p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (q ^ (e q)) (∏ p ∈ S', p ^ (e p)) :=
      Nat.coprime_prod_right_iff.mpr (fun p hp =>
        Nat.coprime_pow_primes (e q) (e p) hq_prime (hS'_primes p hp)
          (fun heq => hq (heq ▸ hp)))
    rw [f.heckeEig_mul hcop, ih hS'_primes]

private lemma heckeEig_roughPart_abs_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {z : ℝ} (hz : 1 < z) {m : ℕ} (hm : m ≠ 0) :
    |f.heckeEig (roughPart z m)| ≤
      Real.exp ((Real.log (m : ℝ) / Real.log z) * Real.log 2) := by
  set S_r : Finset ℕ := m.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ z))
  have hprimes : ∀ p ∈ S_r, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hfac : f.heckeEig (roughPart z m) = ∏ p ∈ S_r, f.heckeEig (p ^ (m.factorization p)) :=
    heckeEig_prod_prime_pow f (fun p => m.factorization p) S_r hprimes
  rw [hfac, Finset.abs_prod]
  have hprod_le :
      (∏ p ∈ S_r, |f.heckeEig (p ^ (m.factorization p))|) ≤
        (2 : ℝ) ^ (∑ p ∈ S_r, m.factorization p) := by
    rw [← Finset.prod_pow_eq_pow_sum S_r (fun p => m.factorization p) (2 : ℝ)]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p hp => ?_)
    exact le_trans (inp.deligne_bound f p (m.factorization p) (hprimes p hp))
      (add_one_le_two_pow (m.factorization p))
  have hz_pos : 0 < z := by linarith
  have hz_pow_le : z ^ (∑ p ∈ S_r, m.factorization p) ≤ (m : ℝ) := by
    calc z ^ (∑ p ∈ S_r, m.factorization p)
        = ∏ p ∈ S_r, z ^ (m.factorization p) :=
          (Finset.prod_pow_eq_pow_sum S_r (fun p => m.factorization p) z).symm
      _ ≤ ∏ p ∈ S_r, (p : ℝ) ^ (m.factorization p) := by
          refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (le_of_lt hz_pos) _) (fun p hp => ?_)
          have hnot : ¬ ((p : ℝ) ≤ z) := (Finset.mem_filter.mp hp).2
          exact pow_le_pow_left₀ (le_of_lt hz_pos) (le_of_lt (lt_of_not_ge hnot)) _
      _ = (roughPart z m : ℝ) := by
          dsimp only [roughPart, S_r]
          push_cast
          rfl
      _ ≤ (m : ℝ) := by
          have hle_nat : roughPart z m ≤ m := by
            conv_rhs => rw [← mul_roughPart_eq_self z hm]
            exact Nat.le_mul_of_pos_left _ (largestSmoothDivisor_pos z m)
          exact_mod_cast hle_nat
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  have hsum_le : ((∑ p ∈ S_r, m.factorization p : ℕ) : ℝ) ≤ Real.log (m : ℝ) / Real.log z := by
    rw [le_div_iff₀ hlogz_pos]
    have hlog := Real.log_le_log (pow_pos hz_pos _) hz_pow_le
    rwa [Real.log_pow] at hlog
  refine le_trans hprod_le ?_
  rw [← Real.rpow_natCast (2 : ℝ) _, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_comm (Real.log 2)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hsum_le (Real.log_nonneg (by norm_num)))

private lemma sum_primeFactors_inv_le {M : ℕ} (hM : 2 ≤ M) {C_M : ℝ}
    (hCM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)| ≤ C_M) :
    (∑ p ∈ M.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (Real.log (M : ℝ) + 2)) + C_M + 2 := by
  have hM0 : M ≠ 0 := by omega
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  set Y : ℝ := Real.log (M : ℝ) + 2
  have hY2 : 2 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hcard_le : (M.primeFactors.card : ℝ) ≤ 2 * Real.log (M : ℝ) := by
    have hpow_le : (2 : ℝ) ^ M.primeFactors.card ≤ (M : ℝ) := by
      calc (2 : ℝ) ^ M.primeFactors.card
          = ∏ _p ∈ M.primeFactors, (2 : ℝ) := (Finset.prod_const (2 : ℝ)).symm
        _ ≤ ∏ p ∈ M.primeFactors, (p : ℝ) ^ (M.factorization p) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
            have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
            have hfac_pos : 1 ≤ M.factorization p :=
              hp_prime.factorization_pos_of_dvd hM0 hp_dvd
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
            calc (2 : ℝ) ≤ (p : ℝ) ^ (1 : ℕ) := by simpa using hp2
              _ ≤ (p : ℝ) ^ (M.factorization p) :=
                  pow_le_pow_right₀ (by linarith) hfac_pos
        _ = ((∏ p ∈ M.primeFactors, p ^ (M.factorization p) : ℕ) : ℝ) := by
            push_cast
            rfl
        _ = (M : ℝ) := by rw [← Nat.prod_primeFactors_pow_factorization hM0]
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow_le
    rw [Real.log_pow] at hlog
    have h2 := log_two_ge_half
    have hnn : (0 : ℝ) ≤ (M.primeFactors.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not M.primeFactors (fun p : ℕ => (p : ℝ) ≤ Y)]
  have hsmall :
      (∑ p ∈ M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y), (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log Y) + C_M := by
    have hsub :
        M.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y) ⊆
          (Finset.Ioc 0 ⌊Y⌋₊).filter Nat.Prime := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hp_prime := Nat.prime_of_mem_primeFactors hp1
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp_prime.pos, Nat.le_floor hp2⟩, hp_prime⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun _ _ _ => by positivity)
    have h2 := (abs_le.mp (hCM Y hY2)).2
    linarith
  have hlarge :
      (∑ p ∈ M.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ Y)), (1 : ℝ) / (p : ℝ)) ≤ 2 := by
    calc (∑ p ∈ M.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ Y)), (1 : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ M.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ Y)), (1 : ℝ) / Y := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hnot : ¬ ((p : ℝ) ≤ Y) := (Finset.mem_filter.mp hp).2
          rw [one_div, one_div]
          exact inv_anti₀ hY_pos (le_of_lt (lt_of_not_ge hnot))
      _ = ((M.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ Y))).card : ℝ) * (1 / Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M.primeFactors.card : ℝ) * (1 / Y) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (2 * Y) * (1 / Y) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = 2 := by
          field_simp [ne_of_gt hY_pos]
  linarith

private lemma smooth_eq_prod_Pz {z : ℝ} {a : ℕ} (ha : IsSmooth z a) :
    a = ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, p ^ (a.factorization p) := by
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hsub : a.primeFactors ⊆ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, Nat.le_floor (ha.2 p hp)⟩, hp_prime⟩
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ha0]
  refine Finset.prod_subset hsub (fun p _ hnot => ?_)
  have hf0 : a.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [hf0, pow_zero]

private lemma smooth_hecke_abs_eq_prod_Pz (f : HoloHeckeCuspForm) {z : ℝ} {a : ℕ}
    (ha : IsSmooth z a) :
    |f.heckeEig a| =
      ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, |f.heckeEig (p ^ (a.factorization p))| := by
  conv_lhs => rw [smooth_eq_prod_Pz ha]
  rw [heckeEig_prod_prime_pow f (fun p => a.factorization p) _
      (fun p hp => (Finset.mem_filter.mp hp).2),
    Finset.abs_prod]

private lemma smooth_lcm_cast_eq_prod_Pz {z : ℝ} {a c : ℕ}
    (ha : IsSmooth z a) (hc : IsSmooth z c) :
    (Nat.lcm a c : ℝ) =
      ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
        (p : ℝ) ^ (max (a.factorization p) (c.factorization p)) := by
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hc0 : c ≠ 0 := ne_of_gt hc.1
  have hlcm0 : Nat.lcm a c ≠ 0 := Nat.lcm_ne_zero ha0 hc0
  have hlcm_smooth : IsSmooth z (Nat.lcm a c) := by
    refine ⟨Nat.pos_of_ne_zero hlcm0, fun p hp => ?_⟩
    have hf_ne : (Nat.lcm a c).factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    rw [Nat.factorization_lcm ha0 hc0, Finsupp.sup_apply] at hf_ne
    change max (a.factorization p) (c.factorization p) ≠ 0 at hf_ne
    by_cases hfa : a.factorization p = 0
    · have hfc : c.factorization p ≠ 0 := by omega
      have hpc : p ∈ c.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hfc
      exact hc.2 p hpc
    · have hpa : p ∈ a.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hfa
      exact ha.2 p hpa
  have heq_nat := smooth_eq_prod_Pz hlcm_smooth
  have hcongr :
      (∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, p ^ ((Nat.lcm a c).factorization p)) =
        ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
          p ^ (max (a.factorization p) (c.factorization p)) := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [Nat.factorization_lcm ha0 hc0, Finsupp.sup_apply]
  rw [hcongr] at heq_nat
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) heq_nat
  simpa only [Nat.cast_prod, Nat.cast_pow] using hcast

private lemma sieve_prod_split (z : ℝ) (a c : ℕ) (h : ℤ) :
    (∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ 2 * (a : ℤ) * (c : ℤ) * h)),
        (1 - 2 / (p : ℝ))) =
      (∏ p ∈ ((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ 2 * h)),
        (1 - 2 / (p : ℝ))) *
      (∏ p ∈ (((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ 2 * h))).filter
        (fun p : ℕ => p ∣ a * c),
        (1 - 2 / (p : ℝ))⁻¹) := by
  set P_z := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  set P_good := P_z.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ 2 * h))
  have hset_eq :
      (Finset.Icc 2 ⌊z⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ 2 * (a : ℤ) * (c : ℤ) * h)) =
      P_good.filter (fun p : ℕ => ¬ (p ∣ a * c)) := by
    ext p
    simp only [P_good, P_z, Finset.mem_filter]
    constructor
    · rintro ⟨hp_Icc, hp_prime, hnd⟩
      refine ⟨⟨⟨hp_Icc, hp_prime⟩, ?_⟩, ?_⟩
      · intro hd2h
        apply hnd
        have : 2 * (a : ℤ) * (c : ℤ) * h = (2 * h) * ((a * c : ℕ) : ℤ) := by
          push_cast
          ring
        rw [this]
        exact dvd_mul_of_dvd_left hd2h _
      · intro hdac
        apply hnd
        have : 2 * (a : ℤ) * (c : ℤ) * h = (2 * h) * ((a * c : ℕ) : ℤ) := by
          push_cast
          ring
        rw [this]
        exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdac) _
    · rintro ⟨⟨⟨hp_Icc, hp_prime⟩, hnd2h⟩, hndac⟩
      refine ⟨hp_Icc, hp_prime, ?_⟩
      intro hd
      have : 2 * (a : ℤ) * (c : ℤ) * h = (2 * h) * ((a * c : ℕ) : ℤ) := by
        push_cast
        ring
      rw [this] at hd
      rcases Int.Prime.dvd_mul' hp_prime hd with hd1 | hd2
      · exact hnd2h hd1
      · exact hndac (Int.natCast_dvd_natCast.mp hd2)
  rw [hset_eq]
  have hpart := Finset.prod_filter_not_mul_prod_filter P_good (fun p => p ∣ a * c)
    (fun p => 1 - 2 / (p : ℝ))
  have hprod_ne :
      (∏ p ∈ P_good.filter (fun p => p ∣ a * c), (1 - 2 / (p : ℝ))) ≠ 0 := by
    refine ne_of_gt (Finset.prod_pos (fun p hp => ?_))
    have hp_good := (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_good).1).2
    have hnd2h : ¬ ((p : ℤ) ∣ 2 * h) := (Finset.mem_filter.mp hp_good).2
    have hp_ne2 : p ≠ 2 := by
      intro heq
      subst heq
      exact hnd2h (dvd_mul_right (2 : ℤ) h)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hdiv : 2 / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]
      linarith
    linarith
  rw [Finset.prod_inv_distrib]
  calc (∏ p ∈ P_good.filter (fun p => ¬ (p ∣ a * c)), (1 - 2 / (p : ℝ)))
      = ((∏ p ∈ P_good.filter (fun p => ¬ (p ∣ a * c)), (1 - 2 / (p : ℝ))) *
          (∏ p ∈ P_good.filter (fun p => p ∣ a * c), (1 - 2 / (p : ℝ)))) *
          (∏ p ∈ P_good.filter (fun p => p ∣ a * c), (1 - 2 / (p : ℝ)))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
    _ = (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
          (∏ p ∈ P_good.filter (fun p => p ∣ a * c), (1 - 2 / (p : ℝ)))⁻¹ := by
        rw [hpart]

private noncomputable def localPairWeight (f : HoloHeckeCuspForm) (h : ℤ)
    (p : ℕ) (ij : ℕ × ℕ) : ℝ :=
  if (p : ℤ) ∣ 2 * h then
    |f.heckeEig (p ^ ij.1)| * |f.heckeEig (p ^ ij.2)| / ((p : ℝ) ^ (max ij.1 ij.2))
  else if ij.1 = 0 ∧ ij.2 = 0 then
    1
  else if ij.1 = 0 ∨ ij.2 = 0 then
    (|f.heckeEig (p ^ ij.1)| * |f.heckeEig (p ^ ij.2)| / ((p : ℝ) ^ (max ij.1 ij.2))) *
      (1 - 2 / (p : ℝ))⁻¹
  else
    0

private lemma localPairWeight_nonneg (f : HoloHeckeCuspForm) (h : ℤ)
    {p : ℕ} (hp : p.Prime) (ij : ℕ × ℕ) :
    0 ≤ localPairWeight f h p ij := by
  unfold localPairWeight
  split_ifs with hd2h h00 h0
  · positivity
  · norm_num
  · have hp_ne2 : p ≠ 2 := by
      intro heq
      subst heq
      exact hd2h (dvd_mul_right (2 : ℤ) h)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by
        have := hp.two_le
        omega
      exact_mod_cast this
    have hpos : 0 < 1 - 2 / (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      linarith
    positivity
  · norm_num

private lemma pair_weight_eq_prod_local (f : HoloHeckeCuspForm) (z : ℝ) (h : ℤ)
    {a c : ℕ} (ha : IsSmooth z a) (hc : IsSmooth z c)
    (hgcd : (Nat.gcd a c : ℤ) ∣ h) :
    ((|f.heckeEig a| * |f.heckeEig c|) / (Nat.lcm a c : ℝ)) *
      (∏ p ∈ (((Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ 2 * h))).filter
        (fun p : ℕ => p ∣ a * c),
        (1 - 2 / (p : ℝ))⁻¹) =
      ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime,
        localPairWeight f h p (a.factorization p, c.factorization p) := by
  set P_z := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  set P_good := P_z.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ 2 * h))
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hc0 : c ≠ 0 := ne_of_gt hc.1
  have h1 :
      (|f.heckeEig a| * |f.heckeEig c|) / (Nat.lcm a c : ℝ) =
        ∏ p ∈ P_z,
          (|f.heckeEig (p ^ (a.factorization p))| * |f.heckeEig (p ^ (c.factorization p))|) /
            ((p : ℝ) ^ (max (a.factorization p) (c.factorization p))) := by
    rw [smooth_hecke_abs_eq_prod_Pz f ha, smooth_hecke_abs_eq_prod_Pz f hc,
      smooth_lcm_cast_eq_prod_Pz ha hc, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  have h2 :
      (∏ p ∈ P_good.filter (fun p => p ∣ a * c), (1 - 2 / (p : ℝ))⁻¹) =
        ∏ p ∈ P_z, if ¬ ((p : ℤ) ∣ 2 * h) ∧ p ∣ a * c then (1 - 2 / (p : ℝ))⁻¹ else 1 := by
    have hsub : P_good.filter (fun p => p ∣ a * c) ⊆ P_z :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc (∏ p ∈ P_good.filter (fun p => p ∣ a * c), (1 - 2 / (p : ℝ))⁻¹)
        = ∏ p ∈ P_good.filter (fun p => p ∣ a * c),
            if ¬ ((p : ℤ) ∣ 2 * h) ∧ p ∣ a * c then (1 - 2 / (p : ℝ))⁻¹ else 1 := by
          refine Finset.prod_congr rfl (fun p hp => ?_)
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          simp [hp2.2, hp1.2]
      _ = ∏ p ∈ P_z, if ¬ ((p : ℤ) ∣ 2 * h) ∧ p ∣ a * c then (1 - 2 / (p : ℝ))⁻¹ else 1 := by
          refine Finset.prod_subset hsub (fun p hp_z hnot => ?_)
          have hfalse : ¬ (¬ ((p : ℤ) ∣ 2 * h) ∧ p ∣ a * c) :=
            fun hcond => hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_z, hcond.1⟩, hcond.2⟩)
          simp only [hfalse, ↓reduceIte]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp_z => ?_)
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_z).2
  have hdvd_iff : p ∣ a * c ↔ ¬ (a.factorization p = 0 ∧ c.factorization p = 0) := by
    rw [hp_prime.dvd_mul]
    have hda : p ∣ a ↔ a.factorization p ≠ 0 :=
      ⟨fun hd => ne_of_gt (hp_prime.factorization_pos_of_dvd ha0 hd),
       fun hne => Nat.dvd_of_mem_primeFactors
        (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])⟩
    have hdc : p ∣ c ↔ c.factorization p ≠ 0 :=
      ⟨fun hd => ne_of_gt (hp_prime.factorization_pos_of_dvd hc0 hd),
       fun hne => Nat.dvd_of_mem_primeFactors
        (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])⟩
    rw [hda, hdc]
    tauto
  unfold localPairWeight
  dsimp only
  by_cases hd2h : (p : ℤ) ∣ 2 * h
  · simp [hd2h]
  · have hor : a.factorization p = 0 ∨ c.factorization p = 0 := by
      by_contra hboth
      push Not at hboth
      have hda : p ∣ a := Nat.dvd_of_mem_primeFactors
        (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hboth.1)
      have hdc : p ∣ c := Nat.dvd_of_mem_primeFactors
        (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hboth.2)
      have hdgcd : (p : ℤ) ∣ (Nat.gcd a c : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hda hdc)
      exact hd2h (dvd_mul_of_dvd_right (dvd_trans hdgcd hgcd) _)
    by_cases h00 : a.factorization p = 0 ∧ c.factorization p = 0
    · have hndac : ¬ (p ∣ a * c) := by
        rw [hdvd_iff]
        exact not_not.mpr h00
      simp [hd2h, h00, hndac, f.heckeEig_one]
    · have hdac : p ∣ a * c := hdvd_iff.mpr h00
      simp [hd2h, h00, hdac, hor]

private lemma localPairWeight_good_sum_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (h : ℤ) {p : ℕ} (hp : p.Prime)
    (hnd2h : ¬ ((p : ℤ) ∣ 2 * h)) (M : ℕ) :
    (1 - 2 / (p : ℝ)) *
      (∑ x ∈ Finset.range (M + 2) ×ˢ Finset.range (M + 2),
        localPairWeight f h p x) ≤
      Real.exp (2 * (|f.heckeEig p| - 1) / (p : ℝ) + 128 / (p : ℝ) ^ (2 : ℕ)) := by
  have hp_ne2 : p ≠ 2 := by
    intro heq
    subst heq
    exact hnd2h (dvd_mul_right (2 : ℤ) h)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have : 3 ≤ p := by
      have := hp.two_le
      omega
    exact_mod_cast this
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1_sub_ne : (1 - 2 / (p : ℝ)) ≠ 0 := by
    have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    linarith
  have hsum_eq :
      (∑ x ∈ Finset.range (M + 2) ×ˢ Finset.range (M + 2), localPairWeight f h p x) =
        1 + 2 * (1 - 2 / (p : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (M + 1),
            |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by
    rw [Finset.sum_product]
    rw [Finset.sum_range_succ' _ (M + 1)]
    have hrow0 :
        (∑ j ∈ Finset.range (M + 2), localPairWeight f h p (0, j)) =
          1 + (1 - 2 / (p : ℝ))⁻¹ *
            (∑ k ∈ Finset.range (M + 1),
              |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by
      rw [Finset.sum_range_succ' _ (M + 1)]
      have hw00 : localPairWeight f h p (0, 0) = 1 := by
        unfold localPairWeight
        simp [hnd2h]
      have hrest :
          (∑ k ∈ Finset.range (M + 1), localPairWeight f h p (0, k + 1)) =
            (1 - 2 / (p : ℝ))⁻¹ *
              (∑ k ∈ Finset.range (M + 1),
                |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold localPairWeight
        simp only [hnd2h, ↓reduceIte]
        simp [f.heckeEig_one]
        ring
      rw [hw00, hrest]
      ring
    have hrows_succ :
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 2),
            localPairWeight f h p (i + 1, j)) =
          (1 - 2 / (p : ℝ))⁻¹ *
            (∑ k ∈ Finset.range (M + 1),
              |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_range_succ' _ (M + 1)]
      have hzero :
          (∑ j ∈ Finset.range (M + 1), localPairWeight f h p (i + 1, j + 1)) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        unfold localPairWeight
        simp [hnd2h]
      have hw_i0 :
          localPairWeight f h p (i + 1, 0) =
            (1 - 2 / (p : ℝ))⁻¹ * (|f.heckeEig (p ^ (i + 1))| / ((p : ℝ) ^ (i + 1))) := by
        unfold localPairWeight
        simp only [hnd2h, ↓reduceIte]
        simp [f.heckeEig_one]
        ring
      rw [hzero, zero_add, hw_i0]
    rw [hrow0, hrows_succ]
    ring
  rw [hsum_eq]
  have hmul :
      (1 - 2 / (p : ℝ)) *
        (1 + 2 * (1 - 2 / (p : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (M + 1),
            |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1)))) =
        (1 - 2 / (p : ℝ)) +
          2 * (∑ k ∈ Finset.range (M + 1),
            |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by
    calc (1 - 2 / (p : ℝ)) *
          (1 + 2 * (1 - 2 / (p : ℝ))⁻¹ *
            (∑ k ∈ Finset.range (M + 1),
              |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))))
        = (1 - 2 / (p : ℝ)) +
            2 * ((1 - 2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) *
              (∑ k ∈ Finset.range (M + 1),
                |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by ring
      _ = (1 - 2 / (p : ℝ)) +
            2 * (∑ k ∈ Finset.range (M + 1),
              |f.heckeEig (p ^ (k + 1))| / ((p : ℝ) ^ (k + 1))) := by
          rw [mul_inv_cancel₀ h1_sub_ne, mul_one]
  rw [hmul, Finset.sum_range_succ' _ M]
  simp only [Nat.zero_add, pow_one]
  have htail :
      (∑ k ∈ Finset.range M, |f.heckeEig (p ^ (k + 1 + 1))| / ((p : ℝ) ^ (k + 1 + 1))) ≤
        64 / (p : ℝ) ^ (2 : ℕ) := by
    have hcast_eq :
        (∑ k ∈ Finset.range M, |f.heckeEig (p ^ (k + 1 + 1))| / ((p : ℝ) ^ (k + 1 + 1))) =
          ∑ k ∈ Finset.range M, |f.heckeEig (p ^ (k + 2))| / ((p ^ (k + 2) : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Nat.cast_pow]
    rw [hcast_eq]
    exact hecke_prime_pow_tail_abs_le inp f hp M
  have hle1 :
      (1 - 2 / (p : ℝ)) +
        2 * ((∑ k ∈ Finset.range M, |f.heckeEig (p ^ (k + 1 + 1))| / ((p : ℝ) ^ (k + 1 + 1))) +
          |f.heckeEig p| / (p : ℝ)) ≤
      1 + (2 * (|f.heckeEig p| - 1) / (p : ℝ) + 128 / (p : ℝ) ^ (2 : ℕ)) := by
    have : (1 - 2 / (p : ℝ)) + 2 * (|f.heckeEig p| / (p : ℝ)) =
        1 + 2 * (|f.heckeEig p| - 1) / (p : ℝ) := by ring
    have h128 : 2 * (64 / (p : ℝ) ^ (2 : ℕ)) = 128 / (p : ℝ) ^ (2 : ℕ) := by ring
    linarith
  have hexp := Real.add_one_le_exp
    (2 * (|f.heckeEig p| - 1) / (p : ℝ) + 128 / (p : ℝ) ^ (2 : ℕ))
  linarith

/-! ### 5. Step 1 (Rankin Moment & Bad Indices) and Step 2 (Good Indices) for Theorem 3 -/

private lemma rankin_moment_bound (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {N : ℕ} {C₁ C_M : ℝ} (hC₁ : 0 < C₁) (hC_M : 1 ≤ C_M)
    (h_shift_3N :
      (∑ p ∈ (Finset.Icc 1 (3 * N)).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) +
          C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3))
    (hCM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)| ≤ C_M)
    {K : ℝ} (hK : 40 ≤ K) (sc : SieveScaleData f.ℓ N K)
    (hK_big : 10000 * (C₁ + C_M + 100000) ≤ K) :
    let z := sieveZ N
    let τ := Real.log (sieveR N) / (2 * Real.log z)
    (∑ k ∈ Finset.Icc 1 (3 * N),
        f.heckeEig k ^ (2 : ℕ) * (largestSmoothDivisor z k : ℝ) ^ τ) ≤
      3 * (N : ℝ) * inp.L_ad_holo f * Real.exp ((3 / 2 : ℝ) * sieveJ N) := by
  intro z τ
  set X : ℕ := 3 * N
  have hJ_ge : 10000 ≤ sieveJ N := by
    have : 10000 ≤ Real.exp 40 := by
      calc (10000 : ℝ) = (40 / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) := by norm_num
        _ ≤ Real.exp 40 := pow_div_le_exp (by norm_num) 4 (by omega)
    exact le_trans this (le_trans (Real.exp_le_exp.mpr hK) sc.hJ_ge)
  have hlogz_ge : 100 ≤ Real.log z := by
    have hsq : (10000 : ℝ) ^ (2 : ℕ) ≤ sieveJ N ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hJ_ge 2
    have := sc.hlogZ_ge
    dsimp only [z]
    linarith
  have hlogz_pos : 0 < Real.log z := by linarith
  have hR_pos : 0 < sieveR N := by linarith [sc.hR_ge]
  have hlogR_pos : 0 < Real.log (sieveR N) := Real.log_pos (by linarith [sc.hR_ge])
  have hτ_nn : 0 ≤ τ := div_nonneg (le_of_lt hlogR_pos) (by positivity)
  have hτ_le : τ ≤ 1 / 4 := by
    dsimp only [τ]
    rw [div_le_iff₀ (by positivity)]
    have hlogR_le : Real.log (sieveR N) ≤ 128 * sieveJ N :=
      le_trans (log_le_self_of_pos hR_pos) sc.hR_le_J
    have hJ_big : (884736 : ℝ) ≤ sieveJ N := by
      have : K ≤ sieveJ N := le_trans (by linarith [Real.add_one_le_exp K]) sc.hJ_ge
      linarith
    have hquad : 128 * sieveJ N ≤ (1 / 4 : ℝ) * (2 * (sieveJ N ^ (2 : ℕ) / 3456)) := by
      nlinarith
    have hz_ge := sc.hlogZ_ge
    dsimp only [z] at hz_ge ⊢
    linarith
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (N : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg N)
      have hlog0 : Real.log (N : ℝ) = 0 := by rw [h0, Real.log_zero]
      have := Real.exp_pos (Real.exp K)
      linarith [sc.hlog_N]
    have : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log hN_pos
    have := Real.add_one_le_exp (Real.log (N : ℝ))
    have : (100 : ℝ) ≤ Real.log (N : ℝ) := by
      have := Real.add_one_le_exp (Real.exp K)
      have := Real.add_one_le_exp K
      linarith [sc.hlog_N]
    linarith
  let g : ℕ → ℝ := fun k => f.heckeEig k ^ (2 : ℕ) * (largestSmoothDivisor z k : ℝ) ^ τ
  have hg_nn : ∀ k, 0 ≤ g k :=
    fun k => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hg_one : g 1 = 1 := by
    dsimp only [g]
    rw [f.heckeEig_one, largestSmoothDivisor_one, Nat.cast_one, Real.one_rpow]
    norm_num
  have hg_mul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n hmn
    dsimp only [g]
    rw [f.heckeEig_mul hmn, largestSmoothDivisor_mul_of_coprime z hmn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_pow]
    ring
  have hM_le_dir :
      (∑ k ∈ Finset.Icc 1 X, g k) ≤ (X : ℝ) * ∑ k ∈ Finset.Icc 1 X, g k / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    calc g k = (k : ℝ) * (g k / (k : ℝ)) := by field_simp [ne_of_gt hk_pos]
      _ ≤ (X : ℝ) * (g k / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hkX (div_nonneg (hg_nn k) (le_of_lt hk_pos))
  have heuler := MaassSieveEngine.multiplicative_sum_le_euler_prod g hg_nn hg_one hg_mul X
  have hprod_le :
      (∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          ∑ a ∈ Finset.range (X + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ)) ≤
        Real.exp (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
            (if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) +
            200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg (fun a _ => div_nonneg (hg_nn _) (Nat.cast_nonneg _)))
      (fun p hp => ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hsplit := sum_range_le_zero_one_tail
      (fun a => g (p ^ a) / ((p ^ a : ℕ) : ℝ))
      (fun a => div_nonneg (hg_nn _) (Nat.cast_nonneg _)) X
    have h0 : g (p ^ 0) / ((p ^ 0 : ℕ) : ℝ) = 1 := by
      dsimp only [g]
      simp [f.heckeEig_one, largestSmoothDivisor_one]
    have ha1 :
        g (p ^ 1) / ((p ^ 1 : ℕ) : ℝ) ≤
          f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
            (if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) := by
      dsimp only [g]
      rw [largestSmoothDivisor_prime_pow z hp_prime 1, pow_one]
      split_ifs with hpz
      · have hsq4 := hecke_prime_sq_le_four inp f hp_prime
        have hrpow1 : 1 ≤ (p : ℝ) ^ τ := by
          calc (1 : ℝ) = (p : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
            _ ≤ (p : ℝ) ^ τ := Real.rpow_le_rpow_of_exponent_le hp1 hτ_nn
        have hdecomp :
            f.heckeEig p ^ (2 : ℕ) * (p : ℝ) ^ τ / (p : ℝ) =
              f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
                (f.heckeEig p ^ (2 : ℕ) * ((p : ℝ) ^ τ - 1)) / (p : ℝ) := by ring
        rw [hdecomp]
        have hmul4 :
            f.heckeEig p ^ (2 : ℕ) * ((p : ℝ) ^ τ - 1) ≤ 4 * ((p : ℝ) ^ τ - 1) :=
          mul_le_mul_of_nonneg_right hsq4 (by linarith)
        linarith [div_le_div_of_nonneg_right hmul4 (Nat.cast_nonneg p)]
      · simp
    have htail :
        (∑ k ∈ Finset.range X, g (p ^ (k + 2)) / ((p ^ (k + 2) : ℕ) : ℝ)) ≤
          200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      refine le_trans (Finset.sum_le_sum (fun k _ => ?_))
        (hecke_prime_pow_tail_rpow_le inp f hp_prime hτ_nn hτ_le X)
      dsimp only [g]
      rw [largestSmoothDivisor_prime_pow z hp_prime (k + 2)]
      split_ifs with hpz
      · exact le_rfl
      · have h1_le : (1 : ℝ) ^ τ ≤ ((p ^ (k + 2) : ℕ) : ℝ) ^ τ :=
          Real.rpow_le_rpow (by norm_num)
            (by exact_mod_cast Nat.one_le_pow (k + 2) p hp_prime.pos) hτ_nn
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simpa using h1_le) (sq_nonneg _))
          (Nat.cast_nonneg _)
    have hle1 :
        (∑ a ∈ Finset.range (X + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ)) ≤
          1 + (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
            (if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) +
            200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
      linarith
    have hexp := Real.add_one_le_exp
      (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
        (if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) +
        200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
    linarith
  have htau_sum :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) ≤
        4 * sieveR N := by
    rw [← Finset.sum_filter (fun p : ℕ => (p : ℝ) ≤ z)]
    have hsub :
        ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ z) ⊆
          (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hpz := (Finset.mem_filter.mp hp).2
      have hp_prime := (Finset.mem_filter.mp hp1).2
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp_prime.pos, Nat.le_floor hpz⟩, hp_prime⟩
    have hexp_M : Real.exp (τ * Real.log z) = Real.sqrt (sieveR N) := by
      have hmul_eq : τ * Real.log z = Real.log (Real.sqrt (sieveR N)) := by
        dsimp only [τ]
        have hsq : (Real.sqrt (sieveR N)) ^ (2 : ℕ) = sieveR N :=
          Real.sq_sqrt (le_of_lt hR_pos)
        have hlogR : Real.log (sieveR N) = 2 * Real.log (Real.sqrt (sieveR N)) := by
          calc Real.log (sieveR N) = Real.log ((Real.sqrt (sieveR N)) ^ (2 : ℕ)) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt (sieveR N)) := by rw [Real.log_pow]; ring
        rw [hlogR]
        field_simp [ne_of_gt hlogz_pos]
      rw [hmul_eq, Real.exp_log (Real.sqrt_pos.mpr hR_pos)]
    have hterm_le :
        (∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ z),
            4 * ((p : ℝ) ^ τ - 1) / (p : ℝ)) ≤
          (4 * τ * Real.sqrt (sieveR N)) *
            (∑ p ∈ (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun p hp => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp' _ => ?_))
      · have hp1 := (Finset.mem_filter.mp hp).1
        have hpz := (Finset.mem_filter.mp hp).2
        have hp_prime := (Finset.mem_filter.mp hp1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log hp_pos hpz
        have hrpow_eq : (p : ℝ) ^ τ = Real.exp (τ * Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm]
        have hexp_le := exp_sub_one_le_mul_exp
          (mul_nonneg hτ_nn hlogp_nn) (mul_le_mul_of_nonneg_left hlogp_le hτ_nn)
        rw [ ← hrpow_eq, hexp_M] at hexp_le
        calc 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ)
            ≤ 4 * ((τ * Real.log (p : ℝ)) * Real.sqrt (sieveR N)) / (p : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hp_pos)
          _ = (4 * τ * Real.sqrt (sieveR N)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      · have hp_prime := (Finset.mem_filter.mp hp').2
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
        positivity
    have hmert1 :
        (∑ p ∈ (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
          2 * Real.log z := by
      have hz1 : 1 ≤ z := by linarith [sc.hz_ge_two]
      have hm := (abs_le.mp (Mertens.sum_log_prime_div_eq_log hz1)).2
      have hlog4 : Real.log 4 ≤ 4 := log_le_self_of_pos (by norm_num)
      dsimp only [z] at hm ⊢
      linarith
    have hsqrt_log_le : Real.sqrt (sieveR N) * Real.log (sieveR N) ≤ sieveR N := by
      set u : ℝ := Real.sqrt (Real.sqrt (sieveR N))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hR_pos)
      have hu2 : u ^ (2 : ℕ) = Real.sqrt (sieveR N) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hu4 : u ^ (4 : ℕ) = sieveR N := by
        calc u ^ (4 : ℕ) = (u ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
          _ = (Real.sqrt (sieveR N)) ^ (2 : ℕ) := by rw [hu2]
          _ = sieveR N := Real.sq_sqrt (le_of_lt hR_pos)
      have hu_ge4 : 4 ≤ u := by
        have h16 : (16 : ℝ) ≤ Real.sqrt (sieveR N) := by
          have : (16 : ℝ) ^ (2 : ℕ) ≤ sieveR N := by linarith [sc.hR_ge]
          have hsq := Real.sqrt_le_sqrt this
          rwa [Real.sqrt_sq (by norm_num)] at hsq
        have : (4 : ℝ) ^ (2 : ℕ) ≤ Real.sqrt (sieveR N) := by linarith
        have hsq := Real.sqrt_le_sqrt this
        rwa [Real.sqrt_sq (by norm_num)] at hsq
      have hlogR_u : Real.log (sieveR N) ≤ 4 * u := by
        rw [← hu4, Real.log_pow]
        push_cast
        have := log_le_self_of_pos hu_pos
        linarith
      calc Real.sqrt (sieveR N) * Real.log (sieveR N)
          ≤ u ^ (2 : ℕ) * (4 * u) := by
            rw [← hu2]
            exact mul_le_mul_of_nonneg_left hlogR_u (by positivity)
        _ = 4 * u ^ (3 : ℕ) := by ring
        _ ≤ u * u ^ (3 : ℕ) := mul_le_mul_of_nonneg_right hu_ge4 (by positivity)
        _ = sieveR N := by
            rw [← hu4]
            ring
    calc (∑ p ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ z),
            4 * ((p : ℝ) ^ τ - 1) / (p : ℝ))
        ≤ (4 * τ * Real.sqrt (sieveR N)) * (2 * Real.log z) :=
          le_trans hterm_le (mul_le_mul_of_nonneg_left hmert1 (by positivity))
      _ = 4 * (Real.sqrt (sieveR N) * Real.log (sieveR N)) := by
          dsimp only [τ]
          field_simp [ne_of_gt hlogz_pos]
      _ ≤ 4 * sieveR N := by linarith
  have hS2 :
      (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        sieveJ N + 2 + C_M := by
    have hX_ge2 : (2 : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
      push_cast
      linarith
    have hm := (abs_le.mp (hCM ((3 * N : ℕ) : ℝ) hX_ge2)).2
    rw [Nat.floor_natCast] at hm
    have h3N_sq : ((3 * N : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
      push_cast
      nlinarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      have := Real.exp_pos (Real.exp K)
      linarith [sc.hlog_N]
    have hlog3N_pos : 0 < Real.log ((3 * N : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlog1 : Real.log ((3 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have := Real.log_le_log (by linarith) h3N_sq
      rwa [Real.log_pow] at this
    have hlog2 := Real.log_le_log hlog3N_pos hlog1
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogN_pos)] at hlog2
    have : Real.log 2 ≤ 2 := log_le_self_of_pos (by norm_num)
    unfold sieveJ
    dsimp only [X]
    linarith
  have hS3 :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, 200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ≤ 600 := by
    rw [← Finset.mul_sum]
    have h1 :
        (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ≤ 3 :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity))
        (MaassSieveEngine.sum_rpow_neg_three_halves_le X)
    linarith
  have hT_le :
      C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) + 2 + C_M + 600 +
        4 * sieveR N ≤
      (1 / 2 : ℝ) * sieveJ N := by
    set JJ : ℝ := Real.log (Real.log (f.ℓ : ℝ))
    have hJJ_100 : 100 ≤ JJ := by
      have := sc.hJJ_ge
      have : (100 : ℝ) ≤ Real.exp 40 := by
        calc (100 : ℝ) ≤ (40 / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) := by norm_num
          _ ≤ Real.exp 40 := pow_div_le_exp (by norm_num) 4 (by omega)
      exact le_trans this (le_trans (Real.exp_le_exp.mpr hK) sc.hJJ_ge)
    have hlogℓ_100 : 100 ≤ Real.log (f.ℓ : ℝ) := by
      have := Real.add_one_le_exp K
      have := Real.add_one_le_exp (Real.exp K)
      linarith [sc.hlog_ℓ, hK]
    have htriple := triple_log_two_le_two_triple_log hlogℓ_100 hJJ_100
    have hJJ_le_2J : JJ + 3 ≤ 4 * sieveJ N := by
      linarith [sc.hJ_ge_JJ, hJ_ge]
    have hlog_4J : Real.log (JJ + 3) ≤ 4 * Real.sqrt (sieveJ N) := by
      have h1 : Real.log (JJ + 3) ≤ Real.log (4 * sieveJ N) :=
        Real.log_le_log (by linarith) hJJ_le_2J
      have h2 := log_le_two_sqrt (by positivity : 0 < 4 * sieveJ N)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = (2 : ℝ) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      linarith
    have hsqrtJ_ge : K / 2 ≤ Real.sqrt (sieveJ N) := by
      have hsq : (K / ((2 : ℕ) : ℝ)) ^ (2 : ℕ) ≤ sieveJ N :=
        le_trans (pow_div_le_exp (by linarith) 2 (by omega)) sc.hJ_ge
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith)] at h1
      simpa using h1
    have h4R : 4 * sieveR N ≤ (1 / 10 : ℝ) * sieveJ N := by
      have h1 := sc.hR_le_div
      have hdiv : 4 * (128 / K) ≤ 1 / 10 := by
        rw [show 4 * (128 / K) = 512 / K by ring, div_le_iff₀ (by linarith)]
        linarith
      nlinarith
    have hrem :
        C₁ * (2 * (4 * Real.sqrt (sieveJ N))) + 2 + C_M + 600 ≤
          (2 / 5 : ℝ) * sieveJ N := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (sieveJ N) := by linarith
      have hlin :
          (8 * C₁ + C_M + 602) * Real.sqrt (sieveJ N) ≤
            (2 / 5 : ℝ) * (Real.sqrt (sieveJ N) * Real.sqrt (sieveJ N)) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        linarith
      have hsq : Real.sqrt (sieveJ N) * Real.sqrt (sieveJ N) = sieveJ N :=
        Real.mul_self_sqrt (by linarith)
      rw [hsq] at hlin
      nlinarith
    nlinarith
  have hexp_all :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
            (if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) +
            200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) ≤
        Real.log (inp.L_ad_holo f) + (3 / 2 : ℝ) * sieveJ N := by
    have hrew :
        (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            (f.heckeEig p ^ (2 : ℕ) / (p : ℝ) +
              (if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) +
              200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) =
          (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) +
          (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
            if (p : ℝ) ≤ z then 4 * ((p : ℝ) ^ τ - 1) / (p : ℝ) else 0) +
          (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, 200 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
      rw [← Icc_one_eq_Ioc_zero X, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      ring
    rw [hrew]
    dsimp only [X] at hS2 hS3 htau_sum ⊢
    linarith
  have hL_pos := inp.L_ad_holo_pos f
  calc (∑ k ∈ Finset.Icc 1 X, g k)
      ≤ (X : ℝ) * Real.exp (Real.log (inp.L_ad_holo f) + (3 / 2 : ℝ) * sieveJ N) := by
        refine le_trans hM_le_dir (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg X))
        exact le_trans heuler (le_trans hprod_le (Real.exp_le_exp.mpr hexp_all))
    _ = 3 * (N : ℝ) * inp.L_ad_holo f * Real.exp ((3 / 2 : ℝ) * sieveJ N) := by
        dsimp only [X]
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.exp_add, Real.exp_log hL_pos]
        ring

private lemma prop_D_3_bad_bound (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {N : ℕ} {h : ℤ} {K₀ : ℝ}
    (hK₀_40 : 40 ≤ K₀) (sc : SieveScaleData f.ℓ N K₀)
    (hN_pos_real : (0 : ℝ) < (N : ℝ))
    (hlogN_ge_K₀ : K₀ ≤ Real.log (N : ℝ))
    (hh_le_N_int : |h| ≤ (N : ℤ))
    (hM_τ_bound :
      (∑ k ∈ Finset.Icc 1 (3 * N),
          f.heckeEig k ^ (2 : ℕ) *
            (largestSmoothDivisor (sieveZ N) k : ℝ) ^
              (Real.log (sieveR N) / (2 * Real.log (sieveZ N)))) ≤
        3 * (N : ℝ) * inp.L_ad_holo f * Real.exp ((3 / 2 : ℝ) * sieveJ N)) :
    let z : ℝ := sieveZ N
    let S : Finset ℕ := (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h)
    let P₁ : ℕ → Prop := fun n => (largestSmoothDivisor z n : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8)
    let P₂ : ℕ → Prop :=
      fun n => (largestSmoothDivisor z ((n : ℤ) + h).toNat : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8)
    let term : ℕ → ℝ := fun n => |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat|
    (1 / ((N : ℝ) * inp.L_ad_holo f)) *
      ((∑ n ∈ S.filter (fun n => ¬ P₁ n), term n) +
        (∑ n ∈ S.filter (fun n => ¬ P₂ n), term n)) ≤
      (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) := by
  intro z S P₁ P₂ term
  set S_bad1 := S.filter (fun n => ¬ P₁ n)
  set S_bad2 := S.filter (fun n => ¬ P₂ n)
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hn_in_3N : ∀ n ∈ S, n ∈ Finset.Icc 1 (3 * N) := by
    intro n hn
    have hn1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm_in_3N : ∀ n ∈ S, ((n : ℤ) + h).toNat ∈ Finset.Icc 1 (3 * N) := by
    intro n hn
    have hn1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn2 : 0 < (n : ℤ) + h := (Finset.mem_filter.mp hn).2
    have htoNat : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h :=
      Int.toNat_of_nonneg (by omega)
    have habs := abs_le.mp hh_le_N_int
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> omega
  have hm_inj : ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      ((n₁ : ℤ) + h).toNat = ((n₂ : ℤ) + h).toNat → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have hpos1 : 0 < (n₁ : ℤ) + h := (Finset.mem_filter.mp hn₁).2
    have hpos2 : 0 < (n₂ : ℤ) + h := (Finset.mem_filter.mp hn₂).2
    have ht1 : (((n₁ : ℤ) + h).toNat : ℤ) = (n₁ : ℤ) + h := Int.toNat_of_nonneg (by omega)
    have ht2 : (((n₂ : ℤ) + h).toNat : ℤ) = (n₂ : ℤ) + h := Int.toNat_of_nonneg (by omega)
    have hEqZ : (((n₁ : ℤ) + h).toNat : ℤ) = (((n₂ : ℤ) + h).toNat : ℤ) := by rw [hEq]
    omega
  set τ : ℝ := Real.log (sieveR N) / (2 * Real.log z)
  set M_τ : ℝ := ∑ k ∈ Finset.Icc 1 (3 * N),
    f.heckeEig k ^ (2 : ℕ) * (largestSmoothDivisor z k : ℝ) ^ τ
  have hM_τ_nn : 0 ≤ M_τ :=
    Finset.sum_nonneg (fun _ _ =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith [sc.hz_ge_two])
  have hR_pos : 0 < sieveR N := by linarith [sc.hR_ge]
  have hτ_pos : 0 < τ := div_pos (Real.log_pos (by linarith [sc.hR_ge])) (by positivity)
  have hM0_le_Mτ :
      (∑ k ∈ Finset.Icc 1 (3 * N), f.heckeEig k ^ (2 : ℕ)) ≤ M_τ := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    have ha1 : (1 : ℝ) ≤ (largestSmoothDivisor z k : ℝ) := by
      exact_mod_cast largestSmoothDivisor_pos z k
    have hr1 : 1 ≤ (largestSmoothDivisor z k : ℝ) ^ τ := by
      calc (1 : ℝ) = (largestSmoothDivisor z k : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (largestSmoothDivisor z k : ℝ) ^ τ :=
            Real.rpow_le_rpow_of_exponent_le ha1 (le_of_lt hτ_pos)
    exact le_mul_of_one_le_right (sq_nonneg _) hr1
  set U8 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
  have hU8_pos : 0 < U8 := Real.rpow_pos_of_pos hN_pos_real _
  have hU8_exp_ge : Real.exp (2 * sieveJ N) ≤ U8 ^ (τ / 2) := by
    have hEq : U8 ^ (τ / 2) = Real.exp ((1 / 32 : ℝ) * sieveR N * Real.log (sieveR N)) := by
      dsimp only [U8, τ, z]
      rw [← Real.rpow_mul (le_of_lt hN_pos_real), Real.rpow_def_of_pos hN_pos_real, sc.hlogZ_eq]
      congr 1
      have hlogN_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have hmul1 : Real.log (N : ℝ) * (Real.log (N : ℝ) / sieveR N)⁻¹ = sieveR N := by
        rw [inv_div, mul_div_assoc', mul_div_cancel_left₀ _ hlogN_ne]
      calc Real.log (N : ℝ) * (1 / 8 * (Real.log (sieveR N) / (2 * (Real.log (N : ℝ) / sieveR N)) / 2))
          = (1 / 32 : ℝ) * (Real.log (N : ℝ) * (Real.log (N : ℝ) / sieveR N)⁻¹) * Real.log (sieveR N) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
        _ = (1 / 32 : ℝ) * sieveR N * Real.log (sieveR N) := by rw [hmul1]
    rw [hEq]
    apply Real.exp_le_exp.mpr
    have hJ_pos : 0 < sieveJ N := lt_of_lt_of_le (Real.exp_pos K₀) sc.hJ_ge
    have hlogJ_pos : 0 < Real.log (sieveJ N) :=
      lt_of_lt_of_le (by norm_num) (le_trans hK₀_40 sc.hlogJ_ge)
    have hsqrtJ_le_R : Real.sqrt (sieveJ N) ≤ sieveR N := by
      unfold sieveR
      have hlogJ_le := log_le_two_sqrt hJ_pos
      rw [le_div_iff₀ hlogJ_pos]
      have hsq : Real.sqrt (sieveJ N) * Real.sqrt (sieveJ N) = sieveJ N :=
        Real.mul_self_sqrt (le_of_lt hJ_pos)
      have : Real.sqrt (sieveJ N) * Real.log (sieveJ N) ≤ 2 * sieveJ N := by nlinarith
      linarith
    have hlogR_ge : (1 / 2 : ℝ) * Real.log (sieveJ N) ≤ Real.log (sieveR N) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hJ_pos) hsqrtJ_le_R
      have hsq : (Real.sqrt (sieveJ N)) ^ (2 : ℕ) = sieveJ N := Real.sq_sqrt (le_of_lt hJ_pos)
      have hlog_sqrt : Real.log (sieveJ N) = 2 * Real.log (Real.sqrt (sieveJ N)) := by
        calc Real.log (sieveJ N) = Real.log ((Real.sqrt (sieveJ N)) ^ (2 : ℕ)) := by rw [hsq]
          _ = 2 * Real.log (Real.sqrt (sieveJ N)) := by rw [Real.log_pow]; ring
      linarith
    have hlogJ_ne : Real.log (sieveJ N) ≠ 0 := ne_of_gt hlogJ_pos
    calc 2 * sieveJ N
        = (1 / 32 : ℝ) * (128 * sieveJ N / Real.log (sieveJ N)) *
            ((1 / 2 : ℝ) * Real.log (sieveJ N)) := by
          rw [show (1 / 32 : ℝ) * (128 * sieveJ N / Real.log (sieveJ N)) *
              ((1 / 2 : ℝ) * Real.log (sieveJ N)) =
              2 * sieveJ N * (Real.log (sieveJ N) / Real.log (sieveJ N)) by ring,
            div_self hlogJ_ne, mul_one]
      _ ≤ (1 / 32 : ℝ) * sieveR N * Real.log (sieveR N) := by
          change (1 / 32 : ℝ) * sieveR N * ((1 / 2 : ℝ) * Real.log (sieveJ N)) ≤
            (1 / 32 : ℝ) * sieveR N * Real.log (sieveR N)
          exact mul_le_mul_of_nonneg_left hlogR_ge (mul_nonneg (by norm_num) (le_of_lt hR_pos))
  have hbad1_bound : (∑ n ∈ S_bad1, term n) ≤ Real.exp (-2 * sieveJ N) * M_τ := by
    have hcs_lhs :
        Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad1, term n) ≤
          ∑ n ∈ S_bad1,
            (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
              |f.heckeEig ((n : ℤ) + h).toNat| := by
      calc Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad1, term n)
          ≤ U8 ^ (τ / 2) * (∑ n ∈ S_bad1, term n) :=
            mul_le_mul_of_nonneg_right hU8_exp_ge
              (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        _ = ∑ n ∈ S_bad1, U8 ^ (τ / 2) * term n := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ S_bad1,
              (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
                |f.heckeEig ((n : ℤ) + h).toNat| := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hnot : ¬ P₁ n := (Finset.mem_filter.mp hn).2
            dsimp only [P₁, U8] at hnot ⊢
            have hle : U8 ≤ (largestSmoothDivisor z n : ℝ) := le_of_lt (lt_of_not_ge hnot)
            have hrpow := Real.rpow_le_rpow (le_of_lt hU8_pos) hle
              (show (0 : ℝ) ≤ τ / 2 by positivity)
            dsimp only [term]
            rw [abs_mul]
            calc U8 ^ (τ / 2) * (|f.heckeEig n| * |f.heckeEig ((n : ℤ) + h).toNat|)
                = (|f.heckeEig n| * U8 ^ (τ / 2)) * |f.heckeEig ((n : ℤ) + h).toNat| := by ring
              _ ≤ (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
                    |f.heckeEig ((n : ℤ) + h).toNat| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)) (abs_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_bad1
      (fun n => |f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2))
      (fun n => |f.heckeEig ((n : ℤ) + h).toNat|)
    have hsum1 :
        (∑ n ∈ S_bad1, (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) ^ (2 : ℕ)) ≤
          M_τ := by
      have hrew :
          (∑ n ∈ S_bad1,
              (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) ^ (2 : ℕ)) =
            ∑ n ∈ S_bad1, f.heckeEig n ^ (2 : ℕ) * (largestSmoothDivisor z n : ℝ) ^ τ := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [mul_pow, sq_abs]
        congr 1
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
          Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
      rw [hrew]
      have hsub : S_bad1 ⊆ Finset.Icc 1 (3 * N) :=
        fun n hn => hn_in_3N n (Finset.mem_filter.mp hn).1
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hsum2 :
        (∑ n ∈ S_bad1, |f.heckeEig ((n : ℤ) + h).toNat| ^ (2 : ℕ)) ≤ M_τ := by
      let e : ℕ → ℕ := fun n => ((n : ℤ) + h).toNat
      have hinj : Set.InjOn e S_bad1 := fun n₁ hn₁ n₂ hn₂ hEq =>
        hm_inj n₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1
          n₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).1 hEq
      have himg_sub : S_bad1.image e ⊆ Finset.Icc 1 (3 * N) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        exact hm_in_3N n (Finset.mem_filter.mp hn).1
      have hrew :
          (∑ n ∈ S_bad1, |f.heckeEig (e n)| ^ (2 : ℕ)) =
            ∑ k ∈ S_bad1.image e, f.heckeEig k ^ (2 : ℕ) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun _ _ => sq_abs _)
      rw [hrew]
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => sq_nonneg _))
        hM0_le_Mτ
    have hsq_le :
        (∑ n ∈ S_bad1,
            (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
              |f.heckeEig ((n : ℤ) + h).toNat|) ^ (2 : ℕ) ≤ M_τ ^ (2 : ℕ) := by
      calc (∑ n ∈ S_bad1,
              (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
                |f.heckeEig ((n : ℤ) + h).toNat|) ^ (2 : ℕ)
          ≤ M_τ * M_τ :=
            le_trans hcs (mul_le_mul hsum1 hsum2
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hM_τ_nn)
        _ = M_τ ^ (2 : ℕ) := by ring
    have hsum_nn :
        0 ≤ ∑ n ∈ S_bad1,
          (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
            |f.heckeEig ((n : ℤ) + h).toNat| :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hle_M : Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad1, term n) ≤ M_τ := by
      have : (∑ n ∈ S_bad1,
          (|f.heckeEig n| * (largestSmoothDivisor z n : ℝ) ^ (τ / 2)) *
            |f.heckeEig ((n : ℤ) + h).toNat|) ≤ M_τ := by nlinarith
      linarith
    have hmul_neg :=
      mul_le_mul_of_nonneg_left hle_M (le_of_lt (Real.exp_pos (-2 * sieveJ N)))
    calc (∑ n ∈ S_bad1, term n)
        = (Real.exp (-2 * sieveJ N) * Real.exp (2 * sieveJ N)) * (∑ n ∈ S_bad1, term n) := by
          rw [← Real.exp_add, show -2 * sieveJ N + 2 * sieveJ N = 0 by ring, Real.exp_zero, one_mul]
      _ = Real.exp (-2 * sieveJ N) * (Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad1, term n)) := by ring
      _ ≤ Real.exp (-2 * sieveJ N) * M_τ := hmul_neg
  have hbad2_bound : (∑ n ∈ S_bad2, term n) ≤ Real.exp (-2 * sieveJ N) * M_τ := by
    let e : ℕ → ℕ := fun n => ((n : ℤ) + h).toNat
    have hcs_lhs :
        Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad2, term n) ≤
          ∑ n ∈ S_bad2,
            |f.heckeEig n| * (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2)) := by
      calc Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad2, term n)
          ≤ U8 ^ (τ / 2) * (∑ n ∈ S_bad2, term n) :=
            mul_le_mul_of_nonneg_right hU8_exp_ge
              (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        _ = ∑ n ∈ S_bad2, U8 ^ (τ / 2) * term n := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ S_bad2,
              |f.heckeEig n| *
                (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2)) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hnot : ¬ P₂ n := (Finset.mem_filter.mp hn).2
            dsimp only [P₂, U8, e] at hnot ⊢
            have hle : U8 ≤ (largestSmoothDivisor z ((n : ℤ) + h).toNat : ℝ) :=
              le_of_lt (lt_of_not_ge hnot)
            have hrpow := Real.rpow_le_rpow (le_of_lt hU8_pos) hle
              (show (0 : ℝ) ≤ τ / 2 by positivity)
            dsimp only [term]
            rw [abs_mul]
            calc U8 ^ (τ / 2) * (|f.heckeEig n| * |f.heckeEig ((n : ℤ) + h).toNat|)
                = |f.heckeEig n| * (|f.heckeEig ((n : ℤ) + h).toNat| * U8 ^ (τ / 2)) := by ring
              _ ≤ |f.heckeEig n| *
                    (|f.heckeEig ((n : ℤ) + h).toNat| *
                      (largestSmoothDivisor z ((n : ℤ) + h).toNat : ℝ) ^ (τ / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)) (abs_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_bad2
      (fun n => |f.heckeEig n|)
      (fun n => |f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2))
    have hsum1 : (∑ n ∈ S_bad2, |f.heckeEig n| ^ (2 : ℕ)) ≤ M_τ := by
      have hrew : (∑ n ∈ S_bad2, |f.heckeEig n| ^ (2 : ℕ)) =
          ∑ n ∈ S_bad2, f.heckeEig n ^ (2 : ℕ) :=
        Finset.sum_congr rfl (fun _ _ => sq_abs _)
      rw [hrew]
      have hsub : S_bad2 ⊆ Finset.Icc 1 (3 * N) :=
        fun n hn => hn_in_3N n (Finset.mem_filter.mp hn).1
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
        hM0_le_Mτ
    have hsum2 :
        (∑ n ∈ S_bad2,
            (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2)) ^ (2 : ℕ)) ≤
          M_τ := by
      have hinj : Set.InjOn e S_bad2 := fun n₁ hn₁ n₂ hn₂ hEq =>
        hm_inj n₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1
          n₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).1 hEq
      have himg_sub : S_bad2.image e ⊆ Finset.Icc 1 (3 * N) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        exact hm_in_3N n (Finset.mem_filter.mp hn).1
      have hrew :
          (∑ n ∈ S_bad2,
              (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2)) ^ (2 : ℕ)) =
            ∑ k ∈ S_bad2.image e,
              f.heckeEig k ^ (2 : ℕ) * (largestSmoothDivisor z k : ℝ) ^ τ := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_pow, sq_abs]
        congr 1
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
          Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hsq_le :
        (∑ n ∈ S_bad2,
            |f.heckeEig n| *
              (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2))) ^ (2 : ℕ) ≤
          M_τ ^ (2 : ℕ) := by
      calc (∑ n ∈ S_bad2,
              |f.heckeEig n| *
                (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2))) ^ (2 : ℕ)
          ≤ M_τ * M_τ :=
            le_trans hcs (mul_le_mul hsum1 hsum2
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hM_τ_nn)
        _ = M_τ ^ (2 : ℕ) := by ring
    have hsum_nn :
        0 ≤ ∑ n ∈ S_bad2,
          |f.heckeEig n| *
            (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hle_M : Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad2, term n) ≤ M_τ := by
      have : (∑ n ∈ S_bad2,
          |f.heckeEig n| *
            (|f.heckeEig (e n)| * (largestSmoothDivisor z (e n) : ℝ) ^ (τ / 2))) ≤ M_τ := by
        nlinarith
      linarith
    have hmul_neg :=
      mul_le_mul_of_nonneg_left hle_M (le_of_lt (Real.exp_pos (-2 * sieveJ N)))
    calc (∑ n ∈ S_bad2, term n)
        = (Real.exp (-2 * sieveJ N) * Real.exp (2 * sieveJ N)) * (∑ n ∈ S_bad2, term n) := by
          rw [← Real.exp_add, show -2 * sieveJ N + 2 * sieveJ N = 0 by ring, Real.exp_zero, one_mul]
      _ = Real.exp (-2 * sieveJ N) * (Real.exp (2 * sieveJ N) * (∑ n ∈ S_bad2, term n)) := by ring
      _ ≤ Real.exp (-2 * sieveJ N) * M_τ := hmul_neg
  have h1 :
      (1 / ((N : ℝ) * inp.L_ad_holo f)) * ((∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n)) ≤
        6 * Real.exp (-(1 / 2 : ℝ) * sieveJ N) := by
    have hsum_le :
        (∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n) ≤
          2 * Real.exp (-2 * sieveJ N) *
            (3 * (N : ℝ) * inp.L_ad_holo f * Real.exp ((3 / 2 : ℝ) * sieveJ N)) := by
      have := mul_le_mul_of_nonneg_left hM_τ_bound
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt (Real.exp_pos (-2 * sieveJ N))))
      linarith
    calc (1 / ((N : ℝ) * inp.L_ad_holo f)) *
          ((∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n))
        ≤ (1 / ((N : ℝ) * inp.L_ad_holo f)) *
            (2 * Real.exp (-2 * sieveJ N) *
              (3 * (N : ℝ) * inp.L_ad_holo f * Real.exp ((3 / 2 : ℝ) * sieveJ N))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 6 * (Real.exp (-2 * sieveJ N) * Real.exp ((3 / 2 : ℝ) * sieveJ N)) := by
          field_simp [ne_of_gt hN_pos_real, ne_of_gt hL_pos]
          ring
      _ = 6 * Real.exp (-(1 / 2 : ℝ) * sieveJ N) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have h6_le_exp2 : (6 : ℝ) ≤ Real.exp 2 := by
    have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h729 : (7.29 : ℝ) < Real.exp 2 := by
      have := mul_lt_mul h27 (le_of_lt h27) (by norm_num) (le_of_lt (Real.exp_pos 1))
      rw [← Real.exp_add] at this
      norm_num at this ⊢
      exact this
    linarith
  set JJ : ℝ := Real.log (Real.log (f.ℓ : ℝ))
  have hlogℓ_pos : 0 < Real.log (f.ℓ : ℝ) := Real.log_pos (by linarith)
  have hJJ_big : 100 ≤ JJ := by
    have : (100 : ℝ) ≤ Real.exp 40 := by
      calc (100 : ℝ) ≤ (40 / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) := by norm_num
        _ ≤ Real.exp 40 := pow_div_le_exp (by norm_num) 4 (by omega)
    exact le_trans this (le_trans (Real.exp_le_exp.mpr hK₀_40) sc.hJJ_ge)
  calc (1 / ((N : ℝ) * inp.L_ad_holo f)) *
        ((∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n))
      ≤ Real.exp 2 * Real.exp (-(1 / 2 : ℝ) * sieveJ N) :=
        le_trans h1 (mul_le_mul_of_nonneg_right h6_le_exp2 (by positivity))
    _ = Real.exp (2 - (1 / 2 : ℝ) * sieveJ N) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (JJ * (-(2 : ℝ) / 5)) :=
        Real.exp_le_exp.mpr (by linarith [sc.hJ_ge_JJ])
    _ = (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) :=
        (Real.rpow_def_of_pos hlogℓ_pos _).symm

set_option maxHeartbeats 1600000 in
private lemma prop_D_3_good_sieve_euler (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {N : ℕ} {h : ℤ} {K₀ C_sieve : ℝ} {N₀_sieve : ℕ}
    (hC_sieve : 0 < C_sieve)
    (h_sieve :
      ∀ (N : ℕ) (h : ℤ) (a c : ℕ),
        N₀_sieve ≤ N →
        1 ≤ |h| →
        |(h : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3 →
        IsSmooth (sieveZ N) a →
        IsSmooth (sieveZ N) c →
        (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) →
        (c : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) →
        (Nat.gcd a c : ℤ) ∣ h →
        (smoothPairCount N h (sieveZ N) a c : ℝ) ≤
          C_sieve * ((N : ℝ) / (Nat.lcm a c : ℝ)) *
            ∏ p ∈ (Finset.Icc 2 ⌊sieveZ N⌋₊).filter
              (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ 2 * (a : ℤ) * (c : ℤ) * h)),
              (1 - 2 / (p : ℝ)))
    (hK₀_40 : 40 ≤ K₀) (sc : SieveScaleData f.ℓ N K₀)
    (hN_pos_real : (0 : ℝ) < (N : ℝ))
    (hlogN_ge_K₀ : K₀ ≤ Real.log (N : ℝ))
    (hN₀_le_N : N₀_sieve ≤ N)
    (hh_lo : 1 ≤ |h|)
    (hh_le_logN3 : |(h : ℝ)| ≤ (Real.log (N : ℝ)) ^ (3 : ℕ))
    (hh_le_N_int : |h| ≤ (N : ℤ)) :
    let z : ℝ := sieveZ N
    let S : Finset ℕ := (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h)
    let P₁ : ℕ → Prop := fun n => (largestSmoothDivisor z n : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8)
    let P₂ : ℕ → Prop :=
      fun n => (largestSmoothDivisor z ((n : ℤ) + h).toNat : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8)
    let term : ℕ → ℝ := fun n => |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat|
    let P_z : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    let P_bad : Finset ℕ := P_z.filter (fun p : ℕ => (p : ℤ) ∣ 2 * h)
    (∑ n ∈ S.filter (fun n => P₁ n ∧ P₂ n), term n) ≤
      Real.exp (4 * sieveR N) *
        (C_sieve * (N : ℝ) *
          Real.exp (
            (∑ p ∈ P_z, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) +
            (∑ p ∈ P_z, 128 / (p : ℝ) ^ (2 : ℕ)) +
            (∑ p ∈ P_bad, 514 / (p : ℝ)))) := by
  intro z S P₁ P₂ term P_z P_bad
  have h_incompat := target4_selberg_smooth_pair_sieve.1
  set S_good := S.filter (fun n => P₁ n ∧ P₂ n)
  set U8 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
  have hU8_pos : 0 < U8 := Real.rpow_pos_of_pos hN_pos_real _
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith [sc.hz_ge_two])
  have hR_pos : 0 < sieveR N := by linarith [sc.hR_ge]
  have hn_in_3N : ∀ n ∈ S, n ∈ Finset.Icc 1 (3 * N) := by
    intro n hn
    have hn1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm_in_3N : ∀ n ∈ S, ((n : ℤ) + h).toNat ∈ Finset.Icc 1 (3 * N) := by
    intro n hn
    have hn1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn2 : 0 < (n : ℤ) + h := (Finset.mem_filter.mp hn).2
    have htoNat : (((n : ℤ) + h).toNat : ℤ) = (n : ℤ) + h :=
      Int.toNat_of_nonneg (by omega)
    have habs := abs_le.mp hh_le_N_int
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> omega
  letI : DecidablePred (IsSmooth z) := Classical.decPred _
  set U : ℕ := ⌊U8⌋₊
  set A_good : Finset ℕ := (Finset.Icc 1 U).filter (IsSmooth z)
  have hrough_strip :
      (∑ n ∈ S_good, term n) ≤
        Real.exp (4 * sieveR N) *
          ∑ n ∈ S_good,
            |f.heckeEig (largestSmoothDivisor z n)| *
              |f.heckeEig (largestSmoothDivisor z ((n : ℤ) + h).toNat)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn_S : n ∈ S := (Finset.mem_filter.mp hn).1
    have hn_Icc := Finset.mem_Icc.mp (hn_in_3N n hn_S)
    have hm_Icc := Finset.mem_Icc.mp (hm_in_3N n hn_S)
    set m : ℕ := ((n : ℤ) + h).toNat
    have hn0 : n ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    have hfac_n :
        |f.heckeEig n| =
          |f.heckeEig (largestSmoothDivisor z n)| * |f.heckeEig (roughPart z n)| := by
      conv_lhs => rw [← mul_roughPart_eq_self z hn0]
      rw [f.heckeEig_mul (coprime_largestSmoothDivisor_roughPart z n), abs_mul]
    have hfac_m :
        |f.heckeEig m| =
          |f.heckeEig (largestSmoothDivisor z m)| * |f.heckeEig (roughPart z m)| := by
      conv_lhs => rw [← mul_roughPart_eq_self z hm0]
      rw [f.heckeEig_mul (coprime_largestSmoothDivisor_roughPart z m), abs_mul]
    have hrough_le : ∀ k : ℕ, 1 ≤ k → k ≤ 3 * N →
        |f.heckeEig (roughPart z k)| ≤ Real.exp (2 * sieveR N) := by
      intro k hk1 hk3N
      have hk0 : k ≠ 0 := by omega
      have h1 := heckeEig_roughPart_abs_le inp f (z := z) (by linarith [sc.hz_ge_two]) hk0
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by
        have := log_le_self_of_pos hN_pos_real
        linarith
      have hk_le_sq : (k : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
        have hk_cast : (k : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hk3N
        nlinarith
      have hlogk : Real.log (k : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_le_sq
        rwa [Real.log_pow] at this
      have hdiv : Real.log (k : ℝ) / Real.log z ≤ 2 * sieveR N := by
        dsimp only [z] at hlogz_pos ⊢
        rw [sc.hlogZ_eq] at hlogz_pos ⊢
        have hlogN_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
        calc Real.log (k : ℝ) / (Real.log (N : ℝ) / sieveR N)
            ≤ (2 * Real.log (N : ℝ)) / (Real.log (N : ℝ) / sieveR N) :=
              div_le_div_of_nonneg_right hlogk (le_of_lt hlogz_pos)
          _ = 2 * sieveR N := by
              field_simp [hlogN_ne, ne_of_gt hR_pos]
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdiv_nn : 0 ≤ Real.log (k : ℝ) / Real.log z :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hk1)) (le_of_lt hlogz_pos)
      nlinarith
    have hrn := hrough_le n hn_Icc.1 hn_Icc.2
    have hrm := hrough_le m hm_Icc.1 hm_Icc.2
    dsimp only [term]
    rw [abs_mul, hfac_n, hfac_m]
    calc (|f.heckeEig (largestSmoothDivisor z n)| * |f.heckeEig (roughPart z n)|) *
          (|f.heckeEig (largestSmoothDivisor z m)| * |f.heckeEig (roughPart z m)|)
        = (|f.heckeEig (roughPart z n)| * |f.heckeEig (roughPart z m)|) *
            (|f.heckeEig (largestSmoothDivisor z n)| *
              |f.heckeEig (largestSmoothDivisor z m)|) := by ring
      _ ≤ (Real.exp (2 * sieveR N) * Real.exp (2 * sieveR N)) *
            (|f.heckeEig (largestSmoothDivisor z n)| *
              |f.heckeEig (largestSmoothDivisor z m)|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hrn hrm (abs_nonneg _) (by positivity))
            (by positivity)
      _ = Real.exp (4 * sieveR N) *
            (|f.heckeEig (largestSmoothDivisor z n)| *
              |f.heckeEig (largestSmoothDivisor z m)|) := by
          rw [← Real.exp_add]
          congr 2
          ring
  let pairOf : ℕ → ℕ × ℕ :=
    fun n => (largestSmoothDivisor z n, largestSmoothDivisor z ((n : ℤ) + h).toNat)
  have hmaps_good : ∀ n ∈ S_good, pairOf n ∈ A_good ×ˢ A_good := by
    intro n hn
    have hcond := (Finset.mem_filter.mp hn).2
    have hsm1 := isSmooth_largestSmoothDivisor z n
    have hsm2 := isSmooth_largestSmoothDivisor z ((n : ℤ) + h).toNat
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm1.1, Nat.le_floor hcond.1⟩, hsm1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm2.1, Nat.le_floor hcond.2⟩, hsm2⟩
  set Valid : Finset (ℕ × ℕ) :=
    (A_good ×ˢ A_good).filter (fun ac => (Nat.gcd ac.1 ac.2 : ℤ) ∣ h)
  set P_good : Finset ℕ := P_z.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ 2 * h))
  have hgroup :
      (∑ n ∈ S_good,
          |f.heckeEig (largestSmoothDivisor z n)| *
            |f.heckeEig (largestSmoothDivisor z ((n : ℤ) + h).toNat)|) ≤
        C_sieve * (N : ℝ) * (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
          (∑ ac ∈ Valid,
            ∏ p ∈ P_z, localPairWeight f h p (ac.1.factorization p, ac.2.factorization p)) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps_good
      (fun ac : ℕ × ℕ => |f.heckeEig ac.1| * |f.heckeEig ac.2|)]
    rw [Finset.mul_sum]
    have hsplit_dvd :=
      (Finset.sum_filter_add_sum_filter_not (A_good ×ˢ A_good)
        (fun ac : ℕ × ℕ => (Nat.gcd ac.1 ac.2 : ℤ) ∣ h)
        (fun ac => ∑ n ∈ S_good.filter (fun n => pairOf n = ac),
          |f.heckeEig ac.1| * |f.heckeEig ac.2|)).symm
    rw [hsplit_dvd]
    have hzero_incompat :
        (∑ ac ∈ (A_good ×ˢ A_good).filter (fun ac : ℕ × ℕ => ¬ ((Nat.gcd ac.1 ac.2 : ℤ) ∣ h)),
            ∑ n ∈ S_good.filter (fun n => pairOf n = ac),
              |f.heckeEig ac.1| * |f.heckeEig ac.2|) = 0 := by
      refine Finset.sum_eq_zero (fun ac hac => ?_)
      have hac_prod := (Finset.mem_filter.mp hac).1
      have hndvd := (Finset.mem_filter.mp hac).2
      have ha_sm := (Finset.mem_filter.mp (Finset.mem_product.mp hac_prod).1).2
      have hc_sm := (Finset.mem_filter.mp (Finset.mem_product.mp hac_prod).2).2
      have hcnt0 := h_incompat N h z ac.1 ac.2 ha_sm.1 hc_sm.1 hndvd
      rw [smoothPairCount_eq_card] at hcnt0
      have hsub_fib :
          S_good.filter (fun n => pairOf n = ac) ⊆
            (Finset.Ioc N (2 * N)).filter (fun n : ℕ =>
              0 < (n : ℤ) + h ∧ largestSmoothDivisor z n = ac.1 ∧
                largestSmoothDivisor z ((n : ℤ) + h).toNat = ac.2) := by
        intro n hn
        have hn1 := Finset.mem_filter.mp hn
        have hn2 := Finset.mem_filter.mp (Finset.mem_filter.mp hn1.1).1
        exact Finset.mem_filter.mpr
          ⟨hn2.1, hn2.2, congrArg Prod.fst hn1.2, congrArg Prod.snd hn1.2⟩
      have hcard_le := Finset.card_le_card hsub_fib
      rw [hcnt0] at hcard_le
      rw [Finset.sum_const, nsmul_eq_mul,
        show (S_good.filter (fun n => pairOf n = ac)).card = 0 by omega]
      simp
    rw [hzero_incompat, add_zero]
    refine Finset.sum_le_sum (fun ac hac => ?_)
    have hac_prod := (Finset.mem_filter.mp hac).1
    have hdvd := (Finset.mem_filter.mp hac).2
    have ha_mem := Finset.mem_filter.mp (Finset.mem_product.mp hac_prod).1
    have hc_mem := Finset.mem_filter.mp (Finset.mem_product.mp hac_prod).2
    have ha_U8 : (ac.1 : ℝ) ≤ U8 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp ha_mem.1).2)
        (Nat.floor_le (le_of_lt hU8_pos))
    have hc_U8 : (ac.2 : ℝ) ≤ U8 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hc_mem.1).2)
        (Nat.floor_le (le_of_lt hU8_pos))
    have hsub_fib :
        S_good.filter (fun n => pairOf n = ac) ⊆
          (Finset.Ioc N (2 * N)).filter (fun n : ℕ =>
            0 < (n : ℤ) + h ∧ largestSmoothDivisor z n = ac.1 ∧
              largestSmoothDivisor z ((n : ℤ) + h).toNat = ac.2) := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn2 := Finset.mem_filter.mp (Finset.mem_filter.mp hn1.1).1
      exact Finset.mem_filter.mpr
        ⟨hn2.1, hn2.2, congrArg Prod.fst hn1.2, congrArg Prod.snd hn1.2⟩
    have hcard_le :
        ((S_good.filter (fun n => pairOf n = ac)).card : ℝ) ≤
          (smoothPairCount N h z ac.1 ac.2 : ℝ) := by
      rw [smoothPairCount_eq_card]
      exact_mod_cast Finset.card_le_card hsub_fib
    have hsieve_ac := h_sieve N h ac.1 ac.2 hN₀_le_N hh_lo hh_le_logN3
      ha_mem.2 hc_mem.2 ha_U8 hc_U8 hdvd
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((S_good.filter (fun n => pairOf n = ac)).card : ℝ) *
          (|f.heckeEig ac.1| * |f.heckeEig ac.2|)
        ≤ (C_sieve * ((N : ℝ) / (Nat.lcm ac.1 ac.2 : ℝ)) *
            ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter
              (fun p : ℕ => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ 2 * (ac.1 : ℤ) * (ac.2 : ℤ) * h)),
              (1 - 2 / (p : ℝ))) *
          (|f.heckeEig ac.1| * |f.heckeEig ac.2|) :=
          mul_le_mul_of_nonneg_right (le_trans hcard_le hsieve_ac) (by positivity)
      _ = C_sieve * (N : ℝ) * (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
            (((|f.heckeEig ac.1| * |f.heckeEig ac.2|) / (Nat.lcm ac.1 ac.2 : ℝ)) *
              (∏ p ∈ P_good.filter (fun p : ℕ => p ∣ ac.1 * ac.2), (1 - 2 / (p : ℝ))⁻¹)) := by
          rw [sieve_prod_split z ac.1 ac.2 h]
          ring
      _ = C_sieve * (N : ℝ) * (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
            (∏ p ∈ P_z, localPairWeight f h p (ac.1.factorization p, ac.2.factorization p)) := by
          rw [pair_weight_eq_prod_local f z h ha_mem.2 hc_mem.2 hdvd]
  set T_exp : Finset (ℕ × ℕ) := Finset.range (U + 2) ×ˢ Finset.range (U + 2)
  have h2var_euler :
      (∑ ac ∈ Valid,
          ∏ p ∈ P_z, localPairWeight f h p (ac.1.factorization p, ac.2.factorization p)) ≤
        ∏ p ∈ P_z, ∑ x ∈ T_exp, localPairWeight f h p x := by
    have hnn : ∀ p ∈ P_z, ∀ x ∈ T_exp, 0 ≤ localPairWeight f h p x :=
      fun p hp x _ => localPairWeight_nonneg f h (Finset.mem_filter.mp hp).2 x
    have hmem : ∀ ac ∈ Valid, ∀ p ∈ P_z, (ac.1.factorization p, ac.2.factorization p) ∈ T_exp := by
      intro ac hac p _
      have hac_prod := Finset.mem_product.mp (Finset.mem_filter.mp hac).1
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hac_prod.1).1
      have hc_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hac_prod.2).1
      have ha_lt : ac.1.factorization p < ac.1 := Nat.factorization_lt p (by omega)
      have hc_lt : ac.2.factorization p < ac.2 := Nat.factorization_lt p (by omega)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hinj : ∀ ac₁ ∈ Valid, ∀ ac₂ ∈ Valid,
        (∀ p ∈ P_z, (ac₁.1.factorization p, ac₁.2.factorization p) =
          (ac₂.1.factorization p, ac₂.2.factorization p)) → ac₁ = ac₂ := by
      intro ac₁ hac₁ ac₂ hac₂ hEq
      have hac1_prod := Finset.mem_product.mp (Finset.mem_filter.mp hac₁).1
      have hac2_prod := Finset.mem_product.mp (Finset.mem_filter.mp hac₂).1
      have hsm1a := (Finset.mem_filter.mp hac1_prod.1).2
      have hsm1c := (Finset.mem_filter.mp hac1_prod.2).2
      have hsm2a := (Finset.mem_filter.mp hac2_prod.1).2
      have hsm2c := (Finset.mem_filter.mp hac2_prod.2).2
      have heq_a : ac₁.1 = ac₂.1 := by
        rw [smooth_eq_prod_Pz hsm1a, smooth_eq_prod_Pz hsm2a]
        exact Finset.prod_congr rfl (fun p hp => by
          have h1 : ac₁.1.factorization p = ac₂.1.factorization p := congrArg Prod.fst (hEq p hp)
          rw [h1])
      have heq_c : ac₁.2 = ac₂.2 := by
        rw [smooth_eq_prod_Pz hsm1c, smooth_eq_prod_Pz hsm2c]
        exact Finset.prod_congr rfl (fun p hp => by
          have h2 : ac₁.2.factorization p = ac₂.2.factorization p := congrArg Prod.snd (hEq p hp)
          rw [h2])
      exact Prod.ext heq_a heq_c
    exact @sum_prod_le_prod_sum (ℕ × ℕ) instDecidableEqProd T_exp (localPairWeight f h)
      (fun ac p => (ac.1.factorization p, ac.2.factorization p)) P_z Valid hnn hmem hinj
  have hP_good_pos : ∀ p ∈ P_good, 0 ≤ 1 - 2 / (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hnd2h : ¬ ((p : ℤ) ∣ 2 * h) := (Finset.mem_filter.mp hp).2
    have hp_ne2 : p ≠ 2 := by
      intro heq
      subst heq
      exact hnd2h (dvd_mul_right (2 : ℤ) h)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
    linarith
  have hprod_combine :
      (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
        (∏ p ∈ P_z, ∑ x ∈ T_exp, localPairWeight f h p x) ≤
      Real.exp (
        (∑ p ∈ P_z, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) +
        (∑ p ∈ P_z, 128 / (p : ℝ) ^ (2 : ℕ)) +
        (∑ p ∈ P_bad, 514 / (p : ℝ))) := by
    have hsplit_Pz :=
      (Finset.prod_filter_mul_prod_filter_not P_z (fun p : ℕ => (p : ℤ) ∣ 2 * h)
        (fun p => ∑ x ∈ T_exp, localPairWeight f h p x)).symm
    have hsplit_exp1 :=
      (Finset.sum_filter_add_sum_filter_not P_z (fun p : ℕ => (p : ℤ) ∣ 2 * h)
        (fun p => 2 * (|f.heckeEig p| - 1) / (p : ℝ))).symm
    have hsplit_exp2 :=
      (Finset.sum_filter_add_sum_filter_not P_z (fun p : ℕ => (p : ℤ) ∣ 2 * h)
        (fun p => 128 / (p : ℝ) ^ (2 : ℕ))).symm
    rw [hsplit_Pz, hsplit_exp1, hsplit_exp2]
    have hbad_prod :
        (∏ p ∈ P_bad, ∑ x ∈ T_exp, localPairWeight f h p x) ≤
          Real.exp (∑ p ∈ P_bad,
            (2 * (|f.heckeEig p| - 1) / (p : ℝ) +
              128 / (p : ℝ) ^ (2 : ℕ) + 514 / (p : ℝ))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀
        (fun p hp => Finset.sum_nonneg
          (fun x _ => localPairWeight_nonneg f h
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 x))
        (fun p hp => ?_)
      have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hd2h : (p : ℤ) ∣ 2 * h := (Finset.mem_filter.mp hp).2
      have hrew_bad :
          (∑ x ∈ T_exp, localPairWeight f h p x) =
            ∑ i ∈ Finset.range (U + 2), ∑ j ∈ Finset.range (U + 2),
              |f.heckeEig (p ^ i)| * |f.heckeEig (p ^ j)| / ((p : ℝ) ^ (max i j)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        unfold localPairWeight
        simp [hd2h]
      rw [hrew_bad]
      have hle_512 := hecke_two_var_bad_prime_le inp f hp_prime (U + 1)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hge_neg2 : -2 / (p : ℝ) ≤ 2 * (|f.heckeEig p| - 1) / (p : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg (f.heckeEig p)]) (le_of_lt hp_pos)
      have h128_nn : (0 : ℝ) ≤ 128 / (p : ℝ) ^ (2 : ℕ) := by positivity
      have h512_le :
          1 + 512 / (p : ℝ) ≤
            1 + (2 * (|f.heckeEig p| - 1) / (p : ℝ) +
              128 / (p : ℝ) ^ (2 : ℕ) + 514 / (p : ℝ)) := by
        have : 512 / (p : ℝ) = -2 / (p : ℝ) + 514 / (p : ℝ) := by ring
        linarith
      have hexp := Real.add_one_le_exp
        (2 * (|f.heckeEig p| - 1) / (p : ℝ) +
          128 / (p : ℝ) ^ (2 : ℕ) + 514 / (p : ℝ))
      linarith
    have hgood_prod :
        (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
          (∏ p ∈ P_good, ∑ x ∈ T_exp, localPairWeight f h p x) ≤
        Real.exp (∑ p ∈ P_good,
          (2 * (|f.heckeEig p| - 1) / (p : ℝ) + 128 / (p : ℝ) ^ (2 : ℕ))) := by
      rw [← Finset.prod_mul_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀
        (fun p hp => mul_nonneg (hP_good_pos p hp)
          (Finset.sum_nonneg (fun x _ =>
            localPairWeight_nonneg f h
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 x)))
        (fun p hp => ?_)
      have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hnd2h : ¬ ((p : ℤ) ∣ 2 * h) := (Finset.mem_filter.mp hp).2
      exact localPairWeight_good_sum_le inp f h hp_prime hnd2h U
    calc (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
          ((∏ p ∈ P_bad, ∑ x ∈ T_exp, localPairWeight f h p x) *
            (∏ p ∈ P_good, ∑ x ∈ T_exp, localPairWeight f h p x))
        = (∏ p ∈ P_bad, ∑ x ∈ T_exp, localPairWeight f h p x) *
            ((∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
              (∏ p ∈ P_good, ∑ x ∈ T_exp, localPairWeight f h p x)) := by ring
      _ ≤ Real.exp (∑ p ∈ P_bad,
            (2 * (|f.heckeEig p| - 1) / (p : ℝ) +
              128 / (p : ℝ) ^ (2 : ℕ) + 514 / (p : ℝ))) *
          Real.exp (∑ p ∈ P_good,
            (2 * (|f.heckeEig p| - 1) / (p : ℝ) + 128 / (p : ℝ) ^ (2 : ℕ))) :=
          mul_le_mul hbad_prod hgood_prod
            (mul_nonneg (Finset.prod_nonneg (fun p hp => hP_good_pos p hp))
              (Finset.prod_nonneg (fun p hp =>
                Finset.sum_nonneg (fun x _ =>
                  localPairWeight_nonneg f h
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 x))))
            (le_of_lt (Real.exp_pos _))
      _ = Real.exp (
            ((∑ p ∈ P_bad, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) +
              (∑ p ∈ P_good, 2 * (|f.heckeEig p| - 1) / (p : ℝ))) +
            ((∑ p ∈ P_bad, 128 / (p : ℝ) ^ (2 : ℕ)) +
              (∑ p ∈ P_good, 128 / (p : ℝ) ^ (2 : ℕ))) +
            (∑ p ∈ P_bad, 514 / (p : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          simp only [Finset.sum_add_distrib]
          ring
  refine le_trans hrough_strip (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans hgroup ?_
  have h1 :
      C_sieve * (N : ℝ) * (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
          (∑ ac ∈ Valid,
            ∏ p ∈ P_z, localPairWeight f h p (ac.1.factorization p, ac.2.factorization p)) ≤
        C_sieve * (N : ℝ) * (∏ p ∈ P_good, (1 - 2 / (p : ℝ))) *
          (∏ p ∈ P_z, ∑ x ∈ T_exp, localPairWeight f h p x) :=
    mul_le_mul_of_nonneg_left h2var_euler
      (mul_nonneg (mul_nonneg (le_of_lt hC_sieve) (le_of_lt hN_pos_real))
        (Finset.prod_nonneg (fun p hp => hP_good_pos p hp)))
  refine le_trans h1 ?_
  rw [mul_assoc (C_sieve * (N : ℝ))]
  exact mul_le_mul_of_nonneg_left hprod_combine (by positivity)

private lemma prop_D_3_good_exp_bound (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {N : ℕ} {h : ℤ} {C₁ C_M : ℝ} {N₀_sieve : ℕ}
    (hC₁ : 0 < C₁) (hC_M_ge1 : 1 ≤ C_M)
    (hCM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)| ≤ C_M)
    (hshift_z :
      (∑ p ∈ (Finset.Icc 1 ⌊sieveZ N⌋₊).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) +
          C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3))
    (hN_hi : (N : ℝ) ≤ (f.ℓ : ℝ) ^ (3 : ℕ))
    (hh_lo : 1 ≤ |h|)
    (hh_hi : |(h : ℝ)| ≤ (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ))
    (sc : SieveScaleData f.ℓ N
      (10000 * ((C₁ + C_M + (N₀_sieve : ℝ) + 100000) / etaParam ^ (2 : ℕ)))) :
    let z : ℝ := sieveZ N
    let P_z : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    let P_bad : Finset ℕ := P_z.filter (fun p : ℕ => (p : ℤ) ∣ 2 * h)
    let κ : ℝ := etaParam / 2
    4 * sieveR N +
      ((∑ p ∈ P_z, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) +
        (∑ p ∈ P_z, 128 / (p : ℝ) ^ (2 : ℕ)) +
        (∑ p ∈ P_bad, 514 / (p : ℝ))) ≤
      (384 + 514 * (C_M + 2) + κ ^ (2 : ℕ) * (Real.log 3 + C_M)) +
        Real.log (inp.L_ad_holo f) +
        Real.log (inp.L_ad_holo f) * (etaParam / 2) +
        Real.log (Real.log (f.ℓ : ℝ)) * ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40) := by
  intro z P_z P_bad κ
  have h_tangent := target4_selberg_smooth_pair_sieve.2.2.1
  have heta_pos : 0 < etaParam := by norm_num [etaParam]
  have heta_le1 : etaParam ≤ 1 := by norm_num [etaParam]
  have heta_sq_pos : 0 < etaParam ^ (2 : ℕ) := by positivity
  have heta_sq_le1 : etaParam ^ (2 : ℕ) ≤ 1 := by nlinarith
  set B_const : ℝ := (C₁ + C_M + (N₀_sieve : ℝ) + 100000) / etaParam ^ (2 : ℕ)
  set K₀ : ℝ := 10000 * B_const
  have hB_ge : C₁ + C_M + (N₀_sieve : ℝ) + 100000 ≤ B_const := by
    dsimp only [B_const]
    rw [le_div_iff₀ heta_sq_pos]
    have hsum_pos : 0 < C₁ + C_M + (N₀_sieve : ℝ) + 100000 := by positivity
    nlinarith
  have hK₀_40 : 40 ≤ K₀ := by
    dsimp only [K₀]
    have : (0 : ℝ) ≤ (N₀_sieve : ℝ) := Nat.cast_nonneg _
    linarith
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith [sc.hz_ge_two])
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    positivity
  have hκ_le1 : κ ≤ 1 := by
    dsimp only [κ]
    linarith
  have hE1 :
      (∑ p ∈ P_z, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) + κ * Real.log (inp.L_ad_holo f) +
          (1 + κ) * C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) +
          κ ^ (2 : ℕ) * Real.log (Real.log (f.ℓ : ℝ)) +
          κ ^ (2 : ℕ) * (Real.log 3 + C_M) := by
    have htan_sum :
        (∑ p ∈ P_z, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) ≤
          (1 + κ) * (∑ p ∈ P_z, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) +
            κ ^ (2 : ℕ) * (∑ p ∈ P_z, (1 : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp_prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have ht := (h_tangent |f.heckeEig p| κ (abs_nonneg _) hκ_pos).2.2
      rw [sq_abs] at ht
      have hκ_div : κ ^ (2 : ℕ) / (1 + κ) ≤ κ ^ (2 : ℕ) := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ κ ^ (2 : ℕ) := sq_nonneg _
        nlinarith
      have hnum :
          2 * (|f.heckeEig p| - 1) ≤
            (1 + κ) * (f.heckeEig p ^ (2 : ℕ) - 1) + κ ^ (2 : ℕ) := by
        linarith
      calc 2 * (|f.heckeEig p| - 1) / (p : ℝ)
          ≤ ((1 + κ) * (f.heckeEig p ^ (2 : ℕ) - 1) + κ ^ (2 : ℕ)) / (p : ℝ) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hp_pos)
        _ = (1 + κ) * ((f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) +
              κ ^ (2 : ℕ) * ((1 : ℝ) / (p : ℝ)) := by ring
    have hPz_eq1 : P_z = (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime :=
      Icc_two_filter_prime_eq ⌊z⌋₊
    have hPz_eq0 : P_z = (Finset.Ioc 0 ⌊z⌋₊).filter Nat.Prime := by
      rw [hPz_eq1, Icc_one_eq_Ioc_zero]
    have hshift_z' :
        (∑ p ∈ P_z, (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
          Real.log (inp.L_ad_holo f) +
            C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) := by
      rw [hPz_eq1]
      exact hshift_z
    have hlogℓ_pos : 0 < Real.log (f.ℓ : ℝ) := Real.log_pos (by linarith)
    have hmert_z :
        (∑ p ∈ P_z, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log (f.ℓ : ℝ)) + Real.log 3 + C_M := by
      rw [hPz_eq0]
      have hm := (abs_le.mp (hCM z sc.hz_ge_two)).2
      have hz_le_ℓ3 : z ≤ (f.ℓ : ℝ) ^ (3 : ℕ) := le_trans sc.hz_le_N hN_hi
      have hlog1 : Real.log z ≤ 3 * Real.log (f.ℓ : ℝ) := by
        have := Real.log_le_log (by linarith [sc.hz_ge_two]) hz_le_ℓ3
        rwa [Real.log_pow] at this
      have hlog2 := Real.log_le_log hlogz_pos hlog1
      rw [Real.log_mul (by norm_num) (ne_of_gt hlogℓ_pos)] at hlog2
      linarith
    have hmul1 := mul_le_mul_of_nonneg_left hshift_z' (by linarith : 0 ≤ 1 + κ)
    have hmul2 := mul_le_mul_of_nonneg_left hmert_z (sq_nonneg κ)
    linarith
  have hE2 : (∑ p ∈ P_z, 128 / (p : ℝ) ^ (2 : ℕ)) ≤ 384 := by
    have hrew :
        (∑ p ∈ P_z, 128 / (p : ℝ) ^ (2 : ℕ)) =
          128 * (∑ p ∈ P_z, (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hrew, show P_z = (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime from Icc_two_filter_prime_eq ⌊z⌋₊]
    have h1 := le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Icc 1 ⌊z⌋₊))
        (fun _ _ _ => by positivity))
      (sum_inv_sq_le_three ⌊z⌋₊)
    linarith
  set M_h : ℕ := (2 * h).natAbs
  have hMh_ge2 : 2 ≤ M_h := by
    have h1 : 1 ≤ h.natAbs := by
      have := Int.natCast_natAbs h
      omega
    have h2 : M_h = 2 * h.natAbs := by
      dsimp only [M_h]
      rw [Int.natAbs_mul]
      rfl
    omega
  have hE3 :
      (∑ p ∈ P_bad, 514 / (p : ℝ)) ≤
        514 * Real.log (Real.log (Real.log (M_h : ℝ) + 2)) + 514 * (C_M + 2) := by
    have hsub : P_bad ⊆ M_h.primeFactors := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hd2h : (p : ℤ) ∣ 2 * h := (Finset.mem_filter.mp hp).2
      have hd_nat : p ∣ M_h := Int.natCast_dvd.mp hd2h
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hd_nat, by omega⟩
    have hrew :
        (∑ p ∈ P_bad, 514 / (p : ℝ)) = 514 * (∑ p ∈ P_bad, (1 : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hrew]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun _ _ _ => by positivity)
    have h2 := sum_primeFactors_inv_le hMh_ge2 hCM
    linarith
  set JJ : ℝ := Real.log (Real.log (f.ℓ : ℝ))
  have hJJ_100 : 100 ≤ JJ := by
    have : (100 : ℝ) ≤ Real.exp 40 := by
      calc (100 : ℝ) ≤ (40 / ((4 : ℕ) : ℝ)) ^ (4 : ℕ) := by norm_num
        _ ≤ Real.exp 40 := pow_div_le_exp (by norm_num) 4 (by omega)
    exact le_trans this (le_trans (Real.exp_le_exp.mpr hK₀_40) sc.hJJ_ge)
  have hlogℓ_100 : 100 ≤ Real.log (f.ℓ : ℝ) := by
    have := Real.add_one_le_exp K₀
    have := Real.add_one_le_exp (Real.exp K₀)
    linarith [sc.hlog_ℓ, hK₀_40]
  have hslack :
      4 * sieveR N +
        (1 + κ) * C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) +
        514 * Real.log (Real.log (Real.log (M_h : ℝ) + 2)) ≤
      (etaParam ^ (2 : ℕ) / 40) * JJ := by
    have h4R : 4 * sieveR N ≤ (etaParam ^ (2 : ℕ) / 80) * JJ := by
      have h1 : sieveR N ≤ (256 / K₀) * JJ := by
        calc sieveR N ≤ (128 / K₀) * sieveJ N := sc.hR_le_div
          _ ≤ (128 / K₀) * (2 * JJ) :=
              mul_le_mul_of_nonneg_left sc.hJ_le_JJ (by positivity)
          _ = (256 / K₀) * JJ := by ring
      have hK_ge : 81920 / etaParam ^ (2 : ℕ) ≤ K₀ := by
        dsimp only [K₀, B_const]
        have hnum_pos : 0 < C₁ + C_M + (N₀_sieve : ℝ) := by positivity
        have : 81920 ≤ 10000 * (C₁ + C_M + (N₀_sieve : ℝ) + 100000) := by linarith
        calc 81920 / etaParam ^ (2 : ℕ)
            ≤ (10000 * (C₁ + C_M + (N₀_sieve : ℝ) + 100000)) / etaParam ^ (2 : ℕ) :=
              div_le_div_of_nonneg_right this (le_of_lt heta_sq_pos)
          _ = 10000 * ((C₁ + C_M + (N₀_sieve : ℝ) + 100000) / etaParam ^ (2 : ℕ)) := by ring
      have hdiv : 1024 / K₀ ≤ etaParam ^ (2 : ℕ) / 80 := by
        rw [div_le_iff₀ (by linarith : 0 < K₀)]
        have : 81920 ≤ K₀ * etaParam ^ (2 : ℕ) :=
          (div_le_iff₀ heta_sq_pos).mp hK_ge
        linarith
      calc 4 * sieveR N ≤ 4 * ((256 / K₀) * JJ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (1024 / K₀) * JJ := by ring
        _ ≤ (etaParam ^ (2 : ℕ) / 80) * JJ := mul_le_mul_of_nonneg_right hdiv (by linarith)
    have htriple1 :
        Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) ≤ 8 * Real.sqrt JJ := by
      have ht := triple_log_two_le_two_triple_log hlogℓ_100 hJJ_100
      have h1 : Real.log (JJ + 3) ≤ Real.log (4 * JJ) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 := log_le_two_sqrt (by positivity : 0 < 4 * JJ)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = (2 : ℝ) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      linarith
    have htriple2 :
        Real.log (Real.log (Real.log (M_h : ℝ) + 2)) ≤ 4 * Real.sqrt JJ := by
      have hMh_cast : (M_h : ℝ) = 2 * |(h : ℝ)| := by
        have h2 : M_h = 2 * h.natAbs := by
          dsimp only [M_h]
          rw [Int.natAbs_mul]
          rfl
        rw [h2, Nat.cast_mul, Nat.cast_ofNat]
        congr 1
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hMh_le : (M_h : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ (3 : ℕ) := by
        rw [hMh_cast]
        have hsq_nn : 0 ≤ (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ) := sq_nonneg _
        have h3 : 2 * (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ) ≤ (Real.log (f.ℓ : ℝ)) ^ (3 : ℕ) := by
          calc 2 * (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ)
              ≤ Real.log (f.ℓ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ) :=
                mul_le_mul_of_nonneg_right (by linarith) hsq_nn
            _ = (Real.log (f.ℓ : ℝ)) ^ (3 : ℕ) := by ring
        linarith
      have hlogMh_pos : 0 < Real.log (M_h : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < M_h by omega))
      have hlogMh_le : Real.log (M_h : ℝ) + 2 ≤ 4 * JJ := by
        have h1 : Real.log (M_h : ℝ) ≤ 3 * JJ := by
          have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hMh_le
          rw [Real.log_pow] at this
          push_cast at this
          exact this
        linarith
      have hlogY_pos : 0 < Real.log (Real.log (M_h : ℝ) + 2) :=
        Real.log_pos (by linarith)
      have h1 : Real.log (Real.log (M_h : ℝ) + 2) ≤ 4 * JJ :=
        le_trans (Real.log_le_log (by linarith) hlogMh_le) (log_le_self_of_pos (by linarith))
      have h2 := Real.log_le_log hlogY_pos h1
      have h3 := log_le_two_sqrt (by positivity : 0 < 4 * JJ)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = (2 : ℝ) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]] at h3
      linarith
    have hsqrtJJ_ge : K₀ / 2 ≤ Real.sqrt JJ := by
      have hsq : (K₀ / ((2 : ℕ) : ℝ)) ^ (2 : ℕ) ≤ JJ :=
        le_trans (pow_div_le_exp (by linarith) 2 (by omega)) sc.hJJ_ge
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith)] at h1
      simpa using h1
    have hcoef_le : 16 * C₁ + 2056 ≤ (etaParam ^ (2 : ℕ) / 80) * Real.sqrt JJ := by
      have hK_eta :
          (etaParam ^ (2 : ℕ) / 160) * K₀ =
            62.5 * (C₁ + C_M + (N₀_sieve : ℝ) + 100000) := by
        have hne : etaParam ^ (2 : ℕ) ≠ 0 := ne_of_gt heta_sq_pos
        dsimp only [K₀, B_const]
        calc (etaParam ^ (2 : ℕ) / 160) *
              (10000 * ((C₁ + C_M + (N₀_sieve : ℝ) + 100000) / etaParam ^ (2 : ℕ)))
            = 62.5 * (C₁ + C_M + (N₀_sieve : ℝ) + 100000) *
                (etaParam ^ (2 : ℕ) / etaParam ^ (2 : ℕ)) := by ring
          _ = 62.5 * (C₁ + C_M + (N₀_sieve : ℝ) + 100000) := by rw [div_self hne, mul_one]
      have hle_sqrt : (etaParam ^ (2 : ℕ) / 160) * K₀ ≤ (etaParam ^ (2 : ℕ) / 80) * Real.sqrt JJ := by
        calc (etaParam ^ (2 : ℕ) / 160) * K₀
            = (etaParam ^ (2 : ℕ) / 80) * (K₀ / 2) := by ring
          _ ≤ (etaParam ^ (2 : ℕ) / 80) * Real.sqrt JJ :=
              mul_le_mul_of_nonneg_left hsqrtJJ_ge (by positivity)
      have : (0 : ℝ) ≤ (N₀_sieve : ℝ) := Nat.cast_nonneg _
      linarith
    have htriples_le :
        (1 + κ) * C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) +
          514 * Real.log (Real.log (Real.log (M_h : ℝ) + 2)) ≤
        (etaParam ^ (2 : ℕ) / 80) * JJ := by
      have h1k : 1 + κ ≤ 2 := by linarith
      have h1 :
          (1 + κ) * C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) ≤
            16 * C₁ * Real.sqrt JJ := by
        have hT_nn : 0 ≤ Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) := by
          have : 1 ≤ Real.log (2 * (f.ℓ : ℝ)) + 3 := by
            have : 0 < Real.log (2 * (f.ℓ : ℝ)) := Real.log_pos (by linarith)
            linarith
          have : 1 ≤ Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3 := by
            have := Real.log_nonneg this
            linarith
          exact Real.log_nonneg this
        calc (1 + κ) * C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3)
            ≤ (2 * C₁) * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1k (le_of_lt hC₁)) hT_nn
          _ ≤ (2 * C₁) * (8 * Real.sqrt JJ) :=
              mul_le_mul_of_nonneg_left htriple1 (by positivity)
          _ = 16 * C₁ * Real.sqrt JJ := by ring
      have h2 :
          514 * Real.log (Real.log (Real.log (M_h : ℝ) + 2)) ≤ 2056 * Real.sqrt JJ := by
        linarith
      have h3 := mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg JJ)
      rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at h3
      linarith
    linarith
  dsimp only [κ] at hE1 hslack ⊢
  linarith

/-- **Appendix D.3 (`eq. (9.9)`, shifted-convolution sieve bound for holomorphic cusp forms):**
    When `L = L(1, ad f) < (log ℓ)^{-η}`, `ℓ^{1/5} ≤ N ≤ ℓ^3`, and `1 ≤ |h| ≤ (log ℓ)^2`,
    combining Rankin's trick (`a(n) > N^{1/8}`), rough-part stripping, `target4`'s smooth-pair
    Selberg sieve, the 2-variable Euler product over `z`-smooth pairs `(a, c)` with `gcd(a, c) ∣ h`,
    and `2(|x| - 1) ≤ (1 + κ)(x² - 1) + κ²/(1 + κ)` at `κ = η / 2` yields the explicit
    small-adjoint bound entering `HoloRepData.regime3_small_L`. -/
theorem prop_D_3_holo_shifted_conv_tight (inp : PublishedAutomorphicInputs) :
    ∃ (L₀ : ℕ) (C : ℝ), 6 ≤ L₀ ∧ 0 < C ∧
      ∀ (f : HoloHeckeCuspForm) (N : ℕ) (h : ℤ),
        L₀ ≤ f.ℓ →
        inp.L_ad_holo f < (Real.log (f.ℓ : ℝ)) ^ (-etaParam) →
        (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) →
        (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 →
        1 ≤ |h| →
        (|h| : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ 2 →
        (1 / ((N : ℝ) * inp.L_ad_holo f)) *
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
            |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| ≤
          C * (inp.L_ad_holo f ^ (etaParam / 2) *
                (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 40) +
              (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5)) := by
  rcases holo_prime_sum_shift inp with ⟨L₀_shift, C₁, hL₀_shift, hC₁, h_shift⟩
  rcases target4_selberg_smooth_pair_sieve.2.1 with ⟨N₀_sieve, C_sieve, hC_sieve, h_sieve⟩
  rcases Mertens.sum_prime_div_eq_log_log with ⟨C_M_raw, hC_M_raw⟩
  let C_M : ℝ := max 1 C_M_raw
  have hC_M_ge1 : 1 ≤ C_M := le_max_left _ _
  have hCM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)| ≤ C_M :=
    fun x hx => le_trans (hC_M_raw x hx) (le_max_right _ _)
  have heta_pos : 0 < etaParam := by norm_num [etaParam]
  have heta_le1 : etaParam ≤ 1 := by norm_num [etaParam]
  have heta_sq_pos : 0 < etaParam ^ (2 : ℕ) := by positivity
  have heta_sq_le1 : etaParam ^ (2 : ℕ) ≤ 1 := by nlinarith
  let B_const : ℝ := (C₁ + C_M + (N₀_sieve : ℝ) + 100000) / etaParam ^ (2 : ℕ)
  let K₀ : ℝ := 10000 * B_const
  let L_real : ℝ := Real.exp (5 * Real.exp (Real.exp K₀))
  let L₀ : ℕ := max L₀_shift ⌈L_real⌉₊
  let κ : ℝ := etaParam / 2
  let C_good : ℝ := C_sieve * Real.exp (384 + 514 * (C_M + 2) + κ ^ (2 : ℕ) * (Real.log 3 + C_M))
  let C : ℝ := max 1 C_good
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L₀, C, le_trans hL₀_shift (le_max_left _ _), hC_pos, ?_⟩
  intro f N h hℓ _hL_small hN_lo hN_hi hh_lo hh_hi
  have hℓ_shift : L₀_shift ≤ f.ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_exp : L_real ≤ (f.ℓ : ℝ) := by
    have h1 : L_real ≤ (⌈L_real⌉₊ : ℝ) := Nat.le_ceil L_real
    have h2 : (⌈L_real⌉₊ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast le_max_right L₀_shift ⌈L_real⌉₊
    have h3 : (L₀ : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hB_ge : C₁ + C_M + (N₀_sieve : ℝ) + 100000 ≤ B_const := by
    dsimp only [B_const]
    rw [le_div_iff₀ heta_sq_pos]
    have hsum_pos : 0 < C₁ + C_M + (N₀_sieve : ℝ) + 100000 := by positivity
    nlinarith
  have hK₀_40 : 40 ≤ K₀ := by
    dsimp only [K₀]
    linarith
  have sc := get_sieve_scales hK₀_40 hℓ_exp hN_lo hN_hi
  have hℓ6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
  have hℓ_pos : (0 : ℝ) < (f.ℓ : ℝ) := by linarith
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hN_pos_real : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hℓ_pos _) hN_lo
  have hlogN_ge_K₀ : K₀ ≤ Real.log (N : ℝ) := by
    have h1 := Real.add_one_le_exp K₀
    have h2 := Real.add_one_le_exp (Real.exp K₀)
    linarith [sc.hlog_N]
  have hN₀_le_N : N₀_sieve ≤ N := by
    have h1 : (N₀_sieve : ℝ) ≤ Real.log (N : ℝ) := by
      dsimp only [K₀] at hlogN_ge_K₀
      linarith
    have h2 : Real.log (N : ℝ) ≤ (N : ℝ) := log_le_self_of_pos hN_pos_real
    exact_mod_cast le_trans h1 h2
  have hlogℓ_le_5logN : Real.log (f.ℓ : ℝ) ≤ 5 * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hℓ_pos _) hN_lo
    rw [Real.log_rpow hℓ_pos] at h1
    linarith
  have hh_le_logN3 : |(h : ℝ)| ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) := by
    have h1 : (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ) ≤ 25 * (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      have hlogℓ_nn : 0 ≤ Real.log (f.ℓ : ℝ) := le_of_lt (Real.log_pos (by linarith))
      nlinarith
    have h2 : 25 * (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) := by
      have : (25 : ℝ) ≤ Real.log (N : ℝ) := by linarith
      nlinarith
    linarith
  have hh_le_N_int : |h| ≤ (N : ℤ) := by
    have hcube : (Real.log (N : ℝ) / ((3 : ℕ) : ℝ)) ^ (3 : ℕ) ≤ (N : ℝ) := by
      have hexpN : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log hN_pos_real
      conv_rhs => rw [← hexpN]
      exact pow_div_le_exp (by linarith) 3 (by omega)
    have h25 : 25 * (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log (N : ℝ) / ((3 : ℕ) : ℝ)) ^ (3 : ℕ) := by
      have hbig : (675 : ℝ) ≤ Real.log (N : ℝ) := by
        dsimp only [K₀] at hlogN_ge_K₀
        linarith
      have h1 : 25 * (Real.log (N : ℝ)) ^ (2 : ℕ) * 27 ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) := by
        nlinarith
      linarith [show (Real.log (N : ℝ) / ((3 : ℕ) : ℝ)) ^ (3 : ℕ) =
        (Real.log (N : ℝ)) ^ (3 : ℕ) / 27 by norm_num; ring]
    have h1 : (Real.log (f.ℓ : ℝ)) ^ (2 : ℕ) ≤ 25 * (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      have hlogℓ_nn : 0 ≤ Real.log (f.ℓ : ℝ) := le_of_lt (Real.log_pos (by linarith))
      nlinarith
    have hreal : ((|h| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.mp hreal
  set z : ℝ := sieveZ N
  set S : Finset ℕ := (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h)
  let P₁ : ℕ → Prop := fun n => (largestSmoothDivisor z n : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8)
  let P₂ : ℕ → Prop :=
    fun n => (largestSmoothDivisor z ((n : ℤ) + h).toNat : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8)
  set S_good := S.filter (fun n => P₁ n ∧ P₂ n)
  set S_bad1 := S.filter (fun n => ¬ P₁ n)
  set S_bad2 := S.filter (fun n => ¬ P₂ n)
  let term : ℕ → ℝ := fun n => |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat|
  have hS_split :
      (∑ n ∈ S, term n) ≤ (∑ n ∈ S_good, term n) + (∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n) := by
    rw [show ∑ n ∈ S_good, term n = ∑ n ∈ S, if P₁ n ∧ P₂ n then term n else 0 from
          Finset.sum_filter _ _,
        show ∑ n ∈ S_bad1, term n = ∑ n ∈ S, if ¬ P₁ n then term n else 0 from
          Finset.sum_filter _ _,
        show ∑ n ∈ S_bad2, term n = ∑ n ∈ S, if ¬ P₂ n then term n else 0 from
          Finset.sum_filter _ _,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hnn : 0 ≤ term n := abs_nonneg _
    by_cases h1 : P₁ n <;> by_cases h2 : P₂ n <;> simp [h1, h2, hnn]
  have h_shift_3N :
      (∑ p ∈ (Finset.Icc 1 (3 * N)).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) +
          C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) := by
    have hv_lo : sieveZ N ≤ ((3 * N : ℕ) : ℝ) := by
      push_cast
      linarith [sc.hz_le_N]
    have hv_hi : ((3 * N : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      push_cast
      rfl
    have hraw := h_shift f N ((3 * N : ℕ) : ℝ) hℓ_shift hN_lo hN_hi hv_lo hv_hi
    rwa [Nat.floor_natCast] at hraw
  have hK₀_big1 : 10000 * (C₁ + C_M + 100000) ≤ K₀ := by
    dsimp only [K₀]
    have : (0 : ℝ) ≤ (N₀_sieve : ℝ) := Nat.cast_nonneg _
    nlinarith [hB_ge]
  have hM_τ_bound :=
    rankin_moment_bound inp f hC₁ hC_M_ge1 h_shift_3N hCM hK₀_40 sc hK₀_big1
  have hbad_total :
      (1 / ((N : ℝ) * inp.L_ad_holo f)) * ((∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n)) ≤
        (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) :=
    prop_D_3_bad_bound inp f hK₀_40 sc hN_pos_real hlogN_ge_K₀ hh_le_N_int hM_τ_bound
  have hstep1 :=
    prop_D_3_good_sieve_euler inp f hC_sieve h_sieve hK₀_40 sc hN_pos_real hlogN_ge_K₀
      hN₀_le_N hh_lo hh_le_logN3 hh_le_N_int
  have hshift_z :
      (∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
          (f.heckeEig p ^ (2 : ℕ) - 1) / (p : ℝ)) ≤
        Real.log (inp.L_ad_holo f) +
          C₁ * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3) :=
    h_shift f N z hℓ_shift hN_lo hN_hi (le_refl z) (by linarith [sc.hz_le_N])
  have hexp_le :=
    prop_D_3_good_exp_bound inp f hC₁ hC_M_ge1 hCM hshift_z hN_hi hh_lo hh_hi sc
  have hlogℓ_pos : 0 < Real.log (f.ℓ : ℝ) := Real.log_pos (by linarith)
  have hgood_total :
      (1 / ((N : ℝ) * inp.L_ad_holo f)) * (∑ n ∈ S_good, term n) ≤
        C_good * (inp.L_ad_holo f ^ (etaParam / 2) *
          (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40)) := by
    set P_z : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    set P_bad : Finset ℕ := P_z.filter (fun p : ℕ => (p : ℤ) ∣ 2 * h)
    calc (1 / ((N : ℝ) * inp.L_ad_holo f)) * (∑ n ∈ S_good, term n)
        ≤ (1 / ((N : ℝ) * inp.L_ad_holo f)) *
            (C_sieve * (N : ℝ) *
              Real.exp (4 * sieveR N +
                ((∑ p ∈ P_z, 2 * (|f.heckeEig p| - 1) / (p : ℝ)) +
                  (∑ p ∈ P_z, 128 / (p : ℝ) ^ (2 : ℕ)) +
                  (∑ p ∈ P_bad, 514 / (p : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans hstep1 (le_of_eq ?_)
          dsimp only [P_z, P_bad, z]
          rw [Real.exp_add (4 * sieveR N)]
          ring
      _ ≤ (1 / ((N : ℝ) * inp.L_ad_holo f)) *
            (C_sieve * (N : ℝ) *
              Real.exp ((384 + 514 * (C_M + 2) + κ ^ (2 : ℕ) * (Real.log 3 + C_M)) +
                Real.log (inp.L_ad_holo f) +
                Real.log (inp.L_ad_holo f) * (etaParam / 2) +
                Real.log (Real.log (f.ℓ : ℝ)) *
                  ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
            (by positivity)
      _ = C_good * (inp.L_ad_holo f ^ (etaParam / 2) *
            (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hL_pos,
            ← Real.rpow_def_of_pos hL_pos, ← Real.rpow_def_of_pos hlogℓ_pos]
          dsimp only [C_good]
          field_simp [ne_of_gt hN_pos_real, ne_of_gt hL_pos]
  have h1_le_C : 1 ≤ C := le_max_left _ _
  have hCg_le_C : C_good ≤ C := le_max_right _ _
  have hprod1_nn :
      0 ≤ inp.L_ad_holo f ^ (etaParam / 2) *
        (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40) := by
    positivity
  have hprod2_nn : 0 ≤ (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) :=
    Real.rpow_nonneg (le_of_lt hlogℓ_pos) _
  calc (1 / ((N : ℝ) * inp.L_ad_holo f)) * (∑ n ∈ S, term n)
      ≤ (1 / ((N : ℝ) * inp.L_ad_holo f)) *
          ((∑ n ∈ S_good, term n) + ((∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (1 / ((N : ℝ) * inp.L_ad_holo f)) * (∑ n ∈ S_good, term n) +
          (1 / ((N : ℝ) * inp.L_ad_holo f)) * ((∑ n ∈ S_bad1, term n) + (∑ n ∈ S_bad2, term n)) :=
        mul_add _ _ _
    _ ≤ C_good * (inp.L_ad_holo f ^ (etaParam / 2) *
          (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40)) +
        1 * (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) := by
        linarith
    _ ≤ C * (inp.L_ad_holo f ^ (etaParam / 2) *
          (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40)) +
        C * (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) :=
        add_le_add (mul_le_mul_of_nonneg_right hCg_le_C hprod1_nn)
          (mul_le_mul_of_nonneg_right h1_le_C hprod2_nn)
    _ = C * (inp.L_ad_holo f ^ (etaParam / 2) *
          (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ (2 : ℕ) + etaParam ^ (2 : ℕ) / 40) +
        (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5)) := by ring

theorem prop_D_3_holo_shifted_conv (inp : PublishedAutomorphicInputs) :
    ∃ (L₀ : ℕ) (C : ℝ), 6 ≤ L₀ ∧ 0 < C ∧
      ∀ (f : HoloHeckeCuspForm) (N : ℕ) (h : ℤ),
        L₀ ≤ f.ℓ →
        inp.L_ad_holo f < (Real.log (f.ℓ : ℝ)) ^ (-etaParam) →
        (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) →
        (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 →
        1 ≤ |h| →
        (|h| : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ 2 →
        (1 / ((N : ℝ) * inp.L_ad_holo f)) *
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
            |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| ≤
          C * (inp.L_ad_holo f ^ (etaParam / 2) *
                (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) +
              (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3)) := by
  obtain ⟨L₀, C, hL₀, hC, htight⟩ := prop_D_3_holo_shifted_conv_tight inp
  refine ⟨L₀, C, hL₀, hC, fun f N h hℓ hL hN1 hN2 hh1 hh2 => ?_⟩
  have h1 := htight f N h hℓ hL hN1 hN2 hh1 hh2
  have hlog1 : 1 ≤ Real.log (f.ℓ : ℝ) := by
    have h6 : (6 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast f.hℓ
    have he : Real.exp 1 ≤ (f.ℓ : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hL_nn : 0 ≤ inp.L_ad_holo f ^ (etaParam / 2) := Real.rpow_nonneg (inp.L_ad_holo_pos f).le _
  have hr1 : (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 40) ≤
      (Real.log (f.ℓ : ℝ)) ^ ((etaParam / 2) ^ 2 + etaParam ^ 2 / 20) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by have : 0 ≤ etaParam ^ 2 := sq_nonneg _; linarith)
  have hr2 : (Real.log (f.ℓ : ℝ)) ^ (-(2 : ℝ) / 5) ≤ (Real.log (f.ℓ : ℝ)) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hr1 hL_nn) hr2) hC.le)

end EffectiveQUE.RealObjects.HoloSieveEngine
