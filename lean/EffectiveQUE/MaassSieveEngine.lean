-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
public import EffectiveQUE.SelbergSieve
public import EffectiveQUE.Mertens
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 6 Proposition 6.2 & Section 7 Lemma 7.1 (Eq. (C.6)): Maass Shifted-Convolution & Euler Bound

Proves this paper's own arithmetic deductions for Hecke–Maass forms from the published/posted
inputs `[Tho26, Prop 3.4 & eq (2.19)]` and Kim–Sarnak `|λ_φ(m)| ≤ C m^{1/8}`:
1. **Proposition 6.2 (`eq. (6.2)`):** Converts `[Tho26, Prop 3.4]`'s `(log N)^{-G(x_N) + ε}` and
   `[Tho26, eq (2.19)]` via the tangent inequality `3 G(x) ≥ 1 - (1 + κ)^{-3} - 3 κ x` from
   `target4_selberg_smooth_pair_sieve` into the uniform bound
   `Z ≤ C_Z * (L^κ * (log t)^{κ - (1 - (1 + κ)^{-3})/3 + η²/80} + (log t)^{-2})` for `0 < κ ≤ 1/3`.
2. **Lemma 7.1 (`eq. (C.6)`):** Proves the finite positive Euler product inequality
   `∑_{1 ≤ n ≤ X} g(n) / n ≤ ∏_{p ≤ X} (∑_{a=0}^{⌊log_2 X⌋} g(p^a) / p^a)` for any nonnegative
   multiplicative function `g`, and applies it to `λ_φ(n)²` to yield
   `∑_{1 ≤ n ≤ ⌊t^3⌋₊} λ_φ(n)² / n ≤ C * L * log t` (exact `L`-cancellation in cusp escape!).
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.MaassSieveEngine

open scoped BigOperators
open EffectiveQUE

/-- Finite positive Euler product upper bound for any nonnegative multiplicative function
    `g : ℕ → ℝ` (`g 1 = 1`, `g (m * n) = g m * g n` on coprime `m, n`):
    `∑_{n ∈ Icc 1 X} g n / n ≤ ∏_{p ∈ primes ≤ X} (∑_{a ∈ range (X + 1)} g (p^a) / p^a)`. -/
theorem multiplicative_sum_le_euler_prod
    (g : ℕ → ℝ) (hg_nn : ∀ n, 0 ≤ g n) (hg_one : g 1 = 1)
    (hg_mul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, g n / (n : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        ∑ a ∈ Finset.range (X + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ) := by
  let P : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime
  let F : ℕ → Finset ℕ := fun _ => Finset.range (X + 1)
  rw [Finset.prod_sum]
  -- Embed each `n ∈ Icc 1 X` into `P.pi F` via `p ↦ n.factorization p`
  let emb : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
  have hemb_mem : ∀ n ∈ Finset.Icc 1 X, emb n ∈ P.pi F := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpow_le : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hp_prime.one_lt
    dsimp [emb]; omega
  have hemb_val : ∀ n ∈ Finset.Icc 1 X,
      (∏ p ∈ P.attach, g (p.1 ^ emb n p.1 p.2) / ((p.1 ^ emb n p.1 p.2 : ℕ) : ℝ)) =
        g n / (n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hsupp : n.primeFactors ⊆ P := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact ⟨⟨hp_prime.one_le, le_trans (Nat.le_of_dvd hn_pos hp_dvd) hn_le⟩, hp_prime⟩
    have hprod_eq : ∏ p ∈ P, p ^ (n.factorization p) = n := by
      rw [← Finset.prod_subset hsupp (fun p _ hp => by
        have hz : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
        simp [hz])]
      exact Nat.prod_factorization_pow_eq_self hn_pos.ne'
    have hg_prod : ∏ p ∈ P, g (p ^ (n.factorization p)) = g n := by
      have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          ∏ p ∈ S, g (p ^ (n.factorization p)) = g (∏ p ∈ S, p ^ (n.factorization p)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [hg_one]
        | @insert p s hps ih =>
          intro hS
          rw [Finset.prod_insert hps, Finset.prod_insert hps, ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]
          symm
          apply hg_mul
          refine Nat.Coprime.prod_right fun q hq => ?_
          apply Nat.Coprime.pow
          have hp_pr : p.Prime := hS p (Finset.mem_insert_self p s)
          have hq_pr : q.Prime := hS q (Finset.mem_insert_of_mem hq)
          have hne : p ≠ q := fun heq => hps (heq ▸ hq)
          exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
      rw [hcop P (fun p hp => (Finset.mem_filter.mp hp).2), hprod_eq]
    rw [Finset.prod_div_distrib]
    have hnum : (∏ p ∈ P.attach, g (p.1 ^ emb n p.1 p.2)) = g n := by
      simpa [emb] using (Finset.prod_attach P (fun p => g (p ^ n.factorization p))).trans hg_prod
    have hden : (∏ p ∈ P.attach, ((p.1 ^ emb n p.1 p.2 : ℕ) : ℝ)) = (n : ℝ) := by
      have h1 : (∏ p ∈ P.attach, ((p.1 ^ emb n p.1 p.2 : ℕ) : ℝ)) =
          ((∏ p ∈ P, p ^ n.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        exact Finset.prod_attach P (fun p => ((p ^ n.factorization p : ℕ) : ℝ))
      rw [h1, hprod_eq]
    rw [hnum, hden]
  have hemb_inj : Set.InjOn emb (Finset.Icc 1 X : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1_pos : 0 < n₁ := (Finset.mem_Icc.mp hn₁).1
    have h1_le : n₁ ≤ X := (Finset.mem_Icc.mp hn₁).2
    have h2_pos : 0 < n₂ := (Finset.mem_Icc.mp hn₂).1
    have h2_le : n₂ ≤ X := (Finset.mem_Icc.mp hn₂).2
    have hprod : ∀ n, 1 ≤ n → n ≤ X → ∏ p ∈ P, p ^ (n.factorization p) = n := by
      intro n hnp hnl
      have hsupp : n.primeFactors ⊆ P := fun p hp => by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          le_trans (Nat.le_of_dvd hnp (Nat.dvd_of_mem_primeFactors hp)) hnl⟩,
          Nat.prime_of_mem_primeFactors hp⟩
      rw [← Finset.prod_subset hsupp (fun p _ hp => by
        have hz : n.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
        simp [hz])]
      exact Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [← hprod n₁ h1_pos h1_le, ← hprod n₂ h2_pos h2_le]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hval : emb n₁ p hp = emb n₂ p hp := by
      have := congr_fun (congr_fun heq p) hp
      exact this
    simp only [emb] at hval
    rw [hval]
  calc (∑ n ∈ Finset.Icc 1 X, g n / (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 X,
          ∏ p ∈ P.attach, g (p.1 ^ emb n p.1 p.2) / ((p.1 ^ emb n p.1 p.2 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun n hn => (hemb_val n hn).symm
    _ = ∑ f ∈ (Finset.Icc 1 X).image emb,
          ∏ p ∈ P.attach, g (p.1 ^ f p.1 p.2) / ((p.1 ^ f p.1 p.2 : ℕ) : ℝ) := by
        rw [Finset.sum_image (fun n₁ hn₁ n₂ hn₂ h => hemb_inj hn₁ hn₂ h)]
    _ ≤ ∑ f ∈ P.pi F,
          ∏ p ∈ P.attach, g (p.1 ^ f p.1 p.2) / ((p.1 ^ f p.1 p.2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
          exact hemb_mem n hn
        · intro f _ _
          exact Finset.prod_nonneg fun p _ => div_nonneg (hg_nn _) (Nat.cast_nonneg _)

/-- Elementary prime-power tail bound `∑_{a ≥ 2} p^{a/4} / p^a ≤ 4 / p^{3/2}` for every prime `p ≥ 2`
    (used for the Kim–Sarnak `|λ_φ(p^a)| ≤ C p^{a/8}` higher-prime-power Euler factor). -/
lemma prime_power_tail_le (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    (∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a),
      ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ)) ≤ 4 / ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set r : ℝ := (p : ℝ) ^ (-(3 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_lt_one : r < 1 := by
    have h1 : (1 : ℝ) < (p : ℝ) := by linarith
    have : r < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
    simpa using this
  have hterm : ∀ a : ℕ, ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ) = r ^ a := by
    intro a
    rw [Nat.cast_pow, ← div_pow]
    congr 1
    rw [div_eq_mul_inv, show ((p : ℝ))⁻¹ = (p : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hp_pos]
    dsimp [r]; congr 1; norm_num
  have hsum_eq : (∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a),
      ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ)) ≤
      r ^ 2 / (1 - r) := by
    have h1 : (∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a), r ^ a) ≤
        ∑ a ∈ Finset.range (K + 1), r ^ (a + 2) := by
      have hsub : (Finset.range (K + 1)).filter (fun a => 2 ≤ a) ⊆
          (Finset.range (K + 1)).image (fun b => b + 2) := by
        intro a ha
        rw [Finset.mem_filter, Finset.mem_range] at ha
        rw [Finset.mem_image]
        exact ⟨a - 2, Finset.mem_range.mpr (by omega), by omega⟩
      calc (∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a), r ^ a)
          ≤ ∑ a ∈ (Finset.range (K + 1)).image (fun b => b + 2), r ^ a :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr_pos.le _)
        _ = ∑ b ∈ Finset.range (K + 1), r ^ (b + 2) := by
            rw [Finset.sum_image (fun x _ y _ h => by omega)]
    have h2 : ∑ b ∈ Finset.range (K + 1), r ^ (b + 2) =
        r ^ 2 * ∑ b ∈ Finset.range (K + 1), r ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [pow_add, mul_comm]
    have hgeom : ∑ b ∈ Finset.range (K + 1), r ^ b ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt_one.ne]
      have hsub_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
      have hrew : (r ^ (K + 1) - 1) / (r - 1) = (1 - r ^ (K + 1)) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne
        have hne2 : 1 - r ≠ 0 := hsub_pos.ne'
        field_simp [hne1, hne2]; ring
      rw [hrew]
      have hpow_nn : 0 ≤ r ^ (K + 1) := pow_nonneg hr_pos.le _
      exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
    calc (∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a),
            ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ))
        = ∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a), r ^ a :=
          Finset.sum_congr rfl fun a _ => hterm a
      _ ≤ r ^ 2 * ∑ b ∈ Finset.range (K + 1), r ^ b := h1.trans_eq h2
      _ ≤ r ^ 2 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (sq_nonneg r)
      _ = r ^ 2 / (1 - r) := by ring
  -- Bound `r^2 = p^{-3/2}` and `1 - r ≥ 1/4` (since `p ≥ 2` implies `r = p^{-3/4} ≤ 2^{-3/4} ≤ 3/4`)
  have hr2 : r ^ 2 = ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      show -(3 : ℝ) / 4 * (2 : ℕ) = -((3 : ℝ) / 2) by push_cast; ring,
      Real.rpow_neg hp_pos.le]
  have hr_le : r ≤ 3 / 4 := by
    have h4 : r ^ (4 : ℕ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) := by
      have hr4 : r ^ (4 : ℕ) = ((p : ℝ) ^ (3 : ℕ))⁻¹ := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show -(3 : ℝ) / 4 * (4 : ℕ) = -((3 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hp_pos.le, Real.rpow_natCast]
      rw [hr4]
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (p : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hp2 3
      have h1 : ((p : ℝ) ^ (3 : ℕ))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp3
      linarith [show (8 : ℝ)⁻¹ ≤ (3 / 4 : ℝ) ^ (4 : ℕ) by norm_num]
    by_contra hlt
    push Not at hlt
    have : (3 / 4 : ℝ) ^ (4 : ℕ) < r ^ (4 : ℕ) := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hden : (1 : ℝ) / 4 ≤ 1 - r := by linarith
  calc (∑ a ∈ (Finset.range (K + 1)).filter (fun a => 2 ≤ a),
          ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ))
      ≤ r ^ 2 / (1 - r) := hsum_eq
    _ ≤ r ^ 2 / (1 / 4) := div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) hden
    _ = 4 * r ^ 2 := by ring
    _ = 4 / (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [hr2, ← div_eq_mul_inv]

/-- **Proposition 6.2 (Shifted-convolution exponent conversion, eq. (6.2)):**
    Given `[Tho26, Prop 3.4]` and `[Tho26, eq (2.19)]`, proves the uniform tangent-bound
    shifted-convolution estimate for every `0 < κ ≤ 1/3` and every dyadic `t^{1/5} ≤ N ≤ t^3`
    with `1 ≤ |h| ≤ (log t)^2`. -/
theorem prop_6_2_maass_shifted_conv
    {T₀_tho C_tho : ℝ} (_hT₀ : 3 ≤ T₀_tho) (hC_tho : 0 < C_tho) :
    ∃ (T₀ C_Z : ℝ), T₀_tho ≤ T₀ ∧ 0 < C_Z ∧
      ∀ (t L : ℝ) (lam : ℕ → ℝ), T₀ ≤ t → 0 < L →
        (∀ (N : ℕ) (h : ℤ), t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ t ^ 3 →
          1 ≤ |h| → (|h| : ℝ) ≤ (Real.log t) ^ 2 →
          let z := sieveZ N
          let x_N := (1 / Real.log (Real.log (N : ℝ))) *
            ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ)
          (1 / ((N : ℝ) * L)) *
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
              |lam n * lam ((n : ℤ) + h).toNat| ≤
            C_tho * ((Real.log (N : ℝ)) ^ (-sieveG x_N + etaParam ^ 2 / 160) +
              (Real.log (N : ℝ)) ^ (-2 : ℤ))) →
        (∀ v : ℝ, t ^ ((1 : ℝ) / 100) ≤ v → v ≤ 3 * t ^ 3 →
          (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ)) ≤
            Real.log (Real.log t) + Real.log L +
              C_tho * Real.log (Real.log (Real.log t + 3) + 3)) →
        ∀ (N : ℕ) (h : ℤ) (κ : ℝ),
          t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ t ^ 3 →
          1 ≤ |h| → (|h| : ℝ) ≤ (Real.log t) ^ 2 →
          0 < κ → κ ≤ 1 / 3 →
          (1 / ((N : ℝ) * L)) *
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
              |lam n * lam ((n : ℤ) + h).toNat| ≤
            C_Z * (L ^ κ * (Real.log t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
              (Real.log t) ^ (-2 : ℤ)) := by
  -- Use `v = t^3` in `tho26_eq219`: since `z = N^{1/R_N} ≤ N ≤ t^3` and `lam p ^ 2 / p ≥ 0`,
  -- `∑_{p ≤ z} lam p^2 / p ≤ ∑_{p ≤ t^3} lam p^2 / p ≤ log(log t) + log L + C_tho * log(log(log t + 3) + 3)`.
  -- Choose `T₀` large enough so that:
  -- (a) `T₀ ≥ max T₀_tho 100`, `1 ≤ log(log N)` for all `N ≥ t^{1/5}`, `1 ≤ sieveR N` (so `z ≤ N ≤ t^3`);
  -- (b) `(1/3) * (C_tho * log(log(log t + 3) + 3)) + (1/3) * Real.log 5 + (1/3) * Real.log 3 ≤ (etaParam^2 / 160) * log(log t)`!
  have hε_pos : 0 < etaParam ^ 2 / 160 := by unfold etaParam; positivity
  -- Asymptotic dominance: `log(log(log t + 3) + 3) = o(log(log t))` as `t → ∞`
  have hdom : ∃ T₁ : ℝ, max T₀_tho (Real.exp (Real.exp (Real.exp 20))) ≤ T₁ ∧
      ∀ t : ℝ, T₁ ≤ t →
        C_tho * Real.log (Real.log (Real.log t + 3) + 3) + Real.log 15 ≤
          (etaParam ^ 2 / 160) * Real.log (Real.log t) := by
    -- Since `log(u) ≤ u^{1/2}` / `log x / x → 0`, use `Real.isLittleO_log_rpow_atTop` or elementary `log y ≤ y / K`!
    let K : ℝ := (etaParam ^ 2 / 160)⁻¹ * (C_tho + Real.log 15 + 1)
    have hK_pos : 0 < K := by
      have : 0 < Real.log 15 := Real.log_pos (by norm_num)
      dsimp [K]; positivity
    -- For `u = log(log t) ≥ exp(2 * K) + 10`, `log(u + 4) ≤ u / (2 * K)`!
    -- Even simpler: `Real.log (y) ≤ y / A` for `y ≥ A^2` (since `log y ≤ 2 * √y ≤ y / A` when `√y ≥ 2A`)!
    let U₀ : ℝ := max (Real.exp 20) ((4 * K + 10) ^ 2)
    let T₁ : ℝ := max T₀_tho (Real.exp (Real.exp U₀))
    refine ⟨T₁, ?_, fun t ht => ?_⟩
    · refine max_le (le_max_left _ _) ?_
      exact le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))) (le_max_right _ _)
    · have ht_exp : Real.exp (Real.exp U₀) ≤ t := le_trans (le_max_right _ _) ht
      have hU₀_ge : Real.exp 20 ≤ U₀ := le_max_left _ _
      have hU₀_pos : 1 ≤ U₀ := by
        have h1 : (1 : ℝ) ≤ Real.exp 20 := Real.one_le_exp (by norm_num)
        linarith
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht_exp
      have hlogt_ge : Real.exp U₀ ≤ Real.log t := by
        have h := Real.log_le_log (Real.exp_pos _) ht_exp
        rwa [Real.log_exp] at h
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le (Real.exp_pos _) hlogt_ge
      have hu_ge : U₀ ≤ Real.log (Real.log t) := by
        have h := Real.log_le_log (Real.exp_pos _) hlogt_ge
        rwa [Real.log_exp] at h
      set u : ℝ := Real.log (Real.log t)
      have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu_ge
      -- First `log(log t + 3) + 3 ≤ u + 4`: since `log t ≥ exp 20 ≥ 3`, `log t + 3 ≤ 2 * log t`,
      -- so `log(log t + 3) ≤ log 2 + u ≤ u + 1`.
      have hlogt_ge3 : 3 ≤ Real.log t := by
        have h1 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
        have h2 : Real.exp 20 ≤ Real.exp U₀ := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hinner : Real.log (Real.log t + 3) + 3 ≤ u + 4 := by
        have h1 : Real.log t + 3 ≤ 2 * Real.log t := by linarith
        have h2 : Real.log (Real.log t + 3) ≤ Real.log (2 * Real.log t) :=
          Real.log_le_log (by linarith) h1
        rw [Real.log_mul (by norm_num) hlogt_pos.ne'] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith
      -- Second `log(u + 4) ≤ 2 * √(u + 4) ≤ u / (2 * K)`!
      have hlog_sqrt : Real.log (u + 4) ≤ 2 * Real.sqrt (u + 4) := by
        have hpos : 0 < Real.sqrt (u + 4) := Real.sqrt_pos.mpr (by linarith)
        have h1 := Real.log_le_sub_one_of_pos hpos
        have h2 : Real.log (u + 4) = 2 * Real.log (Real.sqrt (u + 4)) := by
          rw [Real.log_sqrt (by linarith)]; ring
        linarith
      have hsqrt_le : 2 * Real.sqrt (u + 4) ≤ u / K := by
        have hu_sq : (4 * K + 10) ^ 2 ≤ u := le_trans (le_max_right _ _) hu_ge
        have hsq_ge : 4 * K + 10 ≤ Real.sqrt u := by
          have h := Real.sqrt_le_sqrt hu_sq
          rwa [Real.sqrt_sq (by linarith)] at h
        have hsqrt_u4 : Real.sqrt (u + 4) ≤ Real.sqrt u + 2 := by
          have h1 : u + 4 ≤ (Real.sqrt u + 2) ^ 2 := by
            have : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
            have : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
            nlinarith
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        rw [le_div_iff₀ hK_pos]
        have hsu_nn : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
        have hsu_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
        nlinarith
      have hlog_u4 : Real.log (Real.log (Real.log t + 3) + 3) ≤ u / K :=
        (Real.log_le_log (by
          have : 0 ≤ Real.log (Real.log t + 3) := Real.log_nonneg (by linarith)
          linarith) hinner).trans (hlog_sqrt.trans hsqrt_le)
      have hlog15_le : Real.log 15 ≤ Real.log 15 * (u / K) := by
        have hu_geK : K ≤ u := by
          have : (4 * K + 10) ^ 2 ≤ u := le_trans (le_max_right _ _) hu_ge
          nlinarith
        have h1 : 1 ≤ u / K := (one_le_div hK_pos).mpr hu_geK
        have h15_nn : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
        nlinarith
      have hK_mul : (C_tho + Real.log 15) * (u / K) ≤ (etaParam ^ 2 / 160) * u := by
        dsimp [K]
        have hden_pos : 0 < C_tho + Real.log 15 + 1 := by
          have : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num); linarith
        have hrew : (C_tho + Real.log 15) * (u / ((etaParam ^ 2 / 160)⁻¹ * (C_tho + Real.log 15 + 1))) =
            ((C_tho + Real.log 15) / (C_tho + Real.log 15 + 1)) * ((etaParam ^ 2 / 160) * u) := by
          field_simp
        rw [hrew]
        have hfrac : (C_tho + Real.log 15) / (C_tho + Real.log 15 + 1) ≤ 1 :=
          (div_le_one hden_pos).mpr (by linarith)
        have : 0 ≤ (etaParam ^ 2 / 160) * u := by positivity
        nlinarith
      have h1 : C_tho * Real.log (Real.log (Real.log t + 3) + 3) ≤ C_tho * (u / K) :=
        mul_le_mul_of_nonneg_left hlog_u4 hC_tho.le
      linarith
  obtain ⟨T₁, hT₁_ge, hdom_t⟩ := hdom
  let C_Z : ℝ := 25 * C_tho
  have hC_Z : 0 < C_Z := by dsimp [C_Z]; positivity
  refine ⟨T₁, C_Z, le_trans (le_max_left _ _) hT₁_ge, hC_Z,
    fun t L lam ht hL hprop34 heq219 N h κ hN_lo hN_hi hh_lo hh_hi hκ_pos hκ_le => ?_⟩
  have ht_exp : Real.exp (Real.exp (Real.exp 20)) ≤ t := le_trans (le_max_right _ _) (hT₁_ge.trans ht)
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht_exp
  have hlogt_ge : Real.exp (Real.exp 20) ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos _) ht_exp; rwa [Real.log_exp] at h
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le (Real.exp_pos _) hlogt_ge
  have hll_ge : Real.exp 20 ≤ Real.log (Real.log t) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogt_ge; rwa [Real.log_exp] at h
  have hll_pos : 0 < Real.log (Real.log t) := lt_of_lt_of_le (Real.exp_pos _) hll_ge
  have hlogt_ge1 : 1 ≤ Real.log t := le_trans (Real.one_le_exp (by positivity)) hlogt_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos ht_pos _) hN_lo
  -- Compare `log N` with `log t`: `(1/5) log t ≤ log N ≤ 3 log t`
  have hlogN_lo : (1 / 5 : ℝ) * Real.log t ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos ht_pos _) hN_lo
    rwa [Real.log_rpow ht_pos] at h
  have hlogN_hi : Real.log (N : ℝ) ≤ 3 * Real.log t := by
    have h := Real.log_le_log hN_pos hN_hi
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have : (5 : ℝ) ≤ Real.log t := by
      have h1 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have h2 : (22 : ℝ) ≤ Real.exp (Real.exp 20) := by linarith [Real.add_one_le_exp (Real.exp 20)]
      linarith
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Show `1 ≤ sieveR N`, hence `sieveZ N ≤ N ≤ t^3`
  have hJ_ge : 2 ≤ sieveJ N := by
    unfold sieveJ
    have h1 : Real.log (Real.log t) - Real.log 5 ≤ Real.log (Real.log (N : ℝ)) := by
      have h := Real.log_le_log (by positivity) hlogN_lo
      rw [Real.log_mul (by norm_num) hlogt_pos.ne', one_div, Real.log_inv] at h
      linarith
    have hlog5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
    have he20 : (20 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    linarith
  have hR_ge1 : 1 ≤ sieveR N := by
    unfold sieveR
    have hlogJ_pos : 0 < Real.log (sieveJ N) := Real.log_pos (by linarith)
    have hlogJ_le : Real.log (sieveJ N) ≤ sieveJ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < sieveJ N); linarith
    rw [one_le_div hlogJ_pos]; linarith
  have hz_le_N : sieveZ N ≤ (N : ℝ) := by
    unfold sieveZ
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have h1 : Real.exp 1 ≤ (N : ℝ) := by
        have := Real.exp_le_exp.mpr hlogN_ge1
        rwa [Real.exp_log hN_pos] at this
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    calc (N : ℝ) ^ (1 / sieveR N)
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (div_le_one_of_le₀ hR_ge1 (by linarith))
      _ = (N : ℝ) := Real.rpow_one _
  have hz_le_t3 : sieveZ N ≤ t ^ 3 := hz_le_N.trans hN_hi
  -- Bound `∑_{p ≤ z} lam p^2 / p` using `heq219` at `v = t^3`!
  have hv_lo : t ^ ((1 : ℝ) / 100) ≤ t ^ 3 := by
    have ht1 : 1 ≤ t := by
      have h1 : (1 : ℝ) ≤ Real.exp (Real.exp 20) := Real.one_le_exp (by positivity)
      have h2 : Real.exp 1 ≤ t := le_trans (Real.exp_le_exp.mpr h1) ht_exp
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
    rw [show t ^ (3 : ℕ) = t ^ (3 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hv_hi : t ^ 3 ≤ 3 * t ^ 3 := by
    have : 0 ≤ t ^ 3 := by positivity
    linarith
  have hprime_sum_le :
      (∑ p ∈ (Finset.Icc 1 ⌊sieveZ N⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ)) ≤
        Real.log (Real.log t) + Real.log L +
          C_tho * Real.log (Real.log (Real.log t + 3) + 3) := by
    have hsub : (Finset.Icc 1 ⌊sieveZ N⌋₊).filter Nat.Prime ⊆
        (Finset.Icc 1 ⌊t ^ 3⌋₊).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono hz_le_t3)⟩, hp.2⟩
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (sq_nonneg (lam p)) (Nat.cast_nonneg p))
    exact hmono.trans (heq219 (t ^ 3) hv_lo hv_hi)
  -- Apply `target4.2.2.1` tangent bound `3 G(x_N) ≥ 1 - (1 + κ)^{-3} - 3 κ x_N`!
  set z := sieveZ N
  set x_N := (1 / Real.log (Real.log (N : ℝ))) *
    ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ)
  have hxN_nn : 0 ≤ x_N := by
    dsimp [x_N]
    have h1 : 0 ≤ Real.log (Real.log (N : ℝ)) := by unfold sieveJ at hJ_ge; linarith
    have h2 : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ) :=
      Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    positivity
  have htan : 1 - (1 + κ) ^ (-3 : ℤ) - 3 * κ * x_N ≤ 3 * sieveG x_N :=
    (target4_selberg_smooth_pair_sieve.2.2.1 x_N κ hxN_nn hκ_pos).1
  have hG_ge : (1 - (1 + κ) ^ (-3 : ℤ)) / 3 - κ * x_N ≤ sieveG x_N := by linarith
  -- Convert `(log N)^{-sieveG x_N + η²/160}` into `L^κ * (log t)^{κ - (1-(1+κ)^{-3})/3 + η²/80}`!
  have hterm1 : (Real.log (N : ℝ)) ^ (-sieveG x_N + etaParam ^ 2 / 160) ≤
      25 * (L ^ κ * (Real.log t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80)) := by
    have heps_le1 : etaParam ^ 2 / 160 ≤ 1 := by unfold etaParam; norm_num
    have hdom' := hdom_t t ht
    have htwo : etaParam ^ 2 / 80 = 2 * (etaParam ^ 2 / 160) := by ring
    rw [htwo]
    clear hprop34 heq219 hdom_t
    generalize etaParam ^ 2 / 160 = eps at hε_pos heps_le1 hdom' ⊢
    -- Express both sides as `Real.exp (...)`!
    rw [Real.rpow_def_of_pos hlogN_pos, Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hlogt_pos]
    have h25 : (25 : ℝ) = Real.exp (Real.log 25) := (Real.exp_log (by norm_num)).symm
    rw [h25, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hJ_pos : 0 < Real.log (Real.log (N : ℝ)) := by unfold sieveJ at hJ_ge; linarith
    have hJ_diff_lo : Real.log (Real.log t) - Real.log 5 ≤ Real.log (Real.log (N : ℝ)) := by
      have h := Real.log_le_log (by positivity) hlogN_lo
      rw [Real.log_mul (by norm_num) hlogt_pos.ne', one_div, Real.log_inv] at h
      linarith
    have hJ_diff_hi : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log t) + Real.log 3 := by
      have h := Real.log_le_log hlogN_pos hlogN_hi
      rw [Real.log_mul (by norm_num) hlogt_pos.ne'] at h
      linarith
    have hκxN : κ * x_N * Real.log (Real.log (N : ℝ)) =
        κ * ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ) := by
      dsimp [x_N]; field_simp
    have hA_nn : 0 ≤ (1 - (1 + κ) ^ (-3 : ℤ)) / 3 := by
      have h1 : (1 + κ) ^ (-3 : ℤ) ≤ 1 := by
        rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      linarith
    have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog15 : Real.log 5 + Real.log 3 = Real.log 15 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog25_ge : Real.log 5 + Real.log 3 ≤ Real.log 25 := by
      rw [hlog15]; exact Real.log_le_log (by norm_num) (by norm_num)
    have hstep1 : Real.log (Real.log (N : ℝ)) * (-sieveG x_N + eps) ≤
        -((1 - (1 + κ) ^ (-3 : ℤ)) / 3) * Real.log (Real.log (N : ℝ)) +
          κ * ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ) +
          eps * Real.log (Real.log (N : ℝ)) := by
      have h1 : -sieveG x_N + eps ≤ -((1 - (1 + κ) ^ (-3 : ℤ)) / 3) + κ * x_N + eps := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hJ_pos.le
      have h3 : Real.log (Real.log (N : ℝ)) * (-((1 - (1 + κ) ^ (-3 : ℤ)) / 3) + κ * x_N + eps) =
          -((1 - (1 + κ) ^ (-3 : ℤ)) / 3) * Real.log (Real.log (N : ℝ)) +
            κ * x_N * Real.log (Real.log (N : ℝ)) + eps * Real.log (Real.log (N : ℝ)) := by ring
      rw [h3, hκxN] at h2
      exact h2
    have hstep2 : -((1 - (1 + κ) ^ (-3 : ℤ)) / 3) * Real.log (Real.log (N : ℝ)) ≤
        -((1 - (1 + κ) ^ (-3 : ℤ)) / 3) * Real.log (Real.log t) + Real.log 5 := by
      have h1 := mul_le_mul_of_nonneg_left hJ_diff_lo hA_nn
      have hA_le1 : (1 - (1 + κ) ^ (-3 : ℤ)) / 3 ≤ 1 := by
        have : 0 ≤ (1 + κ) ^ (-3 : ℤ) := by positivity
        linarith
      have h2 : (1 - (1 + κ) ^ (-3 : ℤ)) / 3 * Real.log 5 ≤ 1 * Real.log 5 :=
        mul_le_mul_of_nonneg_right hA_le1 hlog5_nn
      linarith
    have hstep3 : eps * Real.log (Real.log (N : ℝ)) ≤
        eps * Real.log (Real.log t) + Real.log 3 := by
      have h1 := mul_le_mul_of_nonneg_left hJ_diff_hi hε_pos.le
      have h2 : eps * Real.log 3 ≤ 1 * Real.log 3 :=
        mul_le_mul_of_nonneg_right heps_le1 hlog3_nn
      linarith
    have hstep4 : κ * ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, lam p ^ 2 / (p : ℝ) ≤
        κ * Real.log (Real.log t) + κ * Real.log L +
          eps * Real.log (Real.log t) := by
      have h1 := mul_le_mul_of_nonneg_left hprime_sum_le hκ_pos.le
      have hκ_le1 : κ ≤ 1 := by linarith
      have hcr_nn : 0 ≤ C_tho * Real.log (Real.log (Real.log t + 3) + 3) := by
        have hlt3 : 3 ≤ Real.log t := by
          have : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
          have : (22 : ℝ) ≤ Real.exp (Real.exp 20) := by linarith [Real.add_one_le_exp (Real.exp 20)]
          linarith
        have h1' : 0 ≤ Real.log (Real.log t + 3) := Real.log_nonneg (by linarith)
        have h2' : 0 ≤ Real.log (Real.log (Real.log t + 3) + 3) := Real.log_nonneg (by linarith)
        exact mul_nonneg hC_tho.le h2'
      have h15_nn : 0 ≤ Real.log 15 := Real.log_nonneg (by norm_num)
      have hmul_le : κ * (C_tho * Real.log (Real.log (Real.log t + 3) + 3)) ≤
          1 * (C_tho * Real.log (Real.log (Real.log t + 3) + 3)) :=
        mul_le_mul_of_nonneg_right hκ_le1 hcr_nn
      linarith
    have hcalc : Real.log (Real.log t) * (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + 2 * eps) =
        κ * Real.log (Real.log t) - ((1 - (1 + κ) ^ (-3 : ℤ)) / 3) * Real.log (Real.log t) +
          eps * Real.log (Real.log t) + eps * Real.log (Real.log t) := by ring
    linarith
  have hterm2 : (Real.log (N : ℝ)) ^ (-2 : ℤ) ≤ 25 * (Real.log t) ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hsq : ((1 / 5 : ℝ) * Real.log t) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hinv := inv_anti₀ (by positivity) hsq
    calc ((Real.log (N : ℝ)) ^ 2)⁻¹
        ≤ (((1 / 5 : ℝ) * Real.log t) ^ 2)⁻¹ := hinv
      _ = 25 * ((Real.log t) ^ 2)⁻¹ := by field_simp; ring
  have hraw := hprop34 N h hN_lo hN_hi hh_lo hh_hi
  calc (1 / ((N : ℝ) * L)) *
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
          |lam n * lam ((n : ℤ) + h).toNat|
      ≤ C_tho * ((Real.log (N : ℝ)) ^ (-sieveG x_N + etaParam ^ 2 / 160) +
          (Real.log (N : ℝ)) ^ (-2 : ℤ)) := hraw
    _ ≤ C_tho * (25 * (L ^ κ * (Real.log t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80)) +
          25 * (Real.log t) ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_tho.le
    _ = C_Z * (L ^ κ * (Real.log t) ^ (κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 + etaParam ^ 2 / 80) +
          (Real.log t) ^ (-2 : ℤ)) := by dsimp [C_Z]; ring

/-- Elementary telescoping bound `∑_{n=1}^{X} n^{-3/2} ≤ 3` for every `X : ℕ`. -/
lemma sum_rpow_neg_three_halves_le (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ≤ 3 := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤ 2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsm : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hdiff : ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      linarith
    have hsq_diff : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hm_pos.le, hdiff]
    have hsm_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      congr 1; norm_num
    rw [h32]
    have hprod_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
        2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    have hrhs_eq : 2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) =
        2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
      have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
      field_simp
      nlinarith [hsq_diff]
    rw [hrhs_eq, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hind : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ≤
      if M = 0 then 0 else 3 - 2 * (Real.sqrt (M : ℝ))⁻¹ := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have ih' : (∑ n ∈ Finset.Icc 1 k, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ≤
            3 - 2 * (Real.sqrt (k : ℝ))⁻¹ := by simpa [hk] using ih
        have hst := hstep (k + 1) (by omega)
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte] at hst ⊢
        linarith
  have hX := hind X
  by_cases hX0 : X = 0
  · subst hX0; simp
  · simp only [hX0, ↓reduceIte] at hX
    have : 0 ≤ (Real.sqrt (X : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith

/-- **Lemma 7.1 Euler-product cancellation (`eq. (C.6)`):**
    For any multiplicative Hecke sequence `lam` obeying Kim–Sarnak `|lam m| ≤ C_ks * m^{1/8}`
    and a prime-sum upper bound `∑_{p ≤ X} lam p ^ 2 / p ≤ log (log t) + log L + E`,
    the partial Dirichlet sum obeys `∑_{1 ≤ n ≤ X} lam n ^ 2 / n ≤ exp (12 C_ks^2 + E) * L * log t`. -/
theorem lemma_7_1_euler_bound
    (lam : ℕ → ℝ) (h1 : lam 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → lam (m * n) = lam m * lam n)
    {C_ks t L E : ℝ} (_hC_ks : 0 ≤ C_ks) (ht : 3 ≤ t) (hL : 0 < L) (X : ℕ)
    (hks : ∀ m : ℕ, 1 ≤ m → |lam m| ≤ C_ks * (m : ℝ) ^ ((1 : ℝ) / 8))
    (hprime : (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, lam p ^ 2 / (p : ℝ)) ≤
      Real.log (Real.log t) + Real.log L + E) :
    (∑ n ∈ Finset.Icc 1 X, lam n ^ 2 / (n : ℝ)) ≤
      Real.exp (12 * C_ks ^ 2 + E) * L * Real.log t := by
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have heuler := multiplicative_sum_le_euler_prod (fun n => lam n ^ 2)
    (fun _ => sq_nonneg _) (by simp [h1]) (fun h => by rw [hmul h, mul_pow]) X
  have hfac : ∀ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
      (∑ a ∈ Finset.range (X + 1), lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ)) ≤
        Real.exp (lam p ^ 2 / (p : ℝ) + 4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    intro p hp
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hp_pr.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hsplit : (∑ a ∈ Finset.range (X + 1), lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ)) ≤
        1 + lam p ^ 2 / (p : ℝ) +
          ∑ a ∈ (Finset.range (X + 1)).filter (fun a => 2 ≤ a),
            lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1)) (fun a => 2 ≤ a)
        (fun a => lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ))).symm
      rw [hpart]
      have hlt2 : (∑ a ∈ (Finset.range (X + 1)).filter (fun a => ¬ 2 ≤ a),
          lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ)) ≤ 1 + lam p ^ 2 / (p : ℝ) := by
        have hsub : (Finset.range (X + 1)).filter (fun a => ¬ 2 ≤ a) ⊆ {0, 1} := by
          intro a ha; rw [Finset.mem_filter] at ha; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc (∑ a ∈ (Finset.range (X + 1)).filter (fun a => ¬ 2 ≤ a),
                lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ))
            ≤ ∑ a ∈ ({0, 1} : Finset ℕ), lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun a _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          _ = 1 + lam p ^ 2 / (p : ℝ) := by simp [h1]
      linarith
    have htail : (∑ a ∈ (Finset.range (X + 1)).filter (fun a => 2 ≤ a),
        lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ)) ≤
        4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      have hterm : ∀ a ∈ (Finset.range (X + 1)).filter (fun a => 2 ≤ a),
          lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ) ≤
            C_ks ^ 2 * (((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ)) := by
        intro a _
        have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp_pr.pos
        have hbd := hks (p ^ a) hpa_pos
        have hsq : lam (p ^ a) ^ 2 ≤ C_ks ^ 2 * ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a := by
          have h1' : lam (p ^ a) ^ 2 = |lam (p ^ a)| ^ 2 := (sq_abs _).symm
          rw [h1']
          have h2' : |lam (p ^ a)| ^ 2 ≤ (C_ks * ((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbd 2
          have h3' : (((p ^ a : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 4)) a, ← Real.rpow_mul hp_pos.le]
            congr 1; push_cast; ring
          rw [mul_pow, h3'] at h2'
          exact h2'
        calc lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ)
            ≤ (C_ks ^ 2 * ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a) / ((p ^ a : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
          _ = C_ks ^ 2 * (((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ)) := by ring
      calc (∑ a ∈ (Finset.range (X + 1)).filter (fun a => 2 ≤ a),
              lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ))
          ≤ ∑ a ∈ (Finset.range (X + 1)).filter (fun a => 2 ≤ a),
              C_ks ^ 2 * (((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = C_ks ^ 2 * ∑ a ∈ (Finset.range (X + 1)).filter (fun a => 2 ≤ a),
              ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ a / ((p ^ a : ℕ) : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ C_ks ^ 2 * (4 / (p : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (prime_power_tail_le p hp2 X) (sq_nonneg _)
        _ = 4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by rw [div_eq_mul_inv]; ring
    have hexp := Real.add_one_le_exp (lam p ^ 2 / (p : ℝ) + 4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
    linarith
  have hprod_le :
      (∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        ∑ a ∈ Finset.range (X + 1), lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ)) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (lam p ^ 2 / (p : ℝ) + 4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) := by
    rw [Real.exp_sum]
    gcongr with p hp
    exact hfac p hp
  have hp32 : (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ≤ 3 := by
    have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans
      (sum_rpow_neg_three_halves_le X)
  have hexp_arg :
      (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (lam p ^ 2 / (p : ℝ) + 4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) ≤
      (12 * C_ks ^ 2 + E) + Real.log L + Real.log (Real.log t) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4 : 4 * C_ks ^ 2 * ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤
        4 * C_ks ^ 2 * 3 := mul_le_mul_of_nonneg_left hp32 (by positivity)
    linarith
  calc (∑ n ∈ Finset.Icc 1 X, lam n ^ 2 / (n : ℝ))
      ≤ ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          ∑ a ∈ Finset.range (X + 1), lam (p ^ a) ^ 2 / ((p ^ a : ℕ) : ℝ) := heuler
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          (lam p ^ 2 / (p : ℝ) + 4 * C_ks ^ 2 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) := hprod_le
    _ ≤ Real.exp ((12 * C_ks ^ 2 + E) + Real.log L + Real.log (Real.log t)) :=
        Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (12 * C_ks ^ 2 + E) * L * Real.log t := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hL, Real.exp_log hlogt_pos]

end EffectiveQUE.RealObjects.MaassSieveEngine
