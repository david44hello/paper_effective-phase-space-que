-- Copyright (C) the author 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.RealDefs
public import EffectiveQUE.LaguerreMoments
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 7.2 & 9.2–9.4: Laguerre Unfolded Shifted Sums, Holomorphic Cusp Escape, and Dyadic Anchor Telescoping

Wires `target5_laguerre_exact_moments` (`LaguerreMoments.lean`) into this paper's unfolded
shifted-sum bound (`eq. (9.11)`), holomorphic cusp escape (`eq. (9.12)`), and the dyadic anchor
telescoping inequality of Lemma 7.2 (`eq. (7.3)`):

1. `holo_laguerre_profile_plancherel` (`eq. (9.5)`): exact `j`-independent unit normalization
   `∫_0^∞ holoProfileSq ℓ j v / v dv = 1` via `x = 4π v` and Laguerre orthogonality.
2. `holo_unfolded_shifted_sum_bound` (`eq. (9.11)`): 3-range dyadic shifted-sum bound over
   `n ≥ 1` (`1 ≤ n ≤ 2 ℓ^{1/5}`, `ℓ^{1/5} ≤ N ≤ ℓ^3`, `N > ℓ^3`) using `target5` Markov tails.
3. `holo_cusp_escape_sum_bound` (`eq. (9.12)`): cusp escape sum bound via `target5` Markov tail
   at `m = 8` for `n > ℓ^3` and Euler product on `1 ≤ n ≤ ℓ^3`.
4. `dyadic_anchor_telescoping_core` (Lemma 7.2): exact dyadic telescoping inequality
   `v_{j+1} - (1/2) v_j` from `j = 0` to `n₀` combining `C_1`, `∑ v_j`, and `1 - C_D`.
-/

@[expose] public section

namespace EffectiveQUE.RealObjects.RealHoloUnfolding

open scoped BigOperators
open MeasureTheory EffectiveQUE

/-- Normalized squared radial Laguerre profile `x^{2ℓ} e^{-x} (L_j^{2ℓ-1}(x))² / h_j^{2ℓ-1}`
    at `x = 4π v`, so that `holoProfileSq ℓ j v / v = 4π · laguerreDensity (2ℓ - 1) j (4π v)`. -/
noncomputable def holoProfileSq (ℓ j : ℕ) (v : ℝ) : ℝ :=
  (4 * Real.pi * v) * laguerreDensity (2 * ℓ - 1) j (4 * Real.pi * v)

/-! ### Private Helpers: Laguerre Density Properties and Normalization -/

private lemma laguerreNorm_pos (α j : ℕ) : 0 < laguerreNorm α j := by
  unfold laguerreNorm
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (j + α)))
    (Nat.cast_pos.mpr (Nat.factorial_pos j))

private lemma laguerreDensity_nonneg (α j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ laguerreDensity α j x := by
  unfold laguerreDensity
  exact div_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg hx α) (Real.exp_pos (-x)).le) (sq_nonneg _))
    (laguerreNorm_pos α j).le

private lemma continuous_genLaguerre (α j : ℕ) : Continuous (genLaguerre α j) := by
  unfold genLaguerre
  refine continuous_finsetSum (Finset.range (j + 1)) fun i _ => ?_
  exact (continuous_const.mul (continuous_id.neg.pow i)).div_const _

private lemma continuous_laguerreDensity (α j : ℕ) : Continuous (laguerreDensity α j) := by
  unfold laguerreDensity
  exact (((continuous_id.pow α).mul (Real.continuous_exp.comp continuous_id.neg)).mul
    ((continuous_genLaguerre α j).pow 2)).div_const _

private lemma continuous_holoProfileSq (ℓ j : ℕ) : Continuous (holoProfileSq ℓ j) := by
  unfold holoProfileSq
  have hlin : Continuous (fun v : ℝ => 4 * Real.pi * v) :=
    continuous_const.mul continuous_id
  exact hlin.mul ((continuous_laguerreDensity (2 * ℓ - 1) j).comp hlin)

private lemma holoProfileSq_nonneg (ℓ j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ holoProfileSq ℓ j v := by
  unfold holoProfileSq
  have h4 : 0 ≤ 4 * Real.pi * v := by positivity
  exact mul_nonneg h4 (laguerreDensity_nonneg (2 * ℓ - 1) j h4)

private lemma integral_laguerreDensity_Ioi (α j : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j x = 1 := by
  have horth := target5_laguerre_exact_moments.2.2.2.1 α j j
  rw [if_pos rfl] at horth
  have heq : (fun x : ℝ => laguerreDensity α j x) =
      fun x : ℝ => (x ^ α * Real.exp (-x) * genLaguerre α j x * genLaguerre α j x) /
        laguerreNorm α j := by
    funext x
    unfold laguerreDensity
    ring
  rw [heq, integral_div, horth]
  exact div_self (laguerreNorm_pos α j).ne'

private lemma integrableOn_laguerreDensity_Ioi (α j : ℕ) :
    IntegrableOn (laguerreDensity α j) (Set.Ioi (0 : ℝ)) volume := by
  by_contra hnot
  have hzero : ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j x = 0 := integral_undef hnot
  rw [integral_laguerreDensity_Ioi] at hzero
  norm_num at hzero

private lemma setIntegral_laguerreDensity_le_one (α j : ℕ) {s : Set ℝ}
    (hs : s ⊆ Set.Ioi (0 : ℝ)) :
    ∫ x in s, laguerreDensity α j x ≤ 1 := by
  calc ∫ x in s, laguerreDensity α j x
      ≤ ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j x := by
        refine setIntegral_mono_set (integrableOn_laguerreDensity_Ioi α j) ?_ hs.eventuallySubset
        exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          laguerreDensity_nonneg α j (Set.mem_Ioi.mp hx).le
    _ = 1 := integral_laguerreDensity_Ioi α j

/-- **Section 9.2 (`eq. (9.5)` `L²` normalization):**
    For every `ℓ ≥ 6` and `j ∈ ℕ`, `∫_{v > 0} holoProfileSq ℓ j v / v dv = 1`. -/
theorem holo_laguerre_profile_plancherel (ℓ j : ℕ) (hℓ : 6 ≤ ℓ) :
    ∫ v in Set.Ioi (0 : ℝ), holoProfileSq ℓ j v / v = 1 := by
  have _ := hℓ
  have hcongr : ∫ v in Set.Ioi (0 : ℝ), holoProfileSq ℓ j v / v =
      ∫ v in Set.Ioi (0 : ℝ),
        (4 * Real.pi) * laguerreDensity (2 * ℓ - 1) j ((4 * Real.pi) * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
    unfold holoProfileSq
    rw [div_eq_iff hv0]
    ring
  rw [hcongr, integral_const_mul]
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hcomp := integral_comp_mul_left_Ioi' (laguerreDensity (2 * ℓ - 1) j) 0 h4pi
  simp only [smul_eq_mul, mul_zero] at hcomp
  rw [hcomp]
  exact integral_laguerreDensity_Ioi (2 * ℓ - 1) j

/-! ### Private Helpers: Deligne Divisor Bound `|f.heckeEig n| ≤ cDel * n^{1/8}` -/

private def smallPrimeCount (n : ℕ) : ℕ :=
  (n.primeFactors.filter (· < 256)).card

private lemma smallPrimeCount_le (n : ℕ) : smallPrimeCount n ≤ 256 := by
  have hsub : n.primeFactors.filter (· < 256) ⊆ Finset.range 256 := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  calc smallPrimeCount n
      ≤ (Finset.range 256).card := Finset.card_le_card hsub
    _ = 256 := Finset.card_range 256

private lemma smallPrimeCount_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    smallPrimeCount (a * b) = smallPrimeCount a + smallPrimeCount b := by
  unfold smallPrimeCount
  rw [hab.primeFactors_mul, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  exact hab.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private noncomputable def cDel : ℝ := (8 : ℝ) ^ (256 : ℕ)

private lemma cDel_pos : 0 < cDel := by
  unfold cDel
  positivity

private lemma heckeEig_abs_le_eight_pow (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (n : ℕ) :
    1 ≤ n → |f.heckeEig n| ≤ (8 : ℝ) ^ (smallPrimeCount n) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro h
    omega
  | one =>
    intro _
    have hspc : smallPrimeCount 1 = 0 := by simp [smallPrimeCount]
    rw [f.heckeEig_one, hspc, pow_zero, one_mul, Nat.cast_one, Real.one_rpow, abs_one]
  | prime_pow p k hp hk =>
    intro _
    have hdel : |f.heckeEig (p ^ k)| ≤ (k : ℝ) + 1 := inp.deligne_bound f p k hp
    have hpk_rpow : ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) = (p : ℝ) ^ ((k : ℝ) / 8) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p)]
      congr 1
      ring
    by_cases hplt : p < 256
    · have hspc : smallPrimeCount (p ^ k) = 1 := by
        unfold smallPrimeCount
        rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.filter_singleton,
          if_pos hplt, Finset.card_singleton]
      rw [hspc, pow_one, hpk_rpow]
      let q : ℕ := k / 8
      have hq_pow : q + 1 ≤ 2 ^ q := Nat.succ_le_of_lt q.lt_two_pow_self
      have hk_le : k + 1 ≤ 8 * 2 ^ q := by
        have hdiv_bound : k + 1 ≤ 8 * (q + 1) := by omega
        exact hdiv_bound.trans (Nat.mul_le_mul_left 8 hq_pow)
      have hk_real : (k : ℝ) + 1 ≤ 8 * (2 : ℝ) ^ (q : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((8 * 2 ^ q : ℕ) : ℝ) := by exact_mod_cast hk_le
        push_cast at hcast
        rwa [Real.rpow_natCast]
      have hqk : (q : ℝ) ≤ (k : ℝ) / 8 := by
        have h8q : 8 * q ≤ k := by omega
        have h8q_r : (8 : ℝ) * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast h8q
        linarith
      have h2_le : (2 : ℝ) ^ (q : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hqk
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_le : (2 : ℝ) ^ ((k : ℝ) / 8) ≤ (p : ℝ) ^ ((k : ℝ) / 8) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      linarith
    · have hp256 : (256 : ℝ) ≤ (p : ℝ) := by
        have : 256 ≤ p := by omega
        exact_mod_cast this
      have h1_le_8 : (1 : ℝ) ≤ (8 : ℝ) ^ (smallPrimeCount (p ^ k)) :=
        one_le_pow₀ (by norm_num)
      have hk_pow : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt k.lt_two_pow_self
      have hk_real : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_pow
        push_cast at hcast
        exact hcast
      have h2_le_p : (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 8) := by
        have h256 : (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) := by
          have hpow8 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by
            rw [Real.rpow_ofNat]
            norm_num
          rw [hpow8, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h256]
        exact Real.rpow_le_rpow (by norm_num) hp256 (by norm_num)
      have h2k_le : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by
        calc (2 : ℝ) ^ k
            ≤ ((p : ℝ) ^ ((1 : ℝ) / 8)) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_p k
          _ = (p : ℝ) ^ ((k : ℝ) / 8) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
              congr 1
              ring
          _ = ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := hpk_rpow.symm
      have hpk_nn : 0 ≤ ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by positivity
      calc |f.heckeEig (p ^ k)|
          ≤ (k : ℝ) + 1 := hdel
        _ ≤ 1 * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by linarith
        _ ≤ (8 : ℝ) ^ (smallPrimeCount (p ^ k)) * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right h1_le_8 hpk_nn
  | coprime a b ha hb hab iha ihb =>
    intro _
    have hm1 := iha (by omega)
    have hm2 := ihb (by omega)
    rw [f.heckeEig_mul hab, abs_mul, smallPrimeCount_mul_of_coprime hab, pow_add,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    calc |f.heckeEig a| * |f.heckeEig b|
        ≤ ((8 : ℝ) ^ (smallPrimeCount a) * (a : ℝ) ^ ((1 : ℝ) / 8)) *
            ((8 : ℝ) ^ (smallPrimeCount b) * (b : ℝ) ^ ((1 : ℝ) / 8)) :=
          mul_le_mul hm1 hm2 (abs_nonneg _) (by positivity)
      _ = ((8 : ℝ) ^ (smallPrimeCount a) * (8 : ℝ) ^ (smallPrimeCount b)) *
            ((a : ℝ) ^ ((1 : ℝ) / 8) * (b : ℝ) ^ ((1 : ℝ) / 8)) := by ring

private lemma heckeEig_abs_le_cDel (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {n : ℕ} (hn : 1 ≤ n) :
    |f.heckeEig n| ≤ cDel * (n : ℝ) ^ ((1 : ℝ) / 8) := by
  calc |f.heckeEig n|
      ≤ (8 : ℝ) ^ (smallPrimeCount n) * (n : ℝ) ^ ((1 : ℝ) / 8) :=
        heckeEig_abs_le_eight_pow inp f n hn
    _ ≤ cDel * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        unfold cDel
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (smallPrimeCount_le n)

private lemma heckeEig_abs_le_cDel_sqrt (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {n : ℕ} (hn : 1 ≤ n) :
    |f.heckeEig n| ≤ cDel * Real.sqrt (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc |f.heckeEig n|
      ≤ cDel * (n : ℝ) ^ ((1 : ℝ) / 8) := heckeEig_abs_le_cDel inp f hn
    _ ≤ cDel * (n : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) cDel_pos.le
    _ = cDel * Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow]

private lemma heckeEig_sq_div_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {n : ℕ} (hn : 1 ≤ n) :
    f.heckeEig n ^ 2 / (n : ℝ) ≤ cDel ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn_pos]
  have h1 := heckeEig_abs_le_cDel_sqrt inp f hn
  have h2 : |f.heckeEig n| ^ 2 ≤ (cDel * Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at h2
  exact h2

private lemma heckeEig_prod_div_sqrt_le (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) {n m' : ℕ} (hn : 1 ≤ n) (hm' : 1 ≤ m') :
    |f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ)) ≤ cDel ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * (m' : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hn_pos hm_pos)
  rw [div_le_iff₀ hsqrt_pos, abs_mul, Real.sqrt_mul hn_pos.le]
  have h1 := heckeEig_abs_le_cDel_sqrt inp f hn
  have h2 := heckeEig_abs_le_cDel_sqrt inp f hm'
  calc |f.heckeEig n| * |f.heckeEig m'|
      ≤ (cDel * Real.sqrt (n : ℝ)) * (cDel * Real.sqrt (m' : ℝ)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg cDel_pos.le (Real.sqrt_nonneg _))
    _ = cDel ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (m' : ℝ)) := by ring

/-! ### Private Helpers: Logarithmic Bounds, Cauchy–Schwarz on `Icc`, and Dyadic Overlap -/

private def holoL1 : ℕ := 10 ^ 30

private lemma six_le_holoL1 : 6 ≤ holoL1 := by
  unfold holoL1
  norm_num

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2) := Real.add_one_le_exp (-1 / 2)
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith
  have h0 : (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 := by norm_num
  have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add, h0, Real.exp_zero]
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hpos.le]
  have h1eq : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have heq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add, h1eq]
  nlinarith

private lemma four_le_log_of_holoL1 {ℓ : ℕ} (hℓ : holoL1 ≤ ℓ) :
    4 ≤ Real.log (ℓ : ℝ) := by
  have hexp2 : Real.exp 2 ≤ 16 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [h2, Real.exp_add]
    nlinarith [exp_one_le_four, Real.exp_pos 1]
  have hexp4 : Real.exp 4 ≤ 256 := by
    have h4 : (4 : ℝ) = 2 + 2 := by norm_num
    have heq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [h4, Real.exp_add]
    nlinarith [hexp2, Real.exp_pos 2]
  have h256_le : (256 : ℝ) ≤ (ℓ : ℝ) := by
    have hnat : 256 ≤ ℓ := by
      have : 256 ≤ holoL1 := by unfold holoL1; norm_num
      exact this.trans hℓ
    exact_mod_cast hnat
  calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log (ℓ : ℝ) := Real.log_le_log (Real.exp_pos 4) (hexp4.trans h256_le)

private lemma hl94_holo_le_log_pow_four (inp : PublishedAutomorphicInputs)
    (f : HoloHeckeCuspForm) (hℓ : holoL1 ≤ f.ℓ) :
    (inp.L_ad_holo f)⁻¹ ≤ inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4 := by
  have hlog4 : 4 ≤ Real.log (f.ℓ : ℝ) := four_le_log_of_holoL1 hℓ
  have hexp_le : Real.exp 1 ≤ Real.log (f.ℓ : ℝ) := exp_one_le_four.trans hlog4
  have hll_ge1 : 1 ≤ Real.log (Real.log (f.ℓ : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (f.ℓ : ℝ)) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hll_le : Real.log (Real.log (f.ℓ : ℝ)) ≤ Real.log (f.ℓ : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ Real.log (f.ℓ : ℝ)) zero_lt_one
    rw [Real.rpow_one, div_one] at h1
    exact h1
  have hpow3 : (Real.log (Real.log (f.ℓ : ℝ))) ^ 3 ≤ (Real.log (f.ℓ : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hll_le 3
  have hCHL_log_nn : 0 ≤ inp.C_HL * Real.log (f.ℓ : ℝ) :=
    mul_nonneg inp.hC_HL.le (by linarith)
  calc (inp.L_ad_holo f)⁻¹
      ≤ inp.C_HL * Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ))) ^ 3 :=
        inp.hl94_holo f
    _ ≤ inp.C_HL * Real.log (f.ℓ : ℝ) * (Real.log (f.ℓ : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow3 hCHL_log_nn
    _ = inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4 := by ring

private lemma log_pow_le_rpow {x : ℝ} (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) :
    (Real.log x) ^ k ≤ ((k : ℝ) / δ) ^ k * x ^ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 < δ / (k : ℝ) := div_pos hδ hk_pos
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ ((k : ℝ) / δ) * x ^ (δ / (k : ℝ)) := by
    have h2 := Real.log_le_rpow_div (by linarith : 0 ≤ x) hε
    have heq : x ^ (δ / (k : ℝ)) / (δ / (k : ℝ)) = ((k : ℝ) / δ) * x ^ (δ / (k : ℝ)) := by
      rw [div_eq_iff hε.ne']
      have hne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hmul : ((k : ℝ) / δ) * (δ / (k : ℝ)) = 1 := by
        rw [div_mul_div_comm, mul_comm (k : ℝ) δ, div_self (mul_ne_zero hδ.ne' hne)]
      calc x ^ (δ / (k : ℝ))
          = (((k : ℝ) / δ) * (δ / (k : ℝ))) * x ^ (δ / (k : ℝ)) := by rw [hmul, one_mul]
        _ = ((k : ℝ) / δ) * x ^ (δ / (k : ℝ)) * (δ / (k : ℝ)) := by ring
    linarith
  calc (Real.log x) ^ k
      ≤ (((k : ℝ) / δ) * x ^ (δ / (k : ℝ))) ^ k := pow_le_pow_left₀ hlog_nn h1 k
    _ = ((k : ℝ) / δ) ^ k * (x ^ (δ / (k : ℝ))) ^ k := mul_pow _ _ _
    _ = ((k : ℝ) / δ) ^ k * x ^ δ := by
        rw [← Real.rpow_natCast (x ^ (δ / (k : ℝ))) k, ← Real.rpow_mul (by linarith : 0 ≤ x)]
        rw [div_mul_cancel₀ δ hk_pos.ne']

private lemma two_mul_log_sq_le_rpow_one_fifth {ℓ : ℕ} (hℓ : holoL1 ≤ ℓ) :
    2 * (Real.log (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 5) := by
  have h10_30 : (10 : ℝ) ^ (30 : ℕ) ≤ (ℓ : ℝ) := by
    have hnat : (10 : ℕ) ^ 30 ≤ ℓ := hℓ
    have hcast : (((10 : ℕ) ^ 30 : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hx1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (30 : ℕ) := by norm_num
    exact this.trans h10_30
  have hlog2 := log_pow_le_rpow hx1 2 (by omega) (by norm_num : (0 : ℝ) < 1 / 10)
  have hcoeff : (((2 : ℕ) : ℝ) / ((1 : ℝ) / 10)) ^ 2 = 400 := by norm_num
  rw [hcoeff] at hlog2
  have h800 : (800 : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1000 : (1000 : ℝ) = ((10 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast (10 : ℝ) 30, ← Real.rpow_mul (by norm_num)]
      have h3 : ((30 : ℕ) : ℝ) * ((1 : ℝ) / 10) = (3 : ℝ) := by norm_num
      rw [h3, Real.rpow_ofNat]
      norm_num
    have hle : ((10 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 10) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) h10_30 (by norm_num)
    linarith
  have hrpow_pos : 0 ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) := by positivity
  calc 2 * (Real.log (ℓ : ℝ)) ^ 2
      ≤ 800 * (ℓ : ℝ) ^ ((1 : ℝ) / 10) := by linarith
    _ ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) * (ℓ : ℝ) ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right h800 hrpow_pos
    _ = (ℓ : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < (ℓ : ℝ))]
        norm_num

private lemma setIntegral_Icc_mul_le_sqrt_mul_sqrt {u v : ℝ} {F G : ℝ → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G) :
    ∫ y in Set.Icc u v, F y * G y ≤
      Real.sqrt (∫ y in Set.Icc u v, (F y) ^ 2) *
        Real.sqrt (∫ y in Set.Icc u v, (G y) ^ 2) := by
  let A : ℝ := ∫ y in Set.Icc u v, (F y) ^ 2
  let B : ℝ := ∫ y in Set.Icc u v, (G y) ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun y _ => sq_nonneg (F y)
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Icc fun y _ => sq_nonneg (G y)
  have hFG_int : IntegrableOn (fun y => F y * G y) (Set.Icc u v) volume :=
    (hF_cont.mul hG_cont).integrableOn_Icc
  have hquad : ∀ t : ℝ, 0 < t →
      ∫ y in Set.Icc u v, F y * G y ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    intro t ht
    have hpt : ∀ y ∈ Set.Icc u v,
        F y * G y ≤ (t / 2) * (F y) ^ 2 + (1 / (2 * t)) * (G y) ^ 2 := by
      intro y _
      have hsq : 0 ≤ (t * F y - G y) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ (1 / (2 * t)) * (t * F y - G y) ^ 2 :=
        mul_nonneg (by positivity) hsq
      have ht_ne : t ≠ 0 := ht.ne'
      have hid : (t / 2) * (F y) ^ 2 + (1 / (2 * t)) * (G y) ^ 2 - F y * G y =
          ((t * F y - G y) ^ 2) / (2 * t) := by
        field_simp [ht_ne] <;> ring
      have hid2 : (1 / (2 * t)) * (t * F y - G y) ^ 2 = ((t * F y - G y) ^ 2) / (2 * t) := by
        ring
      linarith
    have hF2t_int : IntegrableOn (fun y => (t / 2) * (F y) ^ 2) (Set.Icc u v) volume :=
      (continuous_const.mul (hF_cont.pow 2)).integrableOn_Icc
    have hG2t_int : IntegrableOn (fun y => (1 / (2 * t)) * (G y) ^ 2) (Set.Icc u v) volume :=
      (continuous_const.mul (hG_cont.pow 2)).integrableOn_Icc
    calc ∫ y in Set.Icc u v, F y * G y
        ≤ ∫ y in Set.Icc u v, ((t / 2) * (F y) ^ 2 + (1 / (2 * t)) * (G y) ^ 2) :=
          setIntegral_mono_on hFG_int (hF2t_int.add hG2t_int) measurableSet_Icc hpt
      _ = (∫ y in Set.Icc u v, (t / 2) * (F y) ^ 2) +
            (∫ y in Set.Icc u v, (1 / (2 * t)) * (G y) ^ 2) :=
          integral_add hF2t_int hG2t_int
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_const_mul, integral_const_mul]
  change ∫ y in Set.Icc u v, F y * G y ≤ Real.sqrt A * Real.sqrt B
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have h1 := hquad 1 zero_lt_one
      rw [← hA0, ← hB0] at h1
      linarith
    · by_contra hnot
      have hI : 0 < ∫ y in Set.Icc u v, F y * G y := lt_of_not_ge hnot
      have ht : 0 < B / (∫ y in Set.Icc u v, F y * G y) := div_pos hB_pos hI
      have h1 := hquad (B / (∫ y in Set.Icc u v, F y * G y)) ht
      rw [← hA0, mul_zero, zero_add] at h1
      have heq : (1 / (2 * (B / (∫ y in Set.Icc u v, F y * G y)))) * B =
          (∫ y in Set.Icc u v, F y * G y) / 2 := by
        have hI_ne : (∫ y in Set.Icc u v, F y * G y) ≠ 0 := hI.ne'
        have hB_ne : B ≠ 0 := hB_pos.ne'
        field_simp [hI_ne, hB_ne] <;> ring
      linarith
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hnot
      have hI : 0 < ∫ y in Set.Icc u v, F y * G y := lt_of_not_ge hnot
      have ht : 0 < (∫ y in Set.Icc u v, F y * G y) / A := div_pos hI hA_pos
      have h1 := hquad ((∫ y in Set.Icc u v, F y * G y) / A) ht
      rw [← hB0, mul_zero, add_zero] at h1
      have heq : (((∫ y in Set.Icc u v, F y * G y) / A) / 2) * A =
          (∫ y in Set.Icc u v, F y * G y) / 2 := by
        have hA_ne : A ≠ 0 := hA_pos.ne'
        field_simp [hA_ne] <;> ring
      linarith
    · have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      have ht : 0 < Real.sqrt B / Real.sqrt A := div_pos hsB hsA
      have h1 := hquad (Real.sqrt B / Real.sqrt A) ht
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_nn
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_nn
      have hterm1 : ((Real.sqrt B / Real.sqrt A) / 2) * A =
          (Real.sqrt A * Real.sqrt B) / 2 := by
        have hsA_ne : Real.sqrt A ≠ 0 := hsA.ne'
        calc ((Real.sqrt B / Real.sqrt A) / 2) * A
            = ((Real.sqrt B / Real.sqrt A) / 2) * (Real.sqrt A * Real.sqrt A) := by rw [hsqA]
          _ = (Real.sqrt A * Real.sqrt B) / 2 := by field_simp [hsA_ne] <;> ring
      have hterm2 : (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B =
          (Real.sqrt A * Real.sqrt B) / 2 := by
        have hsA_ne : Real.sqrt A ≠ 0 := hsA.ne'
        have hsB_ne : Real.sqrt B ≠ 0 := hsB.ne'
        calc (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B
            = (1 / (2 * (Real.sqrt B / Real.sqrt A))) * (Real.sqrt B * Real.sqrt B) := by rw [hsqB]
          _ = (Real.sqrt A * Real.sqrt B) / 2 := by field_simp [hsA_ne, hsB_ne] <;> ring
      linarith

private lemma setIntegral_Icc_comp_mul_left (g : ℝ → ℝ) {u v c : ℝ}
    (huv : u ≤ v) (hc : 0 < c) :
    ∫ y in Set.Icc u v, c * g (c * y) = ∫ x in Set.Ioo (c * u) (c * v), g x := by
  calc ∫ y in Set.Icc u v, c * g (c * y)
      = c * ∫ y in Set.Icc u v, g (c * y) := integral_const_mul c _
    _ = c * ∫ y in Set.Ioc u v, g (c * y) := by rw [integral_Icc_eq_integral_Ioc]
    _ = c * ∫ y in u..v, g (c * y) := by rw [← intervalIntegral.integral_of_le huv]
    _ = c • ∫ y in u..v, g (c * y) := by rw [smul_eq_mul]
    _ = ∫ x in (c * u)..(c * v), g x := intervalIntegral.smul_integral_comp_mul_left g c
    _ = ∫ x in Set.Ioc (c * u) (c * v), g x :=
        intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left huv hc.le)
    _ = ∫ x in Set.Ioo (c * u) (c * v), g x := integral_Ioc_eq_integral_Ioo

private lemma holo_profile_shifted_integral_le
    {a b Y L : ℝ} (ha : 0 < a) (hab : a < b) (hY : 0 < Y) (hL : 0 < L)
    (ℓ j j' n m' : ℕ) (hn : 1 ≤ n) (hm' : 1 ≤ m') :
    ∫ y in Set.Icc (a * Y) (b * Y),
      (Real.pi ^ 2 / (6 * L)) *
        Real.sqrt (holoProfileSq ℓ j ((n : ℝ) * y)) *
        Real.sqrt (holoProfileSq ℓ j' ((m' : ℝ) * y)) / y ^ 2 ≤
      (Real.pi ^ 2 / (6 * a * L * Y)) *
        (Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
            (4 * Real.pi * b * (n : ℝ) * Y),
          laguerreDensity (2 * ℓ - 1) j x) *
         Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y),
          laguerreDensity (2 * ℓ - 1) j' x)) := by
  let α : ℕ := 2 * ℓ - 1
  let cn : ℝ := 4 * Real.pi * (n : ℝ)
  let cm : ℝ := 4 * Real.pi * (m' : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  have hcn_pos : 0 < cn := by unfold cn; positivity
  have hcm_pos : 0 < cm := by unfold cm; positivity
  let F : ℝ → ℝ := fun y => Real.sqrt (cn * laguerreDensity α j (cn * y))
  let G : ℝ → ℝ := fun y => Real.sqrt (cm * laguerreDensity α j' (cm * y))
  have hF_cont : Continuous F :=
    Continuous.sqrt (continuous_const.mul
      ((continuous_laguerreDensity α j).comp (continuous_const.mul continuous_id)))
  have hG_cont : Continuous G :=
    Continuous.sqrt (continuous_const.mul
      ((continuous_laguerreDensity α j').comp (continuous_const.mul continuous_id)))
  have haY_pos : 0 < a * Y := mul_pos ha hY
  have habY : a * Y ≤ b * Y := mul_le_mul_of_nonneg_right hab.le hY.le
  have hlhs_contOn : ContinuousOn
      (fun y : ℝ =>
        (Real.pi ^ 2 / (6 * L)) *
          Real.sqrt (holoProfileSq ℓ j ((n : ℝ) * y)) *
          Real.sqrt (holoProfileSq ℓ j' ((m' : ℝ) * y)) / y ^ 2)
      (Set.Icc (a * Y) (b * Y)) := by
    refine ContinuousOn.div₀ ?_ (continuous_id.pow 2).continuousOn ?_
    · exact ((continuous_const.mul
        (Continuous.sqrt ((continuous_holoProfileSq ℓ j).comp
          (continuous_const.mul continuous_id)))).mul
        (Continuous.sqrt ((continuous_holoProfileSq ℓ j').comp
          (continuous_const.mul continuous_id)))).continuousOn
    · intro y hy
      exact pow_ne_zero 2 (lt_of_lt_of_le haY_pos hy.1).ne'
  have hlhs_int : IntegrableOn
      (fun y : ℝ =>
        (Real.pi ^ 2 / (6 * L)) *
          Real.sqrt (holoProfileSq ℓ j ((n : ℝ) * y)) *
          Real.sqrt (holoProfileSq ℓ j' ((m' : ℝ) * y)) / y ^ 2)
      (Set.Icc (a * Y) (b * Y)) volume := hlhs_contOn.integrableOn_Icc
  have hrhs_int : IntegrableOn
      (fun y : ℝ => (Real.pi ^ 2 / (6 * a * L * Y)) * (F y * G y))
      (Set.Icc (a * Y) (b * Y)) volume :=
    (continuous_const.mul (hF_cont.mul hG_cont)).integrableOn_Icc
  have hpt : ∀ y ∈ Set.Icc (a * Y) (b * Y),
      (Real.pi ^ 2 / (6 * L)) *
        Real.sqrt (holoProfileSq ℓ j ((n : ℝ) * y)) *
        Real.sqrt (holoProfileSq ℓ j' ((m' : ℝ) * y)) / y ^ 2 ≤
      (Real.pi ^ 2 / (6 * a * L * Y)) * (F y * G y) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le haY_pos hy.1
    have hprof_n : holoProfileSq ℓ j ((n : ℝ) * y) =
        y * (cn * laguerreDensity α j (cn * y)) := by
      unfold holoProfileSq α cn
      have harg : 4 * Real.pi * ((n : ℝ) * y) = (4 * Real.pi * (n : ℝ)) * y := by ring
      rw [harg]
      ring
    have hprof_m : holoProfileSq ℓ j' ((m' : ℝ) * y) =
        y * (cm * laguerreDensity α j' (cm * y)) := by
      unfold holoProfileSq α cm
      have harg : 4 * Real.pi * ((m' : ℝ) * y) = (4 * Real.pi * (m' : ℝ)) * y := by ring
      rw [harg]
      ring
    have hsq_n : Real.sqrt (holoProfileSq ℓ j ((n : ℝ) * y)) = Real.sqrt y * F y := by
      rw [hprof_n, Real.sqrt_mul hy_pos.le]
    have hsq_m : Real.sqrt (holoProfileSq ℓ j' ((m' : ℝ) * y)) = Real.sqrt y * G y := by
      rw [hprof_m, Real.sqrt_mul hy_pos.le]
    rw [hsq_n, hsq_m]
    have hy_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    have hnum_eq :
        (Real.pi ^ 2 / (6 * L)) * (Real.sqrt y * F y) * (Real.sqrt y * G y) / y ^ 2 =
          (Real.pi ^ 2 / (6 * L)) * ((F y * G y) / y) := by
      have : (Real.pi ^ 2 / (6 * L)) * (Real.sqrt y * F y) * (Real.sqrt y * G y) =
          (Real.pi ^ 2 / (6 * L)) * (F y * G y) * (Real.sqrt y * Real.sqrt y) := by ring
      rw [this, hy_sq]
      rw [div_eq_iff (pow_ne_zero 2 hy_pos.ne')]
      have hdiv : ((Real.pi ^ 2 / (6 * L)) * ((F y * G y) / y)) * y ^ 2 =
          (Real.pi ^ 2 / (6 * L)) * (((F y * G y) / y) * y) * y := by ring
      rw [hdiv, div_mul_cancel₀ _ hy_pos.ne']
    rw [hnum_eq]
    have hFG_nn : 0 ≤ F y * G y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hdiv_le : (F y * G y) / y ≤ (F y * G y) / (a * Y) :=
      div_le_div_of_nonneg_left hFG_nn haY_pos hy.1
    have hconst_eq : (Real.pi ^ 2 / (6 * L)) * ((F y * G y) / (a * Y)) =
        (Real.pi ^ 2 / (6 * a * L * Y)) * (F y * G y) := by
      field_simp [ha.ne', hL.ne', hY.ne'] <;> ring
    calc (Real.pi ^ 2 / (6 * L)) * ((F y * G y) / y)
        ≤ (Real.pi ^ 2 / (6 * L)) * ((F y * G y) / (a * Y)) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (Real.pi ^ 2 / (6 * a * L * Y)) * (F y * G y) := hconst_eq
  have hF_sq_eq : ∫ y in Set.Icc (a * Y) (b * Y), (F y) ^ 2 =
      ∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y) (4 * Real.pi * b * (n : ℝ) * Y),
        laguerreDensity α j x := by
    have hcongr : ∫ y in Set.Icc (a * Y) (b * Y), (F y) ^ 2 =
        ∫ y in Set.Icc (a * Y) (b * Y), cn * laguerreDensity α j (cn * y) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      have hy_nn : 0 ≤ y := (lt_of_lt_of_le haY_pos hy.1).le
      have hcny_nn : 0 ≤ cn * y := mul_nonneg hcn_pos.le hy_nn
      exact Real.sq_sqrt (mul_nonneg hcn_pos.le (laguerreDensity_nonneg α j hcny_nn))
    rw [hcongr, setIntegral_Icc_comp_mul_left (laguerreDensity α j) habY hcn_pos]
    have h1 : cn * (a * Y) = 4 * Real.pi * a * (n : ℝ) * Y := by unfold cn; ring
    have h2 : cn * (b * Y) = 4 * Real.pi * b * (n : ℝ) * Y := by unfold cn; ring
    rw [h1, h2]
  have hG_sq_eq : ∫ y in Set.Icc (a * Y) (b * Y), (G y) ^ 2 =
      ∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y) (4 * Real.pi * b * (m' : ℝ) * Y),
        laguerreDensity α j' x := by
    have hcongr : ∫ y in Set.Icc (a * Y) (b * Y), (G y) ^ 2 =
        ∫ y in Set.Icc (a * Y) (b * Y), cm * laguerreDensity α j' (cm * y) := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      have hy_nn : 0 ≤ y := (lt_of_lt_of_le haY_pos hy.1).le
      have hcmy_nn : 0 ≤ cm * y := mul_nonneg hcm_pos.le hy_nn
      exact Real.sq_sqrt (mul_nonneg hcm_pos.le (laguerreDensity_nonneg α j' hcmy_nn))
    rw [hcongr, setIntegral_Icc_comp_mul_left (laguerreDensity α j') habY hcm_pos]
    have h1 : cm * (a * Y) = 4 * Real.pi * a * (m' : ℝ) * Y := by unfold cm; ring
    have h2 : cm * (b * Y) = 4 * Real.pi * b * (m' : ℝ) * Y := by unfold cm; ring
    rw [h1, h2]
  calc ∫ y in Set.Icc (a * Y) (b * Y),
        (Real.pi ^ 2 / (6 * L)) *
          Real.sqrt (holoProfileSq ℓ j ((n : ℝ) * y)) *
          Real.sqrt (holoProfileSq ℓ j' ((m' : ℝ) * y)) / y ^ 2
      ≤ ∫ y in Set.Icc (a * Y) (b * Y),
          (Real.pi ^ 2 / (6 * a * L * Y)) * (F y * G y) :=
        setIntegral_mono_on hlhs_int hrhs_int measurableSet_Icc hpt
    _ = (Real.pi ^ 2 / (6 * a * L * Y)) *
          ∫ y in Set.Icc (a * Y) (b * Y), F y * G y :=
        integral_const_mul _ _
    _ ≤ (Real.pi ^ 2 / (6 * a * L * Y)) *
          (Real.sqrt (∫ y in Set.Icc (a * Y) (b * Y), (F y) ^ 2) *
           Real.sqrt (∫ y in Set.Icc (a * Y) (b * Y), (G y) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_Icc_mul_le_sqrt_mul_sqrt hF_cont hG_cont) (by positivity)
    _ = (Real.pi ^ 2 / (6 * a * L * Y)) *
          (Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
              (4 * Real.pi * b * (n : ℝ) * Y),
            laguerreDensity (2 * ℓ - 1) j x) *
           Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
              (4 * Real.pi * b * (m' : ℝ) * Y),
            laguerreDensity (2 * ℓ - 1) j' x)) := by
        rw [hF_sq_eq, hG_sq_eq]

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h : (∑ x ∈ s ∪ t, f x) + ∑ x ∈ s ∩ t, f x = (∑ x ∈ s, f x) + (∑ x ∈ t, f x) :=
    Finset.sum_union_inter
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (B : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion B, f x ≤ ∑ a ∈ s, ∑ x ∈ B a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (B a) (s.biUnion B) hf).trans (add_le_add le_rfl ih)

private lemma exists_dyadic_block_of_le_two_pow :
    ∀ (K n : ℕ), 1 ≤ n → n ≤ 2 ^ K → n = 1 ∨ ∃ m < K, 2 ^ m < n ∧ n ≤ 2 * 2 ^ m := by
  intro K
  induction K with
  | zero =>
    intro n hn1 hn2
    left
    omega
  | succ K ih =>
    intro n hn1 hn2
    by_cases hle : n ≤ 2 ^ K
    · rcases ih n hn1 hle with rfl | ⟨m, hmK, h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, by omega, h1, h2⟩
    · right
      refine ⟨K, by omega, by omega, ?_⟩
      have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      omega

private lemma sum_setIntegral_dyadic_band_le (α j : ℕ) (S : Finset ℕ)
    {u₀ v₀ : ℝ} {M : ℕ} (hu₀ : 0 < u₀) (hratio : v₀ / u₀ ≤ (M : ℝ)) :
    ∑ m ∈ S, ∫ x in Set.Ioc (u₀ * ((2 ^ m : ℕ) : ℝ)) (v₀ * ((2 ^ m : ℕ) : ℝ)),
      laguerreDensity α j x ≤ (M : ℝ) := by
  classical
  let E : ℕ → Set ℝ := fun m =>
    Set.Ioc (u₀ * ((2 ^ m : ℕ) : ℝ)) (v₀ * ((2 ^ m : ℕ) : ℝ))
  have hg_int : IntegrableOn (laguerreDensity α j) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_laguerreDensity_Ioi α j
  have hE_sub : ∀ m : ℕ, E m ⊆ Set.Ioi (0 : ℝ) := by
    intro m x hx
    have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (pow_pos (by norm_num : 0 < 2) m)
    exact Set.mem_Ioi.mpr (lt_trans (mul_pos hu₀ hpow) hx.1)
  have hind_eq : ∀ m : ℕ,
      ∫ x in E m, laguerreDensity α j x =
        ∫ x in Set.Ioi (0 : ℝ), (E m).indicator (laguerreDensity α j) x := by
    intro m
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (hE_sub m)]
  have hind_int : ∀ m ∈ S,
      IntegrableOn ((E m).indicator (laguerreDensity α j)) (Set.Ioi (0 : ℝ)) volume :=
    fun m _ => hg_int.indicator measurableSet_Ioc
  have hsum_int : IntegrableOn
      (fun x => ∑ m ∈ S, (E m).indicator (laguerreDensity α j) x) (Set.Ioi (0 : ℝ)) volume :=
    integrable_finsetSum S fun m hm => hind_int m hm
  have hM_int : IntegrableOn
      (fun x => (M : ℝ) * laguerreDensity α j x) (Set.Ioi (0 : ℝ)) volume :=
    Integrable.const_mul hg_int (M : ℝ)
  calc ∑ m ∈ S, ∫ x in E m, laguerreDensity α j x
      = ∑ m ∈ S, ∫ x in Set.Ioi (0 : ℝ), (E m).indicator (laguerreDensity α j) x :=
        Finset.sum_congr rfl fun m _ => hind_eq m
    _ = ∫ x in Set.Ioi (0 : ℝ), ∑ m ∈ S, (E m).indicator (laguerreDensity α j) x :=
        (integral_finsetSum S fun m hm => hind_int m hm).symm
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), (M : ℝ) * laguerreDensity α j x := by
        refine setIntegral_mono_on hsum_int hM_int measurableSet_Ioi fun x hx => ?_
        have hg_nn : 0 ≤ laguerreDensity α j x :=
          laguerreDensity_nonneg α j (Set.mem_Ioi.mp hx).le
        have hpt_eq : ∑ m ∈ S, (E m).indicator (laguerreDensity α j) x =
            ((S.filter (fun m => x ∈ E m)).card : ℝ) * laguerreDensity α j x := by
          calc ∑ m ∈ S, (E m).indicator (laguerreDensity α j) x
              = ∑ m ∈ S, if x ∈ E m then laguerreDensity α j x else 0 := by
                refine Finset.sum_congr rfl fun m _ => ?_
                by_cases hxm : x ∈ E m <;> simp [Set.indicator, hxm]
            _ = ∑ _m ∈ S.filter (fun m => x ∈ E m), laguerreDensity α j x := by
                rw [Finset.sum_filter]
            _ = ((S.filter (fun m => x ∈ E m)).card : ℝ) * laguerreDensity α j x := by
                simp [Finset.sum_const, nsmul_eq_mul]
        rw [hpt_eq]
        have hcard : (S.filter (fun m => x ∈ E m)).card ≤ M := by
          let S' := S.filter (fun m => x ∈ E m)
          by_cases hne : S'.Nonempty
          · let m₀ : ℕ := S'.min' hne
            have hm₀_mem : m₀ ∈ S' := Finset.min'_mem S' hne
            have hx_le : x ≤ v₀ * ((2 ^ m₀ : ℕ) : ℝ) := (Finset.mem_filter.mp hm₀_mem).2.2
            have hsub : S' ⊆ Finset.Ico m₀ (m₀ + M) := by
              intro m hm
              have hm₀_le : m₀ ≤ m := Finset.min'_le S' m hm
              have hu_lt : u₀ * ((2 ^ m : ℕ) : ℝ) < x := (Finset.mem_filter.mp hm).2.1
              have hpow_split : 2 ^ m = 2 ^ (m - m₀) * 2 ^ m₀ := by
                rw [← pow_add, Nat.sub_add_cancel hm₀_le]
              have hpow_pos : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by
                exact_mod_cast (pow_pos (by norm_num : 0 < 2) m₀)
              have hlt1 : (u₀ * ((2 ^ (m - m₀) : ℕ) : ℝ)) * ((2 ^ m₀ : ℕ) : ℝ) <
                  v₀ * ((2 ^ m₀ : ℕ) : ℝ) := by
                have hcast : ((2 ^ m : ℕ) : ℝ) =
                    ((2 ^ (m - m₀) : ℕ) : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
                  exact_mod_cast hpow_split
                have hchain : u₀ * ((2 ^ m : ℕ) : ℝ) < v₀ * ((2 ^ m₀ : ℕ) : ℝ) :=
                  lt_of_lt_of_le hu_lt hx_le
                rw [hcast] at hchain
                linarith
              have hlt2 : u₀ * ((2 ^ (m - m₀) : ℕ) : ℝ) < v₀ :=
                lt_of_mul_lt_mul_right hlt1 hpow_pos.le
              have hlt3 : ((2 ^ (m - m₀) : ℕ) : ℝ) < (M : ℝ) := by
                have hdiv : ((2 ^ (m - m₀) : ℕ) : ℝ) < v₀ / u₀ := by
                  rw [lt_div_iff₀' hu₀]
                  exact hlt2
                exact lt_of_lt_of_le hdiv hratio
              have hM_pow : (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
                exact_mod_cast M.lt_two_pow_self.le
              have hnat_lt : 2 ^ (m - m₀) < 2 ^ M := by
                exact_mod_cast (lt_of_lt_of_le hlt3 hM_pow)
              have hdiff_lt : m - m₀ < M := by
                by_contra hge
                have hge' : M ≤ m - m₀ := by omega
                have hpow_ge : 2 ^ M ≤ 2 ^ (m - m₀) := Nat.pow_le_pow_right (by norm_num) hge'
                omega
              exact Finset.mem_Ico.mpr ⟨hm₀_le, by omega⟩
            calc S'.card
                ≤ (Finset.Ico m₀ (m₀ + M)).card := Finset.card_le_card hsub
              _ = m₀ + M - m₀ := Nat.card_Ico m₀ (m₀ + M)
              _ = M := by omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            change S'.card ≤ M
            rw [hne, Finset.card_empty]
            exact Nat.zero_le M
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hg_nn
    _ = (M : ℝ) * ∫ x in Set.Ioi (0 : ℝ), laguerreDensity α j x :=
        integral_const_mul (M : ℝ) _
    _ = (M : ℝ) := by rw [integral_laguerreDensity_Ioi, mul_one]

set_option maxHeartbeats 800000 in
/-- **Appendix D.4 (`eq. (9.11)`, 3-range dyadic unfolded shifted-sum bound for discrete series):**
    For `ℓ + j ≤ ℓ²`, `Y ∈ [(log ℓ)^{-3/2}, (log ℓ)^{3/2}]`, `1 ≤ |h| ≤ (log ℓ)²`, and `Z_holo`
    bounding dyadic shifted sums on `[ℓ^{1/5}, ℓ^3]`, splitting `n ≥ 1` (`n + h > 0`) into
    `n ≤ 2 ℓ^{1/5}` (Markov low tail `target5`), dyadic `ℓ^{1/5} ≤ N ≤ ℓ^3` (Cauchy–Schwarz +
    finite band overlap), and `N > ℓ^3` (Markov high tail `m = 8`) yields `O_{a,b}((Z_holo + (log ℓ)^{-3}) / Y)`. -/
theorem holo_unfolded_shifted_sum_bound (inp : PublishedAutomorphicInputs)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (L₁ : ℕ) (C : ℝ), 6 ≤ L₁ ∧ 0 < C ∧
      ∀ (f : HoloHeckeCuspForm) (Y Z_holo : ℝ) (j j' : ℕ) (h : ℤ),
        L₁ ≤ f.ℓ →
        0 ≤ Z_holo →
        (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) ≤ Y →
        Y ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) →
        ((f.ℓ + j : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ 2 →
        1 ≤ |h| →
        (|h| : ℝ) ≤ (Real.log (f.ℓ : ℝ)) ^ 2 →
        (∀ (m : ℕ),
          let N : ℕ := 2 ^ m
          (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 →
          (1 / ((N : ℝ) * inp.L_ad_holo f)) *
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
              |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| ≤ Z_holo) →
        (∑' n : ℕ,
          if n = 0 ∨ ¬ (0 < (n : ℤ) + h) then (0 : ℝ) else
            (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
              Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                Real.sqrt (holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2) ≤
          C * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hCHL : 0 < inp.C_HL := inp.hC_HL
  have hcDel : 0 < cDel := cDel_pos
  let M_ov : ℕ := ⌈(8 * b) / a⌉₊ + 1
  have hM_ov_pos : (0 : ℝ) < (M_ov : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let C₁ : ℝ :=
    (cDel ^ 2 * Real.pi ^ 2 * Real.sqrt (8 * Real.pi * b) / (3 * a)) *
      inp.C_HL * (40 : ℝ) ^ (8 : ℕ)
  let C₂ : ℝ := (Real.pi ^ 2 / (3 * a)) * (M_ov : ℝ)
  let C₃ : ℝ :=
    2 * cDel ^ 2 * (Real.pi ^ 2 / (6 * a)) * ((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) *
      inp.C_HL * (21 : ℝ) ^ (21 : ℕ)
  have hC₁_pos : 0 < C₁ := by unfold C₁; positivity
  have hC₂_pos : 0 < C₂ := by unfold C₂; positivity
  have hC₃_pos : 0 < C₃ := by unfold C₃; positivity
  refine ⟨holoL1, C₁ + C₂ + C₃, six_le_holoL1, by positivity, ?_⟩
  intro f Y Z_holo j j' h hℓ hZ_nn hY_low hY_high hj hh1 hh_up hZ
  have _ := hh1
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hL_inv : (inp.L_ad_holo f)⁻¹ ≤ inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4 :=
    hl94_holo_le_log_pow_four inp f hℓ
  have hlog4 : 4 ≤ Real.log (f.ℓ : ℝ) := four_le_log_of_holoL1 hℓ
  have hlog_pos : 0 < Real.log (f.ℓ : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (f.ℓ : ℝ) := by linarith
  have hℓ6 : 6 ≤ f.ℓ := f.hℓ
  have hℓ1 : (1 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ f.ℓ)
  have hℓ_pos : (0 : ℝ) < (f.ℓ : ℝ) := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog_pos _) hY_low
  have hsqrtY_le : Real.sqrt Y ≤ Real.log (f.ℓ : ℝ) := by
    have hY_le_sq : Y ≤ (Real.log (f.ℓ : ℝ)) ^ 2 := by
      calc Y ≤ (Real.log (f.ℓ : ℝ)) ^ ((3 : ℝ) / 2) := hY_high
        _ ≤ (Real.log (f.ℓ : ℝ)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ = (Real.log (f.ℓ : ℝ)) ^ 2 := Real.rpow_ofNat _ 2
    calc Real.sqrt Y
        ≤ Real.sqrt ((Real.log (f.ℓ : ℝ)) ^ 2) := Real.sqrt_le_sqrt hY_le_sq
      _ = Real.log (f.ℓ : ℝ) := Real.sqrt_sq hlog_pos.le
  have hinvY_le : 1 / Y ≤ (Real.log (f.ℓ : ℝ)) ^ 2 := by
    have hsq_inv_le : 1 / (Real.log (f.ℓ : ℝ)) ^ 2 ≤ Y := by
      calc 1 / (Real.log (f.ℓ : ℝ)) ^ 2
          = ((Real.log (f.ℓ : ℝ)) ^ (2 : ℝ))⁻¹ := by
            rw [Real.rpow_ofNat, one_div]
        _ = (Real.log (f.ℓ : ℝ)) ^ (-2 : ℝ) := (Real.rpow_neg hlog_pos.le 2).symm
        _ ≤ (Real.log (f.ℓ : ℝ)) ^ (-(3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
        _ ≤ Y := hY_low
    rw [div_le_iff₀ hY_pos]
    have hpos_sq : 0 < (Real.log (f.ℓ : ℝ)) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsq_inv_le hpos_sq.le
    rwa [mul_one_div_cancel hpos_sq.ne'] at hmul
  have hzpow3_eq : (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) = 1 / (Real.log (f.ℓ : ℝ)) ^ 3 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  let α : ℕ := 2 * f.ℓ - 1
  have hα1 : 1 ≤ α := by unfold α; omega
  have hℓ_le_α : (f.ℓ : ℝ) ≤ (α : ℝ) := by
    have : f.ℓ ≤ α := by unfold α; omega
    exact_mod_cast this
  have hjα : ((j + α + 1 : ℕ) : ℝ) ≤ 2 * (f.ℓ : ℝ) ^ 2 := by
    have hnat : j + α + 1 = (f.ℓ + j) + f.ℓ := by unfold α; omega
    have hcast : ((j + α + 1 : ℕ) : ℝ) = ((f.ℓ + j : ℕ) : ℝ) + (f.ℓ : ℝ) := by
      exact_mod_cast hnat
    have hℓ_le_sq : (f.ℓ : ℝ) ≤ (f.ℓ : ℝ) ^ 2 := by nlinarith
    linarith
  let term : ℕ → ℝ := fun n =>
    if n = 0 ∨ ¬ (0 < (n : ℤ) + h) then (0 : ℝ) else
      (|f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| /
        Real.sqrt ((n : ℝ) * (((n : ℤ) + h).toNat : ℝ))) *
      ∫ y in Set.Icc (a * Y) (b * Y),
        (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
          Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
          Real.sqrt (holoProfileSq f.ℓ j' ((((n : ℤ) + h).toNat : ℝ) * y)) / y ^ 2
  have hterm0 : term 0 = 0 := if_pos (Or.inl rfl)
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := by
    intro n
    dsimp only [term]
    split_ifs with hcond
    · exact le_rfl
    · refine mul_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_
      refine setIntegral_nonneg measurableSet_Icc fun y _ => ?_
      positivity
  refine Real.tsum_le_of_sum_range_le hterm_nn fun K => ?_
  let A₁ : Finset ℕ := Finset.Icc 1 ⌊2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)⌋₊
  let S₂ : Finset ℕ :=
    (Finset.range K).filter (fun m : ℕ => f.ℓ ≤ (2 ^ m) ^ 5 ∧ 2 ^ m ≤ f.ℓ ^ 3)
  let A₂ : Finset ℕ := S₂.biUnion (fun m : ℕ => Finset.Ioc (2 ^ m) (2 * 2 ^ m))
  let A₃ : Finset ℕ := (Finset.range K).filter (fun n : ℕ => f.ℓ ^ 3 < n)
  have hrange_erase : ∑ n ∈ Finset.range K, term n =
      ∑ n ∈ (Finset.range K).erase 0, term n := by
    cases K with
    | zero => simp
    | succ K' =>
      have h0mem : 0 ∈ Finset.range (K' + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ K')
      rw [← Finset.add_sum_erase _ _ h0mem, hterm0, zero_add]
  have hcover : (Finset.range K).erase 0 ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro n hn
    have hn_ne : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hn_memK : n ∈ Finset.range K := (Finset.mem_erase.mp hn).2
    have hn_ltK : n < K := Finset.mem_range.mp hn_memK
    have hn1 : 1 ≤ n := by omega
    by_cases hgt3 : f.ℓ ^ 3 < n
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn_memK, hgt3⟩))
    · by_cases hmem2 : n ∈ A₂
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hmem2)))
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
        refine Finset.mem_Icc.mpr ⟨hn1, ?_⟩
        have hn_le_pow : n ≤ 2 ^ K := hn_ltK.le.trans K.lt_two_pow_self.le
        rcases exists_dyadic_block_of_le_two_pow K n hn1 hn_le_pow with rfl | ⟨m, hmK, hm1, hm2⟩
        · refine Nat.le_floor ?_
          have h1r : (1 : ℝ) ≤ (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) :=
            Real.one_le_rpow hℓ1 (by norm_num)
          push_cast
          linarith
        · have hm_le3 : 2 ^ m ≤ f.ℓ ^ 3 := by omega
          have hm_not_S₂ : m ∉ S₂ := by
            intro hmS₂
            exact hmem2 (Finset.mem_biUnion.mpr ⟨m, hmS₂, Finset.mem_Ioc.mpr ⟨hm1, hm2⟩⟩)
          have hlt5 : (2 ^ m) ^ 5 < f.ℓ := by
            by_contra hge5
            have hge5' : f.ℓ ≤ (2 ^ m) ^ 5 := by omega
            exact hm_not_S₂ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmK, hge5', hm_le3⟩)
          have hm_rpow : ((2 ^ m : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) := by
            have hcast5 : ((2 ^ m : ℕ) : ℝ) ^ (5 : ℝ) ≤ (f.ℓ : ℝ) := by
              rw [Real.rpow_ofNat, ← Nat.cast_pow]
              exact Nat.cast_le.mpr hlt5.le
            calc ((2 ^ m : ℕ) : ℝ)
                = (((2 ^ m : ℕ) : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
                  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
                  norm_num
              _ ≤ (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) :=
                  Real.rpow_le_rpow (by positivity) hcast5 (by norm_num)
          refine Nat.le_floor ?_
          have hn_le_2m : (n : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hm2
          linarith
  have hsplit : ∑ n ∈ Finset.range K, term n ≤
      (∑ n ∈ A₁, term n) +
      (∑ m ∈ S₂, ∑ n ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), term n) +
      (∑ n ∈ A₃, term n) := by
    rw [hrange_erase]
    calc ∑ n ∈ (Finset.range K).erase 0, term n
        ≤ ∑ n ∈ A₁ ∪ A₂ ∪ A₃, term n :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun i _ _ => hterm_nn i
      _ ≤ (∑ n ∈ A₁ ∪ A₂, term n) + (∑ n ∈ A₃, term n) :=
          sum_union_le_of_nonneg (A₁ ∪ A₂) A₃ hterm_nn
      _ ≤ ((∑ n ∈ A₁, term n) + (∑ n ∈ A₂, term n)) + (∑ n ∈ A₃, term n) :=
          add_le_add (sum_union_le_of_nonneg A₁ A₂ hterm_nn) le_rfl
      _ ≤ ((∑ n ∈ A₁, term n) + (∑ m ∈ S₂, ∑ n ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), term n)) +
            (∑ n ∈ A₃, term n) :=
          add_le_add
            (add_le_add le_rfl (sum_biUnion_le_of_nonneg S₂ _ hterm_nn)) le_rfl
  -- Bound 1: Low range `A₁ = Icc 1 ⌊2 * ℓ^{1/5}⌋₊`
  have hbound1 : ∑ n ∈ A₁, term n ≤ C₁ * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) / Y := by
    let B_low : ℝ := 8 * Real.pi * b * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) * Y
    have hB_low_pos : 0 < B_low := by unfold B_low; positivity
    let per_low : ℝ :=
      cDel ^ 2 * (Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
        (Real.sqrt (8 * Real.pi * b * Y) / (f.ℓ : ℝ) ^ ((2 : ℝ) / 5))
    have hper_low_nn : 0 ≤ per_low := by unfold per_low; positivity
    have hterm_low : ∀ n ∈ A₁, term n ≤ per_low := by
      intro n hnA₁
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnA₁).1
      have hn_le_fl : n ≤ ⌊2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := (Finset.mem_Icc.mp hnA₁).2
      have hn_le_2r : (n : ℝ) ≤ 2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) :=
        (by exact_mod_cast hn_le_fl : (n : ℝ) ≤ (⌊2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      dsimp only [term]
      split_ifs with hcond
      · exact hper_low_nn
      · push_neg at hcond
        let m' : ℕ := ((n : ℤ) + h).toNat
        have hm'1 : 1 ≤ m' := by
          have : 1 ≤ (n : ℤ) + h := by omega
          have hto : ((m' : ℕ) : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hcond.2.le
          omega
        have hcoeff := heckeEig_prod_div_sqrt_le inp f hn1 hm'1
        have hint := holo_profile_shifted_integral_le ha hab hY_pos hL_pos f.ℓ j j' n m' hn1 hm'1
        have hsub2 : Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y) ⊆ Set.Ioi (0 : ℝ) := by
          intro x hx
          have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
          exact Set.mem_Ioi.mpr (lt_trans (by positivity) hx.1)
        have hsq2 : Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x) ≤ 1 := by
          calc Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
                (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x)
              ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (setIntegral_laguerreDensity_le_one α j' hsub2)
            _ = 1 := Real.sqrt_one
        have hsub1 : Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
            (4 * Real.pi * b * (n : ℝ) * Y) ⊆ Set.Ioo (0 : ℝ) B_low := by
          intro x hx
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          refine ⟨lt_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
          unfold B_low
          have : 4 * Real.pi * b * (n : ℝ) * Y ≤
              4 * Real.pi * b * (2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) * Y := by
            have h4bY : 0 ≤ 4 * Real.pi * b * Y := by positivity
            nlinarith
          linarith
        have hIoo_int : IntegrableOn (laguerreDensity α j) (Set.Ioo (0 : ℝ) B_low) volume :=
          (integrableOn_laguerreDensity_Ioi α j).mono_set Set.Ioo_subset_Ioi_self
        have hmarkov_low : ∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
            (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x ≤
            (8 * Real.pi * b * Y) / ((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by
          calc ∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
                (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x
              ≤ ∫ x in Set.Ioo (0 : ℝ) B_low, laguerreDensity α j x := by
                refine setIntegral_mono_set hIoo_int ?_ hsub1.eventuallySubset
                exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
                  laguerreDensity_nonneg α j hx.1.le
            _ ≤ B_low / (α : ℝ) :=
                (target5_laguerre_exact_moments.2.2.2.2.2.2.2 α j 1 B_low hα1 le_rfl hB_low_pos).1
            _ ≤ B_low / (f.ℓ : ℝ) :=
                div_le_div_of_nonneg_left hB_low_pos.le hℓ_pos hℓ_le_α
            _ = (8 * Real.pi * b * Y) / ((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by
                unfold B_low
                have hℓ_split : (f.ℓ : ℝ) =
                    (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) * ((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by
                  rw [← Real.rpow_natCast ((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) 2,
                    ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_add hℓ_pos]
                  norm_num
                have hrpow1_ne : (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≠ 0 :=
                  (Real.rpow_pos_of_pos hℓ_pos _).ne'
                have hrpow2_ne : ((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 ≠ 0 := by positivity
                nth_rw 2 [hℓ_split]
                rw [div_eq_div_iff (mul_ne_zero hrpow1_ne hrpow2_ne) hrpow2_ne]
                ring
        have hsq1 : Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
            (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x) ≤
            Real.sqrt (8 * Real.pi * b * Y) / (f.ℓ : ℝ) ^ ((2 : ℝ) / 5) := by
          calc Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
                (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x)
              ≤ Real.sqrt ((8 * Real.pi * b * Y) / ((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) ^ 2) :=
                Real.sqrt_le_sqrt hmarkov_low
            _ = Real.sqrt (8 * Real.pi * b * Y) /
                  Real.sqrt (((f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) ^ 2) :=
                Real.sqrt_div (by positivity) _
            _ = Real.sqrt (8 * Real.pi * b * Y) / (f.ℓ : ℝ) ^ ((2 : ℝ) / 5) := by
                rw [Real.sqrt_sq (by positivity)]
        have hint_le : ∫ y in Set.Icc (a * Y) (b * Y),
            (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
              Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
              Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2 ≤
            (Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
              (Real.sqrt (8 * Real.pi * b * Y) / (f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) := by
          have hprod_sq :
              Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
                  (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x) *
                Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
                  (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x) ≤
              (Real.sqrt (8 * Real.pi * b * Y) / (f.ℓ : ℝ) ^ ((2 : ℝ) / 5)) * 1 :=
            mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
          rw [mul_one] at hprod_sq
          exact hint.trans (mul_le_mul_of_nonneg_left hprod_sq (by positivity))
        calc (|f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ))) *
              ∫ y in Set.Icc (a * Y) (b * Y),
                (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                  Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                  Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2
            ≤ cDel ^ 2 * ((Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
                (Real.sqrt (8 * Real.pi * b * Y) / (f.ℓ : ℝ) ^ ((2 : ℝ) / 5))) :=
              mul_le_mul hcoeff hint_le
                (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (by positivity)
          _ = per_low := by unfold per_low; ring
    have hcard_A₁ : (A₁.card : ℝ) ≤ 2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) := by
      have hcard_nat : A₁.card = ⌊2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)⌋₊ := by
        unfold A₁
        rw [Nat.card_Icc]
        omega
      rw [hcard_nat]
      exact Nat.floor_le (by positivity)
    have hsum_A₁ : ∑ n ∈ A₁, term n ≤ (2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) * per_low := by
      calc ∑ n ∈ A₁, term n
          ≤ ∑ _n ∈ A₁, per_low := Finset.sum_le_sum hterm_low
        _ = (A₁.card : ℝ) * per_low := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) * per_low :=
            mul_le_mul_of_nonneg_right hcard_A₁ hper_low_nn
    have hrpow_simp : (2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) * per_low =
        (cDel ^ 2 * Real.pi ^ 2 * Real.sqrt (8 * Real.pi * b) / (3 * a)) *
          ((inp.L_ad_holo f)⁻¹ * Real.sqrt Y / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) / Y := by
      unfold per_low
      rw [Real.sqrt_mul (by positivity : 0 ≤ 8 * Real.pi * b)]
      have h25 : (f.ℓ : ℝ) ^ ((2 : ℝ) / 5) =
          (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hℓ_pos]
        norm_num
      rw [h25]
      have hr1_ne : (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hℓ_pos _).ne'
      have ha_ne : a ≠ 0 := ha.ne'
      have hL_ne : inp.L_ad_holo f ≠ 0 := hL_pos.ne'
      have hY_ne : Y ≠ 0 := hY_pos.ne'
      rw [← inv_eq_one_div] at *
      field_simp [hr1_ne, ha_ne, hL_ne, hY_ne] <;> ring
    have hlog8 := log_pow_le_rpow hℓ1 8 (by omega) (by norm_num : (0 : ℝ) < 1 / 5)
    have h40 : (((8 : ℕ) : ℝ) / ((1 : ℝ) / 5)) = 40 := by norm_num
    rw [h40] at hlog8
    have hlog5_div : (Real.log (f.ℓ : ℝ)) ^ 5 / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤
        (40 : ℝ) ^ (8 : ℕ) * (1 / (Real.log (f.ℓ : ℝ)) ^ 3) := by
      have hpos3 : 0 < (Real.log (f.ℓ : ℝ)) ^ 3 := by positivity
      rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hℓ_pos _) hpos3]
      calc (Real.log (f.ℓ : ℝ)) ^ 5 * (Real.log (f.ℓ : ℝ)) ^ 3
          = (Real.log (f.ℓ : ℝ)) ^ 8 := by ring
        _ ≤ (40 : ℝ) ^ (8 : ℕ) * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) := hlog8
    have hcore1 : (inp.L_ad_holo f)⁻¹ * Real.sqrt Y / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤
        inp.C_HL * (40 : ℝ) ^ (8 : ℕ) * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) := by
      have hprod_L_Y : (inp.L_ad_holo f)⁻¹ * Real.sqrt Y ≤
          inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 5 := by
        calc (inp.L_ad_holo f)⁻¹ * Real.sqrt Y
            ≤ (inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4) * Real.log (f.ℓ : ℝ) :=
              mul_le_mul hL_inv hsqrtY_le (Real.sqrt_nonneg _) (by positivity)
          _ = inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 5 := by ring
      rw [hzpow3_eq]
      calc (inp.L_ad_holo f)⁻¹ * Real.sqrt Y / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)
          ≤ (inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 5) / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) :=
            div_le_div_of_nonneg_right hprod_L_Y (by positivity)
        _ = inp.C_HL * ((Real.log (f.ℓ : ℝ)) ^ 5 / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) :=
            mul_div_assoc _ _ _
        _ ≤ inp.C_HL * ((40 : ℝ) ^ (8 : ℕ) * (1 / (Real.log (f.ℓ : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left hlog5_div hCHL.le
        _ = inp.C_HL * (40 : ℝ) ^ (8 : ℕ) * (1 / (Real.log (f.ℓ : ℝ)) ^ 3) := by ring
    calc ∑ n ∈ A₁, term n
        ≤ (2 * (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) * per_low := hsum_A₁
      _ = (cDel ^ 2 * Real.pi ^ 2 * Real.sqrt (8 * Real.pi * b) / (3 * a)) *
            ((inp.L_ad_holo f)⁻¹ * Real.sqrt Y / (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)) / Y := hrpow_simp
      _ ≤ (cDel ^ 2 * Real.pi ^ 2 * Real.sqrt (8 * Real.pi * b) / (3 * a)) *
            (inp.C_HL * (40 : ℝ) ^ (8 : ℕ) * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y := by
          refine div_le_div_of_nonneg_right ?_ hY_pos.le
          exact mul_le_mul_of_nonneg_left hcore1 (by positivity)
      _ = C₁ * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) / Y := by unfold C₁; ring
  -- Bound 2: Intermediate dyadic range `m ∈ S₂` (`ℓ^{1/5} ≤ 2^m ≤ ℓ^3`)
  have hbound2 : ∑ m ∈ S₂, ∑ n ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), term n ≤
      C₂ * Z_holo / Y := by
    let u₁ : ℝ := 4 * Real.pi * a * Y
    let v₁ : ℝ := 8 * Real.pi * b * Y
    let u₂ : ℝ := 2 * Real.pi * a * Y
    let v₂ : ℝ := 16 * Real.pi * b * Y
    have hu₁_pos : 0 < u₁ := by unfold u₁; positivity
    have hu₂_pos : 0 < u₂ := by unfold u₂; positivity
    let I_band : ℕ → Set ℝ := fun m =>
      Set.Ioc (u₁ * ((2 ^ m : ℕ) : ℝ)) (v₁ * ((2 ^ m : ℕ) : ℝ))
    let J_band : ℕ → Set ℝ := fun m =>
      Set.Ioc (u₂ * ((2 ^ m : ℕ) : ℝ)) (v₂ * ((2 ^ m : ℕ) : ℝ))
    have hblock : ∀ m ∈ S₂, ∑ n ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), term n ≤
        (Z_holo * (Real.pi ^ 2 / (3 * a * Y))) *
          (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
           Real.sqrt (∫ x in J_band m, laguerreDensity α j' x)) := by
      intro m hmS₂
      let N : ℕ := 2 ^ m
      have hN_pos_nat : 0 < N := pow_pos (by norm_num) m
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
      have hN5 : f.ℓ ≤ N ^ 5 := (Finset.mem_filter.mp hmS₂).2.1
      have hN3 : N ≤ f.ℓ ^ 3 := (Finset.mem_filter.mp hmS₂).2.2
      have hN_low : (f.ℓ : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) := by
        have hcast5 : (f.ℓ : ℝ) ≤ (N : ℝ) ^ (5 : ℝ) := by
          rw [Real.rpow_ofNat]
          have : (f.ℓ : ℝ) ≤ ((N ^ 5 : ℕ) : ℝ) := by exact_mod_cast hN5
          push_cast at this
          exact this
        calc (f.ℓ : ℝ) ^ ((1 : ℝ) / 5)
            ≤ ((N : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) :=
              Real.rpow_le_rpow hℓ_pos.le hcast5 (by norm_num)
          _ = (N : ℝ) := by
              rw [← Real.rpow_mul hN_pos.le]
              norm_num
      have hN_high : (N : ℝ) ≤ (f.ℓ : ℝ) ^ 3 := by
        have : (N : ℝ) ≤ ((f.ℓ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hN3
        push_cast at this
        exact this
      have hZm := hZ m hN_low hN_high
      have hh_halfN : |(h : ℝ)| ≤ (N : ℝ) / 2 := by
        have h2log := (two_mul_log_sq_le_rpow_one_fifth hℓ).trans hN_low
        linarith
      have hfilter_eq : ∑ n ∈ Finset.Ioc N (2 * N), term n =
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h), term n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_ne0 : n ≠ 0 := by
          have : N < n := (Finset.mem_Ioc.mp hn).1
          omega
        by_cases hnh : 0 < (n : ℤ) + h
        · rw [if_pos hnh]
        · rw [if_neg hnh]
          dsimp only [term]
          exact if_pos (Or.inr hnh)
      rw [hfilter_eq]
      let blockWeight : ℝ :=
        (1 / ((N : ℝ) * inp.L_ad_holo f)) *
          ((Real.pi ^ 2 / (3 * a * Y)) *
            (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
             Real.sqrt (∫ x in J_band m, laguerreDensity α j' x)))
      have hterm_block : ∀ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
          term n ≤ |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| * blockWeight := by
        intro n hnF
        have hnIoc := (Finset.mem_filter.mp hnF).1
        have hnh : 0 < (n : ℤ) + h := (Finset.mem_filter.mp hnF).2
        have hn_gtN : N < n := (Finset.mem_Ioc.mp hnIoc).1
        have hn_le2N : n ≤ 2 * N := (Finset.mem_Ioc.mp hnIoc).2
        have hn_ne0 : n ≠ 0 := by omega
        have hn1 : 1 ≤ n := by omega
        let m' : ℕ := ((n : ℤ) + h).toNat
        have hm'1 : 1 ≤ m' := by
          have : 1 ≤ (n : ℤ) + h := by omega
          have hto : ((m' : ℕ) : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hnh.le
          omega
        have hm'_eq : (m' : ℝ) = (n : ℝ) + (h : ℝ) := by
          have hto : ((m' : ℕ) : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hnh.le
          exact_mod_cast hto
        have hn_r_gt : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn_gtN
        have hn_r_le : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_le2N
        have hh_bounds := abs_le.mp hh_halfN
        have hm'_low : (N : ℝ) / 2 ≤ (m' : ℝ) := by linarith
        have hm'_high : (m' : ℝ) ≤ 4 * (N : ℝ) := by linarith
        have hsqrt_nm_ge : (N : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * (m' : ℝ)) := by
          have hsq_le : ((N : ℝ) / 2) ^ 2 ≤ (n : ℝ) * (m' : ℝ) := by nlinarith
          calc (N : ℝ) / 2
              = Real.sqrt (((N : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt ((n : ℝ) * (m' : ℝ)) := Real.sqrt_le_sqrt hsq_le
        have hdiv_sqrt : |f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ)) ≤
            |f.heckeEig n * f.heckeEig m'| * (2 / (N : ℝ)) := by
          have h1 : |f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ)) ≤
              |f.heckeEig n * f.heckeEig m'| / ((N : ℝ) / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsqrt_nm_ge
          have h2 : |f.heckeEig n * f.heckeEig m'| / ((N : ℝ) / 2) =
              |f.heckeEig n * f.heckeEig m'| * (2 / (N : ℝ)) := by
            rw [div_eq_iff (by positivity : (N : ℝ) / 2 ≠ 0)]
            have : |f.heckeEig n * f.heckeEig m'| * (2 / (N : ℝ)) * ((N : ℝ) / 2) =
                |f.heckeEig n * f.heckeEig m'| * ((2 / (N : ℝ)) * ((N : ℝ) / 2)) := by ring
            rw [this, div_mul_div_comm, mul_comm 2 (N : ℝ),
              div_self (mul_ne_zero hN_pos.ne' (by norm_num)), mul_one]
          exact h1.trans_eq h2
        have hI_sub : Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
            (4 * Real.pi * b * (n : ℝ) * Y) ⊆ I_band m := by
          intro x hx
          refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2.le.trans ?_⟩
          · calc u₁ * ((2 ^ m : ℕ) : ℝ)
                = (4 * Real.pi * a * Y) * (N : ℝ) := rfl
              _ ≤ (4 * Real.pi * a * Y) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hn_r_gt.le (by positivity)
              _ = 4 * Real.pi * a * (n : ℝ) * Y := by ring
          · calc 4 * Real.pi * b * (n : ℝ) * Y
                = (4 * Real.pi * b * Y) * (n : ℝ) := by ring
              _ ≤ (4 * Real.pi * b * Y) * (2 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hn_r_le (by positivity)
              _ = (8 * Real.pi * b * Y) * (N : ℝ) := by ring
              _ = v₁ * ((2 ^ m : ℕ) : ℝ) := rfl
        have hJ_sub : Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y) ⊆ J_band m := by
          intro x hx
          refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2.le.trans ?_⟩
          · calc u₂ * ((2 ^ m : ℕ) : ℝ)
                = (4 * Real.pi * a * Y) * ((N : ℝ) / 2) := by
                  change (2 * Real.pi * a * Y) * (N : ℝ) = (4 * Real.pi * a * Y) * ((N : ℝ) / 2)
                  ring
              _ ≤ (4 * Real.pi * a * Y) * (m' : ℝ) :=
                  mul_le_mul_of_nonneg_left hm'_low (by positivity)
              _ = 4 * Real.pi * a * (m' : ℝ) * Y := by ring
          · calc 4 * Real.pi * b * (m' : ℝ) * Y
                = (4 * Real.pi * b * Y) * (m' : ℝ) := by ring
              _ ≤ (4 * Real.pi * b * Y) * (4 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hm'_high (by positivity)
              _ = (16 * Real.pi * b * Y) * (N : ℝ) := by ring
              _ = v₂ * ((2 ^ m : ℕ) : ℝ) := rfl
        have hI_Ioi : I_band m ⊆ Set.Ioi (0 : ℝ) := by
          intro x hx
          exact Set.mem_Ioi.mpr (lt_trans (mul_pos hu₁_pos hN_pos) hx.1)
        have hJ_Ioi : J_band m ⊆ Set.Ioi (0 : ℝ) := by
          intro x hx
          exact Set.mem_Ioi.mpr (lt_trans (mul_pos hu₂_pos hN_pos) hx.1)
        have hsqI : Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (n : ℝ) * Y)
            (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x) ≤
            Real.sqrt (∫ x in I_band m, laguerreDensity α j x) := by
          refine Real.sqrt_le_sqrt ?_
          refine setIntegral_mono_set
            ((integrableOn_laguerreDensity_Ioi α j).mono_set hI_Ioi) ?_ hI_sub.eventuallySubset
          exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
            laguerreDensity_nonneg α j (Set.mem_Ioi.mp (hI_Ioi hx)).le
        have hsqJ : Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x) ≤
            Real.sqrt (∫ x in J_band m, laguerreDensity α j' x) := by
          refine Real.sqrt_le_sqrt ?_
          refine setIntegral_mono_set
            ((integrableOn_laguerreDensity_Ioi α j').mono_set hJ_Ioi) ?_ hJ_sub.eventuallySubset
          exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
            laguerreDensity_nonneg α j' (Set.mem_Ioi.mp (hJ_Ioi hx)).le
        have hint := holo_profile_shifted_integral_le ha hab hY_pos hL_pos f.ℓ j j' n m' hn1 hm'1
        have hint_band : ∫ y in Set.Icc (a * Y) (b * Y),
            (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
              Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
              Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2 ≤
            (Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
              (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
               Real.sqrt (∫ x in J_band m, laguerreDensity α j' x)) := by
          refine hint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact mul_le_mul hsqI hsqJ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hterm_eq : term n =
            (|f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ))) *
            ∫ y in Set.Icc (a * Y) (b * Y),
              (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2 := by
          dsimp only [term, m']
          rw [if_neg]
          push_neg
          exact ⟨hn_ne0, hnh⟩
        rw [hterm_eq]
        calc (|f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ))) *
              ∫ y in Set.Icc (a * Y) (b * Y),
                (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                  Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                  Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2
            ≤ (|f.heckeEig n * f.heckeEig m'| * (2 / (N : ℝ))) *
                ((Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
                  (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
                   Real.sqrt (∫ x in J_band m, laguerreDensity α j' x))) :=
              mul_le_mul hdiv_sqrt hint_band
                (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (by positivity)
          _ = |f.heckeEig n * f.heckeEig m'| * blockWeight := by
              unfold blockWeight
              field_simp [hN_pos.ne', ha.ne', hL_pos.ne', hY_pos.ne'] <;> ring
      calc ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h), term n
          ≤ ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
              |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat| * blockWeight :=
            Finset.sum_le_sum hterm_block
        _ = (∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
              |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat|) * blockWeight :=
            (Finset.sum_mul _ _ _).symm
        _ = ((1 / ((N : ℝ) * inp.L_ad_holo f)) *
              ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
                |f.heckeEig n * f.heckeEig ((n : ℤ) + h).toNat|) *
              ((Real.pi ^ 2 / (3 * a * Y)) *
                (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
                 Real.sqrt (∫ x in J_band m, laguerreDensity α j' x))) := by
            unfold blockWeight
            ring
        _ ≤ Z_holo * ((Real.pi ^ 2 / (3 * a * Y)) *
              (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
               Real.sqrt (∫ x in J_band m, laguerreDensity α j' x))) := by
            refine mul_le_mul_of_nonneg_right hZm ?_
            exact mul_nonneg (by positivity)
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (Z_holo * (Real.pi ^ 2 / (3 * a * Y))) *
              (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
               Real.sqrt (∫ x in J_band m, laguerreDensity α j' x)) := by ring
    have hI_nn : ∀ i : ℕ, 0 ≤ ∫ x in I_band i, laguerreDensity α j x := by
      intro i
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hpow : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by norm_num) i)
      exact laguerreDensity_nonneg α j (lt_trans (mul_pos hu₁_pos hpow) hx.1).le
    have hJ_nn : ∀ i : ℕ, 0 ≤ ∫ x in J_band i, laguerreDensity α j' x := by
      intro i
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hpow : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by norm_num) i)
      exact laguerreDensity_nonneg α j' (lt_trans (mul_pos hu₂_pos hpow) hx.1).le
    have hratio1 : v₁ / u₁ ≤ (M_ov : ℝ) := by
      have heq : v₁ / u₁ = (2 * b) / a := by
        unfold u₁ v₁
        rw [div_eq_div_iff hu₁_pos.ne' ha.ne']
        ring
      rw [heq]
      have h2_le_8 : (2 * b) / a ≤ (8 * b) / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      have hceil : (8 * b) / a ≤ (⌈(8 * b) / a⌉₊ : ℝ) := Nat.le_ceil _
      have hM_ge : (⌈(8 * b) / a⌉₊ : ℝ) ≤ (M_ov : ℝ) := by
        unfold M_ov
        push_cast
        linarith
      exact h2_le_8.trans (hceil.trans hM_ge)
    have hratio2 : v₂ / u₂ ≤ (M_ov : ℝ) := by
      have heq : v₂ / u₂ = (8 * b) / a := by
        unfold u₂ v₂
        rw [div_eq_div_iff hu₂_pos.ne' ha.ne']
        ring
      rw [heq]
      have hceil : (8 * b) / a ≤ (⌈(8 * b) / a⌉₊ : ℝ) := Nat.le_ceil _
      have hM_ge : (⌈(8 * b) / a⌉₊ : ℝ) ≤ (M_ov : ℝ) := by
        unfold M_ov
        push_cast
        linarith
      exact hceil.trans hM_ge
    have hov1 : ∑ m ∈ S₂, ∫ x in I_band m, laguerreDensity α j x ≤ (M_ov : ℝ) :=
      sum_setIntegral_dyadic_band_le α j S₂ hu₁_pos hratio1
    have hov2 : ∑ m ∈ S₂, ∫ x in J_band m, laguerreDensity α j' x ≤ (M_ov : ℝ) :=
      sum_setIntegral_dyadic_band_le α j' S₂ hu₂_pos hratio2
    have hcs_band : ∑ m ∈ S₂,
        Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
          Real.sqrt (∫ x in J_band m, laguerreDensity α j' x) ≤ (M_ov : ℝ) := by
      calc ∑ m ∈ S₂,
            Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
              Real.sqrt (∫ x in J_band m, laguerreDensity α j' x)
          ≤ Real.sqrt (∑ m ∈ S₂, ∫ x in I_band m, laguerreDensity α j x) *
              Real.sqrt (∑ m ∈ S₂, ∫ x in J_band m, laguerreDensity α j' x) :=
            Real.sum_sqrt_mul_sqrt_le S₂ hI_nn hJ_nn
        _ ≤ Real.sqrt (M_ov : ℝ) * Real.sqrt (M_ov : ℝ) :=
            mul_le_mul (Real.sqrt_le_sqrt hov1) (Real.sqrt_le_sqrt hov2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (M_ov : ℝ) := Real.mul_self_sqrt hM_ov_pos.le
    calc ∑ m ∈ S₂, ∑ n ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), term n
        ≤ ∑ m ∈ S₂, (Z_holo * (Real.pi ^ 2 / (3 * a * Y))) *
            (Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
             Real.sqrt (∫ x in J_band m, laguerreDensity α j' x)) :=
          Finset.sum_le_sum hblock
      _ = (Z_holo * (Real.pi ^ 2 / (3 * a * Y))) *
            ∑ m ∈ S₂, Real.sqrt (∫ x in I_band m, laguerreDensity α j x) *
              Real.sqrt (∫ x in J_band m, laguerreDensity α j' x) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Z_holo * (Real.pi ^ 2 / (3 * a * Y))) * (M_ov : ℝ) :=
          mul_le_mul_of_nonneg_left hcs_band (by positivity)
      _ = C₂ * Z_holo / Y := by
          unfold C₂
          field_simp [ha.ne', hY_pos.ne'] <;> ring
  -- Bound 3: High tail `A₃ = {n < K : ℓ^3 < n}` via `target5` Markov tail at `m = 14`
  have hbound3 : ∑ n ∈ A₃, term n ≤ C₃ * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) / Y := by
    let coeff_high : ℝ :=
      cDel ^ 2 * (Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
        ((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ)))
    have hcoeff_high_nn : 0 ≤ coeff_high := by unfold coeff_high; positivity
    have hterm_high : ∀ n ∈ A₃, term n ≤ coeff_high * (((n : ℝ) ^ 2)⁻¹) := by
      intro n hnA₃
      have hn_gt3 : f.ℓ ^ 3 < n := (Finset.mem_filter.mp hnA₃).2
      have hn1 : 1 ≤ n := by
        have : 1 ≤ f.ℓ ^ 3 := one_le_pow₀ (by omega)
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_r_gt3 : (f.ℓ : ℝ) ^ 3 < (n : ℝ) := by
        have : ((f.ℓ ^ 3 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt3
        push_cast at this
        exact this
      dsimp only [term]
      split_ifs with hcond
      · positivity
      · push_neg at hcond
        let m' : ℕ := ((n : ℤ) + h).toNat
        have hm'1 : 1 ≤ m' := by
          have : 1 ≤ (n : ℤ) + h := by omega
          have hto : ((m' : ℕ) : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hcond.2.le
          omega
        have hcoeff := heckeEig_prod_div_sqrt_le inp f hn1 hm'1
        have hint := holo_profile_shifted_integral_le ha hab hY_pos hL_pos f.ℓ j j' n m' hn1 hm'1
        have hsub2 : Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y) ⊆ Set.Ioi (0 : ℝ) := by
          intro x hx
          have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
          exact Set.mem_Ioi.mpr (lt_trans (by positivity) hx.1)
        have hsq2 : Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
            (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x) ≤ 1 := by
          calc Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
                (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x)
              ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (setIntegral_laguerreDensity_le_one α j' hsub2)
            _ = 1 := Real.sqrt_one
        let Y_high : ℝ := 4 * Real.pi * a * (n : ℝ) * Y
        have hY_high_pos : 0 < Y_high := by unfold Y_high; positivity
        have hIoi_sub : Set.Ioi Y_high ⊆ Set.Ioi (0 : ℝ) :=
          fun _ hx => Set.mem_Ioi.mpr (lt_trans hY_high_pos hx)
        have hmarkov14 : ∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y),
            laguerreDensity α j x ≤
            ((60 : ℝ) ^ (7 : ℕ) * ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ)) ^ 2 := by
          have hsub_Ioi : Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y) ⊆ Set.Ioi Y_high :=
            Set.Ioo_subset_Ioi_self
          have h1 := setIntegral_mono_set
            ((integrableOn_laguerreDensity_Ioi α j).mono_set hIoi_sub)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
              laguerreDensity_nonneg α j (Set.mem_Ioi.mp (hIoi_sub hx)).le)
            hsub_Ioi.eventuallySubset
          have h2 := (target5_laguerre_exact_moments.2.2.2.2.2.2.2 α j 14 Y_high
            hα1 (by omega) hY_high_pos).2
          have h2a_le : 2 * (a * (n : ℝ) * Y) ≤ Y_high := by
            have hanY : 0 ≤ a * (n : ℝ) * Y := by positivity
            have h2_le_4pi : (2 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
            calc 2 * (a * (n : ℝ) * Y)
                ≤ (4 * Real.pi) * (a * (n : ℝ) * Y) :=
                  mul_le_mul_of_nonneg_right h2_le_4pi hanY
              _ = Y_high := by unfold Y_high; ring
          have hfrac : ((j + α + 1 : ℕ) : ℝ) / Y_high ≤ (f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y) := by
            calc ((j + α + 1 : ℕ) : ℝ) / Y_high
                ≤ (2 * (f.ℓ : ℝ) ^ 2) / Y_high :=
                  div_le_div_of_nonneg_right hjα hY_high_pos.le
              _ ≤ (2 * (f.ℓ : ℝ) ^ 2) / (2 * (a * (n : ℝ) * Y)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) h2a_le
              _ = (f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y) :=
                  mul_div_mul_left _ _ (by norm_num)
          have hpow14 : (((j + α + 1 : ℕ) : ℝ) / Y_high) ^ (14 : ℕ) ≤
              ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (14 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hfrac 14
          have h60 : (4 * ((14 + 1 : ℕ) : ℝ)) ^ (14 : ℕ) = ((60 : ℝ) ^ (7 : ℕ)) ^ 2 := by
            norm_num
          calc ∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y), laguerreDensity α j x
              ≤ ∫ x in Set.Ioi Y_high, laguerreDensity α j x := h1
            _ ≤ (4 * ((14 + 1 : ℕ) : ℝ)) ^ (14 : ℕ) *
                  (((j + α + 1 : ℕ) : ℝ) / Y_high) ^ (14 : ℕ) := h2
            _ ≤ (4 * ((14 + 1 : ℕ) : ℝ)) ^ (14 : ℕ) *
                  ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (14 : ℕ) :=
                mul_le_mul_of_nonneg_left hpow14 (by positivity)
            _ = ((60 : ℝ) ^ (7 : ℕ) * ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ)) ^ 2 := by
                rw [h60]
                ring
        have hsq1 : Real.sqrt (∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y),
            laguerreDensity α j x) ≤
            ((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) *
              (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹) := by
          have hsqrt_le : Real.sqrt (∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y),
              laguerreDensity α j x) ≤
              (60 : ℝ) ^ (7 : ℕ) * ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ) := by
            calc Real.sqrt (∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y),
                  laguerreDensity α j x)
                ≤ Real.sqrt
                    (((60 : ℝ) ^ (7 : ℕ) * ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ)) ^ 2) :=
                  Real.sqrt_le_sqrt hmarkov14
              _ = (60 : ℝ) ^ (7 : ℕ) * ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ) :=
                  Real.sqrt_sq (by positivity)
          have hn5_ge : (f.ℓ : ℝ) ^ 15 ≤ (n : ℝ) ^ 5 := by
            have hpow5 : ((f.ℓ : ℝ) ^ 3) ^ 5 ≤ (n : ℝ) ^ 5 :=
              pow_le_pow_left₀ (by positivity) hn_r_gt3.le 5
            have h15 : ((f.ℓ : ℝ) ^ 3) ^ 5 = (f.ℓ : ℝ) ^ 15 := by ring
            rwa [h15] at hpow5
          have hn7_ge : (f.ℓ : ℝ) ^ 15 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 7 := by
            calc (f.ℓ : ℝ) ^ 15 * (n : ℝ) ^ 2
                ≤ (n : ℝ) ^ 5 * (n : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hn5_ge (by positivity)
              _ = (n : ℝ) ^ 7 := by ring
          have hfrac7 : ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ) ≤
              (1 / a ^ (7 : ℕ)) * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹) := by
            have hrew1 : ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ) =
                (1 / (a ^ (7 : ℕ) * Y ^ (7 : ℕ))) * ((f.ℓ : ℝ) ^ 14 / (n : ℝ) ^ 7) := by
              rw [div_pow, mul_pow, mul_pow]
              field_simp [ha.ne', hn_pos.ne', hY_pos.ne'] <;> ring
            have hrew2 : (f.ℓ : ℝ) ^ 14 / (n : ℝ) ^ 7 ≤
                (1 / (f.ℓ : ℝ)) * (((n : ℝ) ^ 2)⁻¹) := by
              calc (f.ℓ : ℝ) ^ 14 / (n : ℝ) ^ 7
                  ≤ (f.ℓ : ℝ) ^ 14 / ((f.ℓ : ℝ) ^ 15 * (n : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hn7_ge
                _ = (1 / (f.ℓ : ℝ)) * (((n : ℝ) ^ 2)⁻¹) := by
                    rw [← one_div ((n : ℝ) ^ 2)]
                    field_simp [hℓ_pos.ne', hn_pos.ne'] <;> ring
            rw [hrew1]
            calc (1 / (a ^ (7 : ℕ) * Y ^ (7 : ℕ))) * ((f.ℓ : ℝ) ^ 14 / (n : ℝ) ^ 7)
                ≤ (1 / (a ^ (7 : ℕ) * Y ^ (7 : ℕ))) *
                    ((1 / (f.ℓ : ℝ)) * (((n : ℝ) ^ 2)⁻¹)) :=
                  mul_le_mul_of_nonneg_left hrew2 (by positivity)
              _ = (1 / a ^ (7 : ℕ)) * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹) := by
                  field_simp [ha.ne', hℓ_pos.ne', hY_pos.ne', hn_pos.ne'] <;> ring
          calc Real.sqrt (∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y),
                laguerreDensity α j x)
              ≤ (60 : ℝ) ^ (7 : ℕ) * ((f.ℓ : ℝ) ^ 2 / (a * (n : ℝ) * Y)) ^ (7 : ℕ) := hsqrt_le
            _ ≤ (60 : ℝ) ^ (7 : ℕ) *
                  ((1 / a ^ (7 : ℕ)) * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹)) :=
                mul_le_mul_of_nonneg_left hfrac7 (by positivity)
            _ = ((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) *
                  (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹) := by ring
        have hint_le : ∫ y in Set.Icc (a * Y) (b * Y),
            (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
              Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
              Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2 ≤
            (Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
              (((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) *
                (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹)) := by
          have hprod_sq :
              Real.sqrt (∫ x in Set.Ioo Y_high (4 * Real.pi * b * (n : ℝ) * Y),
                  laguerreDensity α j x) *
                Real.sqrt (∫ x in Set.Ioo (4 * Real.pi * a * (m' : ℝ) * Y)
                  (4 * Real.pi * b * (m' : ℝ) * Y), laguerreDensity α j' x) ≤
              (((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) *
                (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹)) * 1 :=
            mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
          rw [mul_one] at hprod_sq
          exact hint.trans (mul_le_mul_of_nonneg_left hprod_sq (by positivity))
        calc (|f.heckeEig n * f.heckeEig m'| / Real.sqrt ((n : ℝ) * (m' : ℝ))) *
              ∫ y in Set.Icc (a * Y) (b * Y),
                (Real.pi ^ 2 / (6 * inp.L_ad_holo f)) *
                  Real.sqrt (holoProfileSq f.ℓ j ((n : ℝ) * y)) *
                  Real.sqrt (holoProfileSq f.ℓ j' ((m' : ℝ) * y)) / y ^ 2
            ≤ cDel ^ 2 * ((Real.pi ^ 2 / (6 * a * inp.L_ad_holo f * Y)) *
                (((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ)) *
                  (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) * (((n : ℝ) ^ 2)⁻¹))) :=
              mul_le_mul hcoeff hint_le
                (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity) (by positivity)
          _ = coeff_high * (((n : ℝ) ^ 2)⁻¹) := by unfold coeff_high; ring
    have hA₃_sub_Ioo : A₃ ⊆ Finset.Ioo 0 K := by
      intro n hnA₃
      have hnK : n < K := Finset.mem_range.mp (Finset.mem_filter.mp hnA₃).1
      have hn_gt3 : f.ℓ ^ 3 < n := (Finset.mem_filter.mp hnA₃).2
      have hpos3 : 0 < f.ℓ ^ 3 := pow_pos (by omega) 3
      exact Finset.mem_Ioo.mpr ⟨lt_trans hpos3 hn_gt3, hnK⟩
    have hsum_inv_sq : ∑ n ∈ A₃, (((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
      calc ∑ n ∈ A₃, (((n : ℝ) ^ 2)⁻¹)
          ≤ ∑ n ∈ Finset.Ioo 0 K, (((n : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hA₃_sub_Ioo fun _ _ _ => by positivity
        _ ≤ 2 / (((0 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le 0 K
        _ = 2 := by norm_num
    have hinvY7 : 1 / Y ^ (7 : ℕ) ≤ (Real.log (f.ℓ : ℝ)) ^ 14 := by
      calc 1 / Y ^ (7 : ℕ)
          = (1 / Y) ^ (7 : ℕ) := (one_div_pow Y 7).symm
        _ ≤ ((Real.log (f.ℓ : ℝ)) ^ 2) ^ (7 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hinvY_le 7
        _ = (Real.log (f.ℓ : ℝ)) ^ 14 := by ring
    have hlog21 := log_pow_le_rpow hℓ1 21 (by omega) zero_lt_one
    have h21 : (((21 : ℕ) : ℝ) / 1) = 21 := by norm_num
    rw [h21, Real.rpow_one] at hlog21
    have hlog18_div : (Real.log (f.ℓ : ℝ)) ^ 18 / (f.ℓ : ℝ) ≤
        (21 : ℝ) ^ (21 : ℕ) * (1 / (Real.log (f.ℓ : ℝ)) ^ 3) := by
      have hpos3 : 0 < (Real.log (f.ℓ : ℝ)) ^ 3 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hℓ_pos hpos3]
      calc (Real.log (f.ℓ : ℝ)) ^ 18 * (Real.log (f.ℓ : ℝ)) ^ 3
          = (Real.log (f.ℓ : ℝ)) ^ 21 := by ring
        _ ≤ (21 : ℝ) ^ (21 : ℕ) * (f.ℓ : ℝ) := hlog21
    have hcore3 : (inp.L_ad_holo f)⁻¹ * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ))) ≤
        inp.C_HL * (21 : ℝ) ^ (21 : ℕ) * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) := by
      rw [hzpow3_eq]
      have h1 : (inp.L_ad_holo f)⁻¹ * (1 / Y ^ (7 : ℕ)) ≤
          inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 18 := by
        calc (inp.L_ad_holo f)⁻¹ * (1 / Y ^ (7 : ℕ))
            ≤ (inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4) * (Real.log (f.ℓ : ℝ)) ^ 14 :=
              mul_le_mul hL_inv hinvY7 (by positivity) (by positivity)
          _ = inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 18 := by ring
      calc (inp.L_ad_holo f)⁻¹ * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ)))
          = ((inp.L_ad_holo f)⁻¹ * (1 / Y ^ (7 : ℕ))) / (f.ℓ : ℝ) := by
            field_simp [hL_pos.ne', hℓ_pos.ne', hY_pos.ne'] <;> ring
        _ ≤ (inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 18) / (f.ℓ : ℝ) :=
            div_le_div_of_nonneg_right h1 hℓ_pos.le
        _ = inp.C_HL * ((Real.log (f.ℓ : ℝ)) ^ 18 / (f.ℓ : ℝ)) :=
            mul_div_assoc _ _ _
        _ ≤ inp.C_HL * ((21 : ℝ) ^ (21 : ℕ) * (1 / (Real.log (f.ℓ : ℝ)) ^ 3)) :=
            mul_le_mul_of_nonneg_left hlog18_div hCHL.le
        _ = inp.C_HL * (21 : ℝ) ^ (21 : ℕ) * (1 / (Real.log (f.ℓ : ℝ)) ^ 3) := by ring
    calc ∑ n ∈ A₃, term n
        ≤ ∑ n ∈ A₃, coeff_high * (((n : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hterm_high
      _ = coeff_high * ∑ n ∈ A₃, (((n : ℝ) ^ 2)⁻¹) := (Finset.mul_sum _ _ _).symm
      _ ≤ coeff_high * 2 := mul_le_mul_of_nonneg_left hsum_inv_sq hcoeff_high_nn
      _ = (2 * cDel ^ 2 * (Real.pi ^ 2 / (6 * a)) * ((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ))) *
            ((inp.L_ad_holo f)⁻¹ * (1 / ((f.ℓ : ℝ) * Y ^ (7 : ℕ)))) / Y := by
          unfold coeff_high
          field_simp [ha.ne', hL_pos.ne', hY_pos.ne', hℓ_pos.ne'] <;> ring
      _ ≤ (2 * cDel ^ 2 * (Real.pi ^ 2 / (6 * a)) * ((60 : ℝ) ^ (7 : ℕ) / a ^ (7 : ℕ))) *
            (inp.C_HL * (21 : ℝ) ^ (21 : ℕ) * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y := by
          refine div_le_div_of_nonneg_right ?_ hY_pos.le
          exact mul_le_mul_of_nonneg_left hcore3 (by positivity)
      _ = C₃ * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) / Y := by unfold C₃; ring
  have hzpow3_nn : 0 ≤ (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) := by
    rw [hzpow3_eq]
    positivity
  calc ∑ n ∈ Finset.range K, term n
      ≤ (∑ n ∈ A₁, term n) +
          (∑ m ∈ S₂, ∑ n ∈ Finset.Ioc (2 ^ m) (2 * 2 ^ m), term n) +
          (∑ n ∈ A₃, term n) := hsplit
    _ ≤ (C₁ * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) / Y) +
          (C₂ * Z_holo / Y) +
          (C₃ * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ) / Y) :=
        add_le_add (add_le_add hbound1 hbound2) hbound3
    _ = (C₂ * Z_holo + (C₁ + C₃) * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y := by ring
    _ ≤ ((C₁ + C₂ + C₃) * Z_holo + (C₁ + C₂ + C₃) * (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y := by
        refine div_le_div_of_nonneg_right ?_ hY_pos.le
        exact add_le_add
          (mul_le_mul_of_nonneg_right (by linarith) hZ_nn)
          (mul_le_mul_of_nonneg_right (by linarith) hzpow3_nn)
    _ = (C₁ + C₂ + C₃) * (Z_holo + (Real.log (f.ℓ : ℝ)) ^ (-3 : ℤ)) / Y := by ring

/-- **Appendix D.4 (`eq. (9.12)`, holomorphic cusp escape sum bound):**
    Given `B_euler ≥ 0` with `∑_{1 ≤ n ≤ ⌊ℓ^3⌋₊} λ_f(n)² / n ≤ B_euler * L(1, ad f)`,
    splitting at `n ≤ ℓ^3` and `n > ℓ^3` (using `target5` Markov tail at `m = 8` and Deligne's
    bound `|λ_f(n)| ≤ n^{1/8}` for large `n`) yields `(1 / (D L)) ∑_{n ≥ 1} (λ_f(n)² / n)
    ∫_{x > 8π n D} laguerreDensity ≤ C * (B_euler + Real.log ℓ) / D`. -/
theorem holo_cusp_escape_sum_bound (inp : PublishedAutomorphicInputs) :
    ∃ (L₁ : ℕ) (C : ℝ), 6 ≤ L₁ ∧ 0 < C ∧
      ∀ (f : HoloHeckeCuspForm) (j : ℕ) (D B_euler : ℝ),
        L₁ ≤ f.ℓ →
        ((f.ℓ + j : ℕ) : ℝ) ≤ (f.ℓ : ℝ) ^ 2 →
        1 ≤ D →
        0 ≤ B_euler →
        (∑ n ∈ Finset.Icc 1 ⌊(f.ℓ : ℝ) ^ 3⌋₊, f.heckeEig n ^ 2 / (n : ℝ)) ≤
          B_euler * inp.L_ad_holo f →
        (1 / (D * inp.L_ad_holo f)) *
          (∑' n : ℕ,
            if n = 0 then (0 : ℝ) else
              (f.heckeEig n ^ 2 / (n : ℝ)) *
                ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D),
                  laguerreDensity (2 * f.ℓ - 1) j x) ≤
          C * (B_euler + Real.log (f.ℓ : ℝ)) / D := by
  have hCHL : 0 < inp.C_HL := inp.hC_HL
  have hcDel : 0 < cDel := cDel_pos
  let C_tail : ℝ := 32 * cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ) * inp.C_HL
  have hC_tail_pos : 0 < C_tail := by unfold C_tail; positivity
  let C : ℝ := 1 + C_tail
  refine ⟨holoL1, C, six_le_holoL1, by unfold C; positivity, ?_⟩
  intro f j D B_euler hℓ hj hD hBe heuler
  have hD_pos : 0 < D := by linarith
  have hL_pos : 0 < inp.L_ad_holo f := inp.L_ad_holo_pos f
  have hL_inv : (inp.L_ad_holo f)⁻¹ ≤ inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4 :=
    hl94_holo_le_log_pow_four inp f hℓ
  have hlog4 : 4 ≤ Real.log (f.ℓ : ℝ) := four_le_log_of_holoL1 hℓ
  have hlog1 : 1 ≤ Real.log (f.ℓ : ℝ) := by linarith
  have hℓ6 : 6 ≤ f.ℓ := f.hℓ
  have hℓ1 : (1 : ℝ) ≤ (f.ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ f.ℓ)
  have hℓ_pos : (0 : ℝ) < (f.ℓ : ℝ) := by linarith
  let α : ℕ := 2 * f.ℓ - 1
  have hα1 : 1 ≤ α := by unfold α; omega
  have hjα : ((j + α + 1 : ℕ) : ℝ) ≤ 2 * (f.ℓ : ℝ) ^ 2 := by
    have hnat : j + α + 1 = (f.ℓ + j) + f.ℓ := by unfold α; omega
    have hcast : ((j + α + 1 : ℕ) : ℝ) = ((f.ℓ + j : ℕ) : ℝ) + (f.ℓ : ℝ) := by
      exact_mod_cast hnat
    have hℓ_le_sq : (f.ℓ : ℝ) ≤ (f.ℓ : ℝ) ^ 2 := by nlinarith
    linarith
  let term : ℕ → ℝ := fun n =>
    if n = 0 then (0 : ℝ) else
      (f.heckeEig n ^ 2 / (n : ℝ)) *
        ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D),
          laguerreDensity α j x
  have hterm0 : term 0 = 0 := if_pos rfl
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := by
    intro n
    dsimp only [term]
    split_ifs with hn0
    · exact le_rfl
    · refine mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact laguerreDensity_nonneg α j (lt_trans (by positivity) hx).le
  let X : ℕ := ⌊(f.ℓ : ℝ) ^ 3⌋₊
  have htsum_le : ∑' n : ℕ, term n ≤
      C * (B_euler + Real.log (f.ℓ : ℝ)) * inp.L_ad_holo f := by
    refine Real.tsum_le_of_sum_range_le hterm_nn fun K => ?_
    have hsplit : ∑ n ∈ Finset.range K, term n =
        (∑ n ∈ (Finset.range K).filter (· ≤ X), term n) +
        (∑ n ∈ (Finset.range K).filter (fun n => ¬ n ≤ X), term n) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range K) (· ≤ X) term).symm
    -- Head: `n ≤ X`
    have hhead : ∑ n ∈ (Finset.range K).filter (· ≤ X), term n ≤
        B_euler * inp.L_ad_holo f := by
      let S_head : Finset ℕ := (Finset.range K).filter (· ≤ X)
      have herase : ∑ n ∈ S_head, term n = ∑ n ∈ S_head.erase 0, term n := by
        by_cases h0 : 0 ∈ S_head
        · rw [← Finset.add_sum_erase _ _ h0, hterm0, zero_add]
        · rw [Finset.erase_eq_of_notMem h0]
      have hsub_Icc : S_head.erase 0 ⊆ Finset.Icc 1 X := by
        intro n hn
        have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
        have hnX : n ≤ X := (Finset.mem_filter.mp (Finset.mem_erase.mp hn).2).2
        exact Finset.mem_Icc.mpr ⟨by omega, hnX⟩
      have hterm_head : ∀ n ∈ S_head.erase 0, term n ≤ f.heckeEig n ^ 2 / (n : ℝ) := by
        intro n hn
        have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        dsimp only [term]
        rw [if_neg hn0]
        have hsub_Ioi : Set.Ioi (8 * Real.pi * (n : ℝ) * D) ⊆ Set.Ioi (0 : ℝ) :=
          fun _ hx => Set.mem_Ioi.mpr (lt_trans (by positivity) hx)
        have hint1 : ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity α j x ≤ 1 :=
          setIntegral_laguerreDensity_le_one α j hsub_Ioi
        calc (f.heckeEig n ^ 2 / (n : ℝ)) *
              ∫ x in Set.Ioi (8 * Real.pi * (n : ℝ) * D), laguerreDensity α j x
            ≤ (f.heckeEig n ^ 2 / (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hint1 (by positivity)
          _ = f.heckeEig n ^ 2 / (n : ℝ) := mul_one _
      rw [herase]
      calc ∑ n ∈ S_head.erase 0, term n
          ≤ ∑ n ∈ S_head.erase 0, f.heckeEig n ^ 2 / (n : ℝ) :=
            Finset.sum_le_sum hterm_head
        _ ≤ ∑ n ∈ Finset.Icc 1 X, f.heckeEig n ^ 2 / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity
        _ ≤ B_euler * inp.L_ad_holo f := heuler
    -- Tail: `X < n < K` via `target5` Markov tail at `m = 8`
    have htail : ∑ n ∈ (Finset.range K).filter (fun n => ¬ n ≤ X), term n ≤
        C_tail * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) := by
      let S_tail : Finset ℕ := (Finset.range K).filter (fun n => ¬ n ≤ X)
      have hterm_tail : ∀ n ∈ S_tail, term n ≤
          (cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ) * (1 / (f.ℓ : ℝ) ^ 2)) * (((n : ℝ) ^ 2)⁻¹) := by
        intro n hn
        have hn_gtX : X < n := by
          have : ¬ n ≤ X := (Finset.mem_filter.mp hn).2
          omega
        have hn1 : 1 ≤ n := by omega
        have hn0 : n ≠ 0 := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn_gt3 : (f.ℓ : ℝ) ^ 3 < (n : ℝ) := by
          have hlt_fl : (f.ℓ : ℝ) ^ 3 < (X : ℝ) + 1 := Nat.lt_floor_add_one ((f.ℓ : ℝ) ^ 3)
          have hX1 : (X : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn_gtX)
          linarith
        dsimp only [term]
        rw [if_neg hn0]
        have hcoeff := heckeEig_sq_div_le inp f hn1
        let Y_esc : ℝ := 8 * Real.pi * (n : ℝ) * D
        have hY_esc_pos : 0 < Y_esc := by unfold Y_esc; positivity
        have h2n_le : 2 * (n : ℝ) ≤ Y_esc := by
          have h2_le_8piD : (2 : ℝ) ≤ 8 * Real.pi * D := by
            have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
            calc (2 : ℝ) ≤ 8 * 2 * 1 := by norm_num
              _ ≤ 8 * Real.pi * 1 := by linarith
              _ ≤ 8 * Real.pi * D := mul_le_mul_of_nonneg_left hD (by positivity)
          calc 2 * (n : ℝ)
              ≤ (8 * Real.pi * D) * (n : ℝ) := mul_le_mul_of_nonneg_right h2_le_8piD hn_pos.le
            _ = Y_esc := by unfold Y_esc; ring
        have hmarkov8 := (target5_laguerre_exact_moments.2.2.2.2.2.2.2 α j 8 Y_esc
          hα1 (by omega) hY_esc_pos).2
        have hfrac : ((j + α + 1 : ℕ) : ℝ) / Y_esc ≤ (f.ℓ : ℝ) ^ 2 / (n : ℝ) := by
          calc ((j + α + 1 : ℕ) : ℝ) / Y_esc
              ≤ (2 * (f.ℓ : ℝ) ^ 2) / Y_esc :=
                div_le_div_of_nonneg_right hjα hY_esc_pos.le
            _ ≤ (2 * (f.ℓ : ℝ) ^ 2) / (2 * (n : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h2n_le
            _ = (f.ℓ : ℝ) ^ 2 / (n : ℝ) := mul_div_mul_left _ _ (by norm_num)
        have hpow8 : (((j + α + 1 : ℕ) : ℝ) / Y_esc) ^ (8 : ℕ) ≤
            (1 / (f.ℓ : ℝ) ^ 2) * (((n : ℝ) ^ 2)⁻¹) := by
          have hn6_ge : (f.ℓ : ℝ) ^ 18 ≤ (n : ℝ) ^ 6 := by
            have hp6 : ((f.ℓ : ℝ) ^ 3) ^ 6 ≤ (n : ℝ) ^ 6 :=
              pow_le_pow_left₀ (by positivity) hn_gt3.le 6
            have h18 : ((f.ℓ : ℝ) ^ 3) ^ 6 = (f.ℓ : ℝ) ^ 18 := by ring
            rwa [h18] at hp6
          have hn8_ge : (f.ℓ : ℝ) ^ 18 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 8 := by
            calc (f.ℓ : ℝ) ^ 18 * (n : ℝ) ^ 2
                ≤ (n : ℝ) ^ 6 * (n : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hn6_ge (by positivity)
              _ = (n : ℝ) ^ 8 := by ring
          calc (((j + α + 1 : ℕ) : ℝ) / Y_esc) ^ (8 : ℕ)
              ≤ ((f.ℓ : ℝ) ^ 2 / (n : ℝ)) ^ (8 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hfrac 8
            _ = (f.ℓ : ℝ) ^ 16 / (n : ℝ) ^ 8 := by rw [div_pow]; ring
            _ ≤ (f.ℓ : ℝ) ^ 16 / ((f.ℓ : ℝ) ^ 18 * (n : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hn8_ge
            _ = (1 / (f.ℓ : ℝ) ^ 2) * (((n : ℝ) ^ 2)⁻¹) := by
                rw [← one_div ((n : ℝ) ^ 2)]
                field_simp [hℓ_pos.ne', hn_pos.ne'] <;> ring
        have h36 : (4 * ((8 + 1 : ℕ) : ℝ)) ^ (8 : ℕ) = (36 : ℝ) ^ (8 : ℕ) := by norm_num
        have hint_le : ∫ x in Set.Ioi Y_esc, laguerreDensity α j x ≤
            (36 : ℝ) ^ (8 : ℕ) * ((1 / (f.ℓ : ℝ) ^ 2) * (((n : ℝ) ^ 2)⁻¹)) := by
          calc ∫ x in Set.Ioi Y_esc, laguerreDensity α j x
              ≤ (4 * ((8 + 1 : ℕ) : ℝ)) ^ (8 : ℕ) *
                  (((j + α + 1 : ℕ) : ℝ) / Y_esc) ^ (8 : ℕ) := hmarkov8
            _ = (36 : ℝ) ^ (8 : ℕ) * (((j + α + 1 : ℕ) : ℝ) / Y_esc) ^ (8 : ℕ) := by rw [h36]
            _ ≤ (36 : ℝ) ^ (8 : ℕ) * ((1 / (f.ℓ : ℝ) ^ 2) * (((n : ℝ) ^ 2)⁻¹)) :=
                mul_le_mul_of_nonneg_left hpow8 (by positivity)
        calc (f.heckeEig n ^ 2 / (n : ℝ)) * ∫ x in Set.Ioi Y_esc, laguerreDensity α j x
            ≤ cDel ^ 2 * ((36 : ℝ) ^ (8 : ℕ) * ((1 / (f.ℓ : ℝ) ^ 2) * (((n : ℝ) ^ 2)⁻¹))) :=
              mul_le_mul hcoeff hint_le
                (setIntegral_nonneg measurableSet_Ioi fun x hx =>
                  laguerreDensity_nonneg α j (lt_trans hY_esc_pos hx).le)
                (by positivity)
          _ = (cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ) * (1 / (f.ℓ : ℝ) ^ 2)) * (((n : ℝ) ^ 2)⁻¹) := by
              ring
      have hsub_Ioo : S_tail ⊆ Finset.Ioo 0 K := by
        intro n hn
        have hnK : n < K := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        have hnot : ¬ n ≤ X := (Finset.mem_filter.mp hn).2
        exact Finset.mem_Ioo.mpr ⟨by omega, hnK⟩
      have hsum_inv_sq : ∑ n ∈ S_tail, (((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
        calc ∑ n ∈ S_tail, (((n : ℝ) ^ 2)⁻¹)
            ≤ ∑ n ∈ Finset.Ioo 0 K, (((n : ℝ) ^ 2)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioo fun _ _ _ => by positivity
          _ ≤ 2 / (((0 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le 0 K
          _ = 2 := by norm_num
      have hlog4_rpow := log_pow_le_rpow hℓ1 4 (by omega) (by norm_num : (0 : ℝ) < 2)
      have h16 : (((4 : ℕ) : ℝ) / 2) ^ 4 = 16 := by norm_num
      rw [h16, Real.rpow_ofNat] at hlog4_rpow
      have hinv_ℓ2 : 1 / (f.ℓ : ℝ) ^ 2 ≤
          16 * inp.C_HL * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) := by
        have hLinv_ℓ2 : (inp.L_ad_holo f)⁻¹ ≤ 16 * inp.C_HL * (f.ℓ : ℝ) ^ 2 := by
          calc (inp.L_ad_holo f)⁻¹
              ≤ inp.C_HL * (Real.log (f.ℓ : ℝ)) ^ 4 := hL_inv
            _ ≤ inp.C_HL * (16 * (f.ℓ : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hlog4_rpow hCHL.le
            _ = 16 * inp.C_HL * (f.ℓ : ℝ) ^ 2 := by ring
        have h1 : 1 / (f.ℓ : ℝ) ^ 2 ≤ 16 * inp.C_HL * inp.L_ad_holo f := by
          rw [div_le_iff₀ (by positivity : 0 < (f.ℓ : ℝ) ^ 2)]
          have hmul := mul_le_mul_of_nonneg_left hLinv_ℓ2 hL_pos.le
          rw [mul_inv_cancel₀ hL_pos.ne'] at hmul
          calc (1 : ℝ)
              ≤ inp.L_ad_holo f * (16 * inp.C_HL * (f.ℓ : ℝ) ^ 2) := hmul
            _ = (16 * inp.C_HL * inp.L_ad_holo f) * (f.ℓ : ℝ) ^ 2 := by ring
        calc 1 / (f.ℓ : ℝ) ^ 2
            ≤ (16 * inp.C_HL * inp.L_ad_holo f) * 1 := by rw [mul_one]; exact h1
          _ ≤ (16 * inp.C_HL * inp.L_ad_holo f) * Real.log (f.ℓ : ℝ) :=
              mul_le_mul_of_nonneg_left hlog1 (by positivity)
          _ = 16 * inp.C_HL * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) := by ring
      calc ∑ n ∈ S_tail, term n
          ≤ ∑ n ∈ S_tail,
              (cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ) * (1 / (f.ℓ : ℝ) ^ 2)) * (((n : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum hterm_tail
        _ = (cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ) * (1 / (f.ℓ : ℝ) ^ 2)) *
              ∑ n ∈ S_tail, (((n : ℝ) ^ 2)⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ) * (1 / (f.ℓ : ℝ) ^ 2)) * 2 :=
            mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
        _ = (2 * cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ)) * (1 / (f.ℓ : ℝ) ^ 2) := by ring
        _ ≤ (2 * cDel ^ 2 * (36 : ℝ) ^ (8 : ℕ)) *
              (16 * inp.C_HL * inp.L_ad_holo f * Real.log (f.ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_ℓ2 (by positivity)
        _ = C_tail * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) := by unfold C_tail; ring
    have hC1 : 1 ≤ C := by unfold C; linarith
    have hCt : C_tail ≤ C := by unfold C; linarith
    have hhead_C : B_euler * inp.L_ad_holo f ≤ C * B_euler * inp.L_ad_holo f := by
      calc B_euler * inp.L_ad_holo f
          = 1 * (B_euler * inp.L_ad_holo f) := by ring
        _ ≤ C * (B_euler * inp.L_ad_holo f) :=
            mul_le_mul_of_nonneg_right hC1 (mul_nonneg hBe hL_pos.le)
        _ = C * B_euler * inp.L_ad_holo f := by ring
    have htail_C : C_tail * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) ≤
        C * Real.log (f.ℓ : ℝ) * inp.L_ad_holo f := by
      calc C_tail * inp.L_ad_holo f * Real.log (f.ℓ : ℝ)
          = C_tail * (inp.L_ad_holo f * Real.log (f.ℓ : ℝ)) := by ring
        _ ≤ C * (inp.L_ad_holo f * Real.log (f.ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hCt (mul_nonneg hL_pos.le (by linarith))
        _ = C * Real.log (f.ℓ : ℝ) * inp.L_ad_holo f := by ring
    rw [hsplit]
    calc (∑ n ∈ (Finset.range K).filter (· ≤ X), term n) +
          (∑ n ∈ (Finset.range K).filter (fun n => ¬ n ≤ X), term n)
        ≤ B_euler * inp.L_ad_holo f + C_tail * inp.L_ad_holo f * Real.log (f.ℓ : ℝ) :=
          add_le_add hhead htail
      _ ≤ C * B_euler * inp.L_ad_holo f + C * Real.log (f.ℓ : ℝ) * inp.L_ad_holo f :=
          add_le_add hhead_C htail_C
      _ = C * (B_euler + Real.log (f.ℓ : ℝ)) * inp.L_ad_holo f := by ring
  calc (1 / (D * inp.L_ad_holo f)) * (∑' n : ℕ, term n)
      ≤ (1 / (D * inp.L_ad_holo f)) *
          (C * (B_euler + Real.log (f.ℓ : ℝ)) * inp.L_ad_holo f) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = C * (B_euler + Real.log (f.ℓ : ℝ)) / D := by
        rw [one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero hD_pos.ne' hL_pos.ne') hD_pos.ne']
        ring

/-- **Lemma 7.2 core (Dyadic anchor telescoping):**
    If `v 0 = 0`, `|v (j + 1) - (1 / 2) * v j| ≤ E_step` for all `j < n₀`, `|c₁| ≤ E₀`,
    and `|1 - α - (c₁ + ∑_{j < n₀} v j)| ≤ E_tail`, then
    `|1 - α| ≤ E₀ + 2 * n₀ * E_step + E_tail`. -/
theorem dyadic_anchor_telescoping_core
    (n₀ : ℕ) (α c₁ E₀ E_step E_tail : ℝ) (v : ℕ → ℝ)
    (hE₀ : 0 ≤ E₀) (hEs : 0 ≤ E_step) (hEt : 0 ≤ E_tail)
    (hv0 : v 0 = 0)
    (hstep : ∀ j < n₀, |v (j + 1) - (1 / 2 : ℝ) * v j| ≤ E_step)
    (hc1 : |c₁| ≤ E₀)
    (htail : |1 - α - (c₁ + ∑ j ∈ Finset.range n₀, v j)| ≤ E_tail) :
    |1 - α| ≤ E₀ + 2 * (n₀ : ℝ) * E_step + E_tail := by
  have _ := hE₀
  have _ := hEt
  have hv_bdd : ∀ j ≤ n₀, |v j| ≤ 2 * E_step := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hv0, abs_zero]
      linarith
    | succ j ih =>
      intro hj
      have hj_lt : j < n₀ := Nat.lt_of_succ_le hj
      have h1 : |v (j + 1) - (1 / 2 : ℝ) * v j| ≤ E_step := hstep j hj_lt
      have h2 : |v j| ≤ 2 * E_step := ih (Nat.le_of_lt hj_lt)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  have hsum : |∑ j ∈ Finset.range n₀, v j| ≤ 2 * (n₀ : ℝ) * E_step := by
    calc |∑ j ∈ Finset.range n₀, v j|
        ≤ ∑ j ∈ Finset.range n₀, |v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n₀, (2 * E_step) :=
          Finset.sum_le_sum fun j hj => hv_bdd j (Nat.le_of_lt (Finset.mem_range.mp hj))
      _ = (n₀ : ℝ) * (2 * E_step) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (n₀ : ℝ) * E_step := by ring
  rw [abs_le] at hc1 hsum htail ⊢
  constructor <;> linarith

end EffectiveQUE.RealObjects.RealHoloUnfolding
