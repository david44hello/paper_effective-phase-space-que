-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import EffectiveQUE.SieveMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Selberg upper sieve for pairs with prescribed smooth parts

Translate from the first successful index to a progression of step lcm(a,c).
For primes away from 2ach both forbidden residues must be avoided. Apply the
orthogonal two-class sieve with cutoff z⁸ and absorb the error using the
size conditions on a and c.
-/

noncomputable section
namespace EffectiveQUE
namespace PairSieve
open Finset

private def pairs (N : ℕ) (h : ℤ) (z : ℝ) (a c : ℕ) :=
  (Ioc N (2*N)).filter fun n : ℕ =>
    0 < (n:ℤ)+h ∧ largestSmoothDivisor z n = a ∧ largestSmoothDivisor z ((n:ℤ)+h).toNat = c

private def primes (z : ℝ) (a c : ℕ) (h : ℤ) :=
  (Icc 2 ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ ¬ ((p:ℤ) ∣ 2*(a:ℤ)*(c:ℤ)*h))

private theorem count_eq (N : ℕ) (h : ℤ) (z : ℝ) (a c : ℕ) :
    smoothPairCount N h z a c = (pairs N h z a c).card := by
  unfold smoothPairCount pairs
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, mem_Ioc]

private theorem smooth_dvd {m : ℕ} (hm : 0 < m) (z : ℝ) :
    largestSmoothDivisor z m ∣ m := by
  apply dvd_trans _ (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm.ne').symm)
  unfold largestSmoothDivisor
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

private theorem small_dvd {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p) {z : ℝ}
    (hz : (p:ℝ) ≤ z) (hd : p ∣ m) : p ∣ largestSmoothDivisor z m := by
  have hq : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩
  apply dvd_trans (dvd_pow_self p (hp.factorization_pos_of_dvd hm.ne' hd).ne')
  unfold largestSmoothDivisor
  exact dvd_prod_of_mem (fun q => q^m.factorization q) (mem_filter.mpr ⟨hq,hz⟩)

private theorem pair_dvd {N n a c : ℕ} {h : ℤ} {z : ℝ} (hn : n ∈ pairs N h z a c) :
    a ∣ n ∧ (c:ℤ) ∣ (n:ℤ)+h := by
  obtain ⟨hI, hpos, ha, hc⟩ := mem_filter.mp hn
  have np := (Nat.zero_le N).trans_lt (mem_Ioc.mp hI).1
  have hp : 0 < ((n:ℤ)+h).toNat := by omega
  rw [← ha, ← hc]
  refine ⟨smooth_dvd np _, ?_⟩
  have hu := Int.natCast_dvd_natCast.mpr (smooth_dvd hp z)
  rwa [Int.toNat_of_nonneg hpos.le] at hu

private theorem incompatible (N : ℕ) (h : ℤ) (z : ℝ) (a c : ℕ) (_ha : 0 < a) (_hc : 0 < c)
    (hd : ¬ ((Nat.gcd a c:ℤ) ∣ h)) : smoothPairCount N h z a c = 0 := by
  rw [count_eq]
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro n hn
  obtain ⟨ha,hc⟩ := pair_dvd hn
  apply hd
  have hg := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left a c).trans ha)
  have hh := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a c)).trans hc
  simpa using Int.dvd_sub hh hg

private theorem step_divides {N x n a c : ℕ} {h : ℤ} {z : ℝ}
    (hx : x ∈ pairs N h z a c) (hn : n ∈ pairs N h z a c) (hle : x ≤ n) :
    Nat.lcm a c ∣ n-x := by
  obtain ⟨ha,hc⟩ := pair_dvd hn
  obtain ⟨ha',hc'⟩ := pair_dvd hx
  apply Nat.lcm_dvd (Nat.dvd_sub ha ha')
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub hle]
  simpa using Int.dvd_sub hc hc'

private theorem avoid {N n a c p : ℕ} {h : ℤ} {z : ℝ} (hz : 1 < z)
    (hn : n ∈ pairs N h z a c) (hp : p ∈ primes z a c h) :
    ¬ p ∣ n ∧ ¬ (p:ℤ) ∣ (n:ℤ)+h := by
  obtain ⟨hI, hpos, ha, hc⟩ := mem_filter.mp hn
  obtain ⟨hJ,hprime,hnd⟩ := mem_filter.mp hp
  have hs : (p:ℝ) ≤ z := (show (p:ℝ) ≤ ⌊z⌋₊ by exact_mod_cast (mem_Icc.mp hJ).2).trans
    (Nat.floor_le (by linarith))
  constructor
  · intro hd
    have hq := small_dvd ((Nat.zero_le N).trans_lt (mem_Ioc.mp hI).1) hprime hs hd
    rw [ha] at hq
    exact hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr hq) _) _) _)
  · intro hd
    have hq : p ∣ ((n:ℤ)+h).toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le]; exact hd
    have hv := small_dvd (by omega) hprime hs hq
    rw [hc] at hv
    exact hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hv) _) _)

private theorem prime_conditions {a c : ℕ} {z : ℝ} {h : ℤ} (hz : 1 < z)
    (p : ℕ) (hp : p ∈ primes z a c h) :
    Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ Nat.lcm a c ∧ ¬ (p:ℤ) ∣ h ∧ (p:ℝ) ≤ z := by
  obtain ⟨hJ,hprime,hnd⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hJ
  refine ⟨hprime, ?_, ?_, fun hq => hnd (dvd_mul_of_dvd_right hq _), ?_⟩
  · refine lt_of_le_of_ne hl ?_
    rintro rfl
    apply hnd
    push_cast
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · intro hd
    have hv := Int.natCast_dvd_natCast.mpr (hd.trans (Nat.lcm_dvd_mul a c))
    rw [Nat.cast_mul] at hv
    apply hnd
    rw [mul_assoc (2:ℤ)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _
  · exact (show (p:ℝ) ≤ ⌊z⌋₊ by exact_mod_cast hu).trans (Nat.floor_le (by linarith))


private theorem sieve_on_progression (N a c : ℕ) (h : ℤ) (z : ℝ) (hz : 1 < z)
    (ha : 0 < a) (hc : 0 < c) (hv : (z^8)^6 ≤ (N:ℝ)/(Nat.lcm a c:ℝ)) :
    (smoothPairCount N h z a c : ℝ) ≤
      6 * ((N : ℝ) / (Nat.lcm a c : ℝ)) * ∏ p ∈ primes z a c h, (1 - 2 / (p : ℝ)) := by
  let L := Nat.lcm a c
  let S := pairs N h z a c
  have hl : 0 < L := Nat.lcm_pos ha hc
  have hv1 : 1 ≤ (N:ℝ)/L := le_trans (one_le_pow₀ (one_le_pow₀ hz.le)) hv
  have hn : (↑(N/L+1:ℕ):ℝ) ≤ 2*((N:ℝ)/L) := by
    push_cast
    linarith only [hv1, Nat.cast_div_le (α := ℝ) (m := N) (n := L)]
  obtain ⟨x,hx⟩ : ∃ x, ∀ y ∈ S, x ∈ S ∧ x ≤ y := by
    by_cases ne : S.Nonempty
    · exact ⟨S.min' ne, fun y hy => ⟨min'_mem _ ne, min'_le _ _ hy⟩⟩
    exact ⟨0, fun y hy => (ne ⟨y,hy⟩).elim⟩
  let r := fun y : ℕ => (y-x)/L
  have hr (y : ℕ) (hy : y ∈ S) : x + L*r y = y := by
    obtain ⟨h0,he⟩ := hx y hy
    have div : L ∣ y-x := step_divides h0 hy he
    exact (congrArg (x+·) (Nat.mul_div_cancel' div)).trans (Nat.add_sub_of_le he)
  have hsub : S.image r ⊆ range (N/L+1) := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have h0 := (mem_Ioc.mp (mem_filter.mp (hx y hy).1).1).1
    have h1 := (mem_Ioc.mp (mem_filter.mp hy).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : y-x ≤ N)))
  have hav (i : ℕ) (hi : i ∈ S.image r) (p : ℕ) (hp : p ∈ primes z a c h) :
      ¬ p ∣ x+L*i ∧ ¬ (p:ℤ) ∣ ↑(x+L*i:ℕ)+h := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rw [hr y hy]
    exact avoid hz hy hp
  have hj : Set.InjOn r ↑S := by
    intro y hy w hw he
    rw [← hr y hy, ← hr w hw, he]
  have ans := count hz (prime_conditions hz) hv x (N/L+1) hn (S.image r) hsub hav
  rw [card_image_of_injOn hj] at ans
  rw [count_eq]
  exact ans

private theorem scales {N a c : ℕ} (hN : 1 < (N:ℝ)) (hJ : 1 < sieveJ N)
    (ha : 0 < a) (hc : 0 < c)
    (ha' : (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/8)) (hc' : (c:ℝ) ≤ (N:ℝ)^((1:ℝ)/8)) :
    1 < sieveZ N ∧ (sieveZ N ^ 8)^6 ≤ (N:ℝ)/(Nat.lcm a c : ℝ) := by
  have hlog := Real.log_pos hJ
  have hr : 128 ≤ sieveR N := by
    unfold sieveR
    rw [le_div_iff₀ hlog]
    linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < sieveJ N)]
  have hr0 : 0 < sieveR N := by linarith
  have hn : 0 < (N:ℝ) := by linarith
  have hl := Nat.lcm_pos ha hc
  have hm : (Nat.lcm a c : ℝ) ≤ (N:ℝ)^((1:ℝ)/8)*(N:ℝ)^((1:ℝ)/8) := by
    apply le_trans _ (mul_le_mul ha' hc' (by positivity) (by positivity))
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos ha hc) (Nat.lcm_dvd_mul a c)
  unfold sieveZ
  refine ⟨Real.one_lt_rpow hN (by positivity), (le_div_iff₀ (by positivity)).mpr ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn,
    ← Real.rpow_add hn]
  apply le_trans _ (Real.rpow_one (N:ℝ)).le
  apply Real.rpow_le_rpow_of_exponent_le hN.le
  push_cast
  field_simp
  linarith


private theorem exponents (x κ : ℝ) (hx : 0 ≤ x) (hk : 0 < κ) :
    1 - (1 + κ) ^ (-3 : ℤ) - 3 * κ * x ≤ 3 * sieveG x ∧
    κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 < 2 * κ ^ 2 ∧
    2 * (x - 1) ≤ (1 + κ) * (x ^ 2 - 1) + κ ^ 2 / (1 + κ) := by
  let v := x ^ ((1:ℝ)/4)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv3 : v^3 = x^((3:ℝ)/4) := by
    unfold v
    rw [← Real.rpow_mul_natCast hx]; norm_num
  have hv4 : v^4 = x := by
    unfold v
    rw [← Real.rpow_mul_natCast hx]; norm_num
  have hp : 0 < 1+κ := by linarith
  rw [show (1+κ)^(-3:ℤ) = ((1+κ)^3)⁻¹ by rw [zpow_neg]; norm_num]
  refine ⟨?_,?_,?_⟩
  · unfold sieveG
    rw [← hv3, ← hv4]
    field_simp
    linarith only [show 0 ≤ ((1+κ)*v-1)^2 * (3*((1+κ)*v)^2+2*((1+κ)*v)+1) by positivity]
  · field_simp
    linarith only [show 0 < κ^3*(10+15*κ+6*κ^2) by positivity]
  · field_simp
    linarith only [sq_nonneg ((1+κ)*x-1)]

end PairSieve

/-- The elementary upper sieve, tangent inequalities and exact saving exponents.
The upper bound uses the absolute constant 6. -/
public theorem target4_selberg_smooth_pair_sieve :
    (∀ (N : ℕ) (h : ℤ) (z : ℝ) (a c : ℕ), 0 < a → 0 < c →
      ¬ ((Nat.gcd a c : ℤ) ∣ h) → smoothPairCount N h z a c = 0) ∧
    (∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (N : ℕ) (h : ℤ) (a c : ℕ), N₀ ≤ N →
        1 ≤ |h| → |(h : ℝ)| ≤ (Real.log (N : ℝ)) ^ 3 →
        IsSmooth (sieveZ N) a → IsSmooth (sieveZ N) c →
        (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) →
        (c : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) →
        ((Nat.gcd a c : ℤ) ∣ h) →
        (smoothPairCount N h (sieveZ N) a c : ℝ) ≤
          C * ((N : ℝ) / (Nat.lcm a c : ℝ)) *
            ∏ p ∈ (Finset.Icc 2 ⌊sieveZ N⌋₊).filter
              (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ 2 * (a : ℤ) * (c : ℤ) * h)),
              (1 - 2 / (p : ℝ))) ∧
    (∀ x κ : ℝ, 0 ≤ x → 0 < κ →
      1 - (1 + κ) ^ (-3 : ℤ) - 3 * κ * x ≤ 3 * sieveG x ∧
      κ - (1 - (1 + κ) ^ (-3 : ℤ)) / 3 < 2 * κ ^ 2 ∧
      2 * (x - 1) ≤ (1 + κ) * (x ^ 2 - 1) + κ ^ 2 / (1 + κ)) ∧
    (2 * etaParam < deltaZero ∧
      -etaParam * (etaParam / 4) + 2 * (etaParam / 4) ^ 2 + etaParam ^ 2 / 40 = -queExp ∧
      -etaParam * (etaParam / 2) + (etaParam / 2) ^ 2 = -(etaParam ^ 2 / 4) ∧
      queExp - (2 * (wignerDerivOrder : ℝ) + 3) * ballExp = ballExp) := by
  refine ⟨PairSieve.incompatible, ?_, PairSieve.exponents, ?_⟩
  · obtain ⟨N₀,h0⟩ := exists_nat_gt (Real.exp (Real.exp 1))
    refine ⟨N₀, 6, by norm_num, ?_⟩
    intro N h a c hN _ _ ha hc ha' hc' _
    have h1 := h0.trans_le (by exact_mod_cast hN : (N₀:ℝ) ≤ N)
    have h2 : 1 < (N:ℝ) := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans h1
    have hJ : 1 < sieveJ N := by
      unfold sieveJ
      rw [← Real.exp_lt_exp, Real.exp_log (Real.log_pos h2), ← Real.exp_lt_exp,
        Real.exp_log (by linarith : 0 < (N:ℝ))]
      exact h1
    obtain ⟨hz,hv⟩ := PairSieve.scales h2 hJ ha.1 hc.1 ha' hc'
    exact PairSieve.sieve_on_progression N a c h _ hz ha.1 hc.1 hv
  · norm_num [deltaZero, etaParam, queExp, ballExp, wignerDerivOrder]

end EffectiveQUE
