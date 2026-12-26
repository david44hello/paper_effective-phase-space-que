-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Orthogonal form of the two-class Selberg sieve

At each prime p, take the function that equals -1 on the two excluded
residues and 2/(p-2) elsewhere. Its mean is zero and its mean square is
2/(p-2). Products of these functions are orthogonal over complete periods.
We use a short enough cutoff to bound the last, incomplete period directly.
-/

noncomputable section
namespace EffectiveQUE.PairSieve
open Finset

@[expose] public def modulus (s : Finset ℕ) := ∏ p ∈ s, p
@[expose] public def localMass (p : ℕ) : ℝ := 2 / ((p:ℝ)-2)
@[expose] public def mass (s : Finset ℕ) := ∏ p ∈ s, localMass p
@[expose] public def short (P : Finset ℕ) (Q : ℝ) :=
  P.powerset.filter fun s => (modulus s : ℝ) ≤ Q

private theorem blocks (f : ℕ → ℝ) (n m : ℕ) :
    ∑ i ∈ range (n*m), f i = ∑ i ∈ range m, ∑ j ∈ range n, f (j*m+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [sum_range_succ, sum_add_distrib]

private theorem residue_sum (p : ℕ) (hp : Nat.Prime p) (x A : ZMod p) (ha : A ≠ 0)
    (f : ZMod p → ℝ) [NeZero p] :
    ∑ i ∈ range p, f (x+A*i) = ∑ u, f u := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply sum_bij (fun (i : ℕ) _ => x+A*i)
  · simp
  · intro i hi j hj he
    have h : (i:ZMod p) = j := mul_left_cancel₀ ha (add_left_cancel he)
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val h
  · intro y _
    let z := (y-x)/A
    refine ⟨z.val, mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val, show A*z = y-x from mul_div_cancel₀ _ ha]
    rw [add_comm, sub_add_cancel]
  · intros; rfl

private theorem crt (s : Finset ℕ) (L : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬p ∣ L)
    (f : (p : ℕ) → ZMod p → ℝ) (a : ℕ → ℝ)
    (ha : ∀ p ∈ s, ∀ [NeZero p], ∑ u, f p u = (p:ℝ)*a p) (x : ℕ) :
    ∑ i ∈ range (modulus s), ∏ p ∈ s, f p (↑(x+L*i : ℕ)) =
      (modulus s:ℝ) * ∏ p ∈ s, a p := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hps ih =>
    obtain ⟨hp, hl⟩ := hs p (mem_insert_self ..)
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have hs' := fun q (hq : q ∈ s) => hs q (mem_insert_of_mem hq)
    have hd : ¬ p ∣ modulus s := by
      intro h
      obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun i => i)).mp h
      exact hps (((Nat.prime_dvd_prime_iff_eq hp (hs' q hq).1).mp hdiv).symm ▸ hq)
    have hz : (L * modulus s : ZMod p) ≠ 0 := by
      rw [← Nat.cast_mul, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (hp.dvd_mul.mp h).elim hl hd
    rw [show modulus (insert p s) = p * modulus s by simp [modulus,hps],
      blocks, prod_insert hps]
    have inner (i : ℕ) :
        ∑ j ∈ range p, ∏ q ∈ insert p s, f q (↑(x+L*(j*modulus s+i) : ℕ)) =
          ((p:ℝ) * a p) * ∏ q ∈ s, f q (↑(x+L*i : ℕ)) := by
      rw [← ha p (mem_insert_self ..), ← residue_sum p hp (↑(x+L*i : ℕ)) _ hz, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [prod_insert hps]
      congr 1
      · push_cast; ring_nf
      · apply prod_congr rfl
        intro q hq
        have hzero : (modulus s : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem (fun x => x) hq)
        push_cast
        rw [hzero, mul_zero, zero_add]
    simp_rw [inner]
    rw [← mul_sum, ih hs' (fun q hq => ha q (mem_insert_of_mem hq)), Nat.cast_mul]
    ring


private def wave (p : ℕ) (h : ℤ) (v : ZMod p) : ℝ :=
  if v = 0 ∨ v = -(h:ZMod p) then -1 else localMass p

private theorem mom {p : ℕ} [NeZero p] {h : ℤ} (hh : ¬ (p:ℤ) ∣ h)
    (A B : ℝ) :
    (∑ v : ZMod p, if v = 0 ∨ v = -(h:ZMod p) then A else B) =
      2*A + ((p:ℝ)-2)*B := by
  have hn : -(h:ZMod p) ≠ 0 := neg_ne_zero.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hh)
  have step (v : ZMod p) :
      (if v = 0 ∨ v = -(h:ZMod p) then A else B) =
        B + (if v = 0 then A-B else 0) + (if v = -(h:ZMod p) then A-B else 0) := by
    by_cases hz : v = 0
    · subst v; simp [Ne.symm hn]
    by_cases hv : v = -(h:ZMod p) <;> simp [hz,hv,hn]
  simp_rw [step, sum_add_distrib]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring

private theorem moments {p : ℕ} [NeZero p] {h : ℤ} (hp : 2 < p) (hh : ¬ (p:ℤ) ∣ h) :
    (∑ v : ZMod p, wave p h v) = 0 ∧
      (∑ v : ZMod p, wave p h v * wave p h v) = (p:ℝ) * localMass p := by
  have pp : (p:ℝ)-2 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hp))
  unfold wave
  constructor
  · rw [mom hh]
    unfold localMass; field_simp; ring
  · have aux (b : Prop) [Decidable b] (x y : ℝ) :
        (if b then x else y)*(if b then x else y) = if b then x*x else y*y := by split <;> rfl
    simp_rw [aux]
    rw [mom hh]
    unfold localMass; field_simp; ring

private def mode (s : Finset ℕ) (h : ℤ) (x : ℕ) := ∏ p ∈ s, wave p h x

private theorem ortho (s t : Finset ℕ) (L x : ℕ) (h : ℤ)
    (hs : ∀ p ∈ s ∪ t, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ L ∧ ¬ (p:ℤ) ∣ h) :
    ∑ i ∈ range (modulus (s ∪ t)), mode s h (x+L*i) * mode t h (x+L*i) =
      (modulus (s ∪ t):ℝ) * (if s = t then mass s else 0) := by
  let f := fun p (v : ZMod p) => wave p h v * (if p ∈ s ∩ t then wave p h v else 1)
  let a := fun p => if p ∈ s ∩ t then localMass p else 0
  have ha (p : ℕ) (hp : p ∈ s ∪ t) [NeZero p] : ∑ v, f p v = (p:ℝ) * a p := by
    have g := moments (hs p hp).2.1 (hs p hp).2.2.2
    by_cases hb : p ∈ s ∩ t
    · simpa only [f,a, ite_eq_left hb] using g.2
    · simpa only [f,a, ite_eq_right hb, mul_one, mul_zero] using g.1
  have hap : ∏ p ∈ s ∪ t, a p = if s = t then mass s else 0 := by
    split_ifs with eq
    · subst t
      simp only [union_idempotent, mass]
      exact prod_congr rfl (fun p hp => by simp [a,hp])
    · have hh : ∃ p ∈ s ∪ t, p ∉ s ∩ t := by
        by_contra! he
        exact eq (Finset.ext fun p => ⟨fun hp => (mem_inter.mp
          (he p (mem_union.mpr (.inl hp)))).2, fun hp => (mem_inter.mp
          (he p (mem_union.mpr (.inr hp)))).1⟩)
      obtain ⟨p,hp,hp'⟩ := hh
      exact prod_eq_zero hp (by simp only [a, ite_eq_right hp'])
  rw [← hap, ← crt _ _ (fun p hp => ⟨(hs p hp).1, (hs p hp).2.2.1⟩) f a ha]
  apply sum_congr rfl
  intro i _
  unfold mode f
  rw [← prod_union_inter, prod_mul_distrib, ← prod_filter]
  have eq : (s ∪ t).filter (fun p => p ∈ s ∩ t) = s ∩ t := by
    ext p; simp; tauto
  rw [eq]


public theorem local_pos {p : ℕ} (hp : 2 < p) : 0 < localMass p :=
  div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hp))

private theorem mode_le {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p) (h : ℤ) (x : ℕ) :
    |mode s h x| ≤ (modulus s:ℝ) := by
  unfold mode modulus
  rw [abs_prod, Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p hp
  have ha : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hs p hp)
  unfold wave
  split
  · rw [abs_neg, abs_one]; linarith
  rw [abs_of_pos (local_pos (hs p hp))]
  exact (div_le_iff₀ (by linarith : (0:ℝ) < p-2)).mpr (by nlinarith)

private theorem full_blocks {D : ℕ} {f : ℕ → ℝ} {A : ℝ}
    (ha : ∀ u, ∑ i ∈ range D, f (u+i) = (D:ℝ)*A) (n : ℕ) :
    ∑ i ∈ range (D*n), f i = ↑(D*n:ℕ)*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ha, Nat.cast_add, add_mul]

private theorem incomplete {D : ℕ} {f : ℕ → ℝ} {A B : ℝ} (hD : 0 < D)
    (ha : ∀ u, ∑ i ∈ range D, f (u+i) = (D:ℝ)*A) (hp : 0 ≤ A)
    (hb : ∀ i, f i ≤ B) (hn : 0 ≤ B) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ n*A + D*B := by
  have split := sum_range_add f (D*(n/D)) (n%D)
  rw [Nat.div_add_mod, full_blocks ha] at split
  rw [split]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le n D) hp
  calc
    _ ≤ ∑ _i ∈ range (n%D), B := sum_le_sum fun _ _ => hb _
    _ = (↑(n%D):ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hD).le) hn

private theorem mod_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < modulus s := prod_pos (fun p hp => (hs p hp).pos)

private theorem cross {s t : Finset ℕ} {L : ℕ} {h : ℤ} {Q : ℝ}
    (hp : ∀ p ∈ s ∪ t, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ L ∧ ¬ (p:ℤ) ∣ h)
    (hs : (modulus s:ℝ) ≤ Q) (ht : (modulus t:ℝ) ≤ Q) (x n : ℕ) :
    ∑ i ∈ range n, mode s h (x+L*i) * mode t h (x+L*i) ≤
      (n:ℝ) * (if s = t then mass s else 0) + Q^4 := by
  have hQ := (Nat.cast_nonneg _).trans hs
  have hst := mod_pos (fun p hq => (hp p hq).1)
  have hD : (modulus (s ∪ t):ℝ) ≤ Q^2 := by
    have hi := mod_pos (s := s ∩ t) (fun p hq => (hp p
      (mem_union.mpr (.inl (mem_inter.mp hq).1))).1)
    have hm : modulus (s ∪ t) * modulus (s ∩ t) = modulus s * modulus t :=
      prod_union_inter
    have hu : modulus (s ∪ t) ≤ modulus s * modulus t :=
      hm ▸ Nat.le_mul_of_pos_right _ hi
    rw [sq]
    exact le_trans (by exact_mod_cast hu : (modulus (s ∪ t):ℝ) ≤ (modulus s:ℝ)*modulus t)
      (mul_le_mul hs ht (by positivity) hQ)
  apply le_trans _ (add_le_add (le_refl _)
    (show (modulus (s ∪ t):ℝ) * Q^2 ≤ Q^4 by
      linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg Q)]))
  apply incomplete hst _ _ _ (sq_nonneg Q)
  · intro u
    simpa only [Nat.mul_add, ← Nat.add_assoc] using ortho s t L (x+L*u) h hp
  · split
    · exact prod_nonneg fun p hq =>
        (local_pos (hp p (mem_union.mpr (.inl hq))).2.1).le
    · exact le_rfl
  · intro i
    apply le_trans (le_abs_self _)
    rw [abs_mul, sq]
    refine mul_le_mul ((mode_le (fun p hq =>
      (hp p (mem_union.mpr (.inl hq))).2.1) h _).trans hs) ?_ (abs_nonneg _) hQ
    exact (mode_le (fun p hq => (hp p (mem_union.mpr (.inr hq))).2.1) h _).trans ht

private theorem short_card {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (Q : ℝ) (hQ : 1 ≤ Q) :
    ((short P Q).card:ℝ) ≤ Q := by
  have hs (s : Finset ℕ) (hs : s ∈ short P Q) :=
    fun p (hp : p ∈ s) => hP p (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hc : (short P Q).card ≤ (Ioc 0 ⌊Q⌋₊).card := by
    apply card_le_card_of_injOn modulus
    · intro s h
      exact mem_Ioc.mpr ⟨mod_pos (hs s h), Nat.le_floor (mem_filter.mp h).2⟩
    · intro s h t g eq
      have hh := congrArg Nat.primeFactors eq
      simpa only [modulus, Nat.primeFactors_prod (hs s h), Nat.primeFactors_prod (hs t g)] using hh
  simp only [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (show ((short P Q).card:ℝ) ≤ ⌊Q⌋₊ by exact_mod_cast hc).trans
    (Nat.floor_le (by linarith))


private theorem quadratic {P : Finset ℕ} {L : ℕ} {h : ℤ} {Q : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ L ∧ ¬ (p:ℤ) ∣ h)
    (hQ : 1 ≤ Q) (x n : ℕ) :
    ∑ i ∈ range n, (∑ s ∈ short P Q, mode s h (x+L*i))^2 ≤
      (n:ℝ) * (∑ s ∈ short P Q, mass s) + Q^6 := by
  let S := short P Q
  have ht (s : Finset ℕ) (hs : s ∈ S) : s ⊆ P ∧ (modulus s:ℝ) ≤ Q :=
    ⟨mem_powerset.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
  have hc : (S.card:ℝ) ≤ Q := short_card (fun p hq => (hp p hq).1) Q hQ
  calc
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ i ∈ range n, mode s h (x+L*i) * mode t h (x+L*i) := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((n:ℝ) * (if s = t then mass s else 0) + Q^4) := by
      refine sum_le_sum fun s hs => sum_le_sum fun t ht' => ?_
      exact cross (fun p hq => hp p (union_subset (ht s hs).1 (ht t ht').1 hq))
        (ht s hs).2 (ht t ht').2 _ _
    _ = (n:ℝ) * (∑ s ∈ S, mass s) + (S.card:ℝ)^2 * Q^4 := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rw [show (∑ s ∈ S, ∑ t ∈ S, if s = t then mass s else 0) = ∑ s ∈ S, mass s by
        exact sum_congr rfl fun s hs => by simp [hs]]
      ring
    _ ≤ _ := by
      rw [show Q^6 = Q^2*Q^4 by ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hc 2) (by positivity))

/-- Orthogonal sieve estimate on a progression with two excluded residues
per prime. The error is independent of the length of the progression. -/
public theorem sift {P : Finset ℕ} {L : ℕ} {h : ℤ} {Q : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ L ∧ ¬ (p:ℤ) ∣ h)
    (hQ : 1 ≤ Q) (x n : ℕ) (A : Finset ℕ) (ha : A ⊆ range n)
    (hav : ∀ i ∈ A, ∀ p ∈ P, ¬ p ∣ x+L*i ∧ ¬ (p:ℤ) ∣ ↑(x+L*i:ℕ) + h) :
    (A.card:ℝ) * (∑ s ∈ short P Q, mass s)^2 ≤
      (n:ℝ) * (∑ s ∈ short P Q, mass s) + Q^6 := by
  have hw (i : ℕ) (hi : i ∈ A) (s : Finset ℕ) (hs : s ∈ short P Q) :
      mode s h (x+L*i) = mass s := by
    apply prod_congr rfl
    intro p hq
    obtain ⟨hn,hh⟩ := hav i hi p (mem_powerset.mp (mem_filter.mp hs).1 hq)
    have hz : (↑(x+L*i:ℕ):ZMod p) ≠ -(h:ZMod p) := by
      intro he
      apply hh
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at he ⊢
      rw [he, neg_add_cancel]
    exact ite_eq_right (not_or.mpr ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp hn,hz⟩)
  apply le_trans _ (quadratic hp hQ x n)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_)))
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _))
  rw [sum_congr rfl (hw i hi)]

end EffectiveQUE.PairSieve
