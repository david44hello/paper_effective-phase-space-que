-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target 6 — Hilbert Weighted-Shift Operator Norms, Cutoff Sandwich, and Six Conductor Bounds

Proves the bilateral and unilateral Hilbert-space weighted-shift operator norm identities, the
cross-sign `|d| ≥ 2ℓ` tail decay, the self-adjoint radial cutoff sandwich and shrinking-ball
exponent balance, and all six analytic conductor two-sided bounds of Lemma 2.1 and Section 9.1.
-/

@[expose] public section

namespace EffectiveQUE

open scoped ComplexInnerProductSpace BigOperators

private lemma lp2_sq_norm_eq_tsum {ι : Type*} (f : lp (fun _ : ι => ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = (⟪f, f⟫).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, lp.inner_eq_tsum]
  have hsum : Summable (fun i : ι => ⟪f i, f i⟫) := lp.summable_inner f f
  rw [Complex.re_tsum hsum]
  congr 1
  funext i
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f i)

private lemma hilbert_bilateral_shift_norm
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : HilbertBasis ℤ ℂ H) (d : ℤ) (w : ℤ → ℂ) (M : ℝ) (T : H →L[ℂ] H)
    (hM : 0 ≤ M) (hw : ∀ k : ℤ, ‖w k‖ ≤ M) (hT : ∀ k : ℤ, T (ψ k) = w k • ψ (k + d)) :
    ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound T hM
  intro u
  have hrepr : ∀ m : ℤ, ψ.repr (T u) m = ψ.repr u (m - d) * w (m - d) := by
    intro m
    rw [ψ.repr_apply_apply]
    have hhas : HasSum (fun k : ℤ => ψ.repr u k • ψ k) u := ψ.hasSum_repr u
    have hThas : HasSum (fun k : ℤ => T (ψ.repr u k • ψ k)) (T u) := hhas.map T T.continuous
    have hihas : HasSum (fun k : ℤ => ⟪ψ m, T (ψ.repr u k • ψ k)⟫) ⟪ψ m, T u⟫ :=
      hThas.map (innerSL ℂ (ψ m)) (innerSL ℂ (ψ m)).continuous
    have hterm : ∀ k : ℤ, ⟪ψ m, T (ψ.repr u k • ψ k)⟫ =
        if k = m - d then ψ.repr u (m - d) * w (m - d) else 0 := by
      intro k
      rw [map_smul, hT k, inner_smul_right, inner_smul_right]
      by_cases hk : k = m - d
      · subst hk
        have hkd : m - d + d = m := sub_add_cancel m d
        rw [hkd, inner_self_eq_norm_sq_to_K, ψ.orthonormal.1 m]
        simp
      · have hne : m ≠ k + d := by omega
        rw [ψ.orthonormal.2 hne]
        simp [hk]
    have hsum_eq : ∑' k : ℤ, ⟪ψ m, T (ψ.repr u k • ψ k)⟫ = ψ.repr u (m - d) * w (m - d) := by
      simp_rw [hterm]
      rw [tsum_ite_eq]
    rw [← hihas.tsum_eq, hsum_eq]
  have hsq : ‖T u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    have hTu : ‖T u‖ ^ 2 = ∑' m : ℤ, ‖ψ.repr (T u) m‖ ^ 2 := by
      rw [← ψ.repr.norm_map (T u), lp2_sq_norm_eq_tsum]
    have hu : ‖u‖ ^ 2 = ∑' k : ℤ, ‖ψ.repr u k‖ ^ 2 := by
      rw [← ψ.repr.norm_map u, lp2_sq_norm_eq_tsum]
    have hsum_u : Summable (fun k : ℤ => ‖ψ.repr u k‖ ^ 2) := by
      have := lp.summable_inner (𝕜 := ℂ) (ψ.repr u) (ψ.repr u)
      have hre := Complex.reCLM.summable this
      exact hre.congr (fun k => inner_self_eq_norm_sq (𝕜 := ℂ) (ψ.repr u k))
    have hsum_shift : Summable (fun m : ℤ => ‖ψ.repr u (m - d)‖ ^ 2) :=
      (Equiv.subRight d).summable_iff.mpr hsum_u
    have hsum_Tu : Summable (fun m : ℤ => ‖ψ.repr (T u) m‖ ^ 2) := by
      have := lp.summable_inner (𝕜 := ℂ) (ψ.repr (T u)) (ψ.repr (T u))
      have hre := Complex.reCLM.summable this
      exact hre.congr (fun m => inner_self_eq_norm_sq (𝕜 := ℂ) (ψ.repr (T u) m))
    rw [hTu, mul_pow, hu, ← tsum_mul_left]
    have hshift_eq : (∑' k : ℤ, M ^ 2 * ‖ψ.repr u k‖ ^ 2) =
        ∑' m : ℤ, M ^ 2 * ‖ψ.repr u (m - d)‖ ^ 2 :=
      ((Equiv.subRight d).tsum_eq (fun k => M ^ 2 * ‖ψ.repr u k‖ ^ 2)).symm
    rw [hshift_eq]
    refine hsum_Tu.tsum_le_tsum (fun m => ?_) (hsum_shift.mul_left (M ^ 2))
    rw [hrepr m, norm_mul, mul_pow]
    have hwm : ‖w (m - d)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw (m - d)) 2
    nlinarith [sq_nonneg ‖ψ.repr u (m - d)‖]
  have hTu_nn : 0 ≤ ‖T u‖ := norm_nonneg (T u)
  have hMu_nn : 0 ≤ M * ‖u‖ := mul_nonneg hM (norm_nonneg u)
  nlinarith

private lemma hilbert_unilateral_shift_norm
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : HilbertBasis ℕ ℂ H) (d : ℤ) (w : ℕ → ℂ) (M : ℝ) (T : H →L[ℂ] H)
    (hM : 0 ≤ M)
    (hw : ∀ j : ℕ, (0 : ℤ) ≤ (j : ℤ) + d → ‖w j‖ ≤ M)
    (hT : ∀ j : ℕ, T (ψ j) =
      if (0 : ℤ) ≤ (j : ℤ) + d then w j • ψ ((j : ℤ) + d).toNat else 0) :
    ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound T hM
  intro u
  have hrepr : ∀ m : ℕ, ψ.repr (T u) m =
      if (0 : ℤ) ≤ (m : ℤ) - d then
        ψ.repr u ((m : ℤ) - d).toNat * w ((m : ℤ) - d).toNat
      else 0 := by
    intro m
    rw [ψ.repr_apply_apply]
    have hhas : HasSum (fun j : ℕ => ψ.repr u j • ψ j) u := ψ.hasSum_repr u
    have hThas : HasSum (fun j : ℕ => T (ψ.repr u j • ψ j)) (T u) := hhas.map T T.continuous
    have hihas : HasSum (fun j : ℕ => ⟪ψ m, T (ψ.repr u j • ψ j)⟫) ⟪ψ m, T u⟫ :=
      hThas.map (innerSL ℂ (ψ m)) (innerSL ℂ (ψ m)).continuous
    rw [← hihas.tsum_eq]
    by_cases hm : (0 : ℤ) ≤ (m : ℤ) - d
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
      set j₀ : ℕ := ((m : ℤ) - d).toNat
      have hj₀ : (j₀ : ℤ) = (m : ℤ) - d := Int.toNat_of_nonneg hm
      have hterm : ∀ j : ℕ, ⟪ψ m, T (ψ.repr u j • ψ j)⟫ =
          if j = j₀ then ψ.repr u j₀ * w j₀ else 0 := by
        intro j
        rw [map_smul, hT j, inner_smul_right]
        split_ifs with hjd hj_eq hj_eq
        · subst hj_eq
          have heq : ((j₀ : ℤ) + d).toNat = m := by omega
          rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, ψ.orthonormal.1 m]
          simp
        · have hne : m ≠ ((j : ℤ) + d).toNat := by omega
          rw [inner_smul_right, ψ.orthonormal.2 hne]
          simp
        · exfalso; omega
        · simp
      simp_rw [hterm]
      rw [tsum_ite_eq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
      have hterm : ∀ j : ℕ, ⟪ψ m, T (ψ.repr u j • ψ j)⟫ = 0 := by
        intro j
        rw [map_smul, hT j, inner_smul_right]
        split_ifs with hjd
        · have hne : m ≠ ((j : ℤ) + d).toNat := by omega
          rw [inner_smul_right, ψ.orthonormal.2 hne]
          simp
        · simp
      simp_rw [hterm]
      exact tsum_zero
  have hsq : ‖T u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    have hTu : ‖T u‖ ^ 2 = ∑' m : ℕ, ‖ψ.repr (T u) m‖ ^ 2 := by
      rw [← ψ.repr.norm_map (T u), lp2_sq_norm_eq_tsum]
    have hu : ‖u‖ ^ 2 = ∑' j : ℕ, ‖ψ.repr u j‖ ^ 2 := by
      rw [← ψ.repr.norm_map u, lp2_sq_norm_eq_tsum]
    have hsum_u : Summable (fun j : ℕ => ‖ψ.repr u j‖ ^ 2) := by
      have := lp.summable_inner (𝕜 := ℂ) (ψ.repr u) (ψ.repr u)
      have hre := Complex.reCLM.summable this
      exact hre.congr (fun j => inner_self_eq_norm_sq (𝕜 := ℂ) (ψ.repr u j))
    rw [hTu, mul_pow, hu, ← tsum_mul_left]
    -- Compare via finite partial sums so the injective index map `m ↦ (m - d).toNat` works cleanly
    refine Real.tsum_le_of_sum_range_le (fun m => sq_nonneg _) ?_
    intro n
    set S : Finset ℕ := (Finset.range n).filter (fun m => (0 : ℤ) ≤ (m : ℤ) - d)
    have hsub : ∑ m ∈ Finset.range n, ‖ψ.repr (T u) m‖ ^ 2 =
        ∑ m ∈ S, ‖ψ.repr (T u) m‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : (0 : ℤ) ≤ (m : ℤ) - d
      · simp only [hm, ↓reduceIte]
      · simp only [hrepr m, hm, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
    rw [hsub]
    have hle1 : ∑ m ∈ S, ‖ψ.repr (T u) m‖ ^ 2 ≤
        ∑ m ∈ S, M ^ 2 * ‖ψ.repr u ((m : ℤ) - d).toNat‖ ^ 2 := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' : (0 : ℤ) ≤ (m : ℤ) - d := (Finset.mem_filter.mp hm).2
      simp only [hrepr m, hm', ↓reduceIte, norm_mul, mul_pow]
      have hjd : (0 : ℤ) ≤ (((m : ℤ) - d).toNat : ℤ) + d := by omega
      have hwm : ‖w ((m : ℤ) - d).toNat‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hw _ hjd) 2
      nlinarith [sq_nonneg ‖ψ.repr u ((m : ℤ) - d).toNat‖]
    have hinj : Set.InjOn (fun m : ℕ => ((m : ℤ) - d).toNat) (S : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      have h1 : (0 : ℤ) ≤ (m₁ : ℤ) - d := (Finset.mem_filter.mp hm₁).2
      have h2 : (0 : ℤ) ≤ (m₂ : ℤ) - d := (Finset.mem_filter.mp hm₂).2
      omega
    have himg : ∑ m ∈ S, M ^ 2 * ‖ψ.repr u ((m : ℤ) - d).toNat‖ ^ 2 =
        ∑ j ∈ S.image (fun m : ℕ => ((m : ℤ) - d).toNat), M ^ 2 * ‖ψ.repr u j‖ ^ 2 :=
      (Finset.sum_image (f := fun j : ℕ => M ^ 2 * ‖ψ.repr u j‖ ^ 2) hinj).symm
    calc
      ∑ m ∈ S, ‖ψ.repr (T u) m‖ ^ 2
          ≤ ∑ j ∈ S.image (fun m : ℕ => ((m : ℤ) - d).toNat), M ^ 2 * ‖ψ.repr u j‖ ^ 2 := by
            rw [← himg]; exact hle1
      _ ≤ ∑' j : ℕ, M ^ 2 * ‖ψ.repr u j‖ ^ 2 :=
            (hsum_u.mul_left (M ^ 2)).sum_le_tsum _ (fun _ _ => by positivity)
  have hTu_nn : 0 ≤ ‖T u‖ := norm_nonneg (T u)
  have hMu_nn : 0 ≤ M * ‖u‖ := mul_nonneg hM (norm_nonneg u)
  nlinarith

private lemma cross_sign_tail_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∑' d : ℤ, if |(d : ℝ)| < 2 * (ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ)) ≤
      2 / (ℓ : ℝ) := by
  let f : ℤ → ℝ := fun d => if |(d : ℝ)| < 2 * (ℓ : ℝ) then 0 else (1 + |(d : ℝ)|) ^ (-2 : ℤ)
  have hf_nonneg : ∀ d : ℤ, 0 ≤ f d := by
    intro d; dsimp only [f]; split_ifs <;> positivity
  have hf_even : ∀ n : ℕ, f (-(n : ℤ)) = f (n : ℤ) := by
    intro n; dsimp only [f]; simp
  have hsum_nat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      have := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      exact this
    exact (summable_nat_add_iff 1).mpr h1 |>.congr (fun n => by push_cast; ring)
  have hf_nat_sum : Summable (fun n : ℕ => f (n : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun n => hf_nonneg n) (fun n => ?_) hsum_nat
    dsimp only [f]
    split_ifs
    · positivity
    · rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      exact le_rfl
  have hf_int_sum : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hf_nat_sum, ?_⟩
    exact hf_nat_sum.congr (fun n => (hf_even n).symm)
  have hsplit : ∑' d : ℤ, f d = f 0 + ∑' n : ℕ, (f (n + 1 : ℕ) + f (-(n + 1 : ℕ) : ℤ)) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hf_int_sum]
    have hpos : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hf_nat_sum
    have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
      hpos.congr (fun n => (hf_even (n + 1)).symm)
    have hp1 : ∑' n : ℕ+, f (n : ℤ) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
      simpa [Equiv.pnatEquivNat] using
        Equiv.pnatEquivNat.tsum_eq (fun n : ℕ => f ((n + 1 : ℕ) : ℤ))
    have hp2 : ∑' n : ℕ+, f (-(n : ℤ)) = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
      simpa [Equiv.pnatEquivNat] using
        Equiv.pnatEquivNat.tsum_eq (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ)))
    rw [hp1, hp2, hpos.tsum_add hneg, add_assoc]
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    have h0 : |(0 : ℝ)| < 2 * (ℓ : ℝ) := by
      rw [abs_zero]
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    simp only [Int.cast_zero, h0, ↓reduceIte]
  have hsymm : ∑' n : ℕ, (f (n + 1 : ℕ) + f (-(n + 1 : ℕ) : ℤ)) =
      2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
    have heq : (fun n : ℕ => f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) =
        (fun n : ℕ => 2 * f ((n + 1 : ℕ) : ℤ)) := by
      funext n
      rw [hf_even (n + 1)]
      ring
    rw [heq, tsum_mul_left]
  -- Bound `∑' n, f (n + 1) ≤ 1 / (2 * ℓ)` by telescoping
  have htail : ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) ≤ 1 / (2 * (ℓ : ℝ)) := by
    refine Real.tsum_le_of_sum_range_le (fun n => hf_nonneg _) ?_
    intro N
    set g : ℕ → ℝ := fun k => (2 * (ℓ : ℝ) + (k : ℝ))⁻¹ - (2 * (ℓ : ℝ) + ((k + 1 : ℕ) : ℝ))⁻¹
    have htele : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k =
        (2 * (ℓ : ℝ))⁻¹ - (2 * (ℓ : ℝ) + (K : ℝ))⁻¹ := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [g]
        ring
    have hsplitN : ∑ n ∈ Finset.range N, f ((n + 1 : ℕ) : ℤ) ≤
        ∑ k ∈ Finset.range N, g k := by
      -- Only terms with `n + 1 ≥ 2 * ℓ` are nonzero
      by_cases hN : N ≤ 2 * ℓ - 1
      · have hzero : ∑ n ∈ Finset.range N, f ((n + 1 : ℕ) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hlt : n + 1 < 2 * ℓ := by
            have := Finset.mem_range.mp hn
            omega
          dsimp only [f]
          have hltR : |(((n + 1 : ℕ) : ℤ) : ℝ)| < 2 * (ℓ : ℝ) := by
            rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast hlt
          simp only [hltR, ↓reduceIte]
        rw [hzero]
        refine Finset.sum_nonneg fun k _ => ?_
        dsimp only [g]
        have hpos1 : (0 : ℝ) < 2 * (ℓ : ℝ) + (k : ℝ) := by positivity
        have hle : 2 * (ℓ : ℝ) + (k : ℝ) ≤ 2 * (ℓ : ℝ) + ((k + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        linarith [inv_anti₀ hpos1 hle]
      · push Not at hN
        set M : ℕ := N - (2 * ℓ - 1)
        have hNM : N = (2 * ℓ - 1) + M := by omega
        have hdrop : ∑ n ∈ Finset.range N, f ((n + 1 : ℕ) : ℤ) =
            ∑ k ∈ Finset.range M, f (((2 * ℓ + k : ℕ) : ℤ)) := by
          rw [hNM, Finset.sum_range_add]
          have hfirst : ∑ n ∈ Finset.range (2 * ℓ - 1), f ((n + 1 : ℕ) : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun n hn => ?_
            have hlt : n + 1 < 2 * ℓ := by
              have := Finset.mem_range.mp hn
              omega
            dsimp only [f]
            have hltR : |(((n + 1 : ℕ) : ℤ) : ℝ)| < 2 * (ℓ : ℝ) := by
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast hlt
            simp only [hltR, ↓reduceIte]
          rw [hfirst, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; omega
        rw [hdrop]
        calc
          ∑ k ∈ Finset.range M, f (((2 * ℓ + k : ℕ) : ℤ))
              ≤ ∑ k ∈ Finset.range M, g k := by
                refine Finset.sum_le_sum fun k _ => ?_
                dsimp only [f, g]
                have hge : ¬ |(((2 * ℓ + k : ℕ) : ℤ) : ℝ)| < 2 * (ℓ : ℝ) := by
                  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
                  push_cast; linarith
                simp only [hge, ↓reduceIte]
                rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
                  zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
                set a : ℝ := 2 * (ℓ : ℝ) + (k : ℝ)
                have ha : 0 < a := by
                  have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
                  dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
                have ha1 : 0 < a + 1 := by linarith
                have heq1 : (1 + ((2 * ℓ + k : ℕ) : ℝ)) = a + 1 := by
                  dsimp [a]; push_cast; ring
                have heq2 : 2 * (ℓ : ℝ) + ((k + 1 : ℕ) : ℝ) = a + 1 := by
                  dsimp [a]; push_cast; ring
                rw [heq1, heq2]
                have hdiff : a⁻¹ - (a + 1)⁻¹ = (a * (a + 1))⁻¹ := by
                  field_simp; ring
                rw [hdiff]
                exact inv_anti₀ (mul_pos ha ha1) (by nlinarith)
          _ ≤ ∑ k ∈ Finset.range N, g k := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  fun k _ _ => ?_
                dsimp only [g]
                have hpos1 : (0 : ℝ) < 2 * (ℓ : ℝ) + (k : ℝ) := by positivity
                have hle : 2 * (ℓ : ℝ) + (k : ℝ) ≤ 2 * (ℓ : ℝ) + ((k + 1 : ℕ) : ℝ) := by
                  push_cast; linarith
                linarith [inv_anti₀ hpos1 hle]
    calc
      ∑ n ∈ Finset.range N, f ((n + 1 : ℕ) : ℤ)
          ≤ ∑ k ∈ Finset.range N, g k := hsplitN
      _ = (2 * (ℓ : ℝ))⁻¹ - (2 * (ℓ : ℝ) + (N : ℝ))⁻¹ := htele N
      _ ≤ (2 * (ℓ : ℝ))⁻¹ := by
          have : 0 ≤ (2 * (ℓ : ℝ) + (N : ℝ))⁻¹ := by positivity
          linarith
      _ = 1 / (2 * (ℓ : ℝ)) := by rw [one_div]
  have hfinal : ∑' d : ℤ, f d ≤ 1 / (ℓ : ℝ) := by
    rw [hsplit, hf0, zero_add, hsymm]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    calc
      2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) ≤ 2 * (1 / (2 * (ℓ : ℝ))) := by linarith
      _ = 1 / (ℓ : ℝ) := by field_simp
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h12 : 1 / (ℓ : ℝ) ≤ 2 / (ℓ : ℝ) := by
    apply div_le_div_of_nonneg_right (by norm_num) hℓ_pos.le
  exact hfinal.trans h12

private lemma selfAdjoint_opNorm_le_of_quadratic
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (B : ℝ) (hB : 0 ≤ B)
    (hquad : ∀ u : H, |(⟪S u, u⟫).re| ≤ B * ‖u‖ ^ 2) :
    ‖S‖ ≤ B := by
  have hsym : ∀ x y : H, ⟪S x, y⟫ = ⟪x, S y⟫ := by
    intro x y
    have hadj : ContinuousLinearMap.adjoint S = S := hS
    calc
      ⟪S x, y⟫ = ⟪x, ContinuousLinearMap.adjoint S y⟫ :=
        (ContinuousLinearMap.adjoint_inner_right S x y).symm
      _ = ⟪x, S y⟫ := by rw [hadj]
  have hpol : ∀ u v : H, 4 * (⟪S u, v⟫).re =
      (⟪S (u + v), u + v⟫).re - (⟪S (u - v), u - v⟫).re := by
    intro u v
    have h1 : ⟪S (u + v), u + v⟫ = ⟪S u, u⟫ + ⟪S u, v⟫ + ⟪S v, u⟫ + ⟪S v, v⟫ := by
      simp [map_add, inner_add_left, inner_add_right]; ring
    have h2 : ⟪S (u - v), u - v⟫ = ⟪S u, u⟫ - ⟪S u, v⟫ - ⟪S v, u⟫ + ⟪S v, v⟫ := by
      simp [map_sub, inner_sub_left, inner_sub_right]; ring
    have hre_vu : (⟪S v, u⟫).re = (⟪S u, v⟫).re := by
      rw [hsym v u, ← inner_conj_symm]
      exact Complex.conj_re _
    rw [h1, h2]
    simp [hre_vu]
    ring
  apply ContinuousLinearMap.opNorm_le_bound S hB
  intro u
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hSu : S u = 0
  · rw [hSu, norm_zero]; positivity
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hSu_pos : 0 < ‖S u‖ := norm_pos_iff.mpr hSu
  let c : ℝ := ‖u‖ / ‖S u‖
  let v : H := (c : ℂ) • S u
  have hv_norm : ‖v‖ = ‖u‖ := by
    dsimp [v, c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hu_pos hSu_pos)]
    field_simp
  have hinner : (⟪S u, v⟫).re = ‖u‖ * ‖S u‖ := by
    have hv_eq : v = ((c : ℝ) : ℂ) • S u := rfl
    rw [hv_eq, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hself : (⟪S u, S u⟫).re = ‖S u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S u)
    rw [hself]
    dsimp [c]
    field_simp
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have := parallelogram_law_with_norm (𝕜 := ℂ) u v
    linarith
  have hbound : 4 * (‖u‖ * ‖S u‖) ≤ 4 * (B * ‖u‖ ^ 2) := by
    have hq1 : (⟪S (u + v), u + v⟫).re ≤ B * ‖u + v‖ ^ 2 := (abs_le.mp (hquad (u + v))).2
    have hq2 : -(B * ‖u - v‖ ^ 2) ≤ (⟪S (u - v), u - v⟫).re := (abs_le.mp (hquad (u - v))).1
    have h4 : 4 * (‖u‖ * ‖S u‖) = (⟪S (u + v), u + v⟫).re - (⟪S (u - v), u - v⟫).re := by
      rw [← hinner, hpol u v]
    calc
      4 * (‖u‖ * ‖S u‖) = (⟪S (u + v), u + v⟫).re - (⟪S (u - v), u - v⟫).re := h4
      _ ≤ B * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by linarith
      _ = B * (2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2) := by rw [hpar]
      _ = 4 * (B * ‖u‖ ^ 2) := by rw [hv_norm]; ring
  nlinarith

private lemma selfAdjoint_smul_real
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (m : ℝ) :
    IsSelfAdjoint (((m : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) := by
  change ContinuousLinearMap.adjoint (((m : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) =
    ((m : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal]

private lemma maass_eisenstein_conductor_upper (t s : ℝ) (ht : 3 ≤ t) (hs : 0 ≤ s) :
    (1 + s) * (1 + |2 * t + s|) * (1 + |2 * t - s|) ≤
      8 * t ^ 2 * (1 + |1 / 4 + s ^ 2|) ^ ((3 : ℝ) / 2) := by
  have hmu_eq : |1 / 4 + s ^ 2| = 1 / 4 + s ^ 2 := abs_of_nonneg (by positivity)
  rw [hmu_eq]
  have hmu_ge1 : (1 : ℝ) ≤ 1 + (1 / 4 + s ^ 2) := by nlinarith
  have hpos1 : |2 * t + s| = 2 * t + s := abs_of_nonneg (by linarith)
  rw [hpos1]
  have hsq : ((1 + s) * (1 + (2 * t + s)) * (1 + |2 * t - s|)) ^ 2 ≤
      64 * t ^ 4 * (1 + (1 / 4 + s ^ 2)) ^ 3 := by
    rcases le_or_gt s (2 * t) with hst | hst
    · rw [abs_of_nonneg (by linarith)]
      have hprod : (1 + (2 * t + s)) * (1 + (2 * t - s)) ≤ (7 / 3 * t) ^ 2 := by
        have h1 : (1 + (2 * t + s)) * (1 + (2 * t - s)) = (1 + 2 * t) ^ 2 - s ^ 2 := by ring
        rw [h1]
        have h2 : 1 + 2 * t ≤ 7 / 3 * t := by linarith
        have h3 : (1 + 2 * t) ^ 2 ≤ (7 / 3 * t) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
        nlinarith [sq_nonneg s]
      have h1s : (1 + s) ^ 2 ≤ 2 * (1 + (1 / 4 + s ^ 2)) := by nlinarith [sq_nonneg (s - 1)]
      have hmu_cub : 1 + (1 / 4 + s ^ 2) ≤ (1 + (1 / 4 + s ^ 2)) ^ 3 :=
        le_self_pow₀ hmu_ge1 (by norm_num)
      have hprod_nn : 0 ≤ (1 + (2 * t + s)) * (1 + (2 * t - s)) := by
        have : 0 ≤ 1 + (2 * t + s) := by linarith
        have : 0 ≤ 1 + (2 * t - s) := by linarith
        positivity
      calc
        ((1 + s) * (1 + (2 * t + s)) * (1 + (2 * t - s))) ^ 2
            = (1 + s) ^ 2 * ((1 + (2 * t + s)) * (1 + (2 * t - s))) ^ 2 := by ring
        _ ≤ (2 * (1 + (1 / 4 + s ^ 2))) * ((7 / 3 * t) ^ 2) ^ 2 := by
              have hpsq : ((1 + (2 * t + s)) * (1 + (2 * t - s))) ^ 2 ≤ ((7 / 3 * t) ^ 2) ^ 2 :=
                pow_le_pow_left₀ hprod_nn hprod 2
              have hnn1 : 0 ≤ ((1 + (2 * t + s)) * (1 + (2 * t - s))) ^ 2 := sq_nonneg _
              have hnn2 : 0 ≤ (1 + s) ^ 2 := sq_nonneg _
              nlinarith [pow_nonneg (show 0 ≤ 7 / 3 * t by linarith) 4]
        _ = (4802 / 81 : ℝ) * t ^ 4 * (1 + (1 / 4 + s ^ 2)) := by ring
        _ ≤ 64 * t ^ 4 * (1 + (1 / 4 + s ^ 2)) ^ 3 := by
              have ht4 : 0 ≤ t ^ 4 := by positivity
              nlinarith
    · rw [abs_of_neg (by linarith)]
      have hprod : (1 + (2 * t + s)) * (1 + -(2 * t - s)) ≤ (1 + s) ^ 2 := by
        have : (1 + (2 * t + s)) * (1 + -(2 * t - s)) = (1 + s) ^ 2 - 4 * t ^ 2 := by ring
        nlinarith [sq_nonneg t]
      have hprod_nn : 0 ≤ (1 + (2 * t + s)) * (1 + -(2 * t - s)) := by
        have : 0 ≤ 1 + (2 * t + s) := by linarith
        have : 0 ≤ 1 + -(2 * t - s) := by linarith
        positivity
      have h1s : (1 + s) ^ 2 ≤ 2 * (1 + (1 / 4 + s ^ 2)) := by nlinarith [sq_nonneg (s - 1)]
      have ht4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ t)
      calc
        ((1 + s) * (1 + (2 * t + s)) * (1 + -(2 * t - s))) ^ 2
            = (1 + s) ^ 2 * ((1 + (2 * t + s)) * (1 + -(2 * t - s))) ^ 2 := by ring
        _ ≤ (1 + s) ^ 2 * ((1 + s) ^ 2) ^ 2 := by
              have hpsq := pow_le_pow_left₀ hprod_nn hprod 2
              nlinarith [sq_nonneg (1 + s)]
        _ = ((1 + s) ^ 2) ^ 3 := by ring
        _ ≤ (2 * (1 + (1 / 4 + s ^ 2))) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h1s 3
        _ = 8 * (1 + (1 / 4 + s ^ 2)) ^ 3 := by ring
        _ ≤ 64 * t ^ 4 * (1 + (1 / 4 + s ^ 2)) ^ 3 := by
              have hnn : 0 ≤ (1 + (1 / 4 + s ^ 2)) ^ 3 := by positivity
              nlinarith
  have hrpow : ((1 + (1 / 4 + s ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + (1 / 4 + s ^ 2)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq' : ((1 + s) * (1 + (2 * t + s)) * (1 + |2 * t - s|)) ^ 2 ≤
      (8 * t ^ 2 * (1 + (1 / 4 + s ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2 := by
    calc
      ((1 + s) * (1 + (2 * t + s)) * (1 + |2 * t - s|)) ^ 2
          ≤ 64 * t ^ 4 * (1 + (1 / 4 + s ^ 2)) ^ 3 := hsq
      _ = (8 * t ^ 2 * (1 + (1 / 4 + s ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, hrpow]; ring
  nlinarith [show 0 ≤ (1 + s) * (1 + (2 * t + s)) * (1 + |2 * t - s|) by positivity,
    show 0 ≤ 8 * t ^ 2 * (1 + (1 / 4 + s ^ 2)) ^ ((3 : ℝ) / 2) by positivity]

theorem target6_hilbert_weighted_shift_and_conductors :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ψ : HilbertBasis ℤ ℂ H) (d : ℤ) (w : ℤ → ℂ) (M : ℝ) (T : H →L[ℂ] H),
      0 ≤ M → (∀ k : ℤ, ‖w k‖ ≤ M) → (∀ k : ℤ, T (ψ k) = w k • ψ (k + d)) →
      ‖T‖ ≤ M ∧ ‖T‖ = ⨆ k : ℤ, ‖w k‖) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ψ : HilbertBasis ℕ ℂ H) (d : ℤ) (w : ℕ → ℂ) (M : ℝ) (T : H →L[ℂ] H),
      0 ≤ M →
      (∀ j : ℕ, (0 : ℤ) ≤ (j : ℤ) + d → ‖w j‖ ≤ M) →
      (∀ j : ℕ, T (ψ j) =
        if (0 : ℤ) ≤ (j : ℤ) + d then w j • ψ ((j : ℤ) + d).toNat else 0) →
      ‖T‖ ≤ M) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      (∑' d : ℤ, if |(d : ℝ)| < 2 * (ℓ : ℝ) then (0 : ℝ) else (1 + |(d : ℝ)|) ^ (-2 : ℤ)) ≤
        2 / (ℓ : ℝ)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A_minus A_ball A_plus : H →L[ℂ] H) (m_minus m_ball m_plus E : ℝ),
      IsSelfAdjoint A_minus → IsSelfAdjoint A_ball → IsSelfAdjoint A_plus →
      (∀ u : H, (⟪A_minus u, u⟫).re ≤ (⟪A_ball u, u⟫).re ∧
        (⟪A_ball u, u⟫).re ≤ (⟪A_plus u, u⟫).re) →
      m_minus ≤ m_ball → m_ball ≤ m_plus →
      ‖A_minus - ((m_minus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ E →
      ‖A_plus - ((m_plus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ E →
      ‖A_ball - ((m_ball : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ ≤ (m_plus - m_minus) + E) ∧
    (∀ (t r₀ r : ℝ), 3 ≤ t → 0 < r₀ → r₀ ≤ 1 / 4 →
      (Real.log t) ^ (-ballExp) ≤ r → r ≤ r₀ →
      let ε : ℝ := (Real.log t) ^ (-ballExp)
      ε + (Real.log t) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ) ≤
        2 * (Real.log t) ^ (-ballExp)) ∧
    (∀ (t r : ℝ), 3 ≤ t → 0 ≤ r →
      t ^ 4 ≤ (1 + r) ^ 2 * (1 + |2 * t + r|) ^ 2 * (1 + |2 * t - r|) ^ 2 ∧
      (1 + r) ^ 2 * (1 + |2 * t + r|) ^ 2 * (1 + |2 * t - r|) ^ 2 ≤
        64 * t ^ 4 * (1 + |1 / 4 + r ^ 2|) ^ 3) ∧
    (∀ (t : ℝ) (ℓ : ℕ), 3 ≤ t → 6 ≤ ℓ →
      t ^ 4 ≤ (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + t) ^ 4 ∧
      (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + t) ^ 4 ≤
        16 * t ^ 4 * (1 + |(ℓ : ℝ) * (1 - (ℓ : ℝ))|) ^ 3) ∧
    (∀ (t r : ℝ), 3 ≤ t →
      t ^ 2 ≤ (1 + |r|) * (1 + |2 * t + r|) * (1 + |2 * t - r|) ∧
      (1 + |r|) * (1 + |2 * t + r|) * (1 + |2 * t - r|) ≤
        8 * t ^ 2 * (1 + |1 / 4 + r ^ 2|) ^ ((3 : ℝ) / 2)) ∧
    (∀ (ℓ : ℕ) (r : ℝ), 6 ≤ ℓ →
      (ℓ : ℝ) ^ 2 ≤ (1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2 ∧
      (1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2 ≤
        4 * (ℓ : ℝ) ^ 2 * (1 + |1 / 4 + r ^ 2|) ^ ((3 : ℝ) / 2)) ∧
    (∀ (ℓ : ℕ) (r : ℝ), 6 ≤ ℓ → 0 ≤ r →
      (ℓ : ℝ) ^ 4 ≤ (1 + r) ^ 2 * ((ℓ : ℝ) + r) ^ 4 ∧
      (1 + r) ^ 2 * ((ℓ : ℝ) + r) ^ 4 ≤
        16 * (ℓ : ℝ) ^ 4 * (1 + |1 / 4 + r ^ 2|) ^ 3) ∧
    (∀ (ℓ h : ℕ), 6 ≤ ℓ → 6 ≤ h →
      (ℓ : ℝ) ^ 4 ≤ (h : ℝ) ^ 2 * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) ^ 2 *
        (1 + |2 * (ℓ : ℝ) - (h : ℝ)|) ^ 2 ∧
      (h : ℝ) ^ 2 * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) ^ 2 *
        (1 + |2 * (ℓ : ℝ) - (h : ℝ)|) ^ 2 ≤
          8 * (ℓ : ℝ) ^ 4 * (1 + |(h : ℝ) * (1 - (h : ℝ))|) ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Bilateral weighted shift
    intro H _ _ _ ψ d w M T hM hw hT
    refine ⟨hilbert_bilateral_shift_norm ψ d w M T hM hw hT, ?_⟩
    have hbdd : BddAbove (Set.range (fun k : ℤ => ‖w k‖)) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hw k⟩
    have hsup_nonneg : 0 ≤ ⨆ k : ℤ, ‖w k‖ :=
      le_trans (norm_nonneg (w 0)) (le_ciSup hbdd 0)
    apply le_antisymm
    · exact hilbert_bilateral_shift_norm ψ d w (⨆ k : ℤ, ‖w k‖) T hsup_nonneg
        (fun k => le_ciSup hbdd k) hT
    · refine ciSup_le fun k => ?_
      have h1 : ‖T (ψ k)‖ ≤ ‖T‖ * ‖ψ k‖ := T.le_opNorm (ψ k)
      rw [hT k, norm_smul, ψ.orthonormal.1 (k + d), ψ.orthonormal.1 k, mul_one, mul_one] at h1
      exact h1
  · -- 2. Unilateral weighted shift
    intro H _ _ _ ψ d w M T hM hw hT
    exact hilbert_unilateral_shift_norm ψ d w M T hM hw hT
  · -- 3. Cross-sign tail bound
    exact cross_sign_tail_bound
  · -- 4. Self-adjoint radial cutoff sandwich
    intro H _ _ _ A_minus A_ball A_plus m_minus m_ball m_plus E hSm hSb hSp hsand hm1 hm2 hEm hEp
    have hE_nonneg : 0 ≤ E := le_trans (norm_nonneg _) hEm
    have hB_nonneg : 0 ≤ (m_plus - m_minus) + E := by linarith
    have hS_ball : IsSelfAdjoint (A_ball - ((m_ball : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) :=
      hSb.sub (selfAdjoint_smul_real m_ball)
    apply selfAdjoint_opNorm_le_of_quadratic _ hS_ball _ hB_nonneg
    intro u
    have hinner_id : ∀ (m : ℝ), (⟪(((m : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re =
        m * ‖u‖ ^ 2 := by
      intro m
      rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hself : (⟪u, u⟫).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
      rw [hself]
    have hminus_q : |(⟪(A_minus - ((m_minus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re| ≤
        E * ‖u‖ ^ 2 := by
      calc
        |(⟪(A_minus - ((m_minus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re|
            ≤ ‖⟪(A_minus - ((m_minus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫‖ :=
              Complex.abs_re_le_norm _
        _ ≤ ‖(A_minus - ((m_minus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u‖ * ‖u‖ :=
              norm_inner_le_norm _ _
        _ ≤ (‖A_minus - ((m_minus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ * ‖u‖) * ‖u‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ u
        _ ≤ (E * ‖u‖) * ‖u‖ := by gcongr
        _ = E * ‖u‖ ^ 2 := by ring
    have hplus_q : |(⟪(A_plus - ((m_plus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re| ≤
        E * ‖u‖ ^ 2 := by
      calc
        |(⟪(A_plus - ((m_plus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re|
            ≤ ‖⟪(A_plus - ((m_plus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫‖ :=
              Complex.abs_re_le_norm _
        _ ≤ ‖(A_plus - ((m_plus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u‖ * ‖u‖ :=
              norm_inner_le_norm _ _
        _ ≤ (‖A_plus - ((m_plus : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H‖ * ‖u‖) * ‖u‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ u
        _ ≤ (E * ‖u‖) * ‖u‖ := by gcongr
        _ = E * ‖u‖ ^ 2 := by ring
    have hsub_re : ∀ (A : H →L[ℂ] H) (m : ℝ),
        (⟪(A - ((m : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) u, u⟫).re =
          (⟪A u, u⟫).re - m * ‖u‖ ^ 2 := by
      intro A m
      rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_left, Complex.sub_re, hinner_id m]
    rw [hsub_re A_ball m_ball]
    rw [hsub_re A_minus m_minus, abs_le] at hminus_q
    rw [hsub_re A_plus m_plus, abs_le] at hplus_q
    have ⟨hs1, hs2⟩ := hsand u
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖u‖]
  · -- 5. Shrinking-ball exponent balance
    intro t r₀ r ht hr₀_pos hr₀_le hr_lo hr_hi
    dsimp only
    have hlog_ge : 1 ≤ Real.log t := by
      have he : Real.exp 1 ≤ t := by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        linarith
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) he
    have hlog_pos : 0 < Real.log t := by linarith
    set ε : ℝ := (Real.log t) ^ (-ballExp)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hlog_pos _
    have hr_pos : 0 < r := lt_of_lt_of_le hε_pos hr_lo
    have hr35 : r ^ (-35 : ℤ) ≤ ε ^ (-35 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (35 : ℤ) = ((35 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hε_pos 35) (pow_le_pow_left₀ hε_pos.le hr_lo 35)
    have hpow_comb : (Real.log t) ^ (-queExp) * ε ^ (-32 : ℤ) * ε ^ (-35 : ℤ) = ε := by
      have hε32 : ε ^ (-32 : ℤ) = (Real.log t) ^ (32 * ballExp) := by
        dsimp [ε]
        rw [← Real.rpow_intCast, ← Real.rpow_mul hlog_pos.le]
        congr 1; push_cast; ring
      have hε35 : ε ^ (-35 : ℤ) = (Real.log t) ^ (35 * ballExp) := by
        dsimp [ε]
        rw [← Real.rpow_intCast, ← Real.rpow_mul hlog_pos.le]
        congr 1; push_cast; ring
      rw [hε32, hε35, ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
      dsimp [ε]
      congr 1
      unfold ballExp queExp
      ring
    have hsecond : (Real.log t) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ) ≤ ε := by
      calc
        (Real.log t) ^ (-queExp) * ε ^ (-32 : ℤ) * r ^ (-35 : ℤ)
            ≤ (Real.log t) ^ (-queExp) * ε ^ (-32 : ℤ) * ε ^ (-35 : ℤ) := by
              have hnonneg : 0 ≤ (Real.log t) ^ (-queExp) * ε ^ (-32 : ℤ) := by positivity
              exact mul_le_mul_of_nonneg_left hr35 hnonneg
        _ = ε := hpow_comb
    linarith
  · -- 6. Maass–Maass conductor
    intro t r ht hr
    have h1 : t ^ 2 ≤ (1 + r) * (1 + |2 * t + r|) * (1 + |2 * t - r|) := by
      have hpos : |2 * t + r| = 2 * t + r := abs_of_nonneg (by linarith)
      rw [hpos]
      rcases le_or_gt r t with hrt | hrt
      · rw [abs_of_nonneg (by linarith)]
        have ha : (1 : ℝ) ≤ 1 + r := by linarith
        have hb : 2 * t ≤ 1 + (2 * t + r) := by linarith
        have hc : t ≤ 1 + (2 * t - r) := by linarith
        nlinarith [mul_le_mul hb hc (by linarith) (by linarith)]
      · have habs : (1 : ℝ) ≤ 1 + |2 * t - r| := by linarith [abs_nonneg (2 * t - r)]
        have ha : t ≤ 1 + r := by linarith
        have hb : 2 * t ≤ 1 + (2 * t + r) := by linarith
        have h12 : 2 * t ^ 2 ≤ (1 + r) * (1 + (2 * t + r)) := by nlinarith
        nlinarith
    have h2 := maass_eisenstein_conductor_upper t r ht hr
    refine ⟨?_, ?_⟩
    · have := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show ((1 + r) * (1 + |2 * t + r|) * (1 + |2 * t - r|)) ^ 2 =
        (1 + r) ^ 2 * (1 + |2 * t + r|) ^ 2 * (1 + |2 * t - r|) ^ 2 by ring,
        show (t ^ 2) ^ 2 = t ^ 4 by ring]
    · have hmu_pos : 0 < 1 + |1 / 4 + r ^ 2| := by positivity
      have := pow_le_pow_left₀ (by positivity) h2 2
      have hrpow : ((1 + |1 / 4 + r ^ 2|) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + |1 / 4 + r ^ 2|) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmu_pos.le]
        norm_num
      calc
        (1 + r) ^ 2 * (1 + |2 * t + r|) ^ 2 * (1 + |2 * t - r|) ^ 2
            = ((1 + r) * (1 + |2 * t + r|) * (1 + |2 * t - r|)) ^ 2 := by ring
        _ ≤ (8 * t ^ 2 * (1 + |1 / 4 + r ^ 2|) ^ ((3 : ℝ) / 2)) ^ 2 := this
        _ = 64 * t ^ 4 * ((1 + |1 / 4 + r ^ 2|) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        _ = 64 * t ^ 4 * (1 + |1 / 4 + r ^ 2|) ^ 3 := by rw [hrpow]
  · -- 7. Maass–Holo conductor
    intro t ℓ ht hℓ
    have hℓR : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hmu : |(ℓ : ℝ) * (1 - (ℓ : ℝ))| = (ℓ : ℝ) ^ 2 - (ℓ : ℝ) := by
      rw [abs_of_nonpos (by nlinarith)]; ring
    refine ⟨?_, ?_⟩
    · have : (1 : ℝ) * t ^ 4 ≤ (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + t) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
        have h2 : t ^ 4 ≤ ((ℓ : ℝ) + t) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        nlinarith [pow_nonneg (show 0 ≤ t by linarith) 4]
      linarith
    · rw [hmu]
      have hℓt : (ℓ : ℝ) + t ≤ (ℓ : ℝ) * t := by nlinarith
      have hℓsq : (ℓ : ℝ) ^ 2 ≤ 2 * (1 + ((ℓ : ℝ) ^ 2 - (ℓ : ℝ))) := by nlinarith
      calc
        (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) + t) ^ 4
            ≤ (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) * t) ^ 4 := by gcongr
        _ = t ^ 4 * ((ℓ : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ t ^ 4 * (2 * (1 + ((ℓ : ℝ) ^ 2 - (ℓ : ℝ)))) ^ 3 := by gcongr
        _ = 8 * t ^ 4 * (1 + ((ℓ : ℝ) ^ 2 - (ℓ : ℝ))) ^ 3 := by ring
        _ ≤ 16 * t ^ 4 * (1 + ((ℓ : ℝ) ^ 2 - (ℓ : ℝ))) ^ 3 := by
            have : 0 ≤ t ^ 4 * (1 + ((ℓ : ℝ) ^ 2 - (ℓ : ℝ))) ^ 3 := by
              have : 0 ≤ 1 + ((ℓ : ℝ) ^ 2 - (ℓ : ℝ)) := by nlinarith
              positivity
            linarith
  · -- 8. Maass–Eisenstein conductor
    intro t r ht
    have h1 : t ^ 2 ≤ (1 + |r|) * (1 + |2 * t + r|) * (1 + |2 * t - r|) := by
      -- Symmetric in `r ↦ -r`, so reduce to `s = |r| ≥ 0`
      set s : ℝ := |r|
      have hs : 0 ≤ s := abs_nonneg r
      have hprod : (1 + |2 * t + r|) * (1 + |2 * t - r|) = (1 + |2 * t + s|) * (1 + |2 * t - s|) := by
        rcases le_or_gt 0 r with hr | hr
        · simp [s, abs_of_nonneg hr]
        · have : s = -r := abs_of_neg hr
          rw [this]
          have hsub : 2 * t + -r = 2 * t - r := by ring
          have hadd : 2 * t - -r = 2 * t + r := by ring
          rw [hsub, hadd, mul_comm]
      rw [mul_assoc, hprod, ← mul_assoc]
      have hpos : |2 * t + s| = 2 * t + s := abs_of_nonneg (by linarith)
      rw [hpos]
      rcases le_or_gt s t with hst | hst
      · rw [abs_of_nonneg (by linarith)]
        have ha : (1 : ℝ) ≤ 1 + s := by linarith
        have hb : 2 * t ≤ 1 + (2 * t + s) := by linarith
        have hc : t ≤ 1 + (2 * t - s) := by linarith
        nlinarith [mul_le_mul hb hc (by linarith) (by linarith)]
      · have habs : (1 : ℝ) ≤ 1 + |2 * t - s| := by linarith [abs_nonneg (2 * t - s)]
        have h12 : 2 * t ^ 2 ≤ (1 + s) * (1 + (2 * t + s)) := by nlinarith
        nlinarith
    refine ⟨h1, ?_⟩
    set s : ℝ := |r|
    have hs : 0 ≤ s := abs_nonneg r
    have hprod : (1 + |2 * t + r|) * (1 + |2 * t - r|) = (1 + |2 * t + s|) * (1 + |2 * t - s|) := by
      rcases le_or_gt 0 r with hr | hr
      · simp [s, abs_of_nonneg hr]
      · have : s = -r := abs_of_neg hr
        rw [this]
        have hsub : 2 * t + -r = 2 * t - r := by ring
        have hadd : 2 * t - -r = 2 * t + r := by ring
        rw [hsub, hadd, mul_comm]
    have hsq_eq : s ^ 2 = r ^ 2 := sq_abs r
    calc
      (1 + |r|) * (1 + |2 * t + r|) * (1 + |2 * t - r|)
          = (1 + s) * ((1 + |2 * t + r|) * (1 + |2 * t - r|)) := by ring
      _ = (1 + s) * (1 + |2 * t + s|) * (1 + |2 * t - s|) := by rw [hprod]; ring
      _ ≤ 8 * t ^ 2 * (1 + |1 / 4 + s ^ 2|) ^ ((3 : ℝ) / 2) :=
          maass_eisenstein_conductor_upper t s ht hs
      _ = 8 * t ^ 2 * (1 + |1 / 4 + r ^ 2|) ^ ((3 : ℝ) / 2) := by rw [hsq_eq]
  · -- 9. Holo–Eisenstein conductor
    intro ℓ r hℓ
    have hℓR : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ 1 + |r| := by linarith [abs_nonneg r]
      have h2 : (ℓ : ℝ) ^ 2 ≤ ((ℓ : ℝ) + |r|) ^ 2 := by nlinarith [abs_nonneg r]
      nlinarith [sq_nonneg (ℓ : ℝ)]
    · have hmu_pos : 0 < 1 + |1 / 4 + r ^ 2| := by positivity
      have hmu_eq : |1 / 4 + r ^ 2| = 1 / 4 + r ^ 2 := abs_of_nonneg (by positivity)
      rw [hmu_eq]
      have hsq : ((1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2) ^ 2 ≤
          (4 * (ℓ : ℝ) ^ 2) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by
        have h1 : (ℓ : ℝ) + |r| ≤ (ℓ : ℝ) * (1 + |r|) := by nlinarith [abs_nonneg r]
        have h2 : (1 + |r|) ^ 2 ≤ 2 * (1 + (1 / 4 + r ^ 2)) := by
          have : |r| ^ 2 = r ^ 2 := sq_abs r
          nlinarith [sq_nonneg (|r| - 1)]
        calc
          ((1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2) ^ 2
              ≤ ((1 + |r|) * ((ℓ : ℝ) * (1 + |r|)) ^ 2) ^ 2 := by gcongr
          _ = (ℓ : ℝ) ^ 4 * ((1 + |r|) ^ 2) ^ 3 := by ring
          _ ≤ (ℓ : ℝ) ^ 4 * (2 * (1 + (1 / 4 + r ^ 2))) ^ 3 := by gcongr
          _ = 8 * (ℓ : ℝ) ^ 4 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by ring
          _ ≤ (4 * (ℓ : ℝ) ^ 2) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by
              have : 0 ≤ (ℓ : ℝ) ^ 4 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by positivity
              nlinarith
      have hsqrt : (1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2 ≤
          4 * (ℓ : ℝ) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ ((3 : ℝ) / 2) := by
        have hrpow : ((1 + (1 / 4 + r ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + (1 / 4 + r ^ 2)) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hsq' : ((1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2) ^ 2 ≤
            (4 * (ℓ : ℝ) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2 := by
          calc
            ((1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2) ^ 2
                ≤ (4 * (ℓ : ℝ) ^ 2) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ 3 := hsq
            _ = (4 * (ℓ : ℝ) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ ((3 : ℝ) / 2)) ^ 2 := by
                symm; rw [mul_pow, hrpow]
        nlinarith [show 0 ≤ (1 + |r|) * ((ℓ : ℝ) + |r|) ^ 2 by positivity,
          show 0 ≤ 4 * (ℓ : ℝ) ^ 2 * (1 + (1 / 4 + r ^ 2)) ^ ((3 : ℝ) / 2) by positivity]
      exact hsqrt
  · -- 10. Holo–Maass conductor
    intro ℓ r hℓ hr
    have hℓR : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hmu_eq : |1 / 4 + r ^ 2| = 1 / 4 + r ^ 2 := abs_of_nonneg (by positivity)
    refine ⟨?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ (1 + r) ^ 2 := by nlinarith
      have h2 : (ℓ : ℝ) ^ 4 ≤ ((ℓ : ℝ) + r) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      nlinarith [pow_nonneg (show 0 ≤ (ℓ : ℝ) by linarith) 4]
    · rw [hmu_eq]
      have h1 : (ℓ : ℝ) + r ≤ (ℓ : ℝ) * (1 + r) := by nlinarith
      have h2 : (1 + r) ^ 2 ≤ 2 * (1 + (1 / 4 + r ^ 2)) := by nlinarith [sq_nonneg (r - 1)]
      calc
        (1 + r) ^ 2 * ((ℓ : ℝ) + r) ^ 4
            ≤ (1 + r) ^ 2 * ((ℓ : ℝ) * (1 + r)) ^ 4 := by gcongr
        _ = (ℓ : ℝ) ^ 4 * ((1 + r) ^ 2) ^ 3 := by ring
        _ ≤ (ℓ : ℝ) ^ 4 * (2 * (1 + (1 / 4 + r ^ 2))) ^ 3 := by gcongr
        _ = 8 * (ℓ : ℝ) ^ 4 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by ring
        _ ≤ 16 * (ℓ : ℝ) ^ 4 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by
            have : 0 ≤ (ℓ : ℝ) ^ 4 * (1 + (1 / 4 + r ^ 2)) ^ 3 := by positivity
            linarith
  · -- 11. Holo–Holo conductor
    intro ℓ h hℓ hh
    have hℓR : (6 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hhR : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hmu : |(h : ℝ) * (1 - (h : ℝ))| = (h : ℝ) ^ 2 - (h : ℝ) := by
      rw [abs_of_nonpos (by nlinarith)]; ring
    refine ⟨?_, ?_⟩
    · have hprod : (ℓ : ℝ) ^ 2 ≤ (h : ℝ) * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) *
          (1 + |2 * (ℓ : ℝ) - (h : ℝ)|) := by
        rcases le_or_gt (ℓ : ℝ) (h : ℝ) with hlh | hlh
        · have habs : (1 : ℝ) ≤ 1 + |2 * (ℓ : ℝ) - (h : ℝ)| := by linarith [abs_nonneg (2 * (ℓ : ℝ) - (h : ℝ))]
          have h12 : (ℓ : ℝ) ^ 2 ≤ (h : ℝ) * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) := by nlinarith
          nlinarith
        · have habs : |2 * (ℓ : ℝ) - (h : ℝ)| = 2 * (ℓ : ℝ) - (h : ℝ) :=
            abs_of_nonneg (by linarith)
          rw [habs]
          have h1 : (ℓ : ℝ) ≤ 1 + (2 * (ℓ : ℝ) - (h : ℝ)) := by linarith
          have h2 : (ℓ : ℝ) ≤ 1 + 2 * (ℓ : ℝ) + (h : ℝ) := by linarith
          have h12 : (ℓ : ℝ) ^ 2 ≤ (1 + 2 * (ℓ : ℝ) + (h : ℝ)) * (1 + (2 * (ℓ : ℝ) - (h : ℝ))) := by
            nlinarith
          have : (h : ℝ) * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) * (1 + (2 * (ℓ : ℝ) - (h : ℝ))) =
              (h : ℝ) * ((1 + 2 * (ℓ : ℝ) + (h : ℝ)) * (1 + (2 * (ℓ : ℝ) - (h : ℝ)))) := by ring
          rw [this]
          nlinarith
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      linarith [show ((ℓ : ℝ) ^ 2) ^ 2 = (ℓ : ℝ) ^ 4 by ring,
        show ((h : ℝ) * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) * (1 + |2 * (ℓ : ℝ) - (h : ℝ)|)) ^ 2 =
          (h : ℝ) ^ 2 * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) ^ 2 * (1 + |2 * (ℓ : ℝ) - (h : ℝ)|) ^ 2 by ring]
    · rw [hmu]
      have h1 : 1 + 2 * (ℓ : ℝ) + (h : ℝ) ≤ (ℓ : ℝ) * (h : ℝ) := by nlinarith
      have h2 : 1 + |2 * (ℓ : ℝ) - (h : ℝ)| ≤ (ℓ : ℝ) * (h : ℝ) := by
        have habs : |2 * (ℓ : ℝ) - (h : ℝ)| ≤ 2 * (ℓ : ℝ) + (h : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        linarith
      have h3 : (h : ℝ) ^ 2 ≤ 2 * (1 + ((h : ℝ) ^ 2 - (h : ℝ))) := by nlinarith
      calc
        (h : ℝ) ^ 2 * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) ^ 2 * (1 + |2 * (ℓ : ℝ) - (h : ℝ)|) ^ 2
            ≤ (h : ℝ) ^ 2 * ((ℓ : ℝ) * (h : ℝ)) ^ 2 * ((ℓ : ℝ) * (h : ℝ)) ^ 2 := by
              have h1sq : (1 + 2 * (ℓ : ℝ) + (h : ℝ)) ^ 2 ≤ ((ℓ : ℝ) * (h : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
              have h2sq : (1 + |2 * (ℓ : ℝ) - (h : ℝ)|) ^ 2 ≤ ((ℓ : ℝ) * (h : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h2 2
              have hstep1 : (h : ℝ) ^ 2 * (1 + 2 * (ℓ : ℝ) + (h : ℝ)) ^ 2 ≤
                  (h : ℝ) ^ 2 * ((ℓ : ℝ) * (h : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left h1sq (sq_nonneg _)
              exact mul_le_mul hstep1 h2sq (sq_nonneg _) (by positivity)
        _ = (ℓ : ℝ) ^ 4 * ((h : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ (ℓ : ℝ) ^ 4 * (2 * (1 + ((h : ℝ) ^ 2 - (h : ℝ)))) ^ 3 := by gcongr
        _ = 8 * (ℓ : ℝ) ^ 4 * (1 + ((h : ℝ) ^ 2 - (h : ℝ))) ^ 3 := by ring

end EffectiveQUE
