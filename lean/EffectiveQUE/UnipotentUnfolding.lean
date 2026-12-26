-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target 2 — Unipotent-Frame Haar Divergence Unfolding and Weyl Conjugation (Section 4)

Proves Proposition 4.1 Steps 1–2: marginal splitting into a compactly supported coordinate
divergence on `ℝ × ℝ_{>0} × (ℝ/πℤ)`, `sl_2(ℝ)` Chevalley and Weyl matrix identities, commutator
collapse `L_H = L_F L_E - L_E L_F`, and vanishing horizontal integrals.
-/

@[expose] public section

namespace EffectiveQUE

open MeasureTheory

private lemma continuous_marginalM1
    (q : ℝ → ℝ → ℝ → ℝ) (R : ℝ)
    (hq : Continuous (fun p : ℝ × ℝ × ℝ => q p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ => marginalM1 q R p.1 p.2) := by
  unfold marginalM1
  have hq' : Continuous (fun p : (ℝ × ℝ) × ℝ => q p.2 p.1.1 p.1.2) :=
    hq.comp (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hq' (-R) R

private lemma continuous_marginalM2
    (q : ℝ → ℝ → ℝ → ℝ) (R c₁ c₂ : ℝ)
    (hq : Continuous (fun p : ℝ × ℝ × ℝ => q p.1 p.2.1 p.2.2)) :
    Continuous (fun θ : ℝ => marginalM2 q R c₁ c₂ θ) := by
  unfold marginalM2
  have hm1 : Continuous (fun p : ℝ × ℝ => marginalM1 q R p.2 p.1) :=
    (continuous_marginalM1 q R hq).comp (continuous_snd.prodMk continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hm1 c₁ c₂

private lemma intervalIntegral_eq_zero_of_forall {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hf, intervalIntegral.integral_zero]

theorem target2_unipotent_divergence_unfolding :
    (∀ (q : ℝ → ℝ → ℝ → ℝ) (η₁ η₂ : ℝ → ℝ) (R c₁ c₂ : ℝ),
      0 < R → 0 < c₁ → c₁ < c₂ →
      Continuous (fun p : ℝ × ℝ × ℝ => q p.1 p.2.1 p.2.2) →
      Continuous η₁ → Continuous η₂ →
      (∀ x y θ, (x ≤ -R ∨ R ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) → q x y θ = 0) →
      (∀ x, (x ≤ -R ∨ R ≤ x) → η₁ x = 0) →
      (∀ y, (y ≤ c₁ ∨ c₂ ≤ y) → η₂ y = 0) →
      (∀ x y θ, q x y (θ + Real.pi) = q x y θ) →
      (∫ u in (-R)..R, η₁ u = 1) →
      (∫ v in c₁..c₂, η₂ v = 1) →
      (∫ ϑ in (0 : ℝ)..Real.pi, marginalM2 q R c₁ c₂ ϑ = 0) →
      (∀ x y θ,
        deriv (fun x' => marginalA1 q η₁ R x' y θ) x +
        deriv (fun y' => marginalA2 q η₁ η₂ R c₁ c₂ x y' θ) y +
        deriv (fun θ' => marginalA3 q η₁ η₂ R c₁ c₂ x y θ') θ = q x y θ) ∧
      (∀ x y θ, (x ≤ -R ∨ R ≤ x ∨ y ≤ c₁ ∨ c₂ ≤ y) →
        marginalA1 q η₁ R x y θ = 0 ∧
        marginalA2 q η₁ η₂ R c₁ c₂ x y θ = 0 ∧
        marginalA3 q η₁ η₂ R c₁ c₂ x y θ = 0) ∧
      (∀ x y θ, marginalA3 q η₁ η₂ R c₁ c₂ x y (θ + Real.pi) =
        marginalA3 q η₁ η₂ R c₁ c₂ x y θ)) ∧
    (chevalleyE * chevalleyFMinus - chevalleyFMinus * chevalleyE = chevalleyH ∧
      weylW * weylW = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      weylW * chevalleyFMinus * (-weylW) = -chevalleyE ∧
      ∀ s x : ℝ, unipotentN s * unipotentN x = unipotentN (x + s)) ∧
    (∀ {V : Type} [AddCommGroup V] [Module ℝ V] (L_E L_F L_H : V →ₗ[ℝ] V) (u₁ u₂ u₃ : V),
      L_H = L_F.comp L_E - L_E.comp L_F →
      L_E u₁ + L_F u₂ + L_H u₃ = L_E (u₁ - L_F u₃) + L_F (u₂ + L_E u₃)) ∧
    (∀ (Φ Φ' : ℝ → ℝ) (R : ℝ),
      (∀ x ∈ Set.uIcc (-R) R, HasDerivAt Φ (Φ' x) x) →
      ContinuousOn Φ' (Set.uIcc (-R) R) →
      Φ (-R) = 0 → Φ R = 0 →
      ∫ x in (-R)..R, Φ' x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q η₁ η₂ R c₁ c₂ hR hc₁ hc₁₂ hq hη₁ hη₂ hq_supp hη₁_supp hη₂_supp
      hq_per hη₁_int hη₂_int hm₂_int
    have hm1_cont : ∀ θ, Continuous (fun v => marginalM1 q R v θ) := fun θ =>
      (continuous_marginalM1 q R hq).comp (continuous_id.prodMk continuous_const)
    have hm2_cont : Continuous (fun θ => marginalM2 q R c₁ c₂ θ) :=
      continuous_marginalM2 q R c₁ c₂ hq
    have hm1_zero_y : ∀ y θ, (y ≤ c₁ ∨ c₂ ≤ y) → marginalM1 q R y θ = 0 := by
      intro y θ hy
      unfold marginalM1
      have h0 : ∀ u, q u y θ = 0 := fun u => hq_supp u y θ (Or.inr (Or.inr hy))
      simp [h0]
    have hm1_per : ∀ y θ, marginalM1 q R y (θ + Real.pi) = marginalM1 q R y θ := by
      intro y θ
      unfold marginalM1
      simp [hq_per]
    have hm2_per : Function.Periodic (fun θ => marginalM2 q R c₁ c₂ θ) Real.pi := by
      intro θ
      unfold marginalM2
      simp [hm1_per]
    refine ⟨?_, ?_, ?_⟩
    · intro x y θ
      have hq_u : Continuous (fun u => q u y θ) :=
        hq.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
      have hf1 : Continuous (fun u => q u y θ - η₁ u * marginalM1 q R y θ) :=
        hq_u.sub (hη₁.mul continuous_const)
      have hd1 : HasDerivAt (fun x' => marginalA1 q η₁ R x' y θ)
          (q x y θ - η₁ x * marginalM1 q R y θ) x := by
        unfold marginalA1
        exact intervalIntegral.integral_hasDerivAt_right
          (hf1.intervalIntegrable (-R) x)
          (hf1.stronglyMeasurableAtFilter volume (nhds x))
          hf1.continuousAt
      have hf2 : Continuous (fun v => marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ) :=
        (hm1_cont θ).sub (hη₂.mul continuous_const)
      have hd2 : HasDerivAt (fun y' => marginalA2 q η₁ η₂ R c₁ c₂ x y' θ)
          (η₁ x * (marginalM1 q R y θ - η₂ y * marginalM2 q R c₁ c₂ θ)) y := by
        unfold marginalA2
        exact (intervalIntegral.integral_hasDerivAt_right
          (hf2.intervalIntegrable c₁ y)
          (hf2.stronglyMeasurableAtFilter volume (nhds y))
          hf2.continuousAt).const_mul (η₁ x)
      have hd3 : HasDerivAt (fun θ' => marginalA3 q η₁ η₂ R c₁ c₂ x y θ')
          (η₁ x * η₂ y * marginalM2 q R c₁ c₂ θ) θ := by
        unfold marginalA3 marginalM2Prim
        exact (intervalIntegral.integral_hasDerivAt_right
          (hm2_cont.intervalIntegrable 0 θ)
          (hm2_cont.stronglyMeasurableAtFilter volume (nhds θ))
          hm2_cont.continuousAt).const_mul (η₁ x * η₂ y)
      rw [hd1.deriv, hd2.deriv, hd3.deriv]
      ring
    · intro x y θ hsupp
      have hA1 : marginalA1 q η₁ R x y θ = 0 := by
        unfold marginalA1
        rcases hsupp with hxL | hxR | hy
        · apply intervalIntegral_eq_zero_of_forall
          intro u hu
          have hu' : u ≤ -R := by
            rw [Set.uIcc_of_ge hxL] at hu
            exact hu.2
          rw [hq_supp u y θ (Or.inl hu'), hη₁_supp u (Or.inl hu'), zero_mul, sub_zero]
        · have hq_u : Continuous (fun u => q u y θ) :=
            hq.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
          have hf1 : Continuous (fun u => q u y θ - η₁ u * marginalM1 q R y θ) :=
            hq_u.sub (hη₁.mul continuous_const)
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf1.intervalIntegrable (-R) R) (hf1.intervalIntegrable R x)]
          have hfirst : ∫ u in (-R)..R, (q u y θ - η₁ u * marginalM1 q R y θ) = 0 := by
            rw [intervalIntegral.integral_sub
              (f := fun u => q u y θ) (g := fun u => η₁ u * marginalM1 q R y θ)
              (hq_u.intervalIntegrable (-R) R)
              ((hη₁.mul continuous_const).intervalIntegrable (-R) R)]
            rw [intervalIntegral.integral_mul_const, hη₁_int, one_mul]
            exact sub_self _
          have hsecond : ∫ u in R..x, (q u y θ - η₁ u * marginalM1 q R y θ) = 0 := by
            apply intervalIntegral_eq_zero_of_forall
            intro u hu
            have hu' : R ≤ u := by
              rw [Set.uIcc_of_le hxR] at hu
              exact hu.1
            rw [hq_supp u y θ (Or.inr (Or.inl hu')), hη₁_supp u (Or.inr hu'), zero_mul, sub_zero]
          rw [hfirst, hsecond, add_zero]
        · apply intervalIntegral_eq_zero_of_forall
          intro u _
          rw [hq_supp u y θ (Or.inr (Or.inr hy)), hm1_zero_y y θ hy, mul_zero, sub_zero]
      have hA2 : marginalA2 q η₁ η₂ R c₁ c₂ x y θ = 0 := by
        unfold marginalA2
        rcases hsupp with hxL | hxR | hyL | hyR
        · rw [hη₁_supp x (Or.inl hxL), zero_mul]
        · rw [hη₁_supp x (Or.inr hxR), zero_mul]
        · suffices h0 : ∫ v in c₁..y, (marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ) = 0 by
            rw [h0, mul_zero]
          apply intervalIntegral_eq_zero_of_forall
          intro v hv
          have hv' : v ≤ c₁ := by
            rw [Set.uIcc_of_ge hyL] at hv
            exact hv.2
          rw [hm1_zero_y v θ (Or.inl hv'), hη₂_supp v (Or.inl hv'), zero_mul, sub_zero]
        · suffices h0 : ∫ v in c₁..y, (marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ) = 0 by
            rw [h0, mul_zero]
          have hf2 : Continuous (fun v => marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ) :=
            (hm1_cont θ).sub (hη₂.mul continuous_const)
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hf2.intervalIntegrable c₁ c₂) (hf2.intervalIntegrable c₂ y)]
          have hfirst : ∫ v in c₁..c₂, (marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ) = 0 := by
            rw [intervalIntegral.integral_sub
              (f := fun v => marginalM1 q R v θ) (g := fun v => η₂ v * marginalM2 q R c₁ c₂ θ)
              ((hm1_cont θ).intervalIntegrable c₁ c₂)
              ((hη₂.mul continuous_const).intervalIntegrable c₁ c₂)]
            rw [intervalIntegral.integral_mul_const, hη₂_int, one_mul]
            exact sub_self _
          have hsecond : ∫ v in c₂..y, (marginalM1 q R v θ - η₂ v * marginalM2 q R c₁ c₂ θ) = 0 := by
            apply intervalIntegral_eq_zero_of_forall
            intro v hv
            have hv' : c₂ ≤ v := by
              rw [Set.uIcc_of_le hyR] at hv
              exact hv.1
            rw [hm1_zero_y v θ (Or.inr hv'), hη₂_supp v (Or.inr hv'), zero_mul, sub_zero]
          rw [hfirst, hsecond, add_zero]
      have hA3 : marginalA3 q η₁ η₂ R c₁ c₂ x y θ = 0 := by
        unfold marginalA3
        rcases hsupp with hxL | hxR | hyL | hyR
        · rw [hη₁_supp x (Or.inl hxL), zero_mul, zero_mul]
        · rw [hη₁_supp x (Or.inr hxR), zero_mul, zero_mul]
        · rw [hη₂_supp y (Or.inl hyL), mul_zero, zero_mul]
        · rw [hη₂_supp y (Or.inr hyR), mul_zero, zero_mul]
      exact ⟨hA1, hA2, hA3⟩
    · intro x y θ
      unfold marginalA3 marginalM2Prim
      congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hm2_cont.intervalIntegrable 0 θ) (hm2_cont.intervalIntegrable θ (θ + Real.pi))]
      have hper_int : ∫ ϑ in θ..(θ + Real.pi), marginalM2 q R c₁ c₂ ϑ =
          ∫ ϑ in (0 : ℝ)..Real.pi, marginalM2 q R c₁ c₂ ϑ := by
        simpa [zero_add] using hm2_per.intervalIntegral_add_eq θ 0
      rw [hper_int, hm₂_int, add_zero]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [chevalleyE, chevalleyFMinus, chevalleyH]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [weylW]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [weylW, chevalleyFMinus, chevalleyE]
    · intro s x; ext i j; fin_cases i <;> fin_cases j <;>
        simp [unipotentN, add_comm]
  · intro V _ _ L_E L_F L_H u₁ u₂ u₃ hLH
    subst hLH
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, map_add]
    abel
  · intro Φ Φ' R hderiv hcont hL hR
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable), hR, hL,
      sub_self]

end EffectiveQUE
