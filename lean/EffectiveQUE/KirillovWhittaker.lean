-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.Core
import EffectiveQUE.KirillovBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kirillov–Whittaker profile estimates

The phase calculation and both differential identities are exact. All
derivative orders are controlled by the two adjacent weights. The final
band estimate uses integration by parts on the two intervals outside the
stationary region, together with Plancherel for the complementary piece.
-/

namespace EffectiveQUE

open MeasureTheory

/-- Profile and Fourier norms, ladder identities, phase, derivative estimates,
stationary and oscillatory pieces, and uniform low-frequency L² control. -/
public theorem target3_kirillov_whittaker_strip_bounds :
    (∀ (t : ℝ) (k : ℤ),
      (∫ x : ℝ, ‖kirillovG t k x‖ ^ 2 = Real.pi) ∧
      ‖FourierTransform.fourier (kirillovGL2 t k)‖ ^ 2 = Real.pi) ∧
    (∀ (t : ℝ) (k : ℤ) (x : ℝ),
      HasDerivAt (fun y : ℝ => ((y : ℂ) - Complex.I) * kirillovG t k y)
        ((((k : ℂ) + 1 - (1 / 2 + (t : ℂ) * Complex.I)) * kirillovG t k x) -
          (((k : ℂ) + (1 / 2 + (t : ℂ) * Complex.I)) * kirillovG t (k + 1) x)) x ∧
      HasDerivAt (fun y : ℝ => ((y : ℂ) + Complex.I) * kirillovG t k y)
        ((((k : ℂ) - (1 / 2 + (t : ℂ) * Complex.I)) * kirillovG t (k - 1) x) +
          ((1 - (1 / 2 + (t : ℂ) * Complex.I) - (k : ℂ)) * kirillovG t k x)) x) ∧
    (∀ (t : ℝ) (k : ℤ) (v x : ℝ),
      kirillovG t k x * Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (x : ℂ)) =
        (-1 : ℂ) ^ k * ((1 / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (kirillovPhase t k v x : ℂ)) ∧
      HasDerivAt (kirillovPhase t k v) (2 * ((k : ℝ) - t * x) / (1 + x ^ 2) - 2 * Real.pi * v) x ∧
      HasDerivAt (fun y => 2 * ((k : ℝ) - t * y) / (1 + y ^ 2) - 2 * Real.pi * v)
        (2 * (t * x ^ 2 - 2 * (k : ℝ) * x - t) / (1 + x ^ 2) ^ 2) x) ∧
    (∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (t : ℝ) (k : ℤ), 3 ≤ t →
        (∀ x : ℝ, ‖iteratedDeriv j (kirillovG t k) x‖ ≤
          C * (1 + t + |(k : ℝ)|) ^ j / Real.sqrt (1 + x ^ 2)) ∧
        ∫ x : ℝ, ‖iteratedDeriv j (kirillovG t k) x‖ ^ 2 ≤
          C ^ 2 * Real.pi * (1 + t + |(k : ℝ)|) ^ (2 * j)) ∧
    (∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V → V ≤ t + |(k : ℝ)| →
      let T : ℝ := t + |(k : ℝ)|
      let Vstar : ℝ := max 1 V
      let M : ℝ := (T / Vstar) ^ ((1 : ℝ) / 6)
      10 ≤ M →
        (∫ x in {x : ℝ | M < |x|}, (1 + x ^ 2)⁻¹ ≤ 2 / M) ∧
        volume {x : ℝ | x ∈ Set.Icc (-M) M ∧ |(k : ℝ) - t * x| < T / M ^ 2} ≤
          ENNReal.ofReal (4 / M) ∧
        ∀ v : ℝ, |v| ≤ Vstar →
          ‖∫ x in {x : ℝ | x ∈ Set.Icc (-M) M ∧ T / M ^ 2 ≤ |(k : ℝ) - t * x|},
            kirillovG t k x * Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (x : ℂ))‖ ≤
              60 * M ^ 4 / T) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V → V ≤ t + |(k : ℝ)| →
        ∫ v in Set.Icc (-V) V,
          ‖(FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v‖ ^ 2 ≤
            C * (max 1 V / (t + |(k : ℝ)|)) ^ ((1 : ℝ) / 6)) := by
  refine ⟨Kirillov.plancherel, Kirillov.ladder, ?_, Kirillov.high, ?_, Kirillov.low⟩
  · exact fun t k v x => ⟨Kirillov.phase_formula t k v x, Kirillov.phase_deriv t k v x,
      Kirillov.phase_second t k v x⟩
  · intro t k V ht hv _ T W M hM
    have tp : 0 < t := by linarith
    have hT : 0 < T := by unfold T; positivity
    have wp : 0 < W := by unfold W; positivity
    exact ⟨Kirillov.tail_length (by linarith), Kirillov.stationary tp hM,
      Kirillov.osc_strip tp hM wp (Kirillov.scale hT wp)⟩

end EffectiveQUE
