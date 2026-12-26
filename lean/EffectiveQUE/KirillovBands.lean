-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.KirillovOscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Low-frequency bands for the L² Fourier transform

We compare the L² transform with the oscillatory integral only on the
compact nonstationary piece. Plancherel bounds the remainder directly.
-/

noncomputable section
namespace EffectiveQUE.Kirillov

open MeasureTheory Set Filter FourierTransform
open scoped SchwartzMap ContDiff

private abbrev Space := Lp (α := ℝ) ℂ 2 volume

private theorem norm_identity (f : Space) :
    ∫ x : ℝ, ‖f x‖^2 = ‖f‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  simp only [Complex.ofReal_pow]
  exact h.symm

private theorem density (t : ℝ) (k : ℤ) (x : ℝ) :
    ‖kirillovG t k x‖^2 = (1+x^2)⁻¹ := by
  rw [norm_kirillovG, inv_pow, Real.sq_sqrt (by positivity)]

public theorem plancherel (t : ℝ) (k : ℤ) :
    (∫ x : ℝ, ‖kirillovG t k x‖^2 = Real.pi) ∧
      ‖𝓕 (kirillovGL2 t k)‖^2 = Real.pi := by
  have h : ∫ x : ℝ, ‖kirillovG t k x‖^2 = Real.pi := by
    simp_rw [density]
    exact integral_univ_inv_one_add_sq
  refine ⟨h, ?_⟩
  rw [Lp.norm_fourier_eq, ← norm_identity, ← h]
  apply integral_congr_ae
  filter_upwards [(kirillovG_memLp t k).coeFn_toLp] with x hx
  simp only [kirillovGL2, hx]

private theorem fourier_ae {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2 volume) :
    ∀ᵐ v : ℝ, (𝓕 (hf2.toLp f) : Space) v = (𝓕 f) v := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf2.toLp f) : Space)).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro g hg hc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hg₁.toSchwartzMap hg₂
  have pair : (∫ v : ℝ, (𝓕 G) v • f v) = ∫ x : ℝ, G x • (𝓕 f) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner G.integrable hf
  calc
    _ = Lp.toTemperedDistribution (𝓕 (hf2.toLp f) : Space) G := by
      simp [G]
    _ = Lp.toTemperedDistribution (hf2.toLp f) (𝓕 G) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ v : ℝ, (𝓕 G) v • f v := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := pair
    _ = _ := by simp [G]

private theorem fourier_strip (t : ℝ) (k : ℤ) (s : Set ℝ) (hs : MeasurableSet s) (v : ℝ) :
    𝓕 (s.indicator (kirillovG t k)) v =
      ∫ x in s, kirillovG t k x * Complex.exp (-2*Real.pi*Complex.I*(v:ℂ)*(x:ℂ)) := by
  rw [Real.fourier_real_eq, ← integral_indicator hs]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases h : x ∈ s
  · simp only [indicator_of_mem h, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    push_cast
    ring_nf
  simp [h]


private theorem sq_int (f : Space) : Integrable (fun x : ℝ => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

private theorem to_band (f g : Space) {V C : ℝ} (hv : 0 < V)
    (hg : ∀ᵐ v : ℝ, v ∈ Icc (-V) V → ‖(𝓕 g : Space) v‖ ≤ C) :
    ∫ v in Icc (-V) V, ‖(𝓕 f : Space) v‖^2 ≤
      2 * (‖f-g‖^2 + (2*V)*C^2) := by
  let s := Icc (-V) V
  let F := (𝓕 f : Space)
  let G := (𝓕 g : Space)
  let R := (𝓕 (f-g) : Space)
  have eq : R = F - G := (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub f g
  have h0 : ∀ᵐ v : ℝ, R v = F v - G v := by
    rw [eq]
    exact Lp.coeFn_sub F G
  have h1 : (∫ v in s, ‖R v‖^2) ≤ ‖f-g‖^2 := by
    apply le_trans (setIntegral_le_integral (sq_int R) (ae_of_all _ (fun _ => sq_nonneg _)))
    rw [norm_identity]
    exact (congrArg (fun x : ℝ => x^2) (Lp.norm_fourier_eq (f-g))).le
  have h2 : (∫ _v in s, C^2) = (2*V)*C^2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ V - -V), smul_eq_mul]
    ring
  have h3 : IntegrableOn (fun _ : ℝ => C^2) s :=
    integrableOn_const (by simp [s])
  calc
    _ ≤ ∫ v in s, 2 * (‖R v‖^2 + C^2) := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
        (((sq_int R).integrableOn.add h3).const_mul _)
      filter_upwards [ae_restrict_of_ae h0, ae_restrict_of_ae hg, ae_restrict_mem
        (show MeasurableSet s from measurableSet_Icc)] with v h0v hgv hvs
      have h : ‖F v‖ ≤ ‖R v‖ + C := by
        have he : F v = R v + G v := by rw [h0v, sub_add_cancel]
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hgv hvs))
      change ‖F v‖^2 ≤ 2*(‖R v‖^2+C^2)
      linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖R v‖-C)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (sq_int R).integrableOn h3, h2]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by norm_num)

private def outside (M : ℝ) := {x : ℝ | M < |x|}
private def near (t : ℝ) (k : ℤ) (M B : ℝ) :=
  {x : ℝ | x ∈ Icc (-M) M ∧ |(k:ℝ)-t*x| < B}
private def far (t : ℝ) (k : ℤ) (M B : ℝ) :=
  {x : ℝ | x ∈ Icc (-M) M ∧ B ≤ |(k:ℝ)-t*x|}

private theorem far_meas (t : ℝ) (k : ℤ) (M B : ℝ) : MeasurableSet (far t k M B) :=
  measurableSet_Icc.inter (isClosed_le continuous_const (by fun_prop :
    Continuous fun x : ℝ => |(k:ℝ)-t*x|)).measurableSet

private theorem near_meas (t : ℝ) (k : ℤ) (M B : ℝ) : MeasurableSet (near t k M B) :=
  measurableSet_Icc.inter (isOpen_lt (by fun_prop :
    Continuous fun x : ℝ => |(k:ℝ)-t*x|) continuous_const).measurableSet

private theorem rest {t M : ℝ} (k : ℤ) (ht : 0 < t) (hM : 10 ≤ M)
    (g : Space) (hg : ∀ᵐ x : ℝ, g x =
      (far t k M ((t+|(k:ℝ)|)/M^2)).indicator (kirillovG t k) x) :
    ‖kirillovGL2 t k - g‖^2 ≤ 6/M := by
  let B := (t+|(k:ℝ)|)/M^2
  let s := outside M
  let u := near t k M B
  have mp : 0 < M := by linarith
  have hs : MeasurableSet s := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hu : MeasurableSet u := near_meas t k M B
  have hvol : volume u ≤ ENNReal.ofReal (4/M) := stationary ht hM
  have hui : Integrable (u.indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrableOn_const (lt_of_le_of_lt hvol ENNReal.ofReal_lt_top).ne).integrable_indicator hu
  rw [← norm_identity]
  calc
    _ ≤ ∫ x : ℝ, s.indicator (fun y => (1+y^2)⁻¹) x + u.indicator (fun _ => (1:ℝ)) x := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
        ((integrable_inv_one_add_sq.indicator hs).add hui)
      filter_upwards [Lp.coeFn_sub (kirillovGL2 t k) g, hg,
        (kirillovG_memLp t k).coeFn_toLp] with x hr hg' hf
      change kirillovGL2 t k x = kirillovG t k x at hf
      change g x = (far t k M B).indicator (kirillovG t k) x at hg'
      simp only [hr, Pi.sub_apply, hg', hf, Set.indicator, s, u, outside, near, far,
        mem_ofPred_eq, mem_Icc, ← abs_le]
      rcases le_or_gt |x| M with hx|hx
      · rcases lt_or_ge |(k:ℝ)-t*x| B with hb|hb
        · simp [hx, not_lt.mpr hx, hb, not_le.mpr hb, density]
          exact inv_le_one_of_one_le₀ (by nlinarith)
        · simp [hx, not_lt.mpr hx, hb, not_lt.mpr hb]
      · simp [hx, not_le.mpr hx, density]
    _ ≤ _ := by
      rw [integral_add (integrable_inv_one_add_sq.indicator hs) hui,
        integral_indicator hs, integral_indicator hu, setIntegral_const, smul_eq_mul, mul_one]
      have hr : volume.real u ≤ 4/M :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
      apply le_trans (add_le_add (tail_length mp) hr)
      exact le_of_eq (by ring)


public theorem scale {T W : ℝ} (ht : 0 < T) (hw : 0 < W) :
    T = W*((T/W)^((1:ℝ)/6))^6 := by
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ T/W),
    show (1:ℝ)/6*(↑(6:ℕ):ℝ) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hw.ne']

private theorem oscillatory_mass {T M V W : ℝ} (hw : 1 ≤ W)
    (hle : V ≤ W) (hM : 10 ≤ M) (he : T = W*M^6) :
    (2*V)*(60*M^4/T)^2 ≤ 7200/M := by
  have wp : 0 < W := by linarith
  have mp : 0 < M := by linarith
  have h : 1 ≤ W*M^3 := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by linarith))
  have h' : V ≤ W^2*M^3 := hle.trans (by
    linarith only [mul_le_mul_of_nonneg_left h wp.le])
  rw [he]
  field_simp
  linarith

private theorem large_strip {t V M : ℝ} (k : ℤ) (ht : 0 < t) (hv : 0 < V)
    (hM : 10 ≤ M) (he : t + |(k:ℝ)| = max 1 V * M^6) :
    ∫ v in Icc (-V) V, ‖(𝓕 (kirillovGL2 t k) : Space) v‖^2 ≤ 15000/M := by
  let T := t+|(k:ℝ)|
  let s := far t k M (T/M^2)
  let f := s.indicator (kirillovG t k)
  have hs : MeasurableSet s := far_meas ..
  have hi : Integrable f :=
    ((continuous_kirillovG t k).integrableOn_Icc.mono_set
      (show s ⊆ Icc (-M) M from fun _ h => h.1)).integrable_indicator hs
  have h2 : MemLp f 2 volume := (kirillovG_memLp t k).indicator hs.nullMeasurableSet
  let g := h2.toLp f
  have hg : ∀ᵐ v : ℝ, v ∈ Icc (-V) V → ‖(𝓕 g : Space) v‖ ≤ 60*M^4/T := by
    filter_upwards [fourier_ae hi h2] with v heq hv'
    change (𝓕 g : Space) v = 𝓕 f v at heq
    rw [heq, fourier_strip t k s hs]
    exact osc_strip ht hM (by positivity : 0 < max 1 V) he v
      ((abs_le.mpr hv').trans (le_max_right _ _))
  have hr := rest k ht hM g h2.coeFn_toLp
  apply (to_band (kirillovGL2 t k) g hv hg).trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hr
    (oscillatory_mass (le_max_left _ _) (le_max_right _ _) hM he)) (by norm_num : (0:ℝ) ≤ 2))
  have mp : 0 < M := by linarith
  field_simp
  norm_num

public theorem low : ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ) (k : ℤ) (V : ℝ), 3 ≤ t → 0 < V → V ≤ t + |(k : ℝ)| →
      ∫ v in Set.Icc (-V) V,
        ‖(FourierTransform.fourier (kirillovGL2 t k) : ℝ → ℂ) v‖ ^ 2 ≤
          C * (max 1 V / (t + |(k : ℝ)|)) ^ ((1 : ℝ) / 6) := by
  refine ⟨15000,by norm_num,?_⟩
  intro t k V ht hv _
  let T := t+|(k:ℝ)|
  let M := (T / max 1 V)^((1:ℝ)/6)
  have tp : 0 < t := by linarith
  have hT : 0 < T := by unfold T; positivity
  have mp : 0 < M := by unfold M; positivity
  have eq : (max 1 V / T)^((1:ℝ)/6) = M⁻¹ := by
    unfold M
    rw [← inv_div, Real.inv_rpow (by positivity)]
  rw [eq, ← div_eq_mul_inv]
  rcases le_or_gt 10 M with hM|hM
  · exact large_strip k tp hv hM (scale hT (by positivity))
  apply le_trans (setIntegral_le_integral (sq_int (𝓕 (kirillovGL2 t k) : Space))
    (ae_of_all _ (fun _ => sq_nonneg _)))
  rw [norm_identity, (plancherel t k).2, le_div_iff₀ mp]
  nlinarith [Real.pi_le_four]

end EffectiveQUE.Kirillov
