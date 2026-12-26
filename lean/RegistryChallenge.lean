-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Topology.Algebra.Support

/-! Self-contained registry challenge for Effective Arithmetic QUE on PSL₂(ℤ)\PSL₂(ℝ). -/

@[expose] public section

namespace EffectiveQUE

noncomputable def deltaZero : ℝ := 1 / (432 * (10 : ℝ) ^ (17 : ℕ))
noncomputable def etaParam : ℝ := (10 : ℝ) ^ (-20 : ℤ)
noncomputable def queExp : ℝ := (10 : ℝ) ^ (-41 : ℤ)
noncomputable def ballExp : ℝ := queExp / 68
def maassDerivOrder : ℕ := 30
def wignerDerivOrder : ℕ := 32
noncomputable def maassA (t : ℝ) (k : ℤ) : ℝ := Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2)
noncomputable def maassLambda (t : ℝ) : ℝ := 1 / 4 + t ^ 2
noncomputable def holoA (ℓ : ℕ) (k : ℤ) : ℝ := Real.sqrt (((k : ℝ) + (ℓ : ℝ)) * ((k : ℝ) - (ℓ : ℝ) + 1))
noncomputable def holoLambda (ℓ : ℕ) : ℝ := (ℓ : ℝ) * (1 - (ℓ : ℝ))
noncomputable def kirillovG (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) *
    Complex.exp (-((t * Real.log (1 + x ^ 2) : ℝ) : ℂ) * Complex.I) *
    (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) ^ k
noncomputable def sieveJ (N : ℕ) : ℝ := Real.log (Real.log (N : ℝ))
noncomputable def sieveR (N : ℕ) : ℝ := 128 * sieveJ N / Real.log (sieveJ N)
noncomputable def sieveZ (N : ℕ) : ℝ := (N : ℝ) ^ (1 / sieveR N)
noncomputable def sieveG (x : ℝ) : ℝ := x - (4 / 3 : ℝ) * x ^ ((3 : ℝ) / 4) + 1 / 3

namespace RealObjects

open scoped BigOperators ComplexInnerProductSpace MatrixGroups ContDiff UpperHalfPlane
open MeasureTheory
abbrev GroupG : Type := PSL(2, ℝ)
abbrev LatticeGamma : Type := PSL(2, ℤ)
def levelOneGroup : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (⊤ : Subgroup SL(2, ℤ))
def slZToSLR : SL(2, ℤ) →* SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
lemma slZToSLR_maps_center (γ : SL(2, ℤ)) (hγ : γ ∈ Subgroup.center SL(2, ℤ)) :
    slZToSLR γ ∈ Subgroup.center SL(2, ℝ) := by
  let e12 : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let e21 : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have h1 : γ * e12 = e12 * γ := (Subgroup.mem_center_iff.mp hγ e12).symm
  have h2 : γ * e21 = e21 * γ := (Subgroup.mem_center_iff.mp hγ e21).symm
  have h1' : (γ : Matrix (Fin 2) (Fin 2) ℤ) * (e12 : Matrix (Fin 2) (Fin 2) ℤ) =
      (e12 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) := congr_arg Subtype.val h1
  have h2' : (γ : Matrix (Fin 2) (Fin 2) ℤ) * (e21 : Matrix (Fin 2) (Fin 2) ℤ) =
      (e21 : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) := congr_arg Subtype.val h2
  have h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    have := congr_fun (congr_fun h1' 0) 0
    simp [e12, Matrix.mul_apply, Fin.sum_univ_two] at this
    omega
  have h01 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
    have := congr_fun (congr_fun h2' 0) 0
    simp [e21, Matrix.mul_apply, Fin.sum_univ_two] at this
    omega
  have hdiag : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    have := congr_fun (congr_fun h1' 0) 1
    simp [e12, Matrix.mul_apply, Fin.sum_univ_two, h01] at this
    omega
  rw [Subgroup.mem_center_iff]
  intro g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slZToSLR, Matrix.mul_apply, Fin.sum_univ_two, h10, h01, hdiag] <;> ring
def gammaToG : LatticeGamma →* GroupG :=
  QuotientGroup.map (Subgroup.center SL(2, ℤ)) (Subgroup.center SL(2, ℝ)) slZToSLR
    (fun γ hγ => slZToSLR_maps_center γ hγ)
def gammaLeftRel (g₁ g₂ : GroupG) : Prop :=
  ∃ γ : LatticeGamma, gammaToG γ * g₁ = g₂
def PhaseSpaceX : Type := Quot gammaLeftRel
def projX : GroupG → PhaseSpaceX := Quot.mk gammaLeftRel
def rightMulX (x : PhaseSpaceX) (h : GroupG) : PhaseSpaceX :=
  Quot.lift (fun g => projX (g * h))
    (fun g₁ g₂ ⟨γ, hγ⟩ => Quot.sound ⟨γ, by rw [← mul_assoc, hγ]⟩) x
instance : TopologicalSpace PhaseSpaceX :=
  TopologicalSpace.coinduced projX inferInstance
instance : MeasurableSpace PhaseSpaceX := borel PhaseSpaceX
instance : BorelSpace PhaseSpaceX := ⟨rfl⟩
def slN (x : ℝ) : SL(2, ℝ) :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
noncomputable def slA (y : ℝ) (hy : 0 < y) : SL(2, ℝ) :=
  ⟨!![Real.sqrt y, 0; 0, (Real.sqrt y)⁻¹], by
    have hsq : Real.sqrt y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
    simp [Matrix.det_fin_two, hsq]⟩
noncomputable def slK (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], by
    have h := Real.cos_sq_add_sin_sq θ
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith⟩
def slExpEMinus (s : ℝ) : SL(2, ℝ) :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩
noncomputable def slExpH (s : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp s, 0; 0, Real.exp (-s)],
    (Matrix.det_fin_two _).trans (by
      change Real.exp s * Real.exp (-s) - 0 * 0 = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_zero, sub_zero])⟩
def toG (g : SL(2, ℝ)) : GroupG := QuotientGroup.mk g
noncomputable def rotKG (θ : ℝ) : GroupG := toG (slK θ)
lemma slK_add_pi (θ : ℝ) : slK (θ + Real.pi) = -slK θ := by
  apply Subtype.ext
  ext i j
  change (slK (θ + Real.pi) : Matrix (Fin 2) (Fin 2) ℝ) i j = -((slK θ : Matrix (Fin 2) (Fin 2) ℝ) i j)
  fin_cases i <;> fin_cases j <;> simp [slK, Real.cos_add_pi, Real.sin_add_pi]
lemma neg_one_mem_center_SL2R : (-1 : SL(2, ℝ)) ∈ Subgroup.center SL(2, ℝ) :=
  Subgroup.mem_center_iff.mpr fun g => by simp
lemma slK_add_zmul_pi_raw (θ : ℝ) (m : ℤ) :
    slK (θ + (m : ℝ) * Real.pi) = ((-1 : SL(2, ℝ)) ^ m) * slK θ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : θ + (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (θ + ((k : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h1, slK_add_pi, ih, zpow_add_one]
    apply Subtype.ext; ext i j
    change -(((((-1 : SL(2, ℝ)) ^ (k : ℤ)) * slK θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      (((((-1 : SL(2, ℝ)) ^ (k : ℤ)) * (-1) * slK θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j)
    have hcomm : ((-1 : SL(2, ℝ)) ^ (k : ℤ)) * (-1) * slK θ = -(((-1 : SL(2, ℝ)) ^ (k : ℤ)) * slK θ) := by
      simp
    rw [hcomm]
    rfl
  | pred k ih =>
    have h1 : θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = θ + ((-(k : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have h2 := slK_add_pi (θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi)
    rw [h1, ih] at h2
    have hneg : slK (θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi) =
        -(((-1 : SL(2, ℝ)) ^ (-(k : ℤ))) * slK θ) := by
      rw [h2, neg_neg]
    rw [hneg, zpow_sub_one]
    have hinv : (-1 : SL(2, ℝ))⁻¹ = -1 := by
      rw [inv_eq_iff_mul_eq_one]; simp
    rw [hinv]
    simp
noncomputable def iwasawaRaw (z : ℍ) (θ : ℝ) : GroupG :=
  toG (slN z.re * slA z.im z.im_pos * slK θ)
lemma iwasawaRaw_add_zmul_pi (z : ℍ) (θ : ℝ) (m : ℤ) :
    iwasawaRaw z (θ + (m : ℝ) * Real.pi) = iwasawaRaw z θ := by
  unfold iwasawaRaw toG
  rw [slK_add_zmul_pi_raw, QuotientGroup.eq]
  have hc : (-1 : SL(2, ℝ)) ^ m ∈ Subgroup.center SL(2, ℝ) :=
    Subgroup.zpow_mem _ neg_one_mem_center_SL2R m
  have hcomm : ∀ a : SL(2, ℝ), a * (-1 : SL(2, ℝ)) ^ m = (-1 : SL(2, ℝ)) ^ m * a :=
    Subgroup.mem_center_iff.mp hc
  have hcomm_inv : ∀ a : SL(2, ℝ), a * ((-1 : SL(2, ℝ)) ^ m)⁻¹ = ((-1 : SL(2, ℝ)) ^ m)⁻¹ * a :=
    Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hc)
  set A := slN z.re * slA z.im z.im_pos
  have hmul : A * ((-1 : SL(2, ℝ)) ^ m * slK θ) = (-1 : SL(2, ℝ)) ^ m * (A * slK θ) := by
    rw [← mul_assoc, hcomm A, mul_assoc]
  rw [hmul, mul_inv_rev, mul_assoc, ← mul_assoc (A * slK θ)⁻¹ (((-1 : SL(2, ℝ)) ^ m)⁻¹),
    hcomm_inv (A * slK θ)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  exact Subgroup.inv_mem _ hc
noncomputable def iwasawaG (z : ℍ) (θ : AddCircle Real.pi) : GroupG :=
  Quotient.liftOn' θ (iwasawaRaw z) fun t₁ t₂ h => by
    have hmem : -t₁ + t₂ ∈ AddSubgroup.zmultiples Real.pi :=
      QuotientAddGroup.leftRel_apply.mp h
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨m, hm⟩
    have ht₂ : t₂ = t₁ + (m : ℝ) * Real.pi := by
      have : (m : ℝ) * Real.pi = -t₁ + t₂ := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [ht₂, iwasawaRaw_add_zmul_pi]
noncomputable def baseMeasureY : Measure ℍ :=
  ENNReal.ofReal (3 / Real.pi) • (volume : Measure ℍ).restrict ModularGroup.fdo
noncomputable def fdMeasure : Measure (ℍ × AddCircle Real.pi) :=
  baseMeasureY.prod (@AddCircle.haarAddCircle Real.pi ⟨Real.pi_pos⟩)
noncomputable def liouvilleMeasure : Measure PhaseSpaceX :=
  fdMeasure.map (fun p => projX (iwasawaG p.1 p.2))
abbrev L2X : Type := Lp ℂ 2 liouvilleMeasure
noncomputable def paperInner (f₁ f₂ : L2X) : ℂ := ⟪f₂, f₁⟫
inductive ChevalleyDir
  | E
  | EMinus
  | H
  deriving DecidableEq
noncomputable def expDirG (Z : ChevalleyDir) (s : ℝ) : GroupG :=
  match Z with
  | .E => toG (slN s)
  | .EMinus => toG (slExpEMinus s)
  | .H => toG (slExpH s)
noncomputable def derivLeft (Z : ChevalleyDir) (F : PhaseSpaceX → ℂ) (x : PhaseSpaceX) : ℂ :=
  deriv (fun s : ℝ => F (rightMulX x (expDirG Z s))) 0
noncomputable def iterDerivLeft : List ChevalleyDir → (PhaseSpaceX → ℂ) → PhaseSpaceX → ℂ
  | [], F, x => F x
  | Z :: rest, F, x => derivLeft Z (iterDerivLeft rest F) x
noncomputable def iwasawaPullback (F : PhaseSpaceX → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  if hy : 0 < p.2.1 then F (projX (iwasawaRaw ⟨⟨p.1, p.2.1⟩, hy⟩ p.2.2)) else 0
def IsSmoothOnX (F : PhaseSpaceX → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (iwasawaPullback F) {p : ℝ × ℝ × ℝ | 0 < p.2.1}
structure SmoothCompactObs (K₀ : Set PhaseSpaceX) where
  toFun : PhaseSpaceX → ℂ
  smooth : IsSmoothOnX toFun
  continuous_toFun : Continuous toFun
  support_subset : tsupport toFun ⊆ K₀
  derivs_bdd : ∀ (w : List ChevalleyDir), BddAbove (Set.range fun x : PhaseSpaceX => ‖iterDerivLeft w toFun x‖)
noncomputable def normC (K₀ : Set PhaseSpaceX) (r : ℕ) (F : SmoothCompactObs K₀) : ℝ :=
  sSup {v : ℝ | ∃ w : List ChevalleyDir, w.length ≤ r ∧ ∃ x : PhaseSpaceX, v = ‖iterDerivLeft w F.toFun x‖}
noncomputable def mF {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) : ℂ :=
  ∫ x, F.toFun x ∂liouvilleMeasure
noncomputable def fourierMode (d : ℤ) (F : PhaseSpaceX → ℂ) (x : PhaseSpaceX) : ℂ :=
  ((1 / Real.pi : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..Real.pi, F (rightMulX x (rotKG θ)) *
      Complex.exp (-(2 * (d : ℂ) * (θ : ℂ) * Complex.I))
def HasWeight (q : ℤ) (f : PhaseSpaceX → ℂ) : Prop :=
  ∀ (x : PhaseSpaceX) (θ : ℝ),
    f (rightMulX x (rotKG θ)) = Complex.exp (2 * (q : ℂ) * (θ : ℂ) * Complex.I) * f x
noncomputable def maassR (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (derivLeft .H f x + Complex.I * (derivLeft .E f x + derivLeft .EMinus f x))
noncomputable def maassD (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (derivLeft .H f x - Complex.I * (derivLeft .E f x + derivLeft .EMinus f x))
noncomputable def casimirOmega (f : PhaseSpaceX → ℂ) (x : PhaseSpaceX) : ℂ :=
  -(((1 / 4 : ℝ) : ℂ) * derivLeft .H (derivLeft .H f) x) -
    ((1 / 2 : ℝ) : ℂ) * (derivLeft .E (derivLeft .EMinus f) x + derivLeft .EMinus (derivLeft .E f) x)
lemma mul_memLp_of_bdd (φ : PhaseSpaceX → ℂ)
    (hmeas : AEStronglyMeasurable φ liouvilleMeasure)
    (B : ℝ) (_hB : 0 ≤ B) (hbdd : ∀ x, ‖φ x‖ ≤ B) (u : L2X) :
    MemLp (fun x => φ x * u x) 2 liouvilleMeasure :=
  MemLp.mono' ((Lp.memLp u).norm.const_mul B)
    (hmeas.mul (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun x => by
      have h1 : ‖φ x * u x‖ ≤ B * ‖u x‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg (u x))
      have h2 : ‖B * ‖u x‖‖ = B * ‖u x‖ := Real.norm_of_nonneg (mul_nonneg _hB (norm_nonneg _))
      simpa [h2] using h1)
noncomputable def mulOpBounded (φ : PhaseSpaceX → ℂ)
    (hmeas : AEStronglyMeasurable φ liouvilleMeasure)
    (B : ℝ) (hB : 0 ≤ B) (hbdd : ∀ x, ‖φ x‖ ≤ B) : L2X →L[ℂ] L2X :=
  let toL2 : L2X → L2X := fun u =>
    (mul_memLp_of_bdd φ hmeas B hB hbdd u).toLp (fun x => φ x * u x)
  let linMap : L2X →ₗ[ℂ] L2X :=
    { toFun := toL2
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd (u + v)),
          MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd u),
          MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd v),
          Lp.coeFn_add u v, Lp.coeFn_add (toL2 u) (toL2 v)] with x h1 h2 h3 h4 h5
        simp only [toL2, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h5, h2, h3, h4, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd (c • u)),
          MemLp.coeFn_toLp (mul_memLp_of_bdd φ hmeas B hB hbdd u),
          Lp.coeFn_smul c u, Lp.coeFn_smul c (toL2 u)] with x h1 h2 h3 h4
        simp only [toL2, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
        rw [h1, h4, h2, h3, mul_left_comm] }
  LinearMap.mkContinuous linMap B
    (fun u => by
      change ‖(mul_memLp_of_bdd φ hmeas B hB hbdd u).toLp (fun x => φ x * u x)‖ ≤ B * ‖u‖
      rw [Lp.norm_toLp]
      have hle : eLpNorm (fun x => φ x * u x) 2 liouvilleMeasure ≤
          eLpNorm (B • (fun x => ‖u x‖)) 2 liouvilleMeasure := by
        refine eLpNorm_mono_enorm (hmeas.mul (Lp.aestronglyMeasurable u)) fun x => ?_
        have h1 : ‖φ x * u x‖ ≤ B * ‖u x‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg (u x))
        have h2 : 0 ≤ B * ‖u x‖ := mul_nonneg hB (norm_nonneg (u x))
        simp only [enorm_eq_nnnorm, Pi.smul_apply, smul_eq_mul]
        exact ENNReal.coe_le_coe.mpr (by
          change (‖φ x * u x‖ : ℝ) ≤ ‖B * ‖u x‖‖
          rwa [Real.norm_of_nonneg h2])
      have heq : eLpNorm (B • (fun x => ‖u x‖)) 2 liouvilleMeasure =
          ENNReal.ofReal B * eLpNorm u 2 liouvilleMeasure := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hB, eLpNorm_norm]
        exact Lp.aestronglyMeasurable u
      have hfin : eLpNorm u 2 liouvilleMeasure ≠ ⊤ := (Lp.memLp u).eLpNorm_lt_top.ne
      calc (eLpNorm (fun x => φ x * u x) 2 liouvilleMeasure).toReal
          ≤ (ENNReal.ofReal B * eLpNorm u 2 liouvilleMeasure).toReal := by
            apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
            rwa [← heq]
        _ = B * ‖u‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, Lp.norm_def])
noncomputable def mulOp {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) : L2X →L[ℂ] L2X :=
  let B := max 0 (sSup (Set.range fun x : PhaseSpaceX => ‖F.toFun x‖))
  mulOpBounded F.toFun F.continuous_toFun.aestronglyMeasurable B (le_max_left _ _)
    (fun x => le_trans (le_csSup (F.derivs_bdd []) ⟨x, rfl⟩) (le_max_right _ _))
noncomputable def heckeOpMaass (n : ℕ) (f : PhaseSpaceX → ℂ) (z : ℍ) : ℂ :=
  if _hn : n = 0 then 0 else
    (((n : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∑ d ∈ Nat.divisors n, ∑ b ∈ Finset.range d,
        if hy : 0 < (((n / d : ℕ) : ℝ) / (d : ℝ)) * z.im then
          f (projX (iwasawaRaw
            ⟨⟨(((n / d : ℕ) : ℝ) * z.re + (b : ℝ)) / (d : ℝ),
              (((n / d : ℕ) : ℝ) / (d : ℝ)) * z.im⟩, hy⟩ 0))
        else 0
noncomputable def besselK (t u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s : ℝ, Real.exp (-(u * Real.cosh s)) * Real.cos (t * s)
noncomputable def kirillovHat (t : ℝ) (k : ℤ) (v : ℝ) : ℂ :=
  if v = 0 then 0 else
    ((2 * Real.pi * (v : ℂ) * Complex.I)⁻¹) *
      ∫ x : ℝ, deriv (kirillovG t k) x *
        Complex.exp (-(2 * Real.pi * (v : ℂ) * (x : ℂ) * Complex.I))
noncomputable def kirillovJ (t : ℝ) (k : ℤ) (v : ℝ) : ℂ :=
  if v = 0 then 0 else
    ((Real.sqrt |v| : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * ((Real.log |v| : ℝ) : ℂ) * Complex.I) *
      kirillovHat t k v
structure HeckeMaassForm where
  t : ℝ
  ht : 3 ≤ t
  parity : Fin 2
  heckeEig : ℕ → ℝ
  heckeEig_one : heckeEig 1 = 1
  heckeEig_mul : ∀ {m n : ℕ}, Nat.Coprime m n → heckeEig (m * n) = heckeEig m * heckeEig n
  heckeEig_prime_pow : ∀ {p : ℕ} (a : ℕ), p.Prime →
    heckeEig (p ^ (a + 2)) = heckeEig p * heckeEig (p ^ (a + 1)) - heckeEig (p ^ a)
  psiFun : ℤ → PhaseSpaceX → ℂ
  psiFun_smooth : ∀ k, IsSmoothOnX (psiFun k)
  psiFun_weight : ∀ k, HasWeight k (psiFun k)
  psiFun_casimir : ∀ k x, casimirOmega (psiFun k) x = ((maassLambda t : ℝ) : ℂ) * psiFun k x
  psiFun_raise : ∀ k x, maassR (psiFun k) x = ((maassA t k : ℝ) : ℂ) * psiFun (k + 1) x
  psiFun_lower : ∀ k x, maassD (psiFun k) x = -((maassA t (k - 1) : ℝ) : ℂ) * psiFun (k - 1) x
  hecke_eigen : ∀ (n : ℕ) (z : ℍ), 1 ≤ n →
    heckeOpMaass n (psiFun 0) z = ((heckeEig n : ℝ) : ℂ) * psiFun 0 (projX (iwasawaRaw z 0))
  parity_reflect : ∀ (x y : ℝ) (hy : 0 < y),
    psiFun 0 (projX (iwasawaRaw ⟨⟨-x, y⟩, hy⟩ 0)) =
      (((-1 : ℝ) ^ (parity : ℕ) : ℝ) : ℂ) * psiFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0))
  psiFun_memLp : ∀ k, MemLp (psiFun k) 2 liouvilleMeasure
  psi_orthonormal : Orthonormal ℂ (fun k : ℤ => (psiFun_memLp k).toLp (psiFun k))
  phase : ℤ → ℂ
  phase_zero : phase 0 = 1
  phase_norm : ∀ k, ‖phase k‖ = 1
  phase_step : ∀ k, phase (k + 1) * ((maassA t k : ℝ) : ℂ) =
    (((1 / 2 + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) * phase k
noncomputable def HeckeMaassForm.psiL2 (φ : HeckeMaassForm) (k : ℤ) : L2X :=
  (φ.psiFun_memLp k).toLp (φ.psiFun k)
noncomputable def HeckeMaassForm.canonKType (φ : HeckeMaassForm) (k : ℤ) : L2X :=
  star (φ.phase k) • φ.psiL2 k
noncomputable def HeckeMaassForm.rep (φ : HeckeMaassForm) : Submodule ℂ L2X :=
  (Submodule.span ℂ (Set.range φ.psiL2)).topologicalClosure
instance (φ : HeckeMaassForm) : CompleteSpace φ.rep :=
  @IsClosed.completeSpace_coe L2X _ _ (φ.rep : Set L2X) (Submodule.isClosed_topologicalClosure _)
noncomputable def HeckeMaassForm.proj (φ : HeckeMaassForm) : L2X →L[ℂ] L2X :=
  φ.rep.starProjection
noncomputable def HeckeMaassForm.wignerDist (φ : HeckeMaassForm)
    {K₀ : Set PhaseSpaceX} (F : SmoothCompactObs K₀) : ℂ :=
  ∑' d : ℤ, paperInner (mulOp F (φ.canonKType 0)) (φ.canonKType d)
structure HoloHeckeCuspForm where
  ℓ : ℕ
  hℓ : 6 ≤ ℓ
  cuspForm : CuspForm levelOneGroup (2 * (ℓ : ℤ))
  cuspForm_ne_zero : cuspForm ≠ 0
  heckeEig : ℕ → ℝ
  heckeEig_one : heckeEig 1 = 1
  heckeEig_mul : ∀ {m n : ℕ}, Nat.Coprime m n → heckeEig (m * n) = heckeEig m * heckeEig n
  heckeEig_prime_pow : ∀ {p : ℕ} (a : ℕ), p.Prime →
    heckeEig (p ^ (a + 2)) = heckeEig p * heckeEig (p ^ (a + 1)) - heckeEig (p ^ a)
  qCoeff_one_ne_zero : (UpperHalfPlane.qExpansion 1 cuspForm).coeff 1 ≠ 0
  qCoeff_eq_hecke : ∀ n : ℕ, 1 ≤ n →
    (UpperHalfPlane.qExpansion 1 cuspForm).coeff n =
      (UpperHalfPlane.qExpansion 1 cuspForm).coeff 1 *
        (((n : ℝ) ^ (((2 * (ℓ : ℝ) - 1) / 2)) * heckeEig n : ℝ) : ℂ)
  psiPlusFun : ℕ → PhaseSpaceX → ℂ
  psiPlusFun_smooth : ∀ j : ℕ, IsSmoothOnX (psiPlusFun j)
  psiPlusFun_weight : ∀ j : ℕ, HasWeight ((ℓ : ℤ) + (j : ℤ)) (psiPlusFun j)
  psiPlusFun_casimir : ∀ (j : ℕ) (x : PhaseSpaceX),
    casimirOmega (psiPlusFun j) x = ((holoLambda ℓ : ℝ) : ℂ) * psiPlusFun j x
  psiPlusFun_raise : ∀ (j : ℕ) (x : PhaseSpaceX),
    maassR (psiPlusFun j) x = ((holoA ℓ ((ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) * psiPlusFun (j + 1) x
  psiPlusFun_lower_zero : ∀ x, maassD (psiPlusFun 0) x = 0
  psiPlusFun_lower_succ : ∀ (j : ℕ) (x : PhaseSpaceX),
    maassD (psiPlusFun (j + 1)) x =
      -((holoA ℓ ((ℓ : ℤ) + (j : ℤ)) : ℝ) : ℂ) * psiPlusFun j x
  lift_scale : ℂ
  lift_scale_ne_zero : lift_scale ≠ 0
  psiPlusFun_zero_eq : ∀ (z : ℍ) (θ : ℝ),
    psiPlusFun 0 (projX (iwasawaRaw z θ)) =
      lift_scale * (((z.im : ℝ) ^ ℓ : ℝ) : ℂ) * cuspForm z *
        Complex.exp (2 * (ℓ : ℂ) * (θ : ℂ) * Complex.I)
  psiPlusFun_memLp : ∀ j, MemLp (psiPlusFun j) 2 liouvilleMeasure
  psiPlus_orthonormal : Orthonormal ℂ (fun j : ℕ => (psiPlusFun_memLp j).toLp (psiPlusFun j))
  psiMinusFun_memLp : ∀ j, MemLp (fun x => star (psiPlusFun j x)) 2 liouvilleMeasure
  psiMinus_orthonormal :
    Orthonormal ℂ (fun j : ℕ => (psiMinusFun_memLp j).toLp (fun x => star (psiPlusFun j x)))
  plus_minus_orthog : ∀ j₁ j₂ : ℕ,
    paperInner ((psiPlusFun_memLp j₁).toLp (psiPlusFun j₁))
      ((psiMinusFun_memLp j₂).toLp (fun x => star (psiPlusFun j₂ x))) = 0
noncomputable def HoloHeckeCuspForm.psiPlusL2 (f : HoloHeckeCuspForm) (j : ℕ) : L2X :=
  (f.psiPlusFun_memLp j).toLp (f.psiPlusFun j)
noncomputable def HoloHeckeCuspForm.psiMinusL2 (f : HoloHeckeCuspForm) (j : ℕ) : L2X :=
  (f.psiMinusFun_memLp j).toLp (fun x => star (f.psiPlusFun j x))
noncomputable def HoloHeckeCuspForm.repPlus (f : HoloHeckeCuspForm) : Submodule ℂ L2X :=
  (Submodule.span ℂ (Set.range f.psiPlusL2)).topologicalClosure
noncomputable def HoloHeckeCuspForm.repMinus (f : HoloHeckeCuspForm) : Submodule ℂ L2X :=
  (Submodule.span ℂ (Set.range f.psiMinusL2)).topologicalClosure
noncomputable def HoloHeckeCuspForm.repSum (f : HoloHeckeCuspForm) : Submodule ℂ L2X :=
  (f.repPlus ⊔ f.repMinus).topologicalClosure
instance (f : HoloHeckeCuspForm) : CompleteSpace f.repPlus :=
  @IsClosed.completeSpace_coe L2X _ _ (f.repPlus : Set L2X) (Submodule.isClosed_topologicalClosure _)
instance (f : HoloHeckeCuspForm) : CompleteSpace f.repMinus :=
  @IsClosed.completeSpace_coe L2X _ _ (f.repMinus : Set L2X) (Submodule.isClosed_topologicalClosure _)
instance (f : HoloHeckeCuspForm) : CompleteSpace f.repSum :=
  @IsClosed.completeSpace_coe L2X _ _ (f.repSum : Set L2X) (Submodule.isClosed_topologicalClosure _)
noncomputable def HoloHeckeCuspForm.projPlus (f : HoloHeckeCuspForm) : L2X →L[ℂ] L2X :=
  f.repPlus.starProjection
noncomputable def HoloHeckeCuspForm.projMinus (f : HoloHeckeCuspForm) : L2X →L[ℂ] L2X :=
  f.repMinus.starProjection
noncomputable def HoloHeckeCuspForm.projSum (f : HoloHeckeCuspForm) : L2X →L[ℂ] L2X :=
  f.repSum.starProjection
structure RiemannianMetricX where
  tensor : PhaseSpaceX → Matrix (Fin 3) (Fin 3) ℝ
  smooth_entries : ∀ i j, IsSmoothOnX (fun x => ((tensor x i j : ℝ) : ℂ))
  symm : ∀ x, (tensor x).IsSymm
  posDef : ∀ x (v : Fin 3 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, v i * tensor x i j * v j
structure C1SegmentSL2 where
  path : ℝ → Matrix (Fin 2) (Fin 2) ℝ
  det_one : ∀ s, (path s).det = 1
  contDiff : ∀ i j, ContDiff ℝ 1 (fun s => path s i j)
noncomputable def C1SegmentSL2.vel (seg : C1SegmentSL2) (s : ℝ) : Fin 3 → ℝ :=
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => deriv (fun t => seg.path t i j) s
  let V := (seg.path s)⁻¹ * D
  ![V 0 1, V 1 0, V 0 0]
noncomputable def C1SegmentSL2.length (g : RiemannianMetricX) (seg : C1SegmentSL2) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3,
      seg.vel s i * g.tensor (projX (toG ⟨seg.path s, seg.det_one s⟩)) i j * seg.vel s j)
inductive PiecewiseC1Path : PhaseSpaceX → PhaseSpaceX → Type
  | nil (x : PhaseSpaceX) : PiecewiseC1Path x x
  | snoc {x y z : PhaseSpaceX} (p : PiecewiseC1Path x y) (seg : C1SegmentSL2)
      (h0 : projX (toG ⟨seg.path 0, seg.det_one 0⟩) = y)
      (h1 : projX (toG ⟨seg.path 1, seg.det_one 1⟩) = z) :
      PiecewiseC1Path x z
noncomputable def PiecewiseC1Path.length (g : RiemannianMetricX) :
    ∀ {x y : PhaseSpaceX}, PiecewiseC1Path x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .snoc p seg _ _ => p.length g + seg.length g
noncomputable def geodesicDist (g : RiemannianMetricX) (x y : PhaseSpaceX) : ℝ :=
  sInf {L : ℝ | ∃ p : PiecewiseC1Path x y, L = p.length g}
def geodesicBall (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) : Set PhaseSpaceX :=
  {y : PhaseSpaceX | geodesicDist g x y < r}
noncomputable def ballMeasure (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) : ℝ :=
  (liouvilleMeasure (geodesicBall g x r)).toReal
noncomputable def ballMulOp (g : RiemannianMetricX) (x : PhaseSpaceX) (r : ℝ) : L2X →L[ℂ] L2X :=
  letI := Classical.propDecidable
    (AEStronglyMeasurable (Set.indicator (geodesicBall g x r) (fun _ => (1 : ℂ))) liouvilleMeasure)
  if hm : AEStronglyMeasurable (Set.indicator (geodesicBall g x r) (fun _ => (1 : ℂ))) liouvilleMeasure then
    mulOpBounded (Set.indicator (geodesicBall g x r) (fun _ => (1 : ℂ))) hm 1 zero_le_one
      (fun y => by by_cases hy : y ∈ geodesicBall g x r <;> simp [Set.indicator, hy])
  else 0
inductive TestSpectrumKind
  | maass (r_σ : ℝ) (hr : 0 ≤ r_σ)
  | holo (ℓ_σ : ℕ) (hℓ : 6 ≤ ℓ_σ)
  | eisenstein (r : ℝ)
noncomputable def TestSpectrumKind.mu : TestSpectrumKind → ℝ
  | .maass r _ => 1 / 4 + r ^ 2
  | .holo ℓ _ => (ℓ : ℝ) * (1 - (ℓ : ℝ))
  | .eisenstein r => 1 / 4 + r ^ 2
structure PublishedAutomorphicInputs where
  SpecIdx : ℤ → Type
  [instSpecMeas : ∀ d, MeasurableSpace (SpecIdx d)]
  specMeas : ∀ d, Measure (SpecIdx d)
  specKind : ∀ d, SpecIdx d → TestSpectrumKind
  specMu_measurable : ∀ d, Measurable (fun σ : SpecIdx d => (specKind d σ).mu)
  specEis_measurable : ∀ d,
    MeasurableSet {σ : SpecIdx d | ∃ r : ℝ, specKind d σ = .eisenstein r} ∧
    MeasurableSet {σ : SpecIdx d | specKind d σ = .eisenstein 0}
  specKind_holo_le : ∀ d σ ℓ hℓ, specKind d σ = .holo ℓ hℓ → (ℓ : ℤ) ≤ |d|
  specFun : ∀ d, SpecIdx d → PhaseSpaceX → ℂ
  specPair_measurable : ∀ (d : ℤ) (H : PhaseSpaceX → ℂ),
    IsSmoothOnX H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
    Measurable (fun σ : SpecIdx d => ∫ x, H x * specFun d σ x ∂liouvilleMeasure)
  specFun_smooth : ∀ d σ, IsSmoothOnX (specFun d σ)
  specFun_weight : ∀ d σ, HasWeight (-d) (specFun d σ)
  specFun_casimir : ∀ d σ x,
    casimirOmega (specFun d σ) x = (((specKind d σ).mu : ℝ) : ℂ) * specFun d σ x
  specFun_poly_growth : ∀ (d : ℤ) (σ : SpecIdx d),
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖specFun d σ (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ N
  maass_rapid_decay : ∀ (φ : HeckeMaassForm) (k : ℤ) (w : List ChevalleyDir) (N : ℕ),
    w.length ≤ 2 → ∃ C : ℝ, 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖iterDerivLeft w (φ.psiFun k) (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ (-(N : ℤ))
  holo_rapid_decay : ∀ (f : HoloHeckeCuspForm) (j : ℕ) (w : List ChevalleyDir) (N : ℕ),
    w.length ≤ 2 → ∃ C : ℝ, 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖iterDerivLeft w (f.psiPlusFun j) (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ (-(N : ℤ))
  L_ad_maass : HeckeMaassForm → ℝ
  L_ad_maass_pos : ∀ φ, 0 < L_ad_maass φ
  L_ad_holo : HoloHeckeCuspForm → ℝ
  L_ad_holo_pos : ∀ f, 0 < L_ad_holo f
  L_triple_maass : HeckeMaassForm → ∀ d, SpecIdx d → ℝ
  L_triple_holo : HoloHeckeCuspForm → ∀ d, SpecIdx d → ℝ
  L_std : ∀ d, SpecIdx d → ℝ
  L_ad_maass_test : HeckeMaassForm → ∀ d, SpecIdx d → ℝ
  L_ad_maass_test_nonneg : ∀ φ d σ, 0 ≤ L_ad_maass_test φ d σ
  L_ad_holo_test : HoloHeckeCuspForm → ∀ d, SpecIdx d → ℝ
  L_ad_holo_test_nonneg : ∀ f d σ, 0 ≤ L_ad_holo_test f d σ
  L_ad_res : ∀ d, SpecIdx d → ℝ
  L_ad_res_pos : ∀ d σ, specKind d σ ≠ .eisenstein 0 → 0 < L_ad_res d σ
  L_factor_maass : ∀ φ d σ, L_triple_maass φ d σ = L_std d σ * L_ad_maass_test φ d σ
  L_factor_holo : ∀ f d σ, L_triple_holo f d σ = L_std d σ * L_ad_holo_test f d σ
  C_Nel : ℝ
  hC_Nel : 0 < C_Nel
  nelson_levelOne_maass : ∀ (φ : HeckeMaassForm) (d k : ℤ) (σ : SpecIdx d),
    specKind d σ ≠ .eisenstein 0 →
    ‖∫ x, φ.psiFun k x * star (φ.psiFun (k + d) x) * star (specFun d σ x) ∂liouvilleMeasure‖ ^ 2 ≤
      C_Nel * L_triple_maass φ d σ / (φ.t * L_ad_maass φ ^ 2 * L_ad_res d σ)
  nelson_levelOne_holo : ∀ (f : HoloHeckeCuspForm) (d : ℤ) (j : ℕ) (σ : SpecIdx d),
    (0 : ℤ) ≤ (j : ℤ) + d → specKind d σ ≠ .eisenstein 0 →
    ‖∫ x, f.psiPlusFun j x * star (f.psiPlusFun ((j : ℤ) + d).toNat x) *
        star (specFun d σ x) ∂liouvilleMeasure‖ ^ 2 ≤
      C_Nel * L_triple_holo f d σ / ((f.ℓ : ℝ) * L_ad_holo f ^ 2 * L_ad_res d σ)
  C_ST : ℝ
  hC_ST : 0 < C_ST
  st19_maass_cusp_maass : ∀ (φ : HeckeMaassForm) (d : ℤ) (σ : SpecIdx d) (r : ℝ) (hr : 0 ≤ r),
    specKind d σ = .maass r hr →
    let C_cond := (1 + r) ^ 2 * (1 + |2 * φ.t + r|) ^ 2 * (1 + |2 * φ.t - r|) ^ 2
    L_ad_maass_test φ d σ ≤ C_ST * C_cond ^ ((1 : ℝ) / 4) / (Real.log C_cond) ^ (2 * deltaZero)
  st19_maass_cusp_holo : ∀ (φ : HeckeMaassForm) (d : ℤ) (σ : SpecIdx d) (h : ℕ) (hh : 6 ≤ h),
    specKind d σ = .holo h hh →
    let C_cond := (h : ℝ) ^ 2 * ((h : ℝ) + φ.t) ^ 4
    L_ad_maass_test φ d σ ≤ C_ST * C_cond ^ ((1 : ℝ) / 4) / (Real.log C_cond) ^ (2 * deltaZero)
  st19_maass_eisenstein : ∀ (φ : HeckeMaassForm) (d : ℤ) (σ : SpecIdx d) (r : ℝ),
    specKind d σ = .eisenstein r → r ≠ 0 →
    let C_cond := (1 + |r|) * (1 + |2 * φ.t + r|) * (1 + |2 * φ.t - r|)
    L_ad_maass_test φ d σ ≤ C_ST * C_cond ^ ((1 : ℝ) / 2) / (Real.log C_cond) ^ (2 * deltaZero)
  st19_holo_cusp_maass : ∀ (f : HoloHeckeCuspForm) (d : ℤ) (σ : SpecIdx d) (r : ℝ) (hr : 0 ≤ r),
    specKind d σ = .maass r hr →
    let C_cond := (1 + r) ^ 2 * ((f.ℓ : ℝ) + r) ^ 4
    L_ad_holo_test f d σ ≤ C_ST * C_cond ^ ((1 : ℝ) / 4) / (Real.log C_cond) ^ (2 * deltaZero)
  st19_holo_cusp_holo : ∀ (f : HoloHeckeCuspForm) (d : ℤ) (σ : SpecIdx d) (h : ℕ) (hh : 6 ≤ h),
    specKind d σ = .holo h hh →
    let C_cond := (h : ℝ) ^ 2 * (1 + 2 * (f.ℓ : ℝ) + (h : ℝ)) ^ 2 * (1 + |2 * (f.ℓ : ℝ) - (h : ℝ)|) ^ 2
    L_ad_holo_test f d σ ≤ C_ST * C_cond ^ ((1 : ℝ) / 4) / (Real.log C_cond) ^ (2 * deltaZero)
  st19_holo_eisenstein : ∀ (f : HoloHeckeCuspForm) (d : ℤ) (σ : SpecIdx d) (r : ℝ),
    specKind d σ = .eisenstein r → r ≠ 0 →
    let C_cond := (1 + |r|) * ((f.ℓ : ℝ) + |r|) ^ 2
    L_ad_holo_test f d σ ≤ C_ST * C_cond ^ ((1 : ℝ) / 2) / (Real.log C_cond) ^ (2 * deltaZero)
  L_std_convexity : ∀ d σ, 0 ≤ L_std d σ ∧ L_std d σ ≤ C_ST * (1 + |(specKind d σ).mu|) ^ ((1 : ℝ) / 2)
  C_HL : ℝ
  hC_HL : 0 < C_HL
  hl94_maass : ∀ φ : HeckeMaassForm, (L_ad_maass φ)⁻¹ ≤ C_HL * Real.log φ.t
  hl94_holo : ∀ f : HoloHeckeCuspForm,
    (L_ad_holo f)⁻¹ ≤ C_HL * Real.log (f.ℓ : ℝ) * (Real.log (Real.log (f.ℓ : ℝ))) ^ 3
  hl94_test : ∀ d σ, specKind d σ ≠ .eisenstein 0 →
    (L_ad_res d σ)⁻¹ ≤ C_HL * (1 + |(specKind d σ).mu|) ^ ((1 : ℝ) / 4)
  C_Weyl : ℝ
  hC_Weyl : 0 < C_Weyl
  weyl_maass_count : ∀ (d : ℤ) (T : ℝ), 1 ≤ T →
    specMeas d {σ : SpecIdx d | (∃ r hr, specKind d σ = .maass r hr) ∧ (specKind d σ).mu ≤ T} ≤
      ENNReal.ofReal (C_Weyl * T)
  weyl_holo_count : ∀ (d : ℤ) (ℓ : ℕ) (hℓ : 6 ≤ ℓ),
    specMeas d {σ : SpecIdx d | specKind d σ = .holo ℓ hℓ} ≤ ENNReal.ofReal (C_Weyl * (ℓ : ℝ))
  weyl_eisenstein_meas : ∀ (d : ℤ) (f : ℝ → ENNReal), Measurable f →
    ∫⁻ σ in {σ : SpecIdx d | ∃ r : ℝ, specKind d σ = .eisenstein r},
      f (match specKind d σ with | .eisenstein r => r | _ => 0) ∂(specMeas d) =
      ENNReal.ofReal (1 / (4 * Real.pi)) * ∫⁻ r : ℝ, f r
  parseval_isometry : ∀ (H : PhaseSpaceX → ℂ) (d : ℤ),
    IsSmoothOnX H → HasWeight d H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
    (∫⁻ σ, ENNReal.ofReal
      (‖∫ x, H x * specFun d σ x ∂liouvilleMeasure‖ ^ 2) ∂(specMeas d)) ≤
      ENNReal.ofReal (∫ x, ‖H x‖ ^ 2 ∂liouvilleMeasure)
  parseval_identity : ∀ (d : ℤ) (H G : PhaseSpaceX → ℂ),
    IsSmoothOnX H → HasWeight d H → (∃ K : Set PhaseSpaceX, IsCompact K ∧ tsupport H ⊆ K) →
    IsSmoothOnX G → HasWeight d G →
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (z : ℍ) (θ : ℝ), (1 / 2 : ℝ) ≤ z.im →
      ‖G (projX (iwasawaRaw z θ))‖ ≤ C * (z.im : ℝ) ^ (-(N : ℤ))) →
    Integrable (fun σ : SpecIdx d =>
      (∫ x, H x * specFun d σ x ∂liouvilleMeasure) *
        star (∫ x, G x * specFun d σ x ∂liouvilleMeasure)) (specMeas d) ∧
    ∫ x, H x * star (G x) ∂liouvilleMeasure =
      (if d = 0 then
        (∫ x, H x ∂liouvilleMeasure) * star (∫ x, G x ∂liouvilleMeasure)
       else 0) +
      ∫ σ, (∫ x, H x * specFun d σ x ∂liouvilleMeasure) *
        star (∫ x, G x * specFun d σ x ∂liouvilleMeasure) ∂(specMeas d)
  bhm24_holo_petersson : ∀ (f : HoloHeckeCuspForm),
    ‖((Real.sqrt (3 / Real.pi) : ℝ) : ℂ) * f.lift_scale *
        (UpperHalfPlane.qExpansion 1 f.cuspForm).coeff 1‖ ^ 2 =
      (Real.pi / (2 * L_ad_holo f)) *
        ((4 * Real.pi) ^ (2 * f.ℓ) / (Nat.factorial (2 * f.ℓ - 1) : ℝ))
  tho26_maass_fourier : ∀ (φ : HeckeMaassForm),
    ∃ ρ : ℂ,
      ‖ρ‖ ^ 2 = Real.cosh (Real.pi * φ.t) / (2 * L_ad_maass φ) ∧
      ∀ (x y : ℝ) (hy : 0 < y),
        HasSum
          (fun n : ℤ =>
            if n = 0 then (0 : ℂ) else
              ((φ.heckeEig n.natAbs / Real.sqrt (n.natAbs : ℝ) : ℝ) : ℂ) *
                (2 * ρ * (((if (n : ℝ) < 0 then (-1 : ℝ) else 1) ^ (φ.parity : ℕ) : ℝ) : ℂ) *
                  ((Real.sqrt (|(n : ℝ)| * y) * besselK φ.t (2 * Real.pi * |(n : ℝ)| * y) : ℝ) : ℂ)) *
                Complex.exp (2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
          (((Real.sqrt (3 / Real.pi) : ℝ) : ℂ) * φ.psiFun 0 (projX (iwasawaRaw ⟨⟨x, y⟩, hy⟩ 0)))
  deligne_bound : ∀ (f : HoloHeckeCuspForm) (p a : ℕ), p.Prime →
    |f.heckeEig (p ^ a)| ≤ (a : ℝ) + 1
  C_HS : ℝ
  hC_HS : 0 < C_HS
  hs10_lemma2 : ∀ (f : HoloHeckeCuspForm),
    (∑ p ∈ (Finset.Icc 1 (2 * f.ℓ)).filter Nat.Prime,
        (f.heckeEig p ^ 2 - 1) / (p : ℝ)) ≤
      Real.log (L_ad_holo f) + C_HS * Real.log (Real.log (Real.log (2 * (f.ℓ : ℝ)) + 3) + 3)
  T₀_tho : ℝ
  hT₀_tho : 10 ^ 7 ≤ T₀_tho
  C_tho : ℝ
  hC_tho : 0 < C_tho
  tho26_prop34 : ∀ (φ : HeckeMaassForm) (N : ℕ) (h : ℤ),
    T₀_tho ≤ φ.t → φ.t ^ ((1 : ℝ) / 5) ≤ (N : ℝ) → (N : ℝ) ≤ φ.t ^ 3 →
    1 ≤ |h| → (|h| : ℝ) ≤ (Real.log φ.t) ^ 2 →
    let z := sieveZ N
    let x_N := (1 / Real.log (Real.log (N : ℝ))) *
      ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, φ.heckeEig p ^ 2 / (p : ℝ)
    (1 / ((N : ℝ) * L_ad_maass φ)) *
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => 0 < (n : ℤ) + h),
        |φ.heckeEig n * φ.heckeEig ((n : ℤ) + h).toNat| ≤
      C_tho * ((Real.log (N : ℝ)) ^ (-sieveG x_N + etaParam ^ 2 / 160) + (Real.log (N : ℝ)) ^ (-2 : ℤ))
  tho26_eq219 : ∀ (φ : HeckeMaassForm) (v : ℝ),
    T₀_tho ≤ φ.t → φ.t ^ ((1 : ℝ) / 100) ≤ v → v ≤ 3 * φ.t ^ 3 →
    (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, φ.heckeEig p ^ 2 / (p : ℝ)) ≤
      Real.log (Real.log φ.t) + Real.log (L_ad_maass φ) +
        C_tho * Real.log (Real.log (Real.log φ.t + 3) + 3)
  tho26_eq219_large : ∀ (φ : HeckeMaassForm) (v : ℝ),
    T₀_tho ≤ φ.t → φ.t ^ ((1 : ℝ) / 6) ≤ v → v ≤ 3 * φ.t ^ 3 →
    (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, φ.heckeEig p ^ 2 / (p : ℝ)) ≤
      Real.log (Real.log φ.t) + Real.log (L_ad_maass φ) + C_tho
  kim_sarnak : ∀ (φ : HeckeMaassForm) (m : ℕ), 1 ≤ m →
    |φ.heckeEig m| ≤ C_tho * (m : ℝ) ^ ((1 : ℝ) / 8)
  normal_coords : ∀ (g : RiemannianMetricX) (K₀ : Set PhaseSpaceX), IsCompact K₀ →
    ∃ (K₀' : Set PhaseSpaceX) (_ : IsCompact K₀') (r₀ c_dens C_dens C_chart : ℝ),
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < c_dens ∧ 0 < C_dens ∧ 0 < C_chart ∧
      ∀ x ∈ K₀,
        geodesicBall g x (2 * r₀) ⊆ K₀' ∧
        ∃ (chart : PhaseSpaceX → EuclideanSpace ℝ (Fin 3)),
          (∀ y ∈ geodesicBall g x (2 * r₀), ‖chart y‖ = geodesicDist g x y) ∧
          (∀ (r : ℝ), 0 < r → r ≤ 2 * r₀ →
            c_dens * r ^ 3 ≤ ballMeasure g x r ∧ ballMeasure g x r ≤ C_dens * r ^ 3) ∧
          (∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ 2 * r₀ →
            ballMeasure g x r₂ - ballMeasure g x r₁ ≤ C_dens * (r₂ ^ 3 - r₁ ^ 3)) ∧
          (∀ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ ∞ ψ →
            (∀ u, 2 * r₀ ≤ ‖u‖ → ψ u = 0) →
            ∃ (F : SmoothCompactObs K₀'),
              (∀ y, F.toFun y = Set.indicator (geodesicBall g x (2 * r₀))
                (fun z => ((ψ (chart z) : ℝ) : ℂ)) y) ∧
              ∀ (M : ℝ), 0 ≤ M →
                (∀ j ≤ 32, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * r₀),
                  ‖iteratedFDeriv ℝ j ψ u‖ ≤ M) →
                normC K₀' 32 F ≤ C_chart * M)
attribute [instance] PublishedAutomorphicInputs.instSpecMeas

def Theorem_1_1_Stmt (inp : PublishedAutomorphicInputs) : Prop :=
  ∀ (K₀ : Set PhaseSpaceX), IsCompact K₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SmoothCompactObs K₀) (φ : HeckeMaassForm),
      let op := φ.proj.comp ((mulOp F - mF F • ContinuousLinearMap.id ℂ L2X).comp φ.proj)
      ‖op‖ ≤ C * normC K₀ maassDerivOrder F * (Real.log φ.t) ^ (-queExp) ∧
      ∀ (u v : L2X), u ∈ φ.rep → v ∈ φ.rep → ‖u‖ = 1 → ‖v‖ = 1 →
        ‖paperInner (mulOp F u) v - mF F * paperInner u v‖ ≤
          C * normC K₀ maassDerivOrder F * (Real.log φ.t) ^ (-queExp)
def Theorem_1_2_Stmt (inp : PublishedAutomorphicInputs) : Prop :=
  ∀ (K₀ : Set PhaseSpaceX), IsCompact K₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SmoothCompactObs K₀) (φ : HeckeMaassForm),
      (∀ (m₀ : ℤ) (ξ : ℤ → ℂ), (∀ d : ℤ, ‖ξ d‖ ≤ 1) →
        Summable (fun d : ℤ =>
          ξ d * paperInner (mulOp F (φ.canonKType m₀)) (φ.canonKType (m₀ + d))) ∧
        ‖(∑' d : ℤ, ξ d * paperInner (mulOp F (φ.canonKType m₀)) (φ.canonKType (m₀ + d))) -
            ξ 0 * mF F‖ ≤
          C * normC K₀ wignerDerivOrder F * (Real.log φ.t) ^ (-queExp)) ∧
      ‖φ.wignerDist F - mF F‖ ≤
        C * normC K₀ wignerDerivOrder F * (Real.log φ.t) ^ (-queExp)
def Corollary_1_3_Stmt (inp : PublishedAutomorphicInputs) : Prop :=
  ∀ (g : RiemannianMetricX) (K₀ : Set PhaseSpaceX), IsCompact K₀ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (φ : HeckeMaassForm) (x : PhaseSpaceX), x ∈ K₀ →
        ∀ r : ℝ, (Real.log φ.t) ^ (-ballExp) ≤ r → r ≤ r₀ →
          let op := φ.proj.comp
            ((ballMulOp g x r - ((ballMeasure g x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X).comp φ.proj)
          ‖op‖ ≤ C * ballMeasure g x r * (Real.log φ.t) ^ (-ballExp) ∧
          ∀ ψ : L2X, ψ ∈ φ.rep → ‖ψ‖ = 1 →
            |(paperInner (ballMulOp g x r ψ) ψ).re - ballMeasure g x r| ≤
              C * ballMeasure g x r * (Real.log φ.t) ^ (-ballExp)
def Theorem_1_4_Stmt (inp : PublishedAutomorphicInputs) : Prop :=
  ∀ (K₀ : Set PhaseSpaceX), IsCompact K₀ →
    (∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (f : HoloHeckeCuspForm) (F : SmoothCompactObs K₀) (P : L2X →L[ℂ] L2X),
        (P = f.projPlus ∨ P = f.projMinus ∨ P = f.projSum) →
        ‖P.comp ((mulOp F - mF F • ContinuousLinearMap.id ℂ L2X).comp P)‖ ≤
          C₁ * normC K₀ wignerDerivOrder F * (Real.log (f.ℓ : ℝ)) ^ (-queExp)) ∧
    (∀ (g : RiemannianMetricX),
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ (f : HoloHeckeCuspForm) (x : PhaseSpaceX), x ∈ K₀ →
          ∀ r : ℝ, (Real.log (f.ℓ : ℝ)) ^ (-ballExp) ≤ r → r ≤ r₀ →
            ∀ (P : L2X →L[ℂ] L2X),
              (P = f.projPlus ∨ P = f.projMinus ∨ P = f.projSum) →
              ‖P.comp ((ballMulOp g x r -
                ((ballMeasure g x r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ L2X).comp P)‖ ≤
                C₂ * ballMeasure g x r * (Real.log (f.ℓ : ℝ)) ^ (-ballExp))

/-- **Theorem 1.1 (eqs. (1.1)–(1.2)):** Given `inp : PublishedAutomorphicInputs`, operator-norm
    and matrix-coefficient effective phase-space QUE holds uniformly across all level-one
    Hecke–Maass representations (`t ≥ 3`) with `C^30` seminorm and rate `(log t)^{-10^{-41}}`. -/
theorem theorem_1_1_maass_phase_space_que :
    ∀ inp : PublishedAutomorphicInputs, Theorem_1_1_Stmt inp := by sorry

/-- **Theorem 1.2 (eqs. (1.3)–(1.4)):** Given `inp : PublishedAutomorphicInputs`, uniform effective
    equidistribution holds for bounded-weight microlocal lifts and Wigner distributions with `C^32`
    seminorm and rate `(log t)^{-10^{-41}}`. -/
theorem theorem_1_2_microlocal_lifts_and_wigner :
    ∀ inp : PublishedAutomorphicInputs, Theorem_1_2_Stmt inp := by sorry

/-- **Corollary 1.3 (eq. (1.5)):** Given `inp : PublishedAutomorphicInputs`, relative-error
    shrinking Riemannian geodesic-ball equidistribution holds down to `r ≥ (log t)^{-10^{-41}/68}`
    across all level-one Hecke–Maass representations (`t ≥ 3`). -/
theorem corollary_1_3_shrinking_balls :
    ∀ inp : PublishedAutomorphicInputs, Corollary_1_3_Stmt inp := by sorry

/-- **Theorem 1.4 (eqs. (1.6)–(1.7)):** Given `inp : PublishedAutomorphicInputs`, operator-norm
    effective phase-space QUE (`C^32`, rate `(log ℓ)^{-10^{-41}}`) and shrinking geodesic-ball
    equidistribution (`r ≥ (log ℓ)^{-10^{-41}/68}`) hold across `π_ℓ^+`, `π_ℓ^-`, and `π_ℓ^+ ⊕ π_ℓ^-`
    for all level-one holomorphic Hecke cusp forms (`ℓ ≥ 6`). -/
theorem theorem_1_4_holo_discrete_series_que :
    ∀ inp : PublishedAutomorphicInputs, Theorem_1_4_Stmt inp := by sorry

end RealObjects
end EffectiveQUE
