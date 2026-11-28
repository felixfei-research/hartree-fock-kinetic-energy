import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dilation on the actual continuous two-electron configuration space

The configuration space is R^6 with Lebesgue measure, not a finite orbital
space. Weak derivatives are defined by testing against smooth compactly
supported scalar functions. This module transports these derivatives and
the integral kinetic and Coulomb energies under coordinate dilation.
Existence and uniqueness of the minimizing Coulomb states are separate
obligations; they are not supplied by the transport identities.
-/

noncomputable section

namespace Research.HFDilation

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal BigOperators ContDiff

abbrev Coord := Fin 2 × Fin 3
abbrev Configuration := EuclideanSpace ℝ Coord
abbrev Position := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A spatial coordinate vector in the genuine six-dimensional configuration. -/
def basisVector (i : Coord) : Configuration := EuclideanSpace.single i 1

/-- The classical derivative of a test function in coordinate `i`. -/
def testPartial (φ : Configuration → ℝ) (i : Coord) (x : Configuration) : ℝ :=
  fderiv ℝ φ x (basisVector i)

/-- The usual distributional H¹ condition, on representatives with an L² weak
gradient. Finite spin components can be used as the codomain `F`. -/
def WeakH1 [CompleteSpace F]
    (u : Configuration → F) (Du : Coord → Configuration → F) : Prop :=
  MemLp u 2 volume ∧ (∀ i, MemLp (Du i) 2 volume) ∧
    ∀ (φ : Configuration → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ i, (∫ x, testPartial φ i x • u x) = -∫ x, φ x • Du i x

/-- Normalized two-particle dilation, with six-dimensional Jacobian `q^6`. -/
def dilate (q : ℝ) (u : Configuration → F) : Configuration → F :=
  fun x => q ^ 3 • u (q • x)

/-- The transported weak gradient. -/
def dilateGradient (q : ℝ) (Du : Coord → Configuration → F) :
    Coord → Configuration → F := fun i x => q ^ 4 • Du i (q • x)

theorem configuration_finrank : Module.finrank ℝ Configuration = 6 := by
  simp [Configuration, Coord]

theorem testPartial_comp_smul (φ : Configuration → ℝ) (q : ℝ)
    (i : Coord) (x : Configuration) :
    testPartial (fun y => φ (q • y)) i x = q * testPartial φ i (q • x) := by
  simp [testPartial, fderiv_comp_smul, ContinuousLinearMap.smul_apply]

omit [NormedSpace ℝ F] in
theorem memLp_comp_dilation {u : Configuration → F} {q : ℝ}
    (hu : MemLp u 2 volume) (hq : q ≠ 0) :
    MemLp (fun x => u (q • x)) 2 volume := by
  apply MemLp.comp_of_map
  · rw [map_addHaar_smul volume hq]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  · exact (continuous_const_smul q).measurable.aemeasurable

theorem memLp_dilate {u : Configuration → F} {q : ℝ}
    (hu : MemLp u 2 volume) (hq : q ≠ 0) : MemLp (dilate q u) 2 volume :=
  (memLp_comp_dilation hu hq).const_smul (q ^ 3)

theorem dilate_inverse (u : Configuration → F) {q : ℝ} (hq : q ≠ 0) :
    dilate q⁻¹ (dilate q u) = u := by
  funext x
  simp [dilate, smul_smul, hq]

/-- Distributional derivatives are transported on the full H¹ domain.
No classical differentiability of the wavefunction is required. -/
theorem WeakH1.dilate [CompleteSpace F] {u : Configuration → F}
    {Du : Coord → Configuration → F} {q : ℝ}
    (hu : WeakH1 u Du) (hq : q ≠ 0) :
    WeakH1 (dilate q u) (dilateGradient q Du) := by
  refine ⟨memLp_dilate hu.1 hq, ?_, ?_⟩
  · intro i
    exact (memLp_comp_dilation (hu.2.1 i) hq).const_smul (q ^ 4)
  · intro φ hφ hc i
    let ψ : Configuration → ℝ := fun y => φ (q⁻¹ • y)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const_smul q⁻¹)
    have hcψ : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero hq)
    have hw := hu.2.2 ψ hψ hcψ i
    have hwcomp :
        (∫ x, testPartial ψ i (q • x) • u (q • x)) =
        -∫ x, ψ (q • x) • Du i (q • x) := by
      rw [integral_comp_smul volume (fun y => testPartial ψ i y • u y),
        integral_comp_smul volume (fun y => ψ y • Du i y), hw, smul_neg]
    have hsimple : q⁻¹ • (∫ x, testPartial φ i x • u (q • x)) =
        -∫ x, φ x • Du i (q • x) := by
      simp only [ψ, testPartial_comp_smul, smul_smul, inv_mul_cancel₀ hq,
        one_smul] at hwcomp
      simpa only [mul_smul, integral_smul] using hwcomp
    have hscaled := congrArg (fun z : F => q ^ 4 • z) hsimple
    have hqpow : q ^ 4 * q⁻¹ = q ^ 3 := by field_simp
    simp only [smul_smul, hqpow, smul_neg] at hscaled
    simpa only [Research.HFDilation.dilate, dilateGradient,
      smul_comm (testPartial φ i _) (q ^ 3),
      smul_comm (φ _) (q ^ 4), integral_smul] using hscaled

/-- The actual squared L² mass of a representative. -/
def mass (u : Configuration → F) : ℝ := ∫ x, ‖u x‖ ^ 2

theorem mass_dilate (u : Configuration → F) {q : ℝ} (hq : 0 < q) :
    mass (dilate q u) = mass u := by
  have hq0 : q ≠ 0 := hq.ne'
  unfold mass dilate
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hq 3), mul_pow]
  rw [integral_const_mul, integral_comp_smul_of_nonneg volume
    (fun x => ‖u x‖ ^ 2) q (hR := hq.le),
    configuration_finrank, smul_eq_mul]
  field_simp

/-- All test-function pairings in the distributional definition are integrable. -/
theorem weak_test_integrable {u : Configuration → F} (hu : MemLp u 2 volume)
    {φ : Configuration → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • u x) volume := by
  have hφLp : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hc
  exact memLp_one_iff_integrable.mp (hu.smul hφLp)

theorem weak_derivative_test_integrable {u : Configuration → F}
    (hu : MemLp u 2 volume) {φ : Configuration → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Coord) :
    Integrable (fun x => testPartial φ i x • u x) volume := by
  apply weak_test_integrable hu
  · exact hφ.continuous_fderiv (by simp) |>.clm_apply continuous_const
  · exact hc.fderiv_apply ℝ (basisVector i)

/-- L² membership makes every kinetic integral a genuine finite integral. -/
theorem WeakH1.kinetic_integrable [CompleteSpace F]
    {u : Configuration → F} {Du : Coord → Configuration → F} (hu : WeakH1 u Du)
    (i : Coord) : Integrable (fun x => ‖Du i x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (hu.2.1 i).aestronglyMeasurable).mp (hu.2.1 i)

/-- Genuine smooth distributional tests determine the weak gradient uniquely. -/
theorem WeakH1.gradient_unique [CompleteSpace F]
    {u : Configuration → F} {Du Dv : Coord → Configuration → F}
    (hu : WeakH1 u Du) (hv : WeakH1 u Dv) (i : Coord) : Du i =ᵐ[volume] Dv i := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((hu.2.1 i).locallyIntegrable (by norm_num))
    ((hv.2.1 i).locallyIntegrable (by norm_num))
  intro φ hφ hc
  exact neg_injective ((hu.2.2 φ hφ hc i).symm.trans (hv.2.2 φ hφ hc i))

/-- Extraction of either electron's actual spatial position. -/
def position (x : Configuration) (i : Fin 2) : Position :=
  WithLp.toLp 2 (fun j => x (i, j))

theorem position_smul (q : ℝ) (x : Configuration) (i : Fin 2) :
    position (q • x) i = q • position x i := by
  ext j
  simp [position]

/-- Coulomb kernel with the usual inverse convention at its singularity. -/
def nuclearKernel (a : Position) (i : Fin 2) (x : Configuration) : ℝ :=
  ‖position x i - a‖⁻¹

def repulsionKernel (x : Configuration) : ℝ :=
  ‖position x 0 - position x 1‖⁻¹

theorem nuclearKernel_scaling (a : Position) (i : Fin 2) (x : Configuration)
    {q : ℝ} (hq : 0 < q) :
    nuclearKernel (q • a) i (q • x) = q⁻¹ * nuclearKernel a i x := by
  simp only [nuclearKernel, position_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hq, mul_inv_rev]
  ring

theorem repulsionKernel_scaling (x : Configuration) {q : ℝ} (hq : 0 < q) :
    repulsionKernel (q • x) = q⁻¹ * repulsionKernel x := by
  simp only [repulsionKernel, position_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hq, mul_inv_rev]
  ring

/-- Actual multiplication-form expectation. -/
def weightedMass (v : Configuration → ℝ) (u : Configuration → F) : ℝ :=
  ∫ x, v x * ‖u x‖ ^ 2

/-- Change of variables also preserves integrability of multiplication forms. -/
theorem weighted_integrable_dilate_iff (v : Configuration → ℝ)
    (u : Configuration → F) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x => v x * ‖dilate q u x‖ ^ 2) volume ↔
      Integrable (fun x => v (q⁻¹ • x) * ‖u x‖ ^ 2) volume := by
  have hq0 : q ≠ 0 := hq.ne'
  have hi : (fun x => v x * ‖dilate q u x‖ ^ 2) =
      (fun x => q ^ 6 * ((fun y => v (q⁻¹ • y) * ‖u y‖ ^ 2) (q • x))) := by
    funext x
    simp only [dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hq 3),
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
    ring
  rw [hi, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 6 hq0))]
  exact integrable_comp_smul_iff volume
    (fun x : Configuration => v (q⁻¹ • x) * ‖u x‖ ^ 2) hq0

theorem weightedMass_dilate (v : Configuration → ℝ) (u : Configuration → F)
    {q : ℝ} (hq : 0 < q) :
    weightedMass v (dilate q u) = weightedMass (fun x => v (q⁻¹ • x)) u := by
  have hq0 : q ≠ 0 := hq.ne'
  unfold weightedMass dilate
  have hintegrand : (fun x => v x * ‖q ^ 3 • u (q • x)‖ ^ 2) =
      (fun x => q ^ 6 * ((fun y => v (q⁻¹ • y) * ‖u y‖ ^ 2) (q • x))) := by
    funext x
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hq 3),
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
    ring
  rw [hintegrand, integral_const_mul,
    integral_comp_smul_of_nonneg volume
      (fun y => v (q⁻¹ • y) * ‖u y‖ ^ 2) q (hR := hq.le),
    configuration_finrank, smul_eq_mul]
  field_simp

theorem weightedMass_nuclear_dilate (a : Position) (i : Fin 2)
    (u : Configuration → F) {q : ℝ} (hq : 0 < q) :
    weightedMass (nuclearKernel a i) (dilate q u) =
      q * weightedMass (nuclearKernel (q • a) i) u := by
  rw [weightedMass_dilate _ _ hq]
  have hk : (fun x => nuclearKernel a i (q⁻¹ • x)) =
      (fun x => q * nuclearKernel (q • a) i x) := by
    funext x
    have hh := nuclearKernel_scaling (q • a) i x (inv_pos.mpr hq)
    simpa [smul_smul, hq.ne'] using hh
  rw [hk]
  simp only [weightedMass, mul_assoc, integral_const_mul]

theorem weightedMass_repulsion_dilate (u : Configuration → F) {q : ℝ} (hq : 0 < q) :
    weightedMass repulsionKernel (dilate q u) = q * weightedMass repulsionKernel u := by
  rw [weightedMass_dilate _ _ hq]
  have hk : (fun x => repulsionKernel (q⁻¹ • x)) =
      (fun x => q * repulsionKernel x) := by
    funext x
    simpa using repulsionKernel_scaling x (inv_pos.mpr hq)
  rw [hk]
  simp only [weightedMass, mul_assoc, integral_const_mul]

/-- Integral kinetic form evaluated on a weak gradient. -/
def kinetic (Du : Coord → Configuration → F) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∫ x, ‖Du i x‖ ^ 2

/-- The kinetic energy does not depend on the representative weak gradient. -/
theorem WeakH1.kinetic_unique [CompleteSpace F]
    {u : Configuration → F} {Du Dv : Coord → Configuration → F}
    (hu : WeakH1 u Du) (hv : WeakH1 u Dv) : kinetic Du = kinetic Dv := by
  unfold kinetic
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae ((hu.gradient_unique hv i).fun_comp (fun v => ‖v‖ ^ 2))

theorem kinetic_dilateGradient (Du : Coord → Configuration → F) {q : ℝ}
    (hq : 0 < q) : kinetic (dilateGradient q Du) = q ^ 2 * kinetic Du := by
  have hq0 : q ≠ 0 := hq.ne'
  unfold kinetic dilateGradient
  have hi (i : Coord) : (∫ x, ‖q ^ 4 • Du i (q • x)‖ ^ 2) =
      q ^ 2 * ∫ x, ‖Du i x‖ ^ 2 := by
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hq 4), mul_pow]
    rw [integral_const_mul, integral_comp_smul_of_nonneg volume
      (fun x => ‖Du i x‖ ^ 2) q (hR := hq.le), configuration_finrank, smul_eq_mul]
    field_simp
  simp_rw [hi]
  rw [← Finset.mul_sum]
  ring

/-- The finite-nuclear Coulomb energy on actual two-electron functions. -/
def coulombEnergy {N : Type*} [Fintype N] (Z : N → ℝ) (A : N → Position)
    (s lam : ℝ) (u : Configuration → F) (Du : Coord → Configuration → F) : ℝ :=
  s * kinetic Du - ∑ j, Z j * ∑ i, weightedMass (nuclearKernel (A j) i) u +
    lam * weightedMass repulsionKernel u

/-- Physical charges and positions in the paper's inverse dilation formula. -/
theorem physical_energy_scaling {N : Type*} [Fintype N]
    (Z : N → ℝ) (A : N → Position) (u : Configuration → F)
    (Du : Coord → Configuration → F) {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    coulombEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1
      (dilate (s / lam) u) (dilateGradient (s / lam) Du) =
      (s / lam ^ 2) * coulombEnergy Z A s lam u Du := by
  have hq : 0 < s / lam := div_pos hs hlam
  have ha (j : N) : (s / lam) • ((lam / s) • A j) = A j := by
    rw [smul_smul]
    have he : s / lam * (lam / s) = 1 := by field_simp
    rw [he, one_smul]
  unfold coulombEnergy
  rw [kinetic_dilateGradient _ hq, weightedMass_repulsion_dilate _ hq]
  simp_rw [weightedMass_nuclear_dilate _ _ _ hq, ha, ← Finset.mul_sum]
  have hn (j : N) : Z j / lam * (s / lam *
      ∑ i, weightedMass (nuclearKernel (A j) i) u) =
      s / lam ^ 2 * (Z j * ∑ i, weightedMass (nuclearKernel (A j) i) u) := by ring
  simp_rw [hn]
  rw [← Finset.mul_sum]
  field_simp

/-- Kinetic differences of actual weak gradients obey the physical scaling. -/
theorem physical_kinetic_difference
    (Dexact Dhf : Coord → Configuration → F) {s lam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) :
    kinetic (dilateGradient (s / lam) Dexact) -
      kinetic (dilateGradient (s / lam) Dhf) =
      (s / lam) ^ 2 * (kinetic Dexact - kinetic Dhf) := by
  rw [kinetic_dilateGradient _ (div_pos hs hlam),
    kinetic_dilateGradient _ (div_pos hs hlam), mul_sub]

/-- A quadratic weak-coupling margin becomes a uniform physical margin. -/
theorem physical_kinetic_negative_margin
    (Dexact Dhf : Coord → Configuration → F) {s lam d : ℝ}
    (hs : 0 < s) (hlam : 0 < lam)
    (hmargin : kinetic Dexact - kinetic Dhf ≤ -(d / 2) * lam ^ 2) :
    kinetic (dilateGradient (s / lam) Dexact) -
      kinetic (dilateGradient (s / lam) Dhf) ≤ -(s ^ 2 * d / 2) := by
  rw [physical_kinetic_difference _ _ hs hlam]
  calc
    (s / lam) ^ 2 * (kinetic Dexact - kinetic Dhf) ≤
        (s / lam) ^ 2 * (-(d / 2) * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hmargin (sq_nonneg _)
    _ = -(s ^ 2 * d / 2) := by field_simp

end Research.HFDilation
