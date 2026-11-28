import Research.HFDilation
import Research.HFSobolev
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Localization on the actual distributional two-electron form domain

This module uses the continuous configuration space and weak derivatives of
`HFDilation`. It proves the product rule for smooth bounded cutoffs without
assuming classical differentiability of the wavefunction. The localization
identities concern actual integrals, with their integrability established
from the stated L² data.
-/

noncomputable section

namespace Research.HFLocalization

open Research.HFDilation MeasureTheory Set
open scoped ENNReal NNReal BigOperators ContDiff

/-- A concrete nonzero compactly supported C∞ test function. The order is
`∞` in `WithTop ℕ∞`, not its analytic top element. -/
theorem exists_nonzero_smooth_test :
    ∃ φ : Configuration → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 1 := by
  let b : ContDiffBump (0 : Configuration) :=
    { rIn := 1
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  exact b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)

/-- The gradient of a localized wavefunction, before its distributional
derivative property is proved. -/
def localizedGradient {F : Type*} [AddCommGroup F] [Module ℝ F]
    (χ : Configuration → ℝ) (u : Configuration → F)
    (Du : Coord → Configuration → F) : Coord → Configuration → F :=
  fun i x => χ x • Du i x + testPartial χ i x • u x

theorem testPartial_mul {χ φ : Configuration → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (i : Coord) (x : Configuration) :
    testPartial (fun y => χ y * φ y) i x =
      χ x * testPartial φ i x + φ x * testPartial χ i x := by
  unfold testPartial
  rw [fderiv_fun_mul ((hχ.differentiable (by simp)).differentiableAt)
    ((hφ.differentiable (by simp)).differentiableAt)]
  simp

section WeakProduct

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem bounded_multiplier_memLp {χ : Configuration → ℝ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    {u : Configuration → F} (hu : MemLp u 2 volume) :
    MemLp (fun x => χ x • u x) 2 volume := by
  have ht : MemLp χ ∞ volume :=
    memLp_top_of_bound hχ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact hu.smul ht

/-- Multiplication by a smooth bounded function with bounded first
derivatives preserves the actual weak H¹ domain and obeys the product rule. -/
theorem weakH1_smooth_bounded_mul
    {u : Configuration → F} {Du : Coord → Configuration → F} (hu : WeakH1 u Du)
    {χ : Configuration → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    {D : Coord → ℝ} (hD : ∀ i x, ‖testPartial χ i x‖ ≤ D i) :
    WeakH1 (fun x => χ x • u x) (localizedGradient χ u Du) := by
  have hχu := bounded_multiplier_memLp hχ.continuous hC hu.1
  have hχDu (i : Coord) := bounded_multiplier_memLp hχ.continuous hC (hu.2.1 i)
  have hdχ (i : Coord) : Continuous (testPartial χ i) :=
    hχ.continuous_fderiv (by simp) |>.clm_apply continuous_const
  have hdχu (i : Coord) := bounded_multiplier_memLp (hdχ i) (hD i) hu.1
  refine ⟨hχu, fun i => (hχDu i).add (hdχu i), ?_⟩
  intro φ hφ hc i
  have hw := hu.2.2 (fun x => χ x * φ x) (hχ.mul hφ) hc.mul_left i
  have hI₁ := weak_derivative_test_integrable hχu hφ hc i
  have hI₂ := weak_test_integrable (hdχu i) hφ.continuous hc
  have hI₃ := weak_test_integrable (hχDu i) hφ.continuous hc
  have hleft : (fun x => testPartial (fun y => χ y * φ y) i x • u x) =
      (fun x => testPartial φ i x • (χ x • u x) +
        φ x • (testPartial χ i x • u x)) := by
    funext x
    rw [testPartial_mul hχ hφ]
    simp only [add_smul, mul_smul]
    rw [smul_comm (χ x) (testPartial φ i x)]
  have hright : (fun x => (χ x * φ x) • Du i x) =
      (fun x => φ x • (χ x • Du i x)) := by
    funext x
    rw [mul_smul, smul_comm]
  rw [hleft, hright, integral_add hI₁ hI₂] at hw
  simp only [localizedGradient, smul_add]
  rw [integral_add hI₃ hI₂]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = ((∫ x, testPartial φ i x • (χ x • u x)) +
        ∫ x, φ x • (testPartial χ i x • u x)) +
        ∫ x, φ x • (χ x • Du i x) := by abel
    _ = 0 := by rw [hw]; simp

end WeakProduct

section IMS

open RealInnerProductSpace InnerProductSpace

variable {J F : Type*} [Fintype J]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Differentiating a genuine smooth square partition gives cancellation of
the gradient cross terms. -/
theorem partition_derivative_zero
    {χ : J → Configuration → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hpart : ∀ x, ∑ j, (χ j x) ^ 2 = 1) (i : Coord) (x : Configuration) :
    ∑ j, χ j x * testPartial (χ j) i x = 0 := by
  have hf : (fun y => ∑ j, (χ j y) ^ 2) = (fun _ => (1 : ℝ)) := funext hpart
  have hd : testPartial (fun y => ∑ j, (χ j y) ^ 2) i x =
      ∑ j, 2 * (χ j x * testPartial (χ j) i x) := by
    simp only [pow_two]
    unfold testPartial
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun j y => χ j y * χ j y) (fun j _ =>
      ((hχ j).differentiable (by simp)).differentiableAt.mul
        ((hχ j).differentiable (by simp)).differentiableAt)]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change testPartial (fun y => χ j y * χ j y) i x = _
    rw [testPartial_mul (hχ j) (hχ j)]
    simp only [testPartial]
    ring
  have hz : testPartial (fun y => ∑ j, (χ j y) ^ 2) i x = 0 := by
    rw [hf]
    simp [testPartial]
  rw [hd, ← Finset.mul_sum] at hz
  linarith

omit [CompleteSpace F] in
/-- The pointwise IMS identity for the actual localized weak gradients. -/
theorem localization_gradient_identity
    {χ : J → Configuration → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hpart : ∀ x, ∑ j, (χ j x) ^ 2 = 1)
    (u : Configuration → F) (Du : Coord → Configuration → F)
    (i : Coord) (x : Configuration) :
    ∑ j, ‖localizedGradient (χ j) u Du i x‖ ^ 2 =
      ‖Du i x‖ ^ 2 + (∑ j, (testPartial (χ j) i x) ^ 2) * ‖u x‖ ^ 2 := by
  have hc := partition_derivative_zero hχ hpart i x
  have hone (j : J) : ‖localizedGradient (χ j) u Du i x‖ ^ 2 =
      (χ j x) ^ 2 * ‖Du i x‖ ^ 2 +
      (χ j x * testPartial (χ j) i x) * (2 * ⟪Du i x, u x⟫_ℝ) +
      (testPartial (χ j) i x) ^ 2 * ‖u x‖ ^ 2 := by
    simp only [localizedGradient, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hone, Finset.sum_add_distrib, ← Finset.sum_mul, hpart x, hc]
  ring

omit [CompleteSpace F] in
private theorem error_integrable
    {u : Configuration → F} (hu : MemLp u 2 volume)
    {χ : J → Configuration → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    {D : J → Coord → ℝ} (hD : ∀ j i x, ‖testPartial (χ j) i x‖ ≤ D j i)
    (i : Coord) :
    Integrable (fun x => (∑ j, (testPartial (χ j) i x) ^ 2) * ‖u x‖ ^ 2) volume := by
  have hj (j : J) : Integrable
      (fun x => (testPartial (χ j) i x) ^ 2 * ‖u x‖ ^ 2) volume := by
    have hc : Continuous (testPartial (χ j) i) :=
      (hχ j).continuous_fderiv (by simp) |>.clm_apply continuous_const
    have hm := bounded_multiplier_memLp hc (hD j i) hu
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hi
  simpa only [Finset.sum_mul] using integrable_finset_sum Finset.univ (fun j _ => hj j)

/-- The exact integral IMS formula on the full distributional H¹ domain.
Every localized state is in the same weak form domain, and every kinetic
integral and every correction integral in this identity is finite. -/
theorem kinetic_IMS
    {u : Configuration → F} {Du : Coord → Configuration → F} (hu : WeakH1 u Du)
    {χ : J → Configuration → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hpart : ∀ x, ∑ j, (χ j x) ^ 2 = 1)
    {D : J → Coord → ℝ} (hD : ∀ j i x, ‖testPartial (χ j) i x‖ ≤ D j i) :
    (∀ j, WeakH1 (fun x => χ j x • u x) (localizedGradient (χ j) u Du)) ∧
    (∀ i, Integrable
      (fun x => (∑ j, (testPartial (χ j) i x) ^ 2) * ‖u x‖ ^ 2) volume) ∧
    (∑ j, kinetic (localizedGradient (χ j) u Du)) = kinetic Du +
      (1 / 2 : ℝ) * ∑ i, ∫ x,
        (∑ j, (testPartial (χ j) i x) ^ 2) * ‖u x‖ ^ 2 := by
  have hC (j : J) (x : Configuration) : ‖χ j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    calc
      (χ j x) ^ 2 ≤ ∑ k, (χ k x) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (χ k x)) (Finset.mem_univ j)
      _ = 1 := hpart x
  have hloc (j : J) := weakH1_smooth_bounded_mul hu (hχ j) (hC j) (hD j)
  have herr (i : Coord) := error_integrable hu.1 hχ hD i
  refine ⟨hloc, herr, ?_⟩
  have hi (i : Coord) :
      (∑ j, ∫ x, ‖localizedGradient (χ j) u Du i x‖ ^ 2) =
      (∫ x, ‖Du i x‖ ^ 2) +
      ∫ x, (∑ j, (testPartial (χ j) i x) ^ 2) * ‖u x‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun j _ => (hloc j).kinetic_integrable i)]
    simp_rw [localization_gradient_identity hχ hpart u Du i]
    exact integral_add (hu.kinetic_integrable i) (herr i)
  simp only [kinetic]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, mul_add]

end IMS

/-! ## Localization on the complete distributional form domain

This section uses the dimension-polymorphic closed weak-gradient graph from
`HFSobolev`. In particular it applies to the one-electron space ℝ³. The
coordinate cardinality is the physical dimension; there is no finite orbital
basis or finite-dimensional approximation of the wavefunction space.
-/

namespace Distributional

open Research.HFSobolev

variable {ι : Type*} [Fintype ι]

/-- The actual distributional product gradient in any finite spatial dimension. -/
def productGradient (χ : Space ι → ℝ) (u : Space ι → ℂ)
    (Du : ι → Space ι → ℂ) : ι → Space ι → ℂ :=
  fun i x => χ x • Du i x + testDerivative ι χ i x • u x

private theorem bounded_smul_memLp {χ : Space ι → ℝ}
    (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    {u : Space ι → ℂ} (hu : MemLp u 2 volume) :
    MemLp (fun x => χ x • u x) 2 volume := by
  have ht : MemLp χ ∞ volume :=
    memLp_top_of_bound hχ.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact hu.smul ht

private theorem pairing_integrable {u : Space ι → ℂ}
    (hu : MemLp u 2 volume) {φ : Space ι → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • u x) volume :=
  memLp_one_iff_integrable.mp
    (hu.smul (hφ.memLp_of_hasCompactSupport hc : MemLp φ 2 volume))

private theorem testDerivative_mul {χ φ : Space ι → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (i : ι) (x : Space ι) :
    testDerivative ι (fun y => χ y * φ y) i x =
      χ x * testDerivative ι φ i x + φ x * testDerivative ι χ i x := by
  unfold testDerivative
  rw [fderiv_fun_mul ((hχ.differentiable (by simp)).differentiableAt)
    ((hφ.differentiable (by simp)).differentiableAt)]
  simp

/-- The multiplication theorem for genuine distributional H¹ data. All L²
and integration-by-parts conclusions are proved, not supplied as hypotheses. -/
theorem smooth_bounded_mul
    {u : Space ι → ℂ} {Du : ι → Space ι → ℂ}
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hw : HasWeakGradient ι u Du)
    {χ : Space ι → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    {D : ι → ℝ} (hD : ∀ i x, ‖testDerivative ι χ i x‖ ≤ D i) :
    MemLp (fun x => χ x • u x) 2 volume ∧
    (∀ i, MemLp (productGradient χ u Du i) 2 volume) ∧
    HasWeakGradient ι (fun x => χ x • u x) (productGradient χ u Du) := by
  have hχu := bounded_smul_memLp hχ.continuous hC hu
  have hχDu (i : ι) := bounded_smul_memLp hχ.continuous hC (hDu i)
  have hdχ (i : ι) : Continuous (testDerivative ι χ i) :=
    hχ.continuous_fderiv (by simp) |>.clm_apply continuous_const
  have hdχu (i : ι) := bounded_smul_memLp (hdχ i) (hD i) hu
  refine ⟨hχu, fun i => (hχDu i).add (hdχu i), ?_⟩
  intro φ hφ hc i
  let htest : TestFunction ι := ⟨φ, hφ, hc⟩
  have hi₁ := pairing_integrable hχu (partial_continuous ι htest i)
    (partial_hasCompactSupport ι htest i)
  have hi₂ := pairing_integrable (hdχu i) hφ.continuous hc
  have hi₃ := pairing_integrable (hχDu i) hφ.continuous hc
  have hweak := hw (fun x => χ x * φ x) (hχ.mul hφ) hc.mul_left i
  have hleft : (fun x => testDerivative ι (fun y => χ y * φ y) i x • u x) =
      (fun x => testDerivative ι φ i x • (χ x • u x) +
        φ x • (testDerivative ι χ i x • u x)) := by
    funext x
    rw [testDerivative_mul hχ hφ]
    simp only [add_smul, mul_smul]
    rw [smul_comm (χ x) (testDerivative ι φ i x)]
  have hright : (fun x => (χ x * φ x) • Du i x) =
      (fun x => φ x • (χ x • Du i x)) := by
    funext x
    rw [mul_smul, smul_comm]
  rw [hleft, hright, integral_add hi₁ hi₂] at hweak
  simp only [productGradient, smul_add]
  rw [integral_add hi₃ hi₂]
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = ((∫ x, testDerivative ι φ i x • (χ x • u x)) +
        ∫ x, φ x • (testDerivative ι χ i x • u x)) +
        ∫ x, φ x • (χ x • Du i x) := by abel
    _ = 0 := by rw [hweak]; simp

/-- A smooth multiplier acts on the complete, actual weak H¹ form domain. -/
def smoothMul (χ : Space ι → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (C : ℝ) (hC : ∀ x, ‖χ x‖ ≤ C)
    (D : ι → ℝ) (hD : ∀ i x, ‖testDerivative ι χ i x‖ ≤ D i)
    (u : FormDomain ι) : FormDomain ι := by
  let h := smooth_bounded_mul (Lp.memLp (physical ι u))
    (fun i => Lp.memLp (gradient ι i u)) (formDomain_hasWeakGradient ι u) hχ hC hD
  exact ofWeakGradient ι (fun x => χ x • physical ι u x)
    (productGradient χ (physical ι u) (fun i => gradient ι i u)) h.1 h.2.1 h.2.2

/-- The multiplier's physical representative is the pointwise product almost
 everywhere, as required by the actual L² quotient space. -/
theorem smoothMul_physical (χ : Space ι → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (C : ℝ) (hC : ∀ x, ‖χ x‖ ≤ C)
    (D : ι → ℝ) (hD : ∀ i x, ‖testDerivative ι χ i x‖ ≤ D i)
    (u : FormDomain ι) :
    physical ι (smoothMul χ hχ C hC D hD u) =ᵐ[volume]
      fun x => χ x • physical ι u x := by
  simp only [smoothMul, physical_ofWeakGradient]
  exact MemLp.coeFn_toLp _

/-- The multiplier's weak gradient is the genuine distributional product
 gradient almost everywhere. -/
theorem smoothMul_gradient (χ : Space ι → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (C : ℝ) (hC : ∀ x, ‖χ x‖ ≤ C)
    (D : ι → ℝ) (hD : ∀ i x, ‖testDerivative ι χ i x‖ ≤ D i)
    (u : FormDomain ι) (i : ι) :
    gradient ι i (smoothMul χ hχ C hC D hD u) =ᵐ[volume]
      productGradient χ (physical ι u) (fun k => gradient ι k u) i := by
  simp only [smoothMul, gradient_ofWeakGradient]
  exact MemLp.coeFn_toLp _

section GenericIMS

open RealInnerProductSpace InnerProductSpace

variable {J : Type*} [Fintype J]

/-- The actual kinetic form on coordinate gradients. -/
def gradientKinetic (Du : ι → Space ι → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∫ x, ‖Du i x‖ ^ 2

private theorem squarePartition_derivative_zero
    {χ : J → Space ι → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hpart : ∀ x, ∑ j, (χ j x) ^ 2 = 1) (i : ι) (x : Space ι) :
    ∑ j, χ j x * testDerivative ι (χ j) i x = 0 := by
  have hf : (fun y => ∑ j, (χ j y) ^ 2) = (fun _ => (1 : ℝ)) := funext hpart
  have hd : testDerivative ι (fun y => ∑ j, (χ j y) ^ 2) i x =
      ∑ j, 2 * (χ j x * testDerivative ι (χ j) i x) := by
    simp only [pow_two]
    unfold testDerivative
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun j y => χ j y * χ j y) (fun j _ =>
      ((hχ j).differentiable (by simp)).differentiableAt.mul
        ((hχ j).differentiable (by simp)).differentiableAt)]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change testDerivative ι (fun y => χ j y * χ j y) i x = _
    rw [testDerivative_mul (hχ j) (hχ j)]
    simp only [testDerivative]
    ring
  have hz : testDerivative ι (fun y => ∑ j, (χ j y) ^ 2) i x = 0 := by
    rw [hf]
    simp [testDerivative]
  rw [hd, ← Finset.mul_sum] at hz
  linarith

private theorem productGradient_square_sum
    {χ : J → Space ι → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hpart : ∀ x, ∑ j, (χ j x) ^ 2 = 1)
    (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (i : ι) (x : Space ι) :
    ∑ j, ‖productGradient (χ j) u Du i x‖ ^ 2 =
      ‖Du i x‖ ^ 2 + (∑ j, (testDerivative ι (χ j) i x) ^ 2) * ‖u x‖ ^ 2 := by
  have hc := squarePartition_derivative_zero hχ hpart i x
  have hone (j : J) : ‖productGradient (χ j) u Du i x‖ ^ 2 =
      (χ j x) ^ 2 * ‖Du i x‖ ^ 2 +
      (χ j x * testDerivative ι (χ j) i x) * (2 * ⟪Du i x, u x⟫_ℝ) +
      (testDerivative ι (χ j) i x) ^ 2 * ‖u x‖ ^ 2 := by
    simp only [productGradient, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hone, Finset.sum_add_distrib, ← Finset.sum_mul, hpart x, hc]
  ring

private theorem partition_error_integrable
    {u : Space ι → ℂ} (hu : MemLp u 2 volume)
    {χ : J → Space ι → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    {D : J → ι → ℝ} (hD : ∀ j i x, ‖testDerivative ι (χ j) i x‖ ≤ D j i)
    (i : ι) :
    Integrable (fun x => (∑ j, (testDerivative ι (χ j) i x) ^ 2) * ‖u x‖ ^ 2)
      volume := by
  have hj (j : J) : Integrable
      (fun x => (testDerivative ι (χ j) i x) ^ 2 * ‖u x‖ ^ 2) volume := by
    have hc : Continuous (testDerivative ι (χ j) i) :=
      (hχ j).continuous_fderiv (by simp) |>.clm_apply continuous_const
    have hm := bounded_smul_memLp hc (hD j i) hu
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hi
  simpa only [Finset.sum_mul] using integrable_finset_sum Finset.univ (fun j _ => hj j)

/-- IMS localization on genuine complex distributional H¹ in any finite
spatial dimension, including the one-electron ℝ³ space. Every local state
and derivative is square integrable, obeys the distributional product rule,
and all correction integrals are finite. -/
theorem kinetic_IMS
    {u : Space ι → ℂ} {Du : ι → Space ι → ℂ}
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hw : HasWeakGradient ι u Du)
    {χ : J → Space ι → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j))
    (hpart : ∀ x, ∑ j, (χ j x) ^ 2 = 1)
    {D : J → ι → ℝ} (hD : ∀ j i x, ‖testDerivative ι (χ j) i x‖ ≤ D j i) :
    (∀ j, MemLp (fun x => χ j x • u x) 2 volume ∧
      (∀ i, MemLp (productGradient (χ j) u Du i) 2 volume) ∧
      HasWeakGradient ι (fun x => χ j x • u x) (productGradient (χ j) u Du)) ∧
    (∀ i, Integrable
      (fun x => (∑ j, (testDerivative ι (χ j) i x) ^ 2) * ‖u x‖ ^ 2) volume) ∧
    (∑ j, gradientKinetic (productGradient (χ j) u Du)) = gradientKinetic Du +
      (1 / 2 : ℝ) * ∑ i, ∫ x,
        (∑ j, (testDerivative ι (χ j) i x) ^ 2) * ‖u x‖ ^ 2 := by
  have hC (j : J) (x : Space ι) : ‖χ j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    calc
      (χ j x) ^ 2 ≤ ∑ k, (χ k x) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (χ k x)) (Finset.mem_univ j)
      _ = 1 := hpart x
  have hloc (j : J) := smooth_bounded_mul hu hDu hw (hχ j) (hC j) (hD j)
  have herr (i : ι) := partition_error_integrable hu hχ hD i
  refine ⟨hloc, herr, ?_⟩
  have hi (i : ι) :
      (∑ j, ∫ x, ‖productGradient (χ j) u Du i x‖ ^ 2) =
      (∫ x, ‖Du i x‖ ^ 2) +
      ∫ x, (∑ j, (testDerivative ι (χ j) i x) ^ 2) * ‖u x‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun j _ =>
      ((hloc j).2.1 i).integrable_norm_pow (by norm_num))]
    simp_rw [productGradient_square_sum hχ hpart u Du i]
    exact integral_add ((hDu i).integrable_norm_pow (by norm_num)) (herr i)
  simp only [gradientKinetic]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, mul_add]

end GenericIMS

end Distributional

end Research.HFLocalization
