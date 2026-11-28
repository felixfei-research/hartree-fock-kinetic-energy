import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# The complete distributional H¹ domain on Euclidean space

The domain is constructed as the closed graph of weak derivatives in the
Hilbert direct sum of actual Lebesgue L² spaces. The dimension parameter
counts spatial coordinates, not orbital basis vectors.
-/

noncomputable section

namespace Research.HFSobolev

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators ContDiff

variable (ι : Type*) [Fintype ι]

abbrev Space := EuclideanSpace ℝ ι
abbrev Physical := Lp ℂ 2 (volume : Measure (Space ι))
abbrev Jet := PiLp 2 (fun _ : Option ι ↦ Physical ι)

def TestFunction := {φ : Space ι → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

def coordinate (i : ι) : Space ι := by
  classical
  exact EuclideanSpace.single i 1

def testDerivative (φ : Space ι → ℝ) (i : ι) (x : Space ι) : ℝ :=
  fderiv ℝ φ x (coordinate ι i)

theorem partial_continuous (φ : TestFunction ι) (i : ι) :
    Continuous (testDerivative ι φ.1 i) :=
  φ.2.1.continuous_fderiv (by simp) |>.clm_apply continuous_const

theorem partial_hasCompactSupport (φ : TestFunction ι) (i : ι) :
    HasCompactSupport (testDerivative ι φ.1 i) :=
  φ.2.2.fderiv_apply ℝ (coordinate ι i)

def realTestLp (φ : Space ι → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Physical ι :=
  ((Complex.continuous_ofReal.comp hφ).memLp_of_hasCompactSupport
    (hc.comp_left (g := fun r : ℝ ↦ (r : ℂ)) (by simp))).toLp (fun x ↦ (φ x : ℂ))

theorem realTestLp_coe (φ : Space ι → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    realTestLp ι φ hφ hc =ᵐ[volume] fun x ↦ (φ x : ℂ) :=
  MemLp.coeFn_toLp _

theorem realTestLp_inner (φ : Space ι → ℝ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (u : Physical ι) :
    ⟪realTestLp ι φ hφ hc, u⟫_ℂ = ∫ x, φ x • u x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realTestLp_coe ι φ hφ hc] with x hx
  rw [hx]
  simp [Complex.real_smul, mul_comm]

def coordinateProjection (i : Option ι) : Jet ι →L[ℂ] Physical ι :=
  PiLp.proj 2 (fun _ : Option ι ↦ Physical ι) i

def weakConstraint (φ : TestFunction ι) (i : ι) : Jet ι →L[ℂ] ℂ :=
  (innerSL ℂ (realTestLp ι (testDerivative ι φ.1 i)
    (partial_continuous ι φ i) (partial_hasCompactSupport ι φ i))).comp
      (coordinateProjection ι none) +
  (innerSL ℂ (realTestLp ι φ.1 φ.2.1.continuous φ.2.2)).comp
      (coordinateProjection ι (some i))

def weakGraph : Submodule ℂ (Jet ι) :=
  ⨅ φ : TestFunction ι, ⨅ i : ι, LinearMap.ker (weakConstraint ι φ i)

theorem mem_weakGraph (j : Jet ι) :
    j ∈ weakGraph ι ↔ ∀ (φ : TestFunction ι) (i : ι),
      (∫ x, testDerivative ι φ.1 i x • (j none) x) = -∫ x, φ.1 x • (j (some i)) x := by
  simp only [weakGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  apply forall_congr'
  intro φ
  apply forall_congr'
  intro i
  simp only [weakConstraint, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply, coordinateProjection, PiLp.proj_apply]
  rw [realTestLp_inner, realTestLp_inner, eq_neg_iff_add_eq_zero]

theorem weakGraph_isClosed : IsClosed (weakGraph ι : Set (Jet ι)) := by
  simp only [weakGraph, Submodule.coe_iInf]
  exact isClosed_iInter (fun φ ↦ isClosed_iInter (fun i ↦
    isClosed_singleton.preimage (weakConstraint ι φ i).continuous))

abbrev FormDomain := ↥(weakGraph ι)

instance formDomainComplete : CompleteSpace (FormDomain ι) :=
  (weakGraph_isClosed ι).completeSpace_coe

def physical : FormDomain ι →L[ℂ] Physical ι :=
  (coordinateProjection ι none).comp (weakGraph ι).subtypeL

def gradient (i : ι) : FormDomain ι →L[ℂ] Physical ι :=
  (coordinateProjection ι (some i)).comp (weakGraph ι).subtypeL

theorem distribution_equation (u : FormDomain ι) (φ : Space ι → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : ι) :
    (∫ x, testDerivative ι φ i x • physical ι u x) = -∫ x, φ x • gradient ι i u x :=
  (mem_weakGraph ι u.1).mp u.2 ⟨φ, hφ, hc⟩ i

theorem test_pairing_integrable (u : Physical ι) (φ : Space ι → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ φ x • u x) volume := by
  exact memLp_one_iff_integrable.mp
    ((Lp.memLp u).smul (hφ.memLp_of_hasCompactSupport hc : MemLp φ 2 volume))

theorem partial_test_pairing_integrable (u : Physical ι)
    (φ : TestFunction ι) (i : ι) :
    Integrable (fun x ↦ testDerivative ι φ.1 i x • u x) volume :=
  test_pairing_integrable ι u _ (partial_continuous ι φ i) (partial_hasCompactSupport ι φ i)

/-- Weak gradients are unique as actual L² equivalence classes. -/
theorem physical_injective : Function.Injective (physical ι) := by
  intro u v huv
  apply Subtype.ext
  apply PiLp.ext
  intro k
  cases k with
  | none => exact huv
  | some i =>
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (u.1 (some i))).locallyIntegrable (by norm_num))
      ((Lp.memLp (v.1 (some i))).locallyIntegrable (by norm_num))
    intro φ hφ hc
    have hu := distribution_equation ι u φ hφ hc i
    have hv := distribution_equation ι v φ hφ hc i
    rw [huv] at hu
    exact neg_injective (hu.symm.trans hv)

def HasWeakGradient (u : Space ι → ℂ) (Du : ι → Space ι → ℂ) : Prop :=
  ∀ (φ : Space ι → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ i, (∫ x, testDerivative ι φ i x • u x) = -∫ x, φ x • Du i x

theorem formDomain_hasWeakGradient (u : FormDomain ι) :
    HasWeakGradient ι (physical ι u) (fun i ↦ gradient ι i u) :=
  distribution_equation ι u

def jetOf (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume) : Jet ι :=
  WithLp.toLp 2 (fun k ↦ k.elim (hu.toLp u) (fun i ↦ (hDu i).toLp (Du i)))

theorem jetOf_mem_weakGraph (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hw : HasWeakGradient ι u Du) : jetOf ι u Du hu hDu ∈ weakGraph ι := by
  apply (mem_weakGraph ι _).mpr
  intro φ i
  change (∫ x, testDerivative ι φ.1 i x • (hu.toLp u) x) =
    -∫ x, φ.1 x • ((hDu i).toLp (Du i)) x
  have hleft : (∫ x, testDerivative ι φ.1 i x • (hu.toLp u) x) =
      ∫ x, testDerivative ι φ.1 i x • u x := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]
  have hright : (∫ x, φ.1 x • ((hDu i).toLp (Du i)) x) =
      ∫ x, φ.1 x • Du i x := by
    apply integral_congr_ae
    filter_upwards [(hDu i).coeFn_toLp] with x hx
    rw [hx]
  rw [hleft, hright]
  exact hw φ.1 φ.2.1 φ.2.2 i

/-- The constructor accepts exactly square-integrable weak derivatives.
No approximation or pre-existing abstract form-domain structure is supplied. -/
def ofWeakGradient (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hw : HasWeakGradient ι u Du) : FormDomain ι :=
  ⟨jetOf ι u Du hu hDu, jetOf_mem_weakGraph ι u Du hu hDu hw⟩

theorem physical_ofWeakGradient (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hw : HasWeakGradient ι u Du) :
    physical ι (ofWeakGradient ι u Du hu hDu hw) = hu.toLp u := rfl

theorem gradient_ofWeakGradient (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hw : HasWeakGradient ι u Du) (i : ι) :
    gradient ι i (ofWeakGradient ι u Du hu hDu hw) = (hDu i).toLp (Du i) := rfl

theorem physical_norm_sq_eq_integral (u : Physical ι) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have hi : Integrable (fun x ↦ ‖u x‖ ^ 2) volume :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have heq : eLpNorm (fun x ↦ ‖u x‖ ^ 2) 1 volume = (eLpNorm u 2 volume) ^ 2 := by
    simpa [Real.rpow_two, ENNReal.rpow_two] using
      eLpNorm_norm_rpow (p := 1) (μ := volume) u (q := 2) (by norm_num)
  rw [Lp.norm_def, ← ENNReal.toReal_pow, ← heq, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall (fun x ↦ Real.norm_of_nonneg (sq_nonneg _))

/-- The inherited Hilbert norm is the actual L² mass plus coordinate-gradient
kinetic form, with all integrals finite by construction. -/
theorem formDomain_norm_sq (u : FormDomain ι) :
    ‖u‖ ^ 2 = (∫ x, ‖physical ι u x‖ ^ 2) +
      ∑ i, ∫ x, ‖gradient ι i u x‖ ^ 2 := by
  have h : ‖u‖ ^ 2 = ‖physical ι u‖ ^ 2 + ∑ i, ‖gradient ι i u‖ ^ 2 := by
    change ‖u.1‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fintype.sum_option, physical, gradient, coordinateProjection]
  simpa only [physical_norm_sq_eq_integral] using h

def classicalGradient (u : Space ι → ℂ) (i : ι) (x : Space ι) : ℂ :=
  fderiv ℝ u x (coordinate ι i)

theorem classicalGradient_continuous (u : Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (i : ι) : Continuous (classicalGradient ι u i) :=
  hu.continuous_fderiv (by simp) |>.clm_apply continuous_const

theorem classicalGradient_hasCompactSupport (u : Space ι → ℂ)
    (hc : HasCompactSupport u) (i : ι) : HasCompactSupport (classicalGradient ι u i) :=
  hc.fderiv_apply ℝ (coordinate ι i)

theorem classicalGradient_memLp (u : Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (i : ι) :
    MemLp (classicalGradient ι u i) 2 volume :=
  (classicalGradient_continuous ι u hu i).memLp_of_hasCompactSupport
    (classicalGradient_hasCompactSupport ι u hc i)

/-- Classical compactly supported smooth functions have their actual Fréchet
coordinate derivatives as distributional derivatives. -/
theorem smooth_hasWeakGradient (u : Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    HasWeakGradient ι u (classicalGradient ι u) := by
  intro φ hφ hφc i
  have hφ' : Continuous (testDerivative ι φ i) :=
    partial_continuous ι ⟨φ, hφ, hφc⟩ i
  have hu' := classicalGradient_continuous ι u hu i
  have hleft : Integrable (fun x ↦ testDerivative ι φ i x • u x) volume :=
    (hφ'.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left
  have hright : Integrable (fun x ↦ φ x • classicalGradient ι u i x) volume :=
    (hφ.continuous.smul hu').integrable_of_hasCompactSupport hφc.smul_right
  have hprod : Integrable (fun x ↦ φ x • u x) volume :=
    (hφ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_left
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) hleft hright hprod
    (hφ.differentiable (by simp)) (hu.differentiable (by simp))
  exact (neg_eq_iff_eq_neg.mp h.symm)

def ofSmooth (u : Space ι → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    FormDomain ι :=
  ofWeakGradient ι u (classicalGradient ι u)
    (hu.continuous.memLp_of_hasCompactSupport hc)
    (classicalGradient_memLp ι u hu hc) (smooth_hasWeakGradient ι u hu hc)

theorem ofSmooth_physical (u : Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    physical ι (ofSmooth ι u hu hc) =ᵐ[volume] u :=
  MemLp.coeFn_toLp (hu.continuous.memLp_of_hasCompactSupport hc)

theorem ofSmooth_gradient (u : Space ι → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (i : ι) :
    gradient ι i (ofSmooth ι u hu hc) =ᵐ[volume] classicalGradient ι u i :=
  MemLp.coeFn_toLp (classicalGradient_memLp ι u hu hc i)

end Research.HFSobolev
