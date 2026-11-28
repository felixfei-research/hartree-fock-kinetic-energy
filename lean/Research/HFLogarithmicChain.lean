import Research.HFSobolevComposition

/-!
# Actual reciprocal and logarithmic H¹ test functions

The radial scalar functions are obtained by smooth regularization of the
complex modulus and strong convergence in the complete weak derivative graph.
-/

noncomputable section

namespace Research.HFLogarithmicChain

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFDiamagnetic Research.HFSobolevComposition
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

def radius (δ : ℝ) (z : ℂ) : ℝ := (regularize δ z).re

theorem radius_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 ≤ radius δ z := by
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖z‖) : δ ^ 2 ≤ ‖z‖ ^ 2 + δ ^ 2)
  rw [Real.sqrt_sq hδ.le] at h
  simpa only [radius, regularize, Complex.ofReal_re, sub_nonneg] using h

theorem radius_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (radius δ) :=
  Complex.reCLM.contDiff.comp (regularize_contDiff hδ)

theorem radius_zero {δ : ℝ} (hδ : 0 < δ) : radius δ 0 = 0 := by
  simp only [radius, regularize_zero hδ, Complex.zero_re]

theorem radius_hasFDerivAt {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    HasFDerivAt (radius δ) (Complex.reCLM.comp (regularDerivative δ z)) z :=
  Complex.reCLM.hasFDerivAt.comp z (regularize_hasFDerivAt hδ z)

theorem radius_tendsto (z : ℂ) :
    Tendsto (fun n => radius (regularParameter n) z) atTop (𝓝 ‖z‖) := by
  simpa only [radius, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp (regularize_tendsto z)

theorem real_project_regularDerivative (δ : ℝ) (z : ℂ) :
    Complex.ofRealCLM.comp (Complex.reCLM.comp (regularDerivative δ z)) = regularDerivative δ z := by
  ext v
  simp [regularDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply, Complex.real_smul]

def reciprocalSmooth (η δ : ℝ) (z : ℂ) : ℂ :=
  ((η + radius δ z)⁻¹ - η⁻¹ : ℝ)

def logarithmSmooth (η δ : ℝ) (z : ℂ) : ℂ :=
  (Real.log (η + radius δ z) - Real.log η : ℝ)

theorem denominator_pos {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (z : ℂ) :
    0 < η + radius δ z := add_pos_of_pos_of_nonneg hη (radius_nonneg hδ z)

theorem reciprocalSmooth_contDiff {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (reciprocalSmooth η δ) :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.add (radius_contDiff hδ)).inv (fun z => (denominator_pos hη hδ z).ne')).sub contDiff_const)

theorem logarithmSmooth_contDiff {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (logarithmSmooth η δ) :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.add (radius_contDiff hδ)).log (fun z => (denominator_pos hη hδ z).ne')).sub contDiff_const)

theorem reciprocalSmooth_zero {η δ : ℝ} (hδ : 0 < δ) : reciprocalSmooth η δ 0 = 0 := by
  simp only [reciprocalSmooth, radius_zero hδ, add_zero, sub_self, Complex.ofReal_zero]

theorem logarithmSmooth_zero {η δ : ℝ} (hδ : 0 < δ) : logarithmSmooth η δ 0 = 0 := by
  simp only [logarithmSmooth, radius_zero hδ, add_zero, sub_self, Complex.ofReal_zero]

theorem reciprocalSmooth_hasFDerivAt {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (z : ℂ) :
    HasFDerivAt (reciprocalSmooth η δ)
      (-((η + radius δ z) ^ 2)⁻¹ • regularDerivative δ z) z := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    (((hasDerivAt_inv (denominator_pos hη hδ z).ne').comp_hasFDerivAt z
      ((radius_hasFDerivAt hδ z).const_add η)).sub_const η⁻¹)
  simpa only [ContinuousLinearMap.comp_smul, real_project_regularDerivative] using h

theorem logarithmSmooth_hasFDerivAt {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (z : ℂ) :
    HasFDerivAt (logarithmSmooth η δ)
      ((η + radius δ z)⁻¹ • regularDerivative δ z) z := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    ((((radius_hasFDerivAt hδ z).const_add η).log (denominator_pos hη hδ z).ne').sub_const (Real.log η))
  simpa only [ContinuousLinearMap.comp_smul, real_project_regularDerivative] using h

theorem reciprocalSmooth_fderiv_bound {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (z : ℂ) :
    ‖fderiv ℝ (reciprocalSmooth η δ) z‖ ≤ (η ^ 2)⁻¹ := by
  rw [(reciprocalSmooth_hasFDerivAt hη hδ z).fderiv, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hden := denominator_pos hη hδ z
  have hi : ((η + radius δ z) ^ 2)⁻¹ ≤ (η ^ 2)⁻¹ :=
    (inv_le_inv₀ (sq_pos_of_pos hden) (sq_pos_of_pos hη)).mpr
      (pow_le_pow_left₀ hη.le (le_add_of_nonneg_right (radius_nonneg hδ z)) 2)
  exact (mul_le_mul_of_nonneg_left (regularDerivative_norm_le hδ z)
    (inv_nonneg.mpr (sq_nonneg _))).trans (by simpa only [mul_one] using hi)

theorem logarithmSmooth_fderiv_bound {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (z : ℂ) :
    ‖fderiv ℝ (logarithmSmooth η δ) z‖ ≤ η⁻¹ := by
  rw [(logarithmSmooth_hasFDerivAt hη hδ z).fderiv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (denominator_pos hη hδ z).le)]
  have hi : (η + radius δ z)⁻¹ ≤ η⁻¹ :=
    (inv_le_inv₀ (denominator_pos hη hδ z) hη).mpr (le_add_of_nonneg_right (radius_nonneg hδ z))
  exact (mul_le_mul_of_nonneg_left (regularDerivative_norm_le hδ z)
    (inv_nonneg.mpr (denominator_pos hη hδ z).le)).trans (by simpa only [mul_one] using hi)

def reciprocalValue (η : ℝ) (z : ℂ) : ℂ := ((η + ‖z‖)⁻¹ - η⁻¹ : ℝ)
def logarithmValue (η : ℝ) (z : ℂ) : ℂ := (Real.log (η + ‖z‖) - Real.log η : ℝ)
def reciprocalDerivative (η : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (-((η + ‖z‖) ^ 2)⁻¹) • modulusDerivative z
def logarithmDerivative (η : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (η + ‖z‖)⁻¹ • modulusDerivative z

def reciprocalApproximation (η : ℝ) (hη : 0 < η) : CompositionApproximation where
  value := reciprocalValue η
  derivative := reciprocalDerivative η
  approx n := reciprocalSmooth η (regularParameter n)
  smooth n := reciprocalSmooth_contDiff hη (regularParameter_pos n)
  zero n := reciprocalSmooth_zero (regularParameter_pos n)
  bound := (η ^ 2)⁻¹
  bound_pos := inv_pos.mpr (sq_pos_of_pos hη)
  derivative_bound n := reciprocalSmooth_fderiv_bound hη (regularParameter_pos n)
  value_limit z := by
    have ht := (((radius_tendsto z).const_add η).inv₀ (add_pos_of_pos_of_nonneg hη (norm_nonneg z)).ne').sub_const η⁻¹
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  derivative_limit z := by
    have ht := ((((radius_tendsto z).const_add η).pow 2).inv₀
      (pow_ne_zero 2 (add_pos_of_pos_of_nonneg hη (norm_nonneg z)).ne')).neg
    simpa only [fun n => (reciprocalSmooth_hasFDerivAt hη (regularParameter_pos n) z).fderiv] using
      ht.smul (regularDerivative_tendsto z)

def logarithmApproximation (η : ℝ) (hη : 0 < η) : CompositionApproximation where
  value := logarithmValue η
  derivative := logarithmDerivative η
  approx n := logarithmSmooth η (regularParameter n)
  smooth n := logarithmSmooth_contDiff hη (regularParameter_pos n)
  zero n := logarithmSmooth_zero (regularParameter_pos n)
  bound := η⁻¹
  bound_pos := inv_pos.mpr hη
  derivative_bound n := logarithmSmooth_fderiv_bound hη (regularParameter_pos n)
  value_limit z := by
    have ht := (((radius_tendsto z).const_add η).log
      (add_pos_of_pos_of_nonneg hη (norm_nonneg z)).ne').sub_const (Real.log η)
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  derivative_limit z := by
    have ht := ((radius_tendsto z).const_add η).inv₀ (add_pos_of_pos_of_nonneg hη (norm_nonneg z)).ne'
    simpa only [fun n => (logarithmSmooth_hasFDerivAt hη (regularParameter_pos n) z).fderiv] using
      ht.smul (regularDerivative_tendsto z)

variable (ι : Type*) [Fintype ι]

def reciprocalDomain (η : ℝ) (hη : 0 < η) (u : FormDomain ι) : FormDomain ι :=
  CompositionApproximation.domain ι (reciprocalApproximation η hη) u

def logarithmDomain (η : ℝ) (hη : 0 < η) (u : FormDomain ι) : FormDomain ι :=
  CompositionApproximation.domain ι (logarithmApproximation η hη) u

theorem reciprocalDomain_physical (η : ℝ) (hη : 0 < η) (u : FormDomain ι) :
    physical ι (reciprocalDomain ι η hη u) =ᵐ[volume]
      fun x => ((η + ‖physical ι u x‖)⁻¹ - η⁻¹ : ℝ) :=
  CompositionApproximation.domain_physical ι (reciprocalApproximation η hη) u

theorem reciprocalDomain_gradient (η : ℝ) (hη : 0 < η) (u : FormDomain ι) (i : ι) :
    gradient ι i (reciprocalDomain ι η hη u) =ᵐ[volume]
      fun x => -((η + ‖physical ι u x‖) ^ 2)⁻¹ •
        modulusDerivative (physical ι u x) (gradient ι i u x) :=
  CompositionApproximation.domain_gradient ι (reciprocalApproximation η hη) u i

theorem logarithmDomain_physical (η : ℝ) (hη : 0 < η) (u : FormDomain ι) :
    physical ι (logarithmDomain ι η hη u) =ᵐ[volume]
      fun x => (Real.log (η + ‖physical ι u x‖) - Real.log η : ℝ) :=
  CompositionApproximation.domain_physical ι (logarithmApproximation η hη) u

theorem logarithmDomain_gradient (η : ℝ) (hη : 0 < η) (u : FormDomain ι) (i : ι) :
    gradient ι i (logarithmDomain ι η hη u) =ᵐ[volume]
      fun x => (η + ‖physical ι u x‖)⁻¹ •
        modulusDerivative (physical ι u x) (gradient ι i u x) :=
  CompositionApproximation.domain_gradient ι (logarithmApproximation η hη) u i

end Research.HFLogarithmicChain
