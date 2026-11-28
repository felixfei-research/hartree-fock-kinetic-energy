import Research.HFDoubleExcitation
import Research.HFClosedShell

/-!
# Product-state response at a true Coulomb reference

The matrix elements are those of the full H¹ forms. Their factorizations
control the double excitation against a moving HF orbital.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFProductResponse

open Research.HFSobolev Research.HFDilation Research.HFSlaterDomain Research.HFWedgeDomain
open Research.HFDoubleExcitation Research.HFTensorSpectral Research.HFVirtualSpace
open scoped InnerProductSpace BigOperators Topology

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev TwoDomain := Research.HFWedgeDomain.TwoDomain
abbrev Position := Research.HFDilation.Position

local instance : NormedAddCommGroup OneDomain := inferInstance
local instance : NormedSpace ℝ OneDomain := inferInstance
local instance : NormedSpace ℂ OneDomain := inferInstance
local instance : NormedAddCommGroup (OneDomain →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (OneDomain →L[ℂ] ℂ) := inferInstance
local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N]

private theorem finite_form_mul_re {I J : Type*} [Fintype I] [Fintype J]
    (t : ℝ) (Z : J → ℝ) (g : I → ℂ) (h : J → ℂ) (m : ℂ) :
    t * (∑ i, (g i * m).re) - ∑ j, Z j * (h j * m).re =
      (((t : ℂ) * (∑ i, g i) - ∑ j, (Z j : ℂ) * h j) * m).re := by
  simp only [sub_mul, Finset.sum_mul, mul_assoc, Complex.sub_re, Complex.re_sum,
    Complex.re_ofReal_mul]

theorem electronForm_tensor_cross_first (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g h k : OneDomain) :
    electronForm s Z A 0 (tensorDomain f g) (tensorDomain h k) =
      (complexCoulomb s Z A f h * ⟪physical (Fin 3) g, physical (Fin 3) k⟫_ℂ).re := by
  have hg (i : Fin 3) :
      HFTwoElectronOperator.pullbackInner (gradient Coord (0, i)) (tensorDomain f g) (tensorDomain h k) =
        (⟪gradient (Fin 3) i f, gradient (Fin 3) i h⟫_ℂ *
          ⟪physical (Fin 3) g, physical (Fin 3) k⟫_ℂ).re := by
    rw [HFTwoElectronOperator.pullbackInner_apply, twoL2_real_inner,
      tensorDomain_gradient_first, tensorDomain_gradient_first, tensor_inner]
  have hn (a : Position) :
      HFTwoElectronOperator.nuclearForm a 0 (tensorDomain f g) (tensorDomain h k) =
        (⟪HFCoulombOperator.weightedMap a f, HFCoulombOperator.weightedMap a h⟫_ℂ *
          ⟪physical (Fin 3) g, physical (Fin 3) k⟫_ℂ).re := by
    rw [HFTwoElectronOperator.nuclearForm, HFTwoElectronOperator.potentialForm,
      HFTwoElectronOperator.pullbackInner_apply, twoL2_real_inner,
      HFSlaterEnergy.weighted_tensor_first, HFSlaterEnergy.weighted_tensor_first, tensor_inner]
  simp only [electronForm, electronGradientForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul, hg, hn, complexCoulomb,
    complexPullback_apply]
  exact finite_form_mul_re (s / 2) Z _ _ _

theorem electronForm_tensor_cross_second (s : ℝ) (Z : N → ℝ) (A : N → Position)
    (f g h k : OneDomain) :
    electronForm s Z A 1 (tensorDomain f g) (tensorDomain h k) =
      (⟪physical (Fin 3) f, physical (Fin 3) h⟫_ℂ * complexCoulomb s Z A g k).re := by
  have hg (i : Fin 3) :
      HFTwoElectronOperator.pullbackInner (gradient Coord (1, i)) (tensorDomain f g) (tensorDomain h k) =
        (⟪gradient (Fin 3) i g, gradient (Fin 3) i k⟫_ℂ *
          ⟪physical (Fin 3) f, physical (Fin 3) h⟫_ℂ).re := by
    rw [HFTwoElectronOperator.pullbackInner_apply, twoL2_real_inner,
      tensorDomain_gradient_second, tensorDomain_gradient_second, tensor_inner, mul_comm]
  have hn (a : Position) :
      HFTwoElectronOperator.nuclearForm a 1 (tensorDomain f g) (tensorDomain h k) =
        (⟪HFCoulombOperator.weightedMap a g, HFCoulombOperator.weightedMap a k⟫_ℂ *
          ⟪physical (Fin 3) f, physical (Fin 3) h⟫_ℂ).re := by
    rw [HFTwoElectronOperator.nuclearForm, HFTwoElectronOperator.potentialForm,
      HFTwoElectronOperator.pullbackInner_apply, twoL2_real_inner,
      HFSlaterEnergy.weighted_tensor_second, HFSlaterEnergy.weighted_tensor_second, tensor_inner, mul_comm]
  rw [mul_comm (⟪physical (Fin 3) f, physical (Fin 3) h⟫_ℂ)]
  simp only [electronForm, electronGradientForm,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul, hg, hn, complexCoulomb,
    complexPullback_apply]
  exact finite_form_mul_re (s / 2) Z _ _ _

theorem double_free_cross (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : OneDomain) :
    HFTwoElectronOperator.coulombForm s 0 Z A (tensorDomain u u) (tensorDomain v v) =
      2 * (complexCoulomb s Z A u v * massOverlap u v).re := by
  rw [freeForm_eq_electron_sum, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    electronForm_tensor_cross_first, electronForm_tensor_cross_second, mul_comm (⟪_, _⟫_ℂ)]
  change (complexCoulomb s Z A u v * massOverlap u v).re +
    (complexCoulomb s Z A u v * massOverlap u v).re = 2 * _
  ring

theorem double_mass_cross (u v : OneDomain) :
    HFTwoElectronOperator.massForm (tensorDomain u u) (tensorDomain v v) =
      (massOverlap u v ^ 2).re := by
  rw [HFTwoElectronOperator.massForm, HFTwoElectronOperator.pullbackInner_apply,
    twoL2_real_inner, tensorDomain_physical, tensorDomain_physical, tensor_inner]
  change (massOverlap u v * massOverlap u v).re = _
  rw [pow_two]

def coulombLeft (s : ℝ) (Z : N → ℝ) (A : N → Position) (v : OneDomain) :
    OneDomain →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((complexCoulomb s Z A v).restrictScalars ℝ)

theorem coulombLeft_apply (s : ℝ) (Z : N → ℝ) (A : N → Position) (v u : OneDomain) :
    coulombLeft s Z A v u = complexCoulomb s Z A u v := by
  have h := shiftedComplex_hermitian s 0 Z A u v
  change starRingEnd ℂ (complexCoulomb s Z A v u) = complexCoulomb s Z A u v
  simpa only [shiftedComplex, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, Complex.ofReal_zero, smul_eq_mul,
    zero_mul, sub_zero] using h

def overlapLeft (v : OneDomain) : OneDomain →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((massOverlap v).restrictScalars ℝ)

theorem overlapLeft_apply (v u : OneDomain) : overlapLeft v u = massOverlap u v :=
  inner_conj_symm (physical (Fin 3) u) (physical (Fin 3) v)

/-- A fixed double excitation has zero first-order free cross pairing
against any differentiable orbital curve through the actual ground. -/
theorem moving_double_free_first_zero
    {s : ℝ} {Z : N → ℝ} {A : N → Position} (r : GroundReference s Z A)
    (w : ℝ → OneDomain) (hw : DifferentiableAt ℝ w 0) (hw0 : w 0 = r.orbital)
    (v : OneDomain) (hv : massOverlap r.orbital v = 0) :
    HasDerivAt (fun lam => HFTwoElectronOperator.coulombForm s 0 Z A
      (tensorDomain (w lam) (w lam)) (tensorDomain v v)) 0 0 := by
  have hq := (coulombLeft s Z A v).hasFDerivAt.comp_hasDerivAt 0 hw.hasDerivAt
  have hm := (overlapLeft v).hasFDerivAt.comp_hasDerivAt 0 hw.hasDerivAt
  have hqm : coulombLeft s Z A v (w 0) = 0 := by
    rw [coulombLeft_apply, hw0]
    have hz := shiftedComplex_ground_zero s r.energy Z A r.orbital r.equation v
    change complexCoulomb s Z A r.orbital v - (r.energy : ℂ) * massOverlap r.orbital v = 0 at hz
    simpa only [hv, mul_zero, sub_zero] using hz
  have hmm : overlapLeft v (w 0) = 0 := by rw [overlapLeft_apply, hw0, hv]
  simp only [Function.comp_def] at hq hm
  have hp := hq.mul hm
  simp only [hqm, hmm, mul_zero, zero_mul, add_zero] at hp
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hp
  have ht := hr.const_mul 2
  simpa only [Function.comp_def, Pi.mul_apply, coulombLeft_apply, overlapLeft_apply,
    Complex.reCLM_apply, Complex.zero_re, mul_zero, double_free_cross] using ht

/-- The mass cross pairing also vanishes to first order, so the physical
trial normalization does not introduce a spurious second-order term. -/
theorem moving_double_mass_first_zero
    (w : ℝ → OneDomain) (hw : DifferentiableAt ℝ w 0) (v : OneDomain)
    (hv : massOverlap (w 0) v = 0) :
    HasDerivAt (fun lam => HFTwoElectronOperator.massForm
      (tensorDomain (w lam) (w lam)) (tensorDomain v v)) 0 0 := by
  have hm := (overlapLeft v).hasFDerivAt.comp_hasDerivAt 0 hw.hasDerivAt
  have hz : overlapLeft v (w 0) = 0 := by rw [overlapLeft_apply, hv]
  simp only [Function.comp_def] at hm
  have hp := hm.mul hm
  simp only [hz, mul_zero, zero_mul, add_zero] at hp
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hp
  simpa only [Function.comp_def, Pi.mul_apply, overlapLeft_apply, Complex.reCLM_apply,
    Complex.zero_re, double_mass_cross, pow_two] using hr

end Research.HFProductResponse
