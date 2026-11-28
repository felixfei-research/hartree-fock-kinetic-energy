import Research.HFPhysicalTrial

/-!
# First-order cancellations for the actual normalized HF trial

All cross quantities are actual physical forms. Their differentiability and
vanishing first-order terms are proved from the true Coulomb ground equation.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTrialResponse

open Filter
open Research.HFSobolev Research.HFWedgeDomain Research.HFDoubleExcitation
open Research.HFReferenceInteraction Research.HFPhysicalTrial Research.HFProductResponse
open Research.HFClosedShellResponse Research.HFExactPhysicalSpace
open scoped InnerProductSpace BigOperators Topology

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev Position := Research.HFDilation.Position
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain

local instance : NormedAddCommGroup OneDomain := inferInstance
local instance : InnerProductSpace ℝ OneDomain := InnerProductSpace.rclikeToReal ℂ OneDomain
local instance : NormedSpace ℝ OneDomain := inferInstance
local instance : NormedAddCommGroup (OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (OneDomain →L[ℝ] OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (OneDomain →L[ℝ] OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup SpinDomain := inferInstance
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N]

def massCross (u v : OneDomain) : ℝ := spinMassReal (normalizedSpin u) (closedSpin v)
def freeCross (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : OneDomain) : ℝ :=
  spinFreeForm s Z A (normalizedSpin u) (closedSpin v)
def repulsionCross (u v : OneDomain) : ℝ :=
  HFExactResponse.CoulombModel.spinRepulsionForm (normalizedSpin u) (closedSpin v)

theorem massCross_eq (u v : OneDomain) : massCross u v =
    HFTwoElectronOperator.massForm (tensorDomain u u) (tensorDomain v v) / orbitalMass u := by
  rw [massCross, normalizedSpin, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, spinMassReal_apply, closedSpin_form]
  ring

theorem freeCross_eq (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : OneDomain) :
    freeCross s Z A u v =
      HFTwoElectronOperator.coulombForm s 0 Z A (tensorDomain u u) (tensorDomain v v) / orbitalMass u := by
  rw [freeCross, normalizedSpin, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, spinFreeForm_apply, closedSpin_form]
  ring

theorem repulsionCross_eq (u v : OneDomain) :
    repulsionCross u v = HFCoulombMixing.coupling u v / orbitalMass u := by
  rw [repulsionCross, normalizedSpin, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul, closedSpin_repulsion]
  ring

theorem orbitalMass_analytic (w : ℝ → OneDomain) (hw : ContDiffAt ℝ ⊤ w 0) :
    ContDiffAt ℝ ⊤ (fun t => orbitalMass (w t)) 0 := by
  have h := (HFCoulombOperator.massForm.contDiff.contDiffAt.comp 0 hw).clm_apply hw
  simpa only [Function.comp_def, HFCoulombOperator.massForm_diagonal,
    HFFormExtension.massSquared, orbitalMass] using h

theorem coupling_analytic (w : ℝ → OneDomain) (hw : ContDiffAt ℝ ⊤ w 0) (v : OneDomain) :
    ContDiffAt ℝ ⊤ (fun t => HFCoulombMixing.coupling (w t) v) 0 := by
  have hc : ContDiffAt ℝ ⊤ (fun _ : ℝ => v) 0 := contDiffAt_const
  have h := (((HFCoulombInteraction.realInteractionCurried 0).contDiff.contDiffAt.comp 0 hw).clm_apply
    hc).clm_apply hw
  have hh := h.clm_apply hc
  simpa only [Function.comp_def, HFCoulombInteraction.realInteractionCurried_apply,
    HFCoulombMixing.coupling] using hh

private theorem zero_quotient_derivative {f g : ℝ → ℝ}
    (hf : HasDerivAt f 0 0) (hf0 : f 0 = 0) (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    HasDerivAt (fun t => f t / g t) 0 0 := by
  have h := hf.div hg.hasDerivAt hg0
  simpa only [hf0, zero_mul, mul_zero, sub_zero, zero_div] using h

variable {s : ℝ} {Z : N → ℝ} {A : N → Position}

/-- A normalized moving physical HF singlet has zero mass cross derivative
against a fixed orthogonal double excitation. -/
theorem massCross_first_zero (r : HFVirtualSpace.GroundReference s Z A)
    (w : ℝ → OneDomain) (hw : ContDiffAt ℝ ⊤ w 0) (hw0 : w 0 = r.orbital)
    (v : OneDomain) (hv : HFVirtualSpace.massOverlap r.orbital v = 0) :
    massCross (w 0) v = 0 ∧ HasDerivAt (fun t => massCross (w t) v) 0 0 := by
  have h0 : HFTwoElectronOperator.massForm (tensorDomain (w 0) (w 0)) (tensorDomain v v) = 0 := by
    rw [double_mass_cross, hw0, hv, zero_pow (by decide : 2 ≠ 0), Complex.zero_re]
  have hmass : orbitalMass (w 0) = 1 := by rw [hw0]; exact r.physical_norm_sq
  have hder := moving_double_mass_first_zero w (hw.differentiableAt (by norm_num)) v (hw0 ▸ hv)
  have hd := zero_quotient_derivative hder h0 ((orbitalMass_analytic w hw).differentiableAt (by norm_num))
    (by rw [hmass]; norm_num)
  refine ⟨by rw [massCross_eq, h0, zero_div], ?_⟩
  simpa only [massCross_eq] using hd

/-- The complete nuclear and kinetic cross derivative vanishes for the true
Coulomb reference, including all complex orbital variations. -/
theorem freeCross_first_zero (r : HFVirtualSpace.GroundReference s Z A)
    (w : ℝ → OneDomain) (hw : ContDiffAt ℝ ⊤ w 0) (hw0 : w 0 = r.orbital)
    (v : OneDomain) (hv : HFVirtualSpace.massOverlap r.orbital v = 0) :
    freeCross s Z A (w 0) v = 0 ∧ HasDerivAt (fun t => freeCross s Z A (w t) v) 0 0 := by
  have h0 : HFTwoElectronOperator.coulombForm s 0 Z A
      (tensorDomain (w 0) (w 0)) (tensorDomain v v) = 0 := by
    rw [hw0]
    exact double_free_cross_zero s Z A r.orbital v hv
  have hmass : orbitalMass (w 0) = 1 := by rw [hw0]; exact r.physical_norm_sq
  have hder := moving_double_free_first_zero r w (hw.differentiableAt (by norm_num)) hw0 v hv
  have hd := zero_quotient_derivative hder h0 ((orbitalMass_analytic w hw).differentiableAt (by norm_num))
    (by rw [hmass]; norm_num)
  refine ⟨by rw [freeCross_eq, h0, zero_div], ?_⟩
  simpa only [freeCross_eq] using hd

theorem repulsionCross_continuous (r : HFVirtualSpace.GroundReference s Z A)
    (w : ℝ → OneDomain) (hw : ContDiffAt ℝ ⊤ w 0) (hw0 : w 0 = r.orbital) (v : OneDomain) :
    ContinuousAt (fun t => repulsionCross (w t) v) 0 := by
  have hmass : orbitalMass (w 0) = 1 := by rw [hw0]; exact r.physical_norm_sq
  have h := (coupling_analytic w hw v).continuousAt.div (orbitalMass_analytic w hw).continuousAt
    (by rw [hmass]; norm_num)
  simpa only [repulsionCross_eq] using h

theorem repulsionCross_reference (r : HFVirtualSpace.GroundReference s Z A) (v : OneDomain) :
    repulsionCross r.orbital v = HFCoulombMixing.coupling r.orbital v := by
  rw [repulsionCross_eq, show orbitalMass r.orbital = 1 from r.physical_norm_sq, div_one]

end Research.HFTrialResponse
