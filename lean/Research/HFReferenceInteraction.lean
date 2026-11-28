import Research.HFExactPhysicalSpace
import Research.HFClosedShellResponse

/-!
# Common physical reference and normalized singlet trials

Both optimizing models use the same actual two-electron Coulomb reference.
All trial states are elements of the original full fermionic H¹ class.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFReferenceInteraction

open Research.HFSobolev Research.HFWedgeDomain Research.HFSlaterDomain
open Research.HFDoubleExcitation Research.HFClosedShellResponse
open Research.HFExactPhysicalSpace
open scoped InnerProductSpace BigOperators Topology

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev TwoDomain := Research.HFWedgeDomain.TwoDomain
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain
abbrev SpinIndex := Research.HFExactPhysicalSpace.SpinIndex
abbrev Position := Research.HFDilation.Position
abbrev Coord := Research.HFDilation.Coord

local instance : NormedAddCommGroup SpinDomain := inferInstance
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedSpace ℂ SpinDomain := inferInstance
local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance

theorem closedSpin_coefficient (u : OneDomain) (st : SpinIndex) :
    closedSpin u st = singletCoefficient st • tensorDomain u u := by
  rcases st with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [closedSpin, singletCoefficient, singletScale, HFCoulombMixing.halfAmplitude,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem closedSpin_fermionic (u : OneDomain) : closedSpin u ∈ fermionicSpace := by
  rw [mem_fermionicSpace]
  intro st
  simp only [closedSpin_coefficient, map_smul, map_neg, singletCoefficient_swap,
    tensorDomain_physical, Research.HFTensorSpectral.swapL2_tensor, neg_smul, add_neg_cancel]

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → Position}

theorem groundSpin_eq_closedSpin (r : HFVirtualSpace.GroundReference s Z A) :
    groundSpin r = closedSpin r.orbital := by
  funext st
  rw [closedSpin_coefficient]
  rfl

theorem reference_repulsion (r : HFVirtualSpace.GroundReference s Z A) :
    HFExactResponse.CoulombModel.spinRepulsionForm (groundSpin r) (groundSpin r) =
      HFPhysicalMinimum.referenceInteraction r := by
  rw [groundSpin_eq_closedSpin, closedSpin_repulsion]
  exact (HFClosedShellResponse.physicalQuartic_closed r.orbital).symm

def normalizedSpin (u : OneDomain) : SpinDomain := (orbitalMass u)⁻¹ • closedSpin u

theorem normalizedSpin_fermionic (u : OneDomain) : normalizedSpin u ∈ fermionicSpace := by
  rw [normalizedSpin, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact fermionicSpace.smul_mem _ (closedSpin_fermionic u)

theorem closedSpin_physical_mass (u : OneDomain) :
    ‖spinPhysical (closedSpin u)‖ ^ 2 = orbitalMass u ^ 2 := by
  rw [spinPhysical_norm_sq, closedSpin_mass]
  dsimp only [orbitalMass]
  ring

theorem normalizedSpin_mass (u : OneDomain) (hu : physical (Fin 3) u ≠ 0) :
    ‖spinPhysical (normalizedSpin u)‖ ^ 2 = 1 := by
  change ‖(spinPhysical.restrictScalars ℝ) ((orbitalMass u)⁻¹ • closedSpin u)‖ ^ 2 = 1
  rw [map_smul, norm_smul, ContinuousLinearMap.coe_restrictScalars',
    mul_pow, Real.norm_eq_abs, sq_abs, closedSpin_physical_mass]
  rw [inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (orbitalMass_pos u hu).ne')

theorem normalizedSpin_free (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : OneDomain) :
    spinFreeForm s Z A (normalizedSpin u) (normalizedSpin u) =
      2 * HFCoulombOperator.coulombForm s Z A u u / orbitalMass u := by
  simp only [normalizedSpin, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    spinFreeForm_apply, closedSpin_form, double_free_energy]
  change (orbitalMass u)⁻¹ * ((orbitalMass u)⁻¹ *
    (2 * HFCoulombOperator.coulombForm s Z A u u * orbitalMass u)) = _
  by_cases h : orbitalMass u = 0
  · simp [h]
  · field_simp

theorem normalizedSpin_repulsion (u : OneDomain) :
    HFExactResponse.CoulombModel.spinRepulsionForm (normalizedSpin u) (normalizedSpin u) =
      HFCoulombMixing.coupling u u / orbitalMass u ^ 2 := by
  simp only [normalizedSpin, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    closedSpin_repulsion, div_eq_mul_inv]
  ring

theorem normalizedSpin_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (u : OneDomain) :
    spinFreeForm s Z A (normalizedSpin u) (normalizedSpin u) +
      lam * HFExactResponse.CoulombModel.spinRepulsionForm (normalizedSpin u) (normalizedSpin u) =
        closedEnergy s Z A lam u := by
  rw [normalizedSpin_free, normalizedSpin_repulsion, closedEnergy]
  ring

end Research.HFReferenceInteraction
