import Research.HFDoubleExcitation
import Research.HFClosedShell

/-!
# An analytic spatial orbital for the full HF minimum

Closed-shell structure is derived from the unrestricted complex minimizer.
Its analytic graph gives a fixed spatial H¹ branch and an explicit physical
Rayleigh quotient for subsequent double-excitation trials.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFClosedShellResponse

open Research.HFSobolev Research.HFWedgeDomain Research.HFCoulombInteraction
open Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
open Research.HFNonlinear.CoulombModel Research.HFClosedShell Research.HFPhysicalMinimum
open scoped InnerProductSpace BigOperators Matrix Topology

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev Position := Research.HFVirtualSpace.Position

local instance : NormedAddCommGroup OneDomain := inferInstance
local instance : InnerProductSpace ℝ OneDomain := InnerProductSpace.rclikeToReal ℂ OneDomain
local instance : NormedSpace ℝ OneDomain := inferInstance
local instance : NormedAddCommGroup (OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (OneDomain →L[ℝ] OneDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (OneDomain →L[ℝ] OneDomain →L[ℝ] ℝ) := inferInstance

def orbitalMass (w : OneDomain) : ℝ := ‖physical (Fin 3) w‖ ^ 2

def normalizedOrbital (w : OneDomain) : OneDomain := ‖physical (Fin 3) w‖⁻¹ • w

theorem orbitalMass_pos (w : OneDomain) (hw : physical (Fin 3) w ≠ 0) :
    0 < orbitalMass w := sq_pos_of_pos (norm_pos_iff.mpr hw)

theorem normalizedOrbital_mass (w : OneDomain) (hw : physical (Fin 3) w ≠ 0) :
    orbitalMass (normalizedOrbital w) = 1 := by
  have hn := (norm_pos_iff.mpr hw).ne'
  change ‖((physical (Fin 3)).restrictScalars ℝ) (‖physical (Fin 3) w‖⁻¹ • w)‖ ^ 2 = 1
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    ContinuousLinearMap.coe_restrictScalars', inv_mul_cancel₀ hn, one_pow]

theorem physicalQuartic_closed (w : OneDomain) :
    physicalQuartic (closedFrame w) (closedFrame w) (closedFrame w) (closedFrame w) =
      HFCoulombMixing.coupling w w := by
  simp only [physicalQuartic_apply, Fin.sum_univ_two, closedFrame, Matrix.one_apply]
  norm_num
  change (1 / 2 : ℝ) * (_ + _) = _
  rw [realInteractionCurried_apply]
  change (1 / 2 : ℝ) * ((interaction 0 w w w w).re + (interaction 0 w w w w).re) =
    (interaction 0 w w w w).re
  ring

variable {N : Type*} [Fintype N]

def closedEnergy (s : ℝ) (Z : N → ℝ) (A : N → Position) (lam : ℝ) (w : OneDomain) : ℝ :=
  2 * HFCoulombOperator.coulombForm s Z A w w / orbitalMass w +
    lam * HFCoulombMixing.coupling w w / orbitalMass w ^ 2

theorem frameEnergy_closed (s lam : ℝ) (Z : N → ℝ) (A : N → Position) (w : OneDomain) :
    frameEnergy (s := s) (Z := Z) (A := A) lam (closedFrame w) =
      2 * HFCoulombOperator.coulombForm s Z A w w + lam * HFCoulombMixing.coupling w w := by
  rw [frameEnergy, physicalQuartic_closed]
  simp only [Fin.sum_univ_two, closedFrame, Matrix.one_apply]
  norm_num
  ring

theorem normalized_frame_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (w : OneDomain) (hw : physical (Fin 3) w ≠ 0) :
    frameEnergy (s := s) (Z := Z) (A := A) lam (closedFrame (normalizedOrbital w)) =
      closedEnergy s Z A lam w := by
  rw [frameEnergy_closed, normalizedOrbital, HFCoulombMixing.coupling_smul]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, closedEnergy, orbitalMass]
  have hn := (norm_pos_iff.mpr hw).ne'
  field_simp

theorem normalized_frame_has_scalar_matrix (w : OneDomain) (hw : physical (Fin 3) w ≠ 0) :
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧
      mixedFrame (closedFrame w) S = closedFrame (normalizedOrbital w) := by
  let c : ℝ := ‖physical (Fin 3) w‖⁻¹
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw))
  refine ⟨(c : ℂ) • 1, ?_, ?_⟩
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    simp [hc]
  · rw [mixedFrame_closed_scalar]
    congr 1

variable {s : ℝ} {Z : N → ℝ} {A : N → Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (r.SpinVirtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (r.SpinVirtual hs hZ G) := inferInstance
local instance : NormedSpace ℂ (r.SpinVirtual hs hZ G) := inferInstance
local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)
local instance : NormedSpace ℝ (r.SpinVirtual hs hZ G) := inferInstance
local instance : CompleteSpace (r.SpinVirtual hs hZ G) := inferInstance

def branchOrbital (b : ℝ → Fin 2 → r.SpinVirtual hs hZ G) (lam : ℝ) : OneDomain :=
  r.rawFrame hs hZ G (b lam) (0, 0)

theorem branchOrbital_analytic (b : ℝ → Fin 2 → r.SpinVirtual hs hZ G)
    (hb : ContDiffAt ℝ ⊤ b 0) : ContDiffAt ℝ ⊤ (branchOrbital r hs hZ G b) 0 := by
  exact (ContinuousLinearMap.proj (0, 0) : SpinFrame →L[ℝ] OneDomain).contDiff.contDiffAt.comp 0
    (contDiffAt_const.add ((r.graphLiftReal hs hZ G).contDiff.contDiffAt.comp 0 hb))

theorem branchOrbital_zero (b : ℝ → Fin 2 → r.SpinVirtual hs hZ G) (hb : b 0 = 0) :
    branchOrbital r hs hZ G b 0 = r.orbital := by
  rw [branchOrbital, hb, rawFrame_zero]
  simp [referenceFrame]

end Research.HFClosedShellResponse
