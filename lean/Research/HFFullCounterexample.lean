import Research.HFScaledPaperGeometry
import Research.HFMinimizerBound
import Research.HFProtectedDilation
import Research.HFExactIsolation
import Research.HFSpatialSymmetry
import Research.HFFrameDilation
import Research.HFSpatialDilation

/-!
# The complete continuous-space integer-charge counterexample

Every certificate below binds the exact operator, exact protected state,
HF global minimum, occupied-frame classification, spatial symmetries and
negative kinetic bound to the same physical nuclear configuration.
-/

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFFullCounterexample

open Research.HFDilationVariational Research.HFExactPhysicalSpace
  Research.HFExactProtection Research.HFScaledPaperGeometry
  Research.HFClusterLowMode Research.HFClusterSeparation
  Research.HFNonlinear.CoulombModel Research.HFVirtualSpace.GroundReference
  Research.HFSpatialCoulomb
open scoped InnerProductSpace

abbrev Position := Research.HFDilation.Position
abbrev SpinFrame := Research.HFCoulombInteraction.SpinFrame

variable {N : Type*} [Fintype N]

/-- A certificate for one actual Hamiltonian with the conventional physical
coefficients `(1,1)`. All exact assertions refer to `protectedMinimum.state`;
all HF assertions refer to `hfState` and the same normalized spatial orbital.
The occupied-frame quantifiers range over the full complex H¹ spinor domain. -/
structure CertifiedSystem (Z : N → ℝ) (A : N → Position) (c : ℝ) where
  charges_nonnegative : ∀ j, 0 ≤ Z j
  energy : ℝ
  gap : ℝ
  protectedMinimum : ProtectedMinimum 1 1 energy gap Z A
  isolatedGround : Research.HFExactIsolation.IsolatedSimpleGround
    (Research.HFExactOperator.coulombOperator 1 zero_lt_one 1 zero_le_one Z charges_nonnegative A)
    energy gap (Research.HFExactOperator.inclusion (stateDomain protectedMinimum.state))
  hfState : HFState
  hfMinimum : IsGlobalMinimum (hfEnergy Z A 1 1) hfState
  orbital : Research.HFFormExtension.Domain
  orbitalNormalized : Research.HFFormExtension.massSquared orbital = 1
  hfClosedShell : ∀ F : SpinFrame, occupiedGram F = 1 →
    frameEnergy (s := 1) (Z := Z) (A := A) 1 F = hfEnergy Z A 1 1 hfState →
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S.conjTranspose * S = 1 ∧
      F = mixedFrame (Research.HFClosedShell.closedFrame orbital) S
  exactSpatial : ∀ T : Position ≃ᵃⁱ[ℝ] Position, PreservesPotentialAE T Z A →
    spinAction T (stateDomain protectedMinimum.state).val = (stateDomain protectedMinimum.state).val
  hfSpatial : ∀ F : SpinFrame, occupiedGram F = 1 →
    frameEnergy (s := 1) (Z := Z) (A := A) 1 F = hfEnergy Z A 1 1 hfState →
    ∀ T : Position ≃ᵃⁱ[ℝ] Position, PreservesPotentialAE T Z A → frameAction T F = F
  kineticBound : Research.HFDilation.kinetic protectedMinimum.state.1.2 -
    Research.HFDilation.kinetic hfState.1.2 ≤ -c

/-- Auxiliary data at the single fixed rational kinetic parameter. The
following theorem constructs this record for every sufficiently small
positive coupling from the actual Coulomb theorems, without extra premises. -/
structure AuxiliaryCertificate (F : PaperFamily) (lam : ℝ) where
  energy : ℝ
  gap : ℝ
  gap_pos : 0 < gap
  protectedMinimum : ProtectedMinimum (F.q : ℝ) lam energy gap
    paperCharges (paperGeometry F.R F.r)
  hfState : HFState
  hfMinimum : IsGlobalMinimum (hfEnergy paperCharges (paperGeometry F.R F.r) F.q lam) hfState
  orbital : Research.HFFormExtension.Domain
  orbitalNormalized : Research.HFFormExtension.massSquared orbital = 1
  hfClosedShell : ∀ H : SpinFrame, occupiedGram H = 1 →
    frameEnergy (s := (F.q : ℝ)) (Z := paperCharges) (A := paperGeometry F.R F.r) lam H =
      hfEnergy paperCharges (paperGeometry F.R F.r) F.q lam hfState →
    ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S.conjTranspose * S = 1 ∧
      H = mixedFrame (Research.HFClosedShell.closedFrame orbital) S
  exactSpatial : ∀ T : Position ≃ᵃⁱ[ℝ] Position,
    PreservesPotentialAE T paperCharges (paperGeometry F.R F.r) →
      spinAction T (stateDomain protectedMinimum.state).val = (stateDomain protectedMinimum.state).val
  hfSpatial : ∀ H : SpinFrame, occupiedGram H = 1 →
    frameEnergy (s := (F.q : ℝ)) (Z := paperCharges) (A := paperGeometry F.R F.r) lam H =
      hfEnergy paperCharges (paperGeometry F.R F.r) F.q lam hfState →
    ∀ T : Position ≃ᵃⁱ[ℝ] Position,
      PreservesPotentialAE T paperCharges (paperGeometry F.R F.r) → frameAction T H = H
  kineticForAll : ∀ u : CorrelatedState, ∀ v : HFState,
    IsGlobalMinimum (correlatedEnergy paperCharges (paperGeometry F.R F.r) F.q lam) u →
    IsGlobalMinimum (hfEnergy paperCharges (paperGeometry F.R F.r) F.q lam) v →
    Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -F.margin * lam ^ 2

theorem exists_auxiliary_certificate_radius (F : PaperFamily) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ lam : ℝ, 0 < lam → lam ≤ cap →
      Nonempty (AuxiliaryCertificate F lam) := by
  have hq : 0 < (F.q : ℝ) := by exact_mod_cast F.q_pos
  obtain ⟨kcap, hkcap, _, hkin⟩ := Research.HFMinimizerBound.exists_all_minima_radius
    (F.q : ℝ) hq paperCharges paperCharges_nonnegative (paperGeometry F.R F.r)
    paperCharges_positive F.margin F.couplingThreshold F.couplingThreshold_pos F.minima
  obtain ⟨ε, _, gap, hgap, pcap, hpcap, E, _, _, hprotected⟩ :=
    Research.HFExactProtection.exists_analytic_protected_exact_minimum
      (F.q : ℝ) hq paperCharges paperCharges_nonnegative (paperGeometry F.R F.r) paperCharges_positive
  obtain ⟨hcap, hhcap, hclosed⟩ := Research.HFClosedShell.exists_closedShell_global_HF_minimum
    (F.q : ℝ) hq paperCharges paperCharges_nonnegative (paperGeometry F.R F.r) paperCharges_positive
  obtain ⟨ecap, hecap, hexact⟩ := Research.HFSpatialSymmetry.exists_exact_symmetry_cap
    (F.q : ℝ) hq paperCharges paperCharges_nonnegative (paperGeometry F.R F.r) paperCharges_positive
  obtain ⟨scap, hscap, hhf⟩ := Research.HFSpatialSymmetry.exists_HF_symmetry_cap
    (F.q : ℝ) hq paperCharges paperCharges_nonnegative (paperGeometry F.R F.r) paperCharges_positive
  let cap := min kcap (min pcap (min hcap (min ecap scap)))
  have hcapPos : 0 < cap := lt_min hkcap (lt_min hpcap (lt_min hhcap (lt_min hecap hscap)))
  refine ⟨cap, hcapPos, ?_⟩
  intro lam hlam hl
  have hk := hl.trans (min_le_left _ _)
  have hp := hl.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh := hl.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he := hl.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hs := hl.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨P⟩ := hprotected lam hlam.le hp
  obtain ⟨p, ψ, hmψ, hpmin, hclass⟩ := hclosed lam hlam.le hh
  exact ⟨{
    energy := E lam
    gap := gap
    gap_pos := hgap
    protectedMinimum := P
    hfState := p
    hfMinimum := hpmin
    orbital := ψ
    orbitalNormalized := hmψ
    hfClosedShell := hclass
    exactSpatial := hexact lam hlam.le he P.state (fun q => P.value.trans_le (P.lower q))
    hfSpatial := hhf lam hlam.le hs p hpmin
    kineticForAll := hkin lam hlam hk
  }⟩

theorem physical_paper_charges (M : ℕ) :
    (fun j => paperCharges j / (1 / (M : ℝ))) = (fun j => (integerCharges M j : ℝ)) := by
  calc
    _ = (fun j => (M : ℝ) * paperCharges j) := by
      funext j
      simp [div_eq_mul_inv, mul_comm]
    _ = _ := integerCharges_cast M

theorem physical_paper_positions (F : PaperFamily) (M : ℕ) :
    (fun j => ((1 / (M : ℝ)) / (F.q : ℝ)) • paperGeometry F.R F.r j) =
      (fun j => (1 / (M : ℝ)) • paperGeometry F.horizontal F.vertical j) := by
  calc
    _ = (fun j => ((M : ℝ) * (F.q : ℝ))⁻¹ • paperGeometry F.R F.r j) := by
      funext j
      congr 1
      simp [div_eq_mul_inv, mul_comm]
    _ = _ := F.fixed_geometry M

/-- One coupling cap produces one common integer threshold for the complete
physical certificate; the rational shape is independent of the multiplier. -/
theorem integer_family_of_certificates (F : PaperFamily) (cap : ℝ) (hcap : 0 < cap)
    (hfamily : ∀ lam : ℝ, 0 < lam → lam ≤ cap →
      Nonempty (CertifiedSystem (fun j => paperCharges j / lam)
        (fun j => (lam / (F.q : ℝ)) • paperGeometry F.R F.r j) ((F.q : ℝ) ^ 2 * F.margin))) :
    ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      Nonempty (CertifiedSystem (fun j => (integerCharges M j : ℝ))
        (fun j => (1 / (M : ℝ)) • paperGeometry F.horizontal F.vertical j)
        ((F.q : ℝ) ^ 2 * F.margin)) := by
  obtain ⟨M0, hM0, hlarge⟩ := F.scaled_minima_with_cap cap hcap
  refine ⟨M0, hM0, ?_⟩
  intro M hM
  obtain ⟨hlam, _, hlcap, _⟩ := hlarge M hM
  simpa only [physical_paper_charges, physical_paper_positions] using
    hfamily (1 / (M : ℝ)) hlam hlcap

/-- The same auxiliary exact and HF minima produce all the physical
properties simultaneously, including the actual unbounded-operator gap. -/
def scale_certificate (F : PaperFamily) {lam : ℝ} (hlam : 0 < lam)
    (C : AuxiliaryCertificate F lam) :
    CertifiedSystem (fun j => paperCharges j / lam)
      (fun j => (lam / (F.q : ℝ)) • paperGeometry F.R F.r j) ((F.q : ℝ) ^ 2 * F.margin) := by
  have hs : 0 < (F.q : ℝ) := by exact_mod_cast F.q_pos
  have hZ : ∀ j, 0 ≤ paperCharges j / lam := fun j =>
    div_nonneg (paperCharges_nonnegative j) hlam.le
  let P := Research.HFProtectedDilation.dilate C.protectedMinimum hs hlam
  let v := hfDilation ((F.q : ℝ) / lam) (div_pos hs hlam) C.hfState
  have hv : IsGlobalMinimum
      (hfEnergy (fun j => paperCharges j / lam)
        (fun j => (lam / (F.q : ℝ)) • paperGeometry F.R F.r j) 1 1) v :=
    (hf_minimum_scaling paperCharges (paperGeometry F.R F.r) hs hlam C.hfState).mp C.hfMinimum
  refine
    { charges_nonnegative := hZ
      energy := ((F.q : ℝ) / lam ^ 2) * C.energy
      gap := ((F.q : ℝ) / lam ^ 2) * C.gap
      protectedMinimum := P
      isolatedGround := Research.HFExactIsolation.isolated_simple_ground
        zero_lt_one zero_le_one hZ P (Research.HFProtectedDilation.dilate_gap_positive hs hlam C.gap_pos)
      hfState := v
      hfMinimum := hv
      orbital := Research.HFFrameDilation.oneDilation ((F.q : ℝ) / lam) (div_pos hs hlam) C.orbital
      orbitalNormalized := (Research.HFFrameDilation.oneDilation_mass
        ((F.q : ℝ) / lam) (div_pos hs hlam) C.orbital).trans C.orbitalNormalized
      hfClosedShell := Research.HFFrameDilation.closedShell_classification_scaling hs hlam
        paperCharges (paperGeometry F.R F.r) C.hfState C.orbital C.hfClosedShell
      exactSpatial := ?_
      hfSpatial := ?_
      kineticBound := ?_ }
  · exact Research.HFSpatialDilation.exact_symmetry_scaling hs hlam
      paperCharges (paperGeometry F.R F.r) C.protectedMinimum.state C.exactSpatial
  · exact Research.HFSpatialDilation.HF_symmetry_scaling hs hlam
      paperCharges (paperGeometry F.R F.r) C.hfState C.hfSpatial
  · exact Research.HFMinimizerBound.scaled_bound_for_all_minima (F.q : ℝ) hs
      paperCharges (paperGeometry F.R F.r) F.margin lam hlam C.kineticForAll P.state v
      (fun q => P.value.trans_le (P.lower q)) hv

/-- The original continuous Coulomb counterexample, with no externally
supplied mathematical assumptions. One fixed positive rational four-nucleus
shape works for every sufficiently large integer charge multiplier. The
certificate includes the actual isolated simple singlet ground state, the
full complex-spinor HF minimum and unique closed shell, every spatial
symmetry of the potential, and the uniform strictly negative kinetic gap. -/
theorem exists_full_coulomb_counterexample :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∃ M0 : ℕ, 0 < M0 ∧
      ∀ M : ℕ, M0 ≤ M →
        Nonempty (CertifiedSystem (fun j => (integerCharges M j : ℝ))
          (fun j => (1 / (M : ℝ)) • paperGeometry a b j) c) := by
  obtain ⟨F⟩ := exists_paperFamily
  obtain ⟨cap, hcap, haux⟩ := exists_auxiliary_certificate_radius F
  obtain ⟨M0, hM0, hfamily⟩ := integer_family_of_certificates F cap hcap (by
    intro lam hlam hsmall
    obtain ⟨C⟩ := haux lam hlam hsmall
    exact ⟨scale_certificate F hlam C⟩)
  have hq : 0 < (F.q : ℝ) := by exact_mod_cast F.q_pos
  exact ⟨F.horizontal, F.vertical, F.horizontal_pos, F.vertical_pos,
    (F.q : ℝ) ^ 2 * F.margin, mul_pos (pow_pos hq 2) F.margin_pos,
    M0, hM0, hfamily⟩

end Research.HFFullCounterexample
