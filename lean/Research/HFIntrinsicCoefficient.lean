import Research.HFTaylorUniqueness
import Research.HFJointKinetic
import Research.HFExactJointKinetic
import Research.HFReferenceInteraction

/-!
# Intrinsic correlation coefficient of the original Coulomb minima

Both values are defined by the infimum over their original physical state
classes. The correlation coefficient is the actual positive-coupling
quadratic limit. Local analytic representatives are proved to agree on
overlaps, so no regularity of a parameter-dependent choice is presumed.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFIntrinsicCoefficient

open Research.HFJointRegularity Research.HFEnergyDerivatives Research.HFTaylorUniqueness
  Research.HFDilationVariational Filter Set
open scoped Topology InnerProductSpace

variable {N : Type*} [Fintype N]

def exactValue (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position) (s lam : ℝ) : ℝ :=
  sInf (Set.range (correlatedEnergy Z A s lam))

def hfValue (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position) (s lam : ℝ) : ℝ :=
  sInf (Set.range (hfEnergy Z A s lam))

def correlationCoefficient (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position) (s : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun lam => (exactValue Z A s lam - hfValue Z A s lam) / lam ^ 2)

/-- A proved local description of both original variational problems.
The intrinsic coefficient above does not depend on a choice of this record. -/
structure MinimumPair (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position) (s : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  exactEnergy : Parameter → ℝ
  hfEnergy : Parameter → ℝ
  exact_analytic : ContDiffAt ℝ ⊤ exactEnergy 0
  hf_analytic : ContDiffAt ℝ ⊤ hfEnergy 0
  common_zero : coefficientZero exactEnergy 0 = coefficientZero hfEnergy 0
  common_one : coefficientOne exactEnergy 0 = coefficientOne hfEnergy 0
  exact_minimum : ∀ p : Parameter, ‖p‖ < radius → 0 ≤ p.2 →
    ∃ u : CorrelatedState, correlatedEnergy Z A (s + p.1) p.2 u = exactEnergy p ∧
      ∀ v : CorrelatedState, exactEnergy p ≤ correlatedEnergy Z A (s + p.1) p.2 v
  hf_minimum : ∀ p : Parameter, ‖p‖ < radius → 0 ≤ p.2 →
    ∃ u : HFState, Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2 u = hfEnergy p ∧
      ∀ v : HFState, hfEnergy p ≤ Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2 v

theorem exists_minimumPair (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    Nonempty (MinimumPair Z A s) := by
  let r := Research.HFVirtualSpace.actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  letI : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
    InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)
  letI : InnerProductSpace ℝ (Research.HFExactPhysicalSpace.Virtual r hs hZ G) :=
    InnerProductSpace.rclikeToReal ℂ (Research.HFExactPhysicalSpace.Virtual r hs hZ G)
  obtain ⟨dH, hdH, bH, hbH, hbH0, H, hH, hH0, hHdef, hHmin⟩ :=
    Research.HFJointPhysical.exists_joint_analytic_HF_minimum r hs hZ G
  obtain ⟨dE, hdE, bE, hbE, hbE0, E, hE, hE0, hEdef, hEmin⟩ :=
    Research.HFExactJointPhysical.exists_joint_analytic_correlated_minimum r hs hZ G
  have hHfirst : coefficientOne H 0 = Research.HFPhysicalMinimum.referenceInteraction r := by
    have hh := coefficientOne_optimized_energy
      (freeGraph (r.spinToL2 hs hZ G)) (Research.HFKineticGraph.graphKinetic r hs hZ G)
      (Research.HFJointPhysical.graphInteraction r hs hZ G) bH H (2 * r.energy)
      ((Research.HFNonlinear.contDiff_graphFormEnergy (r.spinToL2 hs hZ G) ⊤).contDiffAt.differentiableAt (by norm_num))
      (Research.HFNonlinear.fderiv_graphFormEnergy_zero (r.spinToL2 hs hZ G))
      ((Research.HFNonlinear.contDiff_quarticGraphInteraction (r.spinToL2 hs hZ G)
        Research.HFCoulombInteraction.physicalQuartic r.referenceFrame
          (r.graphLiftReal hs hZ G) ⊤).contDiffAt.differentiableAt (by norm_num))
      hbH hbH0 hH hHdef
    exact hh.trans (Research.HFPhysicalMinimum.graphInteraction_zero r hs hZ G)
  have hEfirst : coefficientOne E 0 =
      Research.HFExactResponse.CoulombModel.spinRepulsionForm
        (Research.HFExactPhysicalSpace.groundSpin r) (Research.HFExactPhysicalSpace.groundSpin r) := by
    have hh := coefficientOne_optimized_energy
      (Research.HFExactResponse.freeRayleigh (Research.HFExactPhysicalSpace.virtualToL2 r hs hZ G))
      (Research.HFExactResponse.rayleighInteraction
        (Research.HFExactPhysicalSpace.virtualToL2 r hs hZ G)
        Research.HFExactJointPhysical.spinKineticForm (Research.HFExactPhysicalSpace.groundSpin r)
        ((Research.HFExactPhysicalSpace.virtualToSpin r hs hZ G).restrictScalars ℝ))
      (Research.HFExactResponse.rayleighInteraction
        (Research.HFExactPhysicalSpace.virtualToL2 r hs hZ G)
        Research.HFExactResponse.CoulombModel.spinRepulsionForm (Research.HFExactPhysicalSpace.groundSpin r)
        ((Research.HFExactPhysicalSpace.virtualToSpin r hs hZ G).restrictScalars ℝ)) bE E (2 * r.energy)
      ((Research.HFExactResponse.contDiff_freeRayleigh
        (Research.HFExactPhysicalSpace.virtualToL2 r hs hZ G) ⊤).contDiffAt.differentiableAt (by norm_num))
      (Research.HFExactResponse.fderiv_freeRayleigh_zero
        (Research.HFExactPhysicalSpace.virtualToL2 r hs hZ G))
      ((Research.HFExactResponse.contDiff_rayleighInteraction
        (Research.HFExactPhysicalSpace.virtualToL2 r hs hZ G)
        Research.HFExactResponse.CoulombModel.spinRepulsionForm (Research.HFExactPhysicalSpace.groundSpin r)
        ((Research.HFExactPhysicalSpace.virtualToSpin r hs hZ G).restrictScalars ℝ) ⊤).contDiffAt.differentiableAt (by norm_num))
      hbE hbE0 hE hEdef
    simpa only [Research.HFExactResponse.rayleighInteraction, map_zero, add_zero,
      norm_zero, zero_pow (by decide : 2 ≠ 0), div_one] using hh
  refine ⟨{
    radius := min dE dH
    radius_pos := lt_min hdE hdH
    exactEnergy := E
    hfEnergy := H
    exact_analytic := hE
    hf_analytic := hH
    common_zero := ?_
    common_one := hEfirst.trans ((Research.HFReferenceInteraction.reference_repulsion r).trans hHfirst.symm)
    exact_minimum := ?_
    hf_minimum := ?_ }⟩
  · simp only [coefficientZero, axis, zero_smul, hE0, hH0]
  · intro p hp hl
    exact hEmin p (lt_of_lt_of_le hp (min_le_left _ _)) hl
  · intro p hp hl
    obtain ⟨u, hu, hmin, _⟩ := hHmin p (lt_of_lt_of_le hp (min_le_right _ _)) hl
    exact ⟨u, hu, hmin⟩

namespace MinimumPair

variable {Z : N → ℝ} {A : N → Research.HFVirtualSpace.Position} {s : ℝ}

theorem exact_value (P : MinimumPair Z A s) (p : Parameter) (hp : ‖p‖ < P.radius) (hl : 0 ≤ p.2) :
    P.exactEnergy p = exactValue Z A (s + p.1) p.2 := by
  obtain ⟨u, hu, hmin⟩ := P.exact_minimum p hp hl
  exact ((infimum_eq_of_minimum (correlatedEnergy Z A (s + p.1) p.2) u
    (fun v => hu ▸ hmin v)).trans hu).symm

theorem hf_value (P : MinimumPair Z A s) (p : Parameter) (hp : ‖p‖ < P.radius) (hl : 0 ≤ p.2) :
    P.hfEnergy p = hfValue Z A (s + p.1) p.2 := by
  obtain ⟨u, hu, hmin⟩ := P.hf_minimum p hp hl
  exact ((infimum_eq_of_minimum (Research.HFDilationVariational.hfEnergy Z A (s + p.1) p.2) u
    (fun v => hu ▸ hmin v)).trans hu).symm

end MinimumPair

/-- Any two proved physical minimizing expansions determine the intrinsic
coefficient. This is the direct bridge for variational response estimates. -/
theorem correlationCoefficient_eq_of_expansions
    (Z : N → ℝ) (A : N → Research.HFVirtualSpace.Position) (s e a ce ch : ℝ)
    (Re Rh : ℝ → ℝ) (hRe : ContinuousAt Re 0) (hRh : ContinuousAt Rh 0)
    (he : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ u : CorrelatedState,
      (∀ v : CorrelatedState, correlatedEnergy Z A s lam u ≤ correlatedEnergy Z A s lam v) ∧
      correlatedEnergy Z A s lam u = cubic e a ce Re lam)
    (hh : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∃ u : HFState,
      (∀ v : HFState, hfEnergy Z A s lam u ≤ hfEnergy Z A s lam v) ∧
      hfEnergy Z A s lam u = cubic e a ch Rh lam) :
    correlationCoefficient Z A s = ce - ch := by
  have he' : exactValue Z A s =ᶠ[𝓝[>] (0 : ℝ)] cubic e a ce Re := by
    filter_upwards [he] with lam hl
    obtain ⟨u, hu, henergy⟩ := hl
    exact (infimum_eq_of_minimum (correlatedEnergy Z A s lam) u hu).trans henergy
  have hh' : hfValue Z A s =ᶠ[𝓝[>] (0 : ℝ)] cubic e a ch Rh := by
    filter_upwards [hh] with lam hl
    obtain ⟨u, hu, henergy⟩ := hl
    exact (infimum_eq_of_minimum (hfEnergy Z A s lam) u hu).trans henergy
  exact (quadratic_difference_tendsto hRe hRh he' hh').limUnder_eq

end Research.HFIntrinsicCoefficient
