import Research.HFExactJoint
import Research.HFExactPhysicalSpace
import Research.HFActualGround

/-!
# Joint analytic minimum of the actual correlated Coulomb problem

The exact virtual space is the complete antisymmetric complex H¹(R⁶;ℂ⁴)
complement supplied by `HFExactPhysicalSpace`. Its genuine kinetic form is
inserted into the two-parameter Rayleigh minimization theorem.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactJointPhysical

open Research.HFSobolev Research.HFExactPhysicalSpace Research.HFExactResponse
  Research.HFExactJoint Research.HFJointRegularity
open scoped BigOperators InnerProductSpace Topology

abbrev TwoDomain := Research.HFTensorSpectral.TwoDomain

local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ SpinDomain := inferInstance

def spinKineticForm : SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ st : SpinIndex,
    Research.HFTwoElectronOperator.gradientForm.bilinearComp
      (ContinuousLinearMap.proj st) (ContinuousLinearMap.proj st)

theorem spinKineticForm_diagonal (U : SpinDomain) :
    spinKineticForm U U = (∑ st : SpinIndex, Research.HFTwoElectronForms.gradientSquared (U st)) / 2 := by
  simp only [spinKineticForm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply,
    Research.HFTwoElectronOperator.gradientForm_diagonal, smul_eq_mul]
  ring

theorem spinKineticForm_nonnegative (U : SpinDomain) : 0 ≤ spinKineticForm U U := by
  rw [spinKineticForm_diagonal]
  exact div_nonneg (Finset.sum_nonneg
    (fun st _ => Research.HFTwoElectronForms.gradientSquared_nonneg (U st))) (by norm_num)

theorem spinKineticForm_complex_smul (c : ℂ) (U : SpinDomain) :
    spinKineticForm (c • U) (c • U) = ‖c‖ ^ 2 * spinKineticForm U U := by
  rw [spinKineticForm_diagonal, spinKineticForm_diagonal]
  simp only [Research.HFTwoElectronForms.gradientSquared, Pi.smul_apply, map_smul,
    norm_smul, mul_pow, ← Finset.mul_sum]
  ring

variable {N : Type*} [Fintype N]

theorem spinFreeForm_kinetic_shift (s τ : ℝ) (Z : N → ℝ)
    (A : N → Research.HFVirtualSpace.Position) (U : SpinDomain) :
    spinFreeForm (s + τ) Z A U U = spinFreeForm s Z A U U + τ * spinKineticForm U U := by
  have hform (u : TwoDomain) : Research.HFTwoElectronOperator.coulombForm (s + τ) 0 Z A u u =
      Research.HFTwoElectronOperator.coulombForm s 0 Z A u u +
        (τ / 2) * Research.HFTwoElectronForms.gradientSquared u := by
    simp only [Research.HFTwoElectronOperator.coulombForm_diagonal]
    ring
  rw [spinFreeForm_apply, spinFreeForm_apply]
  simp only [hform, Finset.sum_add_distrib, ← Finset.mul_sum, spinKineticForm_diagonal]
  ring

variable {s : ℝ} {Z : N → ℝ} {A : N → Research.HFVirtualSpace.Position}
variable (r : Research.HFVirtualSpace.GroundReference s Z A)
  (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : InnerProductSpace ℝ (Virtual r hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (Virtual r hs hZ G)

/-- The actual six-dimensional nuclear bound controls the kinetic
expectation on every normalized exact affine state. -/
theorem exists_normalized_kinetic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℂ, ∀ x : Virtual r hs hZ G,
      ‖a‖ ^ 2 + ‖virtualToL2 r hs hZ G x‖ ^ 2 = 1 →
      spinKineticForm (affineState r hs hZ G a x) (affineState r hs hZ G a x) ≤
        C * (‖x‖ ^ 2 + 1) := by
  obtain ⟨D, hD, hb⟩ := Research.HFTwoElectronOperator.finite_nuclei_infinitesimal_bound
    Z hZ (s / 4) (by positivity)
  let C := 4 * (D + 1) / s
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a x hn
  let U := affineState r hs hZ G a x
  have hsingle (u : TwoDomain) :
      s / 4 * Research.HFTwoElectronForms.gradientSquared u ≤
        Research.HFTwoElectronOperator.coulombForm s 0 Z A u u +
          D * Research.HFTwoElectronForms.massSquared u := by
    have hh := hb A u
    change (∑ ji : N × Fin 2, Z ji.1 * ∫ y,
      Research.HFDilation.nuclearKernel (A ji.1) ji.2 y * ‖physical Coord u y‖ ^ 2) ≤ _ at hh
    rw [Research.HFTwoElectronOperator.coulombForm_diagonal]
    simp only [zero_mul, add_zero]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun st _ => hsingle (U st))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm : (∑ st : SpinIndex, Research.HFTwoElectronForms.massSquared (U st)) = 1 := by
    change (∑ st : SpinIndex, ‖physical Coord (U st)‖ ^ 2) = 1
    exact (spinPhysical_norm_sq U).symm.trans ((affineState_mass r hs hZ G a x).trans hn)
  have hsum' : s / 4 * (∑ st : SpinIndex,
      Research.HFTwoElectronForms.gradientSquared (U st)) ≤ spinFreeForm s Z A U U + D := by
    simpa only [spinFreeForm_apply, hm, mul_one] using hsum
  have hfree : spinFreeForm s Z A U U = 2 * r.energy + ‖x‖ ^ 2 := by
    rw [affineState_free_energy r hs hZ G a x, hn, mul_one]
  rw [hfree] at hsum'
  have hk : s / 2 * spinKineticForm U U ≤ ‖x‖ ^ 2 + D := by
    rw [spinKineticForm_diagonal]
    linarith [r.energy_neg]
  have hCs : (s / 2) * C = 2 * (D + 1) := by
    dsimp [C]
    field_simp
    ring
  apply (mul_le_mul_iff_right₀ (show 0 < s / 2 by positivity)).mp
  rw [← mul_assoc, hCs]
  nlinarith [sq_nonneg ‖x‖]

def graphEnergy (p : Parameter) (x : Virtual r hs hZ G) : ℝ :=
  jointRayleighEnergy (virtualToL2 r hs hZ G) spinKineticForm
    Research.HFExactResponse.CoulombModel.spinRepulsionForm
    (groundSpin r) (virtualToSpin r hs hZ G) p x

theorem affine_joint_energy (p : Parameter) (a : ℂ) (x : Virtual r hs hZ G)
    (hn : ‖a‖ ^ 2 + ‖virtualToL2 r hs hZ G x‖ ^ 2 = 1) :
    spinFreeForm (s + p.1) Z A (affineState r hs hZ G a x) (affineState r hs hZ G a x) +
      p.2 * Research.HFExactResponse.CoulombModel.spinRepulsionForm
        (affineState r hs hZ G a x) (affineState r hs hZ G a x) =
      2 * r.energy + homogeneousJointEnergy spinKineticForm
        Research.HFExactResponse.CoulombModel.spinRepulsionForm
        (groundSpin r) (virtualToSpin r hs hZ G) p a x := by
  rw [spinFreeForm_kinetic_shift, affineState_free_energy r hs hZ G a x, hn, mul_one]
  unfold homogeneousJointEnergy affineState
  ring

/-- Joint analyticity and attained globality on the entire original
antisymmetric four-spin correlated state class. -/
theorem exists_joint_analytic_correlated_minimum :
    ∃ δ : ℝ, 0 < δ ∧ ∃ b : Parameter → Virtual r hs hZ G,
      ContDiffAt ℝ ⊤ b 0 ∧ b 0 = 0 ∧ ∃ E : Parameter → ℝ,
        ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * r.energy ∧
        (∀ p, E p = 2 * r.energy + graphEnergy r hs hZ G p (b p)) ∧
        ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
          ∃ u : Research.HFDilationVariational.CorrelatedState,
            Research.HFDilationVariational.correlatedEnergy Z A (s + p.1) p.2 u = E p ∧
            ∀ v : Research.HFDilationVariational.CorrelatedState,
              E p ≤ Research.HFDilationVariational.correlatedEnergy Z A (s + p.1) p.2 v := by
  obtain ⟨C, hC, hbound⟩ := exists_normalized_kinetic_bound r hs hZ G
  obtain ⟨δ, hδ, b, hba, hb0, he, hmin⟩ :=
    exists_joint_normalized_minimum (virtualToL2 r hs hZ G) spinKineticForm
      Research.HFExactResponse.CoulombModel.spinRepulsionForm
      (groundSpin r) (virtualToSpin r hs hZ G)
      spinKineticForm_complex_smul Research.HFExactResponse.CoulombModel.spinRepulsionForm_complex_smul
      spinKineticForm_nonnegative Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative
      C hC hbound G.positive (virtual_gap r hs hZ G)
  let E : Parameter → ℝ := fun p => 2 * r.energy + graphEnergy r hs hZ G p (b p)
  have hE : ContDiffAt ℝ ⊤ E 0 := contDiffAt_const.add he
  have hE0 : E 0 = 2 * r.energy := by
    simp only [E, hb0, graphEnergy, jointRayleighEnergy, HFJointRegularity.energy,
      Prod.fst_zero, Prod.snd_zero,
      zero_mul, add_zero, freeRayleigh_zero]
  refine ⟨δ, hδ, b, hba, hb0, E, hE, hE0, (fun _ => rfl), ?_⟩
  intro p hp hlam
  obtain ⟨⟨a, x, hn, heax⟩, hall⟩ := hmin p hp hlam
  let U : fermionicSpace := ⟨affineState r hs hZ G a x, affineState_fermionic r hs hZ G a x⟩
  have hU : ‖spinPhysical U.val‖ ^ 2 = 1 := (affineState_mass r hs hZ G a x).trans hn
  let u := normalizedState U hU
  have heu : Research.HFDilationVariational.correlatedEnergy Z A (s + p.1) p.2 u = E p := by
    rw [normalizedState_energy]
    exact (affine_joint_energy r hs hZ G p a x hn).trans (congrArg (fun q => 2 * r.energy + q) heax)
  refine ⟨u, heu, ?_⟩
  intro v
  let V := stateDomain v
  let c := overlap r V
  let y := virtualCoordinate r hs hZ G V
  have hV : affineState r hs hZ G c y = V.val := every_state_decomposes r hs hZ G V
  have hnorm : ‖c‖ ^ 2 + ‖virtualToL2 r hs hZ G y‖ ^ 2 = 1 := by
    rw [← affineState_mass r hs hZ G c y, hV]
    exact stateDomain_mass v
  have hev : Research.HFDilationVariational.correlatedEnergy Z A (s + p.1) p.2 v =
      2 * r.energy + homogeneousJointEnergy spinKineticForm
        Research.HFExactResponse.CoulombModel.spinRepulsionForm
        (groundSpin r) (virtualToSpin r hs hZ G) p c y := by
    rw [stateDomain_energy]
    change spinFreeForm (s + p.1) Z A V.val V.val +
      p.2 * Research.HFExactResponse.CoulombModel.spinRepulsionForm V.val V.val = _
    rw [← hV]
    exact affine_joint_energy r hs hZ G p c y hnorm
  rw [hev]
  exact add_le_add_left (hall c y hnorm).1 _

include hs hZ in
omit r G in
theorem exists_actual_joint_analytic_correlated_minimum (hpos : ∃ j, 0 < Z j) :
    ∃ ε : ℝ, ε < 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ E : Parameter → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * ε ∧
      ∀ p : Parameter, ‖p‖ < δ → 0 ≤ p.2 →
        ∃ u : Research.HFDilationVariational.CorrelatedState,
          Research.HFDilationVariational.correlatedEnergy Z A (s + p.1) p.2 u = E p ∧
          ∀ v : Research.HFDilationVariational.CorrelatedState,
            E p ≤ Research.HFDilationVariational.correlatedEnergy Z A (s + p.1) p.2 v := by
  let r := Research.HFVirtualSpace.actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨δ, hδ, _, _, _, E, hE, hE0, _, hmin⟩ :=
    exists_joint_analytic_correlated_minimum r hs hZ G
  exact ⟨r.energy, r.energy_neg, δ, hδ, E, hE, hE0, hmin⟩

end Research.HFExactJointPhysical
