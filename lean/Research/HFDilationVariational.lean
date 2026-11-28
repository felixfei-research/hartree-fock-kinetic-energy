import Research.HFPhysicalClass
import Research.HFTwoElectronForms

/-!
# Dilation of the actual correlated and Hartree–Fock variational problems

States contain genuine R⁶ four-spin wavefunctions and their actual weak
gradients. Dilation is a bijection of both complete admissible classes.
The minimizer equivalences do not assert existence of a minimizing state.
-/

noncomputable section

namespace Research.HFDilationVariational

open MeasureTheory
open scoped BigOperators
open Research.HFDilation Research.HFPhysicalClass

abbrev StateData := (Configuration → PairSpin) × (Coord → Configuration → PairSpin)

def CorrelatedAdmissible (p : StateData) : Prop :=
  WeakH1 p.1 p.2 ∧ mass p.1 = 1 ∧ Antisymmetric p.1

def HFAdmissible (p : StateData) : Prop := CorrelatedAdmissible p ∧ IsSlater p.1

abbrev CorrelatedState := {p : StateData // CorrelatedAdmissible p}
abbrev HFState := {p : StateData // HFAdmissible p}

def dilationData (q : ℝ) (p : StateData) : StateData := (dilate q p.1, dilateGradient q p.2)

theorem dilationData_inverse (p : StateData) {q : ℝ} (hq : q ≠ 0) :
    dilationData q⁻¹ (dilationData q p) = p := by
  apply Prod.ext
  · exact dilate_inverse p.1 hq
  · funext i x
    change q⁻¹ ^ 4 • (q ^ 4 • p.2 i (q • (q⁻¹ • x))) = p.2 i x
    simp [smul_smul, hq]

theorem CorrelatedAdmissible.dilate {p : StateData} (hp : CorrelatedAdmissible p)
    {q : ℝ} (hq : 0 < q) : CorrelatedAdmissible (dilationData q p) := by
  refine ⟨hp.1.dilate hq.ne', ?_, hp.2.2.dilate hq.ne'⟩
  change mass (Research.HFDilation.dilate q p.1) = 1
  rw [mass_dilate p.1 hq]
  exact hp.2.1

theorem HFAdmissible.dilate {p : StateData} (hp : HFAdmissible p)
    {q : ℝ} (hq : 0 < q) : HFAdmissible (dilationData q p) :=
  ⟨hp.1.dilate hq, hp.2.dilate hq⟩

/-- Bijection on all normalized antisymmetric four-spin weak-H¹ states. -/
def correlatedDilation (q : ℝ) (hq : 0 < q) : CorrelatedState ≃ CorrelatedState where
  toFun p := ⟨dilationData q p.1, p.2.dilate hq⟩
  invFun p := ⟨dilationData q⁻¹ p.1, p.2.dilate (inv_pos.mpr hq)⟩
  left_inv p := Subtype.ext (dilationData_inverse p.1 hq.ne')
  right_inv p := Subtype.ext (by
    simpa only [inv_inv] using dilationData_inverse p.1 (q := q⁻¹) (inv_ne_zero hq.ne'))

/-- Bijection on the full admissible Slater class of arbitrary complex spin orbitals. -/
def hfDilation (q : ℝ) (hq : 0 < q) : HFState ≃ HFState where
  toFun p := ⟨dilationData q p.1, p.2.dilate hq⟩
  invFun p := ⟨dilationData q⁻¹ p.1, p.2.dilate (inv_pos.mpr hq)⟩
  left_inv p := Subtype.ext (dilationData_inverse p.1 hq.ne')
  right_inv p := Subtype.ext (by
    simpa only [inv_inv] using dilationData_inverse p.1 (q := q⁻¹) (inv_ne_zero hq.ne'))

def toCorrelated (p : HFState) : CorrelatedState := ⟨p.1, p.2.1⟩

theorem hfDilation_toCorrelated (q : ℝ) (hq : 0 < q) (p : HFState) :
    toCorrelated (hfDilation q hq p) = correlatedDilation q hq (toCorrelated p) := rfl

variable {N : Type*} [Fintype N]

def stateEnergy (Z : N → ℝ) (A : N → Position) (s lam : ℝ) (p : StateData) : ℝ :=
  coulombEnergy Z A s lam p.1 p.2

def correlatedEnergy (Z : N → ℝ) (A : N → Position) (s lam : ℝ) (p : CorrelatedState) : ℝ :=
  stateEnergy Z A s lam p.1

def hfEnergy (Z : N → ℝ) (A : N → Position) (s lam : ℝ) (p : HFState) : ℝ :=
  stateEnergy Z A s lam p.1

/-- Gradient representatives in the state bookkeeping do not change the energy. -/
theorem stateEnergy_gradient_independent (Z : N → ℝ) (A : N → Position) (s lam : ℝ)
    {u : Configuration → PairSpin} {Du Dv : Coord → Configuration → PairSpin}
    (hu : WeakH1 u Du) (hv : WeakH1 u Dv) :
    stateEnergy Z A s lam (u, Du) = stateEnergy Z A s lam (u, Dv) := by
  simp only [stateEnergy, coulombEnergy, hu.kinetic_unique hv]

omit [Fintype N] in
/-- Every term of the variational energy is an actual finite Lebesgue integral. -/
theorem correlatedState_forms_integrable (p : CorrelatedState) (A : N → Position) :
    (∀ i, Integrable (fun x ↦ ‖p.1.2 i x‖ ^ 2) volume) ∧
      (∀ j i, Integrable (fun x ↦ nuclearKernel (A j) i x * ‖p.1.1 x‖ ^ 2) volume) ∧
      Integrable (fun x ↦ repulsionKernel x * ‖p.1.1 x‖ ^ 2) volume := by
  obtain ⟨C, hC, hN⟩ := Research.HFTwoElectronForms.spin_nuclear_infinitesimal_form_bound_H1
    (κ := Fin 2 × Fin 2) 1 (by norm_num)
  obtain ⟨D, hD, hE⟩ := Research.HFTwoElectronForms.spin_repulsion_infinitesimal_form_bound_H1
    (κ := Fin 2 × Fin 2) 1 (by norm_num)
  exact ⟨p.2.1.kinetic_integrable, fun j i ↦ (hN (A j) i p.1.1 p.1.2 p.2.1).1,
    (hE p.1.1 p.1.2 p.2.1).1⟩

def IsGlobalMinimum {α : Type*} (E : α → ℝ) (x : α) : Prop := ∀ y, E x ≤ E y

theorem minimum_transport {α β : Type*} (e : α ≃ β) (E : α → ℝ) (F : β → ℝ)
    {c : ℝ} (hc : 0 < c) (hEF : ∀ x, F (e x) = c * E x) (x : α) :
    IsGlobalMinimum E x ↔ IsGlobalMinimum F (e x) := by
  constructor
  · intro hx y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [hEF, hEF]
    exact mul_le_mul_of_nonneg_left (hx z) hc.le
  · intro hx y
    have h := hx (e y)
    rw [hEF, hEF] at h
    exact (mul_le_mul_iff_right₀ hc).mp h

/-- Exact minimization is equivalent before and after physical scaling,
over the complete actual admissible class. -/
theorem correlated_minimum_scaling (Z : N → ℝ) (A : N → Position) {s lam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (u : CorrelatedState) :
    IsGlobalMinimum (correlatedEnergy Z A s lam) u ↔
      IsGlobalMinimum
        (correlatedEnergy (fun j ↦ Z j / lam) (fun j ↦ (lam / s) • A j) 1 1)
        (correlatedDilation (s / lam) (div_pos hs hlam) u) := by
  apply minimum_transport (correlatedDilation (s / lam) (div_pos hs hlam)) _ _
    (div_pos hs (pow_pos hlam 2))
  intro p
  exact physical_energy_scaling Z A p.1.1 p.1.2 hs hlam

/-- Hartree–Fock minimization is equivalent before and after physical scaling,
over the full arbitrary-complex-spinor Slater class. -/
theorem hf_minimum_scaling (Z : N → ℝ) (A : N → Position) {s lam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (u : HFState) :
    IsGlobalMinimum (hfEnergy Z A s lam) u ↔
      IsGlobalMinimum (hfEnergy (fun j ↦ Z j / lam) (fun j ↦ (lam / s) • A j) 1 1)
        (hfDilation (s / lam) (div_pos hs hlam) u) := by
  apply minimum_transport (hfDilation (s / lam) (div_pos hs hlam)) _ _
    (div_pos hs (pow_pos hlam 2))
  intro p
  exact physical_energy_scaling Z A p.1.1 p.1.2 hs hlam

theorem kinetic_difference_scaling (u : CorrelatedState) (v : HFState)
    {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    kinetic (correlatedDilation (s / lam) (div_pos hs hlam) u).1.2 -
      kinetic (hfDilation (s / lam) (div_pos hs hlam) v).1.2 =
        (s / lam) ^ 2 * (kinetic u.1.2 - kinetic v.1.2) :=
  physical_kinetic_difference u.1.2 v.1.2 hs hlam

/-- Strict negativity is preserved and reflected on the two actual state classes. -/
theorem kinetic_difference_negative_iff (u : CorrelatedState) (v : HFState)
    {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    kinetic (correlatedDilation (s / lam) (div_pos hs hlam) u).1.2 -
        kinetic (hfDilation (s / lam) (div_pos hs hlam) v).1.2 < 0 ↔
      kinetic u.1.2 - kinetic v.1.2 < 0 := by
  rw [kinetic_difference_scaling u v hs hlam]
  have hq : 0 < (s / lam) ^ 2 := pow_pos (div_pos hs hlam) 2
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ hq :
      (s / lam) ^ 2 * (kinetic u.1.2 - kinetic v.1.2) < (s / lam) ^ 2 * 0 ↔
        kinetic u.1.2 - kinetic v.1.2 < 0)

end Research.HFDilationVariational
