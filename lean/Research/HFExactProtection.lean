import Research.HFExactMinimum
import Research.HFExactSpinSymmetry

/-!
# Protection and singlet structure of the actual exact ground line

Quantitative inequalities refer to the original full Coulomb form on the
complete physical fermionic H¹(R⁶;ℂ⁴) domain. The two explicit spin symmetries
act on the entire spatial functions.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactProtection

open Research.HFExactPhysicalSpace Research.HFExactMinimum Research.HFVirtualSpace
open scoped InnerProductSpace BigOperators Topology

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ}
    {A : N → Research.HFTensorSpectral.Position}


def physicalEnergy (s lam : ℝ) (Z : N → ℝ) (A : N → Research.HFTensorSpectral.Position)
    (U : SpinDomain) : ℝ :=
  spinFreeForm s Z A U U + lam * Research.HFExactResponse.CoulombModel.spinRepulsionForm U U

/-- A competitive actual normalized vector already preserves a quantitative
free-gap bound on its own physical orthogonal complement. Repulsion is the
actual nonnegative R⁶ form. -/
theorem reference_budget_gap (r : GroundReference s Z A) (G : r.OrthogonalGap)
    {lam : ℝ} (hlam : 0 ≤ lam) (P U : fermionicSpace)
    (hP : ‖spinPhysical P.val‖ ^ 2 = 1)
    (hPU : ⟪spinPhysical P.val, spinPhysical U.val⟫_ℂ = 0)
    (hbudget : physicalEnergy s lam Z A P.val ≤ 2 * r.energy + lam * referenceInteraction r) :
    (G.value - 2 * lam * referenceInteraction r) * ‖spinPhysical U.val‖ ^ 2 ≤
      physicalEnergy s lam Z A U.val - physicalEnergy s lam Z A P.val * ‖spinPhysical U.val‖ ^ 2 := by
  have hPgap := fermionic_free_gap r G P
  rw [hP, mul_one] at hPgap
  have hPW := mul_nonneg hlam (Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative P.val)
  have hb : G.value * (1 - ‖⟪spinPhysical (groundSpin r), spinPhysical P.val⟫_ℂ‖ ^ 2) ≤
      lam * referenceInteraction r := by
    dsimp only [physicalEnergy] at hbudget
    linarith
  have hC := overlap_bound_of_orthogonal (spinPhysical (groundSpin r)) (spinPhysical P.val)
    (spinPhysical U.val) (groundSpin_mass r) hP hPU
  have hCmul := mul_le_mul_of_nonneg_left hC G.positive.le
  have hBmul := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖spinPhysical U.val‖)
  have hO : G.value * ‖⟪spinPhysical (groundSpin r), spinPhysical U.val⟫_ℂ‖ ^ 2 ≤
      lam * referenceInteraction r * ‖spinPhysical U.val‖ ^ 2 := by
    nlinarith only [hCmul, hBmul]
  have hUgap := fermionic_free_gap r G U
  have hUW := mul_nonneg hlam (Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative U.val)
  have hE := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖spinPhysical U.val‖)
  dsimp only [physicalEnergy] at hE ⊢
  nlinarith only [hO, hUgap, hUW, hE]

theorem referenceInteraction_nonnegative (r : GroundReference s Z A) :
    0 ≤ referenceInteraction r := Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative _

theorem small_reference_gap (r : GroundReference s Z A) (G : r.OrthogonalGap)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam ≤ G.value / (4 * (referenceInteraction r + 1))) :
    G.value / 2 ≤ G.value - 2 * lam * referenceInteraction r := by
  have hJ := referenceInteraction_nonnegative r
  have h := (le_div_iff₀ (by positivity : 0 < 4 * (referenceInteraction r + 1))).mp hsmall
  nlinarith

theorem minimum_reference_budget (r : GroundReference s Z A) (lam : ℝ)
    (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q) :
    physicalEnergy s lam Z A (stateDomain p).val ≤ 2 * r.energy + lam * referenceInteraction r := by
  have h := hmin (normalizedState (ground r) (groundSpin_mass r))
  rw [stateDomain_energy, normalizedState_energy] at h
  change physicalEnergy s lam Z A (stateDomain p).val ≤
    spinFreeForm s Z A (groundSpin r) (groundSpin r) + lam * referenceInteraction r at h
  rw [groundSpin_energy r] at h
  exact h

/-- Every actual global minimum at small nonnegative coupling has an
isolated positive form gap on the full physical fermionic orthogonal domain. -/
theorem actual_minimum_gap (r : GroundReference s Z A) (G : r.OrthogonalGap)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hsmall : lam ≤ G.value / (4 * (referenceInteraction r + 1)))
    (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (U : fermionicSpace) (hPU : ⟪spinPhysical (stateDomain p).val, spinPhysical U.val⟫_ℂ = 0) :
    (G.value / 2) * ‖spinPhysical U.val‖ ^ 2 ≤
      physicalEnergy s lam Z A U.val -
        Research.HFDilationVariational.correlatedEnergy Z A s lam p * ‖spinPhysical U.val‖ ^ 2 := by
  have h := reference_budget_gap r G hlam (stateDomain p) U (stateDomain_mass p) hPU
    (minimum_reference_budget r lam p hmin)
  have hc := mul_le_mul_of_nonneg_right (small_reference_gap r G hlam hsmall)
    (sq_nonneg ‖spinPhysical U.val‖)
  have he : physicalEnergy s lam Z A (stateDomain p).val =
      Research.HFDilationVariational.correlatedEnergy Z A s lam p := (stateDomain_energy s lam Z A p).symm
  rw [he] at h
  exact hc.trans h



theorem fermionic_symmetry_iff (U : SpinDomain) :
    Research.HFExactSpinSymmetry.Fermionic U ↔ U ∈ fermionicSpace := by
  constructor
  · intro h
    rw [mem_fermionicSpace]
    intro st
    rw [h st, add_neg_cancel]
  · intro h st
    exact fermionic_swap ⟨U, h⟩ (st.2, st.1)

theorem groundSpin_singlet (r : GroundReference s Z A) :
    Research.HFExactSpinSymmetry.Singlet (groundSpin r) := by
  simp [Research.HFExactSpinSymmetry.Singlet, groundSpin, singletCoefficient]

theorem physicalOverlap_eq_inner (U V : SpinDomain) :
    Research.HFExactSpinSymmetry.physicalOverlap U V = ⟪spinPhysical U, spinPhysical V⟫_ℂ := by
  rw [PiLp.inner_apply]
  rfl

theorem diagonalSign_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Research.HFTensorSpectral.Position)
    (U : SpinDomain) :
    physicalEnergy s lam Z A (Research.HFExactSpinSymmetry.diagonalSign U) =
      physicalEnergy s lam Z A U := by
  have h0 := Research.HFExactSpinSymmetry.diagonalSign_quadratic
    (Research.HFTwoElectronOperator.coulombForm s 0 Z A) U
  have hW := Research.HFExactSpinSymmetry.diagonalSign_quadratic
    Research.HFTwoElectronOperator.repulsionForm U
  change spinFreeForm s Z A (Research.HFExactSpinSymmetry.diagonalSign U)
    (Research.HFExactSpinSymmetry.diagonalSign U) = spinFreeForm s Z A U U at h0
  change Research.HFExactResponse.CoulombModel.spinRepulsionForm
    (Research.HFExactSpinSymmetry.diagonalSign U) (Research.HFExactSpinSymmetry.diagonalSign U) =
    Research.HFExactResponse.CoulombModel.spinRepulsionForm U U at hW
  exact congrArg₂ (fun x y : ℝ => x + lam * y) h0 hW

theorem spinFlip_energy (s lam : ℝ) (Z : N → ℝ) (A : N → Research.HFTensorSpectral.Position)
    (U : SpinDomain) :
    physicalEnergy s lam Z A (Research.HFExactSpinSymmetry.spinFlip U) = physicalEnergy s lam Z A U := by
  have h0 := Research.HFExactSpinSymmetry.spinFlip_quadratic
    (Research.HFTwoElectronOperator.coulombForm s 0 Z A) U
  have hW := Research.HFExactSpinSymmetry.spinFlip_quadratic Research.HFTwoElectronOperator.repulsionForm U
  change spinFreeForm s Z A (Research.HFExactSpinSymmetry.spinFlip U)
    (Research.HFExactSpinSymmetry.spinFlip U) = spinFreeForm s Z A U U at h0
  change Research.HFExactResponse.CoulombModel.spinRepulsionForm
    (Research.HFExactSpinSymmetry.spinFlip U) (Research.HFExactSpinSymmetry.spinFlip U) =
    Research.HFExactResponse.CoulombModel.spinRepulsionForm U U at hW
  exact congrArg₂ (fun x y : ℝ => x + lam * y) h0 hW

/-- Any actual symmetry preserving the physical class, mass and form fixes
the unique minimizing line. The explicit D and F operations below instantiate
all three properties, rather than leaving them as physical assumptions. -/
theorem symmetry_preserves_minimum_line (lam : ℝ) (T : SpinDomain → SpinDomain)
    (hT : ∀ U : SpinDomain, U ∈ fermionicSpace → T U ∈ fermionicSpace)
    (hM : ∀ U : SpinDomain, ‖spinPhysical (T U)‖ ^ 2 = ‖spinPhysical U‖ ^ 2)
    (hE : ∀ U : SpinDomain, physicalEnergy s lam Z A (T U) = physicalEnergy s lam Z A U)
    (p : Research.HFDilationVariational.CorrelatedState) (B : SpinDomain)
    (hline : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam q =
        Research.HFDilationVariational.correlatedEnergy Z A s lam p →
      ∃ a : ℂ, a ≠ 0 ∧ (stateDomain q).val = a • B) :
    ∃ c : ℂ, T (stateDomain p).val = c • (stateDomain p).val := by
  obtain ⟨a, ha, hp⟩ := hline p rfl
  let U : fermionicSpace := ⟨T (stateDomain p).val, hT _ (stateDomain p).property⟩
  have hU : ‖spinPhysical U.val‖ ^ 2 = 1 := (hM _).trans (stateDomain_mass p)
  let q := normalizedState U hU
  have he : Research.HFDilationVariational.correlatedEnergy Z A s lam q =
      Research.HFDilationVariational.correlatedEnergy Z A s lam p := by
    rw [normalizedState_energy, stateDomain_energy]
    exact hE (stateDomain p).val
  obtain ⟨b, _, hb⟩ := hline q he
  change (stateDomain (normalizedState U hU)).val = b • B at hb
  rw [stateDomain_normalizedState] at hb
  refine ⟨b / a, ?_⟩
  change U.val = (b / a) • (stateDomain p).val
  rw [hb, hp, smul_smul, div_mul_cancel₀ b ha]

/-- The global reference budget forces a genuine nonzero overlap with Ω. -/
theorem minimum_ground_overlap_ne_zero (r : GroundReference s Z A) (G : r.OrthogonalGap)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsmall : lam * referenceInteraction r < G.value)
    (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q) :
    ⟪spinPhysical (groundSpin r), spinPhysical (stateDomain p).val⟫_ℂ ≠ 0 := by
  intro hz
  have h := fermionic_free_gap r G (stateDomain p)
  rw [stateDomain_mass, hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one, mul_one] at h
  have hb := minimum_reference_budget r lam p hmin
  have hW := mul_nonneg hlam
    (Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative (stateDomain p).val)
  dsimp only [physicalEnergy] at hb
  linarith

/-- A true small-coupling global minimum is a spin singlet, without imposing
any spin restriction on the original correlated competitors. -/
theorem actual_minimum_singlet (r : GroundReference s Z A) (G : r.OrthogonalGap)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsmall : lam * referenceInteraction r < G.value)
    (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (B : SpinDomain)
    (hline : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam q =
        Research.HFDilationVariational.correlatedEnergy Z A s lam p →
      ∃ a : ℂ, a ≠ 0 ∧ (stateDomain q).val = a • B) :
    Research.HFExactSpinSymmetry.Singlet (stateDomain p).val := by
  apply Research.HFExactSpinSymmetry.singlet_of_invariant_line (groundSpin_singlet r)
  · rw [physicalOverlap_eq_inner]
    exact minimum_ground_overlap_ne_zero r G hlam hsmall p hmin
  · apply symmetry_preserves_minimum_line lam Research.HFExactSpinSymmetry.diagonalSign
      (fun U hU => (fermionic_symmetry_iff _).mp
        (Research.HFExactSpinSymmetry.diagonalSign_fermionic ((fermionic_symmetry_iff _).mpr hU)))
      _ (diagonalSign_energy s lam Z A) p B hline
    intro U
    rw [spinPhysical_norm_sq, spinPhysical_norm_sq]
    exact Research.HFExactSpinSymmetry.diagonalSign_mass U
  · apply symmetry_preserves_minimum_line lam Research.HFExactSpinSymmetry.spinFlip
      (fun U hU => (fermionic_symmetry_iff _).mp
        (Research.HFExactSpinSymmetry.spinFlip_fermionic ((fermionic_symmetry_iff _).mpr hU)))
      _ (spinFlip_energy s lam Z A) p B hline
    intro U
    rw [spinPhysical_norm_sq, spinPhysical_norm_sq]
    exact Research.HFExactSpinSymmetry.spinFlip_mass U

local instance : InnerProductSpace ℝ SpinPhysical := InnerProductSpace.rclikeToReal ℂ SpinPhysical
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup fermionicSpace := inferInstance
local instance : NormedSpace ℝ fermionicSpace := inferInstance

def physicalForm (s lam : ℝ) (Z : N → ℝ) (A : N → Research.HFTensorSpectral.Position) :
    SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
  spinFreeForm s Z A + lam • Research.HFExactResponse.CoulombModel.spinRepulsionForm

theorem physicalForm_diagonal (s lam : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (U : SpinDomain) :
    physicalForm s lam Z A U U = physicalEnergy s lam Z A U := rfl

theorem physicalForm_symmetric (s lam : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (U V : SpinDomain) :
    physicalForm s lam Z A U V = physicalForm s lam Z A V U := by
  change spinFreeForm s Z A U V + lam * _ = spinFreeForm s Z A V U + lam * _
  have h0 : spinFreeForm s Z A U V = spinFreeForm s Z A V U := by
    rw [spinFreeForm_apply, spinFreeForm_apply]
    apply Finset.sum_congr rfl
    intro st _
    have h := congrArg Complex.re (scalarComplexFree_hermitian s Z A (U st) (V st))
    simpa only [Complex.conj_re, scalarComplexFree_re] using h.symm
  exact congrArg₂ (fun x y : ℝ => x + lam * y) h0
    (Research.HFExactResponse.CoulombModel.spinRepulsionForm_symmetric U V)

theorem physicalEnergy_complex_smul (s lam : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (c : ℂ) (U : SpinDomain) :
    physicalEnergy s lam Z A (c • U) = ‖c‖ ^ 2 * physicalEnergy s lam Z A U := by
  simp only [physicalEnergy, spinFreeForm_apply, Pi.smul_apply, scalar_free_complex_smul,
    Research.HFExactResponse.CoulombModel.spinRepulsionForm_complex_smul, ← Finset.mul_sum]
  ring

def physicalMassForm : SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (spinPhysical.restrictScalars ℝ) (spinPhysical.restrictScalars ℝ)

theorem physicalMassForm_apply (U V : SpinDomain) :
    physicalMassForm U V = (⟪spinPhysical U, spinPhysical V⟫_ℂ).re := rfl

def shiftedForm (s lam E : ℝ) (Z : N → ℝ) (A : N → Research.HFTensorSpectral.Position) :
    fermionicSpace →L[ℝ] fermionicSpace →L[ℝ] ℝ :=
  (physicalForm s lam Z A - E • physicalMassForm).bilinearComp
    (fermionicSpace.subtypeL.restrictScalars ℝ) (fermionicSpace.subtypeL.restrictScalars ℝ)

theorem shiftedForm_apply (s lam E : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (U V : fermionicSpace) :
    shiftedForm s lam E Z A U V = physicalForm s lam Z A U.val V.val -
      E * (⟪spinPhysical U.val, spinPhysical V.val⟫_ℂ).re := rfl

theorem shiftedForm_diagonal (s lam E : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (U : fermionicSpace) :
    shiftedForm s lam E Z A U U = physicalEnergy s lam Z A U.val - E * ‖spinPhysical U.val‖ ^ 2 := by
  rw [shiftedForm_apply, physicalForm_diagonal, spin_inner_self_re]

theorem shiftedForm_symmetric (s lam E : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (U V : fermionicSpace) :
    shiftedForm s lam E Z A U V = shiftedForm s lam E Z A V U := by
  rw [shiftedForm_apply, shiftedForm_apply]
  exact congrArg₂ (fun x y : ℝ => x - E * y) (physicalForm_symmetric s lam Z A U.val V.val)
    (inner_re_symm (𝕜 := ℂ) (spinPhysical U.val) (spinPhysical V.val))

/-- Normalizing an arbitrary nonzero vector of the actual complete
fermionic form domain gives the global quadratic lower bound. -/
theorem actual_minimum_lower (lam : ℝ) (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (U : fermionicSpace) :
    Research.HFDilationVariational.correlatedEnergy Z A s lam p * ‖spinPhysical U.val‖ ^ 2 ≤
      physicalEnergy s lam Z A U.val := by
  by_cases hz : spinPhysical U.val = 0
  · have hU : U.val = 0 := spinPhysical_injective (hz.trans (map_zero spinPhysical).symm)
    rw [hU, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    simp [physicalEnergy]
  · have hn : ‖spinPhysical U.val‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let c : ℂ := (‖spinPhysical U.val‖ : ℂ)⁻¹
    have hc : ‖c‖ ^ 2 * ‖spinPhysical U.val‖ ^ 2 = 1 := by
      simp only [c, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        ← mul_pow, inv_mul_cancel₀ hn, one_pow]
    let V : fermionicSpace := c • U
    have hV : ‖spinPhysical V.val‖ ^ 2 = 1 := by
      change ‖spinPhysical (c • U.val)‖ ^ 2 = 1
      rw [map_smul, norm_smul, mul_pow]
      exact hc
    have h := hmin (normalizedState V hV)
    rw [normalizedState_energy] at h
    change Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
      physicalEnergy s lam Z A (c • U.val) at h
    rw [physicalEnergy_complex_smul] at h
    calc
      _ ≤ (‖c‖ ^ 2 * physicalEnergy s lam Z A U.val) * ‖spinPhysical U.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = physicalEnergy s lam Z A U.val * (‖c‖ ^ 2 * ‖spinPhysical U.val‖ ^ 2) := by ring
      _ = _ := by rw [hc, mul_one]

theorem minimum_shifted_nonnegative (lam : ℝ) (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (U : fermionicSpace) :
    0 ≤ shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A U U := by
  rw [shiftedForm_diagonal]
  exact sub_nonneg.mpr (actual_minimum_lower lam p hmin U)

theorem minimum_shifted_zero (lam : ℝ) (p : Research.HFDilationVariational.CorrelatedState) :
    shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A
      (stateDomain p) (stateDomain p) = 0 := by
  rw [shiftedForm_diagonal, stateDomain_mass, mul_one]
  exact sub_eq_zero.mpr (stateDomain_energy s lam Z A p).symm

/-- The actual variational minimum satisfies the full weak Coulomb
eigen-equation against every complex fermionic H¹ test direction. -/
theorem actual_minimum_weak_equation (lam : ℝ) (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (U : fermionicSpace) :
    physicalForm s lam Z A (stateDomain p).val U.val =
      Research.HFDilationVariational.correlatedEnergy Z A s lam p *
        (⟪spinPhysical (stateDomain p).val, spinPhysical U.val⟫_ℂ).re := by
  exact sub_eq_zero.mp (Research.HFCoulombPositivity.nonnegativeForm_vanishes_of_diagonal_zero
    (shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A)
    (shiftedForm_symmetric s lam _ Z A) (minimum_shifted_nonnegative lam p hmin)
    (stateDomain p) (minimum_shifted_zero lam p) U)

theorem shiftedForm_complex_smul (s lam E : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) (c : ℂ) (U : fermionicSpace) :
    shiftedForm s lam E Z A (c • U) (c • U) = ‖c‖ ^ 2 * shiftedForm s lam E Z A U U := by
  rw [shiftedForm_diagonal, shiftedForm_diagonal]
  change physicalEnergy s lam Z A (c • U.val) - E * ‖spinPhysical (c • U.val)‖ ^ 2 = _
  rw [physicalEnergy_complex_smul, map_smul, norm_smul, mul_pow]
  ring

theorem shiftedForm_remove_ground (lam : ℝ) (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (a : ℂ) (U : fermionicSpace) :
    shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A
      (U - a • stateDomain p) (U - a • stateDomain p) =
    shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A U U := by
  let B := shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A
  have hz : B (a • stateDomain p) (a • stateDomain p) = 0 := by
    rw [shiftedForm_complex_smul, minimum_shifted_zero, mul_zero]
  have hcross : B (a • stateDomain p) U = 0 :=
    Research.HFCoulombPositivity.nonnegativeForm_vanishes_of_diagonal_zero B
      (shiftedForm_symmetric s lam _ Z A) (minimum_shifted_nonnegative lam p hmin) _ hz U
  have hcross' : B U (a • stateDomain p) = 0 :=
    (shiftedForm_symmetric s lam _ Z A U _).trans hcross
  change B (U - a • stateDomain p) (U - a • stateDomain p) = B U U
  simp only [map_sub, ContinuousLinearMap.sub_apply, hcross, hcross', hz, sub_zero]

theorem subtract_ground_mass (p : Research.HFDilationVariational.CorrelatedState)
    (U : fermionicSpace) (a : ℂ)
    (hPU : ⟪spinPhysical (stateDomain p).val, spinPhysical U.val⟫_ℂ = 0) :
    ‖spinPhysical (U - a • stateDomain p).val‖ ^ 2 = ‖spinPhysical U.val‖ ^ 2 + ‖a‖ ^ 2 := by
  have hUP : ⟪spinPhysical U.val, spinPhysical (stateDomain p).val⟫_ℂ = 0 := by
    exact inner_eq_zero_symm.mp hPU
  change ‖spinPhysical (U.val - a • (stateDomain p).val)‖ ^ 2 = _
  rw [map_sub, map_smul, norm_sub_sq (𝕜 := ℂ)]
  simp only [inner_smul_right, hUP, mul_zero, map_zero, sub_zero,
    norm_smul, mul_pow, stateDomain_mass, mul_one]

/-- The full original quantitative protection bound: the physical
orthogonal gap is at least g − λJ whenever λJ < g. The proof uses the full
fermionic domain and the actual form kernel of the attained minimum. -/
theorem actual_minimum_gap_sharp (r : GroundReference s Z A) (G : r.OrthogonalGap)
    {lam : ℝ} (hlam : 0 ≤ lam) (hsmall : lam * referenceInteraction r < G.value)
    (p : Research.HFDilationVariational.CorrelatedState)
    (hmin : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam p ≤
        Research.HFDilationVariational.correlatedEnergy Z A s lam q)
    (U : fermionicSpace) (hPU : ⟪spinPhysical (stateDomain p).val, spinPhysical U.val⟫_ℂ = 0) :
    (G.value - lam * referenceInteraction r) * ‖spinPhysical U.val‖ ^ 2 ≤
      physicalEnergy s lam Z A U.val -
        Research.HFDilationVariational.correlatedEnergy Z A s lam p * ‖spinPhysical U.val‖ ^ 2 := by
  let P := stateDomain p
  let a := ⟪spinPhysical (groundSpin r), spinPhysical U.val⟫_ℂ /
    ⟪spinPhysical (groundSpin r), spinPhysical P.val⟫_ℂ
  let W : fermionicSpace := U - a • P
  have hO := minimum_ground_overlap_ne_zero r G hlam hsmall p hmin
  have hWO : ⟪spinPhysical (groundSpin r), spinPhysical W.val⟫_ℂ = 0 := by
    change ⟪spinPhysical (groundSpin r), spinPhysical (U.val - a • P.val)⟫_ℂ = 0
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hO).symm
  have hWmass : ‖spinPhysical U.val‖ ^ 2 ≤ ‖spinPhysical W.val‖ ^ 2 := by
    rw [subtract_ground_mass p U a hPU]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hfree := fermionic_free_gap r G W
  rw [hWO, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hfree
  have hrep := mul_nonneg hlam (Research.HFExactResponse.CoulombModel.spinRepulsionForm_nonnegative W.val)
  have hbudget := minimum_reference_budget r lam p hmin
  have hep : physicalEnergy s lam Z A P.val =
      Research.HFDilationVariational.correlatedEnergy Z A s lam p := (stateDomain_energy s lam Z A p).symm
  rw [hep] at hbudget
  have hBm := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖spinPhysical W.val‖)
  have hgapW : (G.value - lam * referenceInteraction r) * ‖spinPhysical W.val‖ ^ 2 ≤
      shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A W W := by
    rw [shiftedForm_diagonal]
    dsimp only [physicalEnergy]
    nlinarith only [hfree, hrep, hBm]
  have hEq := shiftedForm_remove_ground lam p hmin a U
  change shiftedForm s lam (Research.HFDilationVariational.correlatedEnergy Z A s lam p) Z A W W = _ at hEq
  rw [hEq, shiftedForm_diagonal] at hgapW
  exact (mul_le_mul_of_nonneg_left hWmass (sub_pos.mpr hsmall).le).trans hgapW

theorem minimum_line_unit_phase (lam : ℝ)
    (p : Research.HFDilationVariational.CorrelatedState) (B : SpinDomain)
    (hline : ∀ q : Research.HFDilationVariational.CorrelatedState,
      Research.HFDilationVariational.correlatedEnergy Z A s lam q =
        Research.HFDilationVariational.correlatedEnergy Z A s lam p →
      ∃ a : ℂ, a ≠ 0 ∧ (stateDomain q).val = a • B)
    (q : Research.HFDilationVariational.CorrelatedState)
    (he : Research.HFDilationVariational.correlatedEnergy Z A s lam q =
      Research.HFDilationVariational.correlatedEnergy Z A s lam p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (stateDomain q).val = c • (stateDomain p).val := by
  obtain ⟨a, ha, hp⟩ := hline p rfl
  obtain ⟨b, _, hq⟩ := hline q he
  have hrel : (stateDomain q).val = (b / a) • (stateDomain p).val := by
    rw [hq, hp, smul_smul, div_mul_cancel₀ b ha]
  have hn := stateDomain_mass q
  rw [hrel, map_smul, norm_smul, mul_pow, stateDomain_mass, mul_one] at hn
  refine ⟨b / a, ?_, hrel⟩
  nlinarith [norm_nonneg (b / a)]

/-- A protected actual minimum records only original physical states and
forms. It includes the attained value, all competitors, the weak equation,
the full fermionic orthogonal gap, singlet structure and unit-phase uniqueness. -/
structure ProtectedMinimum (s lam E gap : ℝ) (Z : N → ℝ)
    (A : N → Research.HFTensorSpectral.Position) where
  state : Research.HFDilationVariational.CorrelatedState
  value : Research.HFDilationVariational.correlatedEnergy Z A s lam state = E
  lower : ∀ q : Research.HFDilationVariational.CorrelatedState,
    E ≤ Research.HFDilationVariational.correlatedEnergy Z A s lam q
  equation : ∀ U : fermionicSpace,
    physicalForm s lam Z A (stateDomain state).val U.val =
      E * (⟪spinPhysical (stateDomain state).val, spinPhysical U.val⟫_ℂ).re
  separated : ∀ U : fermionicSpace,
    ⟪spinPhysical (stateDomain state).val, spinPhysical U.val⟫_ℂ = 0 →
    gap * ‖spinPhysical U.val‖ ^ 2 ≤ physicalEnergy s lam Z A U.val - E * ‖spinPhysical U.val‖ ^ 2
  singlet : Research.HFExactSpinSymmetry.Singlet (stateDomain state).val
  unique : ∀ q : Research.HFDilationVariational.CorrelatedState,
    Research.HFDilationVariational.correlatedEnergy Z A s lam q = E →
      ∃ c : ℂ, ‖c‖ = 1 ∧ (stateDomain q).val = c • (stateDomain state).val

/-- The full physical Coulomb problem has an analytic minimum value and a
unique normalized singlet ground line with a positive physical form gap.
All actual spectrum, domain and nonlinear prerequisites are proved upstream. -/
theorem exists_analytic_protected_exact_minimum (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFTensorSpectral.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ ε : ℝ, ε < 0 ∧ ∃ gap : ℝ, 0 < gap ∧ ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ E : ℝ → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * ε ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 → Nonempty (ProtectedMinimum s lam (E lam) gap Z A) := by
  let r := actualGround s hs Z hZ A hpos
  let G := Research.HFActualGround.actualGap s hs Z hZ A hpos
  obtain ⟨lam1, hlam1, b, R, _, hR, _, _, hmin⟩ :=
    exists_global_exact_minimum_and_expansion r hs hZ G
  let lam0 := min lam1 (G.value / (4 * (referenceInteraction r + 1)))
  have hlam0 : 0 < lam0 := lt_min hlam1 (div_pos G.positive (by
    have hJ := referenceInteraction_nonnegative r
    positivity))
  let E : ℝ → ℝ := fun lam => 2 * r.energy + lam * referenceInteraction r -
    lam ^ 2 * ‖forcing r hs hZ G‖ ^ 2 + lam ^ 3 * R lam
  have hE : ContDiffAt ℝ ⊤ E 0 :=
    ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).sub
      ((contDiffAt_id.pow 2).mul contDiffAt_const)).add ((contDiffAt_id.pow 3).mul hR)
  refine ⟨r.energy, r.energy_neg, G.value / 2, half_pos G.positive,
    lam0, hlam0, E, hE, by simp [E], ?_⟩
  intro lam hlam hl
  have hl1 : lam ≤ lam1 := hl.trans (min_le_left _ _)
  have hl2 : lam ≤ G.value / (4 * (referenceInteraction r + 1)) := hl.trans (min_le_right _ _)
  have hstrict : lam * referenceInteraction r < G.value := by
    have hhalf := small_reference_gap r G hlam hl2
    have hG := G.positive
    have hnonneg := mul_nonneg hlam (referenceInteraction_nonnegative r)
    linarith
  obtain ⟨p, hp, he, hline⟩ := hmin lam hlam hl1
  refine ⟨{
    state := p
    value := he
    lower := fun q => he.symm.trans_le (hp q)
    equation := ?_
    separated := ?_
    singlet := actual_minimum_singlet r G hlam hstrict p hp
      (groundSpin r + virtualToSpin r hs hZ G (b lam)) hline
    unique := ?_
  }⟩
  · intro U
    exact (actual_minimum_weak_equation lam p hp U).trans (congrArg (fun t : ℝ =>
      t * (⟪spinPhysical (stateDomain p).val, spinPhysical U.val⟫_ℂ).re) he)
  · intro U hPU
    have h := actual_minimum_gap r G hlam hl2 p hp U hPU
    rw [he] at h
    exact h
  · intro q hq
    exact minimum_line_unit_phase lam p (groundSpin r + virtualToSpin r hs hZ G (b lam))
      hline q (hq.trans he.symm)

end Research.HFExactProtection
