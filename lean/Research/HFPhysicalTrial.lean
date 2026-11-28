import Research.HFReferenceInteraction
import Research.HFProductResponse
import Research.HFVariationalCoefficient

/-!
# Full-domain correlated trial states beside the HF minimum

Every variational comparison below is with the complete original
CorrelatedState class. The selected trial vector is a genuine fermionic H¹
function, normalized using its physical Lebesgue L² mass.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFPhysicalTrial

open Research.HFSobolev Research.HFExactPhysicalSpace Research.HFReferenceInteraction
open Research.HFDoubleExcitation Research.HFWedgeDomain
open Research.HFDilationVariational
open scoped InnerProductSpace BigOperators Topology

abbrev OneDomain := Research.HFWedgeDomain.OneDomain
abbrev TwoDomain := Research.HFWedgeDomain.TwoDomain
abbrev SpinDomain := Research.HFExactPhysicalSpace.SpinDomain
abbrev SpinIndex := Research.HFExactPhysicalSpace.SpinIndex
abbrev Position := Research.HFDilation.Position
abbrev Coord := Research.HFDilation.Coord

local instance : NormedAddCommGroup TwoDomain := inferInstance
local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedAddCommGroup SpinDomain := inferInstance
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedSpace ℂ SpinDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ) := inferInstance

def spinMassReal : SpinDomain →L[ℝ] SpinDomain →L[ℝ] ℝ :=
  ∑ st : SpinIndex, HFTwoElectronOperator.massForm.bilinearComp
    (ContinuousLinearMap.proj st) (ContinuousLinearMap.proj st)

theorem spinMassReal_apply (U V : SpinDomain) :
    spinMassReal U V = ∑ st, HFTwoElectronOperator.massForm (U st) (V st) := by
  simp [spinMassReal, ContinuousLinearMap.bilinearComp_apply]

theorem spinMassReal_diagonal (U : SpinDomain) : spinMassReal U U = ‖spinPhysical U‖ ^ 2 := by
  rw [spinMassReal_apply, spinPhysical_norm_sq]
  simp only [HFTwoElectronOperator.massForm, HFTwoElectronOperator.pullbackInner_diagonal]

theorem spinMassReal_symmetric (U V : SpinDomain) : spinMassReal U V = spinMassReal V U := by
  simp only [spinMassReal_apply, HFTwoElectronOperator.massForm,
    HFTwoElectronOperator.pullbackInner_apply]
  exact Finset.sum_congr rfl (fun st _ => real_inner_comm _ _)

private theorem bilinear_quadratic_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v, B u v = B v u) (U V : E) (c : ℝ) :
    B (U + c • V) (U + c • V) = B U U + 2 * c * B U V + c ^ 2 * B V V := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hsym V U]
  ring

theorem fermionic_real_smul (U : SpinDomain) (hU : U ∈ fermionicSpace) (c : ℝ) :
    c • U ∈ fermionicSpace := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact fermionicSpace.smul_mem _ hU

variable {N : Type*} [Fintype N]

theorem spinFreeForm_symmetric (s : ℝ) (Z : N → ℝ) (A : N → Position) (U V : SpinDomain) :
    spinFreeForm s Z A U V = spinFreeForm s Z A V U := by
  have h := congrArg Complex.re (HFExactPhysicalSpace.shiftedComplex_hermitian s 0 Z A V U)
  simpa only [Complex.conj_re, HFExactPhysicalSpace.shiftedComplex_re,
    zero_mul, sub_zero] using h

/-- Every actual nonzero fermionic H¹ trial produces an original normalized
correlated state and therefore an upper bound for its full-space minimum. -/
theorem original_minimum_le_rayleigh (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (E : ℝ) (hE : ∀ p : CorrelatedState, E ≤ correlatedEnergy Z A s lam p)
    (U : SpinDomain) (hU : U ∈ fermionicSpace) (hM : 0 < spinMassReal U U) :
    E ≤ (spinFreeForm s Z A U U + lam * HFExactResponse.CoulombModel.spinRepulsionForm U U) /
      spinMassReal U U := by
  let c : ℝ := ‖spinPhysical U‖⁻¹
  let V : fermionicSpace := ⟨c • U, fermionic_real_smul U hU c⟩
  have hn : ‖spinPhysical U‖ ≠ 0 := by
    intro h
    rw [spinMassReal_diagonal, h, zero_pow (by decide : 2 ≠ 0)] at hM
    exact (lt_irrefl 0 hM)
  have hm : ‖spinPhysical V.val‖ ^ 2 = 1 := by
    change ‖(spinPhysical.restrictScalars ℝ) (c • U)‖ ^ 2 = 1
    rw [map_smul, norm_smul, ContinuousLinearMap.coe_restrictScalars']
    dsimp only [c]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn, one_pow]
  have he := hE (normalizedState V hm)
  rw [normalizedState_energy] at he
  have hid : spinFreeForm s Z A V.val V.val +
      lam * HFExactResponse.CoulombModel.spinRepulsionForm V.val V.val =
      (spinFreeForm s Z A U U + lam * HFExactResponse.CoulombModel.spinRepulsionForm U U) /
        spinMassReal U U := by
    change spinFreeForm s Z A (c • U) (c • U) +
      lam * HFExactResponse.CoulombModel.spinRepulsionForm (c • U) (c • U) = _
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, spinMassReal_diagonal, c]
    field_simp
  exact he.trans_eq hid

/-- A double-excitation trial is normalized inside the original continuum
fermionic class and compared to its unrestricted exact minimum. -/
theorem physical_double_trial_bound (s lam : ℝ) (Z : N → ℝ) (A : N → Position)
    (E : ℝ) (hE : ∀ p : CorrelatedState, E ≤ correlatedEnergy Z A s lam p)
    (U V : SpinDomain) (hU : U ∈ fermionicSpace) (hV : V ∈ fermionicSpace)
    (hmU : spinMassReal U U = 1) (hmV : spinMassReal V V = 1) (t : ℝ)
    (hden : 0 < 1 + 2 * t * lam * spinMassReal U V + t ^ 2 * lam ^ 2) :
    E ≤ (spinFreeForm s Z A U U + lam * HFExactResponse.CoulombModel.spinRepulsionForm U U +
      2 * t * lam * spinFreeForm s Z A U V +
      2 * t * lam ^ 2 * HFExactResponse.CoulombModel.spinRepulsionForm U V +
      t ^ 2 * lam ^ 2 * spinFreeForm s Z A V V +
      t ^ 2 * lam ^ 3 * HFExactResponse.CoulombModel.spinRepulsionForm V V) /
        (1 + 2 * t * lam * spinMassReal U V + t ^ 2 * lam ^ 2) := by
  let Y : SpinDomain := U + (t * lam) • V
  have hY : Y ∈ fermionicSpace := fermionicSpace.add_mem hU (fermionic_real_smul V hV (t * lam))
  have hm : spinMassReal Y Y = 1 + 2 * t * lam * spinMassReal U V + t ^ 2 * lam ^ 2 := by
    rw [bilinear_quadratic_add spinMassReal spinMassReal_symmetric U V (t * lam), hmU, hmV]
    ring
  have hh := original_minimum_le_rayleigh s lam Z A E hE Y hY (hm.symm ▸ hden)
  rw [hm] at hh
  have hfree : spinFreeForm s Z A Y Y = spinFreeForm s Z A U U +
      2 * (t * lam) * spinFreeForm s Z A U V + (t * lam) ^ 2 * spinFreeForm s Z A V V :=
    bilinear_quadratic_add (E := SpinDomain) (spinFreeForm s Z A)
      (spinFreeForm_symmetric s Z A) U V (t * lam)
  have hrep : HFExactResponse.CoulombModel.spinRepulsionForm Y Y =
      HFExactResponse.CoulombModel.spinRepulsionForm U U +
      2 * (t * lam) * HFExactResponse.CoulombModel.spinRepulsionForm U V +
      (t * lam) ^ 2 * HFExactResponse.CoulombModel.spinRepulsionForm V V :=
    bilinear_quadratic_add (E := SpinDomain) HFExactResponse.CoulombModel.spinRepulsionForm
      HFExactResponse.CoulombModel.spinRepulsionForm_symmetric U V (t * lam)
  have he : spinFreeForm s Z A Y Y + lam * HFExactResponse.CoulombModel.spinRepulsionForm Y Y =
      spinFreeForm s Z A U U + lam * HFExactResponse.CoulombModel.spinRepulsionForm U U +
      2 * t * lam * spinFreeForm s Z A U V +
      2 * t * lam ^ 2 * HFExactResponse.CoulombModel.spinRepulsionForm U V +
      t ^ 2 * lam ^ 2 * spinFreeForm s Z A V V +
      t ^ 2 * lam ^ 3 * HFExactResponse.CoulombModel.spinRepulsionForm V V := by
    calc
      _ = (spinFreeForm s Z A U U + 2 * (t * lam) * spinFreeForm s Z A U V +
          (t * lam) ^ 2 * spinFreeForm s Z A V V) + lam *
          (HFExactResponse.CoulombModel.spinRepulsionForm U U +
          2 * (t * lam) * HFExactResponse.CoulombModel.spinRepulsionForm U V +
          (t * lam) ^ 2 * HFExactResponse.CoulombModel.spinRepulsionForm V V) :=
        congrArg₂ (fun x y : ℝ => x + lam * y) hfree hrep
      _ = _ := by ring
  rwa [he] at hh

end Research.HFPhysicalTrial
