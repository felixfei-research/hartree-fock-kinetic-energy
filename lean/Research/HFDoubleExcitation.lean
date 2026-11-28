import Research.HFSlaterEnergy
import Research.HFExactResponse
import Research.HFTensorSpectral
import Research.HFCoulombMixing

/-!
# Actual double-excitation matrix elements

The tensor functions belong to the complete distributional H¹(R⁶) domain.
Every matrix element below is identified with the physical Coulomb integral.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFDoubleExcitation

open MeasureTheory Filter
open Research.HFSobolev Research.HFDilation Research.HFTwoElectronForms
open Research.HFSlaterDomain Research.HFWedgeDomain
open scoped InnerProductSpace BigOperators Topology

local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) := inferInstance

private theorem position_join_zero (p : Position × Position) :
    position (joinPositions p) 0 = p.1 := congrArg Prod.fst (split_joinPositions p)

private theorem position_join_one (p : Position × Position) :
    position (joinPositions p) 1 = p.2 := congrArg Prod.snd (split_joinPositions p)

private theorem complex_real_inner_product (z w a b : ℂ) :
    ⟪z * w, a * b⟫_ℝ = (Complex.conjCLE z * a * Complex.conjCLE w * b).re := by
  rw [Complex.inner]
  simp only [map_mul, Complex.conjCLE_apply]
  congr 1
  ring

/-- Off-diagonal repulsion between actual product states is the genuine
four-orbital Coulomb integral, with the complex conjugations in physical order. -/
theorem repulsion_tensor_cross (f g h k : OneDomain) :
    HFTwoElectronOperator.repulsionForm (tensorDomain f g) (tensorDomain h k) =
      (HFCoulombInteraction.interaction 0 f h g k).re := by
  have hr : (HFCoulombInteraction.interaction 0 f h g k).re =
      ∫ p, (HFCoulombInteraction.interactionIntegrand 0 f h g k p).re
        ∂(volume.prod volume) := by
    simpa only [HFCoulombInteraction.interaction, RCLike.re_eq_complex_re] using
      (integral_re (HFCoulombInteraction.interaction_integrable 0 f h g k)).symm
  rw [hr, HFTwoElectronOperator.repulsionForm, HFTwoElectronOperator.potentialForm,
    HFTwoElectronOperator.pullbackInner_apply, MeasureTheory.L2.inner_def]
  have hf := HFTwoElectronOperator.weightedMap_coe HFTwoElectronOperator.repulsion
    (tensorDomain f g)
  have hh := HFTwoElectronOperator.weightedMap_coe HFTwoElectronOperator.repulsion
    (tensorDomain h k)
  rw [tensorDomain_physical] at hf hh
  calc
    _ = ∫ x : Configuration, repulsionKernel x *
        (Complex.conjCLE (physical (Fin 3) f (position x 0)) *
          physical (Fin 3) h (position x 0) *
          Complex.conjCLE (physical (Fin 3) g (position x 1)) *
          physical (Fin 3) k (position x 1)).re := by
      apply integral_congr_ae
      filter_upwards [hf, hh, tensor_ae (physical (Fin 3) f) (physical (Fin 3) g),
        tensor_ae (physical (Fin 3) h) (physical (Fin 3) k)] with x hfx hhx hfg hhk
      rw [hfx, hhx, hfg, hhk, real_inner_smul_left, real_inner_smul_right,
        complex_real_inner_product]
      change Real.sqrt (repulsionKernel x) * (Real.sqrt (repulsionKernel x) * _) = _
      have hn : 0 ≤ repulsionKernel x := inv_nonneg.mpr (norm_nonneg _)
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hn]
    _ = _ := by
      rw [← integral_split]
      apply integral_congr_ae
      exact .of_forall fun p => by
        simp only [repulsionKernel, position_join_zero, position_join_one,
          HFCoulombInteraction.interactionIntegrand, HFCoulombInteraction.kernel,
          HFCoulombInteraction.orbital, sub_zero, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The double-excitation Coulomb coupling used by the separated profiles is
exactly the actual R⁶ repulsion matrix element. -/
theorem double_repulsion (u v : OneDomain) :
    HFTwoElectronOperator.repulsionForm (tensorDomain u u) (tensorDomain v v) =
      HFCoulombMixing.coupling u v := repulsion_tensor_cross u u v v

/-- Orthogonal one-particle orbitals give orthogonal genuine two-particle
product vectors. -/
theorem double_mass_orthogonal (u v : OneDomain)
    (h : ⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ = 0) :
    ⟪physical Coord (tensorDomain u u), physical Coord (tensorDomain v v)⟫_ℂ = 0 := by
  rw [tensorDomain_physical, tensorDomain_physical, tensor_inner, h, zero_mul]

theorem twoL2_real_inner (f g : TwoL2) : ⟪f, g⟫_ℝ = (⟪f, g⟫_ℂ).re := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f g)

theorem double_free_cross_zero {N : Type*} [Fintype N]
    (s : ℝ) (Z : N → ℝ) (A : N → Position) (u v : OneDomain)
    (h : ⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ = 0) :
    HFTwoElectronOperator.coulombForm s 0 Z A (tensorDomain u u) (tensorDomain v v) = 0 := by
  have hg (i : Coord) :
      HFTwoElectronOperator.pullbackInner (gradient Coord i) (tensorDomain u u) (tensorDomain v v) = 0 := by
    rw [HFTwoElectronOperator.pullbackInner_apply, twoL2_real_inner]
    rcases i with ⟨j, i⟩
    fin_cases j
    · change (⟪tensor (gradient (Fin 3) i u) (physical (Fin 3) u),
        tensor (gradient (Fin 3) i v) (physical (Fin 3) v)⟫_ℂ).re = 0
      rw [tensor_inner, h, mul_zero, Complex.zero_re]
    · change (⟪tensor (physical (Fin 3) u) (gradient (Fin 3) i u),
        tensor (physical (Fin 3) v) (gradient (Fin 3) i v)⟫_ℂ).re = 0
      rw [tensor_inner, h, zero_mul, Complex.zero_re]
  have hn (a : Position) (j : Fin 2) :
      HFTwoElectronOperator.nuclearForm a j (tensorDomain u u) (tensorDomain v v) = 0 := by
    rw [HFTwoElectronOperator.nuclearForm, HFTwoElectronOperator.potentialForm,
      HFTwoElectronOperator.pullbackInner_apply, twoL2_real_inner]
    fin_cases j
    · change (⟪HFTwoElectronOperator.weightedMap (HFTwoElectronOperator.nuclear a 0) (tensorDomain u u),
        HFTwoElectronOperator.weightedMap (HFTwoElectronOperator.nuclear a 0) (tensorDomain v v)⟫_ℂ).re = 0
      rw [HFSlaterEnergy.weighted_tensor_first, HFSlaterEnergy.weighted_tensor_first,
        tensor_inner, h, mul_zero, Complex.zero_re]
    · change (⟪HFTwoElectronOperator.weightedMap (HFTwoElectronOperator.nuclear a 1) (tensorDomain u u),
        HFTwoElectronOperator.weightedMap (HFTwoElectronOperator.nuclear a 1) (tensorDomain v v)⟫_ℂ).re = 0
      rw [HFSlaterEnergy.weighted_tensor_second, HFSlaterEnergy.weighted_tensor_second,
        tensor_inner, h, zero_mul, Complex.zero_re]
  simp only [HFTwoElectronOperator.coulombForm, HFTwoElectronOperator.gradientForm,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, hg, hn, Finset.sum_const_zero, mul_zero, zero_mul, sub_zero, add_zero]

theorem double_free_energy {N : Type*} [Fintype N]
    (s : ℝ) (Z : N → ℝ) (A : N → Position) (u : OneDomain) :
    HFTwoElectronOperator.coulombForm s 0 Z A (tensorDomain u u) (tensorDomain u u) =
      2 * HFCoulombOperator.coulombForm s Z A u u * ‖physical (Fin 3) u‖ ^ 2 := by
  rw [HFTensorSpectral.freeForm_eq_electron_sum, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, HFTensorSpectral.electronForm_tensor_first,
    HFTensorSpectral.electronForm_tensor_second]
  ring

abbrev SpinIndex := Fin 2 × Fin 2
abbrev SpinDomain := SpinIndex → TwoDomain

/-- The actual antisymmetric spin singlet built from one arbitrary full H¹ orbital. -/
def closedSpin (u : OneDomain) : SpinDomain := fun st =>
  if st = (0, 1) then HFCoulombMixing.halfAmplitude • tensorDomain u u
  else if st = (1, 0) then -HFCoulombMixing.halfAmplitude • tensorDomain u u else 0

theorem halfAmplitude_sq : HFCoulombMixing.halfAmplitude ^ 2 = (1 / 2 : ℝ) := by
  rw [HFCoulombMixing.halfAmplitude, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem closedSpin_form (B : TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) (u v : OneDomain) :
    (∑ st : SpinIndex, B (closedSpin u st) (closedSpin v st)) =
      B (tensorDomain u u) (tensorDomain v v) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, closedSpin]
  norm_num only [Prod.mk.injEq, Fin.zero_eta, Fin.isValue, zero_ne_one, one_ne_zero,
    and_true, and_false, and_self, ite_true, ite_false]
  simp only [map_zero, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  calc
    _ = 2 * HFCoulombMixing.halfAmplitude ^ 2 * B (tensorDomain u u) (tensorDomain v v) := by ring
    _ = _ := by rw [halfAmplitude_sq]; ring

theorem closedSpin_repulsion (u v : OneDomain) :
    HFExactResponse.CoulombModel.spinRepulsionForm (closedSpin u) (closedSpin v) =
      HFCoulombMixing.coupling u v := by
  rw [HFExactResponse.CoulombModel.spinRepulsionForm_apply, closedSpin_form, double_repulsion]

theorem closedSpin_mass (u : OneDomain) :
    (∑ st : SpinIndex, ‖physical Coord (closedSpin u st)‖ ^ 2) =
      ‖physical (Fin 3) u‖ ^ 4 := by
  have h := closedSpin_form HFTwoElectronOperator.massForm u u
  simp only [HFTwoElectronOperator.massForm, HFTwoElectronOperator.pullbackInner_diagonal,
    tensorDomain_physical, tensor_norm, mul_pow] at h
  simpa only [← pow_add] using h

end Research.HFDoubleExcitation
