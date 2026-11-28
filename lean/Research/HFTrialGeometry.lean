import Research.HFDetunedResponse
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Actual positive ground continuity and virtual trial transport

The unique nonnegative ground fixes phase. Its strong H¹ continuity follows
from the actual nuclear form continuity and the actual isolated ground gap.
Fixed virtual trials are then projected and normalized at nearby geometries.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFTrialGeometry

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFVirtualSpace Research.HFBalancedProfiles Research.HFClusterLowMode
open scoped Topology BigOperators InnerProductSpace

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N]

/-- Genuine strong H¹ continuity of the actual nonnegative normalized ground
under arbitrary nuclear displacements, including coincident nuclei. -/
theorem positive_ground_continuous (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    Continuous (fun A : N → Position => (positiveReference s hs Z hZ A hpos).orbital) := by
  apply continuous_iff_seqContinuous.mpr
  intro An A hA
  let u := fun n => (positiveReference s hs Z hZ (An n) hpos).orbital
  obtain ⟨K, _, hb⟩ := HFGroundContinuity.uniform_nonpositive_form_bound s hs Z hZ
  have hm (n : ℕ) : massSquared (u n) = 1 :=
    (positiveReference s hs Z hZ (An n) hpos).normalized
  have hK : ∀ n, ‖u n‖ ^ 2 ≤ K := by
    intro n
    apply hb (An n) (u n) (hm n)
    exact (positiveReference_energy s hs Z hZ (An n) hpos).le.trans
      (HFGroundContinuity.groundEnergy_negative s hs Z hZ (An n) hpos).le
  have hz (n : ℕ) : coulombForm s Z (An n) (u n) (u n) -
      HFClusterSeparation.groundEnergy s hs Z hZ (An n) hpos * massSquared (u n) = 0 := by
    rw [hm, mul_one, positiveReference_energy]
    exact sub_self _
  have he := fixed_excess_tendsto s hs Z hZ hpos A An hA u 1 hm K (.of_forall hK)
    (show Tendsto (fun n => coulombForm s Z (An n) (u n) (u n) -
      HFClusterSeparation.groundEnergy s hs Z hZ (An n) hpos * massSquared (u n)) atTop (𝓝 0) from
      tendsto_const_nhds.congr' (.of_forall (fun n => (hz n).symm)))
  have h := tendsto_profile_of_excess s hs Z hZ A hpos u
    (fun n => positiveReference_nonnegative s hs Z hZ (An n) hpos) 1
    (tendsto_const_nhds.congr' (.of_forall (fun n => (hm n).symm))) he
  simpa only [Real.sqrt_one, Complex.ofReal_one, one_smul] using h

/-- Project a fixed actual trial onto the new actual ground complement. -/
def transportedProjection (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position) : Domain :=
  v - massOverlap (positiveReference s hs Z hZ A hpos).orbital v •
    (positiveReference s hs Z hZ A hpos).orbital

theorem transportedProjection_continuous (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) :
    Continuous (transportedProjection s hs Z hZ hpos v) := by
  have hφ := positive_ground_continuous s hs Z hZ hpos
  have ha : Continuous (fun A : N → Position =>
      massOverlap (positiveReference s hs Z hZ A hpos).orbital v) :=
    ((physical (Fin 3)).continuous.comp hφ).inner continuous_const
  exact continuous_const.sub (ha.smul hφ)

theorem transportedProjection_orthogonal (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position) :
    massOverlap (positiveReference s hs Z hZ A hpos).orbital
      (transportedProjection s hs Z hZ hpos v A) = 0 := by
  simp only [transportedProjection, map_sub, map_smul,
    (positiveReference s hs Z hZ A hpos).massOverlap_self, smul_eq_mul, mul_one, sub_self]

theorem transportedProjection_eq (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position)
    (hv : massOverlap (positiveReference s hs Z hZ A hpos).orbital v = 0) :
    transportedProjection s hs Z hZ hpos v A = v := by
  simp only [transportedProjection, hv, zero_smul, sub_zero]

def transportedTrial (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position) : Domain :=
  ‖physical (Fin 3) (transportedProjection s hs Z hZ hpos v A)‖⁻¹ •
    transportedProjection s hs Z hZ hpos v A

theorem transportedTrial_orthogonal (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position) :
    massOverlap (positiveReference s hs Z hZ A hpos).orbital
      (transportedTrial s hs Z hZ hpos v A) = 0 := by
  rw [transportedTrial, ContinuousLinearMap.map_smul_of_tower, transportedProjection_orthogonal, smul_zero]

theorem transportedTrial_mass (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position)
    (hn : ‖physical (Fin 3) (transportedProjection s hs Z hZ hpos v A)‖ ≠ 0) :
    massSquared (transportedTrial s hs Z hZ hpos v A) = 1 := by
  simp only [massSquared, transportedTrial, ContinuousLinearMap.map_smul_of_tower, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn, one_pow]

theorem transportedTrial_eq (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position)
    (hm : massSquared v = 1)
    (hv : massOverlap (positiveReference s hs Z hZ A hpos).orbital v = 0) :
    transportedTrial s hs Z hZ hpos v A = v := by
  have hn : ‖physical (Fin 3) v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [one_pow] using hm
  simp only [transportedTrial, transportedProjection_eq s hs Z hZ hpos v A hv,
    hn, inv_one, one_smul]

theorem transportedTrial_continuousAt (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position)
    (hn : ‖physical (Fin 3) (transportedProjection s hs Z hZ hpos v A)‖ ≠ 0) :
    ContinuousAt (transportedTrial s hs Z hZ hpos v) A := by
  have hp := (transportedProjection_continuous s hs Z hZ hpos v).continuousAt (x := A)
  exact (((physical (Fin 3)).continuous.continuousAt.comp hp).norm.inv₀ hn).smul hp

/-- Actual Coulomb trial coupling is continuous in the full H¹ topology. -/
theorem coupling_continuous :
    Continuous (fun p : Domain × Domain => HFCoulombMixing.coupling p.1 p.2) := by
  let Q := HFCoulombInteraction.realInteractionCurried 0
  have h : Continuous (fun p : Domain × Domain => Q p.1 p.2 p.1 p.2) :=
    (((Q.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_fst).clm_apply continuous_snd
  exact h

theorem reference_energy_continuous (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    Continuous (fun A : N → Position => (positiveReference s hs Z hZ A hpos).energy) := by
  have he (A : N → Position) := HFGroundGeometry.reference_energy_eq s hs Z hZ A hpos
    (positiveReference s hs Z hZ A hpos)
  simpa only [he] using HFGroundContinuity.groundEnergy_continuous s hs Z hZ hpos

theorem trial_excess_continuousAt (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (v : Domain) (A : N → Position)
    (hn : ‖physical (Fin 3) (transportedProjection s hs Z hZ hpos v A)‖ ≠ 0) :
    ContinuousAt (fun B : N → Position =>
      excess (positiveReference s hs Z hZ B hpos) (transportedTrial s hs Z hZ hpos v B)) A := by
  have hu := transportedTrial_continuousAt s hs Z hZ hpos v A hn
  have hq := ((HFNuclearContinuity.coulombForm_continuous_geometry s Z).continuousAt.clm_apply hu).clm_apply hu
  have hm := ((physical (Fin 3)).continuous.continuousAt.comp hu).norm.pow 2
  exact hq.sub ((reference_energy_continuous s hs Z hZ hpos).continuousAt.mul hm)

end Research.HFTrialGeometry
