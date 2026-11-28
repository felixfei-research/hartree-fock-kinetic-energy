import Research.HFBirmanSchwinger
import Research.HFCoulombCompactness
import Research.HFCoulombTrial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual negative Coulomb ground states by the Birman--Schwinger threshold

All wave functions belong to the full complex distributional H¹(R³).
The nuclear multiplier and its compactness are the actual Coulomb ones.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoulombGroundState

open MeasureTheory Filter Set InnerProductSpace
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFCoulombCompactness
open scoped Topology InnerProductSpace

abbrev Position := Research.HFFormExtension.Position

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

def freeForm (s β : ℝ) : Domain →L[ℝ] Domain →L[ℝ] ℝ :=
  (s / 2) • gradientForm + β • massForm

theorem freeForm_diagonal (s β : ℝ) (u : Domain) :
    freeForm s β u u = (s / 2) * gradientSquared u + β * massSquared u := by
  simp only [freeForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, gradientForm_diagonal, massForm_diagonal]

theorem freeForm_symmetric (s β : ℝ) (u v : Domain) :
    freeForm s β u v = freeForm s β v u := by
  simp only [freeForm, gradientForm, massForm, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
    pullbackInner_apply, real_inner_comm]

theorem freeForm_coercive (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ : 0 < β) :
    IsCoercive (freeForm s β) := by
  refine ⟨min (s / 2) β, lt_min (by positivity) hβ, ?_⟩
  intro u
  have hg := mul_le_mul_of_nonneg_right (min_le_left (s / 2) β) (gradientSquared_nonneg u)
  have hm := mul_le_mul_of_nonneg_right (min_le_right (s / 2) β) (massSquared_nonneg u)
  rw [freeForm_diagonal, mul_assoc, ← pow_two, formDomain_norm_identity]
  nlinarith

theorem freeForm_contDiff (s : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (freeForm s) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

variable {N : Type*} [Fintype N]

def nuclearWeight (Z : N → ℝ) (A : N → Position) : Domain →L[ℝ] NuclearTarget N :=
  (nuclearWeightMap Z A).restrictScalars ℝ

theorem nuclearWeight_norm_sq (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u : Domain) :
    ‖nuclearWeight Z A u‖ ^ 2 = ∑ j, Z j * ∫ x, nuclearDensity (A j) u x :=
  nuclearWeightMap_norm_sq Z hZ A u

theorem nuclearWeight_compact (Z : N → ℝ) (A : N → Position) :
    IsCompactOperator (nuclearWeight Z A) := nuclearWeightMap_compact Z A

def schwinger (s β : ℝ) (Z : N → ℝ) (A : N → Position) :
    NuclearTarget N →L[ℝ] NuclearTarget N :=
  HFBirmanSchwinger.operator (freeForm s β) (nuclearWeight Z A)

theorem schwinger_contDiffAt (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (A : N → Position)
    (β : ℝ) (hβ : 0 < β) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t => schwinger s t Z A) β :=
  HFBirmanSchwinger.operator_contDiffAt (freeForm s) (nuclearWeight Z A)
    β (freeForm_coercive s hs β hβ) (freeForm_contDiff s n).contDiffAt

theorem freeForm_sub_weight (s β : ℝ) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u : Domain) :
    freeForm s β u u - ‖nuclearWeight Z A u‖ ^ 2 =
      coulombForm s Z A u u + β * massSquared u := by
  rw [freeForm_diagonal, nuclearWeight_norm_sq Z hZ, coulombForm_diagonal]
  ring

theorem exists_schwinger_threshold_of_negative_trial
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u : Domain) (hu : coulombForm s Z A u u < 0) :
    ∃ β : ℝ, 0 < β ∧ ‖schwinger s β Z A‖ = 1 := by
  let q := coulombForm s Z A u u
  let m := massSquared u
  let β₀ := -q / (2 * (m + 1))
  have hm : 0 ≤ m := massSquared_nonneg u
  have hq : q < 0 := hu
  have hβ₀ : 0 < β₀ := div_pos (neg_pos.mpr hq) (by positivity)
  have hβeq : β₀ * (2 * (m + 1)) = -q :=
    div_mul_cancel₀ _ (by positivity)
  have hneg : q + β₀ * m < 0 := by nlinarith
  have hsmall : 1 < ‖schwinger s β₀ Z A‖ := by
    by_contra! h
    have hb := HFBirmanSchwinger.form_bound_of_operator_norm_le_one
      (freeForm s β₀) (freeForm_coercive s hs β₀ hβ₀) (freeForm_symmetric s β₀)
      (nuclearWeight Z A) h u
    have hid := freeForm_sub_weight s β₀ Z hZ A u
    change freeForm s β₀ u u - ‖nuclearWeight Z A u‖ ^ 2 = q + β₀ * m at hid
    linarith
  obtain ⟨C, hC, hb⟩ := finite_nuclei_infinitesimal_bound Z hZ (s / 4) (by positivity)
  let β₁ := max (β₀ + 1) (2 * C + 1)
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h01 : β₀ ≤ β₁ := (by linarith : β₀ ≤ β₀ + 1).trans (le_max_left _ _)
  have hlarge : ‖schwinger s β₁ Z A‖ ≤ (1 / 2 : ℝ) := by
    apply HFBirmanSchwinger.operator_norm_le (freeForm s β₁)
      (freeForm_coercive s hs β₁ hβ₁) (nuclearWeight Z A) (by norm_num)
    intro v
    rw [nuclearWeight_norm_sq Z hZ, freeForm_diagonal]
    have h := hb A v
    have ht := le_max_right (β₀ + 1) (2 * C + 1)
    change 2 * C + 1 ≤ β₁ at ht
    have hmass := massSquared_nonneg v
    nlinarith
  have hcont : ContinuousOn (fun β => ‖schwinger s β Z A‖) (Icc β₀ β₁) := by
    intro β hβ
    exact ((schwinger_contDiffAt s hs Z A β (hβ₀.trans_le hβ.1) 1).continuousAt.norm).continuousWithinAt
  obtain ⟨β, hβ, hnorm⟩ := intermediate_value_Icc' h01 hcont
    (show (1 : ℝ) ∈ Icc ‖schwinger s β₁ Z A‖ ‖schwinger s β₀ Z A‖ from
      ⟨by linarith, hsmall.le⟩)
  exact ⟨β, hβ₀.trans_le hβ.1, hnorm⟩

theorem freeForm_sub_nuclear (s β : ℝ) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (u v : Domain) :
    freeForm s β u v - ⟪nuclearWeight Z A u, nuclearWeight Z A v⟫_ℝ =
      coulombForm s Z A u v + β * massForm u v := by
  rw [show ⟪nuclearWeight Z A u, nuclearWeight Z A v⟫_ℝ =
    ∑ j, Z j * nuclearForm (A j) u v from nuclearWeightMap_inner Z hZ A u v]
  simp only [freeForm, coulombForm, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul]
  ring

/-- The actual norm-one threshold supplies a normalized Coulomb ground state. -/
theorem exists_normalized_ground_at_threshold
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (β : ℝ) (hβ : 0 < β) (hnorm : ‖schwinger s β Z A‖ = 1) :
    ∃ u : Domain, massSquared u = 1 ∧
      (∀ v : Domain, coulombForm s Z A u v = -β * massForm u v) ∧
      ∀ v : Domain, -β * massSquared v ≤ coulombForm s Z A v v := by
  obtain ⟨u, huW, hueq, hubound⟩ := HFBirmanSchwinger.exists_weak_ground_at_norm_one
    (freeForm s β) (freeForm_coercive s hs β hβ) (freeForm_symmetric s β)
    (nuclearWeight Z A) (nuclearWeight_compact Z A) hnorm
  have heq (v : Domain) : coulombForm s Z A u v = -β * massForm u v := by
    have h := freeForm_sub_nuclear s β Z hZ A u v
    rw [hueq] at h
    linarith
  have hbound (v : Domain) : -β * massSquared v ≤ coulombForm s Z A v v := by
    have h := freeForm_sub_weight s β Z hZ A v
    have hb := hubound v
    linarith
  have hu : u ≠ 0 := by
    intro hz
    exact huW (by simp [hz])
  have hp : physical (Fin 3) u ≠ 0 := by
    intro hz
    exact hu (physical_injective (Fin 3) (by simpa using hz))
  have hn : ‖physical (Fin 3) u‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  let c : ℝ := ‖physical (Fin 3) u‖⁻¹
  refine ⟨c • u, ?_, ?_, hbound⟩
  · rw [← massForm_diagonal]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, massForm_diagonal]
    dsimp only [c, massSquared]
    field_simp
  · intro v
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, heq]
    ring

/-- A negative trial gives an attained negative ground energy on the entire
complex Coulomb form domain, together with the actual weak eigen-equation. -/
theorem exists_negative_ground_of_negative_trial
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (trial : Domain) (htrial : coulombForm s Z A trial trial < 0) :
    ∃ (β : ℝ) (u : Domain), 0 < β ∧ massSquared u = 1 ∧
      (∀ v : Domain, coulombForm s Z A u v = -β * massForm u v) ∧
      ∀ v : Domain, -β * massSquared v ≤ coulombForm s Z A v v := by
  obtain ⟨β, hβ, hnorm⟩ := exists_schwinger_threshold_of_negative_trial s hs Z hZ A trial htrial
  obtain ⟨u, hm, heq, hb⟩ := exists_normalized_ground_at_threshold s hs Z hZ A β hβ hnorm
  exact ⟨β, u, hβ, hm, heq, hb⟩

/-- Every finite nonnegative Coulomb nuclear configuration with at least
one positive charge has an actual normalized negative ground state.
Ground-state existence and the energy lower bound are conclusions. -/
theorem exists_negative_ground
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ (ε : ℝ) (u : Domain), ε < 0 ∧ massSquared u = 1 ∧
      coulombForm s Z A u u = ε ∧
      (∀ v : Domain, coulombForm s Z A u v = ε * massForm u v) ∧
      ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v := by
  obtain ⟨trial, _, htrial⟩ := HFCoulombTrial.exists_negative_normalized_trial s hs Z hZ A hpos
  obtain ⟨β, u, hβ, hm, heq, hb⟩ :=
    exists_negative_ground_of_negative_trial s hs Z hZ A trial htrial
  refine ⟨-β, u, neg_neg_of_pos hβ, hm, ?_, heq, hb⟩
  simpa only [massForm_diagonal, hm, mul_one] using heq u

end Research.HFCoulombGroundState
