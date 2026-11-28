import Research.HFCoulombGroundState
import Research.HFBirmanSchwingerGap

/-!
# Actual isolation of the negative Coulomb ground eigenspace

The gap is above the entire actual weak ground eigenspace. It is derived
from compactness; no simplicity or gap assumption is supplied.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoulombGap

open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFCoulombGroundState
open scoped InnerProductSpace

abbrev Position := Research.HFFormExtension.Position

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : InnerProductSpace ℝ HFCoulombOperator.Physical := inferInstance
local instance : NormedSpace ℝ HFCoulombOperator.Physical := inferInstance

variable {N : Type*} [Fintype N]

def IsWeakEigenstate (s : ℝ) (Z : N → ℝ) (A : N → Position) (ε : ℝ) (u : Domain) : Prop :=
  ∀ v : Domain, coulombForm s Z A u v = ε * massForm u v

def OrthogonalToEigenspace (s : ℝ) (Z : N → ℝ) (A : N → Position) (ε : ℝ)
    (v : Domain) : Prop :=
  ∀ g : Domain, IsWeakEigenstate s Z A ε g →
    ⟪physical (Fin 3) v, physical (Fin 3) g⟫_ℂ = 0

theorem exists_gap_at_threshold
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (β : ℝ) (hβ : 0 < β) (hnorm : ‖schwinger s β Z A‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Domain,
      (∀ g : Domain,
        (∀ t : Domain, coulombForm s Z A g t = -β * massForm g t) →
          ⟪physical (Fin 3) v, physical (Fin 3) g⟫_ℝ = 0) →
        (-β + δ) * massSquared v ≤ coulombForm s Z A v v := by
  have hfree (v : Domain) : β * ‖inclusion v‖ ^ 2 ≤ freeForm s β v v := by
    rw [freeForm_diagonal]
    change β * massSquared v ≤ (s / 2) * gradientSquared v + β * massSquared v
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (gradientSquared_nonneg v))
  obtain ⟨δ, hδ, hgap⟩ := HFBirmanSchwingerGap.exists_gap_above_weak_ground
    (freeForm s β) (freeForm_coercive s hs β hβ) (freeForm_symmetric s β)
    (nuclearWeight Z A) (nuclearWeight_compact Z A) hnorm inclusion β hβ hfree
  refine ⟨δ, hδ, ?_⟩
  intro v hv
  have h := hgap v (fun g hg => hv g (fun t => by
    have he := freeForm_sub_nuclear s β Z hZ A g t
    rw [hg] at he
    linarith))
  rw [freeForm_sub_weight s β Z hZ A v] at h
  change δ * massSquared v ≤ coulombForm s Z A v v + β * massSquared v at h
  nlinarith

/-- A normalized actual negative Coulomb ground state exists, and its whole
weak eigenspace is separated from its physical orthogonal complement.
The eigenspace is not assumed to be one dimensional. -/
theorem exists_isolated_negative_ground
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    ∃ (ε δ : ℝ) (u : Domain), ε < 0 ∧ 0 < δ ∧ massSquared u = 1 ∧
      coulombForm s Z A u u = ε ∧
      IsWeakEigenstate s Z A ε u ∧
      (∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v) ∧
      ∀ v : Domain, OrthogonalToEigenspace s Z A ε v →
          (ε + δ) * massSquared v ≤ coulombForm s Z A v v := by
  obtain ⟨trial, _, htrial⟩ := HFCoulombTrial.exists_negative_normalized_trial s hs Z hZ A hpos
  obtain ⟨β, hβ, hnorm⟩ := exists_schwinger_threshold_of_negative_trial s hs Z hZ A trial htrial
  obtain ⟨u, hm, heq, hb⟩ := exists_normalized_ground_at_threshold s hs Z hZ A β hβ hnorm
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_at_threshold s hs Z hZ A β hβ hnorm
  refine ⟨-β, δ, u, neg_neg_of_pos hβ, hδ, hm, ?_, heq, hb, ?_⟩
  · simpa only [massForm_diagonal, hm, mul_one] using heq u
  · intro v hv
    apply hgap v
    intro g hg
    rw [physical_real_inner_eq, hv g hg]
    rfl

end Research.HFCoulombGap
