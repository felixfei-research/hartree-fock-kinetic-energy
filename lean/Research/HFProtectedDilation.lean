import Research.HFDomainDilation

/-!
# Protection of the actual physical minimum under Coulomb scaling

The full fermionic form domain is transported by the actual normalized R⁶
dilation. Its physical inner product, weak eigen-equation, positive gap,
singlet structure and unit-phase uniqueness are retained.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

namespace Research.HFProtectedDilation

open Research.HFDomainDilation Research.HFExactPhysicalSpace
  Research.HFExactProtection Research.HFDilationVariational
open scoped InnerProductSpace

variable {N : Type*} [Fintype N] {s lam E gap : ℝ}
  {Z : N → ℝ} {A : N → Research.HFDilation.Position}

/-- Every protection field refers to the very same actual dilated state.
The gap is quantified over the full, unnormalized, fermionic H¹ domain. -/
def dilate (P : ProtectedMinimum s lam E gap Z A) (hs : 0 < s) (hlam : 0 < lam) :
    ProtectedMinimum 1 1 ((s / lam ^ 2) * E) ((s / lam ^ 2) * gap)
      (fun j => Z j / lam) (fun j => (lam / s) • A j) := by
  have hc : 0 < s / lam ^ 2 := div_pos hs (pow_pos hlam 2)
  have hmin : IsGlobalMinimum (correlatedEnergy Z A s lam) P.state :=
    fun v => P.value.trans_le (P.lower v)
  have hphysical := (correlated_minimum_scaling Z A hs hlam P.state).mp hmin
  have hvalue : correlatedEnergy (fun j => Z j / lam) (fun j => (lam / s) • A j) 1 1
      (correlatedDilation (s / lam) (div_pos hs hlam) P.state) = (s / lam ^ 2) * E := by
    rw [correlatedEnergy_scaling Z A hs hlam, P.value]
  refine
    { state := correlatedDilation (s / lam) (div_pos hs hlam) P.state
      value := hvalue
      lower := fun v => hvalue.symm.trans_le (hphysical v)
      equation := ?_
      separated := ?_
      singlet := ?_
      unique := ?_ }
  · intro U
    have h := actual_minimum_weak_equation 1
      (correlatedDilation (s / lam) (div_pos hs hlam) P.state) hphysical U
    rw [hvalue] at h
    exact h
  · intro U horth
    obtain ⟨V, rfl⟩ := (fermionicDilation (s / lam) (div_pos hs hlam)).surjective U
    rw [stateDomain_dilation] at horth
    change ⟪spinPhysical (spinDilation (s / lam) (div_pos hs hlam) (stateDomain P.state).val),
      spinPhysical (spinDilation (s / lam) (div_pos hs hlam) V.val)⟫_ℂ = 0 at horth
    rw [spinDilation_inner] at horth
    have h := mul_le_mul_of_nonneg_left (P.separated V horth) hc.le
    change ((s / lam ^ 2) * gap) *
      ‖spinPhysical (spinDilation (s / lam) (div_pos hs hlam) V.val)‖ ^ 2 ≤
      physicalEnergy 1 1 (fun j => Z j / lam) (fun j => (lam / s) • A j)
        (spinDilation (s / lam) (div_pos hs hlam) V.val) -
      ((s / lam ^ 2) * E) * ‖spinPhysical (spinDilation (s / lam) (div_pos hs hlam) V.val)‖ ^ 2
    rw [spinDilation_mass, physicalEnergy_scaling Z A hs hlam]
    convert h using 1 <;> ring
  · rw [stateDomain_dilation]
    exact spinDilation_singlet (s / lam) (div_pos hs hlam) _ P.singlet
  · intro v hv
    obtain ⟨u, rfl⟩ := (correlatedDilation (s / lam) (div_pos hs hlam)).surjective v
    rw [correlatedEnergy_scaling Z A hs hlam] at hv
    have hu : correlatedEnergy Z A s lam u = E := (mul_left_cancel₀ hc.ne') hv
    obtain ⟨c, hcunit, heq⟩ := P.unique u hu
    refine ⟨c, hcunit, ?_⟩
    rw [stateDomain_dilation, stateDomain_dilation]
    change spinDilation (s / lam) (div_pos hs hlam) (stateDomain u).val =
      c • spinDilation (s / lam) (div_pos hs hlam) (stateDomain P.state).val
    rw [heq, map_smul]

theorem dilate_state (P : ProtectedMinimum s lam E gap Z A) (hs : 0 < s) (hlam : 0 < lam) :
    (dilate P hs hlam).state = correlatedDilation (s / lam) (div_pos hs hlam) P.state := rfl

theorem dilate_gap_positive (hs : 0 < s) (hlam : 0 < lam) (hgap : 0 < gap) :
    0 < (s / lam ^ 2) * gap := mul_pos (div_pos hs (pow_pos hlam 2)) hgap

end Research.HFProtectedDilation
