import Research.HFTensorSpectral
import Research.HFExactResponse

/-!
# Two actual spin symmetries selecting the singlet sector

The transformations act only on the four physical spin components. Each
component remains a full complex Sobolev function on R⁶.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFExactSpinSymmetry

open Research.HFSobolev Research.HFTensorSpectral Research.HFSlaterDomain
open scoped BigOperators

abbrev SpinIndex := Fin 2 × Fin 2
abbrev SpinDomain := Research.HFExactResponse.CoulombModel.SpinDomain

local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance

def diagonalSign : SpinDomain →L[ℂ] SpinDomain :=
  ContinuousLinearMap.pi (fun st => if st.1 = st.2 then
    -ContinuousLinearMap.proj st else ContinuousLinearMap.proj st)

def spinFlip : SpinDomain →L[ℂ] SpinDomain :=
  ContinuousLinearMap.pi (fun st => -ContinuousLinearMap.proj (st.1.rev, st.2.rev))

theorem diagonalSign_apply (U : SpinDomain) (st : SpinIndex) :
    diagonalSign U st = if st.1 = st.2 then -U st else U st := by
  by_cases h : st.1 = st.2 <;> simp [diagonalSign, h]

theorem spinFlip_apply (U : SpinDomain) (st : SpinIndex) :
    spinFlip U st = -U (st.1.rev, st.2.rev) := rfl

theorem diagonalSign_involution (U : SpinDomain) : diagonalSign (diagonalSign U) = U := by
  funext st
  by_cases h : st.1 = st.2 <;> simp [diagonalSign_apply, h]

theorem spinFlip_involution (U : SpinDomain) : spinFlip (spinFlip U) = U := by
  funext st
  simp only [spinFlip_apply, Fin.rev_rev, neg_neg]

def quadraticSum (B : TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) (U : SpinDomain) : ℝ :=
  ∑ st : SpinIndex, B (U st) (U st)

theorem diagonalSign_quadratic (B : TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) (U : SpinDomain) :
    quadraticSum B (diagonalSign U) = quadraticSum B U := by
  apply Finset.sum_congr rfl
  intro st _
  by_cases h : st.1 = st.2
  · simp only [diagonalSign_apply, h, ite_true, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  · simp only [diagonalSign_apply, h, ite_false]

theorem spinFlip_quadratic (B : TwoDomain →L[ℝ] TwoDomain →L[ℝ] ℝ) (U : SpinDomain) :
    quadraticSum B (spinFlip U) = quadraticSum B U := by
  simp only [quadraticSum, spinFlip_apply, map_neg, ContinuousLinearMap.neg_apply,
    neg_neg, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  rw [h0, h1]
  ring

theorem diagonalSign_mass (U : SpinDomain) :
    (∑ st : SpinIndex, ‖physical Research.HFDilation.Coord (diagonalSign U st)‖ ^ 2) =
      ∑ st : SpinIndex, ‖physical Research.HFDilation.Coord (U st)‖ ^ 2 := by
  simpa only [quadraticSum, Research.HFTwoElectronOperator.massForm_diagonal,
    Research.HFTwoElectronForms.massSquared] using
    diagonalSign_quadratic Research.HFTwoElectronOperator.massForm U

theorem spinFlip_mass (U : SpinDomain) :
    (∑ st : SpinIndex, ‖physical Research.HFDilation.Coord (spinFlip U st)‖ ^ 2) =
      ∑ st : SpinIndex, ‖physical Research.HFDilation.Coord (U st)‖ ^ 2 := by
  simpa only [quadraticSum, Research.HFTwoElectronOperator.massForm_diagonal,
    Research.HFTwoElectronForms.massSquared] using
    spinFlip_quadratic Research.HFTwoElectronOperator.massForm U

variable {N : Type*} [Fintype N]

theorem diagonalSign_coulomb (s lam : ℝ) (Z : N → ℝ)
    (A : N → Research.HFFormExtension.Position) (U : SpinDomain) :
    (∑ st : SpinIndex, Research.HFTwoElectronOperator.coulombForm s lam Z A
      (diagonalSign U st) (diagonalSign U st)) =
      ∑ st : SpinIndex, Research.HFTwoElectronOperator.coulombForm s lam Z A (U st) (U st) :=
  diagonalSign_quadratic _ U

theorem spinFlip_coulomb (s lam : ℝ) (Z : N → ℝ)
    (A : N → Research.HFFormExtension.Position) (U : SpinDomain) :
    (∑ st : SpinIndex, Research.HFTwoElectronOperator.coulombForm s lam Z A
      (spinFlip U st) (spinFlip U st)) =
      ∑ st : SpinIndex, Research.HFTwoElectronOperator.coulombForm s lam Z A (U st) (U st) :=
  spinFlip_quadratic _ U

def Fermionic (U : SpinDomain) : Prop :=
  ∀ st : SpinIndex, swapL2 (physical Research.HFDilation.Coord (U (st.2, st.1))) =
    -physical Research.HFDilation.Coord (U st)

theorem diagonalSign_fermionic {U : SpinDomain} (hU : Fermionic U) : Fermionic (diagonalSign U) := by
  intro st
  by_cases h : st.1 = st.2
  · have h' : st.2 = st.1 := h.symm
    simp only [diagonalSign_apply, if_pos h, if_pos h', map_neg]
    rw [hU st]
  · have h' : st.2 ≠ st.1 := Ne.symm h
    simpa only [diagonalSign_apply, if_neg h, if_neg h'] using hU st

theorem spinFlip_fermionic {U : SpinDomain} (hU : Fermionic U) : Fermionic (spinFlip U) := by
  intro st
  simp only [spinFlip_apply, map_neg]
  rw [hU (st.1.rev, st.2.rev)]

def Singlet (U : SpinDomain) : Prop :=
  U (0, 0) = 0 ∧ U (1, 1) = 0 ∧ U (1, 0) = -U (0, 1)

theorem singlet_diagonalSign {U : SpinDomain} (hU : Singlet U) : diagonalSign U = U := by
  funext st
  rcases st with ⟨σ, τ⟩
  fin_cases σ <;> fin_cases τ <;> simp [diagonalSign_apply, hU.1, hU.2.1]

theorem singlet_spinFlip {U : SpinDomain} (hU : Singlet U) : spinFlip U = U := by
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  funext st
  rcases st with ⟨σ, τ⟩
  fin_cases σ <;> fin_cases τ <;>
    simp [spinFlip_apply, h0, h1, hU.1, hU.2.1, hU.2.2]

/-- The two fixed-state identities force exactly the physical singlet
components. This conclusion is independent of any orbital basis. -/
theorem singlet_of_fixed {U : SpinDomain} (hD : diagonalSign U = U) (hF : spinFlip U = U) :
    Singlet U := by
  have hdiag (i : Fin 2) : U (i, i) = 0 := by
    have hh := congrArg (fun W : SpinDomain => W (i, i)) hD
    simp only [diagonalSign_apply, ite_true] at hh
    have ha : U (i, i) + U (i, i) = 0 := eq_neg_iff_add_eq_zero.mp hh.symm
    have hs : (2 : ℂ) • U (i, i) = 0 := by simpa only [two_smul] using ha
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have h10 := congrArg (fun W : SpinDomain => W (0, 1)) hF
  change -U (1, 0) = U (0, 1) at h10
  exact ⟨hdiag 0, hdiag 1, (neg_eq_iff_eq_neg).mp h10⟩

open scoped InnerProductSpace

def physicalOverlap (G U : SpinDomain) : ℂ :=
  ∑ st : SpinIndex, ⟪physical Research.HFDilation.Coord (G st),
    physical Research.HFDilation.Coord (U st)⟫_ℂ

theorem physicalOverlap_smul (G U : SpinDomain) (c : ℂ) :
    physicalOverlap G (c • U) = c * physicalOverlap G U := by
  simp only [physicalOverlap, Pi.smul_apply, map_smul, inner_smul_right, Finset.mul_sum]

theorem diagonalSign_overlap {G : SpinDomain} (hG : Singlet G) (U : SpinDomain) :
    physicalOverlap G (diagonalSign U) = physicalOverlap G U := by
  simp only [physicalOverlap, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [diagonalSign_apply, hG.1, hG.2.1]

theorem spinFlip_overlap {G : SpinDomain} (hG : Singlet G) (U : SpinDomain) :
    physicalOverlap G (spinFlip U) = physicalOverlap G U := by
  have h0 : (0 : Fin 2).rev = 1 := rfl
  have h1 : (1 : Fin 2).rev = 0 := rfl
  simp only [physicalOverlap, spinFlip_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1,
    hG.1, hG.2.1, hG.2.2, map_zero, map_neg, inner_zero_left, inner_neg_left, inner_neg_right]
  ring

theorem diagonalSign_fixed_of_same_line {G U : SpinDomain} (hG : Singlet G)
    (hO : physicalOverlap G U ≠ 0) (hline : ∃ c : ℂ, diagonalSign U = c • U) :
    diagonalSign U = U := by
  obtain ⟨c, hc⟩ := hline
  have hh := diagonalSign_overlap hG U
  rw [hc, physicalOverlap_smul] at hh
  have hc1 : c = 1 := mul_right_cancel₀ hO (by simpa only [one_mul] using hh)
  rw [hc, hc1, one_smul]

theorem spinFlip_fixed_of_same_line {G U : SpinDomain} (hG : Singlet G)
    (hO : physicalOverlap G U ≠ 0) (hline : ∃ c : ℂ, spinFlip U = c • U) :
    spinFlip U = U := by
  obtain ⟨c, hc⟩ := hline
  have hh := spinFlip_overlap hG U
  rw [hc, physicalOverlap_smul] at hh
  have hc1 : c = 1 := mul_right_cancel₀ hO (by simpa only [one_mul] using hh)
  rw [hc, hc1, one_smul]

theorem singlet_of_invariant_line {G U : SpinDomain} (hG : Singlet G)
    (hO : physicalOverlap G U ≠ 0)
    (hD : ∃ c : ℂ, diagonalSign U = c • U)
    (hF : ∃ c : ℂ, spinFlip U = c • U) : Singlet U :=
  singlet_of_fixed (diagonalSign_fixed_of_same_line hG hO hD)
    (spinFlip_fixed_of_same_line hG hO hF)

end Research.HFExactSpinSymmetry
