import Research.HFCompactSpectral
import Research.HFSecondOrderCore
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Birman--Schwinger reduction on a full coercive form domain

The compact operator is constructed from a genuine form-domain multiplier.
The norm crossing produces a weak eigenstate and a lower bound valid for
every vector of the full form domain.
-/

noncomputable section

namespace Research.HFBirmanSchwinger

open Filter InnerProductSpace Research.HFSecondOrderCore
open scoped Topology InnerProductSpace

variable {D F : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def response (B : D →L[ℝ] D →L[ℝ] ℝ) (W : D →L[ℝ] F) : F →L[ℝ] D :=
  (ContinuousLinearMap.inverse (continuousLinearMapOfBilin B)).comp W.adjoint

def operator (B : D →L[ℝ] D →L[ℝ] ℝ) (W : D →L[ℝ] F) : F →L[ℝ] F :=
  W.comp (response B W)

theorem response_equation (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (W : D →L[ℝ] F) (f : F) (v : D) :
    B (response B W f) v = ⟪f, W v⟫_ℝ := by
  have hi : ContinuousLinearMap.inverse (continuousLinearMapOfBilin B) =
      hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv hB.continuousLinearEquivOfBilin
  rw [← hB.continuousLinearEquivOfBilin_apply]
  simp only [response, hi, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

theorem operator_symmetric (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (W : D →L[ℝ] F) (f g : F) :
    ⟪operator B W f, g⟫_ℝ = ⟪f, operator B W g⟫_ℝ := by
  change ⟪W (response B W f), g⟫_ℝ = ⟪f, W (response B W g)⟫_ℝ
  rw [real_inner_comm, ← response_equation B hB W g, hsym, response_equation B hB W f]

theorem operator_nonnegative (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (W : D →L[ℝ] F) (f : F) : 0 ≤ ⟪operator B W f, f⟫_ℝ := by
  change 0 ≤ ⟪W (response B W f), f⟫_ℝ
  rw [real_inner_comm, ← response_equation B hB W f]
  exact coercive_nonneg hB _

theorem operator_compact (B : D →L[ℝ] D →L[ℝ] ℝ) (W : D →L[ℝ] F)
    (hW : IsCompactOperator W) : IsCompactOperator (operator B W) :=
  hW.comp_clm (response B W)

theorem operator_norm_le (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (W : D →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ u, ‖W u‖ ^ 2 ≤ c * B u u) :
    ‖operator B W‖ ≤ c := by
  apply (operator B W).opNorm_le_bound hc
  intro f
  have hb := hbound (response B W f)
  rw [response_equation B hB W f] at hb
  have hi := real_inner_le_norm f (W (response B W f))
  change ‖operator B W f‖ ^ 2 ≤ c * ⟪f, operator B W f⟫_ℝ at hb
  change ⟪f, operator B W f⟫_ℝ ≤ ‖f‖ * ‖operator B W f‖ at hi
  have hh := mul_le_mul_of_nonneg_left hi hc
  by_cases hz : ‖operator B W f‖ = 0
  · rw [hz]
    positivity
  · have hn := lt_of_le_of_ne (norm_nonneg (operator B W f)) (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hn).mp
    nlinarith

/-- The condition at the Birman--Schwinger threshold supplies the form
lower bound for all competitors, without any minimizer input. -/
theorem form_bound_of_operator_norm_le_one
    (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (W : D →L[ℝ] F)
    (hK : ‖operator B W‖ ≤ 1) (u : D) : ‖W u‖ ^ 2 ≤ B u u := by
  let z := response B W (W u)
  have hzu : B z u = ‖W u‖ ^ 2 := by
    rw [response_equation B hB W (W u), real_inner_self_eq_norm_sq]
  have hzz : B z z = ⟪W u, operator B W (W u)⟫_ℝ :=
    response_equation B hB W (W u) z
  have hKn : ‖operator B W (W u)‖ ≤ ‖W u‖ := by
    exact ((operator B W).le_opNorm _).trans (by nlinarith [norm_nonneg (W u)])
  have hzzb : B z z ≤ ‖W u‖ ^ 2 := by
    rw [hzz]
    calc
      _ ≤ ‖W u‖ * ‖operator B W (W u)‖ := real_inner_le_norm _ _
      _ ≤ ‖W u‖ * ‖W u‖ := mul_le_mul_of_nonneg_left hKn (norm_nonneg _)
      _ = _ := by ring
  have hp := coercive_nonneg hB (u - z)
  simp only [map_sub, ContinuousLinearMap.sub_apply, hsym u z, hzu] at hp
  linarith

theorem operator_contDiffAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (B : P → D →L[ℝ] D →L[ℝ] ℝ) (W : D →L[ℝ] F)
    (p : P) (hB : IsCoercive (B p)) {n : WithTop ℕ∞}
    (hreg : ContDiffAt ℝ n B p) :
    ContDiffAt ℝ n (fun q => operator (B q) W) p := by
  have hform : ContDiffAt ℝ n (fun q => continuousLinearMapOfBilin (B q)) p :=
    contDiffAt_const.clm_comp hreg
  have hinv := (contDiffAt_map_inverse hB.continuousLinearEquivOfBilin (n := n)).comp p hform
  exact contDiffAt_const.clm_comp (hinv.clm_comp contDiffAt_const)

/-- At norm one an actual weak eigenvector realizes the lower form bound. -/
theorem exists_weak_ground_at_norm_one
    (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (W : D →L[ℝ] F)
    (hW : IsCompactOperator W) (hnorm : ‖operator B W‖ = 1) :
    ∃ u : D, W u ≠ 0 ∧ (∀ v, B u v = ⟪W u, W v⟫_ℝ) ∧
      ∀ v, ‖W v‖ ^ 2 ≤ B v v := by
  have hne : operator B W ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  obtain ⟨f, hf, heig⟩ := Research.HFCompactSpectral.exists_unit_top_eigenvector
    (operator B W) (operator_compact B W hW) (operator_symmetric B hB hsym W)
    (operator_nonnegative B hB W) hne
  have hWf : W (response B W f) = f := by
    simpa only [hnorm, one_smul] using heig
  refine ⟨response B W f, ?_, ?_, form_bound_of_operator_norm_le_one B hB hsym W hnorm.le⟩
  · rw [hWf]
    intro hf0
    simp [hf0] at hf
  · intro v
    rw [hWf, response_equation B hB W f]

end Research.HFBirmanSchwinger
