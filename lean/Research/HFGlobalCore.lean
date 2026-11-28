import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Actual graph-form control for the global Hartree--Fock argument

`B = X†X` and `C = X†AX` are finite occupied-space Gram matrices. The
virtual form space may be infinite dimensional: only the occupied index is
finite. No virtual eigenbasis or finite-orbital truncation is used in the
matrix inequality below.

The hypotheses `C ≥ 0` and `C - g B ≥ 0` are the compressions of positivity
and the one-electron form gap `A ≥ g`. The inverse weights and leakage are
defined as actual noncommuting matrix expressions. Their inequalities are
proved, rather than included among the hypotheses.

Graph entry is proved for every normalized occupied frame in the orthogonal
direct-sum representation. Constructing that decomposition from concrete
Sobolev spin-orbitals, the interaction Hessian, and global existence remain
outside this module.
-/

namespace Research.HFGlobalCore

open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace

abbrev Mat (n : Type*) := Matrix n n ℂ

noncomputable def realTrace {n : Type*} [Fintype n] (A : Mat n) : ℝ := (Matrix.trace A).re

noncomputable def graphInverse {n : Type*} [Fintype n] [DecidableEq n]
    (B : Mat n) : Mat n := (1 + B)⁻¹

noncomputable def graphLeakage {n : Type*} [Fintype n] [DecidableEq n]
    (B : Mat n) : ℝ := realTrace (B * graphInverse B)

noncomputable def graphFormEnergy {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Mat n) : ℝ := realTrace (graphInverse B * C)

/-- Right multiplication of a finite frame, whose columns may lie in an
infinite-dimensional form domain. -/
noncomputable def frameRightMul {n V : Type*} [Fintype n]
    [AddCommMonoid V] [Module ℂ V] (Y : n → V) (S : Mat n) : n → V :=
  fun k => ∑ i, S i k • Y i

private theorem frameRightMul_assoc {n V : Type*} [Fintype n]
    [AddCommMonoid V] [Module ℂ V] (Y : n → V) (S T : Mat n) :
    frameRightMul (frameRightMul Y S) T = frameRightMul Y (S * T) := by
  funext k
  simp only [frameRightMul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

private theorem frameRightMul_one {n V : Type*} [Fintype n] [DecidableEq n]
    [AddCommMonoid V] [Module ℂ V] (Y : n → V) : frameRightMul Y (1 : Mat n) = Y := by
  funext k
  simp [frameRightMul, Matrix.one_apply]

private theorem gram_frameRightMul {n V : Type*} [Fintype n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Y : n → V) (S : Mat n) :
    Matrix.gram ℂ (frameRightMul Y S) = S.conjTranspose * Matrix.gram ℂ Y * S := by
  ext i k
  simp only [Matrix.gram_apply, frameRightMul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [starRingEnd_apply]
  ring

/-- Positivity of a trace product does not require its factors to commute. -/
theorem realTrace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Mat n} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    0 ≤ realTrace (A * C) := by
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  have h := (hA.mul_mul_conjTranspose_same Y).trace_nonneg
  apply Complex.nonneg_iff.mp at h
  unfold realTrace
  rw [hY, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact h.1

/-- A positive matrix is bounded by its actual trace times the identity. -/
theorem posSemidef_trace_domination {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n} (hA : A.PosSemidef) :
    (realTrace A • (1 : Mat n) - A).PosSemidef := by
  have hle : A ≤ algebraMap ℝ (Mat n) (realTrace A) := by
    apply le_algebraMap_of_spectrum_le (ha := hA.isHermitian)
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have ht : realTrace A = ∑ j, hA.isHermitian.eigenvalues j := by
      simp [realTrace, hA.isHermitian.trace_eq_sum_eigenvalues]
    rw [ht]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  simpa only [Algebra.algebraMap_eq_smul_one] using hle

/-- For a positive Gram matrix, the true inverse `(I+B)⁻¹` has positive
leakage `I-(I+B)⁻¹` and is bounded below by `(1-trace(leakage)) I`.
The proof does not assume simultaneous diagonalization with the form Gram. -/
theorem graph_inverse_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    {B : Mat n} (hB : B.PosSemidef) :
    0 ≤ graphLeakage B ∧
      (graphInverse B - (1 - graphLeakage B) • (1 : Mat n)).PosSemidef := by
  have hS : (1 + B).PosDef := Matrix.PosDef.one.add_posSemidef hB
  have hdet : IsUnit (1 + B).det := isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)
  have hleft : graphInverse B * (1 + B) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hright : (1 + B) * graphInverse B = 1 := Matrix.mul_nonsing_inv _ hdet
  have hN : (graphInverse B).PosSemidef := hS.inv.posSemidef
  have hNB : graphInverse B * B = 1 - graphInverse B := by
    rw [mul_add, mul_one] at hleft
    exact eq_sub_of_add_eq' hleft
  have hBN : B * graphInverse B = 1 - graphInverse B := by
    rw [add_mul, one_mul] at hright
    exact eq_sub_of_add_eq' hright
  have hfactor : B + B ^ 2 = B * (1 + B) := by rw [mul_add, mul_one, pow_two]
  have hleak : (1 - graphInverse B).PosSemidef := by
    have h := (hB.add (hB.pow 2)).conjTranspose_mul_mul_same (graphInverse B)
    rw [hN.isHermitian.eq, hfactor, Matrix.mul_assoc,
      Matrix.mul_assoc, hright, mul_one, hNB] at h
    exact h
  have htrace : graphLeakage B = realTrace (1 - graphInverse B) := by
    rw [graphLeakage, hBN]
  constructor
  · rw [htrace]
    exact (Complex.nonneg_iff.mp hleak.trace_nonneg).1
  · have h := posSemidef_trace_domination hleak
    rw [← htrace] at h
    convert h using 1
    simp only [sub_smul, one_smul]
    abel

/-- The decisive quantitative form-ball bound. A graph whose true one-body
form energy is at most `ε < g` has leakage at most `ε/g`, and its unnormalized
form norm squared is at most `ε / (1-ε/g)`.

For the manuscript set `ε = λ J₊`. The energy budget follows from the
nonnegative determinant interaction, without assuming a minimizer exists.
In particular `ε ≤ g/512` gives the manuscript's `g/511` bound. -/
theorem competitive_graph_form_control {n : Type*} [Fintype n] [DecidableEq n]
    {B C : Mat n} {g ε : ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hgap : (C - g • B).PosSemidef) (hg : 0 < g) (hsmall : ε < g)
    (hcompetitive : graphFormEnergy B C ≤ ε) :
    0 ≤ graphLeakage B ∧ graphLeakage B ≤ ε / g ∧
      realTrace C ≤ ε / (1 - ε / g) := by
  have hN : (graphInverse B).PosSemidef :=
    (Matrix.PosDef.one.add_posSemidef hB).inv.posSemidef
  have hgaptrace := realTrace_mul_nonneg hN hgap
  have hweighted : g * graphLeakage B ≤ graphFormEnergy B C := by
    unfold realTrace at hgaptrace
    simp only [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.smul_re, smul_eq_mul] at hgaptrace
    unfold graphFormEnergy graphLeakage realTrace
    rw [Matrix.trace_mul_comm B (graphInverse B)]
    linarith
  have hleakbound : graphLeakage B ≤ ε / g :=
    (le_div_iff₀ hg).mpr (by nlinarith)
  obtain ⟨hleaknonneg, hweight⟩ := graph_inverse_lower_bound hB
  have hCtr : 0 ≤ realTrace C := (Complex.nonneg_iff.mp hC.trace_nonneg).1
  have hformtrace := realTrace_mul_nonneg hweight hC
  have hform : (1 - graphLeakage B) * realTrace C ≤ graphFormEnergy B C := by
    unfold realTrace at hformtrace
    simp only [sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.smul_re, smul_eq_mul] at hformtrace
    unfold graphFormEnergy realTrace
    nlinarith
  have hden : 0 < 1 - ε / g := by
    have := (div_lt_one hg).mpr hsmall
    linarith
  refine ⟨hleaknonneg, hleakbound, (le_div_iff₀ hden).mpr ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hleakbound hCtr
  nlinarith

/-- The same bound for two actual vectors in an arbitrary complex form
inner-product space, embedded in an arbitrary complex one-particle space.
Both spaces may be infinite dimensional. The form gap is used on every
linear combination of the columns, which proves the compressed matrix gap.

Here the form norm is the norm of `V`, the ordinary one-particle norm is
the norm of `H`, and `j` is the continuous form-domain inclusion. -/
theorem competitive_hilbert_graph_form_control
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : V →L[ℂ] H) (X : Fin 2 → V) {g ε : ℝ}
    (hg : 0 < g) (hsmall : ε < g)
    (hgap : ∀ v : V, g * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hcompetitive : graphFormEnergy (Matrix.gram ℂ (fun i => j (X i)))
      (Matrix.gram ℂ X) ≤ ε) :
    0 ≤ graphLeakage (Matrix.gram ℂ (fun i => j (X i))) ∧
      graphLeakage (Matrix.gram ℂ (fun i => j (X i))) ≤ ε / g ∧
      (∑ i, ‖X i‖ ^ 2) ≤ ε / (1 - ε / g) := by
  have hB := Matrix.posSemidef_gram ℂ (fun i => j (X i))
  have hC := Matrix.posSemidef_gram ℂ X
  have hgapMatrix :
      (Matrix.gram ℂ X - g • Matrix.gram ℂ (fun i => j (X i))).PosSemidef := by
    refine ⟨hC.isHermitian.sub (hB.smul (le_of_lt hg)).isHermitian, ?_⟩
    intro z
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.star_dotProduct_gram_mulVec, Matrix.star_dotProduct_gram_mulVec]
    have hsum : (∑ i, z i • j (X i)) = j (∑ i, z i • X i) := by
      simp only [map_sum, map_smul]
    rw [hsum, Complex.nonneg_iff]
    constructor
    · simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
        sub_nonneg.mpr (hgap (∑ i, z i • X i))
    · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  obtain ⟨hτ₀, hτ, hnorm⟩ :=
    competitive_graph_form_control hB hC hgapMatrix hg hsmall hcompetitive
  refine ⟨hτ₀, hτ, ?_⟩
  simpa [realTrace, Matrix.trace, Matrix.diag, Matrix.gram,
    inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hnorm

/-- A normalized occupied frame with energy below the one-particle gap is
actually a graph over the reference occupied space. `S` is its overlap block
with the reference frame; `Y` is its virtual form-domain component.

The normalization identity is exactly the Gram identity of the full columns
`(S[:,i], j(Y_i))` in the orthogonal direct sum. No invertibility or graph
representation is assumed. The graph columns are uniquely `Y S⁻¹` and remain
in the form domain even when that domain is infinite dimensional. -/
theorem competitive_frame_has_unique_graph
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : V →L[ℂ] H) (Y : Fin 2 → V) (S : Mat (Fin 2)) {g ε : ℝ}
    (hg : 0 < g) (hsmall : ε < g)
    (hgap : ∀ v : V, g * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hframe : S.conjTranspose * S + Matrix.gram ℂ (fun i => j (Y i)) = 1)
    (hcompetitive : (∑ i, ‖Y i‖ ^ 2) ≤ ε) :
    IsUnit S ∧ ∃! X : Fin 2 → V, frameRightMul X S = Y := by
  let B := Matrix.gram ℂ (fun i => j (Y i))
  have hB : B.PosSemidef := Matrix.posSemidef_gram ℂ _
  have hgaptrace : g * realTrace B ≤ ∑ i, ‖Y i‖ ^ 2 := by
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
      hgap (Y i))
    simpa [B, realTrace, Matrix.trace, Matrix.diag, Matrix.gram,
      inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, mul_add] using hsum
  have hleaksmall : realTrace B < 1 := by nlinarith
  have hpositive : 0 < 1 - realTrace B := sub_pos.mpr hleaksmall
  have hdom := posSemidef_trace_domination hB
  have hsum : (1 - realTrace B) • (1 : Mat (Fin 2)) +
      (realTrace B • (1 : Mat (Fin 2)) - B) = S.conjTranspose * S := by
    have hS : S.conjTranspose * S = 1 - B := eq_sub_of_add_eq hframe
    rw [hS, sub_smul, one_smul]
    abel
  have hSS : (S.conjTranspose * S).PosDef :=
    hsum ▸ (Matrix.PosDef.one.smul hpositive).add_posSemidef hdom
  have hdet : S.det ≠ 0 := by
    intro hzero
    have hnonzero := ne_of_gt hSS.det_pos
    apply hnonzero
    rw [Matrix.det_mul, hzero, mul_zero]
  have hdetunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨(Matrix.isUnit_iff_isUnit_det S).mpr hdetunit,
    frameRightMul Y S⁻¹, ?_, ?_⟩
  · change frameRightMul (frameRightMul Y S⁻¹) S = Y
    rw [frameRightMul_assoc, Matrix.nonsing_inv_mul S hdetunit, frameRightMul_one]
  · intro X hX
    have h := congrArg (fun Z => frameRightMul Z S⁻¹) hX
    change frameRightMul (frameRightMul X S) S⁻¹ = frameRightMul Y S⁻¹ at h
    rw [frameRightMul_assoc, Matrix.mul_nonsing_inv S hdetunit, frameRightMul_one] at h
    exact h

/-- Transport the original occupied-frame form energy into the graph chart.
This proves the inverse-weight and trace identities from normalization and
`X S = Y`; the graph energy budget is not an additional assumption. -/
theorem graph_energy_of_normalized_frame
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : V →L[ℂ] H) (Y X : Fin 2 → V) (S : Mat (Fin 2))
    (hS : IsUnit S)
    (hframe : S.conjTranspose * S + Matrix.gram ℂ (fun i => j (Y i)) = 1)
    (hX : frameRightMul X S = Y) :
    graphInverse (Matrix.gram ℂ (fun i => j (X i))) = S * S.conjTranspose ∧
      graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ X) =
        ∑ i, ‖Y i‖ ^ 2 := by
  let B := Matrix.gram ℂ (fun i => j (X i))
  have hj : (fun i => j (Y i)) = frameRightMul (fun i => j (X i)) S := by
    rw [← hX]
    funext i
    simp only [frameRightMul, map_sum, map_smul]
  have hBY : Matrix.gram ℂ (fun i => j (Y i)) = S.conjTranspose * B * S := by
    rw [hj, gram_frameRightMul]
  have hCY : Matrix.gram ℂ Y = S.conjTranspose * Matrix.gram ℂ X * S := by
    rw [← hX, gram_frameRightMul]
  have hnormal : S.conjTranspose * (1 + B) * S = 1 := by
    rw [mul_add, add_mul, mul_one, ← hBY]
    exact hframe
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hproduct : (S * S.conjTranspose) * (1 + B) = 1 := by
    have h := congrArg (fun A => S * A * S⁻¹) hnormal
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, mul_one, one_mul] using h
  have hinverse : graphInverse B = S * S.conjTranspose :=
    Matrix.inv_eq_left_inv hproduct
  refine ⟨hinverse, ?_⟩
  change realTrace (graphInverse B * Matrix.gram ℂ X) = _
  rw [hinverse]
  have htrace : realTrace (S * S.conjTranspose * Matrix.gram ℂ X) =
      realTrace (Matrix.gram ℂ Y) := by
    unfold realTrace
    rw [hCY, Matrix.mul_assoc S S.conjTranspose (Matrix.gram ℂ X), Matrix.trace_mul_comm]
  rw [htrace]
  simp [realTrace, Matrix.trace, Matrix.diag, Matrix.gram,
    inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- Full competitive-frame to small-form-ball closure in an arbitrary complex
form space. Starting from the original normalized frame and its form-energy
budget, derive the unique graph and its quantitative form-norm bound.

This theorem takes neither a graph nor its weighted energy bound as input.
For `ε = λ J₊ ≤ g/512` it yields the `g/511` estimate used to put every
competitive determinant inside the common strictly convex neighborhood. -/
theorem competitive_frame_form_control
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : V →L[ℂ] H) (Y : Fin 2 → V) (S : Mat (Fin 2)) {g ε : ℝ}
    (hg : 0 < g) (hsmall : ε < g)
    (hgap : ∀ v : V, g * ‖j v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (hframe : S.conjTranspose * S + Matrix.gram ℂ (fun i => j (Y i)) = 1)
    (hcompetitive : (∑ i, ‖Y i‖ ^ 2) ≤ ε) :
    IsUnit S ∧ ∃ X : Fin 2 → V, frameRightMul X S = Y ∧
      (∑ i, ‖X i‖ ^ 2) ≤ ε / (1 - ε / g) ∧
      ∀ Z : Fin 2 → V, frameRightMul Z S = Y → Z = X := by
  obtain ⟨hS, X, hX, hunique⟩ :=
    competitive_frame_has_unique_graph j Y S hg hsmall hgap hframe hcompetitive
  have htransport := (graph_energy_of_normalized_frame j Y X S hS hframe hX).2
  have hbound := competitive_hilbert_graph_form_control j X hg hsmall hgap
    (by rw [htransport]; exact hcompetitive)
  exact ⟨hS, X, hX, hbound.2.2, hunique⟩

end Research.HFGlobalCore
