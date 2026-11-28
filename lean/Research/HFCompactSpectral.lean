import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# A top eigenvector for a compact positive operator on a full Hilbert space

The proof uses approximate norm maximizers and compactness of their images.
It places no restriction on the dimension of the underlying Hilbert space.
-/

noncomputable section

namespace Research.HFCompactSpectral

open Filter Metric Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem positive_form_cauchy (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x y : E) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have hxy : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ := by
    rw [hsym, real_inner_comm]
  have h := discrim_le_zero (a := ⟪T x, x⟫_ℝ)
    (b := 2 * ⟪T x, y⟫_ℝ) (c := ⟪T y, y⟫_ℝ) (fun t => by
      have h := hpos (t • x + y)
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, inner_smul_right, hxy] at h
      nlinarith)
  dsimp [discrim] at h
  nlinarith

theorem positive_norm_image_sq_le (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖T‖ * ⟪T x, x⟫_ℝ := by
  have hc := positive_form_cauchy T hsym hpos x (T x)
  rw [real_inner_self_eq_norm_sq] at hc
  have hu : ⟪T (T x), T x⟫_ℝ ≤ ‖T‖ * ‖T x‖ ^ 2 := by
    calc
      _ ≤ ‖T (T x)‖ * ‖T x‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖T x‖) * ‖T x‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hu (hpos x)
  by_cases hz : ‖T x‖ = 0
  · rw [hz, zero_pow (by decide)]
    exact mul_nonneg (norm_nonneg _) (hpos x)
  · have hn : 0 < ‖T x‖ ^ 2 := sq_pos_of_ne_zero hz
    have hh : ‖T x‖ ^ 2 * ‖T x‖ ^ 2 ≤
        (‖T‖ * ⟪T x, x⟫_ℝ) * ‖T x‖ ^ 2 := by nlinarith
    exact (mul_le_mul_iff_left₀ hn).mp hh

theorem positive_approximate_eigenvector_bound (T : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (x : E) (hx : ‖x‖ ≤ 1) :
    ‖T x - ‖T‖ • x‖ ^ 2 ≤ ‖T‖ ^ 2 - ‖T x‖ ^ 2 := by
  have hi := positive_norm_image_sq_le T hsym hpos x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hm := mul_le_mul_of_nonneg_left hx2 (sq_nonneg ‖T‖)
  rw [norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_of_nonneg (norm_nonneg T), mul_pow]
  nlinarith

/-- A nonzero compact positive symmetric operator attains its norm at an
actual unit eigenvector. The ambient space may be infinite dimensional. -/
theorem exists_unit_top_eigenvector (T : E →L[ℝ] E)
    (hc : IsCompactOperator T)
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) (hT : T ≠ 0) :
    ∃ x : E, ‖x‖ = 1 ∧ T x = ‖T‖ • x := by
  have hN : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hchoice (n : ℕ) : ∃ x : E, ‖x‖ < 1 ∧
      ‖T‖ - 1 / ((n : ℝ) + 1) < ‖T x‖ :=
    T.exists_lt_apply_of_lt_opNorm (sub_lt_self _ (by positivity))
  choose x hx hxT using hchoice
  have hxTlim : Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 ‖T‖) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n : ℕ => ‖T‖ - 1 / ((n : ℝ) + 1)) atTop (𝓝 ‖T‖) by
        simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds (fun n => (hxT n).le)
    intro n
    exact (T.le_opNorm _).trans (by nlinarith [norm_nonneg T, hx n])
  have hresSq : Tendsto (fun n => ‖T (x n) - ‖T‖ • x n‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _)
      (fun n => positive_approximate_eigenvector_bound T hsym hpos (x n) (hx n).le)
    convert (tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hxTlim.pow 2) using 1
    simp only [sub_self]
  have hres : Tendsto (fun n => T (x n) - ‖T‖ • x n) atTop (𝓝 (0 : E)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hresSq.sqrt
  have hcompact : IsCompact (closure (T '' closedBall (0 : E) 1)) :=
    hc.isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  obtain ⟨y, _, ns, hns, hy⟩ := hcompact.tendsto_subseq
    (x := fun n => T (x n)) (fun n => subset_closure
      ⟨x n, mem_closedBall_zero_iff.mpr (hx n).le, rfl⟩)
  have hxlim : Tendsto (x ∘ ns) atTop (𝓝 (‖T‖⁻¹ • y)) := by
    have h := (hy.sub (hres.comp hns.tendsto_atTop)).const_smul ‖T‖⁻¹
    simpa only [Function.comp_def, sub_zero, sub_sub_cancel, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul] using h
  have hTy : T (‖T‖⁻¹ • y) = y :=
    tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hxlim) hy
  have hnormy : ‖y‖ = ‖T‖ :=
    tendsto_nhds_unique hy.norm (hxTlim.comp hns.tendsto_atTop)
  refine ⟨‖T‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le), hnormy,
      inv_mul_cancel₀ hN.ne']
  · rw [hTy, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]

end Research.HFCompactSpectral
