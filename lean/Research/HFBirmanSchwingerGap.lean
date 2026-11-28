import Research.HFBirmanSchwinger
import Research.HFCompactGap

/-!
# A physical gap above the entire weak ground eigenspace

The Birman--Schwinger top eigenspace is projected out in its actual Hilbert
space.  The resulting estimate is transported to physical orthogonality.
Neither simplicity nor a pre-existing spectral gap is an input.
-/

noncomputable section

namespace Research.HFBirmanSchwingerGap

open InnerProductSpace Research.HFBirmanSchwinger Research.HFCompactGap
open scoped InnerProductSpace

variable {D F H : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [CompleteSpace D] [CompleteSpace F] in
theorem subtract_weak_ground (B : D →L[ℝ] D →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (W : D →L[ℝ] F) (g : D)
    (hg : ∀ t, B g t = ⟪W g, W t⟫_ℝ) (v : D) :
    B (v - g) (v - g) - ‖W (v - g)‖ ^ 2 = B v v - ‖W v‖ ^ 2 := by
  simp only [map_sub, ContinuousLinearMap.sub_apply, norm_sub_sq_real,
    hsym v g, hg v, hg g, real_inner_self_eq_norm_sq, real_inner_comm (W v) (W g)]
  ring

theorem improved_form_bound
    (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (W : D →L[ℝ] F)
    {r : ℝ} (hr : 0 < r) (w : D)
    (hK : ⟪operator B W (W w), W w⟫_ℝ ≤ r * ‖W w‖ ^ 2) :
    ‖W w‖ ^ 2 ≤ r * B w w := by
  let z := response B W (W w)
  have hzw : B z w = ‖W w‖ ^ 2 := by
    rw [response_equation B hB W (W w), real_inner_self_eq_norm_sq]
  have hzz : B z z ≤ r * ‖W w‖ ^ 2 := by
    rw [response_equation B hB W (W w)]
    exact (real_inner_comm (W w) (operator B W (W w))) ▸ hK
  have hp := Research.HFSecondOrderCore.coercive_nonneg hB (r • w - z)
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hsym w z, hzw] at hp
  have hh : r * ‖W w‖ ^ 2 ≤ r * (r * B w w) := by nlinarith
  exact (mul_le_mul_iff_right₀ hr).mp hh

/-- Compactness and the attained threshold give a strict physical gap above
the whole weak eigenspace, including when that eigenspace is degenerate. -/
theorem exists_gap_above_weak_ground
    (B : D →L[ℝ] D →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (W : D →L[ℝ] F)
    (hW : IsCompactOperator W) (hnorm : ‖operator B W‖ = 1)
    (J : D →L[ℝ] H) (β : ℝ) (hβ : 0 < β)
    (hfree : ∀ v, β * ‖J v‖ ^ 2 ≤ B v v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : D,
      (∀ g : D, (∀ t, B g t = ⟪W g, W t⟫_ℝ) → ⟪J v, J g⟫_ℝ = 0) →
        δ * ‖J v‖ ^ 2 ≤ B v v - ‖W v‖ ^ 2 := by
  obtain ⟨r, hr, hr1, hrest⟩ := exists_strict_bound_on_orthogonal
    (operator B W) (operator_compact B W hW) (operator_symmetric B hB hsym W)
    (operator_nonnegative B hB W) hnorm
  refine ⟨(1 - r) * β, mul_pos (sub_pos.mpr hr1) hβ, ?_⟩
  intro v hv
  let G := topSpace (operator B W)
  let p := G.starProjection (W v)
  have hp : operator B W p = p := (topSpace_mem_iff _ _).mp (G.starProjection_apply_mem _)
  let g := response B W p
  have hWg : W g = p := hp
  have hg (t : D) : B g t = ⟪W g, W t⟫_ℝ := by
    rw [hWg, response_equation B hB W p]
  let w := v - g
  have hWw : W w = W v - p := by simp only [w, map_sub, hWg]
  have horth : ∀ t, operator B W t = t → ⟪W w, t⟫_ℝ = 0 := by
    intro t ht
    rw [hWw]
    exact G.starProjection_inner_eq_zero (W v) t ((topSpace_mem_iff _ _).mpr ht)
  have himproved := improved_form_bound B hB hsym W hr w (hrest (W w) horth)
  have hphysical : ‖J v‖ ^ 2 ≤ ‖J w‖ ^ 2 := by
    simp only [w, map_sub, norm_sub_sq_real, hv g hg, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hmass : β * ‖J v‖ ^ 2 ≤ B w w :=
    (mul_le_mul_of_nonneg_left hphysical hβ.le).trans (hfree w)
  rw [← subtract_weak_ground B hsym W g hg v]
  change (1 - r) * β * ‖J v‖ ^ 2 ≤ B w w - ‖W w‖ ^ 2
  have h := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hr1.le)
  nlinarith

end Research.HFBirmanSchwingerGap
