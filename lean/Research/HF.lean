import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional analytic closure of the HF kinetic reversal argument

These theorems formalize the real-variable steps in the final proof in
`analytic_body.tex`, from a strict decrease of the second-order coefficient to
an integer-charge family with a uniform negative kinetic bound.

The hypotheses about the actual Coulomb energies, their differentiated
remainder, and the dilation of the kinetic observable are NOT proved here.
In particular, this file is not a formal proof of the Hartree--Fock conjecture's
disproof. There are no additional axioms or admitted proofs in this file.
-/

namespace Research.HF

open Set
open scoped Topology

/-- The manuscript's mean-value step, before rational perturbation of the geometry.
The derivative is negative at one point chosen independently of the coupling. -/
theorem exists_negative_derivative
    {C : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn C (Icc a b))
    (hdiff : DifferentiableOn ℝ C (Ioo a b))
    (hdrop : C b < C a) :
    ∃ s ∈ Ioo a b, deriv C s < 0 := by
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope C hab hcont hdiff
  refine ⟨s, hs, ?_⟩
  rw [hslope]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hdrop) (sub_pos.mpr hab)

/-- Strict negativity persists at a rational kinetic coefficient inside the same
interval, provided the response is continuous at the negative point. This is
the one-parameter part of the manuscript's rational perturbation step; the
continuity with respect to moving Coulomb nuclei is not established here. -/
theorem exists_rational_negative_in_interval
    {F : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hF : ContinuousAt F x) (hneg : F x < 0) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo a b ∧ F (q : ℝ) < 0 := by
  have hU : Ioo a b ∩ F ⁻¹' Iio 0 ∈ 𝓝 x :=
    Filter.inter_mem (Ioo_mem_nhds hx.1 hx.2)
      (hF.preimage_mem_nhds (Iio_mem_nhds hneg))
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds hU
  exact ⟨q, hq.1, hq.2⟩

/-- A bounded differentiated cubic remainder cannot change a strictly negative
quadratic leading term when the coupling satisfies the displayed threshold. -/
theorem cubic_remainder_upper_bound
    {d B lam r : ℝ} (hlam : 0 ≤ lam)
    (hr : |r| ≤ B) (hsmall : B * lam ≤ d / 2) :
    -d * lam ^ 2 + lam ^ 3 * r ≤ -(d / 2) * lam ^ 2 := by
  have hrup : r ≤ B := (abs_le.mp hr).2
  have hprod : lam * r ≤ d / 2 := by
    calc
      lam * r ≤ lam * B := mul_le_mul_of_nonneg_left hrup hlam
      _ = B * lam := mul_comm _ _
      _ ≤ d / 2 := hsmall
  calc
    -d * lam ^ 2 + lam ^ 3 * r = lam ^ 2 * (-d + lam * r) := by ring
    _ ≤ lam ^ 2 * (-d + d / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)
    _ = -(d / 2) * lam ^ 2 := by ring

/-- The exact scalar simplification of the inverse dilation factor. -/
theorem dilation_remainder_identity
    {s d lam r : ℝ} (hlam : lam ≠ 0) :
    (s / lam) ^ 2 * (-d * lam ^ 2 + lam ^ 3 * r) =
      s ^ 2 * (-d + lam * r) := by
  field_simp [hlam]

/-- At any allowed positive coupling, the rescaled kinetic difference has a
negative constant upper bound. The observable's dilation law is not proved by
this real-variable statement. -/
theorem scaled_cubic_upper_bound
    {s d B lam r : ℝ} (hlam : 0 < lam)
    (hr : |r| ≤ B) (hsmall : B * lam ≤ d / 2) :
    (s / lam) ^ 2 * (-d * lam ^ 2 + lam ^ 3 * r) ≤ -(s ^ 2 * d / 2) := by
  rw [dilation_remainder_identity (ne_of_gt hlam)]
  have hrup : r ≤ B := (abs_le.mp hr).2
  have hprod : lam * r ≤ d / 2 := by
    calc
      lam * r ≤ lam * B := mul_le_mul_of_nonneg_left hrup (le_of_lt hlam)
      _ = B * lam := mul_comm _ _
      _ ≤ d / 2 := hsmall
  calc
    s ^ 2 * (-d + lam * r) ≤ s ^ 2 * (-(d / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    _ = -(s ^ 2 * d / 2) := by ring

/-- The manuscript's fixed-geometry quantifier order: one positive constant and
one integer threshold work for every larger integer charge multiplier.

`Δ` denotes the auxiliary kinetic difference after fixing the kinetic coefficient
and the nuclear geometry. `r` is its differentiated remainder. The expansion and
remainder bound are assumptions, not claims about Coulomb operators established
by this module. -/
theorem uniform_negative_integer_scaling
    {Δ r : ℝ → ℝ} {s d B lamBar : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hlamBar : 0 < lamBar)
    (hexpansion : ∀ lam, 0 < lam → lam ≤ lamBar →
      Δ lam = -d * lam ^ 2 + lam ^ 3 * r lam)
    (hbound : ∀ lam, 0 < lam → lam ≤ lamBar → |r lam| ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ M : ℕ, M₀ ≤ M →
        (s * (M : ℝ)) ^ 2 * Δ (1 / (M : ℝ)) ≤ -c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / lamBar) (2 * B / d))
  have hNlower : 1 / lamBar < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hlamBar) hNlower
  refine ⟨s ^ 2 * d / 2,
    div_pos (mul_pos (sq_pos_of_pos hs) hd) (by norm_num),
    N, Nat.cast_pos.mp hNpos, ?_⟩
  intro M hNMnat
  have hNM : (N : ℝ) ≤ M := Nat.cast_le.mpr hNMnat
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hNpos hNM
  have hMlower : 1 / lamBar < (M : ℝ) := lt_of_lt_of_le hNlower hNM
  have hlampos : 0 < 1 / (M : ℝ) := one_div_pos.mpr hMpos
  have hlamrange : 1 / (M : ℝ) ≤ lamBar := by
    apply (div_le_iff₀ hMpos).2
    have hprod := (div_lt_iff₀ hlamBar).1 hMlower
    nlinarith
  have hthreshold : 2 * B / d ≤ (M : ℝ) := by
    exact le_trans (le_max_right _ _) (le_trans (le_of_lt hN) hNM)
  have hsmall : B * (1 / (M : ℝ)) ≤ d / 2 := by
    have hprod : 2 * B ≤ (M : ℝ) * d := (div_le_iff₀ hd).1 hthreshold
    calc
      B * (1 / (M : ℝ)) = B / (M : ℝ) := by ring
      _ ≤ d / 2 := (div_le_iff₀ hMpos).2 (by nlinarith)
  rw [hexpansion _ hlampos hlamrange]
  have hscaled := scaled_cubic_upper_bound (s := s) (d := d)
    hlampos (hbound _ hlampos hlamrange) hsmall
  have hfactor : s / (1 / (M : ℝ)) = s * (M : ℝ) := by
    field_simp [ne_of_gt hMpos]
  simpa only [hfactor] using hscaled

end Research.HF
