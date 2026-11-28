import Research.HF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousOn

/-!
# Differentiation, compact remainder control, and rational parameters

This module moves one level above `Research.HF`: it derives the differentiated
expansion from an actual local factorization of scalar energy functions, and
derives the uniform remainder bound from continuity on a compact coupling
interval. It does not establish these hypotheses for Coulomb operators.
-/

namespace Research.HF

open Set Filter
open scoped Topology

/-- Differentiate the genuine local factorization of the energy, with the
coupling fixed. Eventual equality is enough; no global identity in the kinetic
coefficient is imposed. -/
theorem hasDerivAt_factorized_energy
    {E R : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {s lam C' R' : ℝ}
    (hfactor : (fun t => E t lam) =ᶠ[𝓝 s]
      (fun t => lam ^ 2 * C t + lam ^ 3 * R t lam))
    (hC : HasDerivAt C C' s)
    (hR : HasDerivAt (fun t => R t lam) R' s) :
    HasDerivAt (fun t => E t lam) (lam ^ 2 * C' + lam ^ 3 * R') s := by
  exact ((hC.const_mul (lam ^ 2)).add (hR.const_mul (lam ^ 3))).congr_of_eventuallyEq
    hfactor

/-- A continuous differentiated remainder on the closed coupling interval has
one finite nonnegative bound valid at every coupling in that interval. -/
theorem exists_uniform_derivative_remainder_bound
    {R : ℝ → ℝ → ℝ} {s lamBar : ℝ}
    (hcont : ContinuousOn (fun lam => deriv (fun t => R t lam) s) (Icc 0 lamBar)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ lam ∈ Icc 0 lamBar,
      |deriv (fun t => R t lam) s| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro lam hlam
  have habs : |deriv (fun t => R t lam) s| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB lam hlam
  exact le_trans habs (le_max_right _ _)

/-- From the undifferentiated exact factorization and derivative regularity to
a uniform negative bound for every sufficiently large integer multiplier.

Unlike the earlier closure theorem, this result assumes neither the already
differentiated energy identity nor a numerical remainder bound. -/
theorem uniform_negative_scaling_of_factorized_energy
    {E R : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {s lamBar : ℝ}
    (hs : 0 < s) (hlamBar : 0 < lamBar)
    (hC : DifferentiableAt ℝ C s) (hnegative : deriv C s < 0)
    (hfactor : ∀ lam ∈ Icc 0 lamBar,
      (fun t => E t lam) =ᶠ[𝓝 s] (fun t => lam ^ 2 * C t + lam ^ 3 * R t lam))
    (hRdiff : ∀ lam ∈ Icc 0 lamBar, DifferentiableAt ℝ (fun t => R t lam) s)
    (hRcont : ContinuousOn (fun lam => deriv (fun t => R t lam) s) (Icc 0 lamBar)) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ M : ℕ, M₀ ≤ M →
        (s * (M : ℝ)) ^ 2 * deriv (fun t => E t (1 / (M : ℝ))) s ≤ -c := by
  obtain ⟨B, _hBnonneg, hB⟩ := exists_uniform_derivative_remainder_bound hRcont
  apply uniform_negative_integer_scaling
    (Δ := fun lam => deriv (fun t => E t lam) s)
    (r := fun lam => deriv (fun t => R t lam) s)
    (s := s) (d := -deriv C s) (B := B) (lamBar := lamBar)
    hs (neg_pos.mpr hnegative) hlamBar
  · intro lam hlampos hlamle
    have hlam : lam ∈ Icc 0 lamBar := ⟨le_of_lt hlampos, hlamle⟩
    have hderiv := hasDerivAt_factorized_energy (hfactor lam hlam)
      hC.hasDerivAt (hRdiff lam hlam).hasDerivAt
    rw [hderiv.deriv]
    ring
  · intro lam hlampos hlamle
    exact hB lam ⟨le_of_lt hlampos, hlamle⟩

/-- An end-to-end scalar bridge: strict decrease of the second-order coefficient,
factorization of the energy, and regularity of the factorized remainder imply
one fixed kinetic parameter and a negative bound at all sufficiently large
integer multipliers. The local factorization and regularity are explicit inputs;
operator analyticity is outside this statement. -/
theorem uniform_reversal_from_coefficient_decrease
    {E R : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {a b lamBar : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hlamBar : 0 < lamBar)
    (hCcont : ContinuousOn C (Icc a b))
    (hCdiff : DifferentiableOn ℝ C (Ioo a b)) (hdrop : C b < C a)
    (hfactor : ∀ s ∈ Ioo a b, ∀ lam ∈ Icc 0 lamBar,
      (fun t => E t lam) =ᶠ[𝓝 s] (fun t => lam ^ 2 * C t + lam ^ 3 * R t lam))
    (hRdiff : ∀ s ∈ Ioo a b, ∀ lam ∈ Icc 0 lamBar,
      DifferentiableAt ℝ (fun t => R t lam) s)
    (hRcont : ∀ s ∈ Ioo a b,
      ContinuousOn (fun lam => deriv (fun t => R t lam) s) (Icc 0 lamBar)) :
    ∃ s ∈ Ioo a b, ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ M : ℕ, M₀ ≤ M →
        (s * (M : ℝ)) ^ 2 * deriv (fun t => E t (1 / (M : ℝ))) s ≤ -c := by
  obtain ⟨s, hs, hnegative⟩ := exists_negative_derivative hab hCcont hCdiff hdrop
  refine ⟨s, hs, ?_⟩
  exact uniform_negative_scaling_of_factorized_energy (lt_of_le_of_lt ha hs.1)
    hlamBar ((hCdiff s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)) hnegative
    (hfactor s hs) (hRdiff s hs) (hRcont s hs)

/-- In any prescribed neighborhood of a finite vector of real parameters,
a continuous strictly negative response remains negative at a rational vector.
The neighborhood may encode positivity, nuclear separation, and the permitted
local perturbation region once those conditions have been proved open. -/
theorem exists_rational_parameters_negative
    {n : ℕ} {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 x)
    (hF : ContinuousAt F x) (hnegative : F x < 0) :
    ∃ q : Fin n → ℚ,
      (fun i => (q i : ℝ)) ∈ U ∧ F (fun i => (q i : ℝ)) < 0 := by
  have hdense : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hV : U ∩ F ⁻¹' Iio 0 ∈ 𝓝 x :=
    Filter.inter_mem hU (hF.preimage_mem_nhds (Iio_mem_nhds hnegative))
  obtain ⟨q, hq⟩ := hdense.mem_nhds hV
  exact ⟨q, hq.1, hq.2⟩

end Research.HF
