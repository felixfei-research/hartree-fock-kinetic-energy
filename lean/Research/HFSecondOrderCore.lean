import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-order energy on a Hilbert form domain

`V` is the form domain, `H` the physical Hilbert space, and `J` its
continuous inclusion. No finite-dimensional or discrete-spectrum assumption
is used. The response is constructed by Lax--Milgram, rather than supplied
as an inverse or as a minimizer.

The Coulomb form, its gap estimates, and the identification of this quadratic
minimum with the manuscript's perturbation coefficient remain separate
analytic obligations.
-/

noncomputable section

namespace Research.HFSecondOrderCore

open RealInnerProductSpace InnerProductSpace Filter
open scoped Topology

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual solution of the weak response equation on the form domain. -/
def response (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (J : V →L[ℝ] H) (v : H) : V :=
  hB.continuousLinearEquivOfBilin.symm
    ((InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ v).comp J))

theorem response_equation (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (J : V →L[ℝ] H) (v : H) (w : V) :
    B (response B hB J v) w = ⟪v, J w⟫_ℝ := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  simp [response]

/-- The negative response pairing, defined without a spectral expansion. -/
def coefficient (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (J : V →L[ℝ] H) (v : H) : ℝ :=
  -⟪v, J (response B hB J v)⟫_ℝ

omit [CompleteSpace V] in
theorem coercive_nonneg {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    (w : V) : 0 ≤ B w w := by
  obtain ⟨c, hc, hbound⟩ := hB
  exact le_trans (by positivity) (hbound w)

/-- This identity derives the variational minimum, including all directions
of the possibly infinite-dimensional form domain. -/
theorem quadratic_completion (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : V →L[ℝ] H) (v : H) (x : V) :
    B x x + 2 * ⟪v, J x⟫_ℝ = coefficient B hB J v +
      B (x + response B hB J v) (x + response B hB J v) := by
  have hzx := response_equation B hB J v x
  have hzz := response_equation B hB J v (response B hB J v)
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [hsym x (response B hB J v), hzx, hzz]
  unfold coefficient
  ring

theorem coefficient_is_global_minimum
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : V →L[ℝ] H) (v : H) :
    (∀ x, coefficient B hB J v ≤ B x x + 2 * ⟪v, J x⟫_ℝ) ∧
    B (-response B hB J v) (-response B hB J v) +
      2 * ⟪v, J (-response B hB J v)⟫_ℝ = coefficient B hB J v := by
  constructor
  · intro x
    rw [quadratic_completion B hB hsym J v x]
    exact le_add_of_nonneg_right (coercive_nonneg hB _)
  · rw [quadratic_completion B hB hsym J v]
    simp

/-- One admissible excitation already forces a negative response of this size.
The mode need not be an eigenvector for this variational upper bound. -/
theorem coefficient_le_single_mode
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : V →L[ℝ] H) (v : H)
    (u : V) {κ : ℝ} (hκ : 0 < κ) (hu : B u u = κ) :
    coefficient B hB J v ≤ -(⟪v, J u⟫_ℝ ^ 2 / κ) := by
  have hmin := (coefficient_is_global_minimum B hB hsym J v).1
    ((-⟪v, J u⟫_ℝ / κ) • u)
  have hval :
      B ((-⟪v, J u⟫_ℝ / κ) • u) ((-⟪v, J u⟫_ℝ / κ) • u) +
        2 * ⟪v, J ((-⟪v, J u⟫_ℝ / κ) • u)⟫_ℝ =
        -(⟪v, J u⟫_ℝ ^ 2 / κ) := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      real_inner_smul_right, hu]
    field_simp
    ring
  exact hval ▸ hmin

omit [CompleteSpace V] in
/-- A physical spectral gap and a form-domain estimate imply the coercivity
needed for constructing the response; it is not an extra invertibility input. -/
theorem coercive_of_gap_and_form_bound
    (B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H)
    {c δ k : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hk : 0 ≤ k)
    (hgap : ∀ w, δ * ‖J w‖ ^ 2 ≤ B w w)
    (hform : ∀ w, c * ‖w‖ ^ 2 ≤ B w w + k * ‖J w‖ ^ 2) :
    IsCoercive B := by
  have hden : 0 < δ + k := by positivity
  refine ⟨c * δ / (δ + k), by positivity, ?_⟩
  intro w
  have hf := mul_le_mul_of_nonneg_left (hform w) hδ.le
  have hg := mul_le_mul_of_nonneg_left (hgap w) hk
  calc
    c * δ / (δ + k) * ‖w‖ * ‖w‖ = c * δ * ‖w‖ ^ 2 / (δ + k) := by ring
    _ ≤ B w w := (div_le_iff₀ hden).2 (by nlinarith)

omit [CompleteSpace V] in
theorem energy_bound_of_response
    (B : V →L[ℝ] V →L[ℝ] ℝ) (J : V →L[ℝ] H) (v : H) (w : V)
    {δ : ℝ} (hδ : 0 < δ) (hgap : δ * ‖J w‖ ^ 2 ≤ B w w)
    (hresponse : B w w = ⟪v, J w⟫_ℝ) :
    B w w ≤ ‖v‖ ^ 2 / δ := by
  have hcs := real_inner_le_norm v (J w)
  have hnorm : ‖J w‖ ≤ ‖v‖ / δ := by
    apply (le_div_iff₀ hδ).2
    by_cases hz : ‖J w‖ = 0
    · simp [hz]
    · have hp : 0 < ‖J w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have he : δ * ‖J w‖ ^ 2 ≤ ‖v‖ * ‖J w‖ := by
        rw [hresponse] at hgap
        exact hgap.trans hcs
      nlinarith
  calc
    B w w = ⟪v, J w⟫_ℝ := hresponse
    _ ≤ ‖v‖ * ‖J w‖ := hcs
    _ ≤ ‖v‖ * (‖v‖ / δ) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖v‖ ^ 2 / δ := by ring

/-- Uniform control of the entire virtual space, with no basis expansion. -/
theorem coefficient_bounds_from_gap
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (J : V →L[ℝ] H) (v : H) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ w, δ * ‖J w‖ ^ 2 ≤ B w w) :
    -(‖v‖ ^ 2 / δ) ≤ coefficient B hB J v ∧ coefficient B hB J v ≤ 0 := by
  have heq := response_equation B hB J v (response B hB J v)
  have hbound := energy_bound_of_response B J v (response B hB J v) hδ
    (hgap _) heq
  have hnonneg := coercive_nonneg hB (response B hB J v)
  unfold coefficient
  constructor <;> linarith

/-- The isolated mode can be separated exactly. The complement is controlled
by its own gap, even when it has continuous spectrum. Both the decomposition
and its error bound are conclusions. -/
theorem resonant_decomposition
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : V →L[ℝ] H) (v : H)
    (u : V) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hunit : ⟪J u, J u⟫_ℝ = 1)
    (heigen : ∀ w, B u w = κ * ⟪J u, J w⟫_ℝ)
    (hgap : ∀ w, ⟪J u, J w⟫_ℝ = 0 → δ * ‖J w‖ ^ 2 ≤ B w w) :
    ∃ remainder : ℝ,
      coefficient B hB J v = -(⟪v, J u⟫_ℝ ^ 2 / κ) + remainder ∧
      -(‖v‖ ^ 2 / δ) ≤ remainder ∧ remainder ≤ 0 := by
  let z := response B hB J v
  let a := ⟪v, J u⟫_ℝ / κ
  let w := z - a • u
  have hzu : B z u = ⟪v, J u⟫_ℝ := response_equation B hB J v u
  have heq : κ * ⟪J u, J z⟫_ℝ = ⟪v, J u⟫_ℝ := by
    rw [← heigen z, hsym, hzu]
  have hproj : ⟪J u, J z⟫_ℝ = a := by
    apply (eq_div_iff hκ.ne').2
    simpa [mul_comm] using heq
  have horth : ⟪J u, J w⟫_ℝ = 0 := by
    simp only [w, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      hunit, hproj, mul_one, sub_self]
  have hww : B w w = ⟪v, J w⟫_ℝ := by
    calc
      B w w = B z w - a * B u w := by
        simp [w, map_sub, map_smul]
        ring
      _ = ⟪v, J w⟫_ℝ := by
        rw [response_equation B hB J v w, heigen w, horth]
        ring
  have hnonneg : 0 ≤ B w w := coercive_nonneg hB w
  have hbound : B w w ≤ ‖v‖ ^ 2 / δ :=
    energy_bound_of_response B J v w hδ (hgap w horth) hww
  refine ⟨-B w w, ?_, by linarith, by linarith⟩
  have hpair : ⟪v, J w⟫_ℝ = ⟪v, J z⟫_ℝ - a * ⟪v, J u⟫_ℝ := by
    simp only [w, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
  rw [hww, hpair]
  unfold coefficient
  dsimp [a, z]
  ring

/-- A complex eigenline has two real directions. This theorem removes the
whole real eigenplane before applying a uniform complementary gap. -/
theorem resonant_pair_decomposition
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : V →L[ℝ] H) (v : H)
    (u₁ u₂ : V) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hunit₁ : ⟪J u₁, J u₁⟫_ℝ = 1) (hunit₂ : ⟪J u₂, J u₂⟫_ℝ = 1)
    (horth : ⟪J u₁, J u₂⟫_ℝ = 0)
    (heigen₁ : ∀ w, B u₁ w = κ * ⟪J u₁, J w⟫_ℝ)
    (heigen₂ : ∀ w, B u₂ w = κ * ⟪J u₂, J w⟫_ℝ)
    (hgap : ∀ w, ⟪J u₁, J w⟫_ℝ = 0 → ⟪J u₂, J w⟫_ℝ = 0 →
      δ * ‖J w‖ ^ 2 ≤ B w w) :
    ∃ remainder : ℝ,
      coefficient B hB J v =
        -((⟪v, J u₁⟫_ℝ ^ 2 + ⟪v, J u₂⟫_ℝ ^ 2) / κ) + remainder ∧
      -(‖v‖ ^ 2 / δ) ≤ remainder ∧ remainder ≤ 0 := by
  let z := response B hB J v
  let a₁ := ⟪v, J u₁⟫_ℝ / κ
  let a₂ := ⟪v, J u₂⟫_ℝ / κ
  let w := z - a₁ • u₁ - a₂ • u₂
  have hproj₁ : ⟪J u₁, J z⟫_ℝ = a₁ := by
    apply (eq_div_iff hκ.ne').2
    rw [mul_comm, ← heigen₁ z, hsym]
    exact response_equation B hB J v u₁
  have hproj₂ : ⟪J u₂, J z⟫_ℝ = a₂ := by
    apply (eq_div_iff hκ.ne').2
    rw [mul_comm, ← heigen₂ z, hsym]
    exact response_equation B hB J v u₂
  have horth' : ⟪J u₂, J u₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  have hw₁ : ⟪J u₁, J w⟫_ℝ = 0 := by
    simp only [w, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      hunit₁, horth, hproj₁, mul_one, mul_zero, sub_self]
  have hw₂ : ⟪J u₂, J w⟫_ℝ = 0 := by
    simp only [w, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      hunit₂, horth', hproj₂, mul_one, mul_zero, sub_zero, sub_self]
  have hww : B w w = ⟪v, J w⟫_ℝ := by
    calc
      B w w = B z w - a₁ * B u₁ w - a₂ * B u₂ w := by
        change B (z - a₁ • u₁ - a₂ • u₂) w = _
        simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
      _ = ⟪v, J w⟫_ℝ := by
        rw [response_equation B hB J v w, heigen₁ w, heigen₂ w, hw₁, hw₂]
        ring
  have hnonneg := coercive_nonneg hB w
  have hbound := energy_bound_of_response B J v w hδ (hgap w hw₁ hw₂) hww
  refine ⟨-B w w, ?_, by linarith, by linarith⟩
  have hpair : ⟪v, J w⟫_ℝ = ⟪v, J z⟫_ℝ - a₁ * ⟪v, J u₁⟫_ℝ -
      a₂ * ⟪v, J u₂⟫_ℝ := by
    simp only [w, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
  rw [hww, hpair]
  unfold coefficient
  dsimp [a₁, a₂, z]
  ring

/-- Endpoint descent is obtained from the two actual variational responses.
No inequality between the coefficients is an input. -/
theorem coefficient_strict_decrease
    (Bhi Blo : V →L[ℝ] V →L[ℝ] ℝ)
    (hhi : IsCoercive Bhi) (hlo : IsCoercive Blo)
    (hsym : ∀ x y, Bhi x y = Bhi y x)
    (Jhi Jlo : V →L[ℝ] H) (vhi vlo : H) (u : V)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hmode : Bhi u u = κ)
    (hgap : ∀ w, δ * ‖Jlo w‖ ^ 2 ≤ Blo w w)
    (hsmall : κ * ‖vlo‖ ^ 2 < δ * ⟪vhi, Jhi u⟫_ℝ ^ 2) :
    coefficient Bhi hhi Jhi vhi < coefficient Blo hlo Jlo vlo := by
  have hupper := coefficient_le_single_mode Bhi hhi hsym Jhi vhi u hκ hmode
  have hlower := (coefficient_bounds_from_gap Blo hlo Jlo vlo hδ hgap).1
  have hratio : ‖vlo‖ ^ 2 / δ < ⟪vhi, Jhi u⟫_ℝ ^ 2 / κ := by
    apply (div_lt_div_iff₀ hδ hκ).2
    nlinarith [hsmall]
  linarith

/-- The resonance mechanism removes the endpoint-drop premise. The overlap
has a nonzero limit, the trial energy tends to zero, and the comparison
endpoint has a uniform gap and forcing bound. All coefficients below are
the constructed form-domain responses, not arbitrary scalar sequences. -/
theorem eventually_coefficient_strict_decrease
    (Bhi Blo : ℕ → V →L[ℝ] V →L[ℝ] ℝ)
    (hhi : ∀ n, IsCoercive (Bhi n)) (hlo : ∀ n, IsCoercive (Blo n))
    (hsym : ∀ n x y, Bhi n x y = Bhi n y x)
    (Jhi Jlo : ℕ → V →L[ℝ] H) (vhi vlo : ℕ → H) (u : ℕ → V)
    (κ : ℕ → ℝ) {δ K b₀ : ℝ}
    (hκ : ∀ n, 0 < κ n) (hδ : 0 < δ) (hb₀ : 0 < b₀)
    (hmode : ∀ n, Bhi n (u n) (u n) = κ n)
    (hgap : ∀ n w, δ * ‖Jlo n w‖ ^ 2 ≤ Blo n w w)
    (hforcing : ∀ n, ‖vlo n‖ ≤ K)
    (hκlim : Tendsto κ atTop (𝓝 0))
    (hblim : Tendsto (fun n => ⟪vhi n, Jhi n (u n)⟫_ℝ) atTop (𝓝 b₀)) :
    ∀ᶠ n in atTop,
      coefficient (Bhi n) (hhi n) (Jhi n) (vhi n) <
        coefficient (Blo n) (hlo n) (Jlo n) (vlo n) := by
  have hlim : Tendsto
      (fun n => δ * ⟪vhi n, Jhi n (u n)⟫_ℝ ^ 2 - κ n * K ^ 2)
      atTop (𝓝 (δ * b₀ ^ 2)) := by
    convert (hblim.pow 2 |>.const_mul δ).sub (hκlim.mul_const (K ^ 2)) using 1
    simp
  have hpositive : 0 < δ * b₀ ^ 2 := mul_pos hδ (sq_pos_of_pos hb₀)
  filter_upwards [hlim.eventually (Ioi_mem_nhds hpositive)] with n hn
  apply coefficient_strict_decrease (Bhi n) (Blo n) (hhi n) (hlo n)
    (hsym n) (Jhi n) (Jlo n) (vhi n) (vlo n) (u n)
    (hκ n) hδ (hmode n) (hgap n)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hforcing n)
  have hsquare : ‖vlo n‖ ^ 2 ≤ K ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hK).2 (hforcing n)
  have hproduct := mul_le_mul_of_nonneg_left hsquare (hκ n).le
  change 0 < δ * ⟪vhi n, Jhi n (u n)⟫_ℝ ^ 2 - κ n * K ^ 2 at hn
  linarith

section ComplexResonance

variable {VC HC : Type*}
  [NormedAddCommGroup VC] [InnerProductSpace ℂ VC] [CompleteSpace VC]
  [NormedAddCommGroup HC] [InnerProductSpace ℂ HC]

local instance : InnerProductSpace ℝ VC := InnerProductSpace.rclikeToReal ℂ VC
local instance : InnerProductSpace ℝ HC := InnerProductSpace.rclikeToReal ℂ HC

/-- Correct complex-eigenline version of the resonant decomposition.
The complementary gap is imposed on the complex orthogonal complement.
The proof removes both `u` and `I • u` in the underlying real Hilbert space;
the two real couplings combine to the actual complex squared modulus.

`B` is the real part of the energy form. `heigen` is the weak eigenrelation
on the entire complex eigenline, as inherited from a Hermitian form. -/
theorem complex_resonant_decomposition
    (B : VC →L[ℝ] VC →L[ℝ] ℝ) (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : VC →L[ℂ] HC) (v : HC) (u : VC)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hunit : ‖J u‖ = 1)
    (heigen : ∀ (a : ℂ) w, B (a • u) w = κ * (⟪a • J u, J w⟫_ℂ).re)
    (hgap : ∀ w, ⟪J u, J w⟫_ℂ = 0 → δ * ‖J w‖ ^ 2 ≤ B w w) :
    ∃ remainder : ℝ,
      coefficient B hB (J.restrictScalars ℝ) v =
        -(Complex.normSq ⟪v, J u⟫_ℂ / κ) + remainder ∧
      -(‖v‖ ^ 2 / δ) ≤ remainder ∧ remainder ≤ 0 := by
  let Jr := J.restrictScalars ℝ
  have hu₁ : ⟪Jr u, Jr u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖J u‖ ^ 2 = 1
    simp [hunit]
  have hu₂ : ⟪Jr (Complex.I • u), Jr (Complex.I • u)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖J (Complex.I • u)‖ ^ 2 = 1
    simp [map_smul, norm_smul, hunit]
  have horth : ⟪Jr u, Jr (Complex.I • u)⟫_ℝ = 0 := by
    change (⟪J u, J (Complex.I • u)⟫_ℂ).re = 0
    simp [map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have he₁ : ∀ w, B u w = κ * ⟪Jr u, Jr w⟫_ℝ := by
    intro w
    change B u w = κ * (⟪J u, J w⟫_ℂ).re
    simpa using heigen 1 w
  have he₂ : ∀ w, B (Complex.I • u) w = κ * ⟪Jr (Complex.I • u), Jr w⟫_ℝ := by
    intro w
    change B (Complex.I • u) w = κ * (⟪J (Complex.I • u), J w⟫_ℂ).re
    simpa only [map_smul] using heigen Complex.I w
  have hgapR : ∀ w, ⟪Jr u, Jr w⟫_ℝ = 0 →
      ⟪Jr (Complex.I • u), Jr w⟫_ℝ = 0 → δ * ‖Jr w‖ ^ 2 ≤ B w w := by
    intro w hw₁ hw₂
    apply hgap w
    apply Complex.ext
    · change (⟪J u, J w⟫_ℂ).re = 0 at hw₁
      exact hw₁
    · change (⟪J (Complex.I • u), J w⟫_ℂ).re = 0 at hw₂
      simpa [map_smul, inner_smul_left, Complex.mul_re] using hw₂
  obtain ⟨R, hR, hRlo, hRhi⟩ := resonant_pair_decomposition B hB hsym Jr v
    u (Complex.I • u) hκ hδ hu₁ hu₂ horth he₁ he₂ hgapR
  have hnum : ⟪v, Jr u⟫_ℝ ^ 2 + ⟪v, Jr (Complex.I • u)⟫_ℝ ^ 2 =
      Complex.normSq ⟪v, J u⟫_ℂ := by
    change (⟪v, J u⟫_ℂ).re ^ 2 + (⟪v, J (Complex.I • u)⟫_ℂ).re ^ 2 = _
    simp [map_smul, inner_smul_right, Complex.mul_re, Complex.normSq_apply, pow_two]
  exact ⟨R, by simpa only [hnum] using hR, hRlo, hRhi⟩

end ComplexResonance

end Research.HFSecondOrderCore
