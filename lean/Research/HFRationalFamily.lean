import Research.HFDifferentiation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# One rational geometry and an entire integer-scaled family

The three parameter coordinates are the two nuclear shape parameters `R, r`
and the kinetic coefficient `s`. The functions below remain scalar functions:
the Coulomb operator, global Hartree--Fock minimizer, and the physical
interpretation of the energy derivative are not formalized here.

The local coupling interval is chosen only after the rational geometry has
been selected. No uniform perturbation radius over changing geometries is
assumed. All existential witnesses precede the universal integer multiplier.
-/

namespace Research.HF

open Set Filter
open scoped Topology

/-- The four centers from `eq:rationalshape`, before the common `1/M` scaling.
The definition works for both rational and real coordinates. -/
def fourCenters {K : Type*} [Zero K] [Neg K] (a b : K) : Fin 4 → Fin 3 → K :=
  ![![-a, 0, 0], ![a, -b, 0], ![a, 0, 0], ![a, b, 0]]

/-- Positive shape parameters make all four centers distinct. -/
theorem fourCenters_injective {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b : K} (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (fourCenters a b) := by
  intro i j hij
  have hx := congrFun hij 0
  have hy := congrFun hij 1
  have haa : -a ≠ a := by linarith
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hnb0 : -b ≠ 0 := neg_ne_zero.mpr hb0
  have hbb : -b ≠ b := by linarith
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (haa hx).elim
    | exact (haa hx.symm).elim
    | exact (hnb0 hy).elim
    | exact (hnb0 hy.symm).elim
    | exact (hbb hy).elim
    | exact (hbb hy.symm).elim
    | exact (hb0 hy).elim
    | exact (hb0 hy.symm).elim

/-- Analytic inputs at a single fixed parameter vector. The energy `E` is the
correlation energy in the intended application. The radius may depend on all
three coordinates. This definition contains no sign or integer-family claim. -/
def LocalEnergyRegularity
    (E : ℝ → ℝ → ℝ → ℝ → ℝ) (C : ℝ → ℝ → ℝ → ℝ)
    (Rem : ℝ → ℝ → ℝ → ℝ → ℝ) (p : Fin 3 → ℝ) : Prop :=
  DifferentiableAt ℝ (C (p 0) (p 1)) (p 2) ∧
  ∃ lamBar : ℝ, 0 < lamBar ∧
    (∀ lam ∈ Icc 0 lamBar,
      (fun t => E (p 0) (p 1) t lam) =ᶠ[𝓝 (p 2)]
        (fun t => lam ^ 2 * C (p 0) (p 1) t +
          lam ^ 3 * Rem (p 0) (p 1) t lam)) ∧
    (∀ lam ∈ Icc 0 lamBar,
      DifferentiableAt ℝ (fun t => Rem (p 0) (p 1) t lam) (p 2)) ∧
    ContinuousOn (fun lam => deriv (fun t => Rem (p 0) (p 1) t lam) (p 2))
      (Icc 0 lamBar)

/-- The precise scalar-family conclusion. One positive rational vector fixes
the shape and kinetic coefficient; `a = R/s` and `b = r/s` are positive
rationals. For every sufficiently large integer the displayed real centers
are distinct and the scaled derivative has the same strict negative margin.

This proposition does not identify that derivative with a Coulomb kinetic
energy difference. That operator-theoretic identification remains external. -/
def RationalUniformFamily
    (E : ℝ → ℝ → ℝ → ℝ → ℝ) (C : ℝ → ℝ → ℝ → ℝ)
    (U : Set (Fin 3 → ℝ)) : Prop :=
  ∃ q : Fin 3 → ℚ,
    (fun i => (q i : ℝ)) ∈ U ∧
    (∀ i, 0 < q i) ∧
    deriv (C (q 0 : ℝ) (q 1 : ℝ)) (q 2 : ℝ) < 0 ∧
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a = q 0 / q 2 ∧ b = q 1 / q 2 ∧
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ M : ℕ, M₀ ≤ M →
        Function.Injective (fourCenters ((a : ℝ) / (M : ℝ))
          ((b : ℝ) / (M : ℝ))) ∧
        ((q 2 : ℝ) * (M : ℝ)) ^ 2 *
          deriv (fun t => E (q 0 : ℝ) (q 1 : ℝ) t (1 / (M : ℝ)))
            (q 2 : ℝ) ≤ -c

/-- Select one rational parameter vector in the valid open region, preserve
its strictly negative coefficient response, then close the whole integer
family using its own local analytic window and compact remainder bound. -/
theorem rational_uniform_family_of_negative_response
    {E Rem : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ → ℝ → ℝ → ℝ}
    {U : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hU : IsOpen U) (hpU : p ∈ U) (hp : ∀ i, 0 < p i)
    (hresponse : ContinuousAt
      (fun x : Fin 3 → ℝ => deriv (C (x 0) (x 1)) (x 2)) p)
    (hnegative : deriv (C (p 0) (p 1)) (p 2) < 0)
    (hregular : ∀ x ∈ U, LocalEnergyRegularity E C Rem x) :
    RationalUniformFamily E C U := by
  have hpositive : {x : Fin 3 → ℝ | ∀ i, 0 < x i} ∈ 𝓝 p := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hp i))
  obtain ⟨q, hq, hqnegative⟩ := exists_rational_parameters_negative
    (Filter.inter_mem (hU.mem_nhds hpU) hpositive) hresponse hnegative
  have hqpos : ∀ i, 0 < q i := fun i => Rat.cast_pos.mp (hq.2 i)
  obtain ⟨hC, lamBar, hlamBar, hfactor, hRdiff, hRcont⟩ := hregular _ hq.1
  obtain ⟨c, hc, M₀, hM₀, hbound⟩ :=
    uniform_negative_scaling_of_factorized_energy (hq.2 2) hlamBar hC
      hqnegative hfactor hRdiff hRcont
  refine ⟨q, hq.1, hqpos, hqnegative,
    q 0 / q 2, q 1 / q 2, div_pos (hqpos 0) (hqpos 2),
    div_pos (hqpos 1) (hqpos 2), rfl, rfl, c, hc, M₀, hM₀, ?_⟩
  intro M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM₀ hM)
  refine ⟨fourCenters_injective ?_ ?_, hbound M hM⟩
  · exact div_pos (Rat.cast_pos.mpr (div_pos (hqpos 0) (hqpos 2))) hMpos
  · exact div_pos (Rat.cast_pos.mpr (div_pos (hqpos 1) (hqpos 2))) hMpos

/-- The full conditional scalar chain starting from the manuscript's endpoint
coefficient inequality at one real geometry. The mean-value point and the
final rational geometry are both selected by the proof. No negative response
at a preselected rational point, derivative expansion, remainder bound, or
uniform integer family is assumed. -/
theorem rational_uniform_family_of_coefficient_decrease
    {E Rem : ℝ → ℝ → ℝ → ℝ → ℝ} {C : ℝ → ℝ → ℝ → ℝ}
    {U : Set (Fin 3 → ℝ)} {R₀ r₀ lo hi : ℝ}
    (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hlo : 0 ≤ lo) (hlohi : lo < hi)
    (hU : IsOpen U)
    (hline : ∀ s ∈ Ioo lo hi, (![R₀, r₀, s] : Fin 3 → ℝ) ∈ U)
    (hCcont : ContinuousOn (C R₀ r₀) (Icc lo hi))
    (hCdiff : DifferentiableOn ℝ (C R₀ r₀) (Ioo lo hi))
    (hdrop : C R₀ r₀ hi < C R₀ r₀ lo)
    (hresponse : ∀ s ∈ Ioo lo hi, ContinuousAt
      (fun x : Fin 3 → ℝ => deriv (C (x 0) (x 1)) (x 2))
      (![R₀, r₀, s] : Fin 3 → ℝ))
    (hregular : ∀ x ∈ U, LocalEnergyRegularity E C Rem x) :
    RationalUniformFamily E C U := by
  obtain ⟨s, hs, hnegative⟩ := exists_negative_derivative hlohi hCcont hCdiff hdrop
  apply rational_uniform_family_of_negative_response
    (p := ![R₀, r₀, s]) hU (hline s hs) ?_ (hresponse s hs) hnegative hregular
  intro i
  fin_cases i
  · exact hR₀
  · exact hr₀
  · exact lt_of_le_of_lt hlo hs.1

end Research.HF
