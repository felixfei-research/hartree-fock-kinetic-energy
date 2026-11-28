import Research.HFIntegerScaling
import Research.HFActualCoefficientDrop

/-!
# The actual fixed rational four-nucleus integer counterexample family

The geometry has charge 2 at −R e₁ and three unit charges at
R e₁−r e₂, R e₁, R e₁+r e₂. The final fixed rational shape is
a=R/q, b=r/q, with every physical geometry equal to this shape divided by M.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFScaledPaperGeometry

open Research.HFClusterLowMode Research.HFClusterSeparation Research.HFSobolev
  Research.HFRationalKinetic Research.HFIntegerScaling Research.HFDilationVariational
open scoped BigOperators Topology

abbrev Nucleus := Fin 1 ⊕ Fin 3

def baseIntegerCharges : Nucleus → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

def integerCharges (M : ℕ) (j : Nucleus) : ℕ := M * baseIntegerCharges j

theorem baseIntegerCharges_cast : (fun j => (baseIntegerCharges j : ℝ)) = paperCharges := by
  funext j
  cases j <;> simp [baseIntegerCharges, paperCharges, charges, Research.HFTrimerBalance.unitCharges]

theorem integerCharges_cast (M : ℕ) :
    (fun j => (M : ℝ) * paperCharges j) = (fun j => (integerCharges M j : ℝ)) := by
  funext j
  simp only [integerCharges, Nat.cast_mul, congrFun baseIntegerCharges_cast j]

theorem integerCharges_positive {M : ℕ} (hM : 0 < M) (j : Nucleus) : 0 < integerCharges M j := by
  cases j <;> simp only [integerCharges, baseIntegerCharges, Sum.elim_inl, Sum.elim_inr] <;>
    exact Nat.mul_pos hM (by decide)

theorem paperTrimerPositions_smul (c r : ℝ) (j : Fin 3) :
    Research.HFTrimerBalance.paperTrimerPositions (c * r) j =
      c • Research.HFTrimerBalance.paperTrimerPositions r j := by
  fin_cases j <;>
    simp [Research.HFTrimerBalance.paperTrimerPositions, smul_smul, smul_neg]

theorem paperGeometry_smul (c R r : ℝ) (j : Nucleus) :
    paperGeometry (c * R) (c * r) j = c • paperGeometry R r j := by
  cases j with
  | inl j => simp [paperGeometry, positions, smul_smul, smul_neg]
  | inr j =>
    simp only [paperGeometry, positions, Sum.elim_inr, paperTrimerPositions_smul,
      smul_add, smul_smul]

theorem scaled_geometry (R r q : ℚ) (M : ℕ) :
    (fun j => ((M : ℝ) * (q : ℝ))⁻¹ • paperGeometry (R : ℝ) (r : ℝ) j) =
      (fun j => (1 / (M : ℝ)) • paperGeometry ((R / q : ℚ) : ℝ) ((r / q : ℚ) : ℝ) j) := by
  funext j
  have hshape : paperGeometry ((R / q : ℚ) : ℝ) ((r / q : ℚ) : ℝ) j =
      (q : ℝ)⁻¹ • paperGeometry (R : ℝ) (r : ℝ) j := by
    push_cast
    simpa only [div_eq_mul_inv, mul_comm] using
      paperGeometry_smul (q : ℝ)⁻¹ (R : ℝ) (r : ℝ) j
  rw [hshape, smul_smul]
  congr 1
  field_simp

theorem paperGeometry_rational (R r : ℚ) :
    ∀ j i, ∃ a : ℚ, paperGeometry (R : ℝ) (r : ℝ) j i = (a : ℝ) := by
  intro j i
  cases j with
  | inl j =>
    fin_cases j
    fin_cases i <;> simp [paperGeometry, positions, axis, coordinate, ← Rat.cast_neg] <;>
      exact ⟨0, by simp⟩
  | inr j =>
    fin_cases j <;> fin_cases i <;> simp [paperGeometry, positions, axis, coordinate,
      Research.HFTrimerBalance.paperTrimerPositions, ← Rat.cast_neg] <;> exact ⟨0, by simp⟩

/-- One fixed actual rational geometry, rational kinetic parameter, and
uniform auxiliary kinetic margin. Every field is constructed below. -/
structure PaperFamily where
  R : ℚ
  r : ℚ
  q : ℚ
  R_pos : 0 < R
  r_pos : 0 < r
  q_pos : 0 < q
  q_lt_one : q < 1
  margin : ℝ
  margin_pos : 0 < margin
  couplingThreshold : ℝ
  couplingThreshold_pos : 0 < couplingThreshold
  minima : ∀ lam : ℝ, 0 < lam → lam ≤ couplingThreshold →
    ∃ u : CorrelatedState, ∃ v : HFState,
      IsGlobalMinimum (correlatedEnergy paperCharges (paperGeometry R r) q lam) u ∧
      IsGlobalMinimum (hfEnergy paperCharges (paperGeometry R r) q lam) v ∧
      Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -margin * lam ^ 2

/-- The core Coulomb counterexample data are constructed without any
spectral, perturbative, variational, resonance or coefficient-drop premise. -/
theorem exists_paperFamily : Nonempty PaperFamily := by
  obtain ⟨R, r, s, hR, hr, hs, hs1, hdrop⟩ :=
    Research.HFActualCoefficientDrop.exists_positive_rational_geometry_with_coefficient_drop
  obtain ⟨q, hq, hqi, d, hd, lam0, hlam0, hmin⟩ :=
    exists_rational_quantitative_reversal_of_drop paperCharges paperCharges_nonnegative
      (paperGeometry R r) paperCharges_positive s 1 hs hs1 hdrop
  exact ⟨{
    R := R
    r := r
    q := q
    R_pos := hR
    r_pos := hr
    q_pos := hq
    q_lt_one := by exact_mod_cast hqi.2
    margin := d
    margin_pos := hd
    couplingThreshold := lam0
    couplingThreshold_pos := hlam0
    minima := hmin
  }⟩

namespace PaperFamily

def horizontal (F : PaperFamily) : ℚ := F.R / F.q
def vertical (F : PaperFamily) : ℚ := F.r / F.q

theorem horizontal_pos (F : PaperFamily) : 0 < F.horizontal := div_pos F.R_pos F.q_pos
theorem vertical_pos (F : PaperFamily) : 0 < F.vertical := div_pos F.r_pos F.q_pos

theorem scaled_minima_with_cap (F : PaperFamily) (cap : ℝ) (hcap : 0 < cap) :
    ∃ M0 : ℕ, 0 < M0 ∧ ∀ M : ℕ, M0 ≤ M →
      0 < 1 / (M : ℝ) ∧ 1 / (M : ℝ) ≤ F.couplingThreshold ∧ 1 / (M : ℝ) ≤ cap ∧
        Nonempty (ScaledMinima paperCharges (paperGeometry F.R F.r) (F.q : ℝ) F.margin M) :=
  exists_scaled_minima_with_cap (F.q : ℝ) (by exact_mod_cast F.q_pos) paperCharges
    (paperGeometry F.R F.r) F.margin F.couplingThreshold F.couplingThreshold_pos F.minima cap hcap

theorem fixed_geometry (F : PaperFamily) (M : ℕ) :
    (fun j => ((M : ℝ) * (F.q : ℝ))⁻¹ • paperGeometry F.R F.r j) =
      (fun j => (1 / (M : ℝ)) • paperGeometry F.horizontal F.vertical j) :=
  scaled_geometry F.R F.r F.q M

end PaperFamily

/-- The original continuous-space kinetic counterexample has one fixed
positive rational four-nucleus shape and an infinite integer-charge family.
Every sufficiently large multiplier has actual exact and unrestricted
complex-spinor HF global minima with a uniform strictly negative kinetic
difference. -/
theorem exists_fixed_rational_integer_counterexample :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∃ M0 : ℕ, 0 < M0 ∧
      ∀ M : ℕ, M0 ≤ M → ∃ u : CorrelatedState, ∃ v : HFState,
        IsGlobalMinimum
          (correlatedEnergy (fun j => (integerCharges M j : ℝ))
            (fun j => (1 / (M : ℝ)) • paperGeometry a b j) 1 1) u ∧
        IsGlobalMinimum
          (hfEnergy (fun j => (integerCharges M j : ℝ))
            (fun j => (1 / (M : ℝ)) • paperGeometry a b j) 1 1) v ∧
        Research.HFDilation.kinetic u.1.2 - Research.HFDilation.kinetic v.1.2 ≤ -c := by
  obtain ⟨F⟩ := exists_paperFamily
  obtain ⟨M0, hM0, hfamily⟩ := F.scaled_minima_with_cap 1 zero_lt_one
  have hq : 0 < (F.q : ℝ) := by exact_mod_cast F.q_pos
  refine ⟨F.horizontal, F.vertical, F.horizontal_pos, F.vertical_pos,
    (F.q : ℝ) ^ 2 * F.margin, mul_pos (sq_pos_of_pos hq) F.margin_pos, M0, hM0, ?_⟩
  intro M hM
  obtain ⟨_, _, _, ⟨P⟩⟩ := hfamily M hM
  have he := P.exactPhysicalMinimum
  have hh := P.hfPhysicalMinimum
  rw [integerCharges_cast, F.fixed_geometry M] at he hh
  exact ⟨P.physicalExact, P.physicalHF, he, hh, P.physicalBound⟩

end Research.HFScaledPaperGeometry
