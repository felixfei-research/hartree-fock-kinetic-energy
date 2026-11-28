import Research.HFCoulombStrictPositivity
import Research.HFCoulombSimplicity
import Research.HFPhysicalMinimum

/-!
# The actual simple Coulomb ground state and physical HF minimum

Strict positivity, simplicity and the orthogonal spectral gap are derived
from the original finite nonnegative nonzero nuclear configuration.  The
physical HF endpoint has no supplied spectral, form-domain, or graph model.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFActualGround

open MeasureTheory
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
  Research.HFCoulombPositivity Research.HFCoulombReal Research.HFCoulombSimplicity
  Research.HFCoulombGap Research.HFDiamagnetic Research.HFVirtualSpace
open scoped InnerProductSpace

variable {N : Type*} [Fintype N]

theorem strictGroundPositivity (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : ε ≤ 0)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → HFFormExtension.Position) :
    StrictGroundPositivity s Z A ε := by
  intro u he hu hu0
  have hp := HFCoulombStrictPositivity.nonnegative_ground_strictly_positive
    s hs ε hε Z hZ A u hu0 hu he
  exact (hu.and hp).mono (fun _ h => ⟨h.1.1, h.2⟩)

theorem normalized_ground_simple (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : ε ≤ 0)
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (A : N → HFFormExtension.Position)
    (φ : HFFormExtension.Domain) (hm : massSquared φ = 1)
    (he : IsWeakEigenstate s Z A ε φ)
    (hlower : ∀ v : HFFormExtension.Domain, ε * massSquared v ≤ coulombForm s Z A v v) :
    ∀ u : HFFormExtension.Domain, IsWeakEigenstate s Z A ε u → ∃ c : ℂ, u = c • φ := by
  let w := modulusDomain (Fin 3) φ
  have hwm : massSquared w = 1 := (modulus_massSquared φ).trans hm
  have hwe : IsWeakEigenstate s Z A ε w := modulus_weak_eigenstate s ε hs.le Z A hlower φ he
  have hwn : Nonnegative w := modulusDomain_nonnegative (Fin 3) φ
  have hw0 : w ≠ 0 := by
    intro hz
    simp only [hz, massSquared, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_ne_one] at hwm
  have hp := strictGroundPositivity s hs ε hε Z hZ A
  have hwp : StrictPositive w := hp w hwe hwn hw0
  have hspan := groundSpace_simple_of_strict_positivity s ε hs.le Z A hlower hp w hwp hwm hwe
  obtain ⟨c, hc⟩ := hspan φ he
  have hc0 : c ≠ 0 := by
    intro hz
    have hφ0 : φ = 0 := by simpa only [hz, zero_smul] using hc
    simp only [hφ0, massSquared, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_ne_one] at hm
  intro u hu
  obtain ⟨d, hd⟩ := hspan u hu
  refine ⟨d / c, ?_⟩
  rw [hc, smul_smul, div_mul_cancel₀ d hc0]
  exact hd

theorem groundReference_isSimple {s : ℝ} (hs : 0 < s) {Z : N → ℝ}
    (hZ : ∀ j, 0 ≤ Z j) {A : N → HFFormExtension.Position}
    (r : GroundReference s Z A) : r.IsSimple :=
  normalized_ground_simple s hs r.energy r.energy_neg.le Z hZ A
    r.orbital r.normalized r.equation r.lower

def actualGap (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFFormExtension.Position) (hpos : ∃ j, 0 < Z j) :
    (actualGround s hs Z hZ A hpos).OrthogonalGap :=
  (actualGround s hs Z hZ A hpos).gapOfSimple hs hZ hpos
    (groundReference_isSimple hs hZ _)

/-- The actual negative Coulomb ground line is simple and has a positive
physical orthogonal gap.  Both are conclusions for the complete H¹ domain. -/
theorem exists_simple_isolated_negative_ground
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFFormExtension.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ (ε g : ℝ) (φ : HFFormExtension.Domain), ε < 0 ∧ 0 < g ∧ massSquared φ = 1 ∧
      IsWeakEigenstate s Z A ε φ ∧
      (∀ v : HFFormExtension.Domain, ε * massSquared v ≤ coulombForm s Z A v v) ∧
      (∀ v : HFFormExtension.Domain, IsWeakEigenstate s Z A ε v → ∃ c : ℂ, v = c • φ) ∧
      ∀ v : HFFormExtension.Domain, ⟪physical (Fin 3) φ, physical (Fin 3) v⟫_ℂ = 0 →
        (ε + g) * massSquared v ≤ coulombForm s Z A v v := by
  let r := actualGround s hs Z hZ A hpos
  let G := actualGap s hs Z hZ A hpos
  refine ⟨r.energy, G.value, r.orbital, r.energy_neg, G.positive, r.normalized,
    r.equation, r.lower, groundReference_isSimple hs hZ r, ?_⟩
  intro v hv
  have h := G.bound v hv
  change G.value * massSquared v ≤ coulombForm s Z A v v - r.energy * massSquared v at h
  nlinarith

/-- The actual all-complex-spinor HF minimum has a local analytic extension
in the interaction strength.  No spectral or nonlinear minimization premise
is supplied beyond the original Coulomb parameters. -/
theorem exists_analytic_global_HF_minimum
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFFormExtension.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ ε : ℝ, ε < 0 ∧ ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ E : ℝ → ℝ,
      ContDiffAt ℝ ⊤ E 0 ∧ E 0 = 2 * ε ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam0 →
        ∃ p : HFDilationVariational.HFState,
          HFDilationVariational.hfEnergy Z A s lam p = E lam ∧
          ∀ q : HFDilationVariational.HFState,
            E lam ≤ HFDilationVariational.hfEnergy Z A s lam q := by
  let r := actualGround s hs Z hZ A hpos
  exact ⟨r.energy, r.energy_neg, HFPhysicalMinimum.exists_analytic_HF_minimum_of_simple
    r hs hZ hpos (groundReference_isSimple hs hZ r)⟩

end Research.HFActualGround
