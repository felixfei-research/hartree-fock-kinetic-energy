import Research.HFDiamagnetic
import Research.HFCoulombGroundState

/-!
# An actual nonnegative Coulomb ground state

The full complex H¹ ground state is replaced by its actual modulus.  The
diamagnetic inequality and the global form lower bound prove that this modulus
attains exactly the same energy.  Its weak eigen-equation is then derived from
positivity of the shifted quadratic form.
-/

noncomputable section

namespace Research.HFCoulombPositivity

open MeasureTheory
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
  Research.HFDiamagnetic
open scoped InnerProductSpace

theorem nonnegativeForm_vanishes_of_diagonal_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x)
    (u : E) (hu : B u u = 0) (v : E) : B u v = 0 := by
  have h := discrim_le_zero (a := B v v) (b := 2 * B u v) (c := B u u) (fun t => by
    have hp := hpos (t • v + u)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at hp
    rw [hsym v u] at hp
    nlinarith only [hp])
  dsimp [discrim] at h
  rw [hu] at h
  nlinarith only [h, sq_nonneg (B u v)]

theorem modulus_massSquared (u : Domain) :
    massSquared (modulusDomain (Fin 3) u) = massSquared u := by
  simp only [massSquared, modulusDomain_physical_norm]

theorem modulus_nuclearDensity (a : HFFormExtension.Position) (u : Domain) :
    nuclearDensity a (modulusDomain (Fin 3) u) =ᵐ[volume] nuclearDensity a u := by
  filter_upwards [modulusDomain_physical (Fin 3) u] with x hx
  simp only [nuclearDensity, hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

theorem modulus_coulombForm_le {N : Type*} [Fintype N]
    (s : ℝ) (hs : 0 ≤ s) (Z : N → ℝ) (A : N → HFFormExtension.Position) (u : Domain) :
    coulombForm s Z A (modulusDomain (Fin 3) u) (modulusDomain (Fin 3) u) ≤
      coulombForm s Z A u u := by
  rw [coulombForm_diagonal, coulombForm_diagonal]
  have hn (j : N) : (∫ x, nuclearDensity (A j) (modulusDomain (Fin 3) u) x) =
      ∫ x, nuclearDensity (A j) u x := integral_congr_ae (modulus_nuclearDensity (A j) u)
  simp only [hn]
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left (diamagnetic_inequality (Fin 3) u) (div_nonneg hs zero_le_two)) _

theorem massForm_symmetric (x y : Domain) : massForm x y = massForm y x := by
  have hxy := pullbackInner_apply (physical (Fin 3)) x y
  have hyx := pullbackInner_apply (physical (Fin 3)) y x
  exact hxy.trans ((real_inner_comm _ _).trans hyx.symm)

set_option maxHeartbeats 800000 in
/-- A finite nonnegative nuclear configuration with a positive charge has an
actual normalized, real, nonnegative ground state of its full complex Coulomb
form.  Both attainment and the weak eigen-equation are conclusions. -/
theorem exists_nonnegative_ground {N : Type*} [Fintype N]
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFFormExtension.Position) (hpos : ∃ j, 0 < Z j) :
    ∃ (ε : ℝ) (u : Domain), ε < 0 ∧ massSquared u = 1 ∧
      (∀ᵐ x ∂volume, (physical (Fin 3) u x).im = 0 ∧ 0 ≤ (physical (Fin 3) u x).re) ∧
      coulombForm s Z A u u = ε ∧
      (∀ v : Domain, coulombForm s Z A u v = ε * massForm u v) ∧
      ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v := by
  obtain ⟨ε, w, hε, hm, he, _, hlower⟩ :=
    HFCoulombGroundState.exists_negative_ground s hs Z hZ A hpos
  let u := modulusDomain (Fin 3) w
  have hmu : massSquared u = 1 := (modulus_massSquared w).trans hm
  have heu : coulombForm s Z A u u = ε := by
    apply le_antisymm
    · exact (modulus_coulombForm_le s hs.le Z A w).trans_eq he
    · simpa only [hmu, mul_one] using hlower u
  refine ⟨ε, u, hε, hmu, modulusDomain_nonnegative (Fin 3) w, heu, ?_, hlower⟩
  intro v
  let B : Domain →L[ℝ] Domain →L[ℝ] ℝ := coulombForm s Z A - ε • massForm
  have hBsym (x y : Domain) : B x y = B y x := by
    change coulombForm s Z A x y - ε * massForm x y =
      coulombForm s Z A y x - ε * massForm y x
    exact congrArg₂ (fun a b : ℝ => a - ε * b)
      (coulombForm_symmetric s Z A x y) (massForm_symmetric x y)
  have hBpos (x : Domain) : 0 ≤ B x x := by
    change 0 ≤ coulombForm s Z A x x - ε * massForm x x
    rw [massForm_diagonal]
    exact sub_nonneg.mpr (hlower x)
  have hBu : B u u = 0 := by
    change coulombForm s Z A u u - ε * massForm u u = 0
    rw [massForm_diagonal, hmu, heu, mul_one, sub_self]
  have h := nonnegativeForm_vanishes_of_diagonal_zero B hBsym hBpos u hBu v
  exact sub_eq_zero.mp h

end Research.HFCoulombPositivity
