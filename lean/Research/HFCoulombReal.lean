import Research.HFCoulombPositivity

/-!
# Real components and order properties of the actual Coulomb form

All functions belong to the full distributional complex H¹ domain.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoulombReal

open MeasureTheory
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
  Research.HFCoulombGroundState Research.HFCoulombPositivity Research.HFDiamagnetic
open scoped InnerProductSpace ContDiff BigOperators

def Nonnegative (u : Domain) : Prop :=
  ∀ᵐ x ∂volume, (physical (Fin 3) u x).im = 0 ∧ 0 ≤ (physical (Fin 3) u x).re

theorem nuclearForm_nonneg (a : HFFormExtension.Position) (u v : Domain)
    (hu : Nonnegative u) (hv : Nonnegative v) : 0 ≤ nuclearForm a u v := by
  rw [nuclearForm, pullbackInner_apply, MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [weightedLp_coe a u, weightedLp_coe a v, hu, hv] with x hx hy hux hvx
  change 0 ≤ ⟪weightedLp a u x, weightedLp a v x⟫_ℝ
  rw [hx, hy]
  simp only [weightedRepresentative, real_inner_smul_left, real_inner_smul_right]
  have hi : 0 ≤ ⟪physical (Fin 3) u x, physical (Fin 3) v x⟫_ℝ := by
    rw [Complex.inner]
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hux.1, hvx.1, neg_zero, mul_zero, sub_zero] using mul_nonneg hvx.2 hux.2
  exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hi)

theorem weak_ground_supersolution {N : Type*} [Fintype N]
    (s ε : ℝ) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → HFFormExtension.Position) (u : Domain) (hu : Nonnegative u)
    (heq : ∀ v : Domain, coulombForm s Z A u v = ε * massForm u v)
    (v : Domain) (hv : Nonnegative v) : 0 ≤ freeForm s (-ε) u v := by
  have h := heq v
  simp only [coulombForm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul] at h
  have hn : 0 ≤ ∑ j, Z j * nuclearForm (A j) u v :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hZ j) (nuclearForm_nonneg (A j) u v hu hv))
  change 0 ≤ (s / 2) * gradientForm u v + (-ε) * massForm u v
  linarith

end Research.HFCoulombReal
