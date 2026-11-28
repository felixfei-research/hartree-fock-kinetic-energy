import Research.HFPhysicalMinimum
import Research.HFJointRegularity

/-!
# The true kinetic form in the occupied graph

The entries are inner products of the distributional spatial derivatives
of actual complex H¹ spin orbitals.  Only the occupied index is finite.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFKineticGraph

open Research.HFGlobalCore Research.HFNonlinear Research.HFNonlinear.CoulombModel
  Research.HFSobolev Research.HFVirtualSpace Research.HFVirtualSpace.GroundReference
  Research.HFCoulombInteraction Research.HFJointRegularity
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder

section Gram

variable {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

theorem gram_form_quotient (j : V →L[ℂ] H) (X : Fin 2 → V) (Y : Fin 2 → K) :
    graphFormEnergy (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ Y) =
      (((1 + overlap j X 1 1) * ⟪Y 0, Y 0⟫_ℂ +
        (1 + overlap j X 0 0) * ⟪Y 1, Y 1⟫_ℂ -
        overlap j X 0 1 * ⟪Y 1, Y 0⟫_ℂ -
        overlap j X 1 0 * ⟪Y 0, Y 1⟫_ℂ) / graphDenominator j X).re := by
  simp only [graphFormEnergy, graphInverse, realTrace, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul]
  rw [← graphDenominator_eq_det]
  congr 1
  simp [overlap, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two, Matrix.gram_apply, Matrix.add_apply, div_eq_mul_inv]
  ring

theorem contDiff_gram_form (j : V →L[ℂ] H)
    (Y : (Fin 2 → V) → Fin 2 → K) (n : WithTop ℕ∞)
    (hY : ∀ i, ContDiff ℝ n (fun X => Y X i)) :
    ContDiff ℝ n (fun X => graphFormEnergy
      (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ (Y X))) := by
  have hO (i k : Fin 2) : ContDiff ℝ n (fun X : Fin 2 → V => overlap j X i k) :=
    (((j.restrictScalars ℝ).contDiff).comp (contDiff_apply ℝ V i)).inner ℂ
      (((j.restrictScalars ℝ).contDiff).comp (contDiff_apply ℝ V k))
  have hI (i k : Fin 2) : ContDiff ℝ n (fun X => ⟪Y X i, Y X k⟫_ℂ) :=
    (hY i).inner ℂ (hY k)
  have hD : ContDiff ℝ n (graphDenominator j) :=
    ((contDiff_const.add (hO 0 0)).mul (contDiff_const.add (hO 1 1))).sub
      ((hO 0 1).mul (hO 1 0))
  have hnum : ContDiff ℝ n (fun X =>
      (1 + overlap j X 1 1) * ⟪Y X 0, Y X 0⟫_ℂ +
        (1 + overlap j X 0 0) * ⟪Y X 1, Y X 1⟫_ℂ -
        overlap j X 0 1 * ⟪Y X 1, Y X 0⟫_ℂ -
        overlap j X 1 0 * ⟪Y X 0, Y X 1⟫_ℂ) :=
    (((contDiff_const.add (hO 1 1)).mul (hI 0 0)).add
      ((contDiff_const.add (hO 0 0)).mul (hI 1 1))).sub
      ((hO 0 1).mul (hI 1 0)) |>.sub ((hO 1 0).mul (hI 0 1))
  have heq : (fun X => graphFormEnergy
      (Matrix.gram ℂ (fun i => j (X i))) (Matrix.gram ℂ (Y X))) =
      fun X => (((1 + overlap j X 1 1) * ⟪Y X 0, Y X 0⟫_ℂ +
        (1 + overlap j X 0 0) * ⟪Y X 1, Y X 1⟫_ℂ -
        overlap j X 0 1 * ⟪Y X 1, Y X 0⟫_ℂ -
        overlap j X 1 0 * ⟪Y X 0, Y X 1⟫_ℂ) / graphDenominator j X).re := by
    funext X
    exact gram_form_quotient j X (Y X)
  rw [heq]
  simpa only [div_eq_mul_inv] using
    Complex.reCLM.contDiff.comp (hnum.mul (hD.inv (graphDenominator_ne_zero j)))

omit [InnerProductSpace ℂ V] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [NormedAddCommGroup H] in
theorem gram_rightMul (Y : Fin 2 → K) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.gram ℂ (frameRightMul Y S) = S.conjTranspose * Matrix.gram ℂ Y * S := by
  ext i k
  simp only [Matrix.gram_apply, frameRightMul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [starRingEnd_apply]
  ring

omit [InnerProductSpace ℂ V] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [NormedAddCommGroup H] in
/-- The inverse Gram weight transports every actual quadratic form, not
just the shifted reference energy, under occupied normalization. -/
theorem normalized_gram_form (B : Matrix (Fin 2) (Fin 2) ℂ) (Y : Fin 2 → K)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S)
    (hn : S.conjTranspose * (1 + B) * S = 1) :
    graphFormEnergy B (Matrix.gram ℂ Y) = ∑ i, ‖frameRightMul Y S i‖ ^ 2 := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hp : (S * S.conjTranspose) * (1 + B) = 1 := by
    have hh := congrArg (fun A => S * A * S⁻¹) hn
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, mul_one, one_mul] using hh
  have hi : graphInverse B = S * S.conjTranspose := Matrix.inv_eq_left_inv hp
  unfold graphFormEnergy realTrace
  rw [hi, Matrix.mul_assoc S S.conjTranspose (Matrix.gram ℂ Y), Matrix.trace_mul_comm]
  rw [← gram_rightMul]
  simp [Matrix.trace, Matrix.diag, Matrix.gram, inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow]

end Gram

section ActualKinetic

variable {N : Type*} [Fintype N] {s : ℝ} {Z : N → ℝ} {A : N → HFVirtualSpace.Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j) (G : r.OrthogonalGap)

local instance : InnerProductSpace ℝ (r.SpinVirtual hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (r.SpinVirtual hs hZ G)

def frameKinetic (F : SpinFrame) : ℝ :=
  (∑ i : Fin 2, ∑ σ : Fin 2, Research.HFFormExtension.gradientSquared (F (i, σ))) / 2

theorem frameKinetic_nonneg (F : SpinFrame) : 0 ≤ frameKinetic F := by
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun σ _ => Research.HFFormExtension.gradientSquared_nonneg (F (i, σ))))

def graphKinetic (X : Fin 2 → r.SpinVirtual hs hZ G) : ℝ :=
  (∑ σ : Fin 2, ∑ k : Fin 3,
    graphFormEnergy (Matrix.gram ℂ (fun i => r.spinToL2 hs hZ G (X i)))
      (Matrix.gram ℂ (fun i => gradient (Fin 3) k (r.rawFrame hs hZ G X (i, σ))))) / 2

theorem graphKinetic_analytic : ContDiff ℝ ⊤ (graphKinetic r hs hZ G) := by
  apply ContDiff.div_const
  apply ContDiff.sum
  intro σ _
  apply ContDiff.sum
  intro k _
  apply contDiff_gram_form
  intro i
  exact ((gradient (Fin 3) k).restrictScalars ℝ).contDiff.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Fin 2 => HFVirtualSpace.Domain)
      (i, σ)).contDiff.comp (contDiff_const.add (r.graphLiftReal hs hZ G).contDiff))

theorem graphKinetic_nonneg (X : Fin 2 → r.SpinVirtual hs hZ G) :
    0 ≤ graphKinetic r hs hZ G X := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro σ _
  apply Finset.sum_nonneg
  intro k _
  exact realTrace_mul_nonneg
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_gram ℂ
      (fun i => r.spinToL2 hs hZ G (X i)))).inv.posSemidef
    (Matrix.posSemidef_gram ℂ _)

theorem graphKinetic_normalized (X : Fin 2 → r.SpinVirtual hs hZ G)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : IsUnit S)
    (hn : S.conjTranspose * occupiedGram (r.rawFrame hs hZ G X) * S = 1) :
    frameKinetic (mixedFrame (r.rawFrame hs hZ G X) S) = graphKinetic r hs hZ G X := by
  have hn' : S.conjTranspose * (1 + Matrix.gram ℂ
      (fun i => r.spinToL2 hs hZ G (X i))) * S = 1 := by
    rwa [← r.rawFrame_gram hs hZ G X]
  have hentry (σ : Fin 2) (k : Fin 3) :
      graphFormEnergy (Matrix.gram ℂ (fun i => r.spinToL2 hs hZ G (X i)))
        (Matrix.gram ℂ (fun i => gradient (Fin 3) k (r.rawFrame hs hZ G X (i, σ)))) =
        ∑ i : Fin 2, ‖gradient (Fin 3) k
          (mixedFrame (r.rawFrame hs hZ G X) S (i, σ))‖ ^ 2 := by
    rw [normalized_gram_form _ _ S hS hn']
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    simp only [frameRightMul, Fin.sum_univ_two, mixedFrame, map_add, map_smul]
  apply congrArg (fun q : ℝ => q / 2)
  change (∑ i : Fin 2, ∑ σ : Fin 2, ∑ k : Fin 3,
      ‖gradient (Fin 3) k (mixedFrame (r.rawFrame hs hZ G X) S (i, σ))‖ ^ 2) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => (hentry σ k).symm)

end ActualKinetic

end Research.HFKineticGraph
