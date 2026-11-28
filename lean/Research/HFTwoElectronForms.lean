import Research.HFDilation
import Research.HFFormExtension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases

/-! # Actual two-electron Coulomb forms on the complete R⁶ weak H¹ domain -/

noncomputable section

namespace Research.HFTwoElectronForms

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators ContDiff
open Research.HFDilation Research.HFSobolev

def joinPositions (p : Position × Position) : Configuration :=
  WithLp.toLp 2 (fun ij ↦ if ij.1 = 0 then p.1 ij.2 else p.2 ij.2)

def splitPositions (x : Configuration) : Position × Position := (position x 0, position x 1)

theorem split_joinPositions (p : Position × Position) : splitPositions (joinPositions p) = p := by
  apply Prod.ext <;> ext i <;> simp [splitPositions, joinPositions, position]

theorem join_splitPositions (x : Configuration) : joinPositions (splitPositions x) = x := by
  ext ij
  rcases ij with ⟨j, i⟩
  fin_cases j <;> simp [joinPositions, splitPositions, position]

def splitLinearEquiv : Configuration ≃ₗ[ℝ] Position × Position where
  toFun := splitPositions
  invFun := joinPositions
  left_inv := join_splitPositions
  right_inv := split_joinPositions
  map_add' x y := by apply Prod.ext <;> ext i <;> rfl
  map_smul' a x := by apply Prod.ext <;> ext i <;> rfl

def splitEquiv : Configuration ≃L[ℝ] Position × Position :=
  splitLinearEquiv.toContinuousLinearEquiv

def splitMeasurableEquiv : Configuration ≃ᵐ Position × Position :=
  splitEquiv.toHomeomorph.toMeasurableEquiv

private def sumCoordinates : Fin 3 ⊕ Fin 3 ≃ Coord where
  toFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
  invFun := fun ij ↦ if ij.1 = 0 then Sum.inl ij.2 else Sum.inr ij.2
  left_inv s := by cases s <;> simp
  right_inv ij := by rcases ij with ⟨j, i⟩; fin_cases j <;> simp

/-- The real six-dimensional Lebesgue measure is exactly the product of the
two real three-dimensional Lebesgue measures under the physical split map. -/
theorem split_measurePreserving : MeasurePreserving splitMeasurableEquiv volume
    ((volume : Measure Position).prod volume) := by
  have h₁ := EuclideanSpace.volume_preserving_measurableEquiv Coord
  have h₂ := (volume_measurePreserving_piCongrLeft (fun _ : Coord ↦ ℝ) sumCoordinates).symm
  have h₃ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ)
  have h₄ := (PiLp.volume_preserving_toLp (Fin 3)).prod (PiLp.volume_preserving_toLp (Fin 3))
  convert h₄.comp (h₃.comp (h₂.comp h₁)) using 1

theorem join_measurePreserving : MeasurePreserving splitMeasurableEquiv.symm
    ((volume : Measure Position).prod volume) volume := split_measurePreserving.symm

theorem integral_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Configuration → F) :
    (∫ p : Position × Position, f (joinPositions p) ∂(volume.prod volume)) = ∫ x, f x :=
  join_measurePreserving.integral_comp' f

theorem integrable_split_iff {F : Type*} [NormedAddCommGroup F]
    (f : Configuration → F) :
    Integrable (fun p : Position × Position ↦ f (joinPositions p)) (volume.prod volume) ↔
      Integrable f volume :=
  join_measurePreserving.integrable_comp_emb splitMeasurableEquiv.symm.measurableEmbedding

def firstEmbedding : Position →ₗᵢ[ℝ] Configuration where
  toLinearMap := splitLinearEquiv.symm.toLinearMap.comp (LinearMap.inl ℝ Position Position)
  norm_map' x := by
    change ‖joinPositions (x, 0)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, joinPositions, Fintype.sum_prod_type]

theorem join_eq_first_add (x y : Position) :
    joinPositions (x, y) = firstEmbedding x + joinPositions (0, y) := by
  have h := splitLinearEquiv.symm.map_add (x, 0) (0, y)
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using h

theorem sliceMap_isometry (y : Position) : Isometry (fun x ↦ joinPositions (x, y)) := by
  rw [show (fun x ↦ joinPositions (x, y)) =
    (fun x ↦ firstEmbedding x + joinPositions (0, y)) from funext (fun x ↦ join_eq_first_add x y)]
  exact (isometry_add_right (joinPositions (0, y))).comp firstEmbedding.isometry

theorem slice_contDiff (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u) (y : Position) :
    ContDiff ℝ ∞ (fun x ↦ u (joinPositions (x, y))) := by
  exact hu.comp (splitEquiv.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))

theorem slice_hasCompactSupport (u : Configuration → ℂ) (hc : HasCompactSupport u)
    (y : Position) : HasCompactSupport (fun x ↦ u (joinPositions (x, y))) :=
  hc.comp_isClosedEmbedding (sliceMap_isometry y).isClosedEmbedding

theorem slice_derivative (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (x y : Position) :
    fderiv ℝ (fun z ↦ u (joinPositions (z, y))) x =
      (fderiv ℝ u (joinPositions (x, y))).comp firstEmbedding.toContinuousLinearMap := by
  have hs : HasFDerivAt (fun z ↦ joinPositions (z, y)) firstEmbedding.toContinuousLinearMap x := by
    rw [show (fun z ↦ joinPositions (z, y)) =
      (fun z ↦ firstEmbedding z + joinPositions (0, y)) from
        funext (fun z ↦ join_eq_first_add z y)]
    exact firstEmbedding.toContinuousLinearMap.hasFDerivAt.add_const (joinPositions (0, y))
  exact (((hu.differentiable (by simp)) (joinPositions (x, y))).hasFDerivAt.comp x hs).fderiv

theorem slice_derivative_norm_le (u : Configuration → ℂ) (hu : ContDiff ℝ ∞ u)
    (x y : Position) :
    ‖fderiv ℝ (fun z ↦ u (joinPositions (z, y))) x‖ ≤ ‖fderiv ℝ u (joinPositions (x, y))‖ := by
  rw [slice_derivative u hu]
  calc
    _ ≤ ‖fderiv ℝ u (joinPositions (x, y))‖ * ‖firstEmbedding.toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ u (joinPositions (x, y))‖ * 1 :=
      mul_le_mul_of_nonneg_left firstEmbedding.norm_toContinuousLinearMap_le (norm_nonneg _)
    _ = _ := mul_one _

def slicedKernel (center : Position → Position) (x : Configuration) : ℝ :=
  Research.HFCoulombForm.coulomb (position x 0 - center (position x 1))

theorem slicedKernel_nonneg (center : Position → Position) (x : Configuration) :
    0 ≤ slicedKernel center x := Research.HFCoulombForm.coulomb_nonneg _

theorem position_continuous (i : Fin 2) : Continuous (fun x : Configuration ↦ position x i) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun j ↦ PiLp.continuous_apply 2 (fun _ : Coord ↦ ℝ) (i, j))

theorem slicedKernel_measurable (center : Position → Position) (hc : Continuous center) :
    Measurable (slicedKernel center) :=
  (Research.HFCoulombForm.measurable_coulomb).comp
    ((position_continuous 0).sub (hc.comp (position_continuous 1))).measurable

theorem slicedKernel_join (center : Position → Position) (p : Position × Position) :
    slicedKernel center (joinPositions p) = Research.HFCoulombForm.coulomb (p.1 - center p.2) := by
  change Research.HFCoulombForm.coulomb
    ((splitPositions (joinPositions p)).1 - center (splitPositions (joinPositions p)).2) = _
  rw [split_joinPositions]

theorem smooth_sliced_coulomb_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (center : Position → Position), Continuous center →
      ∀ (u : Configuration → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
        Integrable (fun x ↦ slicedKernel center x * ‖u x‖ ^ 2) volume ∧
        (∫ x, slicedKernel center x * ‖u x‖ ^ 2) ≤
          ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  obtain ⟨C, hC, hcore⟩ :=
    Research.HFCoulombForm.coulomb_infinitesimal_form_bound_uniform_center ε hε
  refine ⟨C, hC, ?_⟩
  intro center hcenter u hu hc
  have hDcont : Continuous (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) :=
    (hu.continuous_fderiv (by simp)).norm.pow 2
  have hDcompact : HasCompactSupport (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Configuration →L[ℝ] ℂ ↦ ‖L‖ ^ 2) (by simp)
  have hDint : Integrable (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) volume :=
    hDcont.integrable_of_hasCompactSupport hDcompact
  have hMint : Integrable (fun z ↦ ‖u z‖ ^ 2) volume :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))
  have hDp : Integrable (fun p : Position × Position ↦ ‖fderiv ℝ u (joinPositions p)‖ ^ 2)
      (volume.prod volume) :=
    (integrable_split_iff (fun z : Configuration ↦ ‖fderiv ℝ u z‖ ^ 2)).mpr hDint
  have hMp : Integrable (fun p : Position × Position ↦ ‖u (joinPositions p)‖ ^ 2)
      (volume.prod volume) :=
    (integrable_split_iff (fun z : Configuration ↦ ‖u z‖ ^ 2)).mpr hMint
  let F : Position × Position → ℝ := fun p ↦
    Research.HFCoulombForm.coulomb (p.1 - center p.2) * ‖u (joinPositions p)‖ ^ 2
  have hFnonneg (p : Position × Position) : 0 ≤ F p :=
    mul_nonneg (Research.HFCoulombForm.coulomb_nonneg _) (sq_nonneg _)
  have hFmeas : AEStronglyMeasurable F (volume.prod volume) :=
    ((Research.HFCoulombForm.measurable_coulomb.comp
      (continuous_fst.sub (hcenter.comp continuous_snd)).measurable).aestronglyMeasurable).mul
      ((hu.continuous.comp splitEquiv.symm.continuous).norm.pow 2).aestronglyMeasurable
  have hslice (y : Position) : Integrable (fun x ↦ F (x, y)) volume ∧
      (∫ x, F (x, y)) ≤ ε * (∫ x, ‖fderiv ℝ u (joinPositions (x, y))‖ ^ 2) +
        C * (∫ x, ‖u (joinPositions (x, y))‖ ^ 2) := by
    have huv := slice_contDiff u hu y
    have hcv := slice_hasCompactSupport u hc y
    obtain ⟨hi, hb⟩ := hcore (center y) (fun x ↦ u (joinPositions (x, y)))
      (huv.of_le (by simp)) hcv
    refine ⟨hi, hb.trans ?_⟩
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hε.le
    apply integral_mono
      ((Research.HFCoulombForm.fderiv_memLp_two (huv.of_le (by simp)) hcv).integrable_norm_pow
        (by norm_num))
      ((hDcont.comp (sliceMap_isometry y).continuous).integrable_of_hasCompactSupport
        (hDcompact.comp_isClosedEmbedding (sliceMap_isometry y).isClosedEmbedding))
    intro x
    exact pow_le_pow_left₀ (norm_nonneg _) (slice_derivative_norm_le u hu x y) 2
  have hBint : Integrable (fun y ↦ ε * (∫ x, ‖fderiv ℝ u (joinPositions (x, y))‖ ^ 2) +
      C * (∫ x, ‖u (joinPositions (x, y))‖ ^ 2)) volume :=
    (hDp.integral_prod_right.const_mul ε).add (hMp.integral_prod_right.const_mul C)
  have houter : Integrable (fun y ↦ ∫ x, ‖F (x, y)‖) volume := by
    apply hBint.mono' hFmeas.prod_swap.norm.integral_prod_right'
    apply Filter.Eventually.of_forall
    intro y
    change ‖(∫ x : Position, ‖F (x, y)‖)‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg (fun x ↦ norm_nonneg (F (x, y))))]
    simpa only [Real.norm_of_nonneg (hFnonneg _)] using (hslice y).2
  have hFint : Integrable F (volume.prod volume) :=
    (integrable_prod_iff' hFmeas).mpr ⟨.of_forall (fun y ↦ (hslice y).1), houter⟩
  have hbound : (∫ p, F p ∂(volume.prod volume)) ≤
      ε * (∫ z, ‖fderiv ℝ u z‖ ^ 2) + C * (∫ z, ‖u z‖ ^ 2) := by
    rw [integral_prod_symm F hFint]
    calc
      _ ≤ ∫ y, ε * (∫ x, ‖fderiv ℝ u (joinPositions (x, y))‖ ^ 2) +
          C * (∫ x, ‖u (joinPositions (x, y))‖ ^ 2) :=
        integral_mono hFint.integral_prod_right hBint (fun y ↦ (hslice y).2)
      _ = _ := by
        rw [integral_add (hDp.integral_prod_right.const_mul ε) (hMp.integral_prod_right.const_mul C),
          integral_const_mul, integral_const_mul, ← integral_prod_symm _ hDp,
          ← integral_prod_symm _ hMp,
          integral_split (fun z : Configuration ↦ ‖fderiv ℝ u z‖ ^ 2),
          integral_split (fun z : Configuration ↦ ‖u z‖ ^ 2)]
  have hcfg : (fun p : Position × Position ↦
      slicedKernel center (joinPositions p) * ‖u (joinPositions p)‖ ^ 2) = F := by
    funext p
    rw [slicedKernel_join]
  refine ⟨(integrable_split_iff (fun x ↦ slicedKernel center x * ‖u x‖ ^ 2)).mp ?_, ?_⟩
  · rw [hcfg]
    exact hFint
  rw [← integral_split (fun x ↦ slicedKernel center x * ‖u x‖ ^ 2), hcfg]
  exact hbound

abbrev Domain := FormDomain Coord

def gradientSquared (u : Domain) : ℝ := ∑ i, ‖gradient Coord i u‖ ^ 2
def massSquared (u : Domain) : ℝ := ‖physical Coord u‖ ^ 2
def weightedDensity (K : Configuration → ℝ) (u : Domain) (x : Configuration) : ℝ :=
  K x * ‖physical Coord u x‖ ^ 2

theorem gradientSquared_nonneg (u : Domain) : 0 ≤ gradientSquared u :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem gradientSquared_continuous : Continuous gradientSquared :=
  continuous_finset_sum _ (fun i _ ↦ (gradient Coord i).continuous.norm.pow 2)

theorem massSquared_continuous : Continuous massSquared := (physical Coord).continuous.norm.pow 2

theorem weighted_bound_isClosed (K : Configuration → ℝ) (hK : Measurable K)
    (hK0 : ∀ x, 0 ≤ K x) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    IsClosed {u : Domain | Integrable (weightedDensity K u) volume ∧
      (∫ x, weightedDensity K u x) ≤ ε * gradientSquared u + C * massSquared u} := by
  apply IsSeqClosed.isClosed
  intro un u hmem ht
  have hp : Tendsto (fun n ↦ physical Coord (un n)) atTop (𝓝 (physical Coord u)) :=
    (physical Coord).continuous.continuousAt.tendsto.comp ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hbcont : Continuous (fun v : Domain ↦ ε * gradientSquared v + C * massSquared v) :=
    (continuous_const.mul gradientSquared_continuous).add (continuous_const.mul massSquared_continuous)
  apply Research.HFFormExtension.integral_bound_of_ae_limit
    (fun n ↦ (hmem (ns n)).1)
    (fun n ↦ .of_forall (fun x ↦ mul_nonneg (hK0 x) (sq_nonneg _)))
    (hK.aestronglyMeasurable.mul ((Lp.memLp (physical Coord u)).aestronglyMeasurable.norm.pow 2))
    (.of_forall (fun x ↦ mul_nonneg (hK0 x) (sq_nonneg _)))
    ?_ (fun n ↦ (hmem (ns n)).2)
    (hbcont.continuousAt.tendsto.comp (ht.comp hns.tendsto_atTop))
    (add_nonneg (mul_nonneg hε (gradientSquared_nonneg u)) (mul_nonneg hC (sq_nonneg _)))
  filter_upwards [hae] with x hx
  exact (hx.norm.pow 2).const_mul (K x)

theorem ofSmooth_massSquared (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    massSquared (ofSmooth Coord u hu hc) = ∫ x, ‖u x‖ ^ 2 := by
  rw [massSquared, physical_norm_sq_eq_integral]
  exact integral_congr_ae ((ofSmooth_physical Coord u hu hc).fun_comp (fun z ↦ ‖z‖ ^ 2))

theorem ofSmooth_gradientSquared (u : Configuration → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    gradientSquared (ofSmooth Coord u hu hc) = ∑ i, ∫ x, ‖classicalGradient Coord u i x‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [physical_norm_sq_eq_integral]
  exact integral_congr_ae ((ofSmooth_gradient Coord u hu hc i).fun_comp (fun z ↦ ‖z‖ ^ 2))

/-- A proved smooth-core estimate extends to the actual six-dimensional weak domain. -/
theorem form_bound_H1_of_smooth (K : Configuration → ℝ) (hK : Measurable K)
    (hK0 : ∀ x, 0 ≤ K x) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hcore : ∀ (w : Configuration → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x ↦ K x * ‖w x‖ ^ 2) volume ∧
        (∫ x, K x * ‖w x‖ ^ 2) ≤ ε * (∫ x, ‖fderiv ℝ w x‖ ^ 2) + C * (∫ x, ‖w x‖ ^ 2))
    (u : Domain) : Integrable (weightedDensity K u) volume ∧
      (∫ x, weightedDensity K u x) ≤ ε * gradientSquared u + C * massSquared u := by
  have hsub : Research.HFMollification.SmoothCore Coord ⊆
      {v : Domain | Integrable (weightedDensity K v) volume ∧
        (∫ x, weightedDensity K v x) ≤
          ε * gradientSquared v + C * massSquared v} := by
    rintro v ⟨w, hw, hc, rfl⟩
    obtain ⟨hi, hb⟩ := hcore w hw hc
    have heq : weightedDensity K (ofSmooth Coord w hw hc) =ᵐ[volume]
        (fun x ↦ K x * ‖w x‖ ^ 2) := by
      filter_upwards [ofSmooth_physical Coord w hw hc] with x hx
      simp only [weightedDensity, hx]
    refine ⟨hi.congr heq.symm, ?_⟩
    rw [integral_congr_ae heq, ofSmooth_massSquared, ofSmooth_gradientSquared]
    have hDint : Integrable (fun x ↦ ‖fderiv ℝ w x‖ ^ 2) volume :=
      ((hw.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        ((hc.fderiv ℝ).comp_left (g := fun L : Configuration →L[ℝ] ℂ ↦ ‖L‖ ^ 2) (by simp))
    have hparts (i : Coord) : Integrable (fun x ↦ ‖classicalGradient Coord w i x‖ ^ 2) volume :=
      (classicalGradient_memLp Coord w hw hc i).integrable_norm_pow (by norm_num)
    have hgrad : (∫ x, ‖fderiv ℝ w x‖ ^ 2) ≤ ∑ i, ∫ x, ‖classicalGradient Coord w i x‖ ^ 2 := by
      rw [← integral_finset_sum Finset.univ (fun i _ ↦ hparts i)]
      exact integral_mono hDint (integrable_finset_sum Finset.univ (fun i _ ↦ hparts i))
        (fun x ↦ Research.HFFormExtension.derivative_norm_sq_le_coordinate_sum (fderiv ℝ w x))
    exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hgrad hε) _)
  exact (closure_minimal hsub (weighted_bound_isClosed K
    hK hK0 hε hC))
    (Research.HFMollification.smoothCore_dense Coord u)

theorem sliced_coulomb_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (center : Position → Position), Continuous center →
      ∀ u : Domain, Integrable (weightedDensity (slicedKernel center) u) volume ∧
        (∫ x, weightedDensity (slicedKernel center) u x) ≤
          ε * gradientSquared u + C * massSquared u := by
  obtain ⟨C, hC, hcore⟩ := smooth_sliced_coulomb_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro center hcenter u
  exact form_bound_H1_of_smooth (slicedKernel center) (slicedKernel_measurable center hcenter)
    (slicedKernel_nonneg center) hε.le hC.le (hcore center hcenter) u

/-- Electron-electron repulsion is an actual infinitesimally form-bounded
Lebesgue Coulomb integral on the entire six-dimensional weak H¹ domain. -/
theorem repulsion_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Domain,
      Integrable (weightedDensity repulsionKernel u) volume ∧
        (∫ x, weightedDensity repulsionKernel u x) ≤
          ε * gradientSquared u + C * massSquared u := by
  obtain ⟨C, hC, h⟩ := sliced_coulomb_infinitesimal_form_bound_H1 ε hε
  exact ⟨C, hC, h id continuous_id⟩

theorem first_nucleus_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (u : Domain),
      Integrable (weightedDensity (nuclearKernel a 0) u) volume ∧
        (∫ x, weightedDensity (nuclearKernel a 0) u x) ≤
          ε * gradientSquared u + C * massSquared u := by
  obtain ⟨C, hC, h⟩ := sliced_coulomb_infinitesimal_form_bound_H1 ε hε
  exact ⟨C, hC, fun a ↦ h (fun _ ↦ a) continuous_const⟩

def swapIsometry : Configuration ≃ₗᵢ[ℝ] Configuration :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin 3)))

theorem position_swap_zero (x : Configuration) : position (swapIsometry x) 0 = position x 1 := by
  ext j
  simp [position, swapIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [Equiv.swap_apply_left]

theorem position_swap_one (x : Configuration) : position (swapIsometry x) 1 = position x 0 := by
  ext j
  simp [position, swapIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [Equiv.swap_apply_right]

theorem smooth_nuclear_coulomb_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (i : Fin 2) (u : Configuration → ℂ),
      ContDiff ℝ ∞ u → HasCompactSupport u →
        Integrable (fun x ↦ nuclearKernel a i x * ‖u x‖ ^ 2) volume ∧
        (∫ x, nuclearKernel a i x * ‖u x‖ ^ 2) ≤
          ε * (∫ x, ‖fderiv ℝ u x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  obtain ⟨C, hC, hcore⟩ := smooth_sliced_coulomb_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro a i u hu hc
  fin_cases i
  · exact hcore (fun _ ↦ a) continuous_const u hu hc
  · let w : Configuration → ℂ := fun x ↦ u (swapIsometry x)
    have hw : ContDiff ℝ ∞ w := hu.comp swapIsometry.toContinuousLinearEquiv.contDiff
    have hcW : HasCompactSupport w := hc.comp_homeomorph swapIsometry.toHomeomorph
    obtain ⟨hi, hb⟩ := hcore (fun _ ↦ a) continuous_const w hw hcW
    have hkernel (x : Configuration) :
        nuclearKernel a 1 (swapIsometry x) = slicedKernel (fun _ ↦ a) x := by
      rw [nuclearKernel, position_swap_one]
      rfl
    have hmass : (∫ x, ‖w x‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 :=
      swapIsometry.measurePreserving.integral_comp swapIsometry.toHomeomorph.measurableEmbedding
        (fun x ↦ ‖u x‖ ^ 2)
    have hder (x : Configuration) : ‖fderiv ℝ w x‖ = ‖fderiv ℝ u (swapIsometry x)‖ := by
      have hd := ((hu.differentiable (by simp)) (swapIsometry x)).hasFDerivAt.comp x
        swapIsometry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      change ‖fderiv ℝ (u ∘ swapIsometry) x‖ = _
      rw [hd.fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ swapIsometry
    have hderint : (∫ x, ‖fderiv ℝ w x‖ ^ 2) = ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
      simp_rw [hder]
      exact swapIsometry.measurePreserving.integral_comp
        swapIsometry.toHomeomorph.measurableEmbedding (fun x ↦ ‖fderiv ℝ u x‖ ^ 2)
    have hpot : (∫ x, slicedKernel (fun _ ↦ a) x * ‖w x‖ ^ 2) =
        ∫ x, nuclearKernel a 1 x * ‖u x‖ ^ 2 := by
      simpa only [hkernel] using
        swapIsometry.measurePreserving.integral_comp swapIsometry.toHomeomorph.measurableEmbedding
          (fun x ↦ nuclearKernel a 1 x * ‖u x‖ ^ 2)
    refine ⟨(swapIsometry.measurePreserving.integrable_comp_emb
      swapIsometry.toHomeomorph.measurableEmbedding
      (g := fun x ↦ nuclearKernel a 1 x * ‖u x‖ ^ 2)).mp ?_, ?_⟩
    · simpa only [Function.comp_apply, hkernel] using hi
    · rwa [hpot, hderint, hmass] at hb

/-- Both electrons and every nuclear location satisfy the same actual R⁶
infinitesimal form bound on the full distributional domain. -/
theorem nuclear_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (i : Fin 2) (u : Domain),
      Integrable (weightedDensity (nuclearKernel a i) u) volume ∧
        (∫ x, weightedDensity (nuclearKernel a i) u x) ≤
          ε * gradientSquared u + C * massSquared u := by
  obtain ⟨C, hC, hcore⟩ := smooth_nuclear_coulomb_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro a i u
  apply form_bound_H1_of_smooth (nuclearKernel a i) ?_ ?_ hε.le hC.le (hcore a i) u
  · exact ((position_continuous i).sub continuous_const).norm.measurable.inv
  · intro x
    exact inv_nonneg.mpr (norm_nonneg _)

section Spin

variable {κ : Type*} [Fintype κ]

def spinProjection (k : κ) : EuclideanSpace ℂ κ →L[ℝ] ℂ :=
  PiLp.proj 2 (fun _ : κ ↦ ℂ) k

/-- Every physical spin component inherits its actual distributional weak
derivatives. No component regularity is added as a premise. -/
theorem weakH1_component {u : Configuration → EuclideanSpace ℂ κ}
    {Du : Coord → Configuration → EuclideanSpace ℂ κ} (hu : WeakH1 u Du) (k : κ) :
    WeakH1 (fun x ↦ u x k) (fun i x ↦ Du i x k) := by
  refine ⟨hu.1.continuousLinearMap_comp (spinProjection k),
    fun i ↦ (hu.2.1 i).continuousLinearMap_comp (spinProjection k), ?_⟩
  intro φ hφ hc i
  have h := congrArg (spinProjection k) (hu.2.2 φ hφ hc i)
  rw [map_neg,
    ← (spinProjection k).integral_comp_comm (weak_derivative_test_integrable hu.1 hφ hc i),
    ← (spinProjection k).integral_comp_comm (weak_test_integrable (hu.2.1 i) hφ.continuous hc)] at h
  simpa only [map_smul, spinProjection, PiLp.proj_apply] using h

def spinComponentDomain {u : Configuration → EuclideanSpace ℂ κ}
    {Du : Coord → Configuration → EuclideanSpace ℂ κ} (hu : WeakH1 u Du) (k : κ) : Domain :=
  ofWeakGradient Coord (fun x ↦ u x k) (fun i x ↦ Du i x k)
    (weakH1_component hu k).1 (weakH1_component hu k).2.1 (by
      intro φ hφ hc i
      have he : coordinate Coord i = basisVector i := by
        ext j
        simp [coordinate, basisVector]
      simpa only [testDerivative, testPartial, he] using
        (weakH1_component hu k).2.2 φ hφ hc i)

theorem spinComponentDomain_physical {u : Configuration → EuclideanSpace ℂ κ}
    {Du : Coord → Configuration → EuclideanSpace ℂ κ} (hu : WeakH1 u Du) (k : κ) :
    physical Coord (spinComponentDomain hu k) =ᵐ[volume] fun x ↦ u x k :=
  (weakH1_component hu k).1.coeFn_toLp

theorem spinComponentDomain_gradient {u : Configuration → EuclideanSpace ℂ κ}
    {Du : Coord → Configuration → EuclideanSpace ℂ κ} (hu : WeakH1 u Du) (k : κ) (i : Coord) :
    gradient Coord i (spinComponentDomain hu k) =ᵐ[volume] fun x ↦ Du i x k :=
  ((weakH1_component hu k).2.1 i).coeFn_toLp

theorem spin_mass_decomposition {u : Configuration → EuclideanSpace ℂ κ}
    {Du : Coord → Configuration → EuclideanSpace ℂ κ} (hu : WeakH1 u Du) :
    (∑ k, massSquared (spinComponentDomain hu k)) = ∫ x, ‖u x‖ ^ 2 := by
  have hk (k : κ) : massSquared (spinComponentDomain hu k) = ∫ x, ‖u x k‖ ^ 2 := by
    rw [massSquared, physical_norm_sq_eq_integral]
    exact integral_congr_ae ((spinComponentDomain_physical hu k).fun_comp (fun z ↦ ‖z‖ ^ 2))
  simp_rw [hk]
  rw [← integral_finset_sum Finset.univ
    (fun k _ ↦ (weakH1_component hu k).1.integrable_norm_pow (by norm_num))]
  apply integral_congr_ae
  exact .of_forall (fun x ↦ (PiLp.norm_sq_eq_of_L2 (fun _ : κ ↦ ℂ) (u x)).symm)

theorem spin_gradient_decomposition {u : Configuration → EuclideanSpace ℂ κ}
    {Du : Coord → Configuration → EuclideanSpace ℂ κ} (hu : WeakH1 u Du) :
    (∑ k, gradientSquared (spinComponentDomain hu k)) = ∑ i, ∫ x, ‖Du i x‖ ^ 2 := by
  have hk (k : κ) (i : Coord) : ‖gradient Coord i (spinComponentDomain hu k)‖ ^ 2 =
      ∫ x, ‖Du i x k‖ ^ 2 := by
    rw [physical_norm_sq_eq_integral]
    exact integral_congr_ae ((spinComponentDomain_gradient hu k i).fun_comp (fun z ↦ ‖z‖ ^ 2))
  simp only [gradientSquared, hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_finset_sum Finset.univ
    (fun k _ ↦ ((weakH1_component hu k).2.1 i).integrable_norm_pow (by norm_num))]
  exact integral_congr_ae (.of_forall
    (fun x ↦ (PiLp.norm_sq_eq_of_L2 (fun _ : κ ↦ ℂ) (Du i x)).symm))

/-- A scalar R⁶ bound gives exactly the physical finite-spin direct-sum bound.
The spatial wavefunction space remains the full continuous R⁶ space. -/
theorem spin_form_bound (K : Configuration → ℝ) {ε C : ℝ}
    (hbound : ∀ v : Domain, Integrable (weightedDensity K v) volume ∧
      (∫ x, weightedDensity K v x) ≤ ε * gradientSquared v + C * massSquared v)
    {u : Configuration → EuclideanSpace ℂ κ} {Du : Coord → Configuration → EuclideanSpace ℂ κ}
    (hu : WeakH1 u Du) :
    Integrable (fun x ↦ K x * ‖u x‖ ^ 2) volume ∧
      (∫ x, K x * ‖u x‖ ^ 2) ≤ ε * (∑ i, ∫ x, ‖Du i x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  classical
  have heq (k : κ) : weightedDensity K (spinComponentDomain hu k) =ᵐ[volume]
      (fun x ↦ K x * ‖u x k‖ ^ 2) := by
    filter_upwards [spinComponentDomain_physical hu k] with x hx
    simp only [weightedDensity, hx]
  have hi (k : κ) : Integrable (fun x ↦ K x * ‖u x k‖ ^ 2) volume :=
    (hbound (spinComponentDomain hu k)).1.congr (heq k)
  have hsum : (fun x ↦ K x * ‖u x‖ ^ 2) = (fun x ↦ ∑ k, K x * ‖u x k‖ ^ 2) := by
    funext x
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  have hpot : (∫ x, K x * ‖u x‖ ^ 2) = ∑ k, ∫ x, weightedDensity K (spinComponentDomain hu k) x := by
    rw [hsum, integral_finset_sum Finset.univ (fun k _ ↦ hi k)]
    exact Finset.sum_congr rfl (fun k _ ↦ integral_congr_ae (heq k).symm)
  refine ⟨hsum.symm ▸ integrable_finset_sum Finset.univ (fun k _ ↦ hi k), ?_⟩
  rw [hpot]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ (hbound (spinComponentDomain hu k)).2)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum,
    spin_gradient_decomposition hu, spin_mass_decomposition hu] using hb

theorem spin_repulsion_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Configuration → EuclideanSpace ℂ κ)
      (Du : Coord → Configuration → EuclideanSpace ℂ κ), WeakH1 u Du →
      Integrable (fun x ↦ repulsionKernel x * ‖u x‖ ^ 2) volume ∧
        (∫ x, repulsionKernel x * ‖u x‖ ^ 2) ≤
          ε * (∑ i, ∫ x, ‖Du i x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := repulsion_infinitesimal_form_bound_H1 ε hε
  exact ⟨C, hC, fun _ _ hu ↦ spin_form_bound repulsionKernel h hu⟩

theorem spin_nuclear_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (i : Fin 2)
      (u : Configuration → EuclideanSpace ℂ κ) (Du : Coord → Configuration → EuclideanSpace ℂ κ),
      WeakH1 u Du → Integrable (fun x ↦ nuclearKernel a i x * ‖u x‖ ^ 2) volume ∧
        (∫ x, nuclearKernel a i x * ‖u x‖ ^ 2) ≤
          ε * (∑ i, ∫ x, ‖Du i x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := nuclear_infinitesimal_form_bound_H1 ε hε
  exact ⟨C, hC, fun a i _ _ hu ↦ spin_form_bound (nuclearKernel a i) (h a i) hu⟩

end Spin

def nuclearAttraction {N : Type*} [Fintype N]
    (Z : N → ℝ) (a : N → Position) (x : Configuration) : ℝ :=
  ∑ j, ∑ i : Fin 2, Z j * nuclearKernel (a j) i x

/-- Arbitrary finite positive nuclear clusters share the complete R⁶ form
domain with electron-electron repulsion, uniformly over their positions. -/
theorem finite_nuclei_infinitesimal_form_bound_H1 {N : Type*} [Fintype N]
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : N → Position) (u : Domain),
      Integrable (weightedDensity (nuclearAttraction Z a) u) volume ∧
        (∫ x, weightedDensity (nuclearAttraction Z a) u x) ≤
          ε * gradientSquared u + C * massSquared u := by
  classical
  let m : ℝ := ∑ p : N × Fin 2, Z p.1
  have hm : 0 ≤ m := Finset.sum_nonneg (fun p _ ↦ hZ p.1)
  let δ : ℝ := ε / (m + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C₀, hC₀, hcenter⟩ := nuclear_infinitesimal_form_bound_H1 δ hδ
  refine ⟨m * C₀ + 1, by positivity, ?_⟩
  intro a u
  have hi (p : N × Fin 2) : Integrable
      (fun x ↦ Z p.1 * weightedDensity (nuclearKernel (a p.1) p.2) u x) volume :=
    (hcenter (a p.1) p.2 u).1.const_mul (Z p.1)
  have hfun : weightedDensity (nuclearAttraction Z a) u =
      (fun x ↦ ∑ p : N × Fin 2, Z p.1 * weightedDensity (nuclearKernel (a p.1) p.2) u x) := by
    funext x
    simp only [weightedDensity, nuclearAttraction, Fintype.sum_prod_type,
      Finset.sum_mul, mul_assoc]
  have hint : Integrable (weightedDensity (nuclearAttraction Z a) u) volume := by
    rw [hfun]
    exact integrable_finset_sum Finset.univ (fun p _ ↦ hi p)
  refine ⟨hint, ?_⟩
  have heq : (∫ x, weightedDensity (nuclearAttraction Z a) u x) =
      ∑ p : N × Fin 2, Z p.1 * ∫ x, weightedDensity (nuclearKernel (a p.1) p.2) u x := by
    rw [hfun, integral_finset_sum Finset.univ (fun p _ ↦ hi p)]
    simp only [integral_const_mul]
  have hsmall : m * δ ≤ ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < m + 1)).mpr
    nlinarith
  calc
    _ = ∑ p : N × Fin 2, Z p.1 * ∫ x, weightedDensity (nuclearKernel (a p.1) p.2) u x := heq
    _ ≤ ∑ p : N × Fin 2, Z p.1 * (δ * gradientSquared u + C₀ * massSquared u) :=
      Finset.sum_le_sum (fun p _ ↦ mul_le_mul_of_nonneg_left (hcenter (a p.1) p.2 u).2 (hZ p.1))
    _ = (m * δ) * gradientSquared u + (m * C₀) * massSquared u := by
      rw [← Finset.sum_mul]
      dsimp only [m]
      ring
    _ ≤ _ := by
      have hmass : 0 ≤ massSquared u := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hsmall (gradientSquared_nonneg u)]

/-- The same finite-nuclear estimate holds for the original finite-spin
distributional `WeakH1` predicate, including the physical four spin channels. -/
theorem spin_finite_nuclei_infinitesimal_form_bound_H1
    {N κ : Type*} [Fintype N] [Fintype κ]
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : N → Position)
      (u : Configuration → EuclideanSpace ℂ κ) (Du : Coord → Configuration → EuclideanSpace ℂ κ),
      WeakH1 u Du → Integrable (fun x ↦ nuclearAttraction Z a x * ‖u x‖ ^ 2) volume ∧
        (∫ x, nuclearAttraction Z a x * ‖u x‖ ^ 2) ≤
          ε * (∑ i, ∫ x, ‖Du i x‖ ^ 2) + C * (∫ x, ‖u x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := finite_nuclei_infinitesimal_form_bound_H1 Z hZ ε hε
  exact ⟨C, hC, fun a _ _ hu ↦ spin_form_bound (nuclearAttraction Z a) (h a) hu⟩

/-- The actual signed two-electron Coulomb potential is integrable for every
state in the original finite-spin distributional H¹ class. -/
theorem spin_coulomb_potential_integrable {N κ : Type*} [Fintype N] [Fintype κ]
    (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j) (a : N → Position) (g : ℝ)
    {u : Configuration → EuclideanSpace ℂ κ} {Du : Coord → Configuration → EuclideanSpace ℂ κ}
    (hu : WeakH1 u Du) :
    Integrable (fun x ↦ (-nuclearAttraction Z a x + g * repulsionKernel x) * ‖u x‖ ^ 2) volume := by
  obtain ⟨C, hC, hN⟩ := spin_finite_nuclei_infinitesimal_form_bound_H1
    (κ := κ) Z hZ 1 (by norm_num)
  obtain ⟨D, hD, hE⟩ := spin_repulsion_infinitesimal_form_bound_H1 (κ := κ) 1 (by norm_num)
  have hi := (hN a u Du hu).1.neg.add ((hE u Du hu).1.const_mul g)
  convert hi using 1
  funext x
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

end Research.HFTwoElectronForms
