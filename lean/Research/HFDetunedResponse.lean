import Research.HFDetunedGap
import Research.HFExactMinimum

/-!
# Uniform actual form-dual response in the detuned cluster regime

The estimates use the actual six-dimensional Coulomb form, its position-uniform
infinitesimal bound, and the proved physical one-body gap. No assertion that
the repulsion applied to a ground vector belongs to L² is required.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFDetunedResponse

open Research.HFSobolev Research.HFExactPhysicalSpace Research.HFVirtualSpace
open Research.HFClusterLowMode
open Research.HFExactResponse.CoulombModel (spinRepulsionForm spinForcing_norm_bound)
open scoped InnerProductSpace BigOperators

abbrev Position := Research.HFFormExtension.Position
abbrev TwoDomain := Research.HFTensorSpectral.TwoDomain

local instance : InnerProductSpace ℝ TwoDomain := InnerProductSpace.rclikeToReal ℂ TwoDomain
local instance : NormedSpace ℝ TwoDomain := inferInstance
local instance : NormedSpace ℝ SpinDomain := inferInstance
local instance : NormedAddCommGroup (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (TwoDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (SpinDomain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (SpinDomain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N]

/-- Both the shift and the full H¹ coercivity constant are independent of
all nuclear positions, on the actual four-spin six-dimensional domain. -/
theorem uniform_spin_coercivity (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (A : N → Position) (U : SpinDomain),
      c * ‖U‖ ^ 2 ≤ spinFreeForm s Z A U U + C * ‖spinPhysical U‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := Research.HFTwoElectronOperator.finite_nuclei_infinitesimal_bound
    Z hZ (s / 4) (by positivity)
  let c := min (s / 4) 1
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hscalar (A : N → Position) (u : TwoDomain) :
      c * ‖u‖ ^ 2 ≤ Research.HFTwoElectronOperator.coulombForm s 0 Z A u u +
        (C + 1) * ‖physical Coord u‖ ^ 2 := by
    have hg := mul_le_mul_of_nonneg_right (min_le_left (s / 4) 1)
      (Research.HFTwoElectronForms.gradientSquared_nonneg u)
    have hm := mul_le_mul_of_nonneg_right (min_le_right (s / 4) 1)
      (sq_nonneg ‖physical Coord u‖)
    have h := hb A u
    rw [Research.HFTwoElectronOperator.coulombForm_diagonal,
      Research.HFTwoElectronOperator.formDomain_norm_identity]
    dsimp only [c, Research.HFTwoElectronForms.massSquared,
      Research.HFTwoElectronForms.weightedDensity] at h ⊢
    nlinarith only [hg, hm, h]
  refine ⟨C + 1, c, by positivity, hc, ?_⟩
  intro A U
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun st _ => hscalar A (U st))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← spinFreeForm_apply,
    ← Finset.mul_sum, ← spinPhysical_norm_sq] at hsum
  exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum U) hc.le).trans hsum

section Embedding
variable {s : ℝ} {Z : N → ℝ} {A : N → Position}
variable (r : GroundReference s Z A) (hs : 0 < s) (hZ : ∀ j, 0 ≤ Z j)
variable (G : r.OrthogonalGap)

local instance : NormedAddCommGroup (Virtual r hs hZ G) := inferInstance
local instance : InnerProductSpace ℂ (Virtual r hs hZ G) := inferInstance
local instance : InnerProductSpace ℝ (Virtual r hs hZ G) :=
  InnerProductSpace.rclikeToReal ℂ (Virtual r hs hZ G)
local instance : NormedSpace ℝ (Virtual r hs hZ G) := inferInstance
local instance : NormedAddCommGroup (Virtual r hs hZ G →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Virtual r hs hZ G →L[ℝ] ℝ) := inferInstance

/-- A quantitative inclusion from the true virtual energy Hilbert space to
the complete physical H¹ space, using only positive constants shared by the
whole geometry family. -/
theorem virtualToSpin_norm_bound (C c δ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hδ : 0 < δ) (hG : δ ≤ G.value)
    (hb : ∀ U : SpinDomain, c * ‖U‖ ^ 2 ≤
      spinFreeForm s Z A U U + C * ‖spinPhysical U‖ ^ 2) :
    ‖virtualToSpin r hs hZ G‖ ≤ Real.sqrt ((δ + C) / (c * δ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hbasic := hb (virtualToSpin r hs hZ G x)
  have he := virtual_norm_sq r hs hZ G x
  have hgap := (mul_le_mul_of_nonneg_right hG
    (sq_nonneg ‖virtualToL2 r hs hZ G x‖)).trans (virtual_gap r hs hZ G x)
  change c * ‖virtualToSpin r hs hZ G x‖ ^ 2 ≤
    spinFreeForm s Z A (virtualToSpin r hs hZ G x) (virtualToSpin r hs hZ G x) +
      C * ‖virtualToL2 r hs hZ G x‖ ^ 2 at hbasic
  have hnegative := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) r.energy_neg.le)
      (sq_nonneg ‖virtualToL2 r hs hZ G x‖)
  have hbasic' : c * ‖virtualToSpin r hs hZ G x‖ ^ 2 ≤
      ‖x‖ ^ 2 + C * ‖virtualToL2 r hs hZ G x‖ ^ 2 := by
    linarith only [hbasic, he, hnegative]
  have h1 := mul_le_mul_of_nonneg_right hbasic' hδ.le
  have h2 := mul_le_mul_of_nonneg_right hgap hC.le
  have hsq : ‖virtualToSpin r hs hZ G x‖ ^ 2 ≤
      ((δ + C) / (c * δ)) * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hc hδ)).mpr
    nlinarith only [h1, h2]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (δ + C) / (c * δ))]
  exact hsq

/-- The actual normalized free singlet has a position-uniform full H¹ norm.
Its genuine negative energy and mass one supply the estimate directly. -/
theorem groundSpin_norm_bound (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ U : SpinDomain, c * ‖U‖ ^ 2 ≤
      spinFreeForm s Z A U U + C * ‖spinPhysical U‖ ^ 2) :
    ‖groundSpin r‖ ≤ Real.sqrt (C / c) := by
  have h := hb (groundSpin r)
  rw [groundSpin_energy, groundSpin_mass, mul_one] at h
  have hsq : ‖groundSpin r‖ ^ 2 ≤ C / c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [h, r.energy_neg]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity : 0 ≤ C / c)]
  exact hsq
end Embedding

/-- Uniform control of the actual form-dual exact forcing on arbitrary
nuclear geometries whose physical ground gap is bounded below by δ. -/
theorem uniform_exact_forcing (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : N → Position) (r : GroundReference s Z A)
      (G : r.OrthogonalGap), δ ≤ G.value → ‖Research.HFExactMinimum.forcing r hs hZ G‖ ≤ K := by
  obtain ⟨C, c, hC, hc, hb⟩ := uniform_spin_coercivity s hs Z hZ
  let B := ‖spinRepulsionForm‖ * Real.sqrt (C / c) * Real.sqrt ((δ + C) / (c * δ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro A r G hG
  have hL := virtualToSpin_norm_bound r hs hZ G C c δ hC hc hδ hG (hb A)
  have hU := groundSpin_norm_bound r C c hC hc (hb A)
  have h := spinForcing_norm_bound (groundSpin r) ((virtualToSpin r hs hZ G).restrictScalars ℝ)
  rw [ContinuousLinearMap.norm_restrictScalars] at h
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hU (norm_nonneg spinRepulsionForm))
    hL (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  change ‖Research.HFExactMinimum.forcing r hs hZ G‖ ≤ _ at h
  exact (h.trans hmul).trans (by dsimp only [B]; linarith only [hB])

/-- The real paper geometry has a smaller kinetic parameter and a uniformly
bounded exact second-order response for every sufficiently separated member
whose internal radius lies in the fixed positive interval. Every gap package
in this conclusion is constructed from the proved actual full-space bound. -/
theorem exists_uniform_detuned_response (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ (s : ℝ) (hs : 0 < s) (δ R₀ K : ℝ), s < 1 ∧ 0 < δ ∧ 0 < R₀ ∧ 0 < K ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ, t ∈ Set.Icc a b →
      ∀ r : GroundReference s paperCharges (paperGeometry R t),
        ∃ G : r.OrthogonalGap, G.value = δ ∧
          ‖Research.HFExactMinimum.forcing r hs paperCharges_nonnegative G‖ ≤ K ∧
          -(K ^ 2) ≤ -‖Research.HFExactMinimum.forcing r hs paperCharges_nonnegative G‖ ^ 2 := by
  obtain ⟨s, hs, δ, R₀, hs1, hδ, hR₀, hg⟩ :=
    Research.HFDetunedGap.exists_uniform_detuned_gap a b ha hab
  obtain ⟨K, hK, hbound⟩ := uniform_exact_forcing s hs paperCharges paperCharges_nonnegative δ hδ
  refine ⟨s, hs, δ, R₀, K, hs1, hδ, hR₀, hK, ?_⟩
  intro R hR t ht r
  let G : r.OrthogonalGap :=
    { value := δ
      positive := hδ
      bound := fun u hu => hg R hR t ht r u hu }
  have hf := hbound (paperGeometry R t) r G (le_refl δ)
  refine ⟨G, rfl, hf, ?_⟩
  have hsq := mul_self_le_mul_self (norm_nonneg _) hf
  nlinarith only [hsq]

end Research.HFDetunedResponse
