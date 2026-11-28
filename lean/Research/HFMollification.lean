import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Research.HFSobolev
import Research.HFCutoff

/-!
# Strong L² mollification on the actual Euclidean domain

Translations act on Lebesgue L² equivalence classes. Their continuity yields
strong convergence of normalized smooth approximate identities in L².
-/

noncomputable section

namespace Research.HFMollification

open MeasureTheory MeasureTheory.Measure Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution ContDiff
open scoped InnerProductSpace

variable (ι : Type*) [Fintype ι]

abbrev Space := EuclideanSpace ℝ ι
abbrev Physical := Lp ℂ 2 (volume : Measure (Space ι))

def translate (u : Physical ι) (a : Space ι) : Physical ι :=
  Lp.compMeasurePreserving (fun x => a + x) (measurePreserving_add_left volume a) u

theorem translate_ae (u : Physical ι) (a : Space ι) :
    translate ι u a =ᵐ[volume] (fun x => u (a + x)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_left volume a)

theorem translate_zero (u : Physical ι) : translate ι u 0 = u := by
  apply Lp.ext
  simpa only [zero_add] using translate_ae ι u 0

theorem translate_continuous (u : Physical ι) : Continuous (translate ι u) := by
  let a : C(Space ι, C(Space ι, Space ι)) :=
    (ContinuousMap.mk (fun p : Space ι × Space ι => p.1 + p.2) continuous_add).curry
  exact continuous_const.compMeasurePreservingLp a.continuous
    (fun x => measurePreserving_add_left volume x) (by norm_num)

/-- A Bochner integral of actual translates in L². -/
def smoothLp (φ : ContDiffBump (0 : Space ι)) (u : Physical ι) : Physical ι :=
  (φ.normed volume ⋆[lsmul ℝ ℝ, volume] translate ι u) 0

theorem smoothLp_tendsto {κ : Type*} {l : Filter κ}
    {φ : κ → ContDiffBump (0 : Space ι)}
    (hφ : Tendsto (fun k => (φ k).rOut) l (𝓝 0)) (u : Physical ι) :
    Tendsto (fun k => smoothLp ι (φ k) u) l (𝓝 u) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Space ι))) hφ (translate_continuous ι u) 0
  simpa only [smoothLp, translate_zero] using h

theorem compact_memLp_integrable {u : Space ι → ℂ} (hu : MemLp u 2 volume)
    (hc : HasCompactSupport u) : Integrable u volume := by
  apply (integrableOn_iff_integrable_of_support_subset subset_closure).mp
  exact (hu.locallyIntegrable (by norm_num)).integrableOn_isCompact hc

/-- The actual pointwise convolution, with a smooth normalized real kernel. -/
def smoothRepresentative (φ : ContDiffBump (0 : Space ι)) (u : Space ι → ℂ) : Space ι → ℂ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

theorem smoothRepresentative_contDiff (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} (hu : MemLp u 2 volume) :
    ContDiff ℝ ∞ (smoothRepresentative ι φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed (hu.locallyIntegrable (by norm_num))

theorem smoothRepresentative_hasCompactSupport (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} (hc : HasCompactSupport u) :
    HasCompactSupport (smoothRepresentative ι φ u) :=
  φ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc

theorem smoothRepresentative_memLp (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} (hu : MemLp u 2 volume) (hc : HasCompactSupport u) :
    MemLp (smoothRepresentative ι φ u) 2 volume :=
  (smoothRepresentative_contDiff ι φ hu).continuous.memLp_of_hasCompactSupport
    (smoothRepresentative_hasCompactSupport ι φ hc)

/-- Fubini for the true pointwise convolution and compact test pairing. -/
theorem integral_test_smoothRepresentative (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} (hu : Integrable u volume) {ψ : Space ι → ℝ}
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, ψ x • smoothRepresentative ι φ u x) =
      ∫ t, φ.normed volume t • ∫ x, ψ x • u (x - t) := by
  have hc : Integrable
      (fun p : Space ι × Space ι => φ.normed volume p.2 • u (p.1 - p.2))
      (volume.prod volume) := φ.integrable_normed.convolution_integrand (lsmul ℝ ℝ) hu
  have hp : AEStronglyMeasurable
      (fun p : Space ι × Space ι => (ψ p.1 : ℂ)) (volume.prod volume) :=
    (Complex.continuous_ofReal.comp (hψ.comp continuous_fst)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hcψ
  have hb : ∃ C, ∀ p : Space ι × Space ι, ‖(ψ p.1 : ℂ)‖ ≤ C := by
    exact ⟨C, fun p => by simpa only [Complex.norm_real] using hC p.1⟩
  have hi : Integrable (Function.uncurry
      (fun x t : Space ι => ψ x • (φ.normed volume t • u (x - t))))
      (volume.prod volume) := by
    simpa only [Function.uncurry_apply_pair, RCLike.real_smul_eq_coe_mul] using hc.bdd_mul hp hb
  unfold smoothRepresentative
  simp only [convolution_def, lsmul_apply]
  simp_rw [← integral_smul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact .of_forall fun t => integral_congr_ae (.of_forall fun x => smul_comm _ _ _)

theorem integral_test_smoothLp (φ : ContDiffBump (0 : Space ι))
    (u : Physical ι) {ψ : Space ι → ℝ}
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, ψ x • smoothLp ι φ u x) =
      ∫ t, φ.normed volume t • ∫ x, ψ x • u (x - t) := by
  let z := Research.HFSobolev.realTestLp ι ψ hψ hcψ
  have hli : LocallyIntegrable (fun t => translate ι u (-t)) volume :=
    ((translate_continuous ι u).comp continuous_neg).locallyIntegrable
  have hi : Integrable (fun t => φ.normed volume t • translate ι u (-t)) volume :=
    hli.integrable_smul_left_of_hasCompactSupport
      φ.continuous_normed φ.hasCompactSupport_normed
  calc
    _ = ⟪z, smoothLp ι φ u⟫_ℂ := (Research.HFSobolev.realTestLp_inner ι ψ hψ hcψ _).symm
    _ = ∫ t, φ.normed volume t • ⟪z, translate ι u (-t)⟫_ℂ := by
      simp only [smoothLp, convolution_def, lsmul_apply, _root_.zero_sub]
      change (innerSL ℂ z) (∫ t, φ.normed volume t • translate ι u (-t)) = _
      rw [← (innerSL ℂ z).integral_comp_comm hi]
      simp only [innerSL_apply, inner_smul_right_eq_smul]
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      dsimp only
      apply congrArg (fun w : ℂ => φ.normed volume t • w)
      dsimp only [z]
      rw [Research.HFSobolev.realTestLp_inner]
      apply integral_congr_ae
      filter_upwards [translate_ae ι u (-t)] with x hx
      simp only [hx, sub_eq_add_neg, add_comm]

/-- Identification of the abstract L² integral with the genuine smooth function. -/
theorem smoothLp_representative (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} (hu : MemLp u 2 volume) (hc : HasCompactSupport u) :
    smoothLp ι φ (hu.toLp u) =ᵐ[volume] smoothRepresentative ι φ u := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((smoothRepresentative_memLp ι φ hu hc).locallyIntegrable (by norm_num))
  intro ψ hψ hcψ
  rw [integral_test_smoothLp ι φ _ hψ.continuous hcψ,
    integral_test_smoothRepresentative ι φ (compact_memLp_integrable ι hu hc)
      hψ.continuous hcψ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  apply congrArg (fun w : ℂ => φ.normed volume t • w)
  apply integral_congr_ae
  have hmp := (measurePreserving_add_right (volume : Measure (Space ι)) (-t)).quasiMeasurePreserving
  have he := hmp.ae_eq_comp hu.coeFn_toLp
  filter_upwards [he] with x hx
  simpa only [Function.comp_apply, sub_eq_add_neg] using congrArg (fun z : ℂ => ψ x • z) hx

theorem integral_weak_shift {u : Space ι → ℂ} {Du : ι → Space ι → ℂ}
    (hw : Research.HFSobolev.HasWeakGradient ι u Du) {ψ : Space ι → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (i : ι) (t : Space ι) :
    (∫ x, Research.HFSobolev.testDerivative ι ψ i x • u (x - t)) =
      -∫ x, ψ x • Du i (x - t) := by
  let ψt : Space ι → ℝ := fun y => ψ (y + t)
  have ht : ContDiff ℝ ∞ ψt := hψ.comp (contDiff_id.add contDiff_const)
  have hct : HasCompactSupport ψt := hcψ.comp_homeomorph (Homeomorph.addRight t)
  have hweak := hw ψt ht hct i
  have hl : (∫ y, Research.HFSobolev.testDerivative ι ψt i y • u y) =
      ∫ x, Research.HFSobolev.testDerivative ι ψ i x • u (x - t) := by
    simpa only [ψt, Research.HFSobolev.testDerivative, fderiv_comp_add_right,
      add_sub_cancel_right] using integral_add_right_eq_self
        (fun x : Space ι => Research.HFSobolev.testDerivative ι ψ i x • u (x - t)) t
  have hr : (∫ y, ψt y • Du i y) = ∫ x, ψ x • Du i (x - t) := by
    simpa only [ψt, add_sub_cancel_right] using
      integral_add_right_eq_self (fun x : Space ι => ψ x • Du i (x - t)) t
  rwa [hl, hr] at hweak

/-- Mollification commutes with genuine distributional weak derivatives. -/
theorem smoothRepresentative_hasWeakGradient (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} {Du : ι → Space ι → ℂ}
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hc : HasCompactSupport u) (hcD : ∀ i, HasCompactSupport (Du i))
    (hw : Research.HFSobolev.HasWeakGradient ι u Du) :
    Research.HFSobolev.HasWeakGradient ι (smoothRepresentative ι φ u)
      (fun i => smoothRepresentative ι φ (Du i)) := by
  intro ψ hψ hcψ i
  rw [integral_test_smoothRepresentative ι φ (compact_memLp_integrable ι hu hc)
    (Research.HFSobolev.partial_continuous ι ⟨ψ, hψ, hcψ⟩ i)
    (Research.HFSobolev.partial_hasCompactSupport ι ⟨ψ, hψ, hcψ⟩ i)]
  simp_rw [integral_weak_shift ι hw hψ hcψ i, smul_neg, integral_neg]
  rw [integral_test_smoothRepresentative ι φ
    (compact_memLp_integrable ι (hDu i) (hcD i)) hψ.continuous hcψ]

theorem smoothRepresentative_toLp (φ : ContDiffBump (0 : Space ι))
    {u : Space ι → ℂ} (hu : MemLp u 2 volume) (hc : HasCompactSupport u) :
    (smoothRepresentative_memLp ι φ hu hc).toLp (smoothRepresentative ι φ u) =
      smoothLp ι φ (hu.toLp u) := by
  apply Lp.ext
  exact (smoothRepresentative_memLp ι φ hu hc).coeFn_toLp.trans
    (smoothLp_representative ι φ hu hc).symm

/-- The mollified function and its actual weak gradient in the complete H¹ domain. -/
def smoothFormDomain (φ : ContDiffBump (0 : Space ι))
    (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hc : HasCompactSupport u) (hcD : ∀ i, HasCompactSupport (Du i))
    (hw : Research.HFSobolev.HasWeakGradient ι u Du) : Research.HFSobolev.FormDomain ι :=
  Research.HFSobolev.ofWeakGradient ι (smoothRepresentative ι φ u)
    (fun i => smoothRepresentative ι φ (Du i))
    (smoothRepresentative_memLp ι φ hu hc)
    (fun i => smoothRepresentative_memLp ι φ (hDu i) (hcD i))
    (smoothRepresentative_hasWeakGradient ι φ hu hDu hc hcD hw)

/-- Strong H¹ convergence, with an actual C∞ compact representative at each stage. -/
theorem smoothFormDomain_tendsto {κ : Type*} {l : Filter κ}
    {φ : κ → ContDiffBump (0 : Space ι)}
    (hφ : Tendsto (fun k => (φ k).rOut) l (𝓝 0))
    (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hc : HasCompactSupport u) (hcD : ∀ i, HasCompactSupport (Du i))
    (hw : Research.HFSobolev.HasWeakGradient ι u Du) :
    Tendsto (fun k => smoothFormDomain ι (φ k) u Du hu hDu hc hcD hw) l
      (𝓝 (Research.HFSobolev.ofWeakGradient ι u Du hu hDu hw)) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun k => Research.HFSobolev.jetOf ι _ _ _ _) l
    (𝓝 (Research.HFSobolev.jetOf ι u Du hu hDu))
  unfold Research.HFSobolev.jetOf
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro j
  cases j with
  | none =>
    simp only [Option.elim_none]
    exact (smoothLp_tendsto ι hφ (hu.toLp u)).congr'
      (.of_forall fun k => (smoothRepresentative_toLp ι (φ k) hu hc).symm)
  | some i =>
    simp only [Option.elim_some]
    exact (smoothLp_tendsto ι hφ ((hDu i).toLp (Du i))).congr'
      (.of_forall fun k => (smoothRepresentative_toLp ι (φ k) (hDu i) (hcD i)).symm)

def shrinkingBump (n : ℕ) : ContDiffBump (0 : Space ι) where
  rIn := ((n : ℝ) + 1)⁻¹
  rOut := 2 * ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

omit [Fintype ι] in
theorem shrinkingBump_radius_tendsto :
    Tendsto (fun n => (shrinkingBump ι n).rOut) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [shrinkingBump, mul_zero] using h.const_mul 2

theorem smoothFormDomain_eq_ofSmooth (φ : ContDiffBump (0 : Space ι))
    (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hc : HasCompactSupport u) (hcD : ∀ i, HasCompactSupport (Du i))
    (hw : Research.HFSobolev.HasWeakGradient ι u Du) :
    smoothFormDomain ι φ u Du hu hDu hc hcD hw =
      Research.HFSobolev.ofSmooth ι (smoothRepresentative ι φ u)
        (smoothRepresentative_contDiff ι φ hu)
        (smoothRepresentative_hasCompactSupport ι φ hc) := by
  apply Research.HFSobolev.physical_injective
  rfl

/-- Compactly supported weak H¹ data have actual smooth compact approximants. -/
theorem compact_smooth_approximation
    (u : Space ι → ℂ) (Du : ι → Space ι → ℂ)
    (hu : MemLp u 2 volume) (hDu : ∀ i, MemLp (Du i) 2 volume)
    (hc : HasCompactSupport u) (hcD : ∀ i, HasCompactSupport (Du i))
    (hw : Research.HFSobolev.HasWeakGradient ι u Du) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Space ι → ℂ, ∃ hv : ContDiff ℝ ∞ v, ∃ hcv : HasCompactSupport v,
      ‖Research.HFSobolev.ofSmooth ι v hv hcv -
        Research.HFSobolev.ofWeakGradient ι u Du hu hDu hw‖ < ε := by
  have ht := smoothFormDomain_tendsto ι (shrinkingBump_radius_tendsto ι)
    u Du hu hDu hc hcD hw
  obtain ⟨n, hn⟩ := (ht.eventually (Metric.ball_mem_nhds _ hε)).exists
  refine ⟨smoothRepresentative ι (shrinkingBump ι n) u,
    smoothRepresentative_contDiff ι _ hu, smoothRepresentative_hasCompactSupport ι _ hc, ?_⟩
  rw [← smoothFormDomain_eq_ofSmooth ι _ u Du hu hDu hc hcD hw]
  exact hn

/-- Every member of the full distributional H¹ domain has actual C∞ compact
approximants in the H¹ norm. This includes the cutoff step at infinity. -/
theorem exists_smooth_approximation (u : Research.HFSobolev.FormDomain ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Space ι → ℂ, ∃ hv : ContDiff ℝ ∞ v, ∃ hcv : HasCompactSupport v,
      ‖Research.HFSobolev.ofSmooth ι v hv hcv - u‖ < ε := by
  obtain ⟨v, Dv, hv, hDv, hw, hc, hcD, hclose⟩ :=
    Research.HFCutoff.compact_weak_approximation ι u (half_pos hε)
  obtain ⟨w, hws, hwc, hsm⟩ :=
    compact_smooth_approximation ι v Dv hv hDv hc hcD hw (half_pos hε)
  refine ⟨w, hws, hwc, ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (Research.HFSobolev.ofSmooth ι w hws hwc)
    (Research.HFSobolev.ofWeakGradient ι v Dv hv hDv hw) u
  linarith

def SmoothCore : Set (Research.HFSobolev.FormDomain ι) :=
  {u | ∃ v : Space ι → ℂ, ∃ hv : ContDiff ℝ ∞ v, ∃ hc : HasCompactSupport v,
    Research.HFSobolev.ofSmooth ι v hv hc = u}

theorem smoothCore_dense : Dense (SmoothCore ι) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v, hv, hc, hclose⟩ := exists_smooth_approximation ι u hε
  refine ⟨Research.HFSobolev.ofSmooth ι v hv hc, ⟨v, hv, hc, rfl⟩, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hclose

end Research.HFMollification
