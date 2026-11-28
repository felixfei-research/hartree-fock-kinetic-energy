import Research.HFSecondOrderCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coulomb interaction of separated continuum densities

The integral below is the actual Lebesgue integral on two copies of Euclidean
three-space. The separation result applies to continuous compactly supported
densities of either sign. Integrability at all sufficiently large separations
is proved explicitly. This is the compact-support step of the manuscript's
interwell estimate; extending it to untruncated Coulomb eigenfunctions still
requires their form-domain approximation and the Coulomb four-linear bound.
-/

noncomputable section

namespace Research.HFResonance

open MeasureTheory Filter Set
open scoped Topology

abbrev Position := EuclideanSpace ℝ (Fin 3)

/-- Interaction after translating the second density by `z`. -/
def coulombCross (f g : Position → ℝ) (z : Position) : ℝ :=
  ∫ p : Position × Position, f p.1 * g p.2 / ‖p.1 - p.2 - z‖
    ∂(volume.prod volume)

private theorem separation_norm_lower (x y z : Position) :
    ‖z‖ - (‖x‖ + ‖y‖) ≤ ‖x - y - z‖ := by
  have h₁ := norm_sub_norm_le z (x - y)
  have h₂ := norm_sub_le x y
  rw [norm_sub_rev z (x - y)] at h₁
  linarith

/-- The integrand is integrable once the bounded supports are separated.
This prevents the convergence theorem from using the totalized value of an
undefined Bochner integral. -/
theorem integrable_coulombCross_of_separated
    {f g : Position → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {Rf Rg : ℝ}
    (hfs : ∀ x, f x ≠ 0 → ‖x‖ ≤ Rf)
    (hgs : ∀ y, g y ≠ 0 → ‖y‖ ≤ Rg)
    {z : Position} (hz : Rf + Rg + 1 ≤ ‖z‖) :
    Integrable (fun p : Position × Position =>
      f p.1 * g p.2 / ‖p.1 - p.2 - z‖) (volume.prod volume) := by
  have hprod : Integrable (fun p : Position × Position =>
      ‖f p.1‖ * ‖g p.2‖) (volume.prod volume) :=
    (hf.integrable_of_hasCompactSupport hfc).norm.mul_prod
      (hg.integrable_of_hasCompactSupport hgc).norm
  refine hprod.mono' ?_ ?_
  · exact ((hf.measurable.comp measurable_fst).mul
      (hg.measurable.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).sub measurable_const).norm)
        |>.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    by_cases hfx : f p.1 = 0
    · simp [hfx]
    by_cases hgy : g p.2 = 0
    · simp [hgy]
    have hd : 1 ≤ ‖p.1 - p.2 - z‖ := by
      have := separation_norm_lower p.1 p.2 z
      have := hfs p.1 hfx
      have := hgs p.2 hgy
      linarith
    rw [norm_div, norm_mul, norm_norm]
    exact div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hd

/-- The actual continuum interaction of two compactly supported densities
tends to zero when their relative displacement tends to infinity. -/
theorem coulombCross_tendsto_zero
    {f g : Position → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    {z : ℕ → Position} (hz : Tendsto (fun n => ‖z n‖) atTop atTop) :
    Tendsto (fun n => coulombCross f g (z n)) atTop (𝓝 0) := by
  obtain ⟨Rf, hRf⟩ := hfc.isBounded.exists_norm_le
  obtain ⟨Rg, hRg⟩ := hgc.isBounded.exists_norm_le
  have hfs : ∀ x, f x ≠ 0 → ‖x‖ ≤ Rf := by
    intro x hx
    exact hRf x (subset_closure hx)
  have hgs : ∀ y, g y ≠ 0 → ‖y‖ ≤ Rg := by
    intro y hy
    exact hRg y (subset_closure hy)
  have hprod : Integrable (fun p : Position × Position =>
      ‖f p.1‖ * ‖g p.2‖) (volume.prod volume) :=
    (hf.integrable_of_hasCompactSupport hfc).norm.mul_prod
      (hg.integrable_of_hasCompactSupport hgc).norm
  have hm : ∀ n, AEStronglyMeasurable (fun p : Position × Position =>
      f p.1 * g p.2 / ‖p.1 - p.2 - z n‖) (volume.prod volume) := by
    intro n
    exact ((hf.measurable.comp measurable_fst).mul
      (hg.measurable.comp measurable_snd)).div
      (((measurable_fst.sub measurable_snd).sub measurable_const).norm)
        |>.aestronglyMeasurable
  have hb : ∀ᶠ n in atTop, ∀ᵐ p : Position × Position ∂(volume.prod volume),
      ‖f p.1 * g p.2 / ‖p.1 - p.2 - z n‖‖ ≤ ‖f p.1‖ * ‖g p.2‖ := by
    filter_upwards [hz.eventually_ge_atTop (Rf + Rg + 1)] with n hn
    apply Filter.Eventually.of_forall
    intro p
    by_cases hfx : f p.1 = 0
    · simp [hfx]
    by_cases hgy : g p.2 = 0
    · simp [hgy]
    have hd : 1 ≤ ‖p.1 - p.2 - z n‖ := by
      have := separation_norm_lower p.1 p.2 (z n)
      have := hfs p.1 hfx
      have := hgs p.2 hgy
      linarith
    rw [norm_div, norm_mul, norm_norm]
    exact div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hd
  have hl : ∀ᵐ p : Position × Position ∂(volume.prod volume),
      Tendsto (fun n => f p.1 * g p.2 / ‖p.1 - p.2 - z n‖)
        atTop (𝓝 (0 : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro p
    have hden : Tendsto (fun n => ‖p.1 - p.2 - z n‖) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [hz.eventually_ge_atTop (b + ‖p.1‖ + ‖p.2‖)] with n hn
      have := separation_norm_lower p.1 p.2 (z n)
      linarith
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hden).const_mul (f p.1 * g p.2)
  simpa [coulombCross] using
    tendsto_integral_filter_of_dominated_convergence
      (fun p : Position × Position => ‖f p.1‖ * ‖g p.2‖)
      (Filter.Eventually.of_forall hm) hb hprod hl

section FormDomainApproximation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The four orbital factors are evaluated in the actual continuum kernel. -/
def coulombIntegrand (ev : V →L[ℝ] Lp ℝ 2 (volume : Measure Position)) (z : Position)
    (a b c d : V) (p : Position × Position) : ℝ :=
  ev a p.1 * ev b p.1 * ev c p.2 * ev d p.2 / ‖p.1 - p.2 - z‖

def coulombFour (ev : V →L[ℝ] Lp ℝ 2 (volume : Measure Position)) (z : Position)
    (a b c d : V) : ℝ :=
  ∫ p, coulombIntegrand ev z a b c d p ∂(volume.prod volume)

/-- The precise analytic input for extending the compact-support result.
It includes absolute Bochner integrability, not just a totalized integral
estimate. Establishing this property for the actual Sobolev form space is
an upstream obligation; the definition does not assert that construction. -/
def CoulombFormBound (ev : V →L[ℝ] Lp ℝ 2 (volume : Measure Position)) (K : ℝ) : Prop :=
  ∀ z a b c d,
    Integrable (coulombIntegrand ev z a b c d) (volume.prod volume) ∧
    ‖coulombFour ev z a b c d‖ ≤ K * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖

private theorem coulombFour_diagonal_sub
    {ev : V →L[ℝ] Lp ℝ 2 (volume : Measure Position)} {K : ℝ} (h : CoulombFormBound ev K)
    (z : Position) (a b A B : V) :
    coulombFour ev z a a b b - coulombFour ev z A A B B =
      coulombFour ev z (a - A) a b b +
      coulombFour ev z A (a - A) b b +
      coulombFour ev z A A (b - B) b +
      coulombFour ev z A A B (b - B) := by
  have hi₁ := (h z (a - A) a b b).1
  have hi₂ := (h z A (a - A) b b).1
  have hi₃ := (h z A A (b - B) b).1
  have hi₄ := (h z A A B (b - B)).1
  unfold coulombFour
  rw [← integral_sub (h z a a b b).1 (h z A A B B).1]
  have heva : (fun p : Position × Position => ev (a - A) p.1) =ᵐ[volume.prod volume]
      (fun p => ev a p.1 - ev A p.1) := by
    simpa only [map_sub, Function.comp_apply, Pi.sub_apply] using
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp (Lp.coeFn_sub (ev a) (ev A))
  have hevb : (fun p : Position × Position => ev (b - B) p.2) =ᵐ[volume.prod volume]
      (fun p => ev b p.2 - ev B p.2) := by
    simpa only [map_sub, Function.comp_apply, Pi.sub_apply] using
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
        (ν := (volume : Measure Position))).ae_eq_comp (Lp.coeFn_sub (ev b) (ev B))
  have heq : (fun p => coulombIntegrand ev z a a b b p -
      coulombIntegrand ev z A A B B p) =ᵐ[volume.prod volume]
      (fun p => coulombIntegrand ev z (a - A) a b b p +
      coulombIntegrand ev z A (a - A) b b p +
      coulombIntegrand ev z A A (b - B) b p +
      coulombIntegrand ev z A A B (b - B) p) := by
    filter_upwards [heva, hevb] with p hpa hpb
    simp only [coulombIntegrand]
    rw [hpa, hpb]
    ring
  have hadd₁ := integral_add hi₁ hi₂
  have hadd₂ := integral_add (hi₁.add hi₂) hi₃
  have hadd₃ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
  simp only [Pi.add_apply] at hadd₂ hadd₃
  rw [integral_congr_ae heq, hadd₃, hadd₂, hadd₁]

/-- An explicit tail estimate uniform in the displacement, derived by
telescoping the actual four-linear integrand. -/
theorem coulombFour_diagonal_difference_bound
    {ev : V →L[ℝ] Lp ℝ 2 (volume : Measure Position)} {K : ℝ} (h : CoulombFormBound ev K)
    (z : Position) (a b A B : V) :
    ‖coulombFour ev z a a b b - coulombFour ev z A A B B‖ ≤
      K * ‖a - A‖ * ‖a‖ * ‖b‖ * ‖b‖ +
      K * ‖A‖ * ‖a - A‖ * ‖b‖ * ‖b‖ +
      K * ‖A‖ * ‖A‖ * ‖b - B‖ * ‖b‖ +
      K * ‖A‖ * ‖A‖ * ‖B‖ * ‖b - B‖ := by
  rw [coulombFour_diagonal_sub h]
  calc
    _ ≤ ‖coulombFour ev z (a - A) a b b‖ +
        ‖coulombFour ev z A (a - A) b b‖ +
        ‖coulombFour ev z A A (b - B) b‖ +
        ‖coulombFour ev z A A B (b - B)‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add_right ((norm_add_le _ _).trans
          (add_le_add_right (norm_add_le _ _) _)) _)
    _ ≤ _ := add_le_add (add_le_add (add_le_add
      (h z (a - A) a b b).2 (h z A (a - A) b b).2)
      (h z A A (b - B) b).2) (h z A A B (b - B)).2

/-- Compact-support approximation and a uniform actual Coulomb form bound
imply disappearance of the full interwell interaction. The vanishing tail
error is proved from norm convergence, rather than supplied as a premise.
This theorem is conditional until `ev` and `CoulombFormBound` are constructed
for the intended Sobolev form space. -/
theorem coulombFour_tendsto_zero_of_form_approximation
    {ev : V →L[ℝ] Lp ℝ 2 (volume : Measure Position)} {K : ℝ} (h : CoulombFormBound ev K)
    {a b : V} {A B : ℕ → V}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    {fa fb : ℕ → Position → ℝ}
    (hAe : ∀ k, (ev (A k) : Position → ℝ) =ᵐ[volume] fa k)
    (hBe : ∀ k, (ev (B k) : Position → ℝ) =ᵐ[volume] fb k)
    (hAc : ∀ k, Continuous (fa k)) (hBc : ∀ k, Continuous (fb k))
    (hAs : ∀ k, HasCompactSupport (fa k))
    (hBs : ∀ k, HasCompactSupport (fb k))
    {z : ℕ → Position} (hz : Tendsto (fun n => ‖z n‖) atTop atTop) :
    Tendsto (fun n => coulombFour ev (z n) a a b b) atTop (𝓝 0) := by
  let err := fun k =>
      K * ‖a - A k‖ * ‖a‖ * ‖b‖ * ‖b‖ +
      K * ‖A k‖ * ‖a - A k‖ * ‖b‖ * ‖b‖ +
      K * ‖A k‖ * ‖A k‖ * ‖b - B k‖ * ‖b‖ +
      K * ‖A k‖ * ‖A k‖ * ‖B k‖ * ‖b - B k‖
  have hda : Tendsto (fun k => ‖a - A k‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [norm_sub_rev] using (hA.sub_const a).norm
  have hdb : Tendsto (fun k => ‖b - B k‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [norm_sub_rev] using (hB.sub_const b).norm
  have he₁ : Tendsto (fun k => K * ‖a - A k‖ * ‖a‖ * ‖b‖ * ‖b‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using ((hda.const_mul K).mul_const ‖a‖ |>.mul_const ‖b‖ |>.mul_const ‖b‖)
  have he₂ : Tendsto (fun k => K * ‖A k‖ * ‖a - A k‖ * ‖b‖ * ‖b‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using (((hA.norm.const_mul K).mul hda).mul_const ‖b‖ |>.mul_const ‖b‖)
  have he₃ : Tendsto (fun k => K * ‖A k‖ * ‖A k‖ * ‖b - B k‖ * ‖b‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using (((hA.norm.const_mul K).mul hA.norm).mul hdb |>.mul_const ‖b‖)
  have he₄ : Tendsto (fun k => K * ‖A k‖ * ‖A k‖ * ‖B k‖ * ‖b - B k‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using ((((hA.norm.const_mul K).mul hA.norm).mul hB.norm).mul hdb)
  have he : Tendsto err atTop (𝓝 (0 : ℝ)) := by
    simpa [err] using ((he₁.add he₂).add he₃).add he₄
  have ht : ∀ k, Tendsto (fun n => coulombFour ev (z n) (A k) (A k) (B k) (B k))
      atTop (𝓝 (0 : ℝ)) := by
    intro k
    have hh := coulombCross_tendsto_zero ((hAc k).mul (hAc k))
      ((hBc k).mul (hBc k)) (hAs k |>.mul_right) (hBs k |>.mul_right) hz
    have hpoint : ∀ n, coulombFour ev (z n) (A k) (A k) (B k) (B k) =
        coulombCross (fun x => fa k x * fa k x) (fun y => fb k y * fb k y) (z n) := by
      intro n
      apply integral_congr_ae
      have hpa := (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure Position)) (ν := (volume : Measure Position))).ae_eq_comp (hAe k)
      have hpb := (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure Position)) (ν := (volume : Measure Position))).ae_eq_comp (hBe k)
      filter_upwards [hpa, hpb] with p hpa hpb
      simp only [coulombIntegrand, Function.comp_apply] at hpa hpb ⊢
      rw [hpa, hpb]
      ring
    exact hh.congr (fun n => (hpoint n).symm)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := (he.eventually (Iio_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (ht k) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have htail := coulombFour_diagonal_difference_bound h (z n) a b (A k) (B k)
  have hsmall := hN n hn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hsmall ⊢
  have htriangle := norm_sub_le
    (coulombFour ev (z n) a a b b - coulombFour ev (z n) (A k) (A k) (B k) (B k))
    (-coulombFour ev (z n) (A k) (A k) (B k) (B k))
  simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htriangle
  change err k < ε / 2 at hk
  change _ ≤ err k at htail
  linarith

end FormDomainApproximation

section VaryingVirtualSpaces

open RealInnerProductSpace InnerProductSpace
open Research.HFSecondOrderCore

variable {Vhi Vlo Hhi Hlo : ℕ → Type*}
  [∀ n, NormedAddCommGroup (Vhi n)] [∀ n, InnerProductSpace ℝ (Vhi n)]
  [∀ n, CompleteSpace (Vhi n)]
  [∀ n, NormedAddCommGroup (Vlo n)] [∀ n, InnerProductSpace ℝ (Vlo n)]
  [∀ n, CompleteSpace (Vlo n)]
  [∀ n, NormedAddCommGroup (Hhi n)] [∀ n, InnerProductSpace ℝ (Hhi n)]
  [∀ n, NormedAddCommGroup (Hlo n)] [∀ n, InnerProductSpace ℝ (Hlo n)]

/-- Endpoint descent on genuinely varying virtual form spaces. Neither the
two endpoints nor different members of the nuclear sequence are required to
share a Hilbert space, an identified projection, or a uniform coordinate map.
The high-endpoint trial vector need not be an eigenvector. The actual Coulomb
instances and the displayed limiting properties must still be constructed. -/
theorem eventually_coefficient_decrease_varying_domains
    (Bhi : ∀ n, Vhi n →L[ℝ] Vhi n →L[ℝ] ℝ)
    (Blo : ∀ n, Vlo n →L[ℝ] Vlo n →L[ℝ] ℝ)
    (hhi : ∀ n, IsCoercive (Bhi n)) (hlo : ∀ n, IsCoercive (Blo n))
    (hsym : ∀ n x y, Bhi n x y = Bhi n y x)
    (Jhi : ∀ n, Vhi n →L[ℝ] Hhi n) (Jlo : ∀ n, Vlo n →L[ℝ] Hlo n)
    (vhi : ∀ n, Hhi n) (vlo : ∀ n, Hlo n) (u : ∀ n, Vhi n)
    (κ : ℕ → ℝ) {δ K b₀ : ℝ}
    (hκ : ∀ n, 0 < κ n) (hδ : 0 < δ) (hb₀ : b₀ ≠ 0)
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
  have hpositive : 0 < δ * b₀ ^ 2 := mul_pos hδ (sq_pos_of_ne_zero hb₀)
  filter_upwards [hlim.eventually (Ioi_mem_nhds hpositive)] with n hn
  have hupper := coefficient_le_single_mode (Bhi n) (hhi n) (hsym n)
    (Jhi n) (vhi n) (u n) (hκ n) (hmode n)
  have hlower := (coefficient_bounds_from_gap (Blo n) (hlo n)
    (Jlo n) (vlo n) hδ (hgap n)).1
  have hK : 0 ≤ K := (norm_nonneg _).trans (hforcing n)
  have hsquare : ‖vlo n‖ ^ 2 ≤ K ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hK).2 (hforcing n)
  have hproduct := mul_le_mul_of_nonneg_left hsquare (hκ n).le
  change 0 < δ * ⟪vhi n, Jhi n (u n)⟫_ℝ ^ 2 - κ n * K ^ 2 at hn
  have hratio : ‖vlo n‖ ^ 2 / δ < ⟪vhi n, Jhi n (u n)⟫_ℝ ^ 2 / κ n := by
    apply (div_lt_div_iff₀ hδ (hκ n)).2
    nlinarith
  linarith

end VaryingVirtualSpaces

end Research.HFResonance
