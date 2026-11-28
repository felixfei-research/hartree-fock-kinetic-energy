import Research.HFEnergyDerivatives

/-!
# Intrinsic Taylor coefficients from one-sided physical energies

Physical repulsion is nonnegative. Equality of actual minimum values on
the positive coupling side uniquely determines every coefficient used here.
The proofs use genuine limits, including for the quadratic difference.
-/

noncomputable section
set_option maxHeartbeats 800000

namespace Research.HFTaylorUniqueness

open Research.HFJointRegularity Research.HFEnergyDerivatives Filter Set
open scoped Topology

def cubic (a b c : ℝ) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  a + t * b + t ^ 2 * c + t ^ 3 * R t

theorem cubic_continuousAt (a b c : ℝ) {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    ContinuousAt (cubic a b c R) 0 := by
  exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
    ((continuousAt_id.pow 2).mul continuousAt_const)).add ((continuousAt_id.pow 3).mul hR)

theorem cubic_tendsto (a b c : ℝ) {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    Tendsto (cubic a b c R) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  simpa only [cubic, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), add_zero] using
    (cubic_continuousAt a b c hR).tendsto.mono_left nhdsWithin_le_nhds

/-- No extension to negative physical coupling is required for uniqueness
of the Taylor coefficients. -/
theorem cubic_coefficients_unique {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {R S : ℝ → ℝ}
    (hR : ContinuousAt R 0) (hS : ContinuousAt S 0)
    (he : cubic a₀ a₁ a₂ R =ᶠ[𝓝[>] (0 : ℝ)] cubic b₀ b₁ b₂ S) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have h₀ : a₀ = b₀ := tendsto_nhds_unique_of_eventuallyEq
    (cubic_tendsto a₀ a₁ a₂ hR) (cubic_tendsto b₀ b₁ b₂ hS) he
  have he₁ : (fun t => a₁ + t * a₂ + t ^ 2 * R t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => b₁ + t * b₂ + t ^ 2 * S t) := by
    filter_upwards [he, self_mem_nhdsWithin] with t ht htpos
    have ht0 : t ≠ 0 := ne_of_gt htpos
    apply (mul_left_cancel₀ ht0)
    unfold cubic at ht
    rw [h₀] at ht
    linear_combination ht
  have hlim₁ (a b : ℝ) (T : ℝ → ℝ) (hT : ContinuousAt T 0) :
      Tendsto (fun t => a + t * b + t ^ 2 * T t) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hh : ContinuousAt (fun t => a + t * b + t ^ 2 * T t) 0 :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        ((continuousAt_id.pow 2).mul hT)
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
      hh.tendsto.mono_left nhdsWithin_le_nhds
  have h₁ : a₁ = b₁ := tendsto_nhds_unique_of_eventuallyEq
    (hlim₁ a₁ a₂ R hR) (hlim₁ b₁ b₂ S hS) he₁
  have he₂ : (fun t => a₂ + t * R t) =ᶠ[𝓝[>] (0 : ℝ)] (fun t => b₂ + t * S t) := by
    filter_upwards [he₁, self_mem_nhdsWithin] with t ht htpos
    have ht0 : t ≠ 0 := ne_of_gt htpos
    apply (mul_left_cancel₀ ht0)
    rw [h₁] at ht
    linear_combination ht
  have hlim₂ (a : ℝ) (T : ℝ → ℝ) (hT : ContinuousAt T 0) :
      Tendsto (fun t => a + t * T t) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have hh : ContinuousAt (fun t => a + t * T t) 0 :=
      continuousAt_const.add (continuousAt_id.mul hT)
    simpa only [zero_mul, add_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨h₀, h₁, tendsto_nhds_unique_of_eventuallyEq (hlim₂ a₂ R hR) (hlim₂ b₂ S hS) he₂⟩

theorem quadratic_difference_tendsto {f g R S : ℝ → ℝ} {a b c d : ℝ}
    (hR : ContinuousAt R 0) (hS : ContinuousAt S 0)
    (hf : f =ᶠ[𝓝[>] (0 : ℝ)] cubic a b c R)
    (hg : g =ᶠ[𝓝[>] (0 : ℝ)] cubic a b d S) :
    Tendsto (fun t => (f t - g t) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (c - d)) := by
  have hh : ContinuousAt (fun t => c - d + t * (R t - S t)) 0 :=
    continuousAt_const.add (continuousAt_id.mul (hR.sub hS))
  have ht : Tendsto (fun t => c - d + t * (R t - S t))
      (𝓝[>] (0 : ℝ)) (𝓝 (c - d)) := by
    simpa only [zero_mul, add_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [hf, hg, self_mem_nhdsWithin] with t hf hg htpos
  have ht0 : t ≠ 0 := ne_of_gt htpos
  rw [hf, hg]
  unfold cubic
  field_simp
  ring

def slice (f : Parameter → ℝ) (s : ℝ) (lam : ℝ) : ℝ := f (s, lam)

theorem slice_hasDerivAt {f : Parameter → ℝ} {s lam : ℝ}
    (hf : DifferentiableAt ℝ f (s, lam)) :
    HasDerivAt (slice f s) (directional f couplingDirection (s, lam)) lam := by
  exact hf.hasFDerivAt.comp_hasDerivAt lam
    ((hasDerivAt_const lam s).prodMk (hasDerivAt_id lam))

theorem slice_cubic_expansion {f : Parameter → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ ⊤ f (s, 0)) :
    ∃ R : ℝ → ℝ, ContDiffAt ℝ ⊤ R 0 ∧ ∀ lam : ℝ,
      slice f s lam = cubic (coefficientZero f s) (coefficientOne f s)
        (coefficientTwo f s) R lam := by
  have hmap : ContDiff ℝ ⊤ (fun t : ℝ => (s, t)) := contDiff_const.prodMk contDiff_id
  have hfa : ContDiffAt ℝ ⊤ (slice f s) 0 := hf.comp 0 hmap.contDiffAt
  have h₀ : slice f s 0 = coefficientZero f s := by
    simp only [slice, coefficientZero, axis, kineticDirection, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero]
  have h₁ : deriv (slice f s) 0 = coefficientOne f s := by
    simpa only [coefficientOne, axis, kineticDirection, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero] using (slice_hasDerivAt (hf.differentiableAt (by norm_num))).deriv
  have hevent : deriv (slice f s) =ᶠ[𝓝 (0 : ℝ)]
      fun t => directional f couplingDirection (s, t) := by
    filter_upwards [hmap.continuous.continuousAt.tendsto.eventually
      (hf.eventually (by simp))] with t ht
    exact (slice_hasDerivAt (ht.differentiableAt (by norm_num))).deriv
  have h₂ : deriv (deriv (slice f s)) 0 = 2 * coefficientTwo f s := by
    rw [hevent.deriv_eq]
    have hd := (slice_hasDerivAt
      ((directional_analytic hf couplingDirection).differentiableAt (by norm_num))).deriv
    change deriv (slice (directional f couplingDirection) s) 0 = _
    rw [hd]
    simp only [coefficientTwo, axis, kineticDirection, Prod.smul_mk, smul_eq_mul,
      mul_one, mul_zero]
    ring
  obtain ⟨R, hR, hfactor⟩ := Research.HFNonlinear.analytic_cubic_factorization hfa.analyticAt
  refine ⟨R, hR.contDiffAt, ?_⟩
  intro lam
  rw [hfactor, h₀, h₁, h₂]
  unfold cubic
  ring

/-- The minimum of an actual nonempty variational class fixes its `sInf`
without any separate lower-boundedness hypothesis. -/
theorem infimum_eq_of_minimum {α : Type*} (F : α → ℝ) (a : α) (h : ∀ b, F a ≤ F b) :
    sInf (Set.range F) = F a := by
  exact (show IsLeast (Set.range F) (F a) from
    ⟨⟨a, rfl⟩, by rintro y ⟨b, rfl⟩; exact h b⟩).csInf_eq

theorem coefficients_eq_of_right_values {E F : Parameter → ℝ} {s t : ℝ}
    (hE : ContDiffAt ℝ ⊤ E (s, 0)) (hF : ContDiffAt ℝ ⊤ F (t, 0))
    (he : slice E s =ᶠ[𝓝[>] (0 : ℝ)] slice F t) :
    coefficientZero E s = coefficientZero F t ∧
      coefficientOne E s = coefficientOne F t ∧
      coefficientTwo E s = coefficientTwo F t := by
  obtain ⟨R, hR, hfactor⟩ := slice_cubic_expansion hE
  obtain ⟨S, hS, hfactor'⟩ := slice_cubic_expansion hF
  apply cubic_coefficients_unique hR.continuousAt hS.continuousAt
  filter_upwards [he] with lam hlam
  exact (hfactor lam).symm.trans (hlam.trans (hfactor' lam))

/-- Stationarity of the free reference fixes the first coupling coefficient
of any jointly analytic optimizing branch through that reference. -/
theorem coefficientOne_optimized_energy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F T W : X → ℝ) (b : Parameter → X) (E : Parameter → ℝ) (e : ℝ)
    (hF : DifferentiableAt ℝ F 0) (hFzero : fderiv ℝ F 0 = 0)
    (hW : DifferentiableAt ℝ W 0) (hb : ContDiffAt ℝ ⊤ b 0) (hb0 : b 0 = 0)
    (hE : ContDiffAt ℝ ⊤ E 0)
    (he : ∀ p, E p = e + HFJointRegularity.energy F T W p (b p)) :
    coefficientOne E 0 = W 0 := by
  let b₁ : ℝ → X := fun t => b (0, t)
  have hb₁ : HasDerivAt b₁ (fderiv ℝ b 0 couplingDirection) 0 :=
    (hb.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have hb₁0 : b₁ 0 = 0 := hb0
  have hF' : DifferentiableAt ℝ F (b₁ 0) := hb₁0.symm ▸ hF
  have hW' : DifferentiableAt ℝ W (b₁ 0) := hb₁0.symm ▸ hW
  have hdF := hF'.hasFDerivAt.comp_hasDerivAt 0 hb₁
  have hdW := hW'.hasFDerivAt.comp_hasDerivAt 0 hb₁
  rw [hb₁0, hFzero, ContinuousLinearMap.zero_apply] at hdF
  have hprod := (hasDerivAt_id (0 : ℝ)).mul hdW
  simp only [Function.comp_apply, id_eq, hb₁0, one_mul, zero_mul, add_zero] at hprod
  have htotal := (hasDerivAt_const (0 : ℝ) e).add (hdF.add hprod)
  have htotal' : HasDerivAt (slice E 0) (W 0) 0 := by
    convert htotal using 1
    · funext t
      simp only [slice, he, HFJointRegularity.energy, b₁, zero_mul, add_zero,
        Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    · simp only [zero_add]
  have hcoeff : deriv (slice E 0) 0 = coefficientOne E 0 := by
    simpa only [coefficientOne, axis, zero_smul] using
      (slice_hasDerivAt (hE.differentiableAt (by norm_num))).deriv
  exact hcoeff.symm.trans htotal'.deriv

end Research.HFTaylorUniqueness
