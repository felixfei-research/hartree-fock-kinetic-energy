import Research.HFIntrinsicCoefficient

/-!
# Analytic regularity of the intrinsic continuous Coulomb coefficient

Local minimum values agree because they minimize the same original state
classes. One-sided Taylor uniqueness then glues their coefficients. The
intrinsic positive-coupling quadratic limit is therefore locally analytic
in the actual positive kinetic parameter.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFIntrinsicRegularity

open Research.HFIntrinsicCoefficient Research.HFTaylorUniqueness
  Research.HFEnergyDerivatives Research.HFJointRegularity Filter Set
open scoped Topology

variable {N : Type*} [Fintype N]

theorem right_small {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < d := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with t ht htd
  exact ⟨ht, htd⟩

theorem pair_norm_lt {t lam d : ℝ} (ht : |t| < d) (hl : 0 ≤ lam) (hl' : lam < d) :
    ‖(t, lam)‖ < d := by
  simpa only [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hl] using max_lt ht hl'

private theorem slices_agree {V : ℝ → ℝ → ℝ} {E F : Parameter → ℝ} {s t d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (ht : |t| < d)
    (hE : ∀ p : Parameter, ‖p‖ < d → 0 ≤ p.2 → E p = V (s + p.1) p.2)
    (hF : ∀ p : Parameter, ‖p‖ < e → 0 ≤ p.2 → F p = V (s + t + p.1) p.2) :
    slice E t =ᶠ[𝓝[>] (0 : ℝ)] slice F 0 := by
  filter_upwards [right_small (lt_min hd he)] with lam hlam
  have hEp := hE (t, lam) (pair_norm_lt ht hlam.1.le
    (lt_of_lt_of_le hlam.2 (min_le_left _ _))) hlam.1.le
  have hFp := hF (0, lam) (pair_norm_lt (by simpa using he) hlam.1.le
    (lt_of_lt_of_le hlam.2 (min_le_right _ _))) hlam.1.le
  exact hEp.trans (by simpa only [add_zero] using hFp.symm)

variable {Z : N → ℝ} {A : N → Research.HFVirtualSpace.Position} {s : ℝ}

theorem common_coefficients_at (P : MinimumPair Z A s)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) {t : ℝ}
    (hst : 0 < s + t) (ht : |t| < P.radius)
    (hE : ContDiffAt ℝ ⊤ P.exactEnergy (t, 0))
    (hH : ContDiffAt ℝ ⊤ P.hfEnergy (t, 0)) :
    coefficientZero P.exactEnergy t = coefficientZero P.hfEnergy t ∧
      coefficientOne P.exactEnergy t = coefficientOne P.hfEnergy t := by
  obtain ⟨Q⟩ := exists_minimumPair (s + t) hst Z hZ A hpos
  have hEeq := coefficients_eq_of_right_values hE Q.exact_analytic
    (slices_agree P.radius_pos Q.radius_pos ht P.exact_value Q.exact_value)
  have hHeq := coefficients_eq_of_right_values hH Q.hf_analytic
    (slices_agree P.radius_pos Q.radius_pos ht P.hf_value Q.hf_value)
  exact ⟨hEeq.1.trans (Q.common_zero.trans hHeq.1.symm),
    hEeq.2.1.trans (Q.common_one.trans hHeq.2.1.symm)⟩

theorem quadratic_limit_at (P : MinimumPair Z A s) {t : ℝ}
    (ht : |t| < P.radius)
    (hE : ContDiffAt ℝ ⊤ P.exactEnergy (t, 0))
    (hH : ContDiffAt ℝ ⊤ P.hfEnergy (t, 0))
    (h₀ : coefficientZero P.exactEnergy t = coefficientZero P.hfEnergy t)
    (h₁ : coefficientOne P.exactEnergy t = coefficientOne P.hfEnergy t) :
    Tendsto (fun lam => (exactValue Z A (s + t) lam - hfValue Z A (s + t) lam) / lam ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficientTwo P.exactEnergy t - coefficientTwo P.hfEnergy t)) := by
  obtain ⟨Re, hRe, he⟩ := slice_cubic_expansion hE
  obtain ⟨Rh, hRh, hh⟩ := slice_cubic_expansion hH
  have he' : exactValue Z A (s + t) =ᶠ[𝓝[>] (0 : ℝ)]
      cubic (coefficientZero P.exactEnergy t) (coefficientOne P.exactEnergy t)
        (coefficientTwo P.exactEnergy t) Re := by
    filter_upwards [right_small P.radius_pos] with lam hlam
    exact (P.exact_value (t, lam) (pair_norm_lt ht hlam.1.le hlam.2) hlam.1.le).symm.trans (he lam)
  have hh' : hfValue Z A (s + t) =ᶠ[𝓝[>] (0 : ℝ)]
      cubic (coefficientZero P.exactEnergy t) (coefficientOne P.exactEnergy t)
        (coefficientTwo P.hfEnergy t) Rh := by
    filter_upwards [right_small P.radius_pos] with lam hlam
    have hh'' := (P.hf_value (t, lam) (pair_norm_lt ht hlam.1.le hlam.2) hlam.1.le).symm.trans (hh lam)
    simpa only [h₀, h₁] using hh''
  exact quadratic_difference_tendsto hRe.continuousAt hRh.continuousAt he' hh'

theorem coefficient_eq_at (P : MinimumPair Z A s) {t : ℝ}
    (ht : |t| < P.radius)
    (hE : ContDiffAt ℝ ⊤ P.exactEnergy (t, 0))
    (hH : ContDiffAt ℝ ⊤ P.hfEnergy (t, 0))
    (h₀ : coefficientZero P.exactEnergy t = coefficientZero P.hfEnergy t)
    (h₁ : coefficientOne P.exactEnergy t = coefficientOne P.hfEnergy t) :
    correlationCoefficient Z A (s + t) = coefficientTwo P.exactEnergy t - coefficientTwo P.hfEnergy t :=
  (quadratic_limit_at P ht hE hH h₀ h₁).limUnder_eq

/-- The actual limit exists, so the intrinsic coefficient is not merely a
totalized limit expression. -/
theorem correlationCoefficient_is_limit (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    Tendsto (fun lam => (exactValue Z A s lam - hfValue Z A s lam) / lam ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (correlationCoefficient Z A s)) := by
  obtain ⟨P⟩ := exists_minimumPair s hs Z hZ A hpos
  have hlim := quadratic_limit_at P (t := 0) (by simpa using P.radius_pos)
    P.exact_analytic P.hf_analytic P.common_zero P.common_one
  have hC := coefficient_eq_at P (t := 0) (by simpa using P.radius_pos)
    P.exact_analytic P.hf_analytic P.common_zero P.common_one
  simp only [add_zero] at hlim hC
  rw [hC]
  exact hlim

theorem eventually_coefficients (P : MinimumPair Z A s) (hs : 0 < s)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      coefficientZero P.exactEnergy t = coefficientZero P.hfEnergy t ∧
      coefficientOne P.exactEnergy t = coefficientOne P.hfEnergy t ∧
      correlationCoefficient Z A (s + t) = coefficientTwo P.exactEnergy t - coefficientTwo P.hfEnergy t := by
  have hmap : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0 : Parameter)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have hE : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ⊤ P.exactEnergy (t, 0) :=
    hmap.eventually (P.exact_analytic.eventually (by simp))
  have hH : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ⊤ P.hfEnergy (t, 0) :=
    hmap.eventually (P.hf_analytic.eventually (by simp))
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < P.radius :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using P.radius_pos)
  have hst : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s + t :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using hs)
  filter_upwards [hE, hH, ht, hst] with t hEt hHt htt hstt
  obtain ⟨h₀, h₁⟩ := common_coefficients_at P hZ hpos hstt htt hEt hHt
  exact ⟨h₀, h₁, coefficient_eq_at P htt hEt hHt h₀ h₁⟩

/-- Local analyticity of the canonical coefficient on the full positive
kinetic-parameter half-line, with arbitrary actual nuclear geometry. -/
theorem correlationCoefficient_analytic (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Research.HFVirtualSpace.Position) (hpos : ∃ j, 0 < Z j) :
    ContDiffAt ℝ ⊤ (correlationCoefficient Z A) s := by
  obtain ⟨P⟩ := exists_minimumPair s hs Z hZ A hpos
  have hg : ContDiffAt ℝ ⊤ (fun t => coefficientTwo P.exactEnergy t - coefficientTwo P.hfEnergy t) 0 :=
    (coefficients_analytic P.exact_analytic).2.2.sub (coefficients_analytic P.hf_analytic).2.2
  have he : (fun t => correlationCoefficient Z A (s + t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => coefficientTwo P.exactEnergy t - coefficientTwo P.hfEnergy t) :=
    (eventually_coefficients P hs hZ hpos).mono (fun _ h => h.2.2)
  have hc := hg.congr_of_eventuallyEq he
  have hc' : ContDiffAt ℝ ⊤ (fun t => correlationCoefficient Z A (s + t)) (s - s) := by
    simpa only [sub_self] using hc
  have hsub : ContDiffAt ℝ ⊤ (fun t : ℝ => t - s) s := contDiffAt_id.sub contDiffAt_const
  have hout := hc'.comp (f := fun t : ℝ => t - s) s hsub
  convert hout using 1
  funext t
  congr 1
  ring

theorem common_coefficient_derivatives (P : MinimumPair Z A s) (hs : 0 < s)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    deriv (coefficientZero P.exactEnergy) 0 = deriv (coefficientZero P.hfEnergy) 0 ∧
      deriv (coefficientOne P.exactEnergy) 0 = deriv (coefficientOne P.hfEnergy) 0 := by
  have he := eventually_coefficients P hs hZ hpos
  have h₀ : coefficientZero P.exactEnergy =ᶠ[𝓝 (0 : ℝ)] coefficientZero P.hfEnergy :=
    he.mono (fun _ h => h.1)
  have h₁ : coefficientOne P.exactEnergy =ᶠ[𝓝 (0 : ℝ)] coefficientOne P.hfEnergy :=
    he.mono (fun _ h => h.2.1)
  exact ⟨h₀.deriv_eq, h₁.deriv_eq⟩

theorem coefficient_derivative_eq (P : MinimumPair Z A s) (hs : 0 < s)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    deriv (correlationCoefficient Z A) s =
      deriv (coefficientTwo P.exactEnergy) 0 - deriv (coefficientTwo P.hfEnergy) 0 := by
  have hC := (correlationCoefficient_analytic s hs Z hZ A hpos).differentiableAt (by norm_num)
  have hshift : HasDerivAt (fun t => correlationCoefficient Z A (s + t))
      (deriv (correlationCoefficient Z A) s) 0 := by
    have hi : HasDerivAt (fun t : ℝ => s + t) 1 0 := by
      simpa only [zero_add] using
        (hasDerivAt_const (0 : ℝ) s).add (hasDerivAt_id (0 : ℝ))
    have ho : HasDerivAt (correlationCoefficient Z A) (deriv (correlationCoefficient Z A) s)
        ((fun t : ℝ => s + t) 0) := by simpa only [add_zero] using hC.hasDerivAt
    simpa only [mul_one] using ho.comp 0 hi
  have he : (fun t => correlationCoefficient Z A (s + t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => coefficientTwo P.exactEnergy t - coefficientTwo P.hfEnergy t) :=
    (eventually_coefficients P hs hZ hpos).mono (fun _ h => h.2.2)
  have hd := he.deriv_eq
  rw [hshift.deriv] at hd
  change deriv (correlationCoefficient Z A) s =
    deriv (coefficientTwo P.exactEnergy - coefficientTwo P.hfEnergy) 0 at hd
  rw [deriv_sub
    ((coefficients_analytic P.exact_analytic).2.2.differentiableAt (by norm_num))
    ((coefficients_analytic P.hf_analytic).2.2.differentiableAt (by norm_num))] at hd
  exact hd

end Research.HFIntrinsicRegularity
