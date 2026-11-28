import Research.HFCoulombInteraction
import Research.HFResonance
import Research.HFMollification
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Tactic.Linarith

/-!
# Unconditional intercluster Coulomb decay on the full H¹ domain

The compact-support separation theorem is extended here to arbitrary complex
H¹ orbitals by the actual proved density theorem and actual uniform Coulomb
four-linear bound. Neither approximation nor a Coulomb form bound is an input.
-/

noncomputable section

namespace Research.HFCoulombSeparation

open MeasureTheory Filter Research.HFSobolev Research.HFCoulombInteraction
open scoped Topology ENNReal BigOperators ContDiff

private theorem diagonal_integrand (z : Position) (a b : Domain)
    (p : Position × Position) :
    interactionIntegrand z a a b b p =
      ((‖orbital a p.1‖ ^ 2 * ‖orbital b p.2‖ ^ 2 / ‖p.1 - p.2 - z‖ : ℝ) : ℂ) := by
  have hprod : Complex.conjCLE (orbital a p.1) * orbital a p.1 *
      Complex.conjCLE (orbital b p.2) * orbital b p.2 =
        ((‖orbital a p.1‖ ^ 2 * ‖orbital b p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conjCLE_apply, Complex.conjCLE_apply]
    calc
      _ = (starRingEnd ℂ (orbital a p.1) * orbital a p.1) *
          (starRingEnd ℂ (orbital b p.2) * orbital b p.2) := by ring
      _ = _ := by rw [Complex.conj_mul', Complex.conj_mul']; push_cast; rfl
  simp only [interactionIntegrand, hprod, kernel, Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv]
  ring

private theorem diagonal_eq_cross (z : Position) (a b : Domain) :
    interaction z a a b b =
      (Research.HFResonance.coulombCross (fun x => ‖orbital a x‖ ^ 2)
        (fun x => ‖orbital b x‖ ^ 2) z : ℂ) := by
  unfold interaction Research.HFResonance.coulombCross
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall (diagonal_integrand z a b))

private theorem exists_smooth_sequence (u : Domain) :
    ∃ f : ℕ → Position → ℂ,
    ∃ hs : ∀ n, ContDiff ℝ ∞ (f n),
    ∃ hc : ∀ n, HasCompactSupport (f n),
      Tendsto (fun n => ofSmooth (Fin 3) (f n) (hs n) (hc n)) atTop (𝓝 u) := by
  choose f hs hc hclose using fun n : ℕ =>
    Research.HFMollification.exists_smooth_approximation (Fin 3) u
      (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  refine ⟨f, hs, hc, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hclose n).le) ht

/-- Every pair of full complex distributional H¹ densities decouples under
an unbounded relative translation. All finite-separation integrals are actual
absolutely integrable Coulomb integrals by `interaction_integrable`. -/
theorem interaction_tendsto_zero_of_separation (a b : Domain)
    {z : ℕ → Position} (hz : Tendsto (fun n => ‖z n‖) atTop atTop) :
    Tendsto (fun n => interaction (z n) a a b b) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := exists_uniform_interaction_bound
  obtain ⟨fa, hsa, hca, hA⟩ := exists_smooth_sequence a
  obtain ⟨fb, hsb, hcb, hB⟩ := exists_smooth_sequence b
  let A : ℕ → Domain := fun k => ofSmooth (Fin 3) (fa k) (hsa k) (hca k)
  let B : ℕ → Domain := fun k => ofSmooth (Fin 3) (fb k) (hsb k) (hcb k)
  let m : Fin 4 → Domain := ![a, a, b, b]
  let M : ℕ → Fin 4 → Domain := fun k => ![A k, A k, B k, B k]
  have hM : Tendsto M atTop (𝓝 m) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i <;> simpa [m, M, A, B] using (by first | exact hA | exact hB)
  let err : ℕ → ℝ := fun k =>
    K * 4 * max ‖m‖ ‖M k‖ ^ 3 * ‖m - M k‖
  have hd : Tendsto (fun k => ‖m - M k‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => m) atTop (𝓝 m)).sub hM).norm
  have he : Tendsto err atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => ‖m‖) atTop (𝓝 ‖m‖) := tendsto_const_nhds
    have hh := (((hc.max hM.norm).pow 3).const_mul (K * 4)).mul hd
    simpa only [mul_zero] using hh
  have hmap (z : Position) (m : Fin 4 → Domain) :
      ‖interactionMultilinear z m‖ ≤ K * ∏ i, ‖m i‖ := by
    change ‖interaction z (m 0) (m 1) (m 2) (m 3)‖ ≤ _
    simpa [Fin.prod_univ_succ, mul_assoc] using (hb z (m 0) (m 1) (m 2) (m 3)).2
  have herror (k n : ℕ) :
      ‖interaction (z n) a a b b - interaction (z n) (A k) (A k) (B k) (B k)‖ ≤ err k := by
    have hh := (interactionMultilinear (z n)).norm_image_sub_le_of_bound hK.le
      (hmap (z n)) m (M k)
    change ‖interaction (z n) a a b b - interaction (z n) (A k) (A k) (B k) (B k)‖ ≤ _ at hh
    simpa only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] using hh
  have hcompact (k : ℕ) :
      Tendsto (fun n => interaction (z n) (A k) (A k) (B k) (B k)) atTop (𝓝 0) := by
    have hcross := Research.HFResonance.coulombCross_tendsto_zero
      ((hsa k).continuous.norm.pow 2) ((hsb k).continuous.norm.pow 2)
      ((hca k).comp_left (g := fun w : ℂ => ‖w‖ ^ 2) (by simp))
      ((hcb k).comp_left (g := fun w : ℂ => ‖w‖ ^ 2) (by simp)) hz
    have hpoint (n : ℕ) : interaction (z n) (A k) (A k) (B k) (B k) =
        (Research.HFResonance.coulombCross (fun x => ‖fa k x‖ ^ 2)
          (fun x => ‖fb k x‖ ^ 2) (z n) : ℂ) := by
      rw [diagonal_eq_cross]
      apply congrArg Complex.ofReal
      apply integral_congr_ae
      have ha := (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure Position)) (ν := (volume : Measure Position))).ae_eq_comp
          (ofSmooth_physical (Fin 3) (fa k) (hsa k) (hca k))
      have hb := (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure Position)) (ν := (volume : Measure Position))).ae_eq_comp
          (ofSmooth_physical (Fin 3) (fb k) (hsb k) (hcb k))
      filter_upwards [ha, hb] with p ha hb
      change orbital (A k) p.1 = fa k p.1 at ha
      change orbital (B k) p.2 = fb k p.2 at hb
      rw [ha, hb]
    have hc : Tendsto (fun n =>
        (Research.HFResonance.coulombCross (fun x => ‖fa k x‖ ^ 2)
          (fun x => ‖fb k x‖ ^ 2) (z n) : ℂ)) atTop (𝓝 0) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hcross
    exact hc.congr (fun n => (hpoint n).symm)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := (he.eventually (Iio_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hcompact k) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall := hN n hn
  simp only [dist_eq_norm, sub_zero] at hsmall ⊢
  have htriangle := norm_add_le
    (interaction (z n) a a b b - interaction (z n) (A k) (A k) (B k) (B k))
    (interaction (z n) (A k) (A k) (B k) (B k))
  simp only [sub_add_cancel] at htriangle
  have htail := herror k n
  change err k < ε / 2 at hk
  linarith

/-- The actual density cross term is absolutely integrable at every
relative displacement, including overlapping densities. -/
theorem coulomb_density_integrable (z : Position) (a b : Domain) :
    Integrable (fun p : Position × Position =>
      ‖orbital a p.1‖ ^ 2 * ‖orbital b p.2‖ ^ 2 / ‖p.1 - p.2 - z‖)
        (volume.prod volume) := by
  have hi := (interaction_integrable z a a b b).re
  have hpoint : (fun p => (interactionIntegrand z a a b b p).re) =
      (fun p => ‖orbital a p.1‖ ^ 2 * ‖orbital b p.2‖ ^ 2 / ‖p.1 - p.2 - z‖) := by
    funext p
    rw [diagonal_integrand]
    rfl
  simpa only [RCLike.re_eq_complex_re, hpoint] using hi

/-- The actual real-density Coulomb cross integral is finite at every
separation and tends to zero for arbitrary H¹ orbitals under separation. -/
theorem coulomb_density_separation (a b : Domain)
    {z : ℕ → Position} (hz : Tendsto (fun n => ‖z n‖) atTop atTop) :
    (∀ n, Integrable (fun p : Position × Position =>
      ‖orbital a p.1‖ ^ 2 * ‖orbital b p.2‖ ^ 2 / ‖p.1 - p.2 - z n‖)
        (volume.prod volume)) ∧
    Tendsto (fun n => Research.HFResonance.coulombCross
      (fun x => ‖orbital a x‖ ^ 2) (fun x => ‖orbital b x‖ ^ 2) (z n)) atTop (𝓝 0) := by
  refine ⟨fun n => coulomb_density_integrable (z n) a b, ?_⟩
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (interaction_tendsto_zero_of_separation a b hz)
  simpa only [diagonal_eq_cross, Complex.ofReal_re, Complex.zero_re] using ht

private theorem domain_eq_zero_of_density_zero (u : Domain)
    (h : (fun x => ‖orbital u x‖ ^ 2) =ᵐ[volume] fun _ => (0 : ℝ)) : u = 0 := by
  apply physical_injective (Fin 3)
  rw [map_zero]
  apply Lp.ext
  have hu : orbital u =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [h] with x hx
    exact norm_eq_zero.mp (pow_eq_zero hx)
  exact hu.trans (Lp.coeFn_zero ℂ 2 volume).symm

/-- For every center, the actual Coulomb weighted mass of a nonzero full H¹
orbital is strictly positive. The singular point is a Lebesgue null set. -/
theorem nuclear_density_pos (center : Position) (u : Domain) (hu : u ≠ 0) :
    0 < ∫ x, ‖x - center‖⁻¹ * ‖orbital u x‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ :=
    Research.HFFormExtension.coulomb_infinitesimal_form_bound_H1 1 (by norm_num)
  have hi : Integrable (fun x => ‖x - center‖⁻¹ * ‖orbital u x‖ ^ 2) volume := by
    simpa only [Research.HFFormExtension.nuclearDensity, Research.HFCoulombForm.coulomb,
      orbital] using (hb center u).1
  have hn (x : Position) : 0 ≤ ‖x - center‖⁻¹ * ‖orbital u x‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
  by_contra hp
  have hz : (∫ x, ‖x - center‖⁻¹ * ‖orbital u x‖ ^ 2) = 0 :=
    le_antisymm (le_of_not_gt hp) (integral_nonneg hn)
  have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  have hne : ∀ᵐ x : Position ∂volume, x ≠ center := by simp [ae_iff]
  apply hu
  apply domain_eq_zero_of_density_zero
  filter_upwards [hae, hne] with x hx hxc
  have hk : ‖x - center‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))
  exact (mul_eq_zero.mp hx).resolve_left hk

/-- The genuine Coulomb self-energy of a spatial orbital. -/
def selfEnergy (u : Domain) : ℝ :=
  Research.HFResonance.coulombCross (fun x => ‖orbital u x‖ ^ 2)
    (fun x => ‖orbital u x‖ ^ 2) 0

/-- Strict positivity of the actual Coulomb self-energy for every nonzero
complex H¹ orbital. This supplies the strict sign of isolated-cluster self
energies without assuming a ground-state or spectral construction. -/
theorem selfEnergy_pos (u : Domain) (hu : u ≠ 0) : 0 < selfEnergy u := by
  let V : Position → ℝ := fun x => ∫ y, ‖y - x‖⁻¹ * ‖orbital u y‖ ^ 2
  have hV (x : Position) : 0 < V x := nuclear_density_pos x u hu
  have hi : Integrable (fun p : Position × Position =>
      ‖orbital u p.1‖ ^ 2 * ‖orbital u p.2‖ ^ 2 / ‖p.1 - p.2‖)
      (volume.prod volume) := by
    simpa only [sub_zero] using coulomb_density_integrable 0 u u
  have hsection (x : Position) :
      (∫ y, ‖orbital u x‖ ^ 2 * ‖orbital u y‖ ^ 2 / ‖x - y‖) =
        ‖orbital u x‖ ^ 2 * V x := by
    calc
      _ = ∫ y, ‖orbital u x‖ ^ 2 * (‖y - x‖⁻¹ * ‖orbital u y‖ ^ 2) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro y
        dsimp only
        rw [norm_sub_rev x y]
        ring
      _ = _ := integral_const_mul _ _
  have hout : Integrable (fun x => ‖orbital u x‖ ^ 2 * V x) volume :=
    hi.integral_prod_left.congr (Filter.Eventually.of_forall hsection)
  have hJ : selfEnergy u = ∫ x, ‖orbital u x‖ ^ 2 * V x := by
    simp only [selfEnergy, Research.HFResonance.coulombCross, sub_zero]
    rw [integral_prod _ hi]
    exact integral_congr_ae (Filter.Eventually.of_forall hsection)
  have hn (x : Position) : 0 ≤ ‖orbital u x‖ ^ 2 * V x :=
    mul_nonneg (sq_nonneg _) (hV x).le
  by_contra hp
  have hz : selfEnergy u = 0 :=
    le_antisymm (le_of_not_gt hp) (hJ.symm ▸ integral_nonneg hn)
  have hae := (integral_eq_zero_iff_of_nonneg hn hout).mp (hJ.symm.trans hz)
  apply hu
  apply domain_eq_zero_of_density_zero
  filter_upwards [hae] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (ne_of_gt (hV x))

end Research.HFCoulombSeparation
