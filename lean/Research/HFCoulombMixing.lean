import Research.HFCoulombSeparation
import Research.HFTranslation
import Research.HFCoulombSimplicity

/-!
# Actual Coulomb coupling of two separated real profiles

All integrals and translations act on the complete complex H¹ domain.  The
real profile identity cancels the mixed products at each spatial point.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoulombMixing

open MeasureTheory Filter
open Research.HFSobolev Research.HFCoulombInteraction Research.HFCoulombSeparation
open Research.HFCoulombSimplicity
open scoped Topology InnerProductSpace BigOperators

private theorem ae_pair {P : Position → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ p : Position × Position ∂(volume.prod volume), P p.1 ∧ P p.2 :=
  ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
    (ν := (volume : Measure Position))).ae h).and
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae h)

theorem interaction_translate (z a b : Position) (u v w t : Domain) :
    interaction z (HFTranslation.translate (Fin 3) a u) (HFTranslation.translate (Fin 3) a v)
      (HFTranslation.translate (Fin 3) b w) (HFTranslation.translate (Fin 3) b t) =
        interaction (z + a - b) u v w t := by
  have hu := ae_pair (HFTranslation.translate_physical_ae (Fin 3) a u)
  have hv := ae_pair (HFTranslation.translate_physical_ae (Fin 3) a v)
  have hw := ae_pair (HFTranslation.translate_physical_ae (Fin 3) b w)
  have ht := ae_pair (HFTranslation.translate_physical_ae (Fin 3) b t)
  calc
    _ = ∫ p : Position × Position, interactionIntegrand (z + a - b) u v w t ((a, b) + p)
        ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [hu, hv, hw, ht] with p hup hvp hwp htp
      have he : (a + p.1) - (b + p.2) - (z + a - b) = p.1 - p.2 - z := by abel
      simp only [interactionIntegrand, orbital, hup.1, hvp.1, hwp.2, htp.2,
        Prod.fst_add, Prod.snd_add, kernel, he]
    _ = _ := integral_add_left_eq_self _ (a, b) (μ := volume.prod volume)

theorem translate_isReal (a : Position) (u : Domain) (hu : IsReal u) :
    IsReal (HFTranslation.translate (Fin 3) a u) := by
  have h := (measurePreserving_add_left volume a).quasiMeasurePreserving.ae hu
  filter_upwards [HFTranslation.translate_physical_ae (Fin 3) a u, h] with x hx hr
  rw [hx]
  exact hr

private theorem conjugate_eq_of_im_zero (z : ℂ) (hz : z.im = 0) :
    Complex.conjCLE z = z := by
  apply Complex.ext
  · rfl
  · simp only [Complex.conjCLE_apply, Complex.conj_im, hz, neg_zero]

theorem real_profile_identity (a b : Domain) (ha : IsReal a) (hb : IsReal b) :
    interaction 0 (a + b) (a - b) (a + b) (a - b) =
      interaction 0 a a a a + interaction 0 b b b b -
        interaction 0 a a b b - interaction 0 b b a a := by
  have ha' := ae_pair ha
  have hb' := ae_pair hb
  have hp := ae_pair (show orbital (a + b) =ᵐ[volume] (fun x => orbital a x + orbital b x) from
    by simpa only [orbital, map_add, Pi.add_apply] using
      Lp.coeFn_add (physical (Fin 3) a) (physical (Fin 3) b))
  have hm := ae_pair (show orbital (a - b) =ᵐ[volume] (fun x => orbital a x - orbital b x) from
    by simpa only [orbital, map_sub, Pi.sub_apply] using
      Lp.coeFn_sub (physical (Fin 3) a) (physical (Fin 3) b))
  unfold interaction
  have hadd := integral_add (interaction_integrable 0 a a a a) (interaction_integrable 0 b b b b)
  have hsub := integral_sub
    ((interaction_integrable 0 a a a a).add (interaction_integrable 0 b b b b))
    (interaction_integrable 0 a a b b)
  have hsub' := integral_sub
    (((interaction_integrable 0 a a a a).add (interaction_integrable 0 b b b b)).sub
      (interaction_integrable 0 a a b b)) (interaction_integrable 0 b b a a)
  simp only [Pi.add_apply, Pi.sub_apply] at hsub hsub'
  rw [← hadd, ← hsub, ← hsub']
  apply integral_congr_ae
  filter_upwards [ha', hb', hp, hm] with p hap hbp hpp hmp
  simp only [interactionIntegrand, hpp.1, hpp.2, hmp.1, hmp.2,
    map_add, conjugate_eq_of_im_zero (orbital a p.1) hap.1,
    conjugate_eq_of_im_zero (orbital a p.2) hap.2,
    conjugate_eq_of_im_zero (orbital b p.1) hbp.1,
    conjugate_eq_of_im_zero (orbital b p.2) hbp.2, Complex.real_smul]
  ring

theorem diagonal_interaction_eq_cross (z : Position) (a b : Domain) :
    interaction z a a b b = (HFResonance.coulombCross
      (fun x => ‖orbital a x‖ ^ 2) (fun x => ‖orbital b x‖ ^ 2) z : ℂ) := by
  unfold interaction HFResonance.coulombCross
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun p => by
    have he : Complex.conjCLE (orbital a p.1) * orbital a p.1 *
        Complex.conjCLE (orbital b p.2) * orbital b p.2 =
          ((‖orbital a p.1‖ ^ 2 * ‖orbital b p.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conjCLE_apply, Complex.conjCLE_apply]
      calc
        _ = (starRingEnd ℂ (orbital a p.1) * orbital a p.1) *
            (starRingEnd ℂ (orbital b p.2) * orbital b p.2) := by ring
        _ = _ := by rw [Complex.conj_mul', Complex.conj_mul']; push_cast; rfl
    simp only [interactionIntegrand, he, kernel, Complex.real_smul]
    push_cast
    simp only [div_eq_mul_inv]
    ring

def coupling (u v : Domain) : ℝ := (interaction 0 u v u v).re

theorem self_coupling (u : Domain) : coupling u u = selfEnergy u := by
  rw [coupling, diagonal_interaction_eq_cross]
  rfl

theorem coupling_smul (c : ℝ) (u v : Domain) :
    coupling (c • u) (c • v) = c ^ 4 * coupling u v := by
  simp only [coupling, ← realInteractionCurried_apply, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

def halfAmplitude : ℝ := (Real.sqrt 2)⁻¹

theorem halfAmplitude_fourth : halfAmplitude ^ 4 = 1 / 4 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 2) ^ 4 = 4 := by nlinarith [sq_nonneg ((Real.sqrt 2) ^ 2 - 2)]
  rw [halfAmplitude, inv_pow, h4]
  norm_num

def mixedPlus (a b : Domain) : Domain := halfAmplitude • (a + b)
def mixedMinus (a b : Domain) : Domain := halfAmplitude • (a - b)

theorem mixed_coupling_identity (a b : Domain) (ha : IsReal a) (hb : IsReal b) :
    coupling (mixedPlus a b) (mixedMinus a b) =
      (selfEnergy a + selfEnergy b - (interaction 0 a a b b).re -
        (interaction 0 b b a a).re) / 4 := by
  rw [mixedPlus, mixedMinus, coupling_smul, halfAmplitude_fourth]
  have h := congrArg Complex.re (real_profile_identity a b ha hb)
  simp only [Complex.add_re, Complex.sub_re] at h
  change coupling (a + b) (a - b) = coupling a a + coupling b b -
    (interaction 0 a a b b).re - (interaction 0 b b a a).re at h
  rw [h, self_coupling, self_coupling]
  ring

theorem selfEnergy_translate (a : Position) (u : Domain) :
    selfEnergy (HFTranslation.translate (Fin 3) a u) = selfEnergy u := by
  rw [← self_coupling, ← self_coupling, coupling, interaction_translate]
  simp only [zero_add, sub_self]
  rfl

theorem translated_mixed_coupling_tendsto
    (u v : Domain) (hu : IsReal u) (hv : IsReal v)
    (a b : ℕ → Position) (hab : Tendsto (fun n => ‖a n - b n‖) atTop atTop) :
    Tendsto (fun n => coupling
      (mixedPlus (HFTranslation.translate (Fin 3) (a n) u) (HFTranslation.translate (Fin 3) (b n) v))
      (mixedMinus (HFTranslation.translate (Fin 3) (a n) u) (HFTranslation.translate (Fin 3) (b n) v)))
      atTop (𝓝 ((selfEnergy u + selfEnergy v) / 4)) := by
  have hba : Tendsto (fun n => ‖b n - a n‖) atTop atTop := by
    convert hab using 1
    funext n
    exact norm_sub_rev _ _
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp
    (interaction_tendsto_zero_of_separation u v hab)
  have h₂ := Complex.continuous_re.continuousAt.tendsto.comp
    (interaction_tendsto_zero_of_separation v u hba)
  have hc : Tendsto (fun _ : ℕ => selfEnergy u + selfEnergy v) atTop
      (𝓝 (selfEnergy u + selfEnergy v)) := tendsto_const_nhds
  have h := ((hc.sub h₁).sub h₂).div_const 4
  convert h using 1
  · funext n
    rw [mixed_coupling_identity _ _ (translate_isReal _ _ hu) (translate_isReal _ _ hv),
      selfEnergy_translate, selfEnergy_translate, interaction_translate, interaction_translate]
    simp only [zero_add, Function.comp_apply]
  · simp only [Complex.zero_re, sub_zero]

theorem mixed_limit_positive (u v : Domain) (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < (selfEnergy u + selfEnergy v) / 4 :=
  div_pos (add_pos (selfEnergy_pos u hu) (selfEnergy_pos v hv)) (by norm_num)

local instance : NormedAddCommGroup Domain := inferInstance
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Fin 4 → Domain) := inferInstance
local instance : NormedSpace ℝ (Fin 4 → Domain) := inferInstance

private theorem four_norm_bound {E : Type*} [NormedAddCommGroup E]
    (a b : E) (C : ℝ) (hC : 0 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖(![a, b, a, b] : Fin 4 → E)‖ ≤ C := by
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i <;> first | exact ha | exact hb

private theorem four_dist_bound {E : Type*} [NormedAddCommGroup E]
    (a b A B : E) :
    ‖(![a, b, a, b] : Fin 4 → E) - ![A, B, A, B]‖ ≤ ‖a - A‖ + ‖b - B‖ := by
  have he : (![a, b, a, b] : Fin 4 → E) - ![A, B, A, B] =
      ![a - A, b - B, a - A, b - B] := by ext i; fin_cases i <;> rfl
  rw [he]
  exact four_norm_bound _ _ _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg (b - B)))
    (le_add_of_nonneg_left (norm_nonneg (a - A)))

theorem coupling_tendsto_of_H1_approximation
    (u v U V : ℕ → Domain) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ n, ‖U n‖ ≤ C) (hV : ∀ n, ‖V n‖ ≤ C)
    (hu : Tendsto (fun n => ‖u n - U n‖) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖v n - V n‖) atTop (𝓝 0))
    (b : ℝ) (hb : Tendsto (fun n => coupling (U n) (V n)) atTop (𝓝 b)) :
    Tendsto (fun n => coupling (u n) (v n)) atTop (𝓝 b) := by
  let m (n : ℕ) : Fin 4 → Domain := ![u n, v n, u n, v n]
  let M (n : ℕ) : Fin 4 → Domain := ![U n, V n, U n, V n]
  let δ (n : ℕ) := ‖u n - U n‖ + ‖v n - V n‖
  have hd0 (n : ℕ) : 0 ≤ δ n := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : Tendsto δ atTop (𝓝 0) := by simpa only [zero_add] using hu.add hv
  have hM (n : ℕ) : ‖M n‖ ≤ C := four_norm_bound _ _ C hC (hU n) (hV n)
  have hdist (n : ℕ) : ‖m n - M n‖ ≤ δ n := four_dist_bound (u n) (v n) (U n) (V n)
  have hm (n : ℕ) : ‖m n‖ ≤ C + δ n := by
    calc
      _ = ‖M n + (m n - M n)‖ := by congr 1; abel
      _ ≤ ‖M n‖ + ‖m n - M n‖ := norm_add_le _ _
      _ ≤ C + δ n := add_le_add (hM n) (hdist n)
  have herr : Tendsto (fun n => ‖coupling (u n) (v n) - coupling (U n) (V n)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun n => norm_nonneg _)) ?_
      (by simpa only [mul_zero] using hd.const_mul (‖realInteractionContinuous 0‖ * 4 * (C + 1) ^ 3))
    filter_upwards [hd.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hmax : max ‖m n‖ ‖M n‖ ≤ C + 1 :=
      max_le ((hm n).trans (add_le_add_left hn.le C)) ((hM n).trans (le_add_of_nonneg_right zero_le_one))
    have hh := (realInteractionContinuous 0).norm_image_sub_le (m n) (M n)
    change ‖coupling (u n) (v n) - coupling (U n) (V n)‖ ≤ _ at hh
    simp only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat] at hh
    refine hh.trans ?_
    gcongr
    exact hdist n
  have he : Tendsto (fun n => coupling (u n) (v n) - coupling (U n) (V n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr
  simpa only [sub_add_cancel, zero_add] using he.add hb

theorem mixedPlus_norm_bound (a b : Position) (u v : Domain) :
    ‖mixedPlus (HFTranslation.translate (Fin 3) a u) (HFTranslation.translate (Fin 3) b v)‖ ≤
      ‖halfAmplitude‖ * (‖u‖ + ‖v‖) := by
  rw [mixedPlus, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [HFTranslation.translate_norm] using
    norm_add_le (HFTranslation.translate (Fin 3) a u) (HFTranslation.translate (Fin 3) b v)

theorem mixedMinus_norm_bound (a b : Position) (u v : Domain) :
    ‖mixedMinus (HFTranslation.translate (Fin 3) a u) (HFTranslation.translate (Fin 3) b v)‖ ≤
      ‖halfAmplitude‖ * (‖u‖ + ‖v‖) := by
  rw [mixedMinus, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [HFTranslation.translate_norm] using
    norm_sub_le (HFTranslation.translate (Fin 3) a u) (HFTranslation.translate (Fin 3) b v)

/-- Strong H¹ profile errors preserve the explicit nonzero Coulomb coupling
limit. The bound and translated-profile interaction limit are proved here
for the actual continuum Coulomb form. -/
theorem actual_profile_coupling_tendsto
    (u v : Domain) (hu : IsReal u) (hv : IsReal v)
    (a b : ℕ → Position) (hab : Tendsto (fun n => ‖a n - b n‖) atTop atTop)
    (φ ψ : ℕ → Domain)
    (hφ : Tendsto (fun n => ‖φ n -
      mixedPlus (HFTranslation.translate (Fin 3) (a n) u) (HFTranslation.translate (Fin 3) (b n) v)‖)
      atTop (𝓝 0))
    (hψ : Tendsto (fun n => ‖ψ n -
      mixedMinus (HFTranslation.translate (Fin 3) (a n) u) (HFTranslation.translate (Fin 3) (b n) v)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => coupling (φ n) (ψ n)) atTop (𝓝 ((selfEnergy u + selfEnergy v) / 4)) := by
  apply coupling_tendsto_of_H1_approximation φ ψ _ _
    (‖halfAmplitude‖ * (‖u‖ + ‖v‖)) (by positivity)
    (fun n => mixedPlus_norm_bound (a n) (b n) u v)
    (fun n => mixedMinus_norm_bound (a n) (b n) u v) hφ hψ
  exact translated_mixed_coupling_tendsto u v hu hv a b hab

end Research.HFCoulombMixing
