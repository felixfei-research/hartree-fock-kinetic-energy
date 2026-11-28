import Research.HFFormExtension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Modulus and the diamagnetic inequality on the actual distributional H¹ domain

All functions and limits below live in Lebesgue L² on Euclidean space.
-/

noncomputable section

namespace Research.HFDiamagnetic

open MeasureTheory Filter Set
open Research.HFSobolev
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

variable (ι : Type*) [Fintype ι]

theorem boundedAction_memLp (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (hbound : ∀ x, ‖A x‖ ≤ 1)
    (v : Physical ι) : MemLp (fun x => A x (v x)) 2 volume := by
  apply (Lp.memLp v).of_le
  · exact Continuous.comp_aestronglyMeasurable
      (continuous_fst.clm_apply continuous_snd) (hA.prodMk (Lp.memLp v).aestronglyMeasurable)
  · exact .of_forall (fun x => (A x).le_opNorm (v x) |>.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg (v x))))

def boundedAction (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (hbound : ∀ x, ‖A x‖ ≤ 1) :
    Physical ι →L[ℝ] Physical ι :=
  LinearMap.mkContinuous
    { toFun := fun v => (boundedAction_memLp ι A hA hbound v).toLp (fun x => A x (v x))
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(boundedAction_memLp ι A hA hbound (u + v)).coeFn_toLp,
          (boundedAction_memLp ι A hA hbound u).coeFn_toLp,
          (boundedAction_memLp ι A hA hbound v).coeFn_toLp,
          Lp.coeFn_add u v,
          Lp.coeFn_add ((boundedAction_memLp ι A hA hbound u).toLp _)
            ((boundedAction_memLp ι A hA hbound v).toLp _)] with x huv hu hv hsum hout
        simp only [huv, hu, hv, hsum, hout, Pi.add_apply, map_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [(boundedAction_memLp ι A hA hbound (c • v)).coeFn_toLp,
          (boundedAction_memLp ι A hA hbound v).coeFn_toLp,
          Lp.coeFn_smul c v,
          Lp.coeFn_smul c ((boundedAction_memLp ι A hA hbound v).toLp _)] with x hcv hv hin hout
        simp only [RingHom.id_apply, hcv, hv, hin, hout, Pi.smul_apply, map_smul] }
    1 (fun v => by
      simp only [one_mul]
      change ‖(boundedAction_memLp ι A hA hbound v).toLp (fun x => A x (v x))‖ ≤ ‖v‖
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(boundedAction_memLp ι A hA hbound v).coeFn_toLp] with x hx
      rw [hx]
      exact (A x).le_opNorm (v x) |>.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg (v x))))

theorem boundedAction_ae (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (hbound : ∀ x, ‖A x‖ ≤ 1) (v : Physical ι) :
    boundedAction ι A hA hbound v =ᵐ[volume] fun x => A x (v x) :=
  (boundedAction_memLp ι A hA hbound v).coeFn_toLp

theorem boundedAction_norm_le (A : Space ι → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A volume) (hbound : ∀ x, ‖A x‖ ≤ 1) (v : Physical ι) :
    ‖boundedAction ι A hA hbound v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [boundedAction_ae ι A hA hbound v] with x hx
  rw [hx]
  exact (A x).le_opNorm (v x) |>.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg (v x)))

theorem toLp_tendsto_of_dominated (f : ℕ → Space ι → ℂ) (g : Space ι → ℂ)
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (b : Space ι → ℝ) (hb : Integrable b volume)
    (hbound : ∀ n, ∀ᵐ x ∂volume, ‖f n x - g x‖ ^ 2 ≤ b x)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hi : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖f n x - g x‖ ^ 2) (f := fun _ => (0 : ℝ)) b
      (fun n => ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2) hb
      (fun n => (hbound n).mono (fun x hx => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx))
      (hae.mono (fun x hx => by simpa using (hx.sub_const (g x)).norm.pow 2))
    simpa only [integral_zero] using h
  have heq (n : ℕ) : ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 =
      ∫ x, ‖f n x - g x‖ ^ 2 := by
    rw [physical_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g),
      (hf n).coeFn_toLp, hg.coeFn_toLp] with x hs hf hg
    simp only [hs, hf, hg, Pi.sub_apply]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun n => ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq] using hi
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt

theorem boundedAction_tendsto (A : ℕ → Space ι → ℂ →L[ℝ] ℂ)
    (B : Space ι → ℂ →L[ℝ] ℂ)
    (hA : ∀ n, AEStronglyMeasurable (A n) volume) (hB : AEStronglyMeasurable B volume)
    (hAb : ∀ n x, ‖A n x‖ ≤ 1) (hBb : ∀ x, ‖B x‖ ≤ 1)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => A n x) atTop (𝓝 (B x))) (v : Physical ι) :
    Tendsto (fun n => boundedAction ι (A n) (hA n) (hAb n) v) atTop
      (𝓝 (boundedAction ι B hB hBb v)) := by
  apply toLp_tendsto_of_dominated ι
    (fun n x => A n x (v x)) (fun x => B x (v x))
    (fun n => boundedAction_memLp ι (A n) (hA n) (hAb n) v)
    (boundedAction_memLp ι B hB hBb v)
    (fun x => 4 * ‖v x‖ ^ 2)
    (((Lp.memLp v).integrable_norm_pow (by norm_num)).const_mul 4)
  · intro n
    exact .of_forall (fun x => by
      have ha : ‖A n x (v x)‖ ≤ ‖v x‖ := (A n x).le_opNorm _ |>.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hAb n x) (norm_nonneg (v x)))
      have hb : ‖B x (v x)‖ ≤ ‖v x‖ := (B x).le_opNorm _ |>.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hBb x) (norm_nonneg (v x)))
      have h := norm_sub_le (A n x (v x)) (B x (v x))
      nlinarith only [h, ha, hb, norm_nonneg (A n x (v x) - B x (v x)), norm_nonneg (v x)])
  · exact ht.mono (fun x hx => (ContinuousLinearMap.apply ℝ ℂ (v x)).continuous.tendsto _ |>.comp hx)

theorem boundedAction_tendsto_variable (A : ℕ → Space ι → ℂ →L[ℝ] ℂ)
    (B : Space ι → ℂ →L[ℝ] ℂ)
    (hA : ∀ n, AEStronglyMeasurable (A n) volume) (hB : AEStronglyMeasurable B volume)
    (hAb : ∀ n x, ‖A n x‖ ≤ 1) (hBb : ∀ x, ‖B x‖ ≤ 1)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => A n x) atTop (𝓝 (B x)))
    (vn : ℕ → Physical ι) (v : Physical ι) (hv : Tendsto vn atTop (𝓝 v)) :
    Tendsto (fun n => boundedAction ι (A n) (hA n) (hAb n) (vn n)) atTop
      (𝓝 (boundedAction ι B hB hBb v)) := by
  have he : Tendsto (fun n => boundedAction ι (A n) (hA n) (hAb n) (vn n - v))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => boundedAction_norm_le ι (A n) (hA n) (hAb n) (vn n - v))
    simpa only [sub_self, norm_zero] using (hv.sub_const v).norm
  have h := he.add (boundedAction_tendsto ι A B hA hB hAb hBb ht v)
  simpa only [map_sub, sub_add_cancel, zero_add] using h

def chainLipschitz (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) : LipschitzWith 1 F :=
  lipschitzWith_of_nnnorm_fderiv_le (hF.differentiable (by simp)) (fun z => hb z)

def chainAction (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (u : FormDomain ι) :
    Physical ι →L[ℝ] Physical ι :=
  boundedAction ι (fun x => fderiv ℝ F (physical ι u x))
    ((hF.continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.memLp (physical ι u)).1)
    (fun x => hb (physical ι u x))

def chainJet (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (u : FormDomain ι) : Jet ι :=
  WithLp.toLp 2 (fun k => k.elim
    ((chainLipschitz F hF hb).compLp hF0 (physical ι u))
    (fun i => chainAction ι F hF hb u (gradient ι i u)))

theorem chainJet_ofSmooth (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (w : Space ι → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    chainJet ι F hF hF0 hb (ofSmooth ι w hw hc) =
      (ofSmooth ι (F ∘ w) (hF.comp hw) (hc.comp_left hF0)).val := by
  apply PiLp.ext
  intro k
  cases k with
  | none =>
    change (chainLipschitz F hF hb).compLp hF0 (physical ι (ofSmooth ι w hw hc)) =
      physical ι (ofSmooth ι (F ∘ w) (hF.comp hw) (hc.comp_left hF0))
    apply Lp.ext
    filter_upwards [(chainLipschitz F hF hb).coeFn_compLp hF0 (physical ι (ofSmooth ι w hw hc)),
      ofSmooth_physical ι w hw hc,
      ofSmooth_physical ι (F ∘ w) (hF.comp hw) (hc.comp_left hF0)] with x hcomp hwx hFx
    simp only [hcomp, Function.comp_apply, hwx, hFx]
  | some i =>
    change chainAction ι F hF hb (ofSmooth ι w hw hc) (gradient ι i (ofSmooth ι w hw hc)) =
      gradient ι i (ofSmooth ι (F ∘ w) (hF.comp hw) (hc.comp_left hF0))
    apply Lp.ext
    filter_upwards [boundedAction_ae ι
      (fun x => fderiv ℝ F (physical ι (ofSmooth ι w hw hc) x))
      ((hF.continuous_fderiv (by simp)).comp_aestronglyMeasurable
        (Lp.memLp (physical ι (ofSmooth ι w hw hc))).1)
      (fun x => hb _) (gradient ι i (ofSmooth ι w hw hc)),
      ofSmooth_physical ι w hw hc, ofSmooth_gradient ι w hw hc i,
      ofSmooth_gradient ι (F ∘ w) (hF.comp hw) (hc.comp_left hF0) i] with x hcomp hwx hDx hFx
    change _ = _ at hcomp
    rw [show chainAction ι F hF hb (ofSmooth ι w hw hc) (gradient ι i (ofSmooth ι w hw hc)) x =
      fderiv ℝ F (physical ι (ofSmooth ι w hw hc) x) (gradient ι i (ofSmooth ι w hw hc) x)
      from hcomp, hwx, hDx, hFx]
    unfold classicalGradient
    rw [fderiv_comp x ((hF.differentiable (by simp)) _) ((hw.differentiable (by simp)) x)]
    rfl

/-- The bounded smooth chain rule is established by actual C∞ compact-support
approximation, almost-everywhere subsequences, and strong L² convergence of the
transformed gradients. -/
theorem chainJet_mem_weakGraph (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (u : FormDomain ι) :
    chainJet ι F hF hF0 hb u ∈ weakGraph ι := by
  obtain ⟨un, hcore, hu⟩ := mem_closure_iff_seq_limit.mp (Research.HFMollification.smoothCore_dense ι u)
  have hp : Tendsto (fun n => physical ι (un n)) atTop (𝓝 (physical ι u)) :=
    (physical ι).continuous.tendsto u |>.comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hmem (n : ℕ) : chainJet ι F hF hF0 hb (un (ns n)) ∈ weakGraph ι := by
    obtain ⟨w, hw, hc, he⟩ := hcore (ns n)
    rw [← he, chainJet_ofSmooth]
    exact (ofSmooth ι (F ∘ w) (hF.comp hw) (hc.comp_left hF0)).property
  have hgrad (i : ι) : Tendsto
      (fun n => chainAction ι F hF hb (un (ns n)) (gradient ι i (un (ns n)))) atTop
      (𝓝 (chainAction ι F hF hb u (gradient ι i u))) := by
    apply boundedAction_tendsto_variable ι
    · exact hae.mono (fun x hx => (hF.continuous_fderiv (by simp)).continuousAt.tendsto.comp hx)
    · exact (gradient ι i).continuous.tendsto u |>.comp (hu.comp hns.tendsto_atTop)
  have hj : Tendsto (fun n => chainJet ι F hF hF0 hb (un (ns n))) atTop
      (𝓝 (chainJet ι F hF hF0 hb u)) := by
    apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro k
    cases k with
    | none =>
      exact (chainLipschitz F hF hb).continuous_compLp hF0 |>.tendsto (physical ι u)
        |>.comp (hp.comp hns.tendsto_atTop)
    | some i => exact hgrad i
  exact (weakGraph_isClosed ι).mem_of_tendsto hj (.of_forall hmem)

def chainDomain (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (u : FormDomain ι) : FormDomain ι :=
  ⟨chainJet ι F hF hF0 hb u, chainJet_mem_weakGraph ι F hF hF0 hb u⟩

theorem chainDomain_physical (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (u : FormDomain ι) :
    physical ι (chainDomain ι F hF hF0 hb u) =ᵐ[volume] fun x => F (physical ι u x) :=
  (chainLipschitz F hF hb).coeFn_compLp hF0 (physical ι u)

theorem chainDomain_gradient (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0)
    (hb : ∀ z, ‖fderiv ℝ F z‖ ≤ 1) (u : FormDomain ι) (i : ι) :
    gradient ι i (chainDomain ι F hF hF0 hb u) =
      chainAction ι F hF hb u (gradient ι i u) := rfl

def regularize (ε : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (‖z‖ ^ 2 + ε ^ 2) - ε : ℝ)

def regularDerivative (ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ • (Complex.ofRealCLM.comp (innerSL ℝ z))

theorem regularize_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regularize ε) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sqrt ((contDiff_norm_sq ℝ).add contDiff_const)
  intro z
  exact (add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) (sq_pos_of_pos hε)).ne'

theorem regularize_zero {ε : ℝ} (hε : 0 < ε) : regularize ε 0 = 0 := by
  simp [regularize, Real.sqrt_sq hε.le]

theorem regularize_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    HasFDerivAt (regularize ε) (regularDerivative ε z) z := by
  have hp : 0 < ‖z‖ ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hs : Real.sqrt (‖z‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    (((hasFDerivAt_id z).norm_sq.add_const (ε ^ 2)).sqrt hp.ne' |>.sub_const ε)
  simp only [id_eq, ContinuousLinearMap.comp_id] at h
  convert h using 1
  ext v
  simp [regularDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply, Complex.real_smul, two_smul]
  field_simp
  ring

theorem regularDerivative_norm_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖regularDerivative ε z‖ ≤ 1 := by
  have hs : 0 < Real.sqrt (‖z‖ ^ 2 + ε ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hz : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 + ε ^ 2)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [regularDerivative, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  calc
    _ ≤ (Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ * (‖z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm z v) (inv_nonneg.mpr hs.le)
    _ = ((Real.sqrt (‖z‖ ^ 2 + ε ^ 2))⁻¹ * ‖z‖) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ((inv_mul_le_one₀ hs).mpr hz) (norm_nonneg v)

theorem regularize_fderiv_norm_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (regularize ε) z‖ ≤ 1 := by
  rw [(regularize_hasFDerivAt hε z).fderiv]
  exact regularDerivative_norm_le hε z

theorem regularize_norm_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖regularize ε z‖ ≤ ‖z‖ := by
  have h := (chainLipschitz (regularize ε) (regularize_contDiff hε)
    (regularize_fderiv_norm_le hε)).dist_le_mul z 0
  simpa only [regularize_zero hε, dist_zero_right, NNReal.coe_one, one_mul] using h

def regularDomain (ε : ℝ) (hε : 0 < ε) (u : FormDomain ι) : FormDomain ι :=
  chainDomain ι (regularize ε) (regularize_contDiff hε) (regularize_zero hε)
    (regularize_fderiv_norm_le hε) u

def regularParameter (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem regularParameter_pos (n : ℕ) : 0 < regularParameter n := by
  unfold regularParameter
  positivity

theorem regularParameter_tendsto_zero : Tendsto regularParameter atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem regularize_tendsto (z : ℂ) :
    Tendsto (fun n => regularize (regularParameter n) z) atTop (𝓝 (‖z‖ : ℂ)) := by
  have h := (((tendsto_const_nhds (x := ‖z‖ ^ 2)).add
    (regularParameter_tendsto_zero.pow 2)).sqrt.sub regularParameter_tendsto_zero)
  have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [regularize, zero_pow (by decide : 2 ≠ 0), add_zero,
    Real.sqrt_sq_eq_abs, abs_norm, sub_zero] using h'

def modulusDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ‖z‖⁻¹ • (Complex.ofRealCLM.comp (innerSL ℝ z))

theorem regularDerivative_tendsto (z : ℂ) :
    Tendsto (fun n => regularDerivative (regularParameter n) z) atTop (𝓝 (modulusDerivative z)) := by
  by_cases hz : z = 0
  · subst z
    simp only [regularDerivative, modulusDerivative, norm_zero, inv_zero,
      map_zero, ContinuousLinearMap.comp_zero, smul_zero]
    exact tendsto_const_nhds
  · have h := (((tendsto_const_nhds (x := ‖z‖ ^ 2)).add
      (regularParameter_tendsto_zero.pow 2)).sqrt)
    have hs : Tendsto (fun n => Real.sqrt (‖z‖ ^ 2 + regularParameter n ^ 2)) atTop (𝓝 ‖z‖) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm] using h
    exact (hs.inv₀ (norm_ne_zero_iff.mpr hz)).smul_const _

theorem modulusDerivative_norm_le (z : ℂ) : ‖modulusDerivative z‖ ≤ 1 :=
  le_of_tendsto ((regularDerivative_tendsto z).norm)
    (.of_forall (fun n => regularDerivative_norm_le (regularParameter_pos n) z))

theorem modulusDerivative_aestronglyMeasurable (u : Physical ι) :
    AEStronglyMeasurable (fun x => modulusDerivative (u x)) volume := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => regularDerivative (regularParameter n) (u x))
  · intro n
    have h : (fun x => regularDerivative (regularParameter n) (u x)) =
        fun x => fderiv ℝ (regularize (regularParameter n)) (u x) := by
      funext x
      exact (regularize_hasFDerivAt (regularParameter_pos n) (u x)).fderiv.symm
    rw [h]
    exact ((regularize_contDiff (regularParameter_pos n)).continuous_fderiv (by simp)).comp_aestronglyMeasurable
      (Lp.memLp u).1
  · exact .of_forall (fun x => regularDerivative_tendsto (u x))

def modulusAction (u : FormDomain ι) : Physical ι →L[ℝ] Physical ι :=
  boundedAction ι (fun x => modulusDerivative (physical ι u x))
    (modulusDerivative_aestronglyMeasurable ι (physical ι u))
    (fun x => modulusDerivative_norm_le (physical ι u x))

def modulusLp (u : FormDomain ι) : Physical ι :=
  ((Lp.memLp (physical ι u)).norm.ofReal).toLp (fun x => (‖physical ι u x‖ : ℂ))

theorem modulusLp_ae (u : FormDomain ι) :
    modulusLp ι u =ᵐ[volume] fun x => (‖physical ι u x‖ : ℂ) :=
  ((Lp.memLp (physical ι u)).norm.ofReal).coeFn_toLp

theorem regularDomain_physical_tendsto (u : FormDomain ι) :
    Tendsto (fun n => physical ι (regularDomain ι (regularParameter n) (regularParameter_pos n) u))
      atTop (𝓝 (modulusLp ι u)) := by
  have hf (n : ℕ) : MemLp (fun x => regularize (regularParameter n) (physical ι u x)) 2 volume :=
    (Lp.memLp (physical ι u)).of_le
      ((regularize_contDiff (regularParameter_pos n)).continuous.comp_aestronglyMeasurable
        (Lp.memLp (physical ι u)).1)
      (.of_forall (fun x => regularize_norm_le (regularParameter_pos n) (physical ι u x)))
  have ht := toLp_tendsto_of_dominated ι
    (fun n x => regularize (regularParameter n) (physical ι u x))
    (fun x => (‖physical ι u x‖ : ℂ)) hf ((Lp.memLp (physical ι u)).norm.ofReal)
    (fun x => 4 * ‖physical ι u x‖ ^ 2)
    (((Lp.memLp (physical ι u)).integrable_norm_pow (by norm_num)).const_mul 4)
    (fun n => .of_forall (fun x => by
      have hnorm : ‖(‖physical ι u x‖ : ℂ)‖ = ‖physical ι u x‖ := by
        simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have htri := norm_sub_le (regularize (regularParameter n) (physical ι u x)) (‖physical ι u x‖ : ℂ)
      have hb := regularize_norm_le (regularParameter_pos n) (physical ι u x)
      rw [hnorm] at htri
      nlinarith only [htri, hb, norm_nonneg (physical ι u x),
        norm_nonneg (regularize (regularParameter n) (physical ι u x) - (‖physical ι u x‖ : ℂ))]))
    (.of_forall (fun x => regularize_tendsto (physical ι u x)))
  have heq (n : ℕ) : (hf n).toLp _ =
      physical ι (regularDomain ι (regularParameter n) (regularParameter_pos n) u) := by
    apply Lp.ext
    exact (hf n).coeFn_toLp.trans
      (chainDomain_physical ι (regularize (regularParameter n))
        (regularize_contDiff (regularParameter_pos n)) (regularize_zero (regularParameter_pos n))
        (regularize_fderiv_norm_le (regularParameter_pos n)) u).symm
  exact ht.congr' (.of_forall heq)

theorem regularDomain_gradient_tendsto (u : FormDomain ι) (i : ι) :
    Tendsto (fun n => gradient ι i (regularDomain ι (regularParameter n) (regularParameter_pos n) u))
      atTop (𝓝 (modulusAction ι u (gradient ι i u))) := by
  apply boundedAction_tendsto ι
  · intro n
    exact ((regularize_contDiff (regularParameter_pos n)).continuous_fderiv (by simp)).comp_aestronglyMeasurable
      (Lp.memLp (physical ι u)).1
  · intro n x
    exact regularize_fderiv_norm_le (regularParameter_pos n) (physical ι u x)
  · exact .of_forall (fun x => by
    have heq : (fun n => fderiv ℝ (regularize (regularParameter n)) (physical ι u x)) =
        fun n => regularDerivative (regularParameter n) (physical ι u x) := by
      funext n
      exact (regularize_hasFDerivAt (regularParameter_pos n) (physical ι u x)).fderiv
    rw [heq]
    exact regularDerivative_tendsto (physical ι u x))

def modulusJet (u : FormDomain ι) : Jet ι :=
  WithLp.toLp 2 (fun k => k.elim (modulusLp ι u) (fun i => modulusAction ι u (gradient ι i u)))

theorem modulusJet_mem_weakGraph (u : FormDomain ι) : modulusJet ι u ∈ weakGraph ι := by
  have hj : Tendsto (fun n => (regularDomain ι (regularParameter n) (regularParameter_pos n) u).val)
      atTop (𝓝 (modulusJet ι u)) := by
    apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro k
    cases k with
    | none => exact regularDomain_physical_tendsto ι u
    | some i => exact regularDomain_gradient_tendsto ι u i
  exact (weakGraph_isClosed ι).mem_of_tendsto hj
    (.of_forall (fun n => (regularDomain ι (regularParameter n) (regularParameter_pos n) u).property))

/-- The modulus of an arbitrary complex distributional H¹ wave function,
constructed in the original complete graph domain. -/
def modulusDomain (u : FormDomain ι) : FormDomain ι :=
  ⟨modulusJet ι u, modulusJet_mem_weakGraph ι u⟩

theorem modulusDomain_physical (u : FormDomain ι) :
    physical ι (modulusDomain ι u) =ᵐ[volume] fun x => (‖physical ι u x‖ : ℂ) :=
  modulusLp_ae ι u

theorem modulusDomain_gradient (u : FormDomain ι) (i : ι) :
    gradient ι i (modulusDomain ι u) =ᵐ[volume]
      fun x => modulusDerivative (physical ι u x) (gradient ι i u x) :=
  boundedAction_ae ι (fun x => modulusDerivative (physical ι u x))
    (modulusDerivative_aestronglyMeasurable ι (physical ι u))
    (fun x => modulusDerivative_norm_le (physical ι u x)) (gradient ι i u)

theorem modulusDomain_gradient_norm_le (u : FormDomain ι) (i : ι) :
    ‖gradient ι i (modulusDomain ι u)‖ ≤ ‖gradient ι i u‖ :=
  boundedAction_norm_le ι (fun x => modulusDerivative (physical ι u x))
    (modulusDerivative_aestronglyMeasurable ι (physical ι u))
    (fun x => modulusDerivative_norm_le (physical ι u x)) (gradient ι i u)

/-- The actual kinetic energy cannot increase when a complex wave function
is replaced by its modulus. -/
theorem diamagnetic_inequality (u : FormDomain ι) :
    (∑ i, ‖gradient ι i (modulusDomain ι u)‖ ^ 2) ≤ ∑ i, ‖gradient ι i u‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (modulusDomain_gradient_norm_le ι u i) 2

theorem modulusDomain_physical_norm (u : FormDomain ι) :
    ‖physical ι (modulusDomain ι u)‖ = ‖physical ι u‖ := by
  have heq : ∀ᵐ x ∂volume, ‖physical ι (modulusDomain ι u) x‖ = ‖physical ι u x‖ :=
    (modulusDomain_physical ι u).mono (fun x hx => by
      rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (heq.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (heq.mono (fun _ h => h.ge)))

theorem modulusDomain_nonnegative (u : FormDomain ι) :
    ∀ᵐ x ∂volume, (physical ι (modulusDomain ι u) x).im = 0 ∧
      0 ≤ (physical ι (modulusDomain ι u) x).re := by
  filter_upwards [modulusDomain_physical ι u] with x hx
  rw [hx]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact norm_nonneg _

end Research.HFDiamagnetic
