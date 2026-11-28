import Research.HFSobolev
import Research.HFCoulombForm
import Research.HFMollification
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Extension of actual Coulomb bounds to distributional H¹
-/

noncomputable section

namespace Research.HFFormExtension

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators ContDiff

/-- Fatou's lemma keeps both integrability and the limiting numerical bound. -/
theorem integral_bound_of_ae_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hfn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hg : AEStronglyMeasurable g μ) (hgn : 0 ≤ᵐ[μ] g)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb : ∀ n, (∫ x, f n x ∂μ) ≤ b n)
    (hbt : Tendsto b atTop (𝓝 B)) (hB : 0 ≤ B) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ B := by
  have hpoint : (fun x => liminf (fun n => ENNReal.ofReal (f n x)) atTop) =ᵐ[μ]
      (fun x => ENNReal.ofReal (g x)) := by
    filter_upwards [hlim] with x hx
    exact ((ENNReal.continuous_ofReal.tendsto (g x)).comp hx).liminf_eq
  have he : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ :=
        lintegral_congr_ae hpoint.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
        exact Filter.liminf_le_liminf (.of_forall fun n => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hfn n)]
          exact ENNReal.ofReal_le_ofReal (hb n))
      _ = _ := ((ENNReal.continuous_ofReal.tendsto B).comp hbt).liminf_eq
  have hgi : Integrable g μ :=
    ⟨hg, (hasFiniteIntegral_iff_ofReal hgn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rwa [ofReal_integral_eq_lintegral_ofReal hgi hgn]

/-- The real derivative operator norm is bounded by its coordinate Hilbert norm. -/
theorem derivative_norm_sq_le_coordinate_sum {ι : Type*} [Fintype ι]
    (L : Research.HFSobolev.Space ι →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ ∑ i, ‖L (Research.HFSobolev.coordinate ι i)‖ ^ 2 := by
  classical
  let S : ℝ := ∑ i, ‖L (Research.HFSobolev.coordinate ι i)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hrepr (x : Research.HFSobolev.Space ι) :
      (∑ i, x i • Research.HFSobolev.coordinate ι i) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      Research.HFSobolev.coordinate] using (EuclideanSpace.basisFun ι ℝ).sum_repr x
  have hbound (x : Research.HFSobolev.Space ι) : ‖L x‖ ≤ Real.sqrt S * ‖x‖ := by
    have hs : ‖L x‖ ≤ ∑ i, ‖x i‖ * ‖L (Research.HFSobolev.coordinate ι i)‖ := by
      calc
        _ = ‖∑ i, x i • L (Research.HFSobolev.coordinate ι i)‖ := by
          conv_lhs => rw [← hrepr x]
          simp only [map_sum, map_smul]
        _ ≤ ∑ i, ‖x i • L (Research.HFSobolev.coordinate ι i)‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖x i‖) (fun i => ‖L (Research.HFSobolev.coordinate ι i)‖)
    have hx : (∑ i, ‖x i‖ ^ 2) = ‖x‖ ^ 2 :=
      (PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ) x).symm
    have hs0 : 0 ≤ ∑ i, ‖x i‖ * ‖L (Research.HFSobolev.coordinate ι i)‖ :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hs2 := (sq_le_sq₀ (norm_nonneg (L x)) hs0).mpr hs
    apply (sq_le_sq₀ (norm_nonneg (L x))
      (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x))).mp
    rw [mul_pow, Real.sq_sqrt hS]
    rw [hx] at hcs
    exact hs2.trans (by simpa only [S, mul_comm] using hcs)
  have hn := L.opNorm_le_bound (Real.sqrt_nonneg S) hbound
  have hn2 := (sq_le_sq₀ (norm_nonneg L) (Real.sqrt_nonneg S)).mpr hn
  rwa [Real.sq_sqrt hS] at hn2

abbrev Position := Research.HFSobolev.Space (Fin 3)
abbrev Domain := Research.HFSobolev.FormDomain (Fin 3)

def gradientSquared (u : Domain) : ℝ := ∑ i, ‖Research.HFSobolev.gradient (Fin 3) i u‖ ^ 2
def massSquared (u : Domain) : ℝ := ‖Research.HFSobolev.physical (Fin 3) u‖ ^ 2
def nuclearDensity (a : Position) (u : Domain) (x : Position) : ℝ :=
  Research.HFCoulombForm.coulomb (x - a) * ‖Research.HFSobolev.physical (Fin 3) u x‖ ^ 2

theorem gradientSquared_nonneg (u : Domain) : 0 ≤ gradientSquared u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem massSquared_nonneg (u : Domain) : 0 ≤ massSquared u := sq_nonneg _

theorem nuclearDensity_nonneg (a : Position) (u : Domain) (x : Position) :
    0 ≤ nuclearDensity a u x :=
  mul_nonneg (Research.HFCoulombForm.coulomb_nonneg _) (sq_nonneg _)

theorem nuclearDensity_aestronglyMeasurable (a : Position) (u : Domain) :
    AEStronglyMeasurable (nuclearDensity a u) volume :=
  (Research.HFCoulombForm.measurable_coulomb.comp
    (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable (Research.HFSobolev.physical (Fin 3) u)).norm.pow 2)

theorem gradientSquared_continuous : Continuous gradientSquared :=
  continuous_finset_sum _ (fun i _ =>
    (Research.HFSobolev.gradient (Fin 3) i).continuous.norm.pow 2)

theorem massSquared_continuous : Continuous massSquared :=
  (Research.HFSobolev.physical (Fin 3)).continuous.norm.pow 2

/-- The Coulomb inequality defines a closed subset of the genuine H¹ domain.
No integrability of the limit is assumed; Fatou proves it. -/
theorem coulomb_bound_isClosed (a : Position) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    IsClosed {u : Domain | Integrable (nuclearDensity a u) volume ∧
      (∫ x, nuclearDensity a u x) ≤ ε * gradientSquared u + C * massSquared u} := by
  apply IsSeqClosed.isClosed
  intro un u hmem ht
  have hp : Tendsto (fun n => Research.HFSobolev.physical (Fin 3) (un n)) atTop
      (𝓝 (Research.HFSobolev.physical (Fin 3) u)) :=
    (Research.HFSobolev.physical (Fin 3)).continuous.continuousAt.tendsto.comp ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hbcont : Continuous (fun v : Domain => ε * gradientSquared v + C * massSquared v) :=
    (continuous_const.mul gradientSquared_continuous).add (continuous_const.mul massSquared_continuous)
  apply integral_bound_of_ae_limit
    (fun n => (hmem (ns n)).1)
    (fun n => .of_forall (nuclearDensity_nonneg a (un (ns n))))
    (nuclearDensity_aestronglyMeasurable a u)
    (.of_forall (nuclearDensity_nonneg a u))
    ?_ (fun n => (hmem (ns n)).2)
    (hbcont.continuousAt.tendsto.comp (ht.comp hns.tendsto_atTop))
    (add_nonneg (mul_nonneg hε (gradientSquared_nonneg u))
      (mul_nonneg hC (massSquared_nonneg u)))
  filter_upwards [hae] with x hx
  exact (hx.norm.pow 2).const_mul (Research.HFCoulombForm.coulomb (x - a))

theorem ofSmooth_massSquared (u : Position → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    massSquared (Research.HFSobolev.ofSmooth (Fin 3) u hu hc) = ∫ x, ‖u x‖ ^ 2 := by
  rw [massSquared, Research.HFSobolev.physical_norm_sq_eq_integral]
  exact integral_congr_ae ((Research.HFSobolev.ofSmooth_physical (Fin 3) u hu hc).fun_comp
    (fun z => ‖z‖ ^ 2))

theorem ofSmooth_gradientSquared (u : Position → ℂ)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    gradientSquared (Research.HFSobolev.ofSmooth (Fin 3) u hu hc) =
      ∑ i, ∫ x, ‖Research.HFSobolev.classicalGradient (Fin 3) u i x‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Research.HFSobolev.physical_norm_sq_eq_integral]
  exact integral_congr_ae ((Research.HFSobolev.ofSmooth_gradient (Fin 3) u hu hc i).fun_comp
    (fun z => ‖z‖ ^ 2))

theorem smooth_coulomb_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (u : Position → ℂ)
      (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u),
      Integrable (nuclearDensity a (Research.HFSobolev.ofSmooth (Fin 3) u hu hc)) volume ∧
      (∫ x, nuclearDensity a (Research.HFSobolev.ofSmooth (Fin 3) u hu hc) x) ≤
        ε * gradientSquared (Research.HFSobolev.ofSmooth (Fin 3) u hu hc) +
          C * massSquared (Research.HFSobolev.ofSmooth (Fin 3) u hu hc) := by
  obtain ⟨C, hC, hbound⟩ :=
    Research.HFCoulombForm.coulomb_infinitesimal_form_bound_uniform_center ε hε
  refine ⟨C, hC, ?_⟩
  intro a u hu hc
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  obtain ⟨hi, hb⟩ := hbound a u hu1 hc
  have heq : nuclearDensity a (Research.HFSobolev.ofSmooth (Fin 3) u hu hc) =ᵐ[volume]
      (fun x => Research.HFCoulombForm.coulomb (x - a) * ‖u x‖ ^ 2) := by
    filter_upwards [Research.HFSobolev.ofSmooth_physical (Fin 3) u hu hc] with x hx
    simp only [nuclearDensity, hx]
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, ofSmooth_massSquared, ofSmooth_gradientSquared]
  have hDint : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume :=
    (Research.HFCoulombForm.fderiv_memLp_two hu1 hc).integrable_norm_pow (by norm_num)
  have hparts (i : Fin 3) :
      Integrable (fun x => ‖Research.HFSobolev.classicalGradient (Fin 3) u i x‖ ^ 2) volume :=
    (Research.HFSobolev.classicalGradient_memLp (Fin 3) u hu hc i).integrable_norm_pow (by norm_num)
  have hgrad : (∫ x, ‖fderiv ℝ u x‖ ^ 2) ≤
      ∑ i, ∫ x, ‖Research.HFSobolev.classicalGradient (Fin 3) u i x‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun i _ => hparts i)]
    exact integral_mono hDint (integrable_finset_sum Finset.univ (fun i _ => hparts i))
      (fun x => derivative_norm_sq_le_coordinate_sum (fderiv ℝ u x))
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hgrad hε.le) _)

/-- The actual Coulomb singularity is infinitesimally form bounded on the
entire distributional H¹ space. The constant is uniform in the nuclear center. -/
theorem coulomb_infinitesimal_form_bound_H1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Position) (u : Domain),
      Integrable (nuclearDensity a u) volume ∧
      (∫ x, nuclearDensity a u x) ≤ ε * gradientSquared u + C * massSquared u := by
  obtain ⟨C, hC, hcore⟩ := smooth_coulomb_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro a u
  have hsub : Research.HFMollification.SmoothCore (Fin 3) ⊆
      {v : Domain | Integrable (nuclearDensity a v) volume ∧
        (∫ x, nuclearDensity a v x) ≤ ε * gradientSquared v + C * massSquared v} := by
    rintro v ⟨w, hw, hc, rfl⟩
    exact hcore a w hw hc
  exact (closure_minimal hsub (coulomb_bound_isClosed a hε.le hC.le))
    (Research.HFMollification.smoothCore_dense (Fin 3) u)

end Research.HFFormExtension
