import Research.HFSobolev
import Research.HFFormExtension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.NormedSpace.Multilinear.Curry

/-!
# Actual Coulomb four-orbital integrals on the distributional H¹ domain

Absolute integrability is proved before any integral is used as a multilinear
form. The physical configuration variables remain the full Euclidean spaces.
-/

noncomputable section

set_option synthInstance.maxSize 512

namespace Research.HFCoulombInteraction

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

section WeightedPairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weighted Cauchy–Schwarz, including the integrability assertion needed to
exclude totalized undefined integrals. The weight may have singularities and
need not be integrable by itself. -/
theorem weighted_pair_integrable_bound
    {w : X → ℝ} (hw : AEStronglyMeasurable w μ) (hw0 : ∀ x, 0 ≤ w x)
    {u v : X → ℂ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hiu : Integrable (fun x => w x * ‖u x‖ ^ 2) μ)
    (hiv : Integrable (fun x => w x * ‖v x‖ ^ 2) μ) :
    Integrable (fun x => w x * ‖u x‖ * ‖v x‖) μ ∧
    (∫ x, w x * ‖u x‖ * ‖v x‖ ∂μ) ≤
      Real.sqrt (∫ x, w x * ‖u x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, w x * ‖v x‖ ^ 2 ∂μ) := by
  let f : X → ℝ := fun x => Real.sqrt (w x) * ‖u x‖
  let g : X → ℝ := fun x => Real.sqrt (w x) * ‖v x‖
  have hf0 (x : X) : 0 ≤ f x := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hg0 (x : X) : 0 ≤ g x := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hf2 (x : X) : f x ^ 2 = w x * ‖u x‖ ^ 2 := by
    simp only [f, mul_pow, Real.sq_sqrt (hw0 x)]
  have hg2 (x : X) : g x ^ 2 = w x * ‖v x‖ ^ 2 := by
    simp only [g, mul_pow, Real.sq_sqrt (hw0 x)]
  have hfm : AEStronglyMeasurable f μ := (Real.continuous_sqrt.comp_aestronglyMeasurable hw).mul hu.norm
  have hgm : AEStronglyMeasurable g μ := (Real.continuous_sqrt.comp_aestronglyMeasurable hw).mul hv.norm
  have hfl : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hfm).mpr
    simpa only [Real.norm_eq_abs, sq_abs, hf2] using hiu
  have hgl : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hgm).mpr
    simpa only [Real.norm_eq_abs, sq_abs, hg2] using hiv
  have heq : (fun x => f x * g x) = (fun x => w x * ‖u x‖ * ‖v x‖) := by
    funext x
    dsimp [f, g]
    calc
      _ = (Real.sqrt (w x)) ^ 2 * ‖u x‖ * ‖v x‖ := by ring
      _ = _ := by rw [Real.sq_sqrt (hw0 x)]
  have hip : Integrable (fun x => f x * g x) μ :=
    memLp_one_iff_integrable.mp (hgl.mul hfl)
  refine ⟨heq ▸ hip, ?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (by simpa using hfl) (by simpa using hgl)
  simpa only [heq, Real.rpow_two, hf2, hg2, ← Real.sqrt_eq_rpow] using hcs

/-- A uniform diagonal quadratic estimate implies a product-of-norms bound
for the genuine weighted mixed density. -/
theorem weighted_pair_of_diagonal_bound
    {w : X → ℝ} (hw : AEStronglyMeasurable w μ) (hw0 : ∀ x, 0 ≤ w x)
    {u v : X → ℂ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hiu : Integrable (fun x => w x * ‖u x‖ ^ 2) μ)
    (hiv : Integrable (fun x => w x * ‖v x‖ ^ 2) μ)
    {K A B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbu : (∫ x, w x * ‖u x‖ ^ 2 ∂μ) ≤ K * A ^ 2)
    (hbv : (∫ x, w x * ‖v x‖ ^ 2 ∂μ) ≤ K * B ^ 2) :
    Integrable (fun x => w x * ‖u x‖ * ‖v x‖) μ ∧
    (∫ x, w x * ‖u x‖ * ‖v x‖ ∂μ) ≤ K * A * B := by
  obtain ⟨hi, hb⟩ := weighted_pair_integrable_bound hw hw0 hu hv hiu hiv
  refine ⟨hi, hb.trans ?_⟩
  calc
    _ ≤ Real.sqrt (K * A ^ 2) * Real.sqrt (K * B ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hbu) (Real.sqrt_le_sqrt hbv)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt K) ^ 2 * A * B := by
      rw [Real.sqrt_mul hK, Real.sqrt_mul hK, Real.sqrt_sq hA, Real.sqrt_sq hB]
      ring
    _ = K * A * B := by rw [Real.sq_sqrt hK]

end WeightedPairing

open Research.HFSobolev

abbrev Position := Space (Fin 3)
abbrev Domain := FormDomain (Fin 3)

/-- The actual orbital representative in Lebesgue L². -/
abbrev orbital (u : Domain) : Position → ℂ := physical (Fin 3) u

def kernel (z : Position) (p : Position × Position) : ℝ :=
  ‖p.1 - p.2 - z‖⁻¹

def absoluteDensity (z : Position) (a b c d : Domain) (p : Position × Position) : ℝ :=
  (‖orbital a p.1‖ * ‖orbital b p.1‖) *
    (kernel z p * ‖orbital c p.2‖ * ‖orbital d p.2‖)

/-- The genuine complex Coulomb four-orbital integrand. It is conjugate linear
in the first and third complex slots and linear in every slot over ℝ. -/
def interactionIntegrand (z : Position) (a b c d : Domain)
    (p : Position × Position) : ℂ :=
  kernel z p • (Complex.conjCLE (orbital a p.1) * orbital b p.1 *
    Complex.conjCLE (orbital c p.2) * orbital d p.2)

def interaction (z : Position) (a b c d : Domain) : ℂ :=
  ∫ p, interactionIntegrand z a b c d p ∂(volume.prod volume)

private theorem kernel_nonneg (z : Position) (p : Position × Position) :
    0 ≤ kernel z p := inv_nonneg.mpr (norm_nonneg _)

private theorem kernel_measurable (z : Position) : Measurable (kernel z) :=
  (((measurable_fst.sub measurable_snd).sub measurable_const).norm).inv

private theorem absoluteDensity_nonneg (z : Position) (a b c d : Domain)
    (p : Position × Position) : 0 ≤ absoluteDensity z a b c d p := by
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg (kernel_nonneg z p) (norm_nonneg _)) (norm_nonneg _))

private theorem interactionIntegrand_norm (z : Position) (a b c d : Domain)
    (p : Position × Position) :
    ‖interactionIntegrand z a b c d p‖ = absoluteDensity z a b c d p := by
  simp only [interactionIntegrand, norm_smul, Real.norm_of_nonneg (kernel_nonneg z p),
    norm_mul, Complex.conjCLE_apply, Complex.norm_conj, absoluteDensity]
  ring

private theorem absoluteDensity_measurable (z : Position) (a b c d : Domain) :
    AEStronglyMeasurable (absoluteDensity z a b c d) (volume.prod volume) := by
  have hf (u : Domain) := (Lp.stronglyMeasurable (physical (Fin 3) u)).comp_measurable
    (measurable_fst : Measurable (Prod.fst : Position × Position → Position))
  have hg (u : Domain) := (Lp.stronglyMeasurable (physical (Fin 3) u)).comp_measurable
    (measurable_snd : Measurable (Prod.snd : Position × Position → Position))
  exact (((hf a).norm.mul (hf b).norm).mul
    (((kernel_measurable z).stronglyMeasurable.mul (hg c).norm).mul (hg d).norm)).aestronglyMeasurable

private theorem interactionIntegrand_measurable (z : Position) (a b c d : Domain) :
    AEStronglyMeasurable (interactionIntegrand z a b c d) (volume.prod volume) := by
  have hf (u : Domain) := (Lp.stronglyMeasurable (physical (Fin 3) u)).comp_measurable
    (measurable_fst : Measurable (Prod.fst : Position × Position → Position))
  have hg (u : Domain) := (Lp.stronglyMeasurable (physical (Fin 3) u)).comp_measurable
    (measurable_snd : Measurable (Prod.snd : Position × Position → Position))
  exact ((kernel_measurable z).stronglyMeasurable.smul
    (((Complex.conjCLE.continuous.comp_stronglyMeasurable (hf a)).mul (hf b)).mul
      (Complex.conjCLE.continuous.comp_stronglyMeasurable (hg c)) |>.mul (hg d))).aestronglyMeasurable

private theorem orbital_mass_le (u : Domain) :
    (∫ x, ‖orbital u x‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  rw [formDomain_norm_sq]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => sq_nonneg _))

private theorem orbital_pair_integrable_bound (a b : Domain) :
    Integrable (fun x => ‖orbital a x‖ * ‖orbital b x‖) volume ∧
    (∫ x, ‖orbital a x‖ * ‖orbital b x‖) ≤ ‖a‖ * ‖b‖ := by
  have h := weighted_pair_of_diagonal_bound
    (w := fun _ : Position => (1 : ℝ)) aestronglyMeasurable_const (fun _ => by norm_num)
    (Lp.aestronglyMeasurable (physical (Fin 3) a))
    (Lp.aestronglyMeasurable (physical (Fin 3) b))
    (by simpa using (Lp.memLp (physical (Fin 3) a)).integrable_norm_pow (by norm_num : 2 ≠ 0))
    (by simpa using (Lp.memLp (physical (Fin 3) b)).integrable_norm_pow (by norm_num : 2 ≠ 0))
    (K := 1) (A := ‖a‖) (B := ‖b‖) (by norm_num) (norm_nonneg _) (norm_nonneg _)
    (by simpa using orbital_mass_le a) (by simpa using orbital_mass_le b)
  simpa only [one_mul] using h

private theorem kernel_section (z x y : Position) :
    kernel z (x, y) = ‖y - (x - z)‖⁻¹ := by
  unfold kernel
  congr 1
  calc
    ‖x - y - z‖ = ‖(x - z) - y‖ := by congr 1; abel
    _ = ‖y - (x - z)‖ := norm_sub_rev _ _

/-- This auxiliary property is discharged from the actual H¹ Coulomb form
bound below; it is not an assumption of the final interaction theorem. -/
private def SquareBound (K : ℝ) : Prop :=
  ∀ (a : Position) (u : Domain),
    Integrable (fun x => ‖x - a‖⁻¹ * ‖orbital u x‖ ^ 2) volume ∧
    (∫ x, ‖x - a‖⁻¹ * ‖orbital u x‖ ^ 2) ≤ K * ‖u‖ ^ 2

private theorem kernel_pair_integrable_bound {K : ℝ} (hK : 0 ≤ K)
    (hb : SquareBound K) (z x : Position) (c d : Domain) :
    Integrable (fun y => kernel z (x, y) * ‖orbital c y‖ * ‖orbital d y‖) volume ∧
    (∫ y, kernel z (x, y) * ‖orbital c y‖ * ‖orbital d y‖) ≤ K * ‖c‖ * ‖d‖ := by
  simp only [kernel_section]
  exact weighted_pair_of_diagonal_bound
    (((measurable_id.sub measurable_const).norm.inv).aestronglyMeasurable)
    (fun y => inv_nonneg.mpr (norm_nonneg _))
    (Lp.aestronglyMeasurable (physical (Fin 3) c))
    (Lp.aestronglyMeasurable (physical (Fin 3) d))
    (hb (x - z) c).1 (hb (x - z) d).1 hK (norm_nonneg _) (norm_nonneg _)
    (hb (x - z) c).2 (hb (x - z) d).2

private theorem absoluteDensity_integrable_bound {K : ℝ} (hK : 0 ≤ K)
    (hb : SquareBound K) (z : Position) (a b c d : Domain) :
    Integrable (absoluteDensity z a b c d) (volume.prod volume) ∧
    (∫ p, absoluteDensity z a b c d p ∂(volume.prod volume)) ≤
      K * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  have hm := absoluteDensity_measurable z a b c d
  have hpair := orbital_pair_integrable_bound a b
  have hinner (x : Position) := kernel_pair_integrable_bound hK hb z x c d
  have hsection (x : Position) : Integrable
      (fun y => absoluteDensity z a b c d (x, y)) volume :=
    (hinner x).1.const_mul (‖orbital a x‖ * ‖orbital b x‖)
  have hnorm (p : Position × Position) :
      ‖absoluteDensity z a b c d p‖ = absoluteDensity z a b c d p :=
    Real.norm_of_nonneg (absoluteDensity_nonneg z a b c d p)
  have houter_bound (x : Position) :
      (∫ y, ‖absoluteDensity z a b c d (x, y)‖) ≤
        (‖orbital a x‖ * ‖orbital b x‖) * (K * ‖c‖ * ‖d‖) := by
    simp only [hnorm]
    simp only [absoluteDensity, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hinner x).2
      (mul_nonneg (norm_nonneg (orbital a x)) (norm_nonneg (orbital b x)))
  have hout : Integrable (fun x => ∫ y, ‖absoluteDensity z a b c d (x, y)‖) volume := by
    apply (hpair.1.mul_const (K * ‖c‖ * ‖d‖)).mono' hm.norm.integral_prod_right'
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg _))]
    exact houter_bound x
  have hi : Integrable (absoluteDensity z a b c d) (volume.prod volume) :=
    (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall hsection, hout⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ x, (‖orbital a x‖ * ‖orbital b x‖) * (K * ‖c‖ * ‖d‖) := by
      apply integral_mono hi.integral_prod_left (hpair.1.mul_const _)
      intro x
      simpa only [hnorm] using houter_bound x
    _ = (∫ x, ‖orbital a x‖ * ‖orbital b x‖) * (K * ‖c‖ * ‖d‖) :=
      integral_mul_const _ _
    _ ≤ (‖a‖ * ‖b‖) * (K * ‖c‖ * ‖d‖) :=
      mul_le_mul_of_nonneg_right hpair.2 (by positivity)
    _ = K * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by ring

private theorem interaction_integrable_bound_of_square {K : ℝ} (hK : 0 ≤ K)
    (hb : SquareBound K) (z : Position) (a b c d : Domain) :
    Integrable (interactionIntegrand z a b c d) (volume.prod volume) ∧
    ‖interaction z a b c d‖ ≤ K * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  obtain ⟨hi, hbound⟩ := absoluteDensity_integrable_bound hK hb z a b c d
  have hi' : Integrable (interactionIntegrand z a b c d) (volume.prod volume) :=
    hi.mono' (interactionIntegrand_measurable z a b c d)
      (Filter.Eventually.of_forall (fun p => (interactionIntegrand_norm z a b c d p).le))
  refine ⟨hi', (norm_integral_le_integral_norm _).trans ?_⟩
  simpa only [interactionIntegrand_norm] using hbound

/-- The full H¹ one-center Coulomb theorem supplies the uniform constant;
there is no external quadratic-form bound in the resulting interaction. -/
private theorem exists_square_bound : ∃ K : ℝ, 0 < K ∧ SquareBound K := by
  obtain ⟨C, hC, hbound⟩ :=
    Research.HFFormExtension.coulomb_infinitesimal_form_bound_H1 1 (by norm_num)
  refine ⟨1 + C, by positivity, ?_⟩
  intro a u
  have hnorm : Research.HFFormExtension.gradientSquared u +
      Research.HFFormExtension.massSquared u = ‖u‖ ^ 2 := by
    unfold Research.HFFormExtension.gradientSquared Research.HFFormExtension.massSquared
    rw [formDomain_norm_sq]
    simp only [physical_norm_sq_eq_integral]
    ring
  obtain ⟨hi, hb⟩ := hbound a u
  have hid : Integrable (fun x => ‖x - a‖⁻¹ * ‖orbital u x‖ ^ 2) volume := by
    simpa only [Research.HFFormExtension.nuclearDensity, Research.HFCoulombForm.coulomb,
      orbital] using hi
  refine ⟨hid, ?_⟩
  have hb' : (∫ x, ‖x - a‖⁻¹ * ‖orbital u x‖ ^ 2) ≤
      Research.HFFormExtension.gradientSquared u +
        C * Research.HFFormExtension.massSquared u := by
    simpa only [Research.HFFormExtension.nuclearDensity, Research.HFCoulombForm.coulomb,
      orbital, one_mul] using hb
  apply hb'.trans
  rw [← hnorm]
  nlinarith [Research.HFFormExtension.gradientSquared_nonneg u,
    Research.HFFormExtension.massSquared_nonneg u]

/-- Uniform absolute integrability and a product-of-H¹-norms bound for the
actual complex Coulomb integral, at every relative displacement. No bound,
regularity, or compact-support hypothesis is supplied by the caller. -/
theorem exists_uniform_interaction_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Position) (a b c d : Domain),
      Integrable (interactionIntegrand z a b c d) (volume.prod volume) ∧
      ‖interaction z a b c d‖ ≤ K * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  obtain ⟨K, hK, hb⟩ := exists_square_bound
  exact ⟨K, hK, interaction_integrable_bound_of_square hK.le hb⟩

/-- A fixed finite uniform bound obtained from the proved continuous model. -/
def boundConstant : ℝ := Classical.choose exists_uniform_interaction_bound

private theorem boundConstant_spec : 0 < boundConstant ∧
    ∀ (z : Position) (a b c d : Domain),
      Integrable (interactionIntegrand z a b c d) (volume.prod volume) ∧
      ‖interaction z a b c d‖ ≤ boundConstant * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ :=
  Classical.choose_spec exists_uniform_interaction_bound

theorem interaction_integrable (z : Position) (a b c d : Domain) :
    Integrable (interactionIntegrand z a b c d) (volume.prod volume) :=
  (boundConstant_spec.2 z a b c d).1

theorem interaction_bound (z : Position) (a b c d : Domain) :
    ‖interaction z a b c d‖ ≤ boundConstant * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ :=
  (boundConstant_spec.2 z a b c d).2

private theorem orbital_add_product (a b : Domain) :
    ∀ᵐ p : Position × Position ∂(volume.prod volume),
      orbital (a + b) p.1 = orbital a p.1 + orbital b p.1 ∧
      orbital (a + b) p.2 = orbital a p.2 + orbital b p.2 := by
  have hab : orbital (a + b) =ᵐ[volume] fun x => orbital a x + orbital b x := by
    simpa only [orbital, map_add] using
      Lp.coeFn_add (physical (Fin 3) a) (physical (Fin 3) b)
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae_eq_comp hab,
     (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae_eq_comp hab] with p hp hq
  exact ⟨hp, hq⟩

private theorem orbital_smul_product (r : ℝ) (a : Domain) :
    ∀ᵐ p : Position × Position ∂(volume.prod volume),
      orbital (r • a) p.1 = r • orbital a p.1 ∧
      orbital (r • a) p.2 = r • orbital a p.2 := by
  have ha : orbital (r • a) =ᵐ[volume] fun x => r • orbital a x := by
    have heq : physical (Fin 3) (r • a) = r • physical (Fin 3) a :=
      (physical (Fin 3)).map_smul_of_tower r a
    simpa only [orbital, heq] using Lp.coeFn_smul r (physical (Fin 3) a)
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae_eq_comp ha,
     (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Position))
      (ν := (volume : Measure Position))).ae_eq_comp ha] with p hp hq
  exact ⟨hp, hq⟩

/-- The genuine Coulomb integral is real multilinear on the full complex H¹
space. Linearity of chosen L² representatives is used only almost everywhere. -/
def interactionMultilinear (z : Position) :
    MultilinearMap ℝ (fun _ : Fin 4 => Domain) ℂ :=
  MultilinearMap.mk' (fun m => interaction z (m 0) (m 1) (m 2) (m 3))
    (by
      intro m i a b
      have hi (m : Fin 4 → Domain) := interaction_integrable z (m 0) (m 1) (m 2) (m 3)
      unfold interaction
      rw [← integral_add (hi (Function.update m i a)) (hi (Function.update m i b))]
      apply integral_congr_ae
      filter_upwards [orbital_add_product a b] with p hp
      rcases hp with ⟨hp, hq⟩
      fin_cases i <;>
        simp [interactionIntegrand, hp, hq, map_add, add_mul, mul_add, smul_add])
    (by
      intro m i r a
      unfold interaction
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [orbital_smul_product r a] with p hp
      rcases hp with ⟨hp, hq⟩
      fin_cases i <;>
        simp [interactionIntegrand, hp, hq] <;> ring)

/-- The continuous real four-linear Coulomb map. Its continuity is a theorem
of the actual H¹ model, not an input to the nonlinear HF analysis. -/
def interactionContinuous (z : Position) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Domain) ℂ :=
  (interactionMultilinear z).mkContinuous boundConstant (by
    intro m
    change ‖interaction z (m 0) (m 1) (m 2) (m 3)‖ ≤ _
    simpa [Fin.prod_univ_succ, mul_assoc] using
      interaction_bound z (m 0) (m 1) (m 2) (m 3))

theorem interactionContinuous_apply (z : Position) (a b c d : Domain) :
    interactionContinuous z ![a, b, c, d] = interaction z a b c d := rfl

/-- Real-part Coulomb four-linearity, suitable for real HF energy polynomials
on arbitrary complex orbital frames. -/
def realInteractionContinuous (z : Position) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Domain) ℝ :=
  Complex.reCLM.compContinuousMultilinearMap (interactionContinuous z)

theorem realInteractionContinuous_apply (z : Position) (a b c d : Domain) :
    realInteractionContinuous z ![a, b, c, d] = (interaction z a b c d).re := rfl

section Currying

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Cache the inherited instances at the intermediate curried types. This
-- avoids repeated deep instance search; all are the standard operator norms.
local instance curryOneNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance curryOneNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance curryTwoNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance curryTwoNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private abbrev RealML (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ

private def curryOne : RealML E 1 →L[ℝ] (E →L[ℝ] ℝ) :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private def curryTwo : RealML E 2 →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (RealML E 1) (E →L[ℝ] ℝ) (curryOne E)).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ
      |>.toContinuousLinearEquiv.toContinuousLinearMap)

private def curryThree : RealML E 3 →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (RealML E 2) (E →L[ℝ] E →L[ℝ] ℝ) (curryTwo E)).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => E) ℝ
      |>.toContinuousLinearEquiv.toContinuousLinearMap)

private def curryFour (f : RealML E 4) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (RealML E 3)
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (curryThree E)) f.curryLeft

private theorem curryFour_apply (f : RealML E 4) (a b c d : E) :
    curryFour E f a b c d = f ![a, b, c, d] := by
  change f (Fin.cons a (Fin.cons b (Fin.cons c (Fin.snoc 0 d)))) = _
  apply congrArg f
  funext i
  fin_cases i <;> rfl

end Currying

/-- Curried real Coulomb form with the exact continuous-linear-map type used
by the nonlinear HF quartic functional. -/
def realInteractionCurried (z : Position) :=
  curryFour Domain (realInteractionContinuous z)

theorem realInteractionCurried_apply (z : Position) (a b c d : Domain) :
    realInteractionCurried z a b c d = (interaction z a b c d).re := rfl

/-- An actual unnormalized antisymmetric pair density. The factor 1/2 from
the normalized Slater convention is applied after summing spin components. -/
def exchangeDensity (z : Position) (a b c d : Domain) (p : Position × Position) : ℝ :=
  kernel z p * ‖orbital a p.1 * orbital d p.2 - orbital b p.1 * orbital c p.2‖ ^ 2

private theorem exchangeDensity_identity (z : Position) (a b c d : Domain)
    (p : Position × Position) :
    (interactionIntegrand z a a d d p).re + (interactionIntegrand z b b c c p).re -
      (interactionIntegrand z a b d c p).re - (interactionIntegrand z b a c d p).re =
      exchangeDensity z a b c d p := by
  simp only [interactionIntegrand, exchangeDensity, Complex.conjCLE_apply,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The exact direct-minus-exchange expression is the integral of a
nonnegative Slater square. Both integrability and positivity follow for
arbitrary complex H¹ orbitals, without orthogonality or reality assumptions. -/
theorem exchange_square_identity (z : Position) (a b c d : Domain) :
    Integrable (exchangeDensity z a b c d) (volume.prod volume) ∧
    (realInteractionCurried z a a d d + realInteractionCurried z b b c c -
      realInteractionCurried z a b d c - realInteractionCurried z b a c d =
      ∫ p, exchangeDensity z a b c d p ∂(volume.prod volume)) ∧
    0 ≤ realInteractionCurried z a a d d + realInteractionCurried z b b c c -
      realInteractionCurried z a b d c - realInteractionCurried z b a c d := by
  have h₁ := interaction_integrable z a a d d
  have h₂ := interaction_integrable z b b c c
  have h₃ := interaction_integrable z a b d c
  have h₄ := interaction_integrable z b a c d
  have h₁r : Integrable (fun p => (interactionIntegrand z a a d d p).re)
      (volume.prod volume) := h₁.re
  have h₂r : Integrable (fun p => (interactionIntegrand z b b c c p).re)
      (volume.prod volume) := h₂.re
  have h₃r : Integrable (fun p => (interactionIntegrand z a b d c p).re)
      (volume.prod volume) := h₃.re
  have h₄r : Integrable (fun p => (interactionIntegrand z b a c d p).re)
      (volume.prod volume) := h₄.re
  have h₁₂ : Integrable (fun p => (interactionIntegrand z a a d d p).re +
      (interactionIntegrand z b b c c p).re) (volume.prod volume) := h₁r.add h₂r
  have h₁₂₃ : Integrable (fun p => (interactionIntegrand z a a d d p).re +
      (interactionIntegrand z b b c c p).re - (interactionIntegrand z a b d c p).re)
      (volume.prod volume) := h₁₂.sub h₃r
  have heq : (fun p => (interactionIntegrand z a a d d p).re +
      (interactionIntegrand z b b c c p).re - (interactionIntegrand z a b d c p).re -
      (interactionIntegrand z b a c d p).re) = exchangeDensity z a b c d :=
    funext (exchangeDensity_identity z a b c d)
  have hi : Integrable (exchangeDensity z a b c d) (volume.prod volume) :=
    heq ▸ (h₁₂₃.sub h₄r)
  have hreal (a b c d : Domain) : (interaction z a b c d).re =
      ∫ p, (interactionIntegrand z a b c d p).re ∂(volume.prod volume) := by
    simpa only [interaction, RCLike.re_eq_complex_re] using
      (integral_re (interaction_integrable z a b c d)).symm
  have hv : realInteractionCurried z a a d d + realInteractionCurried z b b c c -
      realInteractionCurried z a b d c - realInteractionCurried z b a c d =
      ∫ p, exchangeDensity z a b c d p ∂(volume.prod volume) := by
    simp only [realInteractionCurried_apply, hreal]
    rw [← integral_add h₁r h₂r, ← integral_sub h₁₂ h₃r, ← integral_sub h₁₂₃ h₄r]
    exact integral_congr_ae (Filter.Eventually.of_forall (exchangeDensity_identity z a b c d))
  refine ⟨hi, hv, ?_⟩
  rw [hv]
  exact integral_nonneg (fun p => mul_nonneg (kernel_nonneg z p) (sq_nonneg _))

/-- Two occupied orbitals with two spin components each. Every component
is an element of the full infinite-dimensional spatial H¹ domain. -/
abbrev SpinFrame := (Fin 2 × Fin 2) → Domain

private def frameTerm (idx : Fin 4 → Fin 2 × Fin 2) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => SpinFrame) ℝ :=
  (realInteractionContinuous 0).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (idx i))

private theorem frameTerm_apply (idx : Fin 4 → Fin 2 × Fin 2)
    (m : Fin 4 → SpinFrame) :
    frameTerm idx m = (interaction 0 (m 0 (idx 0)) (m 1 (idx 1))
      (m 2 (idx 2)) (m 3 (idx 3))).re := rfl

private def frameQuarticMultilinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => SpinFrame) ℝ :=
  (1 / 2 : ℝ) • ∑ σ : Fin 2, ∑ τ : Fin 2,
    (frameTerm ![(0, σ), (0, σ), (1, τ), (1, τ)] +
     frameTerm ![(1, σ), (1, σ), (0, τ), (0, τ)] -
     frameTerm ![(0, σ), (1, σ), (1, τ), (0, τ)] -
     frameTerm ![(1, σ), (0, σ), (0, τ), (1, τ)])

/-- The actual repulsive Coulomb energy quartic on unrestricted complex
occupied spin frames, in the curried type used by `HFNonlinear`. -/
def physicalQuartic := curryFour SpinFrame frameQuarticMultilinear

/-- Exact slot expansion; the one-half coefficient is the normalized
antisymmetric two-electron convention. -/
theorem physicalQuartic_apply (A B C D : SpinFrame) :
    physicalQuartic A B C D = (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2,
      (realInteractionCurried 0 (A (0, σ)) (B (0, σ)) (C (1, τ)) (D (1, τ)) +
       realInteractionCurried 0 (A (1, σ)) (B (1, σ)) (C (0, τ)) (D (0, τ)) -
       realInteractionCurried 0 (A (0, σ)) (B (1, σ)) (C (1, τ)) (D (0, τ)) -
       realInteractionCurried 0 (A (1, σ)) (B (0, σ)) (C (0, τ)) (D (1, τ))) := by
  simp [physicalQuartic, curryFour_apply, frameQuarticMultilinear,
    frameTerm_apply, realInteractionCurried_apply]

/-- The diagonal of the actual quartic equals the spin-summed Slater-square
Coulomb integral, with no real-orbital or orthogonality restriction. -/
theorem physicalQuartic_integral (A : SpinFrame) :
    physicalQuartic A A A A = (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2,
      ∫ p, exchangeDensity 0 (A (0, σ)) (A (1, σ)) (A (0, τ)) (A (1, τ)) p
        ∂(volume.prod volume) := by
  rw [physicalQuartic_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  exact (exchange_square_identity 0 (A (0, σ)) (A (1, σ))
    (A (0, τ)) (A (1, τ))).2.1

/-- Positivity of the genuine Coulomb quartic; this discharges the positivity
input of the nonlinear global-HF arguments for the physical spin frame. -/
theorem physicalQuartic_nonneg (A : SpinFrame) : 0 ≤ physicalQuartic A A A A := by
  rw [physicalQuartic_apply]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro σ _
  apply Finset.sum_nonneg
  intro τ _
  exact (exchange_square_identity 0 (A (0, σ)) (A (1, σ))
    (A (0, τ)) (A (1, τ))).2.2

end Research.HFCoulombInteraction
