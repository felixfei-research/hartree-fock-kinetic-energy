import Research.HFTrialGeometry

/-!
# Rational actual Coulomb geometry with resonant and detuned responses

The same four nuclear positions support an arbitrarily strong true virtual
trial bound at kinetic coefficient one and a uniformly bounded actual exact
response at a fixed smaller kinetic coefficient. Both geometric parameters
are positive rationals. All cluster, ground, gap, and continuity inputs are
instantiated by the proved actual continuum results.
-/

noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFRationalResonance

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFVirtualSpace
open Research.HFBalancedProfiles Research.HFClusterLowMode Research.HFTrialGeometry
open scoped Topology BigOperators InnerProductSpace

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance

theorem paper_geometry_continuous :
    Continuous (fun p : ℝ × ℝ => paperGeometry p.1 p.2) := by
  apply continuous_pi
  intro j
  cases j with
  | inl j =>
      change Continuous (fun p : ℝ × ℝ => -(p.1 • HFClusterSeparation.axis) + 0)
      exact (continuous_fst.smul continuous_const).neg.add continuous_const
  | inr j =>
      fin_cases j
      · change Continuous (fun p : ℝ × ℝ => p.1 • HFClusterSeparation.axis -
          p.2 • coordinate (Fin 3) 1)
        exact (continuous_fst.smul continuous_const).sub (continuous_snd.smul continuous_const)
      · change Continuous (fun p : ℝ × ℝ => p.1 • HFClusterSeparation.axis + 0)
        exact (continuous_fst.smul continuous_const).add continuous_const
      · change Continuous (fun p : ℝ × ℝ => p.1 • HFClusterSeparation.axis +
          p.2 • coordinate (Fin 3) 1)
        exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private theorem coupling_continuousAt_of {X : Type*} [TopologicalSpace X]
    {u v : X → Domain} {x : X} (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => HFCoulombMixing.coupling (u y) (v y)) x := by
  let Q := HFCoulombInteraction.realInteractionCurried 0
  change ContinuousAt (fun y => Q (u y) (v y) (u y) (v y)) x
  have hQ : ContinuousAt (fun y => Q (u y)) x := Q.continuous.continuousAt.comp hu
  exact ((hQ.clm_apply hv).clm_apply hu).clm_apply hv

/-- Every strict actual trial inequality survives a rational nuclear
perturbation inside an arbitrary specified open geometric neighborhood. -/
theorem rational_trial_in_open_set (s : ℝ) (hs : 0 < s) (R t L : ℝ)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hpU : (R, t) ∈ U) (v : Domain)
    (hm : massSquared v = 1)
    (ho : massOverlap (paperReference s hs R t).orbital v = 0)
    (he : 0 < excess (paperReference s hs R t) v)
    (hj : 0 < HFCoulombMixing.coupling (paperReference s hs R t).orbital v)
    (hl : L * excess (paperReference s hs R t) v <
      (HFCoulombMixing.coupling (paperReference s hs R t).orbital v) ^ 2) :
    ∃ (a b : ℚ) (w : Domain), ((a : ℝ), (b : ℝ)) ∈ U ∧
      massSquared w = 1 ∧ massOverlap (paperReference s hs a b).orbital w = 0 ∧
      0 < excess (paperReference s hs a b) w ∧
      0 < HFCoulombMixing.coupling (paperReference s hs a b).orbital w ∧
      L * excess (paperReference s hs a b) w <
        (HFCoulombMixing.coupling (paperReference s hs a b).orbital w) ^ 2 := by
  let A := paperGeometry R t
  let T : (ℝ × ℝ) → Domain := fun p =>
    transportedTrial s hs paperCharges paperCharges_nonnegative paperCharges_positive v
      (paperGeometry p.1 p.2)
  have hn : ‖physical (Fin 3) (transportedProjection s hs paperCharges
      paperCharges_nonnegative paperCharges_positive v A)‖ ≠ 0 := by
    rw [transportedProjection_eq s hs paperCharges paperCharges_nonnegative paperCharges_positive v A ho]
    intro hz
    change ‖physical (Fin 3) v‖ ^ 2 = 1 at hm
    rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hm
    norm_num at hm
  have hT : ContinuousAt T (R, t) := by
    change ContinuousAt (fun p : ℝ × ℝ => transportedTrial s hs paperCharges
      paperCharges_nonnegative paperCharges_positive v (paperGeometry p.1 p.2)) (R, t)
    exact (transportedTrial_continuousAt s hs paperCharges paperCharges_nonnegative paperCharges_positive
      v (paperGeometry R t) hn).comp_of_eq
        (paper_geometry_continuous.continuousAt (x := (R, t))) rfl
  have hT0 : T (R, t) = v :=
    transportedTrial_eq s hs paperCharges paperCharges_nonnegative paperCharges_positive v A hm ho
  have hφ : Continuous (fun p : ℝ × ℝ => (paperReference s hs p.1 p.2).orbital) :=
    (positive_ground_continuous s hs paperCharges paperCharges_nonnegative paperCharges_positive).comp
      paper_geometry_continuous
  have hE : ContinuousAt (fun p : ℝ × ℝ => excess (paperReference s hs p.1 p.2) (T p)) (R, t) :=
    (trial_excess_continuousAt s hs paperCharges paperCharges_nonnegative paperCharges_positive
      v A hn).comp_of_eq
        (paper_geometry_continuous.continuousAt (x := (R, t))) rfl
  have hJ : ContinuousAt (fun p : ℝ × ℝ =>
      HFCoulombMixing.coupling (paperReference s hs p.1 p.2).orbital (T p)) (R, t) :=
    coupling_continuousAt_of (hφ.continuousAt (x := (R, t))) hT
  have hN : Continuous (fun p : ℝ × ℝ => ‖physical (Fin 3)
      (transportedProjection s hs paperCharges paperCharges_nonnegative paperCharges_positive v
        (paperGeometry p.1 p.2))‖) :=
    ((physical (Fin 3)).continuous.comp
      ((transportedProjection_continuous s hs paperCharges paperCharges_nonnegative
        paperCharges_positive v).comp paper_geometry_continuous)).norm
  have he' : 0 < excess (paperReference s hs R t) (T (R, t)) := hT0 ▸ he
  have hj' : 0 < HFCoulombMixing.coupling (paperReference s hs R t).orbital (T (R, t)) := hT0 ▸ hj
  have hl' : L * excess (paperReference s hs R t) (T (R, t)) -
      (HFCoulombMixing.coupling (paperReference s hs R t).orbital (T (R, t))) ^ 2 < 0 := by
    rw [hT0]
    exact sub_neg.mpr hl
  have hev := hE.tendsto.eventually (Ioi_mem_nhds he')
  have hjv := hJ.tendsto.eventually (Ioi_mem_nhds hj')
  have hlv := ((hE.tendsto.const_mul L).sub (hJ.tendsto.pow 2)).eventually (Iio_mem_nhds hl')
  have hnv := (hN.continuousAt (x := (R, t))).eventually_ne hn
  have hgood : {p : ℝ × ℝ | p ∈ U ∧
      ‖physical (Fin 3) (transportedProjection s hs paperCharges paperCharges_nonnegative
        paperCharges_positive v (paperGeometry p.1 p.2))‖ ≠ 0 ∧
      0 < excess (paperReference s hs p.1 p.2) (T p) ∧
      0 < HFCoulombMixing.coupling (paperReference s hs p.1 p.2).orbital (T p) ∧
      L * excess (paperReference s hs p.1 p.2) (T p) <
        (HFCoulombMixing.coupling (paperReference s hs p.1 p.2).orbital (T p)) ^ 2} ∈ 𝓝 (R, t) := by
    filter_upwards [hU.mem_nhds hpU, hnv, hev, hjv, hlv] with p hp hn' he' hj' hl'
    exact ⟨hp, hn', he', hj', sub_neg.mp hl'⟩
  have hd : DenseRange (Prod.map (fun a : ℚ => (a : ℝ)) (fun b : ℚ => (b : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨⟨a, b⟩, hp, hn', he', hj', hl'⟩ := hd.mem_nhds hgood
  refine ⟨a, b, T (a, b), hp, ?_, ?_, he', hj', hl'⟩
  · exact transportedTrial_mass s hs paperCharges paperCharges_nonnegative paperCharges_positive
      v (paperGeometry a b) hn'
  · exact transportedTrial_orthogonal s hs paperCharges paperCharges_nonnegative paperCharges_positive
      v (paperGeometry a b)

/-- A single fixed smaller kinetic parameter and response bound work for
arbitrarily strong resonant trial inequalities on positive rational paper
geometries. Both references and their complete physical gap packages are
actual Coulomb data. The true upper-response denominator is twice `excess`.
-/
theorem exists_rational_resonant_and_detuned_geometry :
    ∃ (s : ℝ) (hs : 0 < s) (K : ℝ), s < 1 ∧ 0 < K ∧
      ∀ L : ℝ, 0 < L → ∃ (a b : ℚ) (v : Domain), 0 < a ∧ 0 < b ∧
        massSquared v = 1 ∧ massOverlap (paperReference 1 zero_lt_one a b).orbital v = 0 ∧
        0 < excess (paperReference 1 zero_lt_one a b) v ∧
        0 < HFCoulombMixing.coupling (paperReference 1 zero_lt_one a b).orbital v ∧
        L * excess (paperReference 1 zero_lt_one a b) v <
          (HFCoulombMixing.coupling (paperReference 1 zero_lt_one a b).orbital v) ^ 2 ∧
        ∃ (_Ghi : (paperReference 1 zero_lt_one a b).OrthogonalGap)
          (Glo : (paperReference s hs a b).OrthogonalGap),
          ‖HFExactMinimum.forcing (paperReference s hs a b) hs paperCharges_nonnegative Glo‖ ≤ K := by
  obtain ⟨R, t, tStar, hR, hRt, hts, htt, _, _, htrial, he, hj0, hj⟩ :=
    exists_actual_resonant_trial_family 1 zero_lt_one
  let lo := tStar / 2
  let hi := 2 * tStar
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hlt : lo < tStar := by dsimp only [lo]; linarith only [hts]
  have hth : tStar < hi := by dsimp only [hi]; linarith only [hts]
  obtain ⟨s, hs, _, R₀, K, hs1, _, hR₀, hK, hresponse⟩ :=
    HFDetunedResponse.exists_uniform_detuned_response lo hi hlo (hlt.trans hth).le
  refine ⟨s, hs, K, hs1, hK, ?_⟩
  intro L _hL
  have hlarge : ∀ᶠ n in atTop, R₀ < R n := hRt.eventually (eventually_gt_atTop R₀)
  have hrad : ∀ᶠ n in atTop, t n ∈ Ioo lo hi := htt.eventually (Ioo_mem_nhds hlt hth)
  have hpos : ∀ᶠ n in atTop,
      0 < HFCoulombMixing.coupling (paperGround 1 zero_lt_one (R n) (t n))
        (paperMode 1 zero_lt_one (R n) (t n) (hR n)) := hj.eventually (Ioi_mem_nhds hj0)
  have hlimit : Tendsto (fun n => L * excess (paperReference 1 zero_lt_one (R n) (t n))
      (paperMode 1 zero_lt_one (R n) (t n) (hR n)) -
      (HFCoulombMixing.coupling (paperGround 1 zero_lt_one (R n) (t n))
        (paperMode 1 zero_lt_one (R n) (t n) (hR n))) ^ 2)
      atTop (𝓝 (-(limitCoupling 1 zero_lt_one tStar) ^ 2)) := by
    simpa only [mul_zero, zero_sub] using (he.const_mul L).sub (hj.pow 2)
  have hineq := hlimit.eventually (Iio_mem_nhds (neg_neg_of_pos (sq_pos_of_pos hj0)))
  obtain ⟨n, hnR, hnt, hnJ, hnL⟩ := (hlarge.and (hrad.and (hpos.and hineq))).exists
  have hU : IsOpen ((Ioi R₀) ×ˢ (Ioo lo hi)) := isOpen_Ioi.prod isOpen_Ioo
  obtain ⟨a, b, v, hp, hm, ho, he', hj', hl⟩ := rational_trial_in_open_set 1 zero_lt_one
    (R n) (t n) L ((Ioi R₀) ×ˢ (Ioo lo hi)) hU ⟨hnR, hnt⟩
    (paperMode 1 zero_lt_one (R n) (t n) (hR n)) (htrial n).1 (htrial n).2.1
    (htrial n).2.2 hnJ (sub_neg.mp hnL)
  have ha : 0 < a := by
    have h : (0 : ℝ) < (a : ℝ) := hR₀.trans hp.1
    exact_mod_cast h
  have hb : 0 < b := by
    have h : (0 : ℝ) < (b : ℝ) := hlo.trans hp.2.1
    exact_mod_cast h
  obtain ⟨Glo, _, hforce, _⟩ := hresponse a hp.1.le b ⟨hp.2.1.le, hp.2.2.le⟩ (paperReference s hs a b)
  let Ghi := (paperReference 1 zero_lt_one a b).gapOfSimple zero_lt_one
    paperCharges_nonnegative paperCharges_positive
    (HFActualGround.groundReference_isSimple zero_lt_one paperCharges_nonnegative
      (paperReference 1 zero_lt_one a b))
  exact ⟨a, b, v, ha, hb, hm, ho, he', hj', hl, Ghi, Glo, hforce⟩

end Research.HFRationalResonance
