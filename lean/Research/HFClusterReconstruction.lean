import Research.HFBalancedProfiles

/-! # Reconstructing actual balanced Coulomb grounds in full H¹ -/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFClusterReconstruction

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFBalancedProfiles
open Research.HFLocalization.Distributional
open scoped Topology BigOperators ContDiff

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

/-- Actual H¹ translation as a complex linear isometry. -/
def translateLI (a : Position) : Domain →ₗᵢ[ℂ] Domain where
  toFun := HFTranslation.translate (Fin 3) a
  map_add' u v := by
    apply physical_injective (Fin 3)
    simp only [map_add, HFTranslation.translate_physical]
    exact (Lp.compMeasurePreserving (fun x : Position => a + x) (measurePreserving_add_left volume a)).map_add _ _
  map_smul' c u := by
    apply physical_injective (Fin 3)
    simp only [map_smul, HFTranslation.translate_physical, RingHom.id_apply]
    exact (Lp.compMeasurePreservingₗ ℂ (fun x : Position => a + x) (measurePreserving_add_left volume a)).map_smul c _
  norm_map' := HFTranslation.translate_norm (Fin 3) a

theorem translate_add_translate (a b : Position) (u : Domain) :
    translateLI a (translateLI b u) = translateLI (a + b) u := by
  apply physical_injective (Fin 3)
  apply Lp.ext
  have hb := (measurePreserving_add_left volume a).quasiMeasurePreserving.ae
    (HFTranslation.translate_physical_ae (Fin 3) b u)
  filter_upwards [HFTranslation.translate_physical_ae (Fin 3) a (translateLI b u), hb,
    HFTranslation.translate_physical_ae (Fin 3) (a + b) u] with x hx hy hz
  change physical (Fin 3) (HFTranslation.translate (Fin 3) a (translateLI b u)) x =
    physical (Fin 3) (HFTranslation.translate (Fin 3) (a + b) u) x
  rw [hx, hz]
  change physical (Fin 3) (HFTranslation.translate (Fin 3) b u) (a + x) = _
  rw [hy]
  congr 1
  abel

theorem translate_zero (u : Domain) : translateLI 0 u = u := by
  apply physical_injective (Fin 3)
  exact (HFTranslation.translate_physical (Fin 3) 0 u).trans (HFMollification.translate_zero (Fin 3) _)

def centre (R : ℝ) (j : Fin 2) : Position := if j = 0 then -(R • axis) else R • axis

def ownCutoff (R : ℝ) (j : Fin 2) (x : Position) : ℝ := cutoff R j (centre R j + x)

theorem ownCutoff_contDiff (R : ℝ) (j : Fin 2) : ContDiff ℝ ∞ (ownCutoff R j) :=
  (cutoff_contDiff R j).comp (contDiff_const.add contDiff_id)

theorem ownCutoff_bound (R : ℝ) (j : Fin 2) (x : Position) : ‖ownCutoff R j x‖ ≤ 1 :=
  cutoff_norm_le R j _

theorem ownCutoff_derivative (R : ℝ) (j : Fin 2) (i : Fin 3) (x : Position) :
    testDerivative (Fin 3) (ownCutoff R j) i x =
      testDerivative (Fin 3) (cutoff R j) i (centre R j + x) := by
  unfold testDerivative ownCutoff
  rw [fderiv_comp_add_left]

theorem ownCutoff_derivative_bound (R : ℝ) (hR : 0 < R) (j : Fin 2) (i : Fin 3) (x : Position) :
    ‖testDerivative (Fin 3) (ownCutoff R j) i x‖ ≤ HFClusterSeparation.derivativeBound / R := by
  rw [ownCutoff_derivative]
  exact cutoff_derivative_bound hR j i _

theorem ownCutoff_tendsto_one (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (j : Fin 2) (x : Position) :
    Tendsto (fun n => ownCutoff (R n) j x) atTop (𝓝 1) := by
  have he : firstCoordinate axis = 1 := by simp [firstCoordinate, axis, coordinate]
  have hi : Tendsto (fun n => firstCoordinate x / R n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hRt).const_mul (firstCoordinate x)
  fin_cases j
  · have ht : Tendsto (fun n => firstCoordinate (centre (R n) 0 + x) / R n) atTop (𝓝 (-1 : ℝ)) := by
      have h := hi.const_add (-1)
      simp only [add_zero] at h
      apply h.congr'
      refine .of_forall (fun n => ?_)
      simp only [centre, Fin.isValue, ite_true, map_add, map_neg, map_smul, he, smul_eq_mul, mul_one]
      field_simp [(hR n).ne']
    have h := (profile_contDiff 0).continuous.continuousAt.tendsto.comp ht
    have hp : profile 0 (-1) = 1 := by simpa using profile_left 0 (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    simpa only [hp] using h
  · have ht : Tendsto (fun n => firstCoordinate (centre (R n) 1 + x) / R n) atTop (𝓝 (1 : ℝ)) := by
      have h := hi.const_add 1
      simp only [add_zero] at h
      apply h.congr'
      refine .of_forall (fun n => ?_)
      simp only [centre, show (1 : Fin 2) ≠ 0 by decide, ite_false, map_add, map_smul, he, smul_eq_mul, mul_one]
      field_simp [(hR n).ne']
    have h := (profile_contDiff 1).continuous.continuousAt.tendsto.comp ht
    have hp : profile 1 1 = 1 := by simpa using profile_right 1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    simpa only [hp] using h

theorem ownCutoff_derivative_tendsto (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (j : Fin 2) (i : Fin 3) (x : Position) :
    Tendsto (fun n => testDerivative (Fin 3) (ownCutoff (R n) j) i x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu : Tendsto (fun n => HFClusterSeparation.derivativeBound / R n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hRt).const_mul HFClusterSeparation.derivativeBound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall (fun _ => norm_nonneg _)) (.of_forall (fun n => ownCutoff_derivative_bound _ (hR n) j i x))

def ownLocalized (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) : Domain :=
  smoothMul (ownCutoff R j) (ownCutoff_contDiff R j) 1 (ownCutoff_bound R j)
    (fun _ => HFClusterSeparation.derivativeBound / R) (ownCutoff_derivative_bound R hR j) u

theorem ownLocalized_physical (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) :
    physical (Fin 3) (ownLocalized R hR j u) =
      HFCutoff.boundedMul (Fin 3) (ownCutoff R j) (ownCutoff_contDiff R j).continuous
        1 (ownCutoff_bound R j) (physical (Fin 3) u) := by
  apply Lp.ext
  exact (smoothMul_physical _ _ _ _ _ _ _).trans
    (HFCutoff.boundedMul_coe (Fin 3) _ _ _ _ _).symm

theorem ownLocalized_gradient (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain)
    (M : ℝ) (hM : ∀ i x, ‖testDerivative (Fin 3) (ownCutoff R j) i x‖ ≤ M) (i : Fin 3) :
    gradient (Fin 3) i (ownLocalized R hR j u) =
      HFCutoff.boundedMul (Fin 3) (ownCutoff R j) (ownCutoff_contDiff R j).continuous
        1 (ownCutoff_bound R j) (gradient (Fin 3) i u) +
      HFCutoff.boundedMul (Fin 3) (testDerivative (Fin 3) (ownCutoff R j) i)
        ((ownCutoff_contDiff R j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
        M (hM i) (physical (Fin 3) u) := by
  apply Lp.ext
  filter_upwards [smoothMul_gradient (ownCutoff R j) (ownCutoff_contDiff R j) 1 (ownCutoff_bound R j)
      (fun _ => HFClusterSeparation.derivativeBound / R) (ownCutoff_derivative_bound R hR j) u i,
    HFCutoff.boundedMul_coe (Fin 3) (ownCutoff R j) (ownCutoff_contDiff R j).continuous
      1 (ownCutoff_bound R j) (gradient (Fin 3) i u),
    HFCutoff.boundedMul_coe (Fin 3) (testDerivative (Fin 3) (ownCutoff R j) i)
      ((ownCutoff_contDiff R j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
      M (hM i) (physical (Fin 3) u),
    Lp.coeFn_add
      (HFCutoff.boundedMul (Fin 3) (ownCutoff R j) (ownCutoff_contDiff R j).continuous
        1 (ownCutoff_bound R j) (gradient (Fin 3) i u))
      (HFCutoff.boundedMul (Fin 3) (testDerivative (Fin 3) (ownCutoff R j) i)
        ((ownCutoff_contDiff R j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
        M (hM i) (physical (Fin 3) u))] with x hg h₁ h₂ ha
  change gradient (Fin 3) i (smoothMul (ownCutoff R j) (ownCutoff_contDiff R j) 1 (ownCutoff_bound R j)
    (fun _ => HFClusterSeparation.derivativeBound / R) (ownCutoff_derivative_bound R hR j) u) x = _
  rw [hg, ha]
  simp only [Pi.add_apply]
  rw [h₁, h₂]
  rfl

/-- A fixed full H¹ orbital lies asymptotically entirely in its own well's
explicit cutoff; no compact support or tail-smallness input is assumed. -/
theorem ownLocalized_tendsto (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (j : Fin 2) (u : Domain) :
    Tendsto (fun n => ownLocalized (R n) (hR n) j u) atTop (𝓝 u) := by
  have ht : Tendsto (fun n => HFClusterSeparation.derivativeBound / R n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hRt).const_mul HFClusterSeparation.derivativeBound
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hder (n : ℕ) (i : Fin 3) (x : Position) :
      ‖testDerivative (Fin 3) (ownCutoff (R n) j) i x‖ ≤ M :=
    (ownCutoff_derivative_bound _ (hR n) j i x).trans (hM (mem_range_self n))
  have hp : Tendsto (fun n => physical (Fin 3) (ownLocalized (R n) (hR n) j u)) atTop
      (𝓝 (physical (Fin 3) u)) := by
    simpa only [ownLocalized_physical, one_smul] using
      HFCutoff.boundedMul_tendsto (Fin 3) (fun n => ownCutoff (R n) j)
        (fun n => (ownCutoff_contDiff (R n) j).continuous) 1 (fun n => ownCutoff_bound (R n) j)
        1 (ownCutoff_tendsto_one R hR hRt j) (physical (Fin 3) u)
  have hg (i : Fin 3) : Tendsto (fun n => gradient (Fin 3) i (ownLocalized (R n) (hR n) j u))
      atTop (𝓝 (gradient (Fin 3) i u)) := by
    have h₁ := HFCutoff.boundedMul_tendsto (Fin 3) (fun n => ownCutoff (R n) j)
      (fun n => (ownCutoff_contDiff (R n) j).continuous) 1 (fun n => ownCutoff_bound (R n) j)
      1 (ownCutoff_tendsto_one R hR hRt j) (gradient (Fin 3) i u)
    have h₂ := HFCutoff.boundedMul_tendsto (Fin 3) (fun n => testDerivative (Fin 3) (ownCutoff (R n) j) i)
      (fun n => (ownCutoff_contDiff (R n) j).continuous_fderiv (by simp) |>.clm_apply continuous_const)
      M (fun n => hder n i) 0 (ownCutoff_derivative_tendsto R hR hRt j i) (physical (Fin 3) u)
    simpa only [ownLocalized_gradient _ _ _ _ M (hder _), one_smul, zero_smul, add_zero] using h₁.add h₂
  apply tendsto_subtype_rng.mpr
  have hf : Tendsto (fun n => fun k : Option (Fin 3) => (ownLocalized (R n) (hR n) j u).1 k)
      atTop (𝓝 (fun k : Option (Fin 3) => u.1 k)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    cases k with
    | none => exact hp
    | some i => exact hg i
  exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp hf


theorem ownLocalized_eq_translate (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) :
    ownLocalized R hR j u =
      translateLI (centre R j) (localized R hR j (translateLI (-(centre R j)) u)) := by
  apply physical_injective (Fin 3)
  apply Lp.ext
  have hl := (measurePreserving_add_left volume (centre R j)).quasiMeasurePreserving.ae
    (localized_physical R hR j (translateLI (-(centre R j)) u))
  have ht := (measurePreserving_add_left volume (centre R j)).quasiMeasurePreserving.ae
    (HFTranslation.translate_physical_ae (Fin 3) (-(centre R j)) u)
  filter_upwards [smoothMul_physical (ownCutoff R j) (ownCutoff_contDiff R j) 1 (ownCutoff_bound R j)
      (fun _ => HFClusterSeparation.derivativeBound / R) (ownCutoff_derivative_bound R hR j) u,
    HFTranslation.translate_physical_ae (Fin 3) (centre R j)
      (localized R hR j (translateLI (-(centre R j)) u)), hl, ht] with x ho hr hl ht
  change physical (Fin 3) (smoothMul (ownCutoff R j) (ownCutoff_contDiff R j) 1 (ownCutoff_bound R j)
    (fun _ => HFClusterSeparation.derivativeBound / R) (ownCutoff_derivative_bound R hR j) u) x =
    physical (Fin 3) (HFTranslation.translate (Fin 3) (centre R j)
      (localized R hR j (translateLI (-(centre R j)) u))) x
  rw [ho, hr, hl]
  change ownCutoff R j x • physical (Fin 3) u x =
    cutoff R j (centre R j + x) •
      physical (Fin 3) (HFTranslation.translate (Fin 3) (-(centre R j)) u) (centre R j + x)
  rw [ht, neg_add_cancel_left]
  rfl

theorem localized_physical_eq (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) :
    physical (Fin 3) (localized R hR j u) = HFGroundGeometry.cutoffObservation R j u := by
  apply Lp.ext
  exact (localized_physical R hR j u).trans
    (HFGroundGeometry.boundedMultiplier_coe (cutoff R j) (cutoff_contDiff R j).continuous
      (cutoff_norm_le R j) (physical (Fin 3) u)).symm

theorem localized_sub (R : ℝ) (hR : 0 < R) (j : Fin 2) (u v : Domain) :
    localized R hR j (u - v) = localized R hR j u - localized R hR j v := by
  apply physical_injective (Fin 3)
  simp only [map_sub, localized_physical_eq]

theorem localized_partition (R : ℝ) (hR : 0 < R) (u : Domain) :
    localized R hR 0 (localized R hR 0 u) + localized R hR 1 (localized R hR 1 u) = u := by
  apply physical_injective (Fin 3)
  rw [map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (physical (Fin 3) (localized R hR 0 (localized R hR 0 u)))
      (physical (Fin 3) (localized R hR 1 (localized R hR 1 u))),
    localized_physical R hR 0 (localized R hR 0 u),
    localized_physical R hR 1 (localized R hR 1 u),
    localized_physical R hR 0 u, localized_physical R hR 1 u] with x ha h00 h11 h0 h1
  rw [ha]
  simp only [Pi.add_apply]
  rw [h00, h11, h0, h1, smul_smul, smul_smul, ← add_smul]
  have hp := cutoff_partition R x
  simp only [Fin.sum_univ_two, pow_two] at hp
  rw [hp, one_smul]

theorem own_tail_tendsto (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (j : Fin 2) (u : Domain) :
    Tendsto (fun n => ‖localized (R n) (hR n) j (translateLI (-(centre (R n) j)) u) -
      translateLI (-(centre (R n) j)) u‖) atTop (𝓝 0) := by
  have h := tendsto_iff_norm_sub_tendsto_zero.mp (ownLocalized_tendsto R hR hRt j u)
  apply h.congr'
  refine .of_forall (fun n => ?_)
  dsimp only
  rw [ownLocalized_eq_translate]
  have he : translateLI (centre (R n) j) (translateLI (-(centre (R n) j)) u) = u := by
    rw [translate_add_translate, add_neg_cancel, translate_zero]
  calc
    _ = ‖translateLI (centre (R n) j)
        (localized (R n) (hR n) j (translateLI (-(centre (R n) j)) u) -
          translateLI (-(centre (R n) j)) u)‖ := by rw [map_sub, he]
    _ = _ := (translateLI _).norm_map _

/-- Strong H¹ local limits reconstruct the whole actual state. The only
cutoff inputs are the concrete plane partition, whose uniform multiplier
bound and own-well tail convergence have both been proved. -/
theorem reconstruct_of_local_limits (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (u : ℕ → Domain) (a b : Domain)
    (ha : Tendsto (fun n => localState (R n) (hR n) 0 (u n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => localState (R n) (hR n) 1 (u n)) atTop (𝓝 b)) :
    Tendsto (fun n => ‖u n - (translateLI (R n • axis) a + translateLI (-(R n • axis)) b)‖)
      atTop (𝓝 0) := by
  let p : Fin 2 → Domain := fun j => if j = 0 then a else b
  let t : Fin 2 → ℕ → Domain := fun j n => translateLI (-(centre (R n) j)) (p j)
  let x : Fin 2 → ℕ → Domain := fun j n => localized (R n) (hR n) j (u n)
  have hl (j : Fin 2) : Tendsto (fun n => ‖x j n - t j n‖) atTop (𝓝 0) := by
    have hloc : Tendsto (fun n => localState (R n) (hR n) j (u n)) atTop (𝓝 (p j)) := by
      fin_cases j
      · exact ha
      · exact hb
    have h := tendsto_iff_norm_sub_tendsto_zero.mp hloc
    apply h.congr'
    refine .of_forall (fun n => ?_)
    have he : translateLI (centre (R n) j) (t j n) = p j := by
      dsimp only [t]
      rw [translate_add_translate, add_neg_cancel, translate_zero]
    calc
      _ = ‖translateLI (centre (R n) j) (x j n - t j n)‖ := by
        rw [map_sub, he]
        rfl
      _ = _ := (translateLI _).norm_map _
  have houter (j : Fin 2) : Tendsto (fun n => ‖localized (R n) (hR n) j (x j n - t j n)‖)
      atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ‖localized (R n) (hR n) j (x j n - t j n)‖ ^ 2) atTop (𝓝 0) := by
      have hup : Tendsto (fun n => (1 + 6 * HFClusterSeparation.derivativeBound ^ 2) *
          ‖x j n - t j n‖ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
          ((hl j).pow 2).const_mul (1 + 6 * HFClusterSeparation.derivativeBound ^ 2)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      · exact .of_forall (fun _ => sq_nonneg _)
      · filter_upwards [hRt.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
        have h := localState_norm_bound (R n) (hR n) hn j (x j n - t j n)
        simpa only [localState, HFTranslation.translate_norm] using h
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    rw [Real.sqrt_zero] at h
    exact h.congr' (.of_forall (fun n => Real.sqrt_sq (norm_nonneg _)))
  have htail (j : Fin 2) : Tendsto (fun n => ‖localized (R n) (hR n) j (t j n) - t j n‖)
      atTop (𝓝 0) := own_tail_tendsto R hR hRt j (p j)
  have hrec (n : ℕ) : u n - (t 0 n + t 1 n) =
      localized (R n) (hR n) 0 (x 0 n - t 0 n) +
      localized (R n) (hR n) 1 (x 1 n - t 1 n) +
      ((localized (R n) (hR n) 0 (t 0 n) - t 0 n) +
        (localized (R n) (hR n) 1 (t 1 n) - t 1 n)) := by
    rw [localized_sub, localized_sub]
    have hpart := localized_partition (R n) (hR n) (u n)
    change localized (R n) (hR n) 0 (x 0 n) + localized (R n) (hR n) 1 (x 1 n) = u n at hpart
    rw [← hpart]
    abel
  have hup : Tendsto (fun n =>
      (‖localized (R n) (hR n) 0 (x 0 n - t 0 n)‖ +
        ‖localized (R n) (hR n) 1 (x 1 n - t 1 n)‖) +
      (‖localized (R n) (hR n) 0 (t 0 n) - t 0 n‖ +
        ‖localized (R n) (hR n) 1 (t 1 n) - t 1 n‖)) atTop (𝓝 0) := by
    simpa only [zero_add] using ((houter 0).add (houter 1)).add ((htail 0).add (htail 1))
  have hh : Tendsto (fun n => ‖u n - (t 0 n + t 1 n)‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · exact .of_forall (fun _ => norm_nonneg _)
    · exact .of_forall (fun n => by
        rw [hrec]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)))
  simpa only [t, p, centre, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_neg] using hh

/-- Whole-space H¹ mixing for actual ground states of the original four
Coulomb nuclei, with nonnegative actual isolated profiles. -/
theorem exists_actual_mixed_grounds (s : ℝ) (hs : 0 < s) :
    ∃ (R r : ℕ → ℝ) (rStar : ℝ) (hR : ∀ n, 0 < R n),
      Tendsto R atTop atTop ∧ 0 < rStar ∧ Tendsto r atTop (𝓝 rStar) ∧ (∀ n, 0 < r n) ∧
      HFTrimerBalance.paperTrimerEnergy s hs rStar = HFOneBodyDilation.atomicEnergy s hs 2 (by norm_num) ∧
      (∀ n, HFBalancedCluster.paperLeftMass s hs (R n) (r n) = (1 / 2 : ℝ)) ∧
      Tendsto (fun n => ‖paperGround s hs (R n) (r n) -
        (Real.sqrt (1 / 2) : ℂ) • (translateLI (R n • axis) (leftProfile s hs) +
          translateLI (-(R n • axis)) (rightProfile s hs rStar))‖) atTop (𝓝 0) := by
  obtain ⟨R, r, rStar, hR, hRt, hrs, hrt, hrp, he, hh, hla, hlb⟩ := exists_actual_local_profiles s hs
  refine ⟨R, r, rStar, hR, hRt, hrs, hrt, hrp, he, hh, ?_⟩
  have h := reconstruct_of_local_limits R hR hRt (fun n => paperGround s hs (R n) (r n))
    ((Real.sqrt (1 / 2) : ℂ) • leftProfile s hs)
    ((Real.sqrt (1 / 2) : ℂ) • rightProfile s hs rStar) hla hlb
  simpa only [map_smul, ← smul_add] using h

end Research.HFClusterReconstruction
