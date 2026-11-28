import Research.HFClusterReconstruction
import Research.HFCoulombMixing

/-!
# A genuine low virtual trial mode for the balanced Coulomb family

The trial is the difference of two actual IMS-localized ground states,
projected onto the physical orthogonal complement and normalized. Its true
energy excess is bounded by the explicit IMS error. No excited eigenstate
or additional spectral-separation assumption is used.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFClusterLowMode

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFBalancedProfiles Research.HFClusterReconstruction
open Research.HFVirtualSpace Research.HFCoulombSimplicity
open scoped Topology BigOperators InnerProductSpace

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain
abbrev Physical := Research.HFSobolev.Physical (Fin 3)

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N]

def localizedDifference (R : ℝ) (hR : 0 < R) (u : Domain) : Domain :=
  localized R hR 0 u - localized R hR 1 u

def excess {s : ℝ} {Z : N → ℝ} {A : N → Position} (r : GroundReference s Z A) (u : Domain) : ℝ :=
  coulombForm s Z A u u - r.energy * massSquared u

theorem excess_nonneg {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (u : Domain) : 0 ≤ excess r u := sub_nonneg.mpr (r.lower u)

/-- The localized difference has actual shifted Coulomb energy O(R⁻²),
even before any use of the cluster profile limits. -/
theorem localizedDifference_excess_bound {s : ℝ} (hs : 0 < s)
    {Z : N → ℝ} {A : N → Position} (r : GroundReference s Z A)
    (R : ℝ) (hR : 0 < R) :
    excess r (localizedDifference R hR r.orbital) ≤
      6 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 := by
  let Q := coulombForm s Z A - r.energy • massForm
  let x := localized R hR 0 r.orbital
  let y := localized R hR 1 r.orbital
  have hQ (u : Domain) : Q u u = excess r u := by
    change coulombForm s Z A u u - r.energy * massForm u u = _
    rw [massForm_diagonal]
    rfl
  have hp : Q (x - y) (x - y) + Q (x + y) (x + y) = 2 * (Q x x + Q y y) := by
    simp only [map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply]
    ring
  simp_rw [hQ] at hp
  have he := localized_energy_sum R hR s Z A r.orbital
  have hm := localized_mass_sum R hR r.orbital
  rw [Fin.sum_univ_two, r.equation, massForm_diagonal] at he
  rw [Fin.sum_univ_two] at hm
  have he' : excess r x + excess r y = s / 2 * imsError R r.orbital := by
    have hm' := congrArg (fun t : ℝ => r.energy * t) hm
    dsimp only [excess, x, y]
    linarith only [he, hm']
  rw [he'] at hp
  have herr := mul_le_mul_of_nonneg_left (imsError_bound R hR r.orbital) hs.le
  rw [r.normalized, mul_one] at herr
  change excess r (x - y) ≤ _
  linarith only [hp, excess_nonneg r (x + y), herr]

def projectedDifference {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) : Domain :=
  (r.complementProjection (localizedDifference R hR r.orbital) : Domain)

theorem projectedDifference_eq {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) :
    projectedDifference r R hR = localizedDifference R hR r.orbital -
      massOverlap r.orbital (localizedDifference R hR r.orbital) • r.orbital := rfl

theorem projectedDifference_orthogonal {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) :
    massOverlap r.orbital (projectedDifference r R hR) = 0 :=
  (mem_complement _ _).mp (r.complementProjection _).property

theorem projectedDifference_excess {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) :
    excess r (projectedDifference r R hR) = excess r (localizedDifference R hR r.orbital) := by
  have h := r.affine_oneBody_domain
    (massOverlap r.orbital (localizedDifference R hR r.orbital)) (projectedDifference r R hR)
  have he : massOverlap r.orbital (localizedDifference R hR r.orbital) • r.orbital +
      projectedDifference r R hR = localizedDifference R hR r.orbital := by
    rw [projectedDifference_eq]
    abel
  rw [he] at h
  change _ = _ - _
  dsimp only [excess, massSquared]
  linarith only [h]

def normalizedMode {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) : Domain :=
  (‖physical (Fin 3) (projectedDifference r R hR)‖⁻¹ : ℝ) • projectedDifference r R hR

theorem normalizedMode_orthogonal {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) :
    massOverlap r.orbital (normalizedMode r R hR) = 0 := by
  simp only [normalizedMode, ContinuousLinearMap.map_smul_of_tower,
    projectedDifference_orthogonal, smul_zero]

theorem normalizedMode_mass {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R)
    (hn : physical (Fin 3) (projectedDifference r R hR) ≠ 0) :
    massSquared (normalizedMode r R hR) = 1 := by
  simp only [normalizedMode, massSquared, ContinuousLinearMap.map_smul_of_tower, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn), one_pow]

theorem normalizedMode_excess {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) :
    excess r (normalizedMode r R hR) =
      (‖physical (Fin 3) (projectedDifference r R hR)‖⁻¹) ^ 2 *
        excess r (localizedDifference R hR r.orbital) := by
  have h (c : ℝ) (u : Domain) : excess r (c • u) = c ^ 2 * excess r u := by
    unfold excess
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      massSquared, ContinuousLinearMap.map_smul_of_tower, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [normalizedMode, h, projectedDifference_excess]

/-- The actual local convergence also controls each unshifted localized
state against its translated fixed profile. -/
theorem local_error_tendsto (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (u : ℕ → Domain) (j : Fin 2) (a : Domain)
    (ha : Tendsto (fun n => localState (R n) (hR n) j (u n)) atTop (𝓝 a)) :
    Tendsto (fun n => ‖localized (R n) (hR n) j (u n) - translateLI (-(centre (R n) j)) a‖)
      atTop (𝓝 0) := by
  have h := tendsto_iff_norm_sub_tendsto_zero.mp ha
  apply h.congr'
  refine .of_forall (fun n => ?_)
  have he : translateLI (centre (R n) j) (translateLI (-(centre (R n) j)) a) = a := by
    rw [translate_add_translate, add_neg_cancel, translate_zero]
  calc
    _ = ‖translateLI (centre (R n) j)
        (localized (R n) (hR n) j (u n) - translateLI (-(centre (R n) j)) a)‖ := by
      rw [map_sub, he]
      rfl
    _ = _ := (translateLI _).norm_map _

theorem sum_defect_tendsto (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (u : ℕ → Domain) (a b : Domain)
    (ha : Tendsto (fun n => localState (R n) (hR n) 0 (u n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => localState (R n) (hR n) 1 (u n)) atTop (𝓝 b)) :
    Tendsto (fun n => ‖u n - (localized (R n) (hR n) 0 (u n) +
      localized (R n) (hR n) 1 (u n))‖) atTop (𝓝 0) := by
  have hfull := reconstruct_of_local_limits R hR hRt u a b ha hb
  have h₀ := local_error_tendsto R hR u 0 a ha
  have h₁ := local_error_tendsto R hR u 1 b hb
  simp only [centre, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_neg] at h₀ h₁
  have hup := hfull.add (h₀.add h₁)
  simp only [zero_add] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact .of_forall (fun _ => norm_nonneg _)
  · refine .of_forall (fun n => ?_)
    calc
      _ ≤ ‖u n - (translateLI (R n • axis) a + translateLI (-(R n • axis)) b)‖ +
          ‖(translateLI (R n • axis) a + translateLI (-(R n • axis)) b) -
            (localized (R n) (hR n) 0 (u n) + localized (R n) (hR n) 1 (u n))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add_left (by
        rw [norm_sub_rev]
        convert norm_add_le
          (localized (R n) (hR n) 0 (u n) - translateLI (R n • axis) a)
          (localized (R n) (hR n) 1 (u n) - translateLI (-(R n • axis)) b) using 1; congr 1; abel) _

theorem difference_profile_tendsto (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (u : ℕ → Domain) (a b : Domain)
    (ha : Tendsto (fun n => localState (R n) (hR n) 0 (u n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => localState (R n) (hR n) 1 (u n)) atTop (𝓝 b)) :
    Tendsto (fun n => ‖localizedDifference (R n) (hR n) (u n) -
      (translateLI (R n • axis) a - translateLI (-(R n • axis)) b)‖) atTop (𝓝 0) := by
  have h₀ := local_error_tendsto R hR u 0 a ha
  have h₁ := local_error_tendsto R hR u 1 b hb
  simp only [centre, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_neg] at h₀ h₁
  have hup := h₀.add h₁
  rw [zero_add] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact .of_forall (fun _ => norm_nonneg _)
  · refine .of_forall (fun n => ?_)
    dsimp only [localizedDifference]
    convert norm_sub_le
      (localized (R n) (hR n) 0 (u n) - translateLI (R n • axis) a)
      (localized (R n) (hR n) 1 (u n) - translateLI (-(R n • axis)) b) using 1; congr 1; abel


theorem overlap_im_zero (u v : Domain) (hu : IsReal u) (hv : IsReal v) :
    (massOverlap u v).im = 0 := by
  change (⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ).im = 0
  rw [MeasureTheory.L2.inner_def]
  change RCLike.im (∫ x, ⟪physical (Fin 3) u x, physical (Fin 3) v x⟫_ℂ) = 0
  rw [← integral_im (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (physical (Fin 3) u) (physical (Fin 3) v))]
  apply integral_eq_zero_of_ae
  filter_upwards [hu, hv] with x hx hy
  change (physical (Fin 3) v x * (starRingEnd ℂ) (physical (Fin 3) u x)).im = 0
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hx, hy,
    mul_zero, zero_mul, neg_zero, add_zero]

theorem localized_isReal (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) (hu : IsReal u) :
    IsReal (localized R hR j u) := by
  filter_upwards [localized_physical R hR j u, hu] with x hx hu
  rw [hx]
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hu, mul_zero, zero_mul, add_zero]

theorem sum_difference_orthogonal (x y : Domain) (hx : massSquared x = (1 / 2 : ℝ))
    (hy : massSquared y = (1 / 2 : ℝ)) (hr : (massOverlap x y).im = 0) :
    massOverlap (x + y) (x - y) = 0 := by
  have hxx : ⟪physical (Fin 3) x, physical (Fin 3) x⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · change (⟪physical (Fin 3) x, physical (Fin 3) x⟫_ℂ).re = (1 / 2 : ℝ)
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm.trans hx
    · change (⟪physical (Fin 3) x, physical (Fin 3) x⟫_ℂ).im = 0
      exact inner_self_im (𝕜 := ℂ) _
  have hyy : ⟪physical (Fin 3) y, physical (Fin 3) y⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · change (⟪physical (Fin 3) y, physical (Fin 3) y⟫_ℂ).re = (1 / 2 : ℝ)
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm.trans hy
    · change (⟪physical (Fin 3) y, physical (Fin 3) y⟫_ℂ).im = 0
      exact inner_self_im (𝕜 := ℂ) _
  have hconj : (starRingEnd ℂ) (⟪physical (Fin 3) x, physical (Fin 3) y⟫_ℂ) =
      ⟪physical (Fin 3) x, physical (Fin 3) y⟫_ℂ := by
    apply Complex.ext
    · rfl
    · change -(massOverlap x y).im = (massOverlap x y).im
      rw [hr, neg_zero]
  change ⟪physical (Fin 3) (x + y), physical (Fin 3) (x - y)⟫_ℂ = 0
  rw [map_add, map_sub, inner_add_left, inner_sub_right, inner_sub_right,
    hxx, hyy, ← inner_conj_symm (physical (Fin 3) y) (physical (Fin 3) x), hconj]
  ring

theorem projectedDifference_mass {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (R : ℝ) (hR : 0 < R) :
    massSquared (projectedDifference r R hR) = massSquared (localizedDifference R hR r.orbital) -
      ‖massOverlap r.orbital (localizedDifference R hR r.orbital)‖ ^ 2 := by
  let c := massOverlap r.orbital (localizedDifference R hR r.orbital)
  have ho : ⟪c • physical (Fin 3) r.orbital, physical (Fin 3) (projectedDifference r R hR)⟫_ℂ = 0 := by
    rw [inner_smul_left]
    change (starRingEnd ℂ) c * massOverlap r.orbital (projectedDifference r R hR) = 0
    rw [projectedDifference_orthogonal, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  simp only [← pow_two, norm_smul, mul_pow, r.physical_norm_sq, mul_one] at h
  have he : c • r.orbital + projectedDifference r R hR = localizedDifference R hR r.orbital := by
    rw [projectedDifference_eq]
    abel
  rw [← map_smul, ← map_add, he] at h
  change massSquared (localizedDifference R hR r.orbital) =
    ‖c‖ ^ 2 + massSquared (projectedDifference r R hR) at h
  change _ = _ - ‖c‖ ^ 2
  linarith only [h]

/-- Physical mass and overlap limits from the actual half-mass partition
and the proved full H¹ sum defect. -/
theorem difference_mass_overlap_limits {s : ℝ} {Z : N → ℝ} {A : ℕ → N → Position}
    (r : ∀ n, GroundReference s Z (A n)) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hr : ∀ n, IsReal (r n).orbital)
    (hm0 : ∀ n, massSquared (localized (R n) (hR n) 0 (r n).orbital) = (1 / 2 : ℝ))
    (hm1 : ∀ n, massSquared (localized (R n) (hR n) 1 (r n).orbital) = (1 / 2 : ℝ))
    (hdef : Tendsto (fun n => ‖(r n).orbital -
      (localized (R n) (hR n) 0 (r n).orbital + localized (R n) (hR n) 1 (r n).orbital)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => massSquared (localizedDifference (R n) (hR n) (r n).orbital)) atTop (𝓝 1) ∧
      Tendsto (fun n => massOverlap (r n).orbital (localizedDifference (R n) (hR n) (r n).orbital))
        atTop (𝓝 0) ∧
      Tendsto (fun n => ‖physical (Fin 3) (projectedDifference (r n) (R n) (hR n))‖) atTop (𝓝 1) := by
  let u (n : ℕ) := (r n).orbital
  let x (n : ℕ) := localized (R n) (hR n) 0 (u n)
  let y (n : ℕ) := localized (R n) (hR n) 1 (u n)
  let w (n : ℕ) := x n - y n
  have hun (n : ℕ) : ‖physical (Fin 3) (u n)‖ = 1 := by
    have h := (r n).normalized
    change ‖physical (Fin 3) (u n)‖ ^ 2 = 1 at h
    nlinarith only [h, norm_nonneg (physical (Fin 3) (u n))]
  have hD : Tendsto (fun n => physical (Fin 3) (u n - (x n + y n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => u n - (x n + y n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdef
    simpa only [map_zero] using (physical (Fin 3)).continuous.continuousAt.tendsto.comp ht
  have hsum : Tendsto (fun n => ‖physical (Fin 3) (x n + y n)‖) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hD.norm)
    · exact .of_forall (fun _ => norm_nonneg _)
    · refine .of_forall (fun n => ?_)
      rw [← hun n]
      change |‖physical (Fin 3) (x n + y n)‖ - ‖physical (Fin 3) (u n)‖| ≤
        ‖physical (Fin 3) (u n - (x n + y n))‖
      rw [(physical (Fin 3)).map_sub (u n) (x n + y n)]
      exact (abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
  have hwMass (n : ℕ) : massSquared (w n) = 2 - ‖physical (Fin 3) (x n + y n)‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℂ (physical (Fin 3) (x n)) (physical (Fin 3) (y n))
    simp only [← pow_two] at h
    rw [← map_add, ← map_sub] at h
    change ‖physical (Fin 3) (x n + y n)‖ ^ 2 + massSquared (w n) =
      2 * (massSquared (x n) + massSquared (y n)) at h
    rw [hm0 n, hm1 n] at h
    linarith only [h]
  have hwMassT : Tendsto (fun n => massSquared (w n)) atTop (𝓝 1) := by
    have h := (hsum.pow 2).const_sub 2
    norm_num only [one_pow, sub_self, sub_zero] at h
    exact h.congr' (.of_forall (fun n => (hwMass n).symm))
  have hwn : Tendsto (fun n => ‖physical (Fin 3) (w n)‖) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hwMassT
    rw [Real.sqrt_one] at h
    exact h.congr' (.of_forall (fun n => Real.sqrt_sq (norm_nonneg _)))
  have hsw (n : ℕ) : massOverlap (x n + y n) (w n) = 0 :=
    sum_difference_orthogonal (x n) (y n) (hm0 n) (hm1 n)
      (overlap_im_zero _ _ (localized_isReal _ _ _ _ (hr n)) (localized_isReal _ _ _ _ (hr n)))
  have hc (n : ℕ) : massOverlap (u n) (w n) = massOverlap (u n - (x n + y n)) (w n) := by
    change ⟪physical (Fin 3) (u n), physical (Fin 3) (w n)⟫_ℂ =
      ⟪physical (Fin 3) (u n - (x n + y n)), physical (Fin 3) (w n)⟫_ℂ
    rw [(physical (Fin 3)).map_sub (u n) (x n + y n), inner_sub_left]
    change _ = _ - massOverlap (x n + y n) (w n)
    rw [hsw, sub_zero]
  have hcT : Tendsto (fun n => massOverlap (u n) (w n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hup : Tendsto (fun n => ‖physical (Fin 3) (u n - (x n + y n))‖ * ‖physical (Fin 3) (w n)‖)
        atTop (𝓝 0) := by simpa only [norm_zero, zero_mul] using hD.norm.mul hwn
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · exact .of_forall (fun _ => norm_nonneg _)
    · exact .of_forall (fun n => by
        rw [hc]
        change ‖⟪physical (Fin 3) (u n - (x n + y n)), physical (Fin 3) (w n)⟫_ℂ‖ ≤ _
        exact norm_inner_le_norm _ _)
  have hpMass : Tendsto (fun n => massSquared (projectedDifference (r n) (R n) (hR n))) atTop (𝓝 1) := by
    have h := hwMassT.sub (hcT.norm.pow 2)
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at h
    exact h.congr' (.of_forall (fun n => (projectedDifference_mass (r n) (R n) (hR n)).symm))
  refine ⟨hwMassT, hcT, ?_⟩
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hpMass
  rw [Real.sqrt_one] at h
  exact h.congr' (.of_forall (fun n => Real.sqrt_sq (norm_nonneg _)))


/-- Projection and normalization produce an actual unit virtual state with
positive energy excess tending to zero, and preserve the strong H¹ minus
profile. All norms, orthogonality and energies are the physical ones. -/
theorem normalized_low_mode_limits (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (A : ℕ → N → Position)
    (r : ∀ n, GroundReference s Z (A n)) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRt : Tendsto R atTop atTop) (hr : ∀ n, IsReal (r n).orbital)
    (hm0 : ∀ n, massSquared (localized (R n) (hR n) 0 (r n).orbital) = (1 / 2 : ℝ))
    (hm1 : ∀ n, massSquared (localized (R n) (hR n) 1 (r n).orbital) = (1 / 2 : ℝ))
    (a b : Domain)
    (ha : Tendsto (fun n => localState (R n) (hR n) 0 (r n).orbital) atTop (𝓝 a))
    (hb : Tendsto (fun n => localState (R n) (hR n) 1 (r n).orbital) atTop (𝓝 b)) :
    (∀ᶠ n in atTop, massSquared (normalizedMode (r n) (R n) (hR n)) = 1 ∧
      massOverlap (r n).orbital (normalizedMode (r n) (R n) (hR n)) = 0 ∧
      0 < excess (r n) (normalizedMode (r n) (R n) (hR n))) ∧
    Tendsto (fun n => excess (r n) (normalizedMode (r n) (R n) (hR n))) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖normalizedMode (r n) (R n) (hR n) -
      (translateLI (R n • axis) a - translateLI (-(R n • axis)) b)‖) atTop (𝓝 0) := by
  let u (n : ℕ) := (r n).orbital
  let w (n : ℕ) := localizedDifference (R n) (hR n) (u n)
  let v (n : ℕ) := projectedDifference (r n) (R n) (hR n)
  let c (n : ℕ) := massOverlap (u n) (w n)
  let t (n : ℕ) := translateLI (R n • axis) a - translateLI (-(R n • axis)) b
  have hdef := sum_defect_tendsto R hR hRt u a b ha hb
  obtain ⟨_, hc, hvn⟩ := difference_mass_overlap_limits r R hR hr hm0 hm1 hdef
  have hwt : Tendsto (fun n => ‖w n - t n‖) atTop (𝓝 0) := difference_profile_tendsto R hR u a b ha hb
  obtain ⟨K, hK, hKu⟩ := HFGroundContinuity.uniform_nonpositive_form_bound s hs Z hZ
  have huBound (n : ℕ) : ‖u n‖ ≤ Real.sqrt K := by
    have hq : coulombForm s Z (A n) (u n) (u n) ≤ 0 := by
      rw [(r n).equation, massForm_diagonal, (r n).normalized, mul_one]
      exact (r n).energy_neg.le
    have h := hKu (A n) (u n) (r n).normalized hq
    calc
      _ = Real.sqrt (‖u n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt h
  have hvw : Tendsto (fun n => ‖v n - w n‖) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => ‖c n‖ * Real.sqrt K) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_mul] using hc.norm.mul_const (Real.sqrt K)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · exact .of_forall (fun _ => norm_nonneg _)
    · refine .of_forall (fun n => ?_)
      have he : v n - w n = -(c n • u n) := by
        dsimp only [v]
        rw [projectedDifference_eq]
        change w n - c n • u n - w n = _
        abel
      rw [he, norm_neg, norm_smul]
      exact mul_le_mul_of_nonneg_left (huBound n) (norm_nonneg _)
  have hvt : Tendsto (fun n => ‖v n - t n‖) atTop (𝓝 0) := by
    have hup := hvw.add hwt
    rw [zero_add] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (.of_forall (fun _ => norm_nonneg _)) (.of_forall (fun n => norm_sub_le_norm_sub_add_norm_sub _ _ _))
  have htBound (n : ℕ) : ‖t n‖ ≤ ‖a‖ + ‖b‖ := by
    exact (norm_sub_le _ _).trans (by rw [(translateLI _).norm_map, (translateLI _).norm_map])
  have hvBound : ∀ᶠ n in atTop, ‖v n‖ ≤ 1 + (‖a‖ + ‖b‖) := by
    filter_upwards [hvt.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    calc
      ‖v n‖ = ‖v n - t n + t n‖ := by rw [sub_add_cancel]
      _ ≤ ‖v n - t n‖ + ‖t n‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hn.le (htBound n)
  have hi : Tendsto (fun n => ‖physical (Fin 3) (v n)‖⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hvn.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hscl : Tendsto (fun n => ‖physical (Fin 3) (v n)‖⁻¹ - 1) atTop (𝓝 0) := by
    simpa only [sub_self] using hi.sub_const 1
  have hnormerr : Tendsto (fun n => ‖normalizedMode (r n) (R n) (hR n) - v n‖) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => ‖‖physical (Fin 3) (v n)‖⁻¹ - 1‖ * (1 + (‖a‖ + ‖b‖))) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_mul] using hscl.norm.mul_const (1 + (‖a‖ + ‖b‖))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · exact .of_forall (fun _ => norm_nonneg _)
    · filter_upwards [hvBound] with n hn
      have he : normalizedMode (r n) (R n) (hR n) - v n =
          (‖physical (Fin 3) (v n)‖⁻¹ - 1 : ℝ) • v n := by
        simp only [normalizedMode, v, sub_smul, one_smul]
      rw [he, norm_smul]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have hψt : Tendsto (fun n => ‖normalizedMode (r n) (R n) (hR n) - t n‖) atTop (𝓝 0) := by
    have hup := hnormerr.add hvt
    rw [zero_add] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (.of_forall (fun _ => norm_nonneg _)) (.of_forall (fun n => norm_sub_le_norm_sub_add_norm_sub _ _ _))
  have hew : Tendsto (fun n => excess (r n) (w n)) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => 6 * s * (HFClusterSeparation.derivativeBound / R n) ^ 2) atTop (𝓝 0) := by
      have h := (((tendsto_inv_atTop_zero.comp hRt).const_mul HFClusterSeparation.derivativeBound).pow 2).const_mul (6 * s)
      simpa only [div_eq_mul_inv, mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (.of_forall (fun n => excess_nonneg (r n) _))
      (.of_forall (fun n => localizedDifference_excess_bound hs (r n) (R n) (hR n)))
  have heψ : Tendsto (fun n => excess (r n) (normalizedMode (r n) (R n) (hR n))) atTop (𝓝 0) := by
    have h := (hi.pow 2).mul hew
    simpa only [one_pow, one_mul, normalizedMode_excess, v, w] using h
  refine ⟨?_, heψ, hψt⟩
  filter_upwards [hvn.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have hne : physical (Fin 3) (projectedDifference (r n) (R n) (hR n)) ≠ 0 := norm_pos_iff.mp hn
  have hm := normalizedMode_mass (r n) (R n) (hR n) hne
  have ho := normalizedMode_orthogonal (r n) (R n) (hR n)
  let G := (r n).gapOfSimple hs hZ hpos (HFActualGround.groundReference_isSimple hs hZ (r n))
  have hg := G.bound (normalizedMode (r n) (R n) (hR n)) ho
  change G.value * massSquared (normalizedMode (r n) (R n) (hR n)) ≤
    excess (r n) (normalizedMode (r n) (R n) (hR n)) at hg
  rw [hm, mul_one] at hg
  exact ⟨hm, ho, G.positive.trans_le hg⟩


def paperCharges : Fin 1 ⊕ Fin 3 → ℝ :=
  charges (fun _ : Fin 1 => 2) HFTrimerBalance.unitCharges

theorem paperCharges_nonnegative : ∀ j, 0 ≤ paperCharges j := by
  intro j
  cases j <;> norm_num [paperCharges, charges, HFTrimerBalance.unitCharges]

theorem paperCharges_positive : ∃ j, 0 < paperCharges j :=
  ⟨Sum.inl 0, by norm_num [paperCharges, charges]⟩

def paperGeometry (R r : ℝ) : Fin 1 ⊕ Fin 3 → Position :=
  positions R (fun _ : Fin 1 => 0) (HFTrimerBalance.paperTrimerPositions r)

def paperReference (s : ℝ) (hs : 0 < s) (R r : ℝ) : GroundReference s paperCharges (paperGeometry R r) :=
  positiveReference s hs paperCharges paperCharges_nonnegative (paperGeometry R r) paperCharges_positive

theorem paperReference_orbital (s : ℝ) (hs : 0 < s) (R r : ℝ) :
    (paperReference s hs R r).orbital = paperGround s hs R r := rfl

def paperMode (s : ℝ) (hs : 0 < s) (R r : ℝ) (hR : 0 < R) : Domain :=
  normalizedMode (paperReference s hs R r) R hR

def limitCoupling (s : ℝ) (hs : 0 < s) (r : ℝ) : ℝ :=
  (HFCoulombSeparation.selfEnergy (leftProfile s hs) +
    HFCoulombSeparation.selfEnergy (rightProfile s hs r)) / 4

theorem limitCoupling_positive (s : ℝ) (hs : 0 < s) (r : ℝ) :
    0 < limitCoupling s hs r := by
  apply HFCoulombMixing.mixed_limit_positive
  · have hm : massSquared (leftProfile s hs) = 1 :=
      (positiveReference s hs (fun _ : Fin 1 => 2) (fun _ => by norm_num)
        (fun _ => 0) ⟨0, by norm_num⟩).normalized
    intro hz
    simp only [hz, massSquared, map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_ne_one] at hm
  · have hm : massSquared (rightProfile s hs r) = 1 :=
      (positiveReference s hs HFTrimerBalance.unitCharges (fun _ => by norm_num [HFTrimerBalance.unitCharges])
        (HFTrimerBalance.paperTrimerPositions r) ⟨0, by norm_num [HFTrimerBalance.unitCharges]⟩).normalized
    intro hz
    simp only [hz, massSquared, map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_ne_one] at hm

theorem translated_half_sum (x y : Position) (a b : Domain) :
    translateLI x ((Real.sqrt (1 / 2) : ℂ) • a) + translateLI y ((Real.sqrt (1 / 2) : ℂ) • b) =
      HFCoulombMixing.mixedPlus (HFTranslation.translate (Fin 3) x a) (HFTranslation.translate (Fin 3) y b) := by
  rw [map_smul, map_smul, ← smul_add, Complex.coe_smul]
  have hs : Real.sqrt (1 / 2) = HFCoulombMixing.halfAmplitude := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div]
    rfl
  rw [hs]
  rfl

theorem translated_half_difference (x y : Position) (a b : Domain) :
    translateLI x ((Real.sqrt (1 / 2) : ℂ) • a) - translateLI y ((Real.sqrt (1 / 2) : ℂ) • b) =
      HFCoulombMixing.mixedMinus (HFTranslation.translate (Fin 3) x a) (HFTranslation.translate (Fin 3) y b) := by
  rw [map_smul, map_smul, ← smul_sub, Complex.coe_smul]
  have hs : Real.sqrt (1 / 2) = HFCoulombMixing.halfAmplitude := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div]
    rfl
  rw [hs]
  rfl

/-- The actual original Coulomb family has normalized virtual trial modes
whose strictly positive true excitation energies tend to zero while the
actual Coulomb coupling tends to a strictly positive limit. Every spectral,
localization, normalization and coupling premise is discharged. -/
theorem exists_actual_resonant_trial_family (s : ℝ) (hs : 0 < s) :
    ∃ (R r : ℕ → ℝ) (rStar : ℝ) (hR : ∀ n, 0 < R n),
      Tendsto R atTop atTop ∧ 0 < rStar ∧ Tendsto r atTop (𝓝 rStar) ∧ (∀ n, 0 < r n) ∧
      HFTrimerBalance.paperTrimerEnergy s hs rStar = HFOneBodyDilation.atomicEnergy s hs 2 (by norm_num) ∧
      (∀ n, massSquared (paperMode s hs (R n) (r n) (hR n)) = 1 ∧
        massOverlap (paperGround s hs (R n) (r n)) (paperMode s hs (R n) (r n) (hR n)) = 0 ∧
        0 < excess (paperReference s hs (R n) (r n)) (paperMode s hs (R n) (r n) (hR n))) ∧
      Tendsto (fun n => excess (paperReference s hs (R n) (r n))
        (paperMode s hs (R n) (r n) (hR n))) atTop (𝓝 0) ∧
      0 < limitCoupling s hs rStar ∧
      Tendsto (fun n => HFCoulombMixing.coupling (paperGround s hs (R n) (r n))
        (paperMode s hs (R n) (r n) (hR n))) atTop (𝓝 (limitCoupling s hs rStar)) := by
  obtain ⟨R, r, rStar, hR, hRt, hrs, hrt, hrp, he, hh, hla, hlb⟩ := exists_actual_local_profiles s hs
  let ref (n : ℕ) := paperReference s hs (R n) (r n)
  have hrReal (n : ℕ) : IsReal (ref n).orbital :=
    (positiveReference_nonnegative s hs paperCharges paperCharges_nonnegative
      (paperGeometry (R n) (r n)) paperCharges_positive).mono (fun _ h => h.1)
  have hm0 (n : ℕ) : massSquared (localized (R n) (hR n) 0 (ref n).orbital) = (1 / 2 : ℝ) := by
    have h := positiveReference_local_mass s hs paperCharges paperCharges_nonnegative
      (paperGeometry (R n) (r n)) paperCharges_positive (R n) (hR n) 0
    rw [localState_mass] at h
    exact h.trans (hh n)
  have hm1 (n : ℕ) : massSquared (localized (R n) (hR n) 1 (ref n).orbital) = (1 / 2 : ℝ) := by
    have h := localized_mass_sum (R n) (hR n) (ref n).orbital
    rw [Fin.sum_univ_two, (ref n).normalized, hm0 n] at h
    linarith only [h]
  obtain ⟨hunit, hexc, hminus⟩ := normalized_low_mode_limits s hs paperCharges paperCharges_nonnegative
    paperCharges_positive (fun n => paperGeometry (R n) (r n)) ref R hR hRt hrReal hm0 hm1
    ((Real.sqrt (1 / 2) : ℂ) • leftProfile s hs) ((Real.sqrt (1 / 2) : ℂ) • rightProfile s hs rStar) hla hlb
  have hplus := reconstruct_of_local_limits R hR hRt (fun n => paperGround s hs (R n) (r n))
    ((Real.sqrt (1 / 2) : ℂ) • leftProfile s hs) ((Real.sqrt (1 / 2) : ℂ) • rightProfile s hs rStar) hla hlb
  have hp : Tendsto (fun n => ‖paperGround s hs (R n) (r n) -
      HFCoulombMixing.mixedPlus (HFTranslation.translate (Fin 3) (R n • axis) (leftProfile s hs))
        (HFTranslation.translate (Fin 3) (-(R n • axis)) (rightProfile s hs rStar))‖) atTop (𝓝 0) := by
    exact hplus.congr' (.of_forall (fun n => congrArg
      (fun z : Domain => ‖paperGround s hs (R n) (r n) - z‖)
      (translated_half_sum (R n • axis) (-(R n • axis)) (leftProfile s hs) (rightProfile s hs rStar))))
  have hm : Tendsto (fun n => ‖paperMode s hs (R n) (r n) (hR n) -
      HFCoulombMixing.mixedMinus (HFTranslation.translate (Fin 3) (R n • axis) (leftProfile s hs))
        (HFTranslation.translate (Fin 3) (-(R n • axis)) (rightProfile s hs rStar))‖) atTop (𝓝 0) := by
    exact hminus.congr' (.of_forall (fun n => congrArg
      (fun z : Domain => ‖paperMode s hs (R n) (r n) (hR n) - z‖)
      (translated_half_difference (R n • axis) (-(R n • axis)) (leftProfile s hs) (rightProfile s hs rStar))))
  have hsep : Tendsto (fun n => ‖R n • axis - (-(R n • axis))‖) atTop atTop := by
    have h := hRt.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    apply h.congr'
    refine .of_forall (fun n => ?_)
    have he : R n • axis - (-(R n • axis)) = (2 * R n) • axis := by module
    dsimp only
    rw [he, norm_smul, show ‖axis‖ = (1 : ℝ) by simp [axis, coordinate], mul_one,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (hR n).le)]
  have hleft : IsReal (leftProfile s hs) :=
    (positiveReference_nonnegative s hs (fun _ : Fin 1 => 2) (fun _ => by norm_num)
      (fun _ => 0) ⟨0, by norm_num⟩).mono (fun _ h => h.1)
  have hright : IsReal (rightProfile s hs rStar) :=
    (positiveReference_nonnegative s hs HFTrimerBalance.unitCharges
      (fun _ => by norm_num [HFTrimerBalance.unitCharges]) (HFTrimerBalance.paperTrimerPositions rStar)
      ⟨0, by norm_num [HFTrimerBalance.unitCharges]⟩).mono (fun _ h => h.1)
  have hc := HFCoulombMixing.actual_profile_coupling_tendsto (leftProfile s hs) (rightProfile s hs rStar)
    hleft hright (fun n => R n • axis) (fun n => -(R n • axis)) hsep
    (fun n => paperGround s hs (R n) (r n)) (fun n => paperMode s hs (R n) (r n) (hR n)) hp hm
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hunit
  refine ⟨fun n => R (n + n₀), fun n => r (n + n₀), rStar, fun n => hR (n + n₀),
    hRt.comp (tendsto_add_atTop_nat n₀), hrs, hrt.comp (tendsto_add_atTop_nat n₀),
    fun n => hrp (n + n₀), he, ?_, hexc.comp (tendsto_add_atTop_nat n₀),
    limitCoupling_positive s hs rStar, hc.comp (tendsto_add_atTop_nat n₀)⟩
  intro n
  exact hn₀ (n + n₀) (Nat.le_add_left _ _)

end Research.HFClusterLowMode
