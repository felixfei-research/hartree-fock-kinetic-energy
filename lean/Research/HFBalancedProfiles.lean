import Research.HFBalancedCluster

/-!
# Actual nonnegative cluster ground profiles

The reference states and spectral gaps are constructed in the continuous
Coulomb model.  The local energy estimates use its explicit IMS partition.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFBalancedProfiles

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFTrimerBalance Research.HFGroundGeometry
open Research.HFOneBodyDilation Research.HFBalancedCluster Research.HFVirtualSpace
open Research.HFCoulombReal Research.HFCoulombSimplicity Research.HFDiamagnetic
open scoped Topology BigOperators InnerProductSpace

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

variable {N M : Type*} [Fintype N] [Fintype M]

/-- A fixed nonnegative representative of the actual normalized ground line. -/
def positiveReference (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) : GroundReference s Z A := by
  let r := actualGround s hs Z hZ A hpos
  exact {
    orbital := modulusDomain (Fin 3) r.orbital
    energy := r.energy
    energy_neg := r.energy_neg
    normalized := (HFCoulombPositivity.modulus_massSquared r.orbital).trans r.normalized
    equation := modulus_weak_eigenstate s r.energy hs.le Z A r.lower r.orbital r.equation
    lower := r.lower }

theorem positiveReference_nonnegative (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    Nonnegative (positiveReference s hs Z hZ A hpos).orbital :=
  modulusDomain_nonnegative (Fin 3) _

theorem nonnegative_overlap (u v : Domain) (hu : Nonnegative u) (hv : Nonnegative v) :
    (massOverlap u v).im = 0 ∧ 0 ≤ (massOverlap u v).re := by
  change (⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ).im = 0 ∧
    0 ≤ (⟪physical (Fin 3) u, physical (Fin 3) v⟫_ℂ).re
  rw [MeasureTheory.L2.inner_def]
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (physical (Fin 3) u) (physical (Fin 3) v)
  constructor
  · change RCLike.im (∫ x, ⟪physical (Fin 3) u x, physical (Fin 3) v x⟫_ℂ) = 0
    rw [← integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hu, hv] with x hx hy
    change (physical (Fin 3) v x * (starRingEnd ℂ) (physical (Fin 3) u x)).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hx.1, hy.1, mul_zero, zero_mul, neg_zero, add_zero]
  · change 0 ≤ RCLike.re (∫ x, ⟪physical (Fin 3) u x, physical (Fin 3) v x⟫_ℂ)
    rw [← integral_re hi]
    apply integral_nonneg_of_ae
    filter_upwards [hu, hv] with x hx hy
    change 0 ≤ (physical (Fin 3) v x * (starRingEnd ℂ) (physical (Fin 3) u x)).re
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hx.1, hy.1, mul_zero, zero_mul, neg_zero, sub_zero] using mul_nonneg hy.2 hx.2

/-- Vanishing actual isolated-cluster energy excess forces strong H¹
convergence. Nonnegativity fixes the complex phase; the mass determines the
coefficient. The physical ground and gap are not supplied assumptions. -/
theorem tendsto_profile_of_excess (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j)
    (u : ℕ → Domain) (hu : ∀ n, Nonnegative (u n)) (m : ℝ)
    (hm : Tendsto (fun n => massSquared (u n)) atTop (𝓝 m))
    (he : Tendsto (fun n => coulombForm s Z A (u n) (u n) -
      groundEnergy s hs Z hZ A hpos * massSquared (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 ((Real.sqrt m : ℂ) • (positiveReference s hs Z hZ A hpos).orbital)) := by
  let r := positiveReference s hs Z hZ A hpos
  let G : r.OrthogonalGap := r.gapOfSimple hs hZ hpos (HFActualGround.groundReference_isSimple hs hZ r)
  let v : ℕ → r.Virtual hs hZ G := fun n => r.virtualCoordinate hs hZ G (u n)
  let a : ℕ → ℂ := fun n => massOverlap r.orbital (u n)
  have hn (n : ℕ) : ‖v n‖ ^ 2 = coulombForm s Z A (u n) (u n) -
      groundEnergy s hs Z hZ A hpos * massSquared (u n) := by
    have h := r.oneBody_decomposition hs hZ G (u n)
    rw [reference_energy_eq s hs Z hZ A hpos r] at h
    change coulombForm s Z A (u n) (u n) =
      groundEnergy s hs Z hZ A hpos * massSquared (u n) + ‖v n‖ ^ 2 at h
    linarith only [h]
  have hvSq : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 0) := he.congr' (.of_forall (fun n => (hn n).symm))
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hvSq
    rw [Real.sqrt_zero] at h
    exact h.congr' (.of_forall (fun n => Real.sqrt_sq (norm_nonneg (v n))))
  have hj : Tendsto (fun n => r.virtualToL2 hs hZ G (v n)) atTop (𝓝 0) := by
    simpa only [map_zero] using (r.virtualToL2 hs hZ G).continuous.continuousAt.tendsto.comp hv
  have hmass (n : ℕ) : ‖a n‖ ^ 2 = massSquared (u n) - ‖r.virtualToL2 hs hZ G (v n)‖ ^ 2 := by
    have h := r.affineOrbital_mass hs hZ G (a n) (v n)
    rw [← r.every_orbital_decomposes hs hZ G (u n)] at h
    exact eq_sub_of_add_eq h.symm
  have haSq : Tendsto (fun n => ‖a n‖ ^ 2) atTop (𝓝 m) := by
    have h := hm.sub (hj.norm.pow 2)
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at h
    exact h.congr' (.of_forall (fun n => (hmass n).symm))
  have haNorm : Tendsto (fun n => ‖a n‖) atTop (𝓝 (Real.sqrt m)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp haSq
    exact h.congr' (.of_forall (fun n => Real.sqrt_sq (norm_nonneg (a n))))
  have hae (n : ℕ) : a n = (‖a n‖ : ℂ) := by
    have hp := nonnegative_overlap r.orbital (u n) (positiveReference_nonnegative s hs Z hZ A hpos) (hu n)
    have hre : a n = ((a n).re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hp.1
    rw [hre, Complex.norm_real, Real.norm_of_nonneg hp.2]
  have ha : Tendsto a atTop (𝓝 (Real.sqrt m : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp haNorm
    exact h.congr' (.of_forall (fun n => (hae n).symm))
  have hvH : Tendsto (fun n => r.virtualToH1 hs hZ G (v n)) atTop (𝓝 0) := by
    simpa only [map_zero] using (r.virtualToH1 hs hZ G).continuous.continuousAt.tendsto.comp hv
  have h := (ha.smul_const r.orbital).add hvH
  rw [add_zero] at h
  exact h.congr' (.of_forall (fun n => (r.every_orbital_decomposes hs hZ G (u n)).symm))

/-- A compact sequence of actual finite-separation half-mass geometries.
All states in this family are grounds of the original four Coulomb nuclei. -/
theorem exists_half_mass_sequence (s : ℝ) (hs : 0 < s) :
    ∃ (R r : ℕ → ℝ) (rStar : ℝ),
      (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧ 0 < rStar ∧
      Tendsto r atTop (𝓝 rStar) ∧ (∀ n, 0 < r n) ∧
      ∀ n, paperLeftMass s hs (R n) (r n) = (1 / 2 : ℝ) := by
  obtain ⟨rSmall, rLarge, R₀, hrs, hrl, hR₀, hh⟩ := exists_actual_half_mass_family s hs
  have he (n : ℕ) : ∃ r : ℝ, 0 < r ∧ r ∈ Icc rSmall rLarge ∧
      paperLeftMass s hs ((n : ℝ) + R₀) r = (1 / 2 : ℝ) :=
    hh _ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  choose r hrp hri hrh using he
  obtain ⟨rStar, hrsI, k, hk, hkt⟩ := isCompact_Icc.tendsto_subseq hri
  refine ⟨fun n => (k n : ℝ) + R₀, fun n => r (k n), rStar, ?_, ?_,
    hrs.trans_le hrsI.1, hkt, fun n => hrp (k n), fun n => hrh (k n)⟩
  · intro n
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hR₀
  · exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).comp hk.tendsto_atTop


/-- The true localized states, expressed in the fixed local coordinates of
each cluster. -/
def localState (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) : Domain :=
  HFTranslation.translate (Fin 3) (if j = 0 then -(R • axis) else R • axis)
    (localized R hR j u)

theorem localState_mass (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) :
    massSquared (localState R hR j u) = massSquared (localized R hR j u) :=
  HFTranslation.massSquared_translate _ _

theorem localState_nonnegative (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain)
    (hu : Nonnegative u) : Nonnegative (localState R hR j u) := by
  have hcut (x : Position) : 0 ≤ cutoff R j x := by
    have hp : 0 ≤ (Real.pi / 2) * Real.smoothTransition (firstCoordinate x / R + 1 / 2) :=
      mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    have hq : (Real.pi / 2) * Real.smoothTransition (firstCoordinate x / R + 1 / 2) ≤ Real.pi / 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _)
        (show 0 ≤ Real.pi / 2 by positivity)
    fin_cases j
    · exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hq
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hp (hq.trans (by linarith [Real.pi_pos]))
  have hloc : Nonnegative (localized R hR j u) := by
    filter_upwards [localized_physical R hR j u, hu] with x hx hu
    rw [hx]
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, hu.1, mul_zero, zero_mul, add_zero, sub_zero]
    exact ⟨trivial, mul_nonneg (hcut x) hu.2⟩
  have htrans := (measurePreserving_add_left volume
    (if j = 0 then -(R • axis) else R • axis)).quasiMeasurePreserving.ae hloc
  unfold localState
  filter_upwards [HFTranslation.translate_physical_ae (Fin 3)
    (if j = 0 then -(R • axis) else R • axis) (localized R hR j u), htrans] with x hx hn
  rw [hx]
  exact hn

/-- The sum of the two actual isolated forms after localization differs
from the full two-cluster form by a proved vanishing error. -/
theorem local_energy_sum_le (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4)
    (u : Domain) :
    coulombForm s ZA A (localState R hR 0 u) (localState R hR 0 u) +
      coulombForm s ZB B (localState R hR 1 u) (localState R hR 1 u) ≤
        coulombForm s (charges ZA ZB) (positions R A B) u u +
          ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
            3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2) * massSquared u := by
  have hm : massSquared (localized R hR 0 u) + massSquared (localized R hR 1 u) = massSquared u := by
    simpa only [Fin.sum_univ_two] using localized_mass_sum R hR u
  have hm0 : massSquared (localized R hR 0 u) ≤ massSquared u := by
    linarith only [hm, massSquared_nonneg (localized R hR 1 u)]
  have hm1 : massSquared (localized R hR 1 u) ≤ massSquared u := by
    linarith only [hm, massSquared_nonneg (localized R hR 0 u)]
  have hQA : 0 ≤ ∑ j, ZA j := Finset.sum_nonneg (fun j _ => hZA j)
  have hQB : 0 ≤ ∑ j, ZB j := Finset.sum_nonneg (fun j _ => hZB j)
  have hcB : (∑ j : M, ZB j * ∫ x, nuclearDensity (R • axis + B j) (localized R hR 0 u) x) ≤
      (4 / R) * (∑ j, ZB j) * massSquared u := by
    calc
      _ ≤ ∑ j : M, ZB j * ((4 / R) * massSquared (localized R hR 0 u)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross_nuclear_bound hR 0 (B j) (hB j) u) (hZB j)
      _ = (4 / R) * (∑ j, ZB j) * massSquared (localized R hR 0 u) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm0 (mul_nonneg (by positivity) hQB)
  have hcA : (∑ j : N, ZA j * ∫ x, nuclearDensity (-(R • axis) + A j) (localized R hR 1 u) x) ≤
      (4 / R) * (∑ j, ZA j) * massSquared u := by
    calc
      _ ≤ ∑ j : N, ZA j * ((4 / R) * massSquared (localized R hR 1 u)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross_nuclear_bound hR 1 (A j) (hA j) u) (hZA j)
      _ = (4 / R) * (∑ j, ZA j) * massSquared (localized R hR 1 u) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm1 (mul_nonneg (by positivity) hQA)
  have el := energy_split_left R s ZA ZB A B (localized R hR 0 u)
  have er := energy_split_right R s ZA ZB A B (localized R hR 1 u)
  have he := localized_energy_sum R hR s (charges ZA ZB) (positions R A B) u
  rw [Fin.sum_univ_two] at he
  have herr := mul_le_mul_of_nonneg_left (imsError_bound R hR u) (show 0 ≤ s / 2 by positivity)
  simp only [localState, Fin.isValue, ↓reduceIte]
  rw [HFTranslation.coulombForm_translate, HFTranslation.coulombForm_translate]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
  linarith only [el, er, hcB, hcA, he, herr]

/-- Quantitative actual isolated energy excesses for any normalized state
whose energy is at most both isolated bottoms. In particular the constructed
two-cluster ground satisfies these premises by the actual variational theorem. -/
theorem local_excess_bounds (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4)
    (u : Domain) (hm : massSquared u = 1)
    (he : coulombForm s (charges ZA ZB) (positions R A B) u u ≤
      min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB)) :
    let err := (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2
    (coulombForm s ZA A (localState R hR 0 u) (localState R hR 0 u) -
      groundEnergy s hs ZA hZA A hposA * massSquared (localState R hR 0 u) ≤ err) ∧
    (coulombForm s ZB B (localState R hR 1 u) (localState R hR 1 u) -
      groundEnergy s hs ZB hZB B hposB * massSquared (localState R hR 1 u) ≤ err) := by
  dsimp only
  have hsum := local_energy_sum_le s hs ZA ZB hZA hZB A B R hR hA hB u
  rw [hm, mul_one] at hsum
  have hmass : massSquared (localState R hR 0 u) + massSquared (localState R hR 1 u) = 1 := by
    simp only [localState_mass]
    simpa only [Fin.sum_univ_two, hm] using localized_mass_sum R hR u
  have hla := groundEnergy_lower_bound s hs ZA hZA A hposA (localState R hR 0 u)
  have hlb := groundEnergy_lower_bound s hs ZB hZB B hposB (localState R hR 1 u)
  have hm0 := massSquared_nonneg (localState R hR 0 u)
  have hm1 := massSquared_nonneg (localState R hR 1 u)
  have hmin0 := mul_le_mul_of_nonneg_right
    (min_le_left (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB)) hm0
  have hmin1 := mul_le_mul_of_nonneg_right
    (min_le_right (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB)) hm1
  have hminmass := congrArg (fun t : ℝ =>
    min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB B hposB) * t) hmass
  constructor <;> linarith only [hsum, hla, hlb, he, hmin0, hmin1, hminmass]

/-- The localized H¹ norm is uniformly bounded for separations at least one.
This follows directly from actual full-domain IMS and its computed error. -/
theorem localState_norm_bound (R : ℝ) (hR : 0 < R) (hR1 : 1 ≤ R) (j : Fin 2) (u : Domain) :
    ‖localState R hR j u‖ ^ 2 ≤
      (1 + 6 * HFClusterSeparation.derivativeBound ^ 2) * ‖u‖ ^ 2 := by
  rw [localState, HFTranslation.translate_norm, formDomain_norm_identity]
  have hmass := localized_mass_sum R hR u
  have hgrad := localized_gradient_sum R hR u
  have hm := Finset.single_le_sum (fun k _ => massSquared_nonneg (localized R hR k u)) (Finset.mem_univ j)
  have hg := Finset.single_le_sum (fun k _ => gradientSquared_nonneg (localized R hR k u)) (Finset.mem_univ j)
  rw [hmass] at hm
  rw [hgrad] at hg
  have herr := imsError_bound R hR u
  have hd : HFClusterSeparation.derivativeBound / R ≤ HFClusterSeparation.derivativeBound := by
    apply (div_le_iff₀ hR).mpr
    nlinarith only [hR1, HFClusterSeparation.derivativeBound_pos]
  have hdsq := pow_le_pow_left₀ (div_nonneg HFClusterSeparation.derivativeBound_pos.le hR.le) hd 2
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdsq (by norm_num : (0 : ℝ) ≤ 6))
    (massSquared_nonneg u)
  rw [formDomain_norm_identity]
  nlinarith only [hm, hg, herr, hbound, gradientSquared_nonneg u,
    sq_nonneg HFClusterSeparation.derivativeBound]


theorem positiveReference_energy (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    coulombForm s Z A (positiveReference s hs Z hZ A hpos).orbital
      (positiveReference s hs Z hZ A hpos).orbital = groundEnergy s hs Z hZ A hpos := by
  let r := positiveReference s hs Z hZ A hpos
  have h := r.equation r.orbital
  rw [massForm_diagonal, r.normalized, mul_one, reference_energy_eq s hs Z hZ A hpos r] at h
  exact h

theorem positiveReference_local_mass (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (A : N → Position) (hpos : ∃ j, 0 < Z j)
    (R : ℝ) (hR : 0 < R) (j : Fin 2) :
    massSquared (localState R hR j (positiveReference s hs Z hZ A hpos).orbital) =
      groundLocalMass s hs Z hZ hpos R j A := by
  rw [localState_mass, groundLocalMass_eq s hs Z hZ hpos R hR]
  simp only [massSquared, physical_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [localized_physical R hR j (positiveReference s hs Z hZ A hpos).orbital,
    localized_physical R hR j (groundOrbital s hs Z hZ A hpos),
    modulusDomain_physical (Fin 3) (groundOrbital s hs Z hZ A hpos)] with x hp hu hm
  change physical (Fin 3) (positiveReference s hs Z hZ A hpos).orbital x =
    (‖physical (Fin 3) (groundOrbital s hs Z hZ A hpos) x‖ : ℂ) at hm
  rw [hp, hu, norm_smul, norm_smul, hm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private theorem varying_radius_bounds (A : N → Position) (B : M → Position)
    (Bn : ℕ → M → Position) (hB : Tendsto Bn atTop (𝓝 B))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, 1 ≤ R n ∧ (∀ j, ‖A j‖ ≤ R n / 4) ∧ ∀ j, ‖Bn n j‖ ≤ R n / 4 := by
  let d : ℝ := (∑ j, ‖A j‖) + (∑ j, (‖B j‖ + 1)) + 1
  have hAn : 0 ≤ ∑ j, ‖A j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hBn : 0 ≤ ∑ j, (‖B j‖ + 1) := Finset.sum_nonneg (fun j _ => by positivity)
  have hnear : ∀ᶠ n in atTop, ∀ j, ‖Bn n j‖ ≤ ‖B j‖ + 1 := by
    apply eventually_all.mpr
    intro j
    have h := ((continuous_apply j).continuousAt.tendsto.comp hB).norm
    exact (h.eventually (eventually_lt_nhds (by linarith : ‖B j‖ < ‖B j‖ + 1))).mono
      (fun n hn => hn.le)
  filter_upwards [hR.eventually (eventually_ge_atTop (max 1 (4 * d))), hnear] with n hn hb
  have hn' : 4 * d ≤ R n := (le_max_right _ _).trans hn
  refine ⟨(le_max_left _ _).trans hn, ?_, ?_⟩
  · intro j
    have h := Finset.single_le_sum (fun k _ => norm_nonneg (A k)) (Finset.mem_univ j)
    dsimp only [d] at hn'
    linarith only [h, hn', hBn]
  · intro j
    have h := Finset.single_le_sum (fun k _ => (show 0 ≤ ‖B k‖ + 1 by positivity)) (Finset.mem_univ j)
    dsimp only [d] at hn'
    linarith only [hb j, h, hn', hAn]

private theorem error_tendsto (s : ℝ) (ZA : N → ℝ) (ZB : M → ℝ)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => (4 / R n) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R n) ^ 2) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hR
  have h := ((hi.const_mul 4).mul_const ((∑ j, ZA j) + (∑ j, ZB j))).add
    (((hi.const_mul HFClusterSeparation.derivativeBound).pow 2).const_mul (3 * s))
  simpa only [div_eq_mul_inv, mul_zero, zero_mul, zero_pow (by omega : (2 : ℕ) ≠ 0), add_zero] using h

private theorem diagonal_abs_bound (Q : Domain →L[ℝ] Domain →L[ℝ] ℝ) (u : Domain) :
    |Q u u| ≤ ‖Q‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖Q u‖ * ‖u‖ := (Q u).le_opNorm u
    _ ≤ (‖Q‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm u) (norm_nonneg u)
    _ = _ := by ring

/-- Stability of actual energy excess under moving nuclei, with an explicit
H¹ bound. This is used below with the proved uniform ground/IMS bound. -/
theorem fixed_excess_tendsto (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) (A : N → Position)
    (An : ℕ → N → Position) (hA : Tendsto An atTop (𝓝 A))
    (u : ℕ → Domain) (m : ℝ) (hm : ∀ n, massSquared (u n) = m)
    (K : ℝ) (hK : ∀ᶠ n in atTop, ‖u n‖ ^ 2 ≤ K)
    (he : Tendsto (fun n => coulombForm s Z (An n) (u n) (u n) -
      groundEnergy s hs Z hZ (An n) hpos * massSquared (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => coulombForm s Z A (u n) (u n) -
      groundEnergy s hs Z hZ A hpos * massSquared (u n)) atTop (𝓝 0) := by
  have hQ : Tendsto (fun n => ‖coulombForm s Z A - coulombForm s Z (An n)‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => coulombForm s Z A) atTop (𝓝 (coulombForm s Z A)) := tendsto_const_nhds
    have h := (hc.sub
      ((HFNuclearContinuity.coulombForm_continuous_geometry s Z).continuousAt.tendsto.comp hA)).norm
    simpa only [sub_self, norm_zero] using h
  have hdiff : Tendsto (fun n => coulombForm s Z A (u n) (u n) -
      coulombForm s Z (An n) (u n) (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hupp : Tendsto (fun n => ‖coulombForm s Z A - coulombForm s Z (An n)‖ * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using hQ.mul_const K
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    · exact .of_forall (fun n => norm_nonneg _)
    · filter_upwards [hK] with n hn
      exact (diagonal_abs_bound (coulombForm s Z A - coulombForm s Z (An n)) (u n)).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hE := (HFGroundContinuity.groundEnergy_continuous s hs Z hZ hpos).continuousAt.tendsto.comp hA
  have hEc : Tendsto (fun n => (groundEnergy s hs Z hZ (An n) hpos -
      groundEnergy s hs Z hZ A hpos) * m) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using (hE.sub_const (groundEnergy s hs Z hZ A hpos)).mul_const m
  have h := (he.add hdiff).add hEc
  simp only [zero_add] at h
  apply h.congr'
  exact .of_forall (fun n => by dsimp only; rw [hm n]; ring)


/-- The actual positive ground for two finite clusters at the displayed
separation. The use of `positiveReference` fixes phase without altering mass. -/
def clusterGround (s : ℝ) (hs : 0 < s) (ZA : N → ℝ) (ZB : M → ℝ)
    (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (R : ℝ) : Domain :=
  (positiveReference s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
    (positions R A B) (charges_pos ZA ZB hposA)).orbital

/-- Actual half-mass Coulomb grounds converge locally in strong H¹ to the
two positive isolated profiles. All energy-excess estimates are discharged
by the true IMS and variational bounds; only the geometric sequence and its
half-mass identity specify which constructed grounds are under discussion. -/
theorem balanced_local_profiles (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRt : Tendsto R atTop atTop)
    (Bn : ℕ → M → Position) (hBt : Tendsto Bn atTop (𝓝 B))
    (hhalf : ∀ n, separatedLocalMass s hs ZA ZB hZA hZB A (Bn n) hposA (R n) 0 = (1 / 2 : ℝ)) :
    groundEnergy s hs ZB hZB B hposB = groundEnergy s hs ZA hZA A hposA ∧
    Tendsto (fun n => localState (R n) (hR n) 0
      (clusterGround s hs ZA ZB hZA hZB A (Bn n) hposA (R n))) atTop
      (𝓝 ((Real.sqrt (1 / 2) : ℂ) • (positiveReference s hs ZA hZA A hposA).orbital)) ∧
    Tendsto (fun n => localState (R n) (hR n) 1
      (clusterGround s hs ZA ZB hZA hZB A (Bn n) hposA (R n))) atTop
      (𝓝 ((Real.sqrt (1 / 2) : ℂ) • (positiveReference s hs ZB hZB B hposB).orbital)) := by
  let u : ℕ → Domain := fun n => clusterGround s hs ZA ZB hZA hZB A (Bn n) hposA (R n)
  let v : Fin 2 → ℕ → Domain := fun j n => localState (R n) (hR n) j (u n)
  let err : ℕ → ℝ := fun n => (4 / R n) * ((∑ j, ZA j) + (∑ j, ZB j)) +
    3 * s * (HFClusterSeparation.derivativeBound / R n) ^ 2
  have herr : Tendsto err atTop (𝓝 0) := error_tendsto s ZA ZB R hRt
  have hrad := varying_radius_bounds A B Bn hBt R hRt
  have hun (n : ℕ) : Nonnegative (u n) := positiveReference_nonnegative _ _ _ _ _ _
  have hum (n : ℕ) : massSquared (u n) = 1 :=
    (positiveReference s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
      (positions (R n) A (Bn n)) (charges_pos ZA ZB hposA)).normalized
  have hue (n : ℕ) : coulombForm s (charges ZA ZB) (positions (R n) A (Bn n)) (u n) (u n) =
      groundEnergy s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
        (positions (R n) A (Bn n)) (charges_pos ZA ZB hposA) := positiveReference_energy _ _ _ _ _ _
  have hul (n : ℕ) : coulombForm s (charges ZA ZB) (positions (R n) A (Bn n)) (u n) (u n) ≤
      min (groundEnergy s hs ZA hZA A hposA) (groundEnergy s hs ZB hZB (Bn n) hposB) := by
    rw [hue]
    exact separatedEnergy_le_min s hs ZA ZB hZA hZB A (Bn n) hposA hposB (R n)
  have hv0 (n : ℕ) : massSquared (v 0 n) = (1 / 2 : ℝ) := by
    change massSquared (localState (R n) (hR n) 0
      (positiveReference s hs (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
        (positions (R n) A (Bn n)) (charges_pos ZA ZB hposA)).orbital) = _
    rw [positiveReference_local_mass]
    exact hhalf n
  have hv1 (n : ℕ) : massSquared (v 1 n) = (1 / 2 : ℝ) := by
    have h := localized_mass_sum (R n) (hR n) (u n)
    rw [Fin.sum_univ_two, hum] at h
    have hm0 : massSquared (localized (R n) (hR n) 0 (u n)) = (1 / 2 : ℝ) := by
      simpa only [v, localState_mass] using hv0 n
    change massSquared (localState (R n) (hR n) 1 (u n)) = _
    rw [localState_mass]
    linarith only [h, hm0]
  have hloc : ∀ᶠ n in atTop,
      (coulombForm s ZA A (v 0 n) (v 0 n) -
        groundEnergy s hs ZA hZA A hposA * massSquared (v 0 n) ≤ err n) ∧
      (coulombForm s ZB (Bn n) (v 1 n) (v 1 n) -
        groundEnergy s hs ZB hZB (Bn n) hposB * massSquared (v 1 n) ≤ err n) := by
    filter_upwards [hrad] with n hn
    exact local_excess_bounds s hs ZA ZB hZA hZB A (Bn n) hposA hposB
      (R n) (hR n) hn.2.1 hn.2.2 (u n) (hum n) (hul n)
  have hea : Tendsto (fun n => coulombForm s ZA A (v 0 n) (v 0 n) -
      groundEnergy s hs ZA hZA A hposA * massSquared (v 0 n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (.of_forall (fun n => sub_nonneg.mpr (groundEnergy_lower_bound s hs ZA hZA A hposA (v 0 n))))
      (hloc.mono (fun _ hn => hn.1))
  have heb : Tendsto (fun n => coulombForm s ZB (Bn n) (v 1 n) (v 1 n) -
      groundEnergy s hs ZB hZB (Bn n) hposB * massSquared (v 1 n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (.of_forall (fun n => sub_nonneg.mpr (groundEnergy_lower_bound s hs ZB hZB (Bn n) hposB (v 1 n))))
      (hloc.mono (fun _ hn => hn.2))
  obtain ⟨K, hK, hKu⟩ := HFGroundContinuity.uniform_nonpositive_form_bound s hs
    (charges ZA ZB) (charges_nonneg ZA ZB hZA hZB)
  have hnorm (n : ℕ) : ‖u n‖ ^ 2 ≤ K := hKu _ _ (hum n)
    ((hul n).trans ((min_le_left _ _).trans (HFGroundContinuity.groundEnergy_negative s hs ZA hZA A hposA).le))
  have hvnorm : ∀ᶠ n in atTop, ‖v 1 n‖ ^ 2 ≤
      (1 + 6 * HFClusterSeparation.derivativeBound ^ 2) * K := by
    filter_upwards [hrad] with n hn
    exact (localState_norm_bound (R n) (hR n) hn.1 1 (u n)).trans
      (mul_le_mul_of_nonneg_left (hnorm n) (by positivity))
  have hebFixed := fixed_excess_tendsto s hs ZB hZB hposB B Bn hBt (v 1) (1 / 2) hv1
    ((1 + 6 * HFClusterSeparation.derivativeBound ^ 2) * K) hvnorm heb
  have hm0t : Tendsto (fun n => massSquared (v 0 n)) atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr' (.of_forall (fun n => (hv0 n).symm))
  have hm1t : Tendsto (fun n => massSquared (v 1 n)) atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr' (.of_forall (fun n => (hv1 n).symm))
  have hpa := tendsto_profile_of_excess s hs ZA hZA A hposA (v 0)
    (fun n => localState_nonnegative _ _ _ _ (hun n)) (1 / 2) hm0t hea
  have hpb := tendsto_profile_of_excess s hs ZB hZB B hposB (v 1)
    (fun n => localState_nonnegative _ _ _ _ (hun n)) (1 / 2) hm1t hebFixed
  refine ⟨?_, hpa, hpb⟩
  have hEB := (HFGroundContinuity.groundEnergy_continuous s hs ZB hZB hposB).continuousAt.tendsto.comp hBt
  have hl : ∀ᶠ n in atTop, (groundEnergy s hs ZA hZA A hposA -
      groundEnergy s hs ZB hZB (Bn n) hposB) * (1 / 2 : ℝ) ≤ err n := by
    filter_upwards [hrad] with n hn
    have h := ground_left_mass_bound s hs ZA ZB hZA hZB A (Bn n) hposA hposB
      (R n) (hR n) hn.2.1 hn.2.2
    change (_ - _) * separatedLocalMass s hs ZA ZB hZA hZB A (Bn n) hposA (R n) 0 ≤ _ at h
    rwa [hhalf n] at h
  have hr : ∀ᶠ n in atTop, (groundEnergy s hs ZB hZB (Bn n) hposB -
      groundEnergy s hs ZA hZA A hposA) * (1 / 2 : ℝ) ≤ err n := by
    filter_upwards [hrad] with n hn
    have h := ground_right_mass_bound s hs ZA ZB hZA hZB A (Bn n) hposA hposB
      (R n) (hR n) hn.2.1 hn.2.2
    have hp := separatedLocalMass_partition s hs ZA ZB hZA hZB A (Bn n) hposA (R n) (hR n)
    rw [hhalf n] at hp
    have hm1 : separatedLocalMass s hs ZA ZB hZA hZB A (Bn n) hposA (R n) 1 = (1 / 2 : ℝ) := by
      linarith only [hp]
    change (_ - _) * separatedLocalMass s hs ZA ZB hZA hZB A (Bn n) hposA (R n) 1 ≤ _ at h
    rwa [hm1] at h
  have hle := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hEB).mul_const (1 / 2 : ℝ)) herr hl
  have hge := le_of_tendsto_of_tendsto ((hEB.sub_const _).mul_const (1 / 2 : ℝ)) herr hr
  linarith only [hle, hge]

private theorem unit_nonnegative : ∀ j, 0 ≤ unitCharges j := fun _ => by norm_num [unitCharges]
private theorem unit_positive : ∃ j, 0 < unitCharges j := ⟨0, by norm_num [unitCharges]⟩

def paperGround (s : ℝ) (hs : 0 < s) (R r : ℝ) : Domain :=
  clusterGround s hs (fun _ : Fin 1 => 2) unitCharges (fun _ => by norm_num)
    unit_nonnegative (fun _ => 0) (paperTrimerPositions r) ⟨0, by norm_num⟩ R

def leftProfile (s : ℝ) (hs : 0 < s) : Domain :=
  (positiveReference s hs (fun _ : Fin 1 => 2) (fun _ => by norm_num) (fun _ => 0) ⟨0, by norm_num⟩).orbital

def rightProfile (s : ℝ) (hs : 0 < s) (r : ℝ) : Domain :=
  (positiveReference s hs unitCharges unit_nonnegative (paperTrimerPositions r) unit_positive).orbital

/-- The original four-centre family has actual positive ground states with
both true local strong-H¹ profile limits and exactly balanced limiting
isolated energies. There is no supplied localization, ground-state, gap,
continuity, half-mass, or profile-convergence hypothesis. -/
theorem exists_actual_local_profiles (s : ℝ) (hs : 0 < s) :
    ∃ (R r : ℕ → ℝ) (rStar : ℝ) (hR : ∀ n, 0 < R n),
      Tendsto R atTop atTop ∧ 0 < rStar ∧ Tendsto r atTop (𝓝 rStar) ∧
      (∀ n, 0 < r n) ∧ paperTrimerEnergy s hs rStar = atomicEnergy s hs 2 (by norm_num) ∧
      (∀ n, paperLeftMass s hs (R n) (r n) = (1 / 2 : ℝ)) ∧
      Tendsto (fun n => localState (R n) (hR n) 0 (paperGround s hs (R n) (r n))) atTop
        (𝓝 ((Real.sqrt (1 / 2) : ℂ) • leftProfile s hs)) ∧
      Tendsto (fun n => localState (R n) (hR n) 1 (paperGround s hs (R n) (r n))) atTop
        (𝓝 ((Real.sqrt (1 / 2) : ℂ) • rightProfile s hs rStar)) := by
  obtain ⟨R, r, rStar, hR, hRt, hrs, hrt, hrp, hh⟩ := exists_half_mass_sequence s hs
  have hB : Continuous paperTrimerPositions := by
    apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun t : ℝ => -(t • coordinate (Fin 3) 1))
      fun_prop
    · change Continuous (fun _ : ℝ => (0 : Position))
      exact continuous_const
    · change Continuous (fun t : ℝ => t • coordinate (Fin 3) 1)
      fun_prop
  have h := balanced_local_profiles s hs (fun _ : Fin 1 => 2) unitCharges
    (fun _ => by norm_num) unit_nonnegative (fun _ => 0) (paperTrimerPositions rStar)
    ⟨0, by norm_num⟩ unit_positive R hR hRt (fun n => paperTrimerPositions (r n))
    (hB.continuousAt.tendsto.comp hrt) hh
  exact ⟨R, r, rStar, hR, hRt, hrs, hrt, hrp, h.1, hh, h.2.1, h.2.2⟩

end Research.HFBalancedProfiles
