import Research.HFClusterLowMode

/-!
# Actual uniform ground gap in the detuned two-cluster regime

The proof uses a rank-one full-form lower bound from the true Coulomb IMS
partition. Algebraic elimination against the already constructed ground line
then gives a gap on its entire physical orthogonal complement.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFDetunedGap

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFBalancedProfiles Research.HFClusterReconstruction
open Research.HFVirtualSpace Research.HFClusterLowMode
open scoped Topology BigOperators InnerProductSpace

abbrev Position := Research.HFFormExtension.Position
abbrev Domain := Research.HFFormExtension.Domain
abbrev Physical := Research.HFSobolev.Physical (Fin 3)

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

variable {N M : Type*} [Fintype N] [Fintype M]

/-- A full-space rank-one form bound isolates the actual ground. This is
algebra on arbitrary actual H¹ vectors, without any finite-dimensional
replacement of the operator or its spectrum. -/
theorem orthogonal_lower_of_rank_one {s : ℝ} {Z : N → ℝ} {A : N → Position}
    (r : GroundReference s Z A) (L : Domain →L[ℂ] ℂ) (B C : ℝ)
    (hB : r.energy < B)
    (hlower : ∀ u : Domain, B * massSquared u ≤ coulombForm s Z A u u + C * ‖L u‖ ^ 2)
    (v : Domain) (hv : massOverlap r.orbital v = 0) :
    B * massSquared v ≤ coulombForm s Z A v v := by
  have hL : L r.orbital ≠ 0 := by
    intro hz
    have h := hlower r.orbital
    rw [r.normalized, mul_one, r.equation, massForm_diagonal, r.normalized, mul_one,
      hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] at h
    exact (not_le_of_gt hB) h
  let c : ℂ := -(L v / L r.orbital)
  let z := c • r.orbital + v
  have hLz : L z = 0 := by
    change L (c • r.orbital + v) = 0
    rw [map_add, map_smul, smul_eq_mul]
    dsimp only [c]
    rw [neg_mul, div_mul_cancel₀ _ hL, neg_add_cancel]
  have hm : massSquared z = ‖c‖ ^ 2 + massSquared v := by
    have ho : ⟪c • physical (Fin 3) r.orbital, physical (Fin 3) v⟫_ℂ = 0 := by
      rw [inner_smul_left]
      change (starRingEnd ℂ) c * massOverlap r.orbital v = 0
      rw [hv, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    simp only [← pow_two, norm_smul, mul_pow, r.physical_norm_sq, mul_one] at h
    change ‖physical (Fin 3) (c • r.orbital + v)‖ ^ 2 = _
    rw [map_add, map_smul]
    exact h
  have hl := hlower z
  rw [hLz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hl
  have he := r.affine_oneBody_domain c v
  change coulombForm s Z A z z = r.energy * massSquared z +
    (coulombForm s Z A v v - r.energy * massSquared v) at he
  have hc := mul_nonneg (sub_nonneg.mpr hB.le) (sq_nonneg ‖c‖)
  have hm' := congrArg (fun t : ℝ => (B - r.energy) * t) hm
  nlinarith only [hl, he, hm', hc]

/-- The actual one-body gap controls arbitrary H¹ vectors after subtracting
their physical ground overlap. -/
theorem ground_rank_one_bound {s : ℝ} (hs : 0 < s) {Z : N → ℝ}
    (hZ : ∀ j, 0 ≤ Z j) {A : N → Position} (r : GroundReference s Z A)
    (G : r.OrthogonalGap) (u : Domain) :
    r.energy * massSquared u + G.value * (massSquared u - ‖massOverlap r.orbital u‖ ^ 2) ≤
      coulombForm s Z A u u := by
  let v := r.virtualCoordinate hs hZ G u
  have hE := r.oneBody_decomposition hs hZ G u
  have hm := r.affineOrbital_mass hs hZ G (massOverlap r.orbital u) v
  rw [← r.every_orbital_decomposes hs hZ G u] at hm
  have hg := r.virtual_gap hs hZ G v
  change coulombForm s Z A u u = r.energy * massSquared u + ‖v‖ ^ 2 at hE
  change massSquared u = ‖massOverlap r.orbital u‖ ^ 2 + ‖r.virtualToL2 hs hZ G v‖ ^ 2 at hm
  have hm' := congrArg (fun t : ℝ => G.value * t) hm
  nlinarith only [hE, hm', hg]

/-- The physical overlap with the fixed left orbital after actual IMS
localization and translation, as a genuine continuous complex functional. -/
def leftOverlap (a : Domain) (R : ℝ) : Domain →L[ℂ] ℂ :=
  (innerSL ℂ (physical (Fin 3) a)).comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (fun x : Position => -(R • axis) + x)
      (measurePreserving_add_left volume (-(R • axis)))).toContinuousLinearMap.comp
      (HFGroundGeometry.cutoffObservation R 0))

theorem leftOverlap_apply (a : Domain) (R : ℝ) (hR : 0 < R) (u : Domain) :
    leftOverlap a R u = massOverlap a (localState R hR 0 u) := by
  change ⟪physical (Fin 3) a,
    Lp.compMeasurePreserving (fun x : Position => -(R • axis) + x)
      (measurePreserving_add_left volume (-(R • axis))) (HFGroundGeometry.cutoffObservation R 0 u)⟫_ℂ =
    ⟪physical (Fin 3) a, physical (Fin 3) (localState R hR 0 u)⟫_ℂ
  congr 1
  change _ = physical (Fin 3) (HFTranslation.translate (Fin 3) (-(R • axis)) (localized R hR 0 u))
  rw [HFTranslation.translate_physical, localized_physical_eq]
  rfl

/-- The actual two-cluster form has at most one low direction whenever the
right isolated cluster lies a fixed amount above the left ground. -/
theorem separated_rank_one_bound (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (_hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (rA : GroundReference s ZA A) (G : rA.OrthogonalGap)
    (d : ℝ) (hdetune : rA.energy + d ≤ groundEnergy s hs ZB hZB B hposB)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4)
    (u : Domain) :
    (rA.energy + min G.value d - ((4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2)) * massSquared u ≤
      coulombForm s (charges ZA ZB) (positions R A B) u u +
        G.value * ‖leftOverlap rA.orbital R u‖ ^ 2 := by
  have hl := ground_rank_one_bound hs hZA rA G (localState R hR 0 u)
  have hr := groundEnergy_lower_bound s hs ZB hZB B hposB (localState R hR 1 u)
  have hd := mul_le_mul_of_nonneg_right hdetune (massSquared_nonneg (localState R hR 1 u))
  have he := local_energy_sum_le s hs ZA ZB hZA hZB A B R hR hA hB u
  have hm : massSquared (localState R hR 0 u) + massSquared (localState R hR 1 u) = massSquared u := by
    simp only [localState_mass]
    simpa only [Fin.sum_univ_two] using localized_mass_sum R hR u
  have hg0 := mul_le_mul_of_nonneg_right (min_le_left G.value d) (massSquared_nonneg (localState R hR 0 u))
  have hg1 := mul_le_mul_of_nonneg_right (min_le_right G.value d) (massSquared_nonneg (localState R hR 1 u))
  have hmE := congrArg (fun t : ℝ => rA.energy * t) hm
  have hmG := congrArg (fun t : ℝ => min G.value d * t) hm
  rw [leftOverlap_apply rA.orbital R hR]
  nlinarith only [hl, hr, hd, he, hg0, hg1, hmE, hmG]


/-- Uniform detuning plus the explicitly small IMS error gives a true gap
on the whole physical complement of any actual combined ground. -/
theorem separated_orthogonal_gap (s : ℝ) (hs : 0 < s)
    (ZA : N → ℝ) (ZB : M → ℝ) (hZA : ∀ j, 0 ≤ ZA j) (hZB : ∀ j, 0 ≤ ZB j)
    (A : N → Position) (B : M → Position) (hposA : ∃ j, 0 < ZA j) (hposB : ∃ j, 0 < ZB j)
    (rA : GroundReference s ZA A) (G : rA.OrthogonalGap)
    (d : ℝ) (hd : 0 < d) (hdetune : rA.energy + d ≤ groundEnergy s hs ZB hZB B hposB)
    (R : ℝ) (hR : 0 < R) (hA : ∀ j, ‖A j‖ ≤ R / 4) (hB : ∀ j, ‖B j‖ ≤ R / 4)
    (herr : (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 ≤ min G.value d / 2)
    (r : GroundReference s (charges ZA ZB) (positions R A B))
    (v : Domain) (hv : massOverlap r.orbital v = 0) :
    (min G.value d / 2) * massSquared v ≤
      coulombForm s (charges ZA ZB) (positions R A B) v v - r.energy * massSquared v := by
  let err := (4 / R) * ((∑ j, ZA j) + (∑ j, ZB j)) +
    3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2
  have hg : 0 < min G.value d := lt_min G.positive hd
  have hε : r.energy ≤ rA.energy := by
    rw [HFGroundGeometry.reference_energy_eq s hs (charges ZA ZB)
      (charges_nonneg ZA ZB hZA hZB) (positions R A B) (charges_pos ZA ZB hposA) r,
      HFGroundGeometry.reference_energy_eq s hs ZA hZA A hposA rA]
    exact (separatedEnergy_le_min s hs ZA ZB hZA hZB A B hposA hposB R).trans (min_le_left _ _)
  have hβ : r.energy < rA.energy + min G.value d - err := by
    dsimp only [err]
    linarith only [hε, herr, hg]
  have hl := orthogonal_lower_of_rank_one r (leftOverlap rA.orbital R)
    (rA.energy + min G.value d - err) G.value hβ
    (separated_rank_one_bound s hs ZA ZB hZA hZB A B hposA hposB rA G d hdetune R hR hA hB) v hv
  have hcoeff : r.energy + min G.value d / 2 ≤ rA.energy + min G.value d - err := by
    dsimp only [err]
    linarith only [hε, herr]
  have hh := mul_le_mul_of_nonneg_right hcoeff (massSquared_nonneg v)
  linarith only [hl, hh]

open Research.HFOneBodyDilation Research.HFTrimerBalance

/-- At a constructed small kinetic coefficient, the three separated unit
nuclei lie uniformly above the charge-two atom throughout any fixed positive
trimer-spacing interval. Only actual Coulomb bounds and atomic scaling are
used; no numerical hydrogen spectrum is assumed. -/
theorem exists_small_kinetic_detuning (a : ℝ) (ha : 0 < a) :
    ∃ (s : ℝ) (hs : 0 < s), s < 1 ∧
      ∀ r : ℝ, a ≤ r → atomicEnergy s hs 2 (by norm_num) + 1 ≤ paperTrimerEnergy s hs r := by
  let E := atomicEnergy 1 (by norm_num) 1 (by norm_num)
  have hE : E < 0 := atomicEnergy_negative 1 (by norm_num) 1 (by norm_num)
  let C := -3 * E
  have hC : 0 < C := by dsimp only [C]; linarith
  let K := 8 / a + 6 * (HFClusterSeparation.derivativeBound / (a / 2)) ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let s := C / (2 * (C + K + 1))
  have hden : 0 < 2 * (C + K + 1) := by positivity
  have hs : 0 < s := div_pos hC hden
  have hs1 : s < 1 := by
    apply (div_lt_one hden).mpr
    linarith only [hC, hK]
  have hCs : C / s = 2 * (C + K + 1) := by
    dsimp only [s]
    field_simp [hC.ne', hden.ne']
  refine ⟨s, hs, hs1, ?_⟩
  intro r hr
  have hrpos : 0 < r := ha.trans_le hr
  have h8 : 8 / r ≤ 8 / a := div_le_div_of_nonneg_left (by norm_num) ha hr
  have hD : HFClusterSeparation.derivativeBound / (r / 2) ≤
      HFClusterSeparation.derivativeBound / (a / 2) :=
    div_le_div_of_nonneg_left HFClusterSeparation.derivativeBound_pos.le (by positivity) (by linarith)
  have hD0 : 0 ≤ HFClusterSeparation.derivativeBound / (r / 2) :=
    div_nonneg HFClusterSeparation.derivativeBound_pos.le (by positivity)
  have hDsq := pow_le_pow_left₀ hD0 hD 2
  have herr : 8 / r + 6 * s * (HFClusterSeparation.derivativeBound / (r / 2)) ^ 2 ≤ K := by
    have h₁ := mul_le_mul_of_nonneg_left hDsq (show 0 ≤ 6 * s by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1.le (by norm_num : (0 : ℝ) ≤ 6))
      (sq_nonneg (HFClusterSeparation.derivativeBound / (a / 2)))
    dsimp only [K]
    nlinarith only [h8, h₁, h₂]
  have hdiff : atomicEnergy s hs 1 (by norm_num) - atomicEnergy s hs 2 (by norm_num) = C / s := by
    rw [atomicEnergy_charge_kinetic_scaling s hs 1 (by norm_num),
      atomicEnergy_charge_kinetic_scaling s hs 2 (by norm_num)]
    change (1 ^ 2 / s) * E - (2 ^ 2 / s) * E = (-3 * E) / s
    ring
  have hlow := trimerEnergy_lower s hs r hrpos
  rw [← paperTrimerEnergy_eq] at hlow
  have hc : 1 + K ≤ C / s := by rw [hCs]; linarith only [hC, hK]
  linarith only [hlow, herr, hdiff, hc]

private theorem concrete_error_tendsto (s : ℝ) :
    Tendsto (fun R : ℝ => 20 / R + 3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (hi.const_mul 20).add
    (((hi.const_mul HFClusterSeparation.derivativeBound).pow 2).const_mul (3 * s))
  simpa only [div_eq_mul_inv, mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using h

/-- The same original four-nucleus geometries have a uniform actual ground
spectral gap at a fixed smaller kinetic coefficient. Every full H¹ complex
competitor orthogonal to the actual ground is covered. -/
theorem exists_uniform_detuned_gap (a b : ℝ) (ha : 0 < a) (_hab : a ≤ b) :
    ∃ (s : ℝ) (_hs : 0 < s) (δ R₀ : ℝ), s < 1 ∧ 0 < δ ∧ 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ r : ℝ, r ∈ Icc a b →
      ∀ g : GroundReference s paperCharges (paperGeometry R r),
      ∀ v : Domain, massOverlap g.orbital v = 0 →
        δ * massSquared v ≤ coulombForm s paperCharges (paperGeometry R r) v v -
          g.energy * massSquared v := by
  obtain ⟨s, hs, hs1, hdet⟩ := exists_small_kinetic_detuning a ha
  let rA := positiveReference s hs (fun _ : Fin 1 => 2) (fun _ => by norm_num)
    (fun _ => 0) ⟨0, by norm_num⟩
  let G := rA.gapOfSimple hs (fun _ => by norm_num) ⟨0, by norm_num⟩
    (HFActualGround.groundReference_isSimple hs (fun _ => by norm_num) rA)
  have hγ : 0 < min G.value 1 := lt_min G.positive zero_lt_one
  have hevent : ∀ᶠ R : ℝ in atTop,
      20 / R + 3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 ≤ min G.value 1 / 2 :=
    ((concrete_error_tendsto s).eventually (eventually_lt_nhds (by positivity))).mono (fun _ h => h.le)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hevent
  let R₀ := max (max R₁ (4 * b)) 1
  refine ⟨s, hs, min G.value 1 / 2, R₀, hs1, by positivity,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro R hR r hr g v hv
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
  have hRb : 4 * b ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRA : ∀ _j : Fin 1, ‖(0 : Position)‖ ≤ R / 4 := fun _ => by simpa only [norm_zero] using div_nonneg hRpos.le (by norm_num)
  have hRB : ∀ j : Fin 3, ‖paperTrimerPositions r j‖ ≤ R / 4 := by
    have hrpos : 0 < r := ha.trans_le hr.1
    intro j
    fin_cases j
    · change ‖-(r • coordinate (Fin 3) 1)‖ ≤ R / 4
      rw [norm_neg, norm_smul, show ‖coordinate (Fin 3) 1‖ = (1 : ℝ) by simp [coordinate], mul_one,
        Real.norm_of_nonneg hrpos.le]
      linarith only [hr.2, hRb]
    · change ‖(0 : Position)‖ ≤ R / 4
      simp only [norm_zero]
      positivity
    · change ‖r • coordinate (Fin 3) 1‖ ≤ R / 4
      rw [norm_smul, show ‖coordinate (Fin 3) 1‖ = (1 : ℝ) by simp [coordinate], mul_one,
        Real.norm_of_nonneg hrpos.le]
      linarith only [hr.2, hRb]
  have hdetR : rA.energy + 1 ≤ groundEnergy s hs unitCharges
      (fun _ => by norm_num [unitCharges]) (paperTrimerPositions r) ⟨0, by norm_num [unitCharges]⟩ := by
    have he : rA.energy = atomicEnergy s hs 2 (by norm_num) :=
      HFGroundGeometry.reference_energy_eq s hs _ _ _ _ rA
    rw [he]
    exact hdet r hr.1
  have herr : (4 / R) * ((∑ _j : Fin 1, (2 : ℝ)) + (∑ j : Fin 3, unitCharges j)) +
      3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 ≤ min G.value 1 / 2 := by
    have h := hR₁ R (((le_max_left _ _).trans (le_max_left _ _)).trans hR)
    calc
      _ = 20 / R + 3 * s * (HFClusterSeparation.derivativeBound / R) ^ 2 := by
        norm_num only [Fin.sum_univ_one, Fin.sum_univ_three, unitCharges]
        ring
      _ ≤ _ := h
  exact separated_orthogonal_gap s hs (fun _ : Fin 1 => 2) unitCharges
    (fun _ => by norm_num) (fun _ => by norm_num [unitCharges]) (fun _ => 0) (paperTrimerPositions r)
    ⟨0, by norm_num⟩ ⟨0, by norm_num [unitCharges]⟩ rA G 1 zero_lt_one hdetR R hRpos hRA hRB herr g v hv

end Research.HFDetunedGap
