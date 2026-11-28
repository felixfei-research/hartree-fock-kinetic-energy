import Research.HFGroundContinuity
import Research.HFVirtualSpace
import Research.HFCutoff
import Research.HFActualGround

/-!
# Actual ground-state observables under nuclear displacement

The argument uses the proved full-domain form continuity and actual ground
minima. An old isolated ground line controls the complete virtual energy
norm of each nearby chosen ground; no phase convention or continuity of an
arbitrarily chosen eigenvector is assumed.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFGroundGeometry

open MeasureTheory Filter Set
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
open Research.HFClusterSeparation Research.HFVirtualSpace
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

/-- Every actual ground reference has the intrinsic variational bottom. -/
theorem reference_energy_eq (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) (r : GroundReference s Z A) :
    r.energy = groundEnergy s hs Z hZ A hpos := by
  obtain ⟨u, hm, he⟩ := groundEnergy_minimizer s hs Z hZ A hpos
  have h₁ := r.lower u
  rw [hm, mul_one, he] at h₁
  have h₂ := groundEnergy_lower_bound s hs Z hZ A hpos r.orbital
  rw [r.normalized, mul_one, r.equation, massForm_diagonal, r.normalized, mul_one] at h₂
  exact le_antisymm h₁ h₂

def groundOrbital (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) : Domain :=
  (actualGround s hs Z hZ A hpos).orbital

theorem groundOrbital_mass (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    massSquared (groundOrbital s hs Z hZ A hpos) = 1 :=
  (actualGround s hs Z hZ A hpos).normalized

theorem groundOrbital_energy (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j) :
    coulombForm s Z A (groundOrbital s hs Z hZ A hpos) (groundOrbital s hs Z hZ A hpos) =
      groundEnergy s hs Z hZ A hpos := by
  let r := actualGround s hs Z hZ A hpos
  have h := r.equation r.orbital
  rw [massForm_diagonal, r.normalized, mul_one, reference_energy_eq s hs Z hZ A hpos r] at h
  exact h

theorem groundOrbital_uniform_H1_bound (s : ℝ) (hs : 0 < s) (Z : N → ℝ)
    (hZ : ∀ j, 0 ≤ Z j) (hpos : ∃ j, 0 < Z j) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : N → Position, ‖groundOrbital s hs Z hZ A hpos‖ ^ 2 ≤ K := by
  obtain ⟨K, hK, hb⟩ := HFGroundContinuity.uniform_nonpositive_form_bound s hs Z hZ
  refine ⟨K, hK, fun A => hb A _ (groundOrbital_mass s hs Z hZ A hpos) ?_⟩
  rw [groundOrbital_energy]
  exact (HFGroundContinuity.groundEnergy_negative s hs Z hZ A hpos).le

private theorem form_difference_bound
    (Q : Domain →L[ℝ] Domain →L[ℝ] ℝ) (u : Domain) :
    |Q u u| ≤ ‖Q‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖Q u‖ * ‖u‖ := (Q u).le_opNorm u
    _ ≤ (‖Q‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm u) (norm_nonneg u)
    _ = _ := by ring

/-- Actual nearby ground states converge to the old ground line in its full
virtual energy norm. The old line gap is the explicit spectral input here;
the energy and form continuities are the already proved physical theorems. -/
theorem virtualCoordinate_tendsto (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (A : N → Position) (hpos : ∃ j, 0 < Z j)
    (G : (actualGround s hs Z hZ A hpos).OrthogonalGap) :
    Tendsto (fun B : N → Position =>
      (actualGround s hs Z hZ A hpos).virtualCoordinate hs hZ G (groundOrbital s hs Z hZ B hpos))
      (𝓝 A) (𝓝 0) := by
  let r := actualGround s hs Z hZ A hpos
  let v : (N → Position) → r.Virtual hs hZ G :=
    fun B => r.virtualCoordinate hs hZ G (groundOrbital s hs Z hZ B hpos)
  obtain ⟨K, _, hK⟩ := groundOrbital_uniform_H1_bound s hs Z hZ hpos
  have hv (B : N → Position) : ‖v B‖ ^ 2 =
      coulombForm s Z A (groundOrbital s hs Z hZ B hpos) (groundOrbital s hs Z hZ B hpos) -
        groundEnergy s hs Z hZ A hpos := by
    have h := r.oneBody_decomposition hs hZ G (groundOrbital s hs Z hZ B hpos)
    rw [show ‖physical (Fin 3) (groundOrbital s hs Z hZ B hpos)‖ ^ 2 = 1 from
      groundOrbital_mass s hs Z hZ B hpos, mul_one,
      reference_energy_eq s hs Z hZ A hpos r] at h
    change ‖v B‖ ^ 2 = _
    linarith only [h]
  have hbound (B : N → Position) : ‖v B‖ ^ 2 ≤
      ‖coulombForm s Z A - coulombForm s Z B‖ * K +
        |groundEnergy s hs Z hZ B hpos - groundEnergy s hs Z hZ A hpos| := by
    have h := (form_difference_bound (coulombForm s Z A - coulombForm s Z B)
      (groundOrbital s hs Z hZ B hpos)).trans
        (mul_le_mul_of_nonneg_left (hK B) (norm_nonneg _))
    simp only [ContinuousLinearMap.sub_apply, groundOrbital_energy] at h
    rw [hv B]
    have h₁ := (le_abs_self _).trans h
    have h₂ := le_abs_self (groundEnergy s hs Z hZ B hpos - groundEnergy s hs Z hZ A hpos)
    linarith only [h₁, h₂]
  have hQ : Tendsto (fun B : N → Position => ‖coulombForm s Z A - coulombForm s Z B‖)
      (𝓝 A) (𝓝 0) := by
    have h : Continuous (fun B : N → Position => ‖coulombForm s Z A - coulombForm s Z B‖) :=
      (continuous_const.sub (HFNuclearContinuity.coulombForm_continuous_geometry s Z)).norm
    simpa only [sub_self, norm_zero] using (h.continuousAt (x := A)).tendsto
  have hE : Tendsto (fun B : N → Position =>
      |groundEnergy s hs Z hZ B hpos - groundEnergy s hs Z hZ A hpos|) (𝓝 A) (𝓝 0) := by
    have h : Continuous (fun B : N → Position =>
        ‖groundEnergy s hs Z hZ B hpos - groundEnergy s hs Z hZ A hpos‖) :=
      ((HFGroundContinuity.groundEnergy_continuous s hs Z hZ hpos).sub continuous_const).norm
    simpa only [Real.norm_eq_abs, sub_self, abs_zero] using (h.continuousAt (x := A)).tendsto
  have hupper : Tendsto (fun B : N → Position =>
      ‖coulombForm s Z A - coulombForm s Z B‖ * K +
        |groundEnergy s hs Z hZ B hpos - groundEnergy s hs Z hZ A hpos|) (𝓝 A) (𝓝 0) := by
    simpa only [zero_mul, zero_add] using (hQ.mul_const K).add hE
  have hvSq : Tendsto (fun B => ‖v B‖ ^ 2) (𝓝 A) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall (fun B => sq_nonneg ‖v B‖)) (.of_forall hbound)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun B => ‖v B‖) (𝓝 A) (𝓝 0)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hvSq
  rw [Real.sqrt_zero] at h
  exact h.congr' (.of_forall (fun B => Real.sqrt_sq (norm_nonneg (v B))))


/-- The norm of every actual continuous linear observable on H¹ is
continuous in nuclear geometry. Only phase-free norms are asserted: the
arbitrary ground-state representative itself need not have a continuous phase. -/
theorem groundObservable_norm_continuousAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (L : Domain →L[ℂ] F) (A : N → Position) :
    ContinuousAt (fun B : N → Position => ‖L (groundOrbital s hs Z hZ B hpos)‖) A := by
  let r := actualGround s hs Z hZ A hpos
  let G : r.OrthogonalGap := HFActualGround.actualGap s hs Z hZ A hpos
  let v : (N → Position) → r.Virtual hs hZ G :=
    fun B => r.virtualCoordinate hs hZ G (groundOrbital s hs Z hZ B hpos)
  let a : (N → Position) → ℂ :=
    fun B => massOverlap r.orbital (groundOrbital s hs Z hZ B hpos)
  have hv : Tendsto v (𝓝 A) (𝓝 0) := virtualCoordinate_tendsto s hs Z hZ A hpos G
  have hj : Tendsto (fun B => r.virtualToL2 hs hZ G (v B)) (𝓝 A) (𝓝 0) := by
    simpa only [map_zero] using (r.virtualToL2 hs hZ G).continuous.continuousAt.tendsto.comp hv
  have hm (B : N → Position) : ‖a B‖ ^ 2 = 1 - ‖r.virtualToL2 hs hZ G (v B)‖ ^ 2 := by
    have h := r.affineOrbital_mass hs hZ G (a B) (v B)
    rw [← r.every_orbital_decomposes hs hZ G (groundOrbital s hs Z hZ B hpos)] at h
    rw [show ‖physical (Fin 3) (groundOrbital s hs Z hZ B hpos)‖ ^ 2 = 1 from
      groundOrbital_mass s hs Z hZ B hpos] at h
    linarith only [h]
  have haSq : Tendsto (fun B => ‖a B‖ ^ 2) (𝓝 A) (𝓝 1) := by
    simp_rw [hm]
    have hone : Tendsto (fun _ : N → Position => (1 : ℝ)) (𝓝 A) (𝓝 1) := tendsto_const_nhds
    simpa only [norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), sub_zero] using hone.sub (hj.norm.pow 2)
  have ha : Tendsto (fun B => ‖a B‖) (𝓝 A) (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp haSq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_one] using h
  have hbase : Tendsto (fun B => ‖L (a B • r.orbital)‖) (𝓝 A) (𝓝 ‖L r.orbital‖) := by
    simp only [map_smul, norm_smul]
    simpa only [one_mul] using ha.mul_const ‖L r.orbital‖
  have hres : Tendsto (fun B => ‖L (groundOrbital s hs Z hZ B hpos) - L (a B • r.orbital)‖)
      (𝓝 A) (𝓝 0) := by
    have he (B : N → Position) :
        L (groundOrbital s hs Z hZ B hpos) - L (a B • r.orbital) =
          L (r.virtualToH1 hs hZ G (v B)) := by
      calc
        _ = L (groundOrbital s hs Z hZ B hpos - a B • r.orbital) := (map_sub L _ _).symm
        _ = _ := congrArg L (r.virtualCoordinate_apply hs hZ G (groundOrbital s hs Z hZ B hpos)).symm
    simp_rw [he]
    have h := (L.comp (r.virtualToH1 hs hZ G)).continuous.continuousAt.tendsto.comp hv
    simpa only [ContinuousLinearMap.comp_apply, map_zero, norm_zero] using h.norm
  have hdiff : Tendsto (fun B => ‖L (groundOrbital s hs Z hZ B hpos)‖ - ‖L (a B • r.orbital)‖)
      (𝓝 A) (𝓝 0) := by
    have hneg : Tendsto (fun B => -‖L (groundOrbital s hs Z hZ B hpos) - L (a B • r.orbital)‖)
        (𝓝 A) (𝓝 0) := by simpa only [neg_zero] using hres.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hres
    · exact .of_forall (fun B => (abs_le.mp (abs_norm_sub_norm_le
        (L (groundOrbital s hs Z hZ B hpos)) (L (a B • r.orbital)))).1)
    · exact .of_forall (fun B => (abs_le.mp (abs_norm_sub_norm_le
        (L (groundOrbital s hs Z hZ B hpos)) (L (a B • r.orbital)))).2)
  have h := hdiff.add hbase
  simpa only [sub_add_cancel, zero_add] using h

/-- Actual phase-independent continuous observables, with all ground
existence, simplicity, gap, and form continuity already instantiated. -/
theorem groundObservable_norm_continuous
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (L : Domain →L[ℂ] F) :
    Continuous (fun B : N → Position => ‖L (groundOrbital s hs Z hZ B hpos)‖) :=
  continuous_iff_continuousAt.mpr (groundObservable_norm_continuousAt s hs Z hZ hpos L)


/-- The genuine bounded multiplier on physical L². -/
def boundedMultiplier (w : Position → ℝ) (hw : Continuous w)
    (hb : ∀ x, ‖w x‖ ≤ 1) : Physical →L[ℂ] Physical :=
  LinearMap.mkContinuous
    { toFun := HFCutoff.boundedMul (Fin 3) w hw 1 hb
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb (u + v),
          HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb u,
          HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb v,
          Lp.coeFn_add u v,
          Lp.coeFn_add (HFCutoff.boundedMul (Fin 3) w hw 1 hb u)
            (HFCutoff.boundedMul (Fin 3) w hw 1 hb v)] with x huv hu hv ha hb'
        simp only [huv, hb', hu, hv, ha, Pi.add_apply, smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb (c • u),
          HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb u,
          Lp.coeFn_smul c u,
          Lp.coeFn_smul c (HFCutoff.boundedMul (Fin 3) w hw 1 hb u)] with x hcu hu hsm hsm'
        simp only [RingHom.id_apply]
        rw [hcu, hsm']
        simp only [Pi.smul_apply]
        rw [hsm, hu]
        exact smul_comm (w x) c (u x) }
    1 (by
      intro u
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb u] with x hx
      change ‖HFCutoff.boundedMul (Fin 3) w hw 1 hb u x‖ ≤ 1 * ‖u x‖
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

theorem boundedMultiplier_coe (w : Position → ℝ) (hw : Continuous w)
    (hb : ∀ x, ‖w x‖ ≤ 1) (u : Physical) :
    boundedMultiplier w hw hb u =ᵐ[volume] fun x => w x • u x :=
  HFCutoff.boundedMul_coe (Fin 3) w hw 1 hb u

/-- An actual plane-cutoff observation on the complete form domain. -/
def cutoffObservation (R : ℝ) (j : Fin 2) : Domain →L[ℂ] Physical :=
  (boundedMultiplier (cutoff R j) (cutoff_contDiff R j).continuous (cutoff_norm_le R j)).comp
    (physical (Fin 3))

theorem cutoffObservation_norm_sq (R : ℝ) (hR : 0 < R) (j : Fin 2) (u : Domain) :
    ‖cutoffObservation R j u‖ ^ 2 = massSquared (localized R hR j u) := by
  have he : cutoffObservation R j u = physical (Fin 3) (localized R hR j u) := by
    apply Lp.ext
    exact (boundedMultiplier_coe (cutoff R j) (cutoff_contDiff R j).continuous
      (cutoff_norm_le R j) (physical (Fin 3) u)).trans (localized_physical R hR j u).symm
  rw [he]
  rfl

/-- The exact cutoff-weighted L² mass of the chosen actual Coulomb ground. -/
def groundLocalMass (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (R : ℝ) (j : Fin 2) (A : N → Position) : ℝ :=
  ‖cutoffObservation R j (groundOrbital s hs Z hZ A hpos)‖ ^ 2

theorem groundLocalMass_eq (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (R : ℝ) (hR : 0 < R) (j : Fin 2) (A : N → Position) :
    groundLocalMass s hs Z hZ hpos R j A =
      massSquared (localized R hR j (groundOrbital s hs Z hZ A hpos)) :=
  cutoffObservation_norm_sq R hR j _

/-- Continuity needed for finite-separation half-mass balancing, with no
external spectral, eigenvector-phase, or projection-continuity hypothesis. -/
theorem groundLocalMass_continuous (s : ℝ) (hs : 0 < s) (Z : N → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (hpos : ∃ j, 0 < Z j) (R : ℝ) (j : Fin 2) :
    Continuous (groundLocalMass s hs Z hZ hpos R j) :=
  (groundObservable_norm_continuous s hs Z hZ hpos (cutoffObservation R j)).pow 2

end Research.HFGroundGeometry
