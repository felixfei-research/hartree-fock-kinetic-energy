import Research.HFRealComponents
import Research.HFCoulombGap

/-!
# The ground eigenspace and its real positive and negative parts

The lemmas use the actual complex Coulomb domain and its exact real-component
energy splitting.  Strict positivity is the remaining analytic input to the
final simplicity step in this module.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace Research.HFCoulombSimplicity

open MeasureTheory
open Research.HFSobolev Research.HFFormExtension Research.HFCoulombOperator
  Research.HFCoulombPositivity Research.HFCoulombReal Research.HFRealComponents
  Research.HFCoulombGap Research.HFDiamagnetic
open scoped InnerProductSpace BigOperators

local instance : InnerProductSpace ℝ Domain := InnerProductSpace.rclikeToReal ℂ Domain
local instance : NormedSpace ℝ Domain := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Domain →L[ℝ] Domain →L[ℝ] ℝ) := inferInstance

variable {N : Type*} [Fintype N]

theorem weak_eigenstate_of_minimal (s ε : ℝ) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (u : Domain) (hu : coulombForm s Z A u u = ε * massSquared u) :
    IsWeakEigenstate s Z A ε u := by
  let B := coulombForm s Z A - ε • massForm
  have hsym (x y : Domain) : B x y = B y x := by
    change coulombForm s Z A x y - ε * massForm x y =
      coulombForm s Z A y x - ε * massForm y x
    rw [coulombForm_symmetric s Z A x y, massForm_symmetric x y]
  have hpos (x : Domain) : 0 ≤ B x x := by
    change 0 ≤ coulombForm s Z A x x - ε * massForm x x
    rw [massForm_diagonal]
    exact sub_nonneg.mpr (hlower x)
  have hzero : B u u = 0 := by
    change coulombForm s Z A u u - ε * massForm u u = 0
    rw [massForm_diagonal, hu, sub_self]
  intro v
  exact sub_eq_zero.mp (nonnegativeForm_vanishes_of_diagonal_zero B hsym hpos u hzero v)

theorem real_imag_weak_eigenstate (s ε : ℝ) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (u : Domain) (hu : IsWeakEigenstate s Z A ε u) :
    IsWeakEigenstate s Z A ε (realDomain (Fin 3) u) ∧
      IsWeakEigenstate s Z A ε (imagDomain (Fin 3) u) := by
  have he := hu u
  rw [massForm_diagonal, coulombForm_split, massSquared_split] at he
  have hr := hlower (realDomain (Fin 3) u)
  have hi := hlower (imagDomain (Fin 3) u)
  constructor
  · exact weak_eigenstate_of_minimal s ε Z A hlower _ (by linarith)
  · exact weak_eigenstate_of_minimal s ε Z A hlower _ (by linarith)

theorem modulus_weak_eigenstate (s ε : ℝ) (hs : 0 ≤ s) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (u : Domain) (hu : IsWeakEigenstate s Z A ε u) :
    IsWeakEigenstate s Z A ε (modulusDomain (Fin 3) u) := by
  apply weak_eigenstate_of_minimal s ε Z A hlower
  apply le_antisymm
  · have h := modulus_coulombForm_le s hs Z A u
    rw [hu u, massForm_diagonal, ← modulus_massSquared u] at h
    exact h
  · exact hlower _

theorem weak_eigenstate_add (s ε : ℝ) (Z : N → ℝ)
    (A : N → HFFormExtension.Position) (u v : Domain)
    (hu : IsWeakEigenstate s Z A ε u) (hv : IsWeakEigenstate s Z A ε v) :
    IsWeakEigenstate s Z A ε (u + v) := by
  intro w
  simp only [map_add, ContinuousLinearMap.add_apply, hu w, hv w, mul_add]

theorem weak_eigenstate_sub (s ε : ℝ) (Z : N → ℝ)
    (A : N → HFFormExtension.Position) (u v : Domain)
    (hu : IsWeakEigenstate s Z A ε u) (hv : IsWeakEigenstate s Z A ε v) :
    IsWeakEigenstate s Z A ε (u - v) := by
  intro w
  simp only [map_sub, ContinuousLinearMap.sub_apply, hu w, hv w, mul_sub]

theorem weak_eigenstate_real_smul (s ε : ℝ) (Z : N → ℝ)
    (A : N → HFFormExtension.Position) (c : ℝ) (u : Domain)
    (hu : IsWeakEigenstate s Z A ε u) : IsWeakEigenstate s Z A ε (c • u) := by
  intro w
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hu w]
  ring

def IsReal (u : Domain) : Prop := ∀ᵐ x ∂volume, (physical (Fin 3) u x).im = 0

theorem realDomain_isReal (u : Domain) : IsReal (realDomain (Fin 3) u) :=
  (realDomain_physical (Fin 3) u).mono (fun _ h => by rw [h]; rfl)

theorem imagDomain_isReal (u : Domain) : IsReal (imagDomain (Fin 3) u) :=
  (imagDomain_physical (Fin 3) u).mono (fun _ h => by rw [h]; rfl)

def positivePart (u : Domain) : Domain := (1 / 2 : ℝ) • (modulusDomain (Fin 3) u + u)
def negativePart (u : Domain) : Domain := (1 / 2 : ℝ) • (modulusDomain (Fin 3) u - u)

theorem parts_sub (u : Domain) : positivePart u - negativePart u = u := by
  simp only [positivePart, negativePart, ← smul_sub]
  module

theorem parts_weak_eigenstate (s ε : ℝ) (hs : 0 ≤ s) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (u : Domain) (hu : IsWeakEigenstate s Z A ε u) :
    IsWeakEigenstate s Z A ε (positivePart u) ∧
      IsWeakEigenstate s Z A ε (negativePart u) := by
  have hm := modulus_weak_eigenstate s ε hs Z A hlower u hu
  exact ⟨weak_eigenstate_real_smul s ε Z A _ _
    (weak_eigenstate_add s ε Z A _ _ hm hu),
    weak_eigenstate_real_smul s ε Z A _ _ (weak_eigenstate_sub s ε Z A _ _ hm hu)⟩

theorem positivePart_physical (u : Domain) :
    physical (Fin 3) (positivePart u) =ᵐ[volume]
      fun x => (1 / 2 : ℝ) • ((‖physical (Fin 3) u x‖ : ℂ) + physical (Fin 3) u x) := by
  simp only [positivePart, ContinuousLinearMap.map_smul_of_tower, map_add]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
    (physical (Fin 3) (modulusDomain (Fin 3) u) + physical (Fin 3) u),
    Lp.coeFn_add (physical (Fin 3) (modulusDomain (Fin 3) u)) (physical (Fin 3) u),
    modulusDomain_physical (Fin 3) u] with x hs ha hm
  simp only [hs, ha, hm, Pi.smul_apply, Pi.add_apply]

theorem negativePart_physical (u : Domain) :
    physical (Fin 3) (negativePart u) =ᵐ[volume]
      fun x => (1 / 2 : ℝ) • ((‖physical (Fin 3) u x‖ : ℂ) - physical (Fin 3) u x) := by
  simp only [negativePart, ContinuousLinearMap.map_smul_of_tower, map_sub]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
    (physical (Fin 3) (modulusDomain (Fin 3) u) - physical (Fin 3) u),
    Lp.coeFn_sub (physical (Fin 3) (modulusDomain (Fin 3) u)) (physical (Fin 3) u),
    modulusDomain_physical (Fin 3) u] with x hs ha hm
  simp only [hs, ha, hm, Pi.smul_apply, Pi.sub_apply]

theorem parts_values (u : Domain) (hu : IsReal u) :
    ∀ᵐ x ∂volume,
      physical (Fin 3) (positivePart u) x =
        ((|(physical (Fin 3) u x).re| + (physical (Fin 3) u x).re) / 2 : ℝ) ∧
      physical (Fin 3) (negativePart u) x =
        ((|(physical (Fin 3) u x).re| - (physical (Fin 3) u x).re) / 2 : ℝ) := by
  filter_upwards [positivePart_physical u, negativePart_physical u, hu] with x hp hn hr
  have he : physical (Fin 3) u x = ((physical (Fin 3) u x).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hr
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hp hn
  constructor
  · rw [hp]
    rw [Complex.real_smul]
    push_cast
    ring
  · rw [hn]
    rw [Complex.real_smul]
    push_cast
    ring

theorem parts_nonnegative (u : Domain) (hu : IsReal u) :
    Nonnegative (positivePart u) ∧ Nonnegative (negativePart u) := by
  constructor
  · filter_upwards [parts_values u hu] with x hx
    rw [hx.1]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact div_nonneg (by linarith [neg_abs_le ((physical (Fin 3) u x).re)]) zero_le_two
  · filter_upwards [parts_values u hu] with x hx
    rw [hx.2]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact div_nonneg (sub_nonneg.mpr (le_abs_self _)) zero_le_two

theorem parts_disjoint (u : Domain) (hu : IsReal u) :
    ∀ᵐ x ∂volume, (physical (Fin 3) (positivePart u) x).re *
      (physical (Fin 3) (negativePart u) x).re = 0 := by
  filter_upwards [parts_values u hu] with x hx
  rw [hx.1, hx.2]
  simp only [Complex.ofReal_re]
  nlinarith [sq_abs ((physical (Fin 3) u x).re)]

def StrictPositive (u : Domain) : Prop :=
  ∀ᵐ x ∂volume, (physical (Fin 3) u x).im = 0 ∧ 0 < (physical (Fin 3) u x).re

theorem massForm_pos_of_strict (u v : Domain) (hu : StrictPositive u)
    (hv : StrictPositive v) : 0 < massForm u v := by
  rw [massForm, pullbackInner_apply, MeasureTheory.L2.inner_def]
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (physical (Fin 3) u) (physical (Fin 3) v)
  have hp : ∀ᵐ x ∂volume, 0 < ⟪physical (Fin 3) u x, physical (Fin 3) v x⟫_ℝ := by
    filter_upwards [hu, hv] with x hx hy
    rw [Complex.inner]
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hx.1, hy.1, neg_zero, mul_zero, sub_zero] using mul_pos hy.2 hx.2
  have hn := hp.mono (fun _ h => h.le)
  by_contra h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm (le_of_not_gt h) (integral_nonneg_of_ae hn))
  obtain ⟨x, hxp, hxz⟩ := (hp.and hz).exists
  exact (ne_of_gt hxp) hxz

def StrictGroundPositivity (s : ℝ) (Z : N → ℝ) (A : N → HFFormExtension.Position)
    (ε : ℝ) : Prop :=
  ∀ u : Domain, IsWeakEigenstate s Z A ε u → Nonnegative u → u ≠ 0 → StrictPositive u

theorem parts_one_eq_zero (s ε : ℝ) (hs : 0 ≤ s) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (hpositive : StrictGroundPositivity s Z A ε)
    (u : Domain) (hu : IsWeakEigenstate s Z A ε u) (hr : IsReal u) :
    positivePart u = 0 ∨ negativePart u = 0 := by
  obtain ⟨hpe, hne⟩ := parts_weak_eigenstate s ε hs Z A hlower u hu
  obtain ⟨hpn, hnn⟩ := parts_nonnegative u hr
  by_cases hp : positivePart u = 0
  · exact Or.inl hp
  refine Or.inr ?_
  by_contra hn
  have hsp := hpositive _ hpe hpn hp
  have hsn := hpositive _ hne hnn hn
  obtain ⟨x, hx, hy, hz⟩ := (hsp.and (hsn.and (parts_disjoint u hr))).exists
  exact (ne_of_gt (mul_pos hx.2 hy.2)) hz

theorem real_orthogonal_ground_zero (s ε : ℝ) (hs : 0 ≤ s) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (hpositive : StrictGroundPositivity s Z A ε)
    (φ : Domain) (hφ : StrictPositive φ)
    (u : Domain) (hu : IsWeakEigenstate s Z A ε u) (hr : IsReal u)
    (horth : massForm φ u = 0) : u = 0 := by
  obtain ⟨hpe, hne⟩ := parts_weak_eigenstate s ε hs Z A hlower u hu
  obtain ⟨hpn, hnn⟩ := parts_nonnegative u hr
  have he : massForm φ (positivePart u) - massForm φ (negativePart u) = 0 := by
    rw [← map_sub, parts_sub]
    exact horth
  rcases parts_one_eq_zero s ε hs Z A hlower hpositive u hu hr with hp | hn
  · have hn : negativePart u = 0 := by
      by_contra hn
      have hpos := massForm_pos_of_strict φ (negativePart u) hφ (hpositive _ hne hnn hn)
      rw [hp, map_zero] at he
      linarith
    calc
      u = positivePart u - negativePart u := (parts_sub u).symm
      _ = 0 := by rw [hp, hn, sub_self]
  · have hp : positivePart u = 0 := by
      by_contra hp
      have hpos := massForm_pos_of_strict φ (positivePart u) hφ (hpositive _ hpe hpn hp)
      rw [hn, map_zero] at he
      linarith
    calc
      u = positivePart u - negativePart u := (parts_sub u).symm
      _ = 0 := by rw [hp, hn, sub_self]

theorem isReal_sub_real_smul (u v : Domain) (hu : IsReal u) (hv : IsReal v) (c : ℝ) :
    IsReal (u - c • v) := by
  unfold IsReal
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  filter_upwards [Lp.coeFn_sub (physical (Fin 3) u) (c • physical (Fin 3) v),
    Lp.coeFn_smul c (physical (Fin 3) v), hu, hv] with x hs hc hr hi
  simp only [hs, hc, Pi.sub_apply, Pi.smul_apply, Complex.sub_im, Complex.smul_im,
    hr, hi, smul_zero, sub_zero]

theorem real_eigenstate_proportional (s ε : ℝ) (hs : 0 ≤ s) (Z : N → ℝ)
    (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (hpositive : StrictGroundPositivity s Z A ε)
    (φ : Domain) (hφ : StrictPositive φ) (hφm : massSquared φ = 1)
    (hφe : IsWeakEigenstate s Z A ε φ)
    (u : Domain) (hu : IsWeakEigenstate s Z A ε u) (hr : IsReal u) :
    ∃ c : ℝ, u = c • φ := by
  let c := massForm φ u
  let v := u - c • φ
  have hve : IsWeakEigenstate s Z A ε v := weak_eigenstate_sub s ε Z A _ _ hu
    (weak_eigenstate_real_smul s ε Z A c φ hφe)
  have hvr : IsReal v := isReal_sub_real_smul u φ hr (hφ.mono (fun _ h => h.1)) c
  have horth : massForm φ v = 0 := by
    simp only [v, map_sub, map_smul, smul_eq_mul, massForm_diagonal, hφm, mul_one, c, sub_self]
  have hz := real_orthogonal_ground_zero s ε hs Z A hlower hpositive φ hφ v hve hvr horth
  exact ⟨c, sub_eq_zero.mp hz⟩

/-- Actual strict positivity of every nonnegative ground vector implies a
single complex ground line, including all complex wave functions. -/
theorem groundSpace_simple_of_strict_positivity
    (s ε : ℝ) (hs : 0 ≤ s) (Z : N → ℝ) (A : N → HFFormExtension.Position)
    (hlower : ∀ v : Domain, ε * massSquared v ≤ coulombForm s Z A v v)
    (hpositive : StrictGroundPositivity s Z A ε)
    (φ : Domain) (hφ : StrictPositive φ) (hφm : massSquared φ = 1)
    (hφe : IsWeakEigenstate s Z A ε φ) :
    ∀ u : Domain, IsWeakEigenstate s Z A ε u → ∃ c : ℂ, u = c • φ := by
  intro u hu
  obtain ⟨hre, hie⟩ := real_imag_weak_eigenstate s ε Z A hlower u hu
  obtain ⟨a, ha⟩ := real_eigenstate_proportional s ε hs Z A hlower hpositive
    φ hφ hφm hφe _ hre (realDomain_isReal u)
  obtain ⟨b, hb⟩ := real_eigenstate_proportional s ε hs Z A hlower hpositive
    φ hφ hφm hφe _ hie (imagDomain_isReal u)
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  calc
    u = realDomain (Fin 3) u + Complex.I • imagDomain (Fin 3) u :=
      (domain_decomposition (Fin 3) u).symm
    _ = ((a : ℂ) + Complex.I * (b : ℂ)) • φ := by
      rw [ha, hb, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, add_smul]

end Research.HFCoulombSimplicity
