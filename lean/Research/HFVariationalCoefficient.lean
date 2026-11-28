import Research.HFNonlinear
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Second-order comparison from genuine variational trial energies

This scalar step keeps both optimizing energies and their common first-order
term. It will be applied to a physical HF state plus a double excitation.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace Research.HFVariationalCoefficient

open Filter Set
open scoped Topology

def trialValue (E m h b : ℝ → ℝ) (d w t lam : ℝ) : ℝ :=
  (E lam + 2 * t * lam * h lam + 2 * t * lam ^ 2 * b lam +
    t ^ 2 * lam ^ 2 * d + t ^ 2 * lam ^ 3 * w) /
      (1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2)

def trialQuotient (E m h b : ℝ → ℝ) (d w t lam : ℝ) : ℝ :=
  (2 * t * (h lam / lam - E lam * (m lam / lam)) + 2 * t * b lam +
    t ^ 2 * (d - E lam) + t ^ 2 * lam * w) /
      (1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2)

theorem trial_difference (E m h b : ℝ → ℝ) (d w t lam : ℝ) (hlam : lam ≠ 0)
    (hden : 1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2 ≠ 0) :
    trialValue E m h b d w t lam - E lam = lam ^ 2 * trialQuotient E m h b d w t lam := by
  unfold trialValue trialQuotient
  field_simp
  ring

theorem zero_slope_quotient {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : HasDerivAt f 0 0) :
    Tendsto (fun t => f t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := hf.tendsto_slope_zero_right
  simpa only [zero_add, h0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

theorem trialQuotient_tendsto (E m h b : ℝ → ℝ) (d w t : ℝ)
    (hE : ContinuousAt E 0) (hb : ContinuousAt b 0)
    (hm0 : m 0 = 0) (hh0 : h 0 = 0)
    (hm : HasDerivAt m 0 0) (hh : HasDerivAt h 0 0) :
    Tendsto (trialQuotient E m h b d w t) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * t * b 0 + t ^ 2 * (d - E 0))) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have he := hE.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hbb := hb.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hms := hm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hmq := zero_slope_quotient hm0 hm
  have hhq := zero_slope_quotient hh0 hh
  have hnum := ((((hhq.sub (he.mul hmq)).const_mul (2 * t)).add
    (hbb.const_mul (2 * t))).add (((tendsto_const_nhds (x := d)).sub he).const_mul (t ^ 2))).add
      ((hi.const_mul (t ^ 2)).mul_const w)
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hi.const_mul (2 * t)).mul hms)).add
    ((hi.pow 2).const_mul (t ^ 2))
  have hnz : (1 : ℝ) + 2 * t * 0 * m 0 + t ^ 2 * 0 ^ 2 ≠ 0 := by ring_nf; norm_num
  have hout := hnum.div hden hnz
  simpa only [trialQuotient, mul_zero, zero_mul, sub_zero, zero_add, add_zero,
    zero_pow (by decide : 2 ≠ 0), div_one] using hout

/-- The optimized correlation coefficient is bounded by the double-excitation
trial improvement. The two first-order coefficients cancel exactly. -/
theorem correlation_coefficient_le_trial
    (Eexact Ehf Rexact Rhf m h b : ℝ → ℝ) (e a cexact chf d w t : ℝ)
    (he : ∀ lam, Eexact lam = e + lam * a + lam ^ 2 * cexact + lam ^ 3 * Rexact lam)
    (hhf : ∀ lam, Ehf lam = e + lam * a + lam ^ 2 * chf + lam ^ 3 * Rhf lam)
    (hRe : ContinuousAt Rexact 0) (hRh : ContinuousAt Rhf 0)
    (hEhf : ContinuousAt Ehf 0) (hb : ContinuousAt b 0)
    (hm0 : m 0 = 0) (hh0 : h 0 = 0)
    (hm : HasDerivAt m 0 0) (hh : HasDerivAt h 0 0)
    (htrial : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      Eexact lam ≤ trialValue Ehf m h b d w t lam) :
    cexact - chf ≤ 2 * t * b 0 + t ^ 2 * (d - e) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have he0 : Ehf 0 = e := by
    simpa using hhf 0
  have hleft : Tendsto (fun lam => cexact - chf + lam * (Rexact lam - Rhf lam))
      (𝓝[>] (0 : ℝ)) (𝓝 (cexact - chf)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add
      (hi.mul ((hRe.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).sub
        (hRh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))))
  have hright := trialQuotient_tendsto Ehf m h b d w t hEhf hb hm0 hh0 hm hh
  rw [he0] at hright
  have hdenlim : Tendsto (fun lam => 1 + 2 * t * lam * m lam + t ^ 2 * lam ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hd := ((tendsto_const_nhds (x := (1 : ℝ))).add ((hi.const_mul (2 * t)).mul
      (hm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))))).add
      ((hi.pow 2).const_mul (t ^ 2))
    simpa only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using hd
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [htrial, self_mem_nhdsWithin,
    hdenlim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with lam ht hl hd
  have hlpos : 0 < lam := hl
  have hident : Eexact lam - Ehf lam =
      lam ^ 2 * (cexact - chf + lam * (Rexact lam - Rhf lam)) := by
    rw [he, hhf]
    ring
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hlpos)).mp
  rw [← hident]
  calc
    _ ≤ trialValue Ehf m h b d w t lam - Ehf lam := sub_le_sub_right ht _
    _ = _ := trial_difference Ehf m h b d w t lam hlpos.ne' (ne_of_gt hd)

theorem optimal_double_trial (b k : ℝ) (hk : 0 < k) :
    2 * (-b / k) * b + (-b / k) ^ 2 * k = -(b ^ 2 / k) := by
  field_simp
  ring

end Research.HFVariationalCoefficient
