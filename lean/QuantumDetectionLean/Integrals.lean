module
public import QuantumDetectionLean.Periodic

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open MeasureTheory Variation
open scoped Real
theorem integrate_bound {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℂ} {g G : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, ‖deriv F t‖ ≤ g t) (hg : ContinuousOn g (Icc a b))
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) :
    IntervalIntegrable (deriv F) volume a b ∧
    (∫ t in a..b, ‖deriv F t‖) ≤ G b - G a := by
  have hc : IntervalIntegrable g volume a b := ContinuousOn.intervalIntegrable (by
    rwa [uIcc_of_le hab])
  have hi : IntervalIntegrable (deriv F) volume a b := by
    refine hc.mono_fun' (measurable_deriv F).aestronglyMeasurable ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using h _ (Ioc_subset_Icc_self ht)
  refine ⟨hi,(intervalIntegral.integral_mono_on hab hi.norm hc h).trans_eq ?_⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab]) hc

namespace Channels
variable (P : Channels)
theorem middle_integral (τ : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ e b : ℝ, 0 < |e| → 2*|e| ≤ b → √b ≤ r →
    IntervalIntegrable (deriv (mid (P.J τ) e)) volume (2*|e|) b ∧
    (∫ t in (2*|e|)..b, ‖deriv (mid (P.J τ) e) t‖) ≤ C*√|e| := by
  obtain ⟨r,C,hr,hC,h⟩ := P.middle τ
  refine ⟨r,2*C,hr,by positivity,?_⟩
  intro e b he hb hr'
  have ht (t) (h' : t ∈ Icc (2*|e|) b) : 0 < t := lt_of_lt_of_le (by positivity) h'.1
  let g (t : ℝ) := C*|e| / (√t)^3
  let G (t : ℝ) := -(2*C*|e|)/√t
  have hd (t) (h' : t ∈ Icc (2*|e|) b) : HasDerivAt G (g t) t := by
    have := Real.sqrt_pos.mpr (ht t h')
    convert! (hasDerivAt_const t (-(2*C*|e|))).div
      (Real.hasDerivAt_sqrt (ht t h').ne') this.ne' using 1
    unfold g; field_simp; ring
  have hg : ContinuousOn g (Icc (2*|e|) b) := by
    apply continuousOn_const.div (continuousOn_id.sqrt.pow 3)
    exact fun t ht' => pow_ne_zero _ (Real.sqrt_pos.mpr (ht t ht')).ne'
  obtain ⟨hi,hl⟩ := integrate_bound hb (F := mid (P.J τ) e)
    (fun t h' => (h e t (ht t h') h'.1 ((Real.sqrt_le_sqrt h'.2).trans hr')).2) hg hd
  refine ⟨hi,hl.trans ?_⟩
  have h1 : G b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp; positivity) (Real.sqrt_nonneg _)
  have h2 : -G (2*|e|) ≤ 2*C*√|e| := by
    unfold G
    rw [neg_div,neg_neg,div_le_iff₀ (by positivity)]
    rw [mul_assoc (2*C)]
    gcongr
    exact (Real.sq_sqrt he.le).symm.le.trans (by rw [sq]; gcongr; linarith)
  linarith

namespace Root
variable {P} (Z : P.Root)
theorem pole_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ τ : ℝ, |τ| = 1 →
      IntervalIntegrable (deriv (fun t : ℝ => Z.errB s (τ*t))) volume (2*s^2) π ∧
      (∫ t in (2*s^2)..π, ‖deriv (fun t : ℝ => Z.errB s (τ*t)) t‖) ≤ C*s := by
  obtain ⟨C,hC,h⟩ := Z.pole_rates
  have hp := Real.pi_pos
  refine ⟨C*(1+π),by positivity,?_⟩
  filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds ((show ContinuousAt (fun s : ℝ => 2*s^2) 0 by fun_prop).eventually
      (Iio_mem_nhds (show (2:ℝ)*0^2 < π by simpa using hp)))] with s h hs hs' hb τ hτ
  change 0 < s at hs
  change s < 1 at hs'
  change 2*s^2 < π at hb
  have ht (t) (h' : t ∈ Icc (2*s^2) π) : 0 < t := lt_of_lt_of_le (by positivity) h'.1
  let f (t : ℝ) := Z.errB s (τ*t)
  let g (t : ℝ) := C*(s*s^2/t^2 + s^2)
  let G (t : ℝ) := C*(-(s*s^2)/t + s^2*t)
  have h' (t) (ht' : t ∈ Icc (2*s^2) π) : ‖deriv f t‖ ≤ g t := by
    have he : |τ*t| = t := by rw [abs_mul,hτ,one_mul,abs_of_pos (ht t ht')]
    obtain ⟨hf,_,hd⟩ := h (τ*t) (by rw [he]; exact ht'.1) (by rw [he]; exact ht'.2)
    have hdt : HasDerivAt (fun t : ℝ => τ*t) τ t := by simpa using (hasDerivAt_id' t).const_mul τ
    change ‖deriv (Z.errB s ∘ (τ * ·)) t‖ ≤ g t
    rw [(hf.hasDerivAt.scomp t hdt).deriv,norm_smul,Real.norm_eq_abs,hτ,one_mul]
    rw [← sq_abs (τ*t),he] at hd
    exact hd
  have hg : ContinuousOn g (Icc (2*s^2) π) := by
    apply continuousOn_const.mul
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht' => pow_ne_zero 2 (ht t ht').ne')).add continuousOn_const
  have hd (t) (ht' : t ∈ Icc (2*s^2) π) : HasDerivAt G (g t) t := by
    convert! (((hasDerivAt_const t (-(s*s^2))).div (hasDerivAt_id' t)
      (ht t ht').ne').add ((hasDerivAt_id' t).const_mul (s^2))).const_mul C using 1
    simp [g]
  obtain ⟨hi,hl⟩ := integrate_bound hb.le h' hg hd
  refine ⟨hi,hl.trans ?_⟩
  unfold G
  rw [← mul_sub,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have e : -(s*s^2)/(2*s^2) = -s/2 := by field_simp
  rw [e]
  have h1 : -(s*s^2)/π ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp; positivity) hp.le
  nlinarith [mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) hp.le,sq_nonneg (s^2)]
