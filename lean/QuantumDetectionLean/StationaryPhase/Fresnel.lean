module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.SqrtDeriv
public import QuantumDetectionLean.StationaryPhase.Variation
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

open Complex (I)

def damp (s α L x : ℝ) := exp (-s*x^2) * cos (α+L*x^2)

lemma damp_tail {r R s L : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hs : 0 ≤ s) (hL : 0 < L) (α : ℝ) :
    |∫ x in r..R, damp s α L x| ≤ 1 / r / L := by
  let w (x : ℝ) := exp (-s*x^2) / (2*L*x)
  let v (x : ℝ) := cos (α+L*x^2) * (2*L*x)
  have hw : AntitoneOn w (Icc r R) := by
    intro x hx y hy hxy
    have xp := hr.trans_le hx.1
    unfold w
    gcongr exp ?_ / (2 * L * ?_)
    exact mul_le_mul_of_nonpos_left (by gcongr) (neg_nonpos.mpr hs)
  have cv : Continuous v := by unfold v; fun_prop
  have hp : 0 < R := hr.trans_le hrR
  obtain ⟨z,hz,h⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hrR (show 0 ≤ w R by unfold w; positivity) hw (cv.intervalIntegrable _ _)
  have e : (∫ x in r..R, damp s α L x) = ∫ x in r..R, w x * v x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hrR]
    intro x hx
    have xp := hr.trans_le hx.1
    dsimp [w,v,damp]
    field_simp
  have m : (∫ x in r..z, v x) = sin (α+L*z^2) - sin (α+L*r^2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => sin (α+L*x^2)) ?_ (cv.intervalIntegrable _ _)
    intro x _
    unfold v
    convert ((((hasDerivAt_id' x).pow 2).const_mul L).const_add α).sin using 1
    simp only [Pi.pow_apply]
    ring
  rw [e, h, m, abs_mul, abs_of_nonneg (by unfold w; positivity : 0 ≤ w r)]
  calc
    _ ≤ (1/(2*L*r))*2 := by
      apply mul_le_mul _ ((abs_sub _ _).trans (by linarith [abs_sin_le_one (α+L*z^2), abs_sin_le_one (α+L*r^2)])) (abs_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hs) (sq_nonneg _))) (by positivity)
    _ = _ := by field_simp

def gaussian (s α L : ℝ) :=
  (Complex.exp (α*I) * (Complex.sqrt (π / ((s:ℂ)-L*I)) / 2)).re

lemma damp_value {s : ℝ} (hs : 0 < s) (α L : ℝ) :
    Integrable (damp s α L) ∧ (∫ x in Ioi (0:ℝ), damp s α L x) = gaussian s α L := by
  let b := (s:ℂ)-L*I
  have hb : 0 < b.re := by simpa [b]
  have hi := (integrable_cexp_neg_mul_sq hb).const_mul (Complex.exp (α*I))
  have e : damp s α L = fun x : ℝ =>
      (Complex.exp (α*I) * Complex.exp (-b*(x:ℂ)^2)).re := by
    funext x
    rw [← Complex.exp_add, Complex.exp_re]
    simp [damp, b, Complex.mul_re, Complex.mul_im, pow_two]
  rw [e]
  refine ⟨hi.re, ?_⟩
  refine (integral_re (hi.integrableOn (s := Ioi 0))).trans ?_
  rw [integral_const_mul, integral_gaussian_complex_Ioi hb]
  simp [gaussian, Complex.sqrt, b]

lemma damp_bound {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) (α : ℝ) :
    |(∫ x in (0:ℝ)..r, damp s α L x) - gaussian s α L| ≤ 1/r/L := by
  obtain ⟨hi,h⟩ := damp_value hs α L
  rw [← h, ← intervalIntegral.integral_interval_add_Ioi hi.integrableOn
    (hi.integrableOn (s := Ioi r)), sub_add_cancel_left, abs_neg]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi r hi.integrableOn tendsto_id).abs ?_
  filter_upwards [eventually_ge_atTop r] with R hR using damp_tail hr hR hs.le hL α

lemma gaussian_zero {L : ℝ} (hL : 0 < L) (α : ℝ) :
    gaussian 0 α L = √(π/L) / 2 * cos (α+π/4) := by
  have h : (π:ℂ) / (↑(0:ℝ)-L*I) = ↑(π/L)*I := by
    push_cast
    field_simp
    linear_combination (L:ℂ)*Complex.I_sq
  have e (v : ℝ) (hv : 0 < v) : Complex.sqrt ((v:ℂ)*I) = ↑(√v * √2 / 2) * (1+I) := by
    rw [Complex.sqrt_eq_real_add_ite]
    have hv' : √(v/2) = √v * √2 / 2 := by
      rw [Real.sqrt_div hv.le]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp [abs_of_pos hv, hv.le, hv', mul_add]
  rw [gaussian, h, e (π/L) (by positivity)]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, cos_add,
    cos_pi_div_four, sin_pi_div_four]
  ring

theorem fresnel_bound {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (α : ℝ) :
    |(∫ x in (0:ℝ)..r, cos (α+L*x^2)) - √(π/L)/2 * cos (α+π/4)| ≤ 1/r/L := by
  have hd : Continuous (fun s => ∫ x in (0:ℝ)..r, damp s α L x) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry damp
    fun_prop
  have hg : ContinuousAt (fun s => gaussian s α L) 0 := by
    have hn : (↑(0:ℝ)-L*I : ℂ) ≠ 0 := by simp [hL.ne']
    have hv : ContinuousAt (fun s : ℝ => (π:ℂ) / ((s:ℂ)-L*I)) 0 := by fun_prop
    have hh := (Complex.continuousAt_sqrt (z := (π:ℂ) / (↑(0:ℝ)-L*I))
      (Or.inl (by simp [Complex.div_re]))).comp (f := fun s : ℝ => (π:ℂ) / ((s:ℂ)-L*I)) (x := 0) hv
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (hh.div_const 2))
  have he := le_of_tendsto (((hd.continuousAt.sub hg).abs.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), |(∫ x in (0:ℝ)..r, damp s α L x) - gaussian s α L| ≤ 1/r/L from
      by filter_upwards [self_mem_nhdsWithin] with s hs using damp_bound hs hL hr α)
  simpa [gaussian_zero hL, damp] using he

#print axioms fresnel_bound

theorem fresnel {L : ℝ} (hL : 0 < L) (α : ℝ) :
    Tendsto (fun r : ℝ => ∫ x in (0:ℝ)..r, cos (α+L*x^2)) atTop
      (𝓝 (√(π/L)/2 * cos (α+π/4))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr using fresnel_bound hL hr α
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const L

#print axioms fresnel

