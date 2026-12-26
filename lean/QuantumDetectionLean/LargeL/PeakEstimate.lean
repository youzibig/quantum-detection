module

public import QuantumDetectionLean.LargeL.Interface
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology Real ComplexConjugate

namespace QD.LargeL

set_option maxHeartbeats 1000000

/-!
# Uniform Peak `L^2` Estimate (Page 12, Eq. (26)) and Local Peak Integral

This file proves:
1. Elementary complex lower/upper bounds on `e^{α + i t} - 1` and the peak template `ℬ(t)`.
2. **Eq. (26)** (`uniform_peak_L2_estimate`): from the three pointwise bounds in `PeakPointwiseInput`
   on `|t| ≤ ε/2` and boundedness on `ε/2 ≤ |t| ≤ 3ε`,
   `∫_{-π}^{π} ‖(1 - χ(t)) F_-(L, ε, t) - ℬ(t)‖^2 dt / (2π) ≤ K ε` uniformly for `L √ε ≤ M`.
3. Exact Fourier expansion, Parseval `L^2` norm, and geometric tail of `ℬ(t)`:
   `(2π)⁻¹ ∫_{-π}^π ‖ℬ(t)‖^2 dt = 4 o ε^2 e^{-2b} / (e^{2α} - 1) = 2 o η e^{-2b} / λ + O(η δ)`.
4. Local peak integral (`local_peak_integral_asymptotic`):
   `|(2π)⁻¹ ∫_{-ε}^{ε} ‖F_-(L, ε, t)‖^2 dt - 2 o η e^{-2b} / λ| ≤ C_loc η^{3/2}`.
-/

/-! ### Section 1: Elementary bounds on `e^{α + i t} - 1` and `ℬ(t)` -/

/-- Exact modulus-squared identity `‖e^{α + i t} - 1‖^2 = (e^α - 1)^2 + 4 e^α sin^2(t/2)`. -/
lemma norm_exp_add_mul_I_sub_one_sq (alpha t : ℝ) :
    ‖Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1‖ ^ 2 =
      (Real.exp alpha - 1) ^ 2 + 4 * Real.exp alpha * Real.sin (t / 2) ^ 2 := by
  have hexp : Complex.exp ((alpha : ℂ) + I * (t : ℂ)) =
      (Real.exp alpha : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * I) := by
    rw [Complex.exp_add, Complex.ofReal_exp, mul_comm I (t : ℂ), Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((Real.exp alpha : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * I) - 1).re =
      Real.exp alpha * Real.cos t - 1 := by
    rw [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have him : ((Real.exp alpha : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * I) - 1).im =
      Real.exp alpha * Real.sin t := by
    rw [Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
    ring
  rw [hre, him]
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul' (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have hcs := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  have hsc := Real.sin_sq_add_cos_sq t
  have htmp : (Real.exp alpha * Real.cos t - 1) * (Real.exp alpha * Real.cos t - 1) +
      Real.exp alpha * Real.sin t * (Real.exp alpha * Real.sin t) =
      Real.exp alpha ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) - 2 * Real.exp alpha * Real.cos t + 1 := by
    ring
  rw [htmp, hsc, hcos]
  ring

/-- Lower bound `‖e^{α + i t} - 1‖ ≥ (α + |t|) / (√2 π)` for `α > 0` and `|t| ≤ π`. -/
lemma norm_exp_add_mul_I_sub_one_ge {alpha t : ℝ} (halpha : 0 < alpha) (ht : |t| ≤ π) :
    (alpha + |t|) / (Real.sqrt 2 * π) ≤ ‖Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1‖ := by
  have hpi : 0 < π := Real.pi_pos
  have hdenom : 0 < Real.sqrt 2 * π := by positivity
  have hsq_id := norm_exp_add_mul_I_sub_one_sq alpha t
  have hexp_ge1 : 1 ≤ Real.exp alpha := Real.one_le_exp halpha.le
  have hexp_sub : alpha ≤ Real.exp alpha - 1 := by linarith [Real.add_one_le_exp alpha]
  have hsin_ge : |t| / π ≤ |Real.sin (t / 2)| := by
    have hhalf : |t| / 2 ≤ π / 2 := by linarith
    have hms := Real.mul_le_sin (div_nonneg (abs_nonneg t) two_pos.le) hhalf
    have hsin_abs : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [abs_of_nonneg h]))]
      · rw [abs_of_neg h, neg_div, Real.sin_neg, abs_of_nonpos]
        have h1 : 0 ≤ Real.sin ((-t) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h])
        have h2 : Real.sin ((-t) / 2) = -Real.sin (t / 2) := by rw [neg_div, Real.sin_neg]
        linarith
    rw [← hsin_abs]
    have hcalc : 2 / π * (|t| / 2) = |t| / π := by field_simp
    linarith
  have h1 : alpha ^ 2 ≤ (Real.exp alpha - 1) ^ 2 :=
    pow_le_pow_left₀ halpha.le hexp_sub 2
  have h2 : (|t| / π) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rwa [sq_abs] at this
  have h3 : 4 * (|t| / π) ^ 2 ≤ 4 * Real.exp alpha * Real.sin (t / 2) ^ 2 := by
    have hnonneg : 0 ≤ Real.sin (t / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hpi_ge1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
  have hpi_sq_ge1 : (1 : ℝ) ≤ π ^ 2 := by nlinarith
  have h4 : (alpha ^ 2 + |t| ^ 2) / π ^ 2 ≤ ‖Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1‖ ^ 2 := by
    rw [hsq_id]
    have ha_div : alpha ^ 2 / π ^ 2 ≤ alpha ^ 2 := div_le_self (sq_nonneg alpha) hpi_sq_ge1
    have ht_div : |t| ^ 2 / π ^ 2 = (|t| / π) ^ 2 := by ring
    have hsum : (alpha ^ 2 + |t| ^ 2) / π ^ 2 = alpha ^ 2 / π ^ 2 + (|t| / π) ^ 2 := by ring
    linarith [sq_nonneg (|t| / π)]
  have h5 : ((alpha + |t|) / (Real.sqrt 2 * π)) ^ 2 ≤ (alpha ^ 2 + |t| ^ 2) / π ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hcs : (alpha + |t|) ^ 2 ≤ 2 * (alpha ^ 2 + |t| ^ 2) := by
      nlinarith [sq_nonneg (alpha - |t|)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsq_le : ((alpha + |t|) / (Real.sqrt 2 * π)) ^ 2 ≤
      ‖Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1‖ ^ 2 := h5.trans h4
  nlinarith [norm_nonneg (Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1),
    div_nonneg (add_nonneg halpha.le (abs_nonneg t)) hdenom.le]

lemma exp_add_mul_I_sub_one_ne_zero {alpha t : ℝ} (halpha : 0 < alpha) (ht : |t| ≤ π) :
    Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1 ≠ 0 := by
  intro h0
  have hge := norm_exp_add_mul_I_sub_one_ge halpha ht
  rw [h0, norm_zero] at hge
  have hpos : 0 < (alpha + |t|) / (Real.sqrt 2 * π) :=
    div_pos (by linarith [abs_nonneg t]) (by positivity)
  linarith

lemma norm_oddInd_le_one (L : ℕ) : |oddInd L| ≤ 1 := by
  unfold oddInd; split_ifs <;> norm_num

lemma oddInd_nonneg (L : ℕ) : 0 ≤ oddInd L := by
  unfold oddInd; split_ifs <;> norm_num

lemma oddInd_sq (L : ℕ) : oddInd L ^ 2 = oddInd L := by
  unfold oddInd; split_ifs <;> norm_num

/-- Pointwise bound `‖ℬ(t)‖ ≤ (2 √2 π) ε / (α + |t|)` on `|t| ≤ π` (p. 12). -/
lemma norm_peakTemplate_le {L : ℕ} {eps alpha b t : ℝ}
    (heps : 0 < eps) (halpha : 0 < alpha) (hb : 0 ≤ b) (ht : |t| ≤ π) :
    ‖peakTemplate (oddInd L) eps alpha b t‖ ≤ (2 * Real.sqrt 2 * π) * eps / (alpha + |t|) := by
  unfold peakTemplate
  rw [norm_div]
  have hnum : ‖-2 * I * (oddInd L : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))‖ ≤ 2 * eps := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg heps.le,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
    have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : |oddInd L| * Real.exp (-b) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le ho).trans hexp
    nlinarith
  have hden := norm_exp_add_mul_I_sub_one_ge halpha ht
  have hpos : 0 < (alpha + |t|) / (Real.sqrt 2 * π) :=
    div_pos (by linarith [abs_nonneg t]) (by positivity)
  calc
    ‖-2 * I * (oddInd L : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))‖ /
        ‖Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1‖
      ≤ (2 * eps) / ((alpha + |t|) / (Real.sqrt 2 * π)) :=
        div_le_div₀ (by positivity) hnum hpos hden
    _ = (2 * Real.sqrt 2 * π) * eps / (alpha + |t|) := by field_simp

/-- Simple-pole expansion bound: for `0 < ‖z‖ ≤ 1/2`, `‖(e^z - 1)⁻¹ - z⁻¹‖ ≤ 2`. -/
lemma norm_inv_exp_sub_one_sub_inv_le {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) :
    ‖(Complex.exp z - 1)⁻¹ - z⁻¹‖ ≤ 2 := by
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have htaylor : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hz1
  have hlow : ‖z‖ / 2 ≤ ‖Complex.exp z - 1‖ := by
    have htri : ‖z‖ - ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z - 1 - z‖ := by
      have h := norm_sub_norm_le z (Complex.exp z - 1)
      have heq : z - (Complex.exp z - 1) = -(Complex.exp z - 1 - z) := by ring
      rw [heq, norm_neg] at h
      exact h
    nlinarith [norm_nonneg z]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hez_ne : Complex.exp z - 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlow; linarith
  have halg : (Complex.exp z - 1)⁻¹ - z⁻¹ = -(Complex.exp z - 1 - z) / (z * (Complex.exp z - 1)) := by
    field_simp; ring
  rw [halg, norm_div, norm_neg, norm_mul]
  calc
    ‖Complex.exp z - 1 - z‖ / (‖z‖ * ‖Complex.exp z - 1‖)
      ≤ ‖z‖ ^ 2 / (‖z‖ * (‖z‖ / 2)) := by
        apply div_le_div₀ (sq_nonneg _) htaylor (by positivity)
        exact mul_le_mul_of_nonneg_left hlow hzpos.le
    _ = 2 := by field_simp

/-- Simple-pole comparison on `|t| ≤ ε/2`:
`‖ℬ(t) - (-2 i c o e^{-b}) / (η (R + i c y))‖ ≤ 4 ε` when `λ δ + ε/2 ≤ 1/2`. -/
lemma norm_peakTemplate_sub_pole_le {A R eps : ℝ} {L : ℕ} {t : ℝ}
    (hA : 0 < A) (hR : 0 < R) (heps : 0 < eps)
    (hsmall : (R / (Real.sqrt (2 * A))⁻¹) * (eps * Real.sqrt eps) + eps / 2 ≤ 1 / 2)
    (ht : |t| ≤ eps / 2) :
    let c := (Real.sqrt (2 * A))⁻¹
    let lam := R / c
    let eta := Real.sqrt eps
    let delta := eps * eta
    let b := (L : ℝ) * Real.sqrt (2 * eps / A)
    let y := t / delta
    ‖peakTemplate (oddInd L) eps (lam * delta) b t -
        (-2 * I * (c : ℂ) * (oddInd L : ℂ) * Complex.exp (-(b : ℂ))) /
          ((eta : ℂ) * ((R : ℂ) + I * (c : ℂ) * (y : ℂ)))‖ ≤ 4 * eps := by
  intro c lam eta delta b y
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlam_pos : 0 < lam := div_pos hR hc_pos
  have heta_pos : 0 < eta := Real.sqrt_pos.mpr heps
  have hdelta_pos : 0 < delta := mul_pos heps heta_pos
  have halpha_pos : 0 < lam * delta := mul_pos hlam_pos hdelta_pos
  set z : ℂ := ((lam * delta : ℝ) : ℂ) + I * (t : ℂ)
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [z] at hre
    rcases hre with h | h <;> linarith
  have hz_norm : ‖z‖ ≤ 1 / 2 := by
    have h1 : ‖z‖ ≤ ‖((lam * delta : ℝ) : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg halpha_pos.le, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h1
    have hsm : lam * delta + eps / 2 ≤ 1 / 2 := hsmall
    linarith
  -- Algebraic identity: `(-2 i c o e^{-b}) / (η (R + i c (t/δ))) = (-2 i o ε e^{-b}) / z`
  have hpole_eq :
      (-2 * I * (c : ℂ) * (oddInd L : ℂ) * Complex.exp (-(b : ℂ))) /
        ((eta : ℂ) * ((R : ℂ) + I * (c : ℂ) * (y : ℂ))) =
      (-2 * I * (oddInd L : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))) * z⁻¹ := by
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have heta_ne : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta_pos.ne'
    have hdelta_ne : (delta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdelta_pos.ne'
    have heta_delta : (delta : ℂ) / (eta : ℂ) = (eps : ℂ) := by
      dsimp only [delta]; push_cast; field_simp
    have hden_eq : (eta : ℂ) * ((R : ℂ) + I * (c : ℂ) * (y : ℂ)) =
        ((c : ℂ) / (eps : ℂ)) * z := by
      dsimp only [z, y, lam, delta]
      push_cast
      have heps_ne : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps.ne'
      field_simp
    rw [hden_eq]
    have heps_ne : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps.ne'
    field_simp
  rw [hpole_eq]
  unfold peakTemplate
  rw [div_eq_mul_inv, ← mul_sub, norm_mul]
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hnum : ‖-2 * I * (oddInd L : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))‖ ≤ 2 * eps := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg heps.le,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
    have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : |oddInd L| * Real.exp (-b) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le ho).trans hexp
    nlinarith
  have hinv := norm_inv_exp_sub_one_sub_inv_le hz_ne hz_norm
  calc
    ‖-2 * I * (oddInd L : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))‖ *
        ‖(Complex.exp z - 1)⁻¹ - z⁻¹‖
      ≤ (2 * eps) * 2 := mul_le_mul hnum hinv (norm_nonneg _) (by positivity)
    _ = 4 * eps := by ring

/-! ### Section 2: Uniform Peak `L^2` Estimate (Page 12, Eq. (26)) -/

/-- Lower bound `‖R + i c y‖ ≥ min(R, c) / √2 * (1 + |y|)` for `R, c > 0`. -/
lemma norm_D0_lower {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (y : ℝ) :
    (min R c / Real.sqrt 2) * (1 + |y|) ≤ ‖(R : ℂ) + I * (c : ℂ) * (y : ℂ)‖ := by
  have hmin : 0 < min R c := lt_min hR hc
  have hnsq : ‖(R : ℂ) + I * (c : ℂ) * (y : ℂ)‖ ^ 2 = R ^ 2 + (c * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have h1 : (min R c) ^ 2 * (1 + y ^ 2) ≤ R ^ 2 + (c * y) ^ 2 := by
    have hm1 : (min R c) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hmin.le (min_le_left R c) 2
    have hm2 : (min R c) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hmin.le (min_le_right R c) 2
    nlinarith [sq_nonneg y]
  have h2 : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
    have : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (1 - |y|)]
  have hsq : ((min R c / Real.sqrt 2) * (1 + |y|)) ^ 2 ≤
      ‖(R : ℂ) + I * (c : ℂ) * (y : ℂ)‖ ^ 2 := by
    rw [hnsq, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    have h3 : min R c ^ 2 / 2 * (1 + |y|) ^ 2 ≤ min R c ^ 2 * (1 + y ^ 2) := by
      have hnn : 0 ≤ min R c ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have h1_nn : 0 ≤ 1 + |y| := by linarith [abs_nonneg y]
  nlinarith [norm_nonneg ((R : ℂ) + I * (c : ℂ) * (y : ℂ)),
    mul_nonneg (div_nonneg hmin.le (Real.sqrt_nonneg 2)) h1_nn]

/-- Elementary integral `∫_a^b t^{-2} dt = a^{-1} - b^{-1} ≤ a^{-1}` for `0 < a ≤ b`. -/
lemma integral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (t ^ 2)⁻¹ ≤ a⁻¹ := by
  have hcont : ContinuousOn (fun t : ℝ => -t⁻¹) (Icc a b) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id fun t ht => ?_)
    linarith [ht.1]
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun x : ℝ => -x⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_trans ha ht.1).ne'
    have h := (hasDerivAt_inv ht0).neg
    have hfun : -(fun y : ℝ => y⁻¹) = (fun x : ℝ => -x⁻¹) := rfl
    rw [hfun, neg_neg] at h
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have : 0 ≤ b⁻¹ := inv_nonneg.mpr hbpos.le
  linarith

/-- **Uniform peak `L^2` estimate (Page 12, Eq. (26))**:
Under `PeakPointwiseInput`, for every `0 < eps ≤ eps0` (with `eps0` depending only on `A, R`)
and every `L` with `L √eps ≤ M` and every smooth cutoff `χ : SmoothCutoff eps C_chi`,
`(2π)⁻¹ ∫_{-π}^π ‖(1 - χ(t)) F_-(L, eps, t) - ℬ(t)‖^2 dt ≤ K * eps`,
where `K ≥ 0` depends only on the data in `inp` (not on `L, eps, χ`). -/
theorem uniform_peak_L2_estimate (inp : PeakPointwiseInput) :
    ∃ (eps0 K : ℝ), 0 < eps0 ∧ 0 ≤ K ∧
      ∀ (L : ℕ) (eps C_chi : ℝ) (cut : SmoothCutoff eps C_chi),
        0 < eps → eps ≤ eps0 → (L : ℝ) * Real.sqrt eps ≤ inp.M →
        let c := (Real.sqrt (2 * inp.A))⁻¹
        let lam := inp.R / c
        let delta := eps * Real.sqrt eps
        let b := (L : ℝ) * Real.sqrt (2 * eps / inp.A)
        (2 * π)⁻¹ * ∫ t in (-π)..π,
            ‖((1 - cut.χ t : ℝ) : ℂ) * inp.F_minus L eps t -
              peakTemplate (oddInd L) eps (lam * delta) b t‖ ^ 2 ≤ K * eps := by
  let c := (Real.sqrt (2 * inp.A))⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; have := inp.hA; positivity
  let lam := inp.R / c
  have hlam_pos : 0 < lam := div_pos inp.hR hc_pos
  -- Choose `eps0` small enough that `3 * eps0 ≤ π`, `√eps0 ≤ 1/2`, and `lam * eps0^(3/2) + eps0/2 ≤ 1/2`
  let eps0 := min (1 / 4) (min (π / 6) (1 / (4 * (lam + 1))))
  have heps0_pos : 0 < eps0 := by
    dsimp only [eps0]
    refine lt_min (by norm_num) (lt_min (by positivity) (div_pos one_pos (by linarith)))
  let c0 := min inp.R c / Real.sqrt 2
  have hc0_pos : 0 < c0 := div_pos (lt_min inp.hR hc_pos) (Real.sqrt_pos.mpr two_pos)
  let C4 := inp.C3 / inp.c1 + 2 * c * inp.C2 / (inp.c1 * c0)
  have hC4_nn : 0 ≤ C4 := by
    dsimp only [C4]; have := inp.hC2; have := inp.hC3; have := inp.hc1; positivity
  let CB := 2 * Real.sqrt 2 * π
  have hCB_nn : 0 ≤ CB := by dsimp only [CB]; positivity
  let K := (2 * π)⁻¹ * ((C4 + 4) ^ 2 + 10 * inp.CF ^ 2 + 8 * CB ^ 2)
  refine ⟨eps0, K, heps0_pos, by dsimp only [K]; positivity, ?_⟩
  intro L eps C_chi cut heps heps_le hLM
  dsimp only
  set eta := Real.sqrt eps
  set delta := eps * eta
  set alpha := lam * delta
  set b := (L : ℝ) * Real.sqrt (2 * eps / inp.A)
  have heta_pos : 0 < eta := Real.sqrt_pos.mpr heps
  have hdelta_pos : 0 < delta := mul_pos heps heta_pos
  have halpha_pos : 0 < alpha := mul_pos hlam_pos hdelta_pos
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have heps_quarter : eps ≤ 1 / 4 := heps_le.trans (min_le_left _ _)
  have h3eps_lt_pi : 3 * eps ≤ π := by
    have h1 : eps ≤ π / 6 := heps_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have heta_le_half : eta ≤ 1 / 2 := by
    have : Real.sqrt eps ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt heps_quarter
    rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num] at this
  have hsmall : lam * delta + eps / 2 ≤ 1 / 2 := by
    have h1 : eps ≤ 1 / (4 * (lam + 1)) := heps_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : eps * (lam + 1) ≤ 1 / 4 := by
      have hpos : 0 < lam + 1 := by linarith
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      have hcalc : 1 / (4 * (lam + 1)) * (lam + 1) = 1 / 4 := by field_simp
      linarith
    have h3 : lam * delta ≤ lam * eps := by
      dsimp only [delta]
      have : eta ≤ 1 := by linarith
      nlinarith
    nlinarith
  let g : ℝ → ℝ := fun t =>
    ‖((1 - cut.χ t : ℝ) : ℂ) * inp.F_minus L eps t -
      peakTemplate (oddInd L) eps alpha b t‖ ^ 2
  -- Step 1: Pointwise bound on the inner region `|t| ≤ ε/2`: `g(t) ≤ (C4 + 4)^2`
  have hinner_pt : ∀ t : ℝ, |t| ≤ eps / 2 → g t ≤ (C4 + 4) ^ 2 := by
    intro t ht
    have hchi0 : cut.χ t = 0 := cut.zero_on_inner t (by linarith)
    dsimp only [g]
    rw [hchi0, sub_zero, Complex.ofReal_one, one_mul]
    set y := t / delta
    set w := 1 + |y|
    have hw_pos : 0 < w := by dsimp only [w]; linarith [abs_nonneg y]
    have hD_low : inp.c1 * w ≤ ‖inp.D_scaled L eps y‖ := inp.D_lower L eps heps hLM t ht
    have hD0_low : c0 * w ≤ ‖(inp.R : ℂ) + I * (c : ℂ) * (y : ℂ)‖ :=
      norm_D0_lower inp.hR hc_pos y
    have hD_pos : 0 < ‖inp.D_scaled L eps y‖ := lt_of_lt_of_le (mul_pos inp.hc1 hw_pos) hD_low
    have hD0_pos : 0 < ‖(inp.R : ℂ) + I * (c : ℂ) * (y : ℂ)‖ :=
      lt_of_lt_of_le (mul_pos hc0_pos hw_pos) hD0_low
    have hD_ne : inp.D_scaled L eps y ≠ 0 := norm_pos_iff.mp hD_pos
    have hD0_ne : ((inp.R : ℂ) + I * (c : ℂ) * (y : ℂ)) ≠ 0 := norm_pos_iff.mp hD0_pos
    set D0 : ℂ := (inp.R : ℂ) + I * (c : ℂ) * (y : ℂ)
    set P0 : ℂ := -2 * I * (c : ℂ) * (oddInd L : ℂ) * Complex.exp (-(b : ℂ))
    have hP0_bound : ‖P0‖ ≤ 2 * c := by
      dsimp only [P0]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Real.norm_eq_abs,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
      have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hprod : |oddInd L| * Real.exp (-b) ≤ 1 := by
        calc
          |oddInd L| * Real.exp (-b) ≤ 1 * 1 := mul_le_mul ho hexp (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      nlinarith
    -- `η w = η + |t| / ε ≤ 1/2 + 1/2 = 1`
    have hetaw : eta * w ≤ 1 := by
      have hy_abs : eta * |y| = |t| / eps := by
        dsimp only [y, delta]
        rw [abs_div, abs_of_pos (mul_pos heps heta_pos)]
        field_simp
      have : eta * w = eta + eta * |y| := by dsimp only [w]; ring
      rw [this, hy_abs]
      have hteps : |t| / eps ≤ 1 / 2 := (div_le_iff₀ heps).mpr (by linarith)
      linarith
    have hquot := inp.quotient_eq L eps heps hLM t ht
    have hDdiff := inp.D_diff L eps heps hLM t ht
    have hPdiff := inp.P_diff L eps heps hLM t ht
    have hdiff_eta : ‖(eta : ℂ) * inp.F_minus L eps t - P0 / D0‖ ≤ C4 * eta := by
      rw [hquot]
      have halg : inp.P_scaled L eps y / inp.D_scaled L eps y - P0 / D0 =
          (inp.P_scaled L eps y - P0) / inp.D_scaled L eps y +
          P0 * (D0 - inp.D_scaled L eps y) / (inp.D_scaled L eps y * D0) := by
        field_simp; ring
      rw [halg]
      have hterm1 : ‖(inp.P_scaled L eps y - P0) / inp.D_scaled L eps y‖ ≤ (inp.C3 / inp.c1) * eta := by
        rw [norm_div]
        calc
          ‖inp.P_scaled L eps y - P0‖ / ‖inp.D_scaled L eps y‖
            ≤ (inp.C3 * eta * w) / (inp.c1 * w) :=
              div_le_div₀ (by have := inp.hC3; positivity) hPdiff (mul_pos inp.hc1 hw_pos) hD_low
          _ = (inp.C3 / inp.c1) * eta := by field_simp
      have hterm2 : ‖P0 * (D0 - inp.D_scaled L eps y) / (inp.D_scaled L eps y * D0)‖ ≤
          (2 * c * inp.C2 / (inp.c1 * c0)) * eta := by
        rw [norm_div, norm_mul P0, norm_mul (inp.D_scaled L eps y), norm_sub_rev]
        have hnum : ‖P0‖ * ‖inp.D_scaled L eps y - D0‖ ≤ (2 * c) * (inp.C2 * eta ^ 2 * w ^ 3) :=
          mul_le_mul hP0_bound hDdiff (norm_nonneg _) (by positivity)
        have hden : (inp.c1 * w) * (c0 * w) ≤ ‖inp.D_scaled L eps y‖ * ‖D0‖ :=
          mul_le_mul hD_low hD0_low (by positivity) hD_pos.le
        calc
          ‖P0‖ * ‖inp.D_scaled L eps y - D0‖ / (‖inp.D_scaled L eps y‖ * ‖D0‖)
            ≤ ((2 * c) * (inp.C2 * eta ^ 2 * w ^ 3)) / ((inp.c1 * w) * (c0 * w)) :=
              div_le_div₀ (by have := inp.hC2; positivity) hnum
                (mul_pos (mul_pos inp.hc1 hw_pos) (mul_pos hc0_pos hw_pos)) hden
          _ = (2 * c * inp.C2 / (inp.c1 * c0)) * eta * (eta * w) := by
              have hwne : w ≠ 0 := hw_pos.ne'
              field_simp
          _ ≤ (2 * c * inp.C2 / (inp.c1 * c0)) * eta * 1 := by
              have hcoef : 0 ≤ (2 * c * inp.C2 / (inp.c1 * c0)) * eta := by
                have := inp.hC2; have := inp.hc1; positivity
              exact mul_le_mul_of_nonneg_left hetaw hcoef
          _ = (2 * c * inp.C2 / (inp.c1 * c0)) * eta := mul_one _
      calc
        ‖(inp.P_scaled L eps y - P0) / inp.D_scaled L eps y +
            P0 * (D0 - inp.D_scaled L eps y) / (inp.D_scaled L eps y * D0)‖
          ≤ ‖(inp.P_scaled L eps y - P0) / inp.D_scaled L eps y‖ +
            ‖P0 * (D0 - inp.D_scaled L eps y) / (inp.D_scaled L eps y * D0)‖ := norm_add_le _ _
        _ ≤ (inp.C3 / inp.c1) * eta + (2 * c * inp.C2 / (inp.c1 * c0)) * eta :=
            add_le_add hterm1 hterm2
        _ = C4 * eta := by dsimp only [C4]; ring
    have hdiff_F : ‖inp.F_minus L eps t - P0 / ((eta : ℂ) * D0)‖ ≤ C4 := by
      have heta_ne : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta_pos.ne'
      have hfactor : inp.F_minus L eps t - P0 / ((eta : ℂ) * D0) =
          ((eta : ℂ) * inp.F_minus L eps t - P0 / D0) / (eta : ℂ) := by
        field_simp
      rw [hfactor, norm_div, Complex.norm_real, Real.norm_of_nonneg heta_pos.le,
        div_le_iff₀ heta_pos]
      exact hdiff_eta
    have hpole := norm_peakTemplate_sub_pole_le (L := L) inp.hA inp.hR heps hsmall ht
    have htri : ‖inp.F_minus L eps t - peakTemplate (oddInd L) eps alpha b t‖ ≤ C4 + 4 := by
      have hsplit : inp.F_minus L eps t - peakTemplate (oddInd L) eps alpha b t =
          (inp.F_minus L eps t - P0 / ((eta : ℂ) * D0)) -
          (peakTemplate (oddInd L) eps alpha b t - P0 / ((eta : ℂ) * D0)) := by ring
      rw [hsplit]
      calc
        ‖(inp.F_minus L eps t - P0 / ((eta : ℂ) * D0)) -
            (peakTemplate (oddInd L) eps alpha b t - P0 / ((eta : ℂ) * D0))‖
          ≤ ‖inp.F_minus L eps t - P0 / ((eta : ℂ) * D0)‖ +
            ‖peakTemplate (oddInd L) eps alpha b t - P0 / ((eta : ℂ) * D0)‖ := norm_sub_le _ _
        _ ≤ C4 + 4 * eps := add_le_add hdiff_F hpole
        _ ≤ C4 + 4 := by linarith
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  -- Step 2: Pointwise bound on transition region `ε/2 ≤ |t| ≤ 3ε` and outer region `3ε ≤ |t| ≤ π`
  have hB_bound : ∀ t : ℝ, |t| ≤ π → ‖peakTemplate (oddInd L) eps alpha b t‖ ≤ CB * eps / (alpha + |t|) :=
    fun t ht => norm_peakTemplate_le heps halpha_pos hb_nn ht
  have hB_sq_outer : ∀ t : ℝ, eps / 2 ≤ |t| → |t| ≤ π →
      ‖peakTemplate (oddInd L) eps alpha b t‖ ^ 2 ≤ CB ^ 2 * eps ^ 2 * (t ^ 2)⁻¹ := by
    intro t ht1 ht2
    have htpos : 0 < |t| := lt_of_lt_of_le (by positivity) ht1
    have h1 : ‖peakTemplate (oddInd L) eps alpha b t‖ ≤ CB * eps / |t| := by
      calc
        ‖peakTemplate (oddInd L) eps alpha b t‖ ≤ CB * eps / (alpha + |t|) := hB_bound t ht2
        _ ≤ CB * eps / |t| := div_le_div_of_nonneg_left (by positivity) htpos (by linarith)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [div_pow, mul_pow, sq_abs, div_eq_mul_inv] at h2
    exact h2
  have htrans_pt : ∀ t : ℝ, eps / 2 ≤ |t| → |t| ≤ 3 * eps →
      g t ≤ 2 * inp.CF ^ 2 + 2 * CB ^ 2 * eps ^ 2 * (t ^ 2)⁻¹ := by
    intro t ht1 ht2
    have hpi_t : |t| ≤ π := ht2.trans h3eps_lt_pi
    have hF := inp.F_transition_bound L eps heps hLM t ht1 ht2
    have hchi := cut.range_bound t
    have h1chi : ‖((1 - cut.χ t : ℝ) : ℂ) * inp.F_minus L eps t‖ ≤ inp.CF := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hchi.2])]
      calc
        (1 - cut.χ t) * ‖inp.F_minus L eps t‖ ≤ 1 * inp.CF :=
          mul_le_mul (by linarith [hchi.1]) hF (norm_nonneg _) zero_le_one
        _ = inp.CF := one_mul _
    have hB := hB_sq_outer t ht1 hpi_t
    dsimp only [g]
    have hsq2 : ∀ u v : ℂ, ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      intro u v
      have h := norm_sub_le u v
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v, norm_nonneg (u - v)]
    have h1sq : ‖((1 - cut.χ t : ℝ) : ℂ) * inp.F_minus L eps t‖ ^ 2 ≤ inp.CF ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1chi 2
    linarith [hsq2 (((1 - cut.χ t : ℝ) : ℂ) * inp.F_minus L eps t)
      (peakTemplate (oddInd L) eps alpha b t)]
  have houter_pt : ∀ t : ℝ, 3 * eps ≤ |t| → |t| ≤ π →
      g t ≤ CB ^ 2 * eps ^ 2 * (t ^ 2)⁻¹ := by
    intro t ht1 ht2
    dsimp only [g]
    rw [cut.one_on_outer t ht1, sub_self, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
    exact hB_sq_outer t (by linarith) ht2
  -- Measurability & uniform boundedness of `g` on `[-π, π]` (for `IntervalIntegrable`)
  have hg_meas : Measurable g := by
    unfold g peakTemplate
    have hF := inp.F_measurable L eps
    have hχ := cut.measurable_χ
    fun_prop
  have hg_bdd : ∀ t ∈ Icc (-π) π, g t ≤ max ((C4 + 4) ^ 2) (2 * inp.CF ^ 2 + 2 * CB ^ 2 * 4) := by
    intro t ht
    have htab : |t| ≤ π := abs_le.mpr ht
    by_cases h1 : |t| ≤ eps / 2
    · exact (hinner_pt t h1).trans (le_max_left _ _)
    · push Not at h1
      have htsq : eps ^ 2 * (t ^ 2)⁻¹ ≤ 4 := by
        have h2 : (eps / 2) ^ 2 ≤ t ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h1.le 2
          rwa [sq_abs] at this
        have h3 : (t ^ 2)⁻¹ ≤ ((eps / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
        calc
          eps ^ 2 * (t ^ 2)⁻¹ ≤ eps ^ 2 * ((eps / 2) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg eps)
          _ = 4 := by field_simp; ring
      by_cases h2 : |t| ≤ 3 * eps
      · have := htrans_pt t h1.le h2
        have hCB2 : 0 ≤ 2 * CB ^ 2 := by positivity
        have hmul : 2 * CB ^ 2 * (eps ^ 2 * (t ^ 2)⁻¹) ≤ 2 * CB ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left htsq hCB2
        exact (by linarith : g t ≤ 2 * inp.CF ^ 2 + 2 * CB ^ 2 * 4).trans (le_max_right _ _)
      · push Not at h2
        have := houter_pt t h2.le htab
        have hmul : CB ^ 2 * (eps ^ 2 * (t ^ 2)⁻¹) ≤ CB ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left htsq (sq_nonneg CB)
        have hle : g t ≤ 2 * inp.CF ^ 2 + 2 * CB ^ 2 * 4 := by
          nlinarith [sq_nonneg inp.CF, sq_nonneg CB]
        exact hle.trans (le_max_right _ _)
  have hg_int : ∀ u v : ℝ, -π ≤ u → u ≤ v → v ≤ π → IntervalIntegrable g volume u v := by
    intro u v hu huv hv
    refine (intervalIntegrable_const (c := max ((C4 + 4) ^ 2) (2 * inp.CF ^ 2 + 2 * CB ^ 2 * 4))).mono_fun'
      hg_meas.aestronglyMeasurable ?_
    rw [uIoc_of_le huv]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg_bdd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Step 3: Split `∫_{-π}^π g` into 5 subintervals and integrate each bound
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-π) (-(3 * eps)) le_rfl (by linarith) (by linarith))
    (hg_int (-(3 * eps)) π (by linarith) (by linarith) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-(3 * eps)) (-(eps / 2)) (by linarith) (by linarith) (by linarith))
    (hg_int (-(eps / 2)) π (by linarith) (by linarith) le_rfl)
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-(eps / 2)) (eps / 2) (by linarith) (by linarith) (by linarith))
    (hg_int (eps / 2) π (by linarith) (by linarith) le_rfl)
  have hsplit4 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (eps / 2) (3 * eps) (by linarith) (by linarith) (by linarith))
    (hg_int (3 * eps) π (by linarith) (by linarith) le_rfl)
  -- Bound the inner interval `[-ε/2, ε/2]`
  have hI_mid : ∫ t in (-(eps / 2))..(eps / 2), g t ≤ (C4 + 4) ^ 2 * eps := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hg_int (-(eps / 2)) (eps / 2) (by linarith) (by linarith) (by linarith))
      intervalIntegrable_const (fun t ht => hinner_pt t (abs_le.mpr ht))
    simpa [intervalIntegral.integral_const, sub_neg_eq_add, add_halves, mul_comm] using h1
  -- Helper: integral of `t^{-2}` on `[u, v]` for `0 < u ≤ v` and `[-v, -u]`
  have hinv_int_pos : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume u v := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le huv]
    exact ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (lt_of_lt_of_le hu ht.1).ne'
  have hinv_int_neg : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-v) (-u) := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.2])
  have hinv_neg_eq : ∀ u v : ℝ, 0 < u → u ≤ v →
      ∫ t in (-v)..(-u), (t ^ 2)⁻¹ = ∫ t in u..v, (t ^ 2)⁻¹ := by
    intro u v hu huv
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ => (t ^ 2)⁻¹) (a := u) (b := v)
    simpa [neg_sq] using hcomp.symm
  -- Right transition `[ε/2, 3ε]` and right outer `[3ε, π]`
  have hI_rt : ∫ t in (eps / 2)..(3 * eps), g t ≤
      5 * inp.CF ^ 2 * eps + 2 * CB ^ 2 * eps ^ 2 * ∫ t in (eps / 2)..(3 * eps), (t ^ 2)⁻¹ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hg_int (eps / 2) (3 * eps) (by linarith) (by linarith) (by linarith))
      ((intervalIntegrable_const (c := 2 * inp.CF ^ 2)).add
        ((hinv_int_pos (eps / 2) (3 * eps) (by positivity) (by linarith)).const_mul (2 * CB ^ 2 * eps ^ 2)))
      (fun t ht => by
        have habs : |t| = t := abs_of_nonneg (by linarith [ht.1])
        have h := htrans_pt t (by rw [habs]; exact ht.1) (by rw [habs]; exact ht.2)
        linarith)
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := 2 * inp.CF ^ 2))
        ((hinv_int_pos (eps / 2) (3 * eps) (by positivity) (by linarith)).const_mul (2 * CB ^ 2 * eps ^ 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h1
    have hlen : (3 * eps - eps / 2) • (2 * inp.CF ^ 2) = 5 * inp.CF ^ 2 * eps := by
      simp [smul_eq_mul]; ring
    linarith
  have hI_ro : ∫ t in (3 * eps)..π, g t ≤
      2 * CB ^ 2 * eps ^ 2 * ∫ t in (3 * eps)..π, (t ^ 2)⁻¹ := by
    have h1 := intervalIntegral.integral_mono_on h3eps_lt_pi
      (hg_int (3 * eps) π (by linarith) h3eps_lt_pi le_rfl)
      ((hinv_int_pos (3 * eps) π (by positivity) h3eps_lt_pi).const_mul (2 * CB ^ 2 * eps ^ 2))
      (fun t ht => by
        have habs : |t| = t := abs_of_nonneg (by linarith [ht.1])
        have h := houter_pt t (by rw [habs]; exact ht.1) (by rw [habs]; exact ht.2)
        have hnn : 0 ≤ CB ^ 2 * eps ^ 2 * (t ^ 2)⁻¹ := by positivity
        linarith)
    rwa [intervalIntegral.integral_const_mul] at h1
  -- Left transition `[-3ε, -ε/2]` and left outer `[-π, -3ε]`
  have hI_lt : ∫ t in (-(3 * eps))..(-(eps / 2)), g t ≤
      5 * inp.CF ^ 2 * eps + 2 * CB ^ 2 * eps ^ 2 * ∫ t in (eps / 2)..(3 * eps), (t ^ 2)⁻¹ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hg_int (-(3 * eps)) (-(eps / 2)) (by linarith) (by linarith) (by linarith))
      ((intervalIntegrable_const (c := 2 * inp.CF ^ 2)).add
        ((hinv_int_neg (eps / 2) (3 * eps) (by positivity) (by linarith)).const_mul (2 * CB ^ 2 * eps ^ 2)))
      (fun t ht => by
        have habs : |t| = -t := abs_of_nonpos (by linarith [ht.2])
        have h := htrans_pt t (by rw [habs]; linarith [ht.2]) (by rw [habs]; linarith [ht.1])
        linarith)
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := 2 * inp.CF ^ 2))
        ((hinv_int_neg (eps / 2) (3 * eps) (by positivity) (by linarith)).const_mul (2 * CB ^ 2 * eps ^ 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      hinv_neg_eq (eps / 2) (3 * eps) (by positivity) (by linarith)] at h1
    have hlen : (-(eps / 2) - -(3 * eps)) • (2 * inp.CF ^ 2) = 5 * inp.CF ^ 2 * eps := by
      simp [smul_eq_mul]; ring
    linarith
  have hI_lo : ∫ t in (-π)..(-(3 * eps)), g t ≤
      2 * CB ^ 2 * eps ^ 2 * ∫ t in (3 * eps)..π, (t ^ 2)⁻¹ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hg_int (-π) (-(3 * eps)) le_rfl (by linarith) (by linarith))
      ((hinv_int_neg (3 * eps) π (by positivity) h3eps_lt_pi).const_mul (2 * CB ^ 2 * eps ^ 2))
      (fun t ht => by
        have habs : |t| = -t := abs_of_nonpos (by linarith [ht.2])
        have h := houter_pt t (by rw [habs]; linarith [ht.2]) (by rw [habs]; linarith [ht.1])
        have hnn : 0 ≤ CB ^ 2 * eps ^ 2 * (t ^ 2)⁻¹ := by positivity
        linarith)
    rwa [intervalIntegral.integral_const_mul, hinv_neg_eq (3 * eps) π (by positivity) h3eps_lt_pi] at h1
  -- Combine `[ε/2, 3ε]` and `[3ε, π]` for `t^{-2}`
  have hinv_comb : (∫ t in (eps / 2)..(3 * eps), (t ^ 2)⁻¹) + (∫ t in (3 * eps)..π, (t ^ 2)⁻¹) ≤
      (eps / 2)⁻¹ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hinv_int_pos (eps / 2) (3 * eps) (by positivity) (by linarith))
      (hinv_int_pos (3 * eps) π (by positivity) h3eps_lt_pi)]
    exact integral_inv_sq_le (by positivity) (by linarith)
  have hinv_scaled : 4 * CB ^ 2 * eps ^ 2 *
      ((∫ t in (eps / 2)..(3 * eps), (t ^ 2)⁻¹) + (∫ t in (3 * eps)..π, (t ^ 2)⁻¹)) ≤
      8 * CB ^ 2 * eps := by
    calc
      4 * CB ^ 2 * eps ^ 2 *
          ((∫ t in (eps / 2)..(3 * eps), (t ^ 2)⁻¹) + (∫ t in (3 * eps)..π, (t ^ 2)⁻¹))
        ≤ 4 * CB ^ 2 * eps ^ 2 * (eps / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_comb (by positivity)
      _ = 8 * CB ^ 2 * eps := by field_simp; ring
  have htotal : ∫ t in (-π)..π, g t ≤ ((C4 + 4) ^ 2 + 10 * inp.CF ^ 2 + 8 * CB ^ 2) * eps := by
    linarith
  calc
    (2 * π)⁻¹ * ∫ t in (-π)..π, g t
      ≤ (2 * π)⁻¹ * (((C4 + 4) ^ 2 + 10 * inp.CF ^ 2 + 8 * CB ^ 2) * eps) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = K * eps := by dsimp only [K]; ring

/-! ### Section 3: Exact Fourier series, Parseval `L^2` norm, and geometric tail of `ℬ(t)` -/

/-- The geometric series expansion of `ℬ(t)` on the circle `AddCircle (2π)`:
`ℬ(t) = ∑_{n=0}^∞ (-2 i o ε e^{-b} e^{-(n+1)α}) * fourier (-(n+1)) t`. -/
lemma hasSum_peakTemplate_fourier {o eps alpha b : ℝ} (halpha : 0 < alpha) (t : ℝ) :
    HasSum
      (fun k : ℤ =>
        AddCircle.fourier (T := 2 * π) k (t : AddCircle (2 * π)) •
          (if k < 0 then
            (-2 * I * (o : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))) *
              Complex.exp ((k : ℂ) * (alpha : ℂ))
          else 0))
      (peakTemplate o eps alpha b t) := by
  let A0 : ℂ := -2 * I * (o : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))
  let w : ℂ := Complex.exp (-((alpha : ℂ) + I * (t : ℂ)))
  have hw_norm : ‖w‖ < 1 := by
    dsimp only [w]
    have hre : (-((alpha : ℂ) + I * (t : ℂ))).re = -alpha := by simp
    rw [Complex.norm_exp, hre]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => A0 * (w * w ^ n)) (A0 * (w * (1 - w)⁻¹)) :=
    ((hasSum_geometric_of_norm_lt_one hw_norm).mul_left w).mul_left A0
  have hsum_val : A0 * (w * (1 - w)⁻¹) = peakTemplate o eps alpha b t := by
    unfold peakTemplate
    dsimp only [A0, w]
    have h1w : 1 - Complex.exp (-((alpha : ℂ) + I * (t : ℂ))) ≠ 0 := by
      intro h0
      have hnorm : ‖Complex.exp (-((alpha : ℂ) + I * (t : ℂ)))‖ = 1 := by
        have heq : Complex.exp (-((alpha : ℂ) + I * (t : ℂ))) = 1 := sub_eq_zero.mp h0 |>.symm
        rw [heq, norm_one]
      linarith
    have hexp_ne : Complex.exp ((alpha : ℂ) + I * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hden_ne : Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1 ≠ 0 := by
      intro h0
      have : Complex.exp ((alpha : ℂ) + I * (t : ℂ)) = 1 := sub_eq_zero.mp h0
      have hre : ((alpha : ℂ) + I * (t : ℂ)).re = alpha := by simp
      have hnorm : ‖Complex.exp ((alpha : ℂ) + I * (t : ℂ))‖ = Real.exp alpha := by
        rw [Complex.norm_exp, hre]
      rw [this, norm_one] at hnorm
      linarith [Real.one_lt_exp_iff.mpr halpha]
    have hw_inv : Complex.exp (-((alpha : ℂ) + I * (t : ℂ))) =
        (Complex.exp ((alpha : ℂ) + I * (t : ℂ)))⁻¹ := Complex.exp_neg _
    rw [hw_inv] at h1w ⊢
    field_simp
  rw [← hsum_val]
  -- Transfer `HasSum` from `ℕ` to `ℤ` via `n ↦ -(n + 1 : ℤ)`
  let emb : ℕ → ℤ := fun n => -((n : ℤ) + 1)
  have hemb_inj : Function.Injective emb := by
    intro m n h; dsimp only [emb] at h; omega
  have hzero_outside : ∀ k : ℤ, k ∉ Set.range emb →
      AddCircle.fourier (T := 2 * π) k (t : AddCircle (2 * π)) •
        (if k < 0 then A0 * Complex.exp ((k : ℂ) * (alpha : ℂ)) else 0) = 0 := by
    intro k hk
    have hge : ¬(k < 0) := by
      intro hlt
      apply hk
      refine ⟨((-k) - 1).toNat, ?_⟩
      dsimp only [emb]; omega
    simp [hge]
  rw [← hasSum_subtype_iff_of_support_subset (s := Set.range emb) (fun k hk => by
    by_contra hnot; exact hk (hzero_outside k hnot))]
  let eqv : ℕ ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  rw [← eqv.hasSum_iff]
  refine hgeom.congr_fun fun n => ?_
  have hlt : -((n : ℤ) + 1) < 0 := by omega
  simp only [Function.comp_apply, eqv, Equiv.ofInjective_apply, emb, hlt, ↓reduceIte,
    smul_eq_mul, AddCircle.fourier_coe_apply]
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hf_arg : 2 * ↑π * I * ↑(-((n : ℤ) + 1)) * ↑t / ↑(2 * π) =
      -((n : ℂ) + 1) * (I * (t : ℂ)) := by
    push_cast; field_simp
  rw [hf_arg, show (A0 * Complex.exp (↑(-((n : ℤ) + 1)) * (alpha : ℂ))) =
      A0 * Complex.exp (-((n : ℂ) + 1) * (alpha : ℂ)) by push_cast; rfl]
  rw [← mul_assoc, mul_comm (Complex.exp _) A0, mul_assoc, ← Complex.exp_add]
  congr 1
  dsimp only [w]
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  ring

/-- Exact Fourier coefficients of `peakTemplate` on `(-π, π]`:
`c_k(ℬ) = -2 i o ε e^{-b} e^{k α}` for `k < 0`, and `0` for `k ≥ 0`. -/
theorem circFourierCoeff_peakTemplate {o eps alpha b : ℝ} (halpha : 0 < alpha) (k : ℤ) :
    circFourierCoeff (peakTemplate o eps alpha b) k =
      if k < 0 then
        (-2 * I * (o : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))) *
          Complex.exp ((k : ℂ) * (alpha : ℂ))
      else 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let A0 : ℂ := -2 * I * (o : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))
  let c : ℤ → ℂ := fun j => if j < 0 then A0 * Complex.exp ((j : ℂ) * (alpha : ℂ)) else 0
  have hnorm_sum : Summable (fun j : ℤ => ‖c j‖) := by
    let emb : ℕ → ℤ := fun n => -((n : ℤ) + 1)
    have hemb_inj : Function.Injective emb := fun m n h => by dsimp only [emb] at h; omega
    have hsupp : Function.support (fun j : ℤ => ‖c j‖) ⊆ Set.range emb := by
      intro j hj
      by_contra hnot
      have hge : ¬(j < 0) := by
        intro hlt; apply hnot; exact ⟨((-j) - 1).toNat, by dsimp only [emb]; omega⟩
      simp [Function.mem_support, c, hge] at hj
    have hnat : Summable (fun n : ℕ => ‖c (emb n)‖) := by
      have hgeom : Summable (fun n : ℕ => ‖A0‖ * (Real.exp (-alpha) * (Real.exp (-alpha)) ^ n)) :=
        ((summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _).mul_left _
      refine hgeom.congr fun n => ?_
      dsimp only [c, emb]
      rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega : -((n : ℤ) + 1) < 0) hn),
        norm_mul A0, Complex.norm_exp]
      have hre : ((↑(-((n : ℤ) + 1)) : ℂ) * (alpha : ℂ)).re = -(((n : ℝ) + 1) * alpha) := by
        push_cast; simp; ring
      rw [hre, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 2; ring
    have heq : Summable (fun x : Set.range emb => ‖c x.1‖) :=
      (Equiv.ofInjective emb hemb_inj).summable_iff.mp (hnat.congr fun _ => rfl)
    exact ((hasSum_subtype_iff_of_support_subset hsupp).mp heq.hasSum).summable
  -- Lift `peakTemplate` to `AddCircle (2π)` via `liftIoc`
  have hper : Function.Periodic (peakTemplate o eps alpha b) (2 * π) := by
    intro t
    unfold peakTemplate
    congr 2
    have harg : (alpha : ℂ) + I * ((t + 2 * π : ℝ) : ℂ) =
        ((alpha : ℂ) + I * (t : ℂ)) + 2 * ↑π * I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hfc := AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm (T := 2 * π)
    (f := AddCircle.liftIoc (2 * π) (-π) (peakTemplate o eps alpha b)) (c := c) ?_ hnorm_sum
  · have hstep : circFourierCoeff (peakTemplate o eps alpha b) k =
        AddCircle.fourierCoeff (T := 2 * π)
          (AddCircle.liftIoc (2 * π) (-π) (peakTemplate o eps alpha b)) k := by
      unfold circFourierCoeff
      rw [AddCircle.fourierCoeff_liftIoc_eq]
      have hpi : -π + 2 * π = π := by ring
      rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral]
      simp [hpi]
    rw [hstep, hfc]
  · intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      -- Fold `t` into `Ioc (-π) (-π + 2π)` using periodicity
      have h2pi_pos : 0 < 2 * π := by positivity
      let m : ℤ := ⌈(t - π) / (2 * π)⌉
      set s := t - (m : ℝ) * (2 * π)
      have hs_mem : s ∈ Ioc (-π) (-π + 2 * π) := by
        have hm1 : (t - π) / (2 * π) ≤ (m : ℝ) := Int.le_ceil _
        have hm2 : (m : ℝ) < (t - π) / (2 * π) + 1 := Int.ceil_lt_add_one _
        constructor
        · have := (lt_div_iff₀ h2pi_pos).mp (by linarith : (m : ℝ) - 1 < (t - π) / (2 * π))
          dsimp only [s]; linarith
        · have := (div_le_iff₀ h2pi_pos).mp hm1
          dsimp only [s]; linarith
      have hcoe : (t : AddCircle (2 * π)) = (s : AddCircle (2 * π)) := by
        rw [QuotientAddGroup.eq]
        refine ⟨-m, ?_⟩
        simp [zsmul_eq_mul, s]
        ring
      have hval : AddCircle.liftIoc (2 * π) (-π) (peakTemplate o eps alpha b) (t : AddCircle (2 * π)) =
          peakTemplate o eps alpha b s := by
        rw [hcoe, AddCircle.liftIoc_coe_apply hs_mem]
      rw [hcoe, AddCircle.liftIoc_coe_apply hs_mem]
      exact hasSum_peakTemplate_fourier halpha s

/-- Exact geometric tail of the squared Fourier coefficients of `ℬ(t)`:
`∑_{n=0}^∞ ‖c_{-(N + 1 + n)}(ℬ)‖^2 = (4 o ε^2 e^{-2b} / (e^{2α} - 1)) * e^{-2 N α}`. -/
theorem peakTemplate_tail_sq {L N : ℕ} {eps alpha b : ℝ} (halpha : 0 < alpha) :
    HasSum
      (fun n : ℕ => ‖circFourierCoeff (peakTemplate (oddInd L) eps alpha b) (-((N + 1 + n : ℕ) : ℤ))‖ ^ 2)
      ((4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)) *
        Real.exp (-2 * (N : ℝ) * alpha)) := by
  have hr_lt : Real.exp (-2 * alpha) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-2 * alpha)).le hr_lt
  let pref : ℝ := 4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) *
    Real.exp (-2 * ((N : ℝ) + 1) * alpha)
  have hscaled := hgeom.mul_left pref
  have hval : pref * (1 - Real.exp (-2 * alpha))⁻¹ =
      (4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)) *
        Real.exp (-2 * (N : ℝ) * alpha) := by
    dsimp only [pref]
    have hpos1 : Real.exp (2 * alpha) - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * alpha)]
    have hpos2 : 1 - Real.exp (-2 * alpha) ≠ 0 := by linarith
    have hexp_split : Real.exp (-2 * ((N : ℝ) + 1) * alpha) =
        Real.exp (-2 * (N : ℝ) * alpha) * Real.exp (-2 * alpha) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_inv : Real.exp (-2 * alpha) = (Real.exp (2 * alpha))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_inv] at hpos2
    rw [hexp_split, hexp_inv]
    have hexp_ne : Real.exp (2 * alpha) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [← hval]
  refine hscaled.congr_fun fun n => ?_
  rw [circFourierCoeff_peakTemplate halpha, ite_eq_left (by omega)]
  rw [norm_mul, mul_pow, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Complex.norm_exp]
  have hre : (↑(-((N + 1 + n : ℕ) : ℤ)) * (alpha : ℂ)).re = -(((N : ℝ) + 1 + (n : ℝ)) * alpha) := by
    push_cast; simp; ring
  rw [hre, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow,
    one_pow, mul_one, sq_abs, sq_abs, oddInd_sq, ← Real.exp_natCast_mul 2 (-b),
    ← Real.exp_natCast_mul 2 (-(((N : ℝ) + 1 + (n : ℝ)) * alpha))]
  dsimp only [pref]
  rw [← Real.exp_natCast_mul n (-2 * alpha)]
  have h1 : (2 : ℕ) * (-b) = -2 * b := by push_cast; ring
  have h2 : (2 : ℕ) * (-(((N : ℝ) + 1 + (n : ℝ)) * alpha)) =
      -2 * ((N : ℝ) + 1) * alpha + (n : ℝ) * (-2 * alpha) := by push_cast; ring
  rw [h1, h2, Real.exp_add]
  ring

/-- Exact `L^2` norm of `ℬ(t)` on `(-π, π]` via Parseval:
`(2π)⁻¹ ∫_{-π}^π ‖ℬ(t)‖^2 dt = 4 o ε^2 e^{-2b} / (e^{2α} - 1)`. -/
theorem peakTemplate_L2_norm_sq {L : ℕ} {eps alpha b : ℝ} (heps : 0 < eps) (halpha : 0 < alpha)
    (hb : 0 ≤ b) :
    (2 * π)⁻¹ * ∫ t in (-π)..π, ‖peakTemplate (oddInd L) eps alpha b t‖ ^ 2 =
      4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1) := by
  have hpi : -π < π := by linarith [Real.pi_pos]
  have hL2 : MemLp (peakTemplate (oddInd L) eps alpha b) 2 (volume.restrict (Ioc (-π) π)) := by
    refine MemLp.of_bound ?_ ((2 * Real.sqrt 2 * π) * eps / alpha) ?_
    · unfold peakTemplate
      have hmeas : Measurable (peakTemplate (oddInd L) eps alpha b) := by
        unfold peakTemplate; fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 := norm_peakTemplate_le (L := L) heps halpha hb (abs_le.mpr (Ioc_subset_Icc_self ht))
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) halpha (by linarith [abs_nonneg t]))
  have hparseval := AddCircle.tsum_sq_fourierCoeffOn hpi hL2
  have hlen : (π - -π)⁻¹ = (2 * π)⁻¹ := by congr 1; ring
  rw [hlen, smul_eq_mul] at hparseval
  rw [← hparseval]
  -- Evaluate `∑' k : ℤ, ‖c_k(ℬ)‖^2` using `peakTemplate_tail_sq` at `N = 0`
  have htail := peakTemplate_tail_sq (L := L) (N := 0) (eps := eps) (alpha := alpha) (b := b) halpha
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add] at htail
  have hzero_ge : ∀ k : ℤ, 0 ≤ k →
      ‖circFourierCoeff (peakTemplate (oddInd L) eps alpha b) k‖ ^ 2 = 0 := by
    intro k hk
    rw [circFourierCoeff_peakTemplate halpha, ite_eq_right (by omega), norm_zero, zero_pow two_ne_zero]
  let emb : ℕ → ℤ := fun n => -((1 + n : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb := fun m n h => by dsimp only [emb] at h; omega
  have hsupp : Function.support (fun k : ℤ => ‖circFourierCoeff (peakTemplate (oddInd L) eps alpha b) k‖ ^ 2)
      ⊆ Set.range emb := by
    intro k hk
    by_contra hnot
    have hge : 0 ≤ k := by
      by_contra hlt; push Not at hlt
      apply hnot; exact ⟨((-k) - 1).toNat, by dsimp only [emb]; omega⟩
    exact hk (hzero_ge k hge)
  have hsum_Z : HasSum (fun k : ℤ => ‖circFourierCoeff (peakTemplate (oddInd L) eps alpha b) k‖ ^ 2)
      (4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)) := by
    rw [← hasSum_subtype_iff_of_support_subset hsupp]
    let eqv : ℕ ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
    rw [← eqv.hasSum_iff]
    exact htail.congr_fun fun _ => rfl
  exact hsum_Z.tsum_eq

/-- Asymptotic expansion of the prefactor `4 o ε^2 e^{-2b} / (e^{2 λ δ} - 1)` around
`2 o η e^{-2b} / λ`, with error at most `4 o e^{-2b} η δ` when `2 λ δ ≤ 1`. -/
lemma peakTemplate_prefactor_sub_le {L : ℕ} {eps lam b : ℝ}
    (heps : 0 < eps) (hlam : 0 < lam) (hsmall : 2 * lam * (eps * Real.sqrt eps) ≤ 1) :
    let eta := Real.sqrt eps
    let delta := eps * eta
    |4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * lam * delta) - 1) -
      2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤
      4 * oddInd L * Real.exp (-2 * b) * eta * delta := by
  intro eta delta
  set x := 2 * lam * delta
  have heta_pos : 0 < eta := Real.sqrt_pos.mpr heps
  have hdelta_pos : 0 < delta := mul_pos heps heta_pos
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hexp_ge : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hexp_le : Real.exp x - 1 ≤ x + x ^ 2 := by
    have h1 : Real.exp x - 1 - x ≤ x ^ 2 := by
      have h := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]; exact hsmall)
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    linarith
  have hratio : |x / (Real.exp x - 1) - 1| ≤ x := by
    have hden_pos : 0 < Real.exp x - 1 := by linarith
    have hle1 : x / (Real.exp x - 1) ≤ 1 := (div_le_one hden_pos).mpr hexp_ge
    rw [abs_of_nonpos (by linarith), neg_sub]
    have hsub : 1 - x / (Real.exp x - 1) = (Real.exp x - 1 - x) / (Real.exp x - 1) := by
      field_simp
    rw [hsub]
    calc
      (Real.exp x - 1 - x) / (Real.exp x - 1) ≤ x ^ 2 / x :=
        div_le_div₀ (by linarith) (by linarith) hx_pos hexp_ge
      _ = x := by field_simp
  have hident : 4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp x - 1) -
      2 * oddInd L * eta * Real.exp (-2 * b) / lam =
      (2 * oddInd L * eta * Real.exp (-2 * b) / lam) * (x / (Real.exp x - 1) - 1) := by
    have hsq : eta ^ 2 = eps := Real.sq_sqrt heps.le
    have heps2 : eps ^ 2 = eta * delta := by dsimp only [delta]; nlinarith [hsq]
    dsimp only [x]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hden_ne : Real.exp (2 * lam * delta) - 1 ≠ 0 := by linarith
    rw [heps2]
    field_simp
    ring
  rw [hident, abs_mul, abs_of_nonneg (by have := oddInd_nonneg L; positivity)]
  calc
    (2 * oddInd L * eta * Real.exp (-2 * b) / lam) * |x / (Real.exp x - 1) - 1|
      ≤ (2 * oddInd L * eta * Real.exp (-2 * b) / lam) * x :=
        mul_le_mul_of_nonneg_left hratio (by have := oddInd_nonneg L; positivity)
    _ = 4 * oddInd L * Real.exp (-2 * b) * eta * delta := by
        dsimp only [x]; field_simp; ring

/-! ### Section 4: Local Peak Integral Asymptotic (Page 12, completing Proposition 9) -/

/-- `L^2` squared-norm perturbation via Cauchy–Schwarz:
`|∫ f^2 - ∫ g^2| ≤ √(∫ (f-g)^2) * (2 √(∫ g^2) + √(∫ (f-g)^2))`. -/
lemma l2_sq_diff_le {u v : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hu : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a b)
    (hv : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume a b)
    (huv : IntervalIntegrable (fun t => ‖u t - v t‖ ^ 2) volume a b) :
    let nv := Real.sqrt (∫ t in a..b, ‖v t‖ ^ 2)
    let nd := Real.sqrt (∫ t in a..b, ‖u t - v t‖ ^ 2)
    |(∫ t in a..b, ‖u t‖ ^ 2) - (∫ t in a..b, ‖v t‖ ^ 2)| ≤ nd * (2 * nv + nd) := by
  intro nv nd
  have hIu_nn : 0 ≤ ∫ t in a..b, ‖u t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hIv_nn : 0 ≤ ∫ t in a..b, ‖v t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hId_nn : 0 ≤ ∫ t in a..b, ‖u t - v t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  -- Pointwise: `|‖u‖^2 - ‖v‖^2| ≤ 2 ‖v‖ ‖u - v‖ + ‖u - v‖^2`
  -- And `2 ‖v‖ ‖u - v‖ ≤ s ‖v‖^2 + s^{-1} ‖u - v‖^2` for any `s > 0`!
  have hcs : ∀ s : ℝ, 0 < s →
      |(∫ t in a..b, ‖u t‖ ^ 2) - (∫ t in a..b, ‖v t‖ ^ 2)| ≤
        s * (∫ t in a..b, ‖v t‖ ^ 2) + (1 + s⁻¹) * (∫ t in a..b, ‖u t - v t‖ ^ 2) := by
    intro s hs
    rw [← intervalIntegral.integral_sub hu hv]
    have hpt : ∀ t ∈ Icc a b,
        |‖u t‖ ^ 2 - ‖v t‖ ^ 2| ≤ s * ‖v t‖ ^ 2 + (1 + s⁻¹) * ‖u t - v t‖ ^ 2 := by
      intro t _
      have h1 : |‖u t‖ ^ 2 - ‖v t‖ ^ 2| ≤ (2 * ‖v t‖ + ‖u t - v t‖) * ‖u t - v t‖ := by
        have htri := abs_norm_sub_norm_le (u t) (v t)
        have hsum : ‖u t‖ + ‖v t‖ ≤ 2 * ‖v t‖ + ‖u t - v t‖ := by
          have := norm_sub_norm_le (u t) (v t); linarith
        rw [show ‖u t‖ ^ 2 - ‖v t‖ ^ 2 = (‖u t‖ - ‖v t‖) * (‖u t‖ + ‖v t‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        calc
          |‖u t‖ - ‖v t‖| * (‖u t‖ + ‖v t‖) ≤ ‖u t - v t‖ * (2 * ‖v t‖ + ‖u t - v t‖) :=
            mul_le_mul htri hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          _ = (2 * ‖v t‖ + ‖u t - v t‖) * ‖u t - v t‖ := mul_comm _ _
      have ham : 2 * ‖v t‖ * ‖u t - v t‖ ≤ s * ‖v t‖ ^ 2 + s⁻¹ * ‖u t - v t‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt s * ‖v t‖ - (Real.sqrt s)⁻¹ * ‖u t - v t‖) ^ 2 := sq_nonneg _
        have h1' : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne'
        have h2' : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
        have h3' : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, h2']
        have hexp : (Real.sqrt s * ‖v t‖ - (Real.sqrt s)⁻¹ * ‖u t - v t‖) ^ 2 =
            (Real.sqrt s) ^ 2 * ‖v t‖ ^ 2 - 2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (‖v t‖ * ‖u t - v t‖) +
              ((Real.sqrt s)⁻¹) ^ 2 * ‖u t - v t‖ ^ 2 := by ring
        rw [hexp, h1', h2', h3'] at hsq
        linarith
      linarith
    calc
      |∫ t in a..b, (‖u t‖ ^ 2 - ‖v t‖ ^ 2)|
        ≤ ∫ t in a..b, |‖u t‖ ^ 2 - ‖v t‖ ^ 2| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t => ‖u t‖ ^ 2 - ‖v t‖ ^ 2) hab
      _ ≤ ∫ t in a..b, (s * ‖v t‖ ^ 2 + (1 + s⁻¹) * ‖u t - v t‖ ^ 2) :=
          intervalIntegral.integral_mono_on hab (hu.sub hv).norm
            ((hv.const_mul s).add (huv.const_mul (1 + s⁻¹))) hpt
      _ = s * (∫ t in a..b, ‖v t‖ ^ 2) + (1 + s⁻¹) * (∫ t in a..b, ‖u t - v t‖ ^ 2) := by
          rw [intervalIntegral.integral_add (hv.const_mul s) (huv.const_mul (1 + s⁻¹)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hd0 : ∫ t in a..b, ‖u t - v t‖ ^ 2 = 0
  · -- If `∫ ‖u-v‖^2 = 0`, let `s → 0+`
    have hle_zero : |(∫ t in a..b, ‖u t‖ ^ 2) - (∫ t in a..b, ‖v t‖ ^ 2)| ≤ 0 := by
      by_contra hgt; push Not at hgt
      set A := |(∫ t in a..b, ‖u t‖ ^ 2) - (∫ t in a..b, ‖v t‖ ^ 2)|
      let s := A / (2 * ((∫ t in a..b, ‖v t‖ ^ 2) + 1))
      have hs : 0 < s := by dsimp only [s]; positivity
      have h := hcs s hs
      rw [hd0, mul_zero, add_zero] at h
      have hlt : s * (∫ t in a..b, ‖v t‖ ^ 2) < A := by
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hnd0 : nd = 0 := by dsimp only [nd]; rw [hd0, Real.sqrt_zero]
    rw [hnd0, zero_mul]; exact hle_zero
  · by_cases hv0 : ∫ t in a..b, ‖v t‖ ^ 2 = 0
    · -- If `∫ ‖v‖^2 = 0`, let `s → ∞`
      have hle_d : |(∫ t in a..b, ‖u t‖ ^ 2) - (∫ t in a..b, ‖v t‖ ^ 2)| ≤
          ∫ t in a..b, ‖u t - v t‖ ^ 2 := by
        by_contra hgt; push Not at hgt
        set gap := |(∫ t in a..b, ‖u t‖ ^ 2) - (∫ t in a..b, ‖v t‖ ^ 2)| -
          (∫ t in a..b, ‖u t - v t‖ ^ 2)
        have hgap : 0 < gap := sub_pos.mpr hgt
        have hId_pos : 0 < ∫ t in a..b, ‖u t - v t‖ ^ 2 := lt_of_le_of_ne hId_nn (Ne.symm hd0)
        let s := 2 * (∫ t in a..b, ‖u t - v t‖ ^ 2) / gap
        have hs : 0 < s := by dsimp only [s]; positivity
        have h := hcs s hs
        rw [hv0, mul_zero, zero_add] at h
        have hcalc : (1 + s⁻¹) * (∫ t in a..b, ‖u t - v t‖ ^ 2) =
            (∫ t in a..b, ‖u t - v t‖ ^ 2) + gap / 2 := by
          dsimp only [s]; field_simp
        have hgap_eq : gap = |(∫ t in a..b, ‖u t‖ ^ 2) - 0| - (∫ t in a..b, ‖u t - v t‖ ^ 2) := by
          dsimp only [gap]; rw [hv0]
        linarith
      have hnv0 : nv = 0 := by dsimp only [nv]; rw [hv0, Real.sqrt_zero]
      have hnd2 : nd * nd = ∫ t in a..b, ‖u t - v t‖ ^ 2 := Real.mul_self_sqrt hId_nn
      rw [hnv0, mul_zero, zero_add, hnd2]
      exact hle_d
    · have hId_pos : 0 < ∫ t in a..b, ‖u t - v t‖ ^ 2 := lt_of_le_of_ne hId_nn (Ne.symm hd0)
      have hIv_pos : 0 < ∫ t in a..b, ‖v t‖ ^ 2 := lt_of_le_of_ne hIv_nn (Ne.symm hv0)
      have hnd_pos : 0 < nd := Real.sqrt_pos.mpr hId_pos
      have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hIv_pos
      have h := hcs (nd / nv) (div_pos hnd_pos hnv_pos)
      have hnv2 : nv ^ 2 = ∫ t in a..b, ‖v t‖ ^ 2 := Real.sq_sqrt hIv_nn
      have hnd2 : nd ^ 2 = ∫ t in a..b, ‖u t - v t‖ ^ 2 := Real.sq_sqrt hId_nn
      have hrhs : (nd / nv) * (∫ t in a..b, ‖v t‖ ^ 2) +
          (1 + (nd / nv)⁻¹) * (∫ t in a..b, ‖u t - v t‖ ^ 2) = nd * (2 * nv + nd) := by
        rw [← hnv2, ← hnd2]
        field_simp; ring
      linarith

/-- **Local peak integral asymptotic (Page 12)**:
`|((2π)⁻¹ ∫_{-ε}^{ε} ‖F_-(L, ε, t)‖^2 dt) - 2 o η e^{-2b} / λ| ≤ C_loc η^{3/2}`,
in particular `= 2 o η e^{-2b} / λ + o(η)`. -/
theorem local_peak_integral_asymptotic (inp : PeakPointwiseInput) :
    ∃ (eps1 C_loc : ℝ), 0 < eps1 ∧ 0 ≤ C_loc ∧
      ∀ (L : ℕ) (eps C_chi : ℝ) (_cut : SmoothCutoff eps C_chi),
        0 < eps → eps ≤ eps1 → (L : ℝ) * Real.sqrt eps ≤ inp.M →
        let c := (Real.sqrt (2 * inp.A))⁻¹
        let lam := inp.R / c
        let eta := Real.sqrt eps
        let b := (L : ℝ) * Real.sqrt (2 * eps / inp.A)
        |((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2) -
          2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤ C_loc * eta * Real.sqrt eta := by
  obtain ⟨eps0, K, heps0, hK, hpeak⟩ := uniform_peak_L2_estimate inp
  let c := (Real.sqrt (2 * inp.A))⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; have := inp.hA; positivity
  let lam := inp.R / c
  have hlam_pos : 0 < lam := div_pos inp.hR hc_pos
  let eps1 := min eps0 (min (π / 6) (min 1 (1 / (4 * lam + 1))))
  have heps1_pos : 0 < eps1 := by
    dsimp only [eps1]
    refine lt_min heps0 (lt_min (by positivity) (lt_min one_pos (div_pos one_pos (by linarith))))
  let C_loc := Real.sqrt K * (2 * Real.sqrt (2 / lam) + Real.sqrt K) + 4 + (2 / π) * inp.CF ^ 2
  refine ⟨eps1, C_loc, heps1_pos, by dsimp only [C_loc]; positivity, ?_⟩
  intro L eps C_chi cut heps heps_le hLM
  dsimp only
  set eta := Real.sqrt eps
  set delta := eps * eta
  set alpha := lam * delta
  set b := (L : ℝ) * Real.sqrt (2 * eps / inp.A)
  have heta_pos : 0 < eta := Real.sqrt_pos.mpr heps
  have hdelta_pos : 0 < delta := mul_pos heps heta_pos
  have halpha_pos : 0 < alpha := mul_pos hlam_pos hdelta_pos
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have heps_le0 : eps ≤ eps0 := heps_le.trans (min_le_left _ _)
  have h3eps_lt_pi : 3 * eps ≤ π := by
    have h1 : eps ≤ π / 6 := heps_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have heps_le1 : eps ≤ 1 :=
    heps_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heta_le1 : eta ≤ 1 := by
    have : Real.sqrt eps ≤ Real.sqrt 1 := Real.sqrt_le_sqrt heps_le1
    simpa [eta] using this
  have hsqrt_eta_le1 : Real.sqrt eta ≤ 1 := by
    have : Real.sqrt eta ≤ Real.sqrt 1 := Real.sqrt_le_sqrt heta_le1
    simpa using this
  have h2alpha_le1 : 2 * alpha ≤ 1 := by
    have h1 : eps ≤ 1 / (4 * lam + 1) :=
      heps_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : eps * (4 * lam + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * lam + 1)
      have hcalc : 1 / (4 * lam + 1) * (4 * lam + 1) = 1 := by field_simp
      linarith
    have : delta ≤ eps := by dsimp only [delta]; nlinarith
    dsimp only [alpha]
    nlinarith
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * π := by positivity
  let u : ℝ → ℂ := fun t => ((1 - cut.χ t : ℝ) : ℂ) * inp.F_minus L eps t
  let v : ℝ → ℂ := peakTemplate (oddInd L) eps alpha b
  -- Step 1: `‖v‖_2^2 = 4 o ε^2 e^{-2b} / (e^{2α} - 1) ≤ (2 / lam) * eta`
  have hv_norm_sq : (2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2 =
      4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1) :=
    peakTemplate_L2_norm_sq heps halpha_pos hb_nn
  have hv_le : (2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2 ≤ (2 / lam) * eta := by
    rw [hv_norm_sq]
    have h1 : 2 * alpha ≤ Real.exp (2 * alpha) - 1 := by linarith [Real.add_one_le_exp (2 * alpha)]
    have ho : oddInd L ≤ 1 := by
      have := norm_oddInd_le_one L; exact (le_abs_self _).trans this
    have hexp : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnum : 4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) ≤ 4 * eps ^ 2 := by
      have hnn1 : 0 ≤ oddInd L := oddInd_nonneg L
      have hnn2 : 0 ≤ Real.exp (-2 * b) := (Real.exp_pos _).le
      have hprod : oddInd L * Real.exp (-2 * b) ≤ 1 := by nlinarith
      nlinarith [sq_nonneg eps]
    calc
      4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)
        ≤ (4 * eps ^ 2) / (2 * alpha) :=
          div_le_div₀ (by positivity) hnum (by positivity) h1
      _ = (2 / lam) * eta := by
          have hsq : eta ^ 2 = eps := Real.sq_sqrt heps.le
          dsimp only [alpha, delta]
          have hlam_ne : lam ≠ 0 := hlam_pos.ne'
          have heta_ne : eta ≠ 0 := heta_pos.ne'
          have heps_ne : eps ≠ 0 := heps.ne'
          field_simp
          nlinarith [hsq]
  -- Step 2: Integrability of `‖v‖^2`, `‖u - v‖^2`, and `‖u‖^2` on `[-π, π]`
  have hv_int : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume (-π) π := by
    refine (intervalIntegrable_const (c := ((2 * Real.sqrt 2 * π) * eps / alpha) ^ 2)).mono_fun' ?_ ?_
    · have hm : Measurable (fun t => ‖v t‖ ^ 2) := by unfold v peakTemplate; fun_prop
      exact hm.aestronglyMeasurable
    · rw [uIoc_of_le hpi]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_peakTemplate_le (L := L) heps halpha_pos hb_nn (abs_le.mpr (Ioc_subset_Icc_self ht))
      have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) halpha_pos (by linarith [abs_nonneg t]))
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have huv_bound : (2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2 ≤ K * eps :=
    hpeak L eps C_chi cut heps heps_le0 hLM
  have huv_int : IntervalIntegrable (fun t => ‖u t - v t‖ ^ 2) volume (-π) π := by
    -- Reuse the pointwise bound from `uniform_peak_L2_estimate`: `‖u - v‖^2` is bounded on `[-π, π]`
    -- Actually, we can prove `‖u t‖` is bounded on `[-π, π]`: on `|t| ≤ ε/2` by `‖F_-‖ ≤ ...`, on `ε/2 ≤ |t| ≤ 3ε` by `CF`, outside `0`.
    have hu_meas : Measurable u := by
      unfold u; have := inp.F_measurable L eps; have := cut.measurable_χ; fun_prop
    have hv_meas : Measurable v := by unfold v peakTemplate; fun_prop
    -- Get uniform bound on `‖u t‖` on `[-π, π]`
    have hu_bdd : ∃ M_u : ℝ, ∀ t ∈ Icc (-π) π, ‖u t‖ ≤ M_u := by
      let c0 := min inp.R c / Real.sqrt 2
      have hc0_pos : 0 < c0 := div_pos (lt_min inp.hR hc_pos) (Real.sqrt_pos.mpr two_pos)
      refine ⟨max (inp.C3 / inp.c1 + 2 * c / (eta * inp.c1)) inp.CF, fun t ht => ?_⟩
      by_cases h1 : |t| ≤ eps / 2
      · have hchi0 : cut.χ t = 0 := cut.zero_on_inner t (by linarith)
        dsimp only [u]; rw [hchi0, sub_zero, Complex.ofReal_one, one_mul]
        set y := t / delta
        set w := 1 + |y|
        have hw_pos : 0 < w := by dsimp only [w]; linarith [abs_nonneg y]
        have hD_low : inp.c1 * w ≤ ‖inp.D_scaled L eps y‖ := inp.D_lower L eps heps hLM t h1
        have hPdiff := inp.P_diff L eps heps hLM t h1
        set P0 : ℂ := -2 * I * (c : ℂ) * (oddInd L : ℂ) * Complex.exp (-(b : ℂ))
        have hP0_bound : ‖P0‖ ≤ 2 * c := by
          dsimp only [P0]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Real.norm_eq_abs,
            ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
          have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
          have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hprod : |oddInd L| * Real.exp (-b) ≤ 1 := by
            calc
              |oddInd L| * Real.exp (-b) ≤ 1 * 1 := mul_le_mul ho hexp (Real.exp_pos _).le zero_le_one
              _ = 1 := one_mul 1
          nlinarith
        have hP_bound : ‖inp.P_scaled L eps y‖ ≤ inp.C3 * eta * w + 2 * c := by
          have := norm_sub_norm_le (inp.P_scaled L eps y) P0
          linarith
        have hq := inp.quotient_eq L eps heps hLM t h1
        have heta_ne : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta_pos.ne'
        have hF_eq : inp.F_minus L eps t = (inp.P_scaled L eps y / inp.D_scaled L eps y) / (eta : ℂ) := by
          rw [← hq]; dsimp only [eta]; field_simp
        rw [hF_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg heta_pos.le]
        have hdiv : ‖inp.P_scaled L eps y‖ / ‖inp.D_scaled L eps y‖ ≤
            (inp.C3 * eta * w + 2 * c) / (inp.c1 * w) :=
          div_le_div₀ (by have := inp.hC3; positivity) hP_bound (mul_pos inp.hc1 hw_pos) hD_low
        have hle : (inp.C3 * eta * w + 2 * c) / (inp.c1 * w) / eta ≤
            inp.C3 / inp.c1 + 2 * c / (eta * inp.c1) := by
          have hw1 : 1 ≤ w := by dsimp only [w]; linarith [abs_nonneg y]
          have h1' : (inp.C3 * eta * w + 2 * c) / (inp.c1 * w) / eta =
              inp.C3 / inp.c1 + (2 * c / (eta * inp.c1)) / w := by
            have hc1_ne : inp.c1 ≠ 0 := inp.hc1.ne'
            have hw_ne : w ≠ 0 := hw_pos.ne'
            have heta_ne' : eta ≠ 0 := heta_pos.ne'
            field_simp
          rw [h1']
          have h2' : (2 * c / (eta * inp.c1)) / w ≤ 2 * c / (eta * inp.c1) :=
            div_le_self (by have := inp.hc1; positivity) hw1
          linarith
        exact ((div_le_div_of_nonneg_right hdiv heta_pos.le).trans hle).trans (le_max_left _ _)
      · push Not at h1
        by_cases h2 : |t| ≤ 3 * eps
        · have hF := inp.F_transition_bound L eps heps hLM t h1.le h2
          have hchi := cut.range_bound t
          dsimp only [u]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hchi.2])]
          have : (1 - cut.χ t) * ‖inp.F_minus L eps t‖ ≤ inp.CF := by
            calc
              (1 - cut.χ t) * ‖inp.F_minus L eps t‖ ≤ 1 * inp.CF :=
                mul_le_mul (by linarith [hchi.1]) hF (norm_nonneg _) zero_le_one
              _ = inp.CF := one_mul _
          exact this.trans (le_max_right _ _)
        · push Not at h2
          dsimp only [u]
          rw [cut.one_on_outer t h2.le, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
          exact inp.hCF.trans (le_max_right _ _)
    obtain ⟨M_u, hMu⟩ := hu_bdd
    let M_v := (2 * Real.sqrt 2 * π) * eps / alpha
    refine (intervalIntegrable_const (c := (max M_u 0 + M_v) ^ 2)).mono_fun'
      ((hu_meas.sub hv_meas).norm.pow_const 2).aestronglyMeasurable ?_
    rw [uIoc_of_le hpi]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hMu t (Ioc_subset_Icc_self ht)
    have h2 := (norm_peakTemplate_le (L := L) heps halpha_pos hb_nn (abs_le.mpr (Ioc_subset_Icc_self ht))).trans
      (div_le_div_of_nonneg_left (by positivity) halpha_pos (by linarith [abs_nonneg t]))
    have htri : ‖u t - v t‖ ≤ max M_u 0 + M_v := by
      calc
        ‖u t - v t‖ ≤ ‖u t‖ + ‖v t‖ := norm_sub_le _ _
        _ ≤ max M_u 0 + M_v := add_le_add (h1.trans (le_max_left _ _)) h2
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hu_int_any : ∀ a1 b1 : ℝ, -π ≤ a1 → a1 ≤ b1 → b1 ≤ π →
      IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a1 b1 := by
    intro a1 b1 ha1 hab1 hb1
    have hsub : IntervalIntegrable (fun t => 2 * ‖u t - v t‖ ^ 2 + 2 * ‖v t‖ ^ 2) volume a1 b1 :=
      ((huv_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hpi]; exact ⟨ha1, by linarith⟩)
        (by rw [uIcc_of_le hpi]; exact ⟨by linarith, hb1⟩))).const_mul 2).add
      ((hv_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hpi]; exact ⟨ha1, by linarith⟩)
        (by rw [uIcc_of_le hpi]; exact ⟨by linarith, hb1⟩))).const_mul 2)
    refine hsub.mono_fun' ?_ ?_
    · unfold u; have := inp.F_measurable L eps; have := cut.measurable_χ; fun_prop
    · refine Eventually.of_forall fun t => ?_
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖u t‖ ≤ ‖u t - v t‖ + ‖v t‖ := by
        simpa [sub_add_cancel] using norm_add_le (u t - v t) (v t)
      nlinarith [sq_nonneg (‖u t - v t‖ - ‖v t‖), norm_nonneg (u t), norm_nonneg (u t - v t), norm_nonneg (v t)]
  have hu_int : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume (-π) π :=
    hu_int_any (-π) π le_rfl hpi le_rfl
  -- Step 3: `L^2` perturbation between `u` and `v`
  have hl2 := l2_sq_diff_le hpi hu_int hv_int huv_int
  have hdiff_uv : |(2 * π)⁻¹ * (∫ t in (-π)..π, ‖u t‖ ^ 2) -
      (2 * π)⁻¹ * (∫ t in (-π)..π, ‖v t‖ ^ 2)| ≤
      (Real.sqrt K * (2 * Real.sqrt (2 / lam) + Real.sqrt K)) * eta * Real.sqrt eta := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)]
    have hnd_le : Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2) ≤ Real.sqrt K * eta := by
      calc
        Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2)
          ≤ Real.sqrt (K * eps) := Real.sqrt_le_sqrt huv_bound
        _ = Real.sqrt K * eta := Real.sqrt_mul hK eps
    have hnv_le : Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2) ≤
        Real.sqrt (2 / lam) * Real.sqrt eta := by
      calc
        Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2)
          ≤ Real.sqrt ((2 / lam) * eta) := Real.sqrt_le_sqrt hv_le
        _ = Real.sqrt (2 / lam) * Real.sqrt eta := Real.sqrt_mul (by positivity) eta
    have hscale : (2 * π)⁻¹ * (Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2) *
        (2 * Real.sqrt (∫ t in (-π)..π, ‖v t‖ ^ 2) + Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2))) =
        Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2) *
          (2 * Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2) +
            Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2)) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr h2pi_pos.le), Real.sqrt_mul (inv_nonneg.mpr h2pi_pos.le)]
      have hsq : Real.sqrt (2 * π)⁻¹ * Real.sqrt (2 * π)⁻¹ = (2 * π)⁻¹ :=
        Real.mul_self_sqrt (inv_nonneg.mpr h2pi_pos.le)
      calc
        (2 * π)⁻¹ * (Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2) *
            (2 * Real.sqrt (∫ t in (-π)..π, ‖v t‖ ^ 2) + Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2)))
          = (Real.sqrt (2 * π)⁻¹ * Real.sqrt (2 * π)⁻¹) * (Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2) *
            (2 * Real.sqrt (∫ t in (-π)..π, ‖v t‖ ^ 2) + Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2))) := by rw [hsq]
        _ = _ := by ring
    calc
      (2 * π)⁻¹ * |(∫ t in (-π)..π, ‖u t‖ ^ 2) - (∫ t in (-π)..π, ‖v t‖ ^ 2)|
        ≤ (2 * π)⁻¹ * (Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2) *
            (2 * Real.sqrt (∫ t in (-π)..π, ‖v t‖ ^ 2) + Real.sqrt (∫ t in (-π)..π, ‖u t - v t‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr h2pi_pos.le)
      _ = Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2) *
            (2 * Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2) +
              Real.sqrt ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t - v t‖ ^ 2)) := hscale
      _ ≤ (Real.sqrt K * eta) * (2 * (Real.sqrt (2 / lam) * Real.sqrt eta) + Real.sqrt K * eta) := by
          apply mul_le_mul hnd_le (add_le_add (by linarith) hnd_le)
            (by positivity) (by positivity)
      _ ≤ (Real.sqrt K * eta) * (2 * (Real.sqrt (2 / lam) * Real.sqrt eta) + Real.sqrt K * Real.sqrt eta) := by
          have heta_le_sq : eta ≤ Real.sqrt eta := by
            nlinarith [Real.mul_self_sqrt heta_pos.le, Real.sqrt_nonneg eta, hsqrt_eta_le1]
          have h1 : Real.sqrt K * eta ≤ Real.sqrt K * Real.sqrt eta :=
            mul_le_mul_of_nonneg_left heta_le_sq (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Real.sqrt K * (2 * Real.sqrt (2 / lam) + Real.sqrt K)) * eta * Real.sqrt eta := by ring
  -- Step 4: Compare `∫_{-π}^π ‖u‖^2` with `∫_{-ε}^ε ‖F_-‖^2` (difference lives on `ε ≤ |t| ≤ 3ε`)
  have hdiff_trunc : |(2 * π)⁻¹ * (∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2) -
      (2 * π)⁻¹ * (∫ t in (-π)..π, ‖u t‖ ^ 2)| ≤ ((2 / π) * inp.CF ^ 2) * eta * Real.sqrt eta := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hu_int_any (-π) (-(3 * eps)) le_rfl (by linarith) (by linarith))
      (hu_int_any (-(3 * eps)) π (by linarith) (by linarith) le_rfl)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hu_int_any (-(3 * eps)) (-eps) (by linarith) (by linarith) (by linarith))
      (hu_int_any (-eps) π (by linarith) (by linarith) le_rfl)
    have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
      (hu_int_any (-eps) eps (by linarith) (by linarith) (by linarith))
      (hu_int_any eps π (by linarith) (by linarith) le_rfl)
    have hsplit4 := intervalIntegral.integral_add_adjacent_intervals
      (hu_int_any eps (3 * eps) (by linarith) (by linarith) (by linarith))
      (hu_int_any (3 * eps) π (by linarith) (by linarith) le_rfl)
    have hzero_l : ∫ t in (-π)..(-(3 * eps)), ‖u t‖ ^ 2 = 0 := by
      rw [← intervalIntegral.integral_zero (a := -π) (b := -(3 * eps))]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      have h3 : 3 * eps ≤ |t| := by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
      dsimp only [u]; rw [cut.one_on_outer t h3]; simp
    have hzero_r : ∫ t in (3 * eps)..π, ‖u t‖ ^ 2 = 0 := by
      rw [← intervalIntegral.integral_zero (a := 3 * eps) (b := π)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le h3eps_lt_pi] at ht
      have h3 : 3 * eps ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
      dsimp only [u]; rw [cut.one_on_outer t h3]; simp
    have hmid_eq : ∫ t in (-eps)..eps, ‖u t‖ ^ 2 = ∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      have h2 : |t| ≤ 2 * eps := (abs_le.mpr ht).trans (by linarith)
      dsimp only [u]; rw [cut.zero_on_inner t h2]; simp
    have htl : ∫ t in (-(3 * eps))..(-eps), ‖u t‖ ^ 2 ≤ 2 * eps * inp.CF ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on (by linarith)
        (hu_int_any (-(3 * eps)) (-eps) (by linarith) (by linarith) (by linarith))
        (intervalIntegrable_const (c := inp.CF ^ 2)) (fun t ht => by
          have habs : |t| = -t := abs_of_nonpos (by linarith [ht.2])
          have hF := inp.F_transition_bound L eps heps hLM t (by rw [habs]; linarith [ht.2])
            (by rw [habs]; linarith [ht.1])
          have hchi := cut.range_bound t
          dsimp only [u]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hchi.2])]
          have hle : (1 - cut.χ t) * ‖inp.F_minus L eps t‖ ≤ inp.CF := by
            calc
              _ ≤ 1 * inp.CF := mul_le_mul (by linarith [hchi.1]) hF (norm_nonneg _) zero_le_one
              _ = inp.CF := one_mul _
          exact pow_le_pow_left₀ (mul_nonneg (by linarith [hchi.2]) (norm_nonneg _)) hle 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have htr : ∫ t in eps..(3 * eps), ‖u t‖ ^ 2 ≤ 2 * eps * inp.CF ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on (by linarith)
        (hu_int_any eps (3 * eps) (by linarith) (by linarith) (by linarith))
        (intervalIntegrable_const (c := inp.CF ^ 2)) (fun t ht => by
          have habs : |t| = t := abs_of_nonneg (by linarith [ht.1])
          have hF := inp.F_transition_bound L eps heps hLM t (by rw [habs]; linarith [ht.1])
            (by rw [habs]; exact ht.2)
          have hchi := cut.range_bound t
          dsimp only [u]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hchi.2])]
          have hle : (1 - cut.χ t) * ‖inp.F_minus L eps t‖ ≤ inp.CF := by
            calc
              _ ≤ 1 * inp.CF := mul_le_mul (by linarith [hchi.1]) hF (norm_nonneg _) zero_le_one
              _ = inp.CF := one_mul _
          exact pow_le_pow_left₀ (mul_nonneg (by linarith [hchi.2]) (norm_nonneg _)) hle 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have htl_nn : 0 ≤ ∫ t in (-(3 * eps))..(-eps), ‖u t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have htr_nn : 0 ≤ ∫ t in eps..(3 * eps), ‖u t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hsub_eq : (∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2) - (∫ t in (-π)..π, ‖u t‖ ^ 2) =
        -((∫ t in (-(3 * eps))..(-eps), ‖u t‖ ^ 2) + (∫ t in eps..(3 * eps), ‖u t‖ ^ 2)) := by
      linarith
    rw [← mul_sub, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos), abs_neg,
      abs_of_nonneg (add_nonneg htl_nn htr_nn)]
    have heps_le_eta32 : eps ≤ eta * Real.sqrt eta := by
      have hsq : eta * eta = eps := Real.mul_self_sqrt heps.le
      have heta_le_sq : eta ≤ Real.sqrt eta := by
        nlinarith [Real.mul_self_sqrt heta_pos.le, Real.sqrt_nonneg eta, hsqrt_eta_le1]
      nlinarith
    calc
      (2 * π)⁻¹ * ((∫ t in (-(3 * eps))..(-eps), ‖u t‖ ^ 2) + (∫ t in eps..(3 * eps), ‖u t‖ ^ 2))
        ≤ (2 * π)⁻¹ * (4 * eps * inp.CF ^ 2) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h2pi_pos.le)
      _ = ((2 / π) * inp.CF ^ 2) * eps := by field_simp; ring
      _ ≤ ((2 / π) * inp.CF ^ 2) * (eta * Real.sqrt eta) :=
          mul_le_mul_of_nonneg_left heps_le_eta32 (by positivity)
      _ = ((2 / π) * inp.CF ^ 2) * eta * Real.sqrt eta := by ring
  -- Step 5: Combine with the prefactor asymptotic `peakTemplate_prefactor_sub_le`
  have hpref : |4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1) -
      2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤
      4 * oddInd L * Real.exp (-2 * b) * eta * delta := by
    have h := peakTemplate_prefactor_sub_le (L := L) (b := b) heps hlam_pos
      (by dsimp only [alpha, delta] at h2alpha_le1; linarith)
    have h2a : 2 * alpha = 2 * lam * (eps * Real.sqrt eps) := by dsimp only [alpha, delta, eta]; ring
    rw [h2a]
    exact h
  have hpref_bound : |4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1) -
      2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤ 4 * eta * Real.sqrt eta := by
    have ho : oddInd L ≤ 1 := (le_abs_self _).trans (norm_oddInd_le_one L)
    have hexp : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdelta_le : delta ≤ Real.sqrt eta := by
      dsimp only [delta]
      have h1 : eps ≤ eta := by
        nlinarith [Real.mul_self_sqrt heps.le, heta_le1]
      have h2 : eta ≤ Real.sqrt eta := by
        nlinarith [Real.mul_self_sqrt heta_pos.le, Real.sqrt_nonneg eta, hsqrt_eta_le1]
      nlinarith
    have hprod : oddInd L * Real.exp (-2 * b) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le ho).trans hexp
    have hprod_nn : 0 ≤ oddInd L * Real.exp (-2 * b) :=
      mul_nonneg (oddInd_nonneg L) (Real.exp_pos _).le
    calc
      |4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1) -
          2 * oddInd L * eta * Real.exp (-2 * b) / lam|
        ≤ 4 * oddInd L * Real.exp (-2 * b) * eta * delta := hpref
      _ = 4 * (oddInd L * Real.exp (-2 * b)) * (eta * delta) := by ring
      _ ≤ 4 * 1 * (eta * Real.sqrt eta) := by
          have h1 : 4 * (oddInd L * Real.exp (-2 * b)) ≤ 4 * 1 := by linarith
          have h2 : eta * delta ≤ eta * Real.sqrt eta :=
            mul_le_mul_of_nonneg_left hdelta_le heta_pos.le
          exact mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 4 * eta * Real.sqrt eta := by ring
  -- Triangle inequality across all three pieces
  have htri :
      |((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2) -
        2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤
      |((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2) -
        ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t‖ ^ 2)| +
      |((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t‖ ^ 2) -
        ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2)| +
      |((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2) -
        2 * oddInd L * eta * Real.exp (-2 * b) / lam| := by
    have h1 := abs_sub_le
      ((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2)
      ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t‖ ^ 2)
      (2 * oddInd L * eta * Real.exp (-2 * b) / lam)
    have h2 := abs_sub_le
      ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖u t‖ ^ 2)
      ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖v t‖ ^ 2)
      (2 * oddInd L * eta * Real.exp (-2 * b) / lam)
    linarith
  rw [hv_norm_sq] at htri hdiff_uv
  have hsum : ((2 / π) * inp.CF ^ 2) * eta * Real.sqrt eta +
      (Real.sqrt K * (2 * Real.sqrt (2 / lam) + Real.sqrt K)) * eta * Real.sqrt eta +
      4 * eta * Real.sqrt eta = C_loc * eta * Real.sqrt eta := by
    dsimp only [C_loc]; ring
  change |((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖inp.F_minus L eps t‖ ^ 2) -
      2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤ C_loc * eta * Real.sqrt eta
  linarith

end QD.LargeL
