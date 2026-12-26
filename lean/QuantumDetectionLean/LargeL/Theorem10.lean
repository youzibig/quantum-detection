module

public import QuantumDetectionLean.LargeL.Theorem7
public import QuantumDetectionLean.LargeL.PeakEstimate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology Real ComplexConjugate

namespace QD.LargeL

set_option maxHeartbeats 1000000

/-!
# Proposition 9 & Theorem 10 (Pages 11–12): Threshold Scaling and Cubic Observation Horizon

This file formalizes:
1. Exact algebraic identities at the first threshold `A = π`, `R = 1/2`, `a_L = π - π v^2 / (8 L^2)`.
2. An explicit `C^1` cubic Hermite cutoff `explicitCutoff : SmoothCutoff eps (3/2)`.
3. **Proposition 9 (p. 11, Eq. (25))**:
   `L [P_L(a_L) - P_∞(a_L)] = o · v e^{-v} + o(1)` for fixed `v ≥ 0`
   (`proposition9_v_zero` and `proposition9_scaling`).
4. **General Parseval derivative tail bound** (`parseval_derivative_tail_bound`):
   for periodic `C^1` / `H^1` functions `g` on `[-π, π]`,
   `∑_{n > N} |c_{-n}(g)|^2 ≤ N^{-2} (2π)⁻¹ ∫_{-π}^π ‖g'(t)‖^2 dt`.
5. **Outer cutoff derivative `L^2` bound** (`cutoff_deriv_L2_bound`):
   `(2π)⁻¹ ∫_{-π}^π ‖(χ F_-)'(t)‖^2 dt ≤ C (ε⁻¹ + L^2 log(π / (2ε)))`.
6. **Theorem 10 (p. 12, Eq. (27))**:
   when `N / L^3 → s ∈ (0, ∞]` (and even `s = 0` when `N / (L^{3/2} √(log L)) → ∞`),
   `L [P_L^{[N]}(a_L) - P_∞(a_L)] = o · v e^{-v} (1 - e^{-π^2 v^3 s / 16}) + o(1)`
   (`theorem10_cubic_horizon_finite`, `theorem10_cubic_horizon_infty`, `theorem10_cubic_horizon_zero`).
-/

/-! ### Section 1: Exact algebraic identities at the first threshold `A = π, R = 1/2` -/

lemma first_threshold_lam :
    (1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹ = Real.sqrt (π / 2) := by
  have hpi : 0 < π := Real.pi_pos
  have h2pi : Real.sqrt (2 * π) = 2 * Real.sqrt (π / 2) := by
    have h1 : 2 * π = 4 * (π / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
  rw [div_inv_eq_mul, h2pi]
  ring

lemma first_threshold_eta {v : ℝ} {L : ℕ} (hv : 0 < v) (hL : 1 ≤ L) :
    Real.sqrt (peakEps v L) = (v / (2 * (L : ℝ))) * Real.sqrt (π / 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold peakEps
  have hrew : π * v ^ 2 / (8 * (L : ℝ) ^ 2) = (v / (2 * (L : ℝ))) ^ 2 * (π / 2) := by ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma first_threshold_b {v : ℝ} {L : ℕ} (hv : 0 < v) (hL : 1 ≤ L) :
    (L : ℝ) * Real.sqrt (2 * peakEps v L / π) = v / 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  unfold peakEps
  have hrew : 2 * (π * v ^ 2 / (8 * (L : ℝ) ^ 2)) / π = (v / (2 * (L : ℝ))) ^ 2 := by
    field_simp; ring
  rw [hrew, Real.sqrt_sq (by positivity)]
  field_simp

lemma first_threshold_prefactor {v : ℝ} {L : ℕ} (hv : 0 < v) (hL : 1 ≤ L) :
    let lam := (1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹
    let eta := Real.sqrt (peakEps v L)
    let b := (L : ℝ) * Real.sqrt (2 * peakEps v L / π)
    (L : ℝ) * (2 * oddInd L * eta * Real.exp (-2 * b) / lam) =
      oddInd L * v * Real.exp (-v) := by
  dsimp only
  rw [first_threshold_lam, first_threshold_eta hv hL, first_threshold_b hv hL]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsq : Real.sqrt (π / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2b : -2 * (v / 2) = -v := by ring
  rw [h2b]
  field_simp

lemma first_threshold_exponent {v : ℝ} {L N : ℕ} (hv : 0 < v) (hL : 1 ≤ L) :
    let lam := (1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹
    let delta := peakEps v L * Real.sqrt (peakEps v L)
    2 * (N : ℝ) * (lam * delta) = π ^ 2 * v ^ 3 * ((N : ℝ) / (L : ℝ) ^ 3) / 16 := by
  dsimp only
  rw [first_threshold_lam, first_threshold_eta hv hL]
  unfold peakEps
  have hsq : Real.sqrt (π / 2) * Real.sqrt (π / 2) = π / 2 :=
    Real.mul_self_sqrt (by positivity)
  have hLne : (L : ℝ) ≠ 0 := by positivity
  calc
    2 * (N : ℝ) * (Real.sqrt (π / 2) * (π * v ^ 2 / (8 * (L : ℝ) ^ 2) *
        (v / (2 * (L : ℝ)) * Real.sqrt (π / 2))))
      = 2 * (N : ℝ) * (π * v ^ 3 / (16 * (L : ℝ) ^ 3)) *
          (Real.sqrt (π / 2) * Real.sqrt (π / 2)) := by ring
    _ = 2 * (N : ℝ) * (π * v ^ 3 / (16 * (L : ℝ) ^ 3)) * (π / 2) := by rw [hsq]
    _ = π ^ 2 * v ^ 3 * ((N : ℝ) / (L : ℝ) ^ 3) / 16 := by field_simp

lemma first_threshold_L_mul_eta {v : ℝ} {L : ℕ} (hv : 0 < v) (hL : 1 ≤ L) :
    (L : ℝ) * Real.sqrt (peakEps v L) = (v / 2) * Real.sqrt (π / 2) := by
  rw [first_threshold_eta hv hL]
  have hLne : (L : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Section 2: Explicit `C^1` cubic Hermite smooth cutoff -/

/-- Cubic Hermite ramp `s(x) = 3 x^2 - 2 x^3` on `[0, 1]`, extended by `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
def hermiteRamp (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else 3 * x ^ 2 - 2 * x ^ 3

def hermiteRampDeriv (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 0 else 6 * x * (1 - x)

lemma hermiteRamp_range (x : ℝ) : 0 ≤ hermiteRamp x ∧ hermiteRamp x ≤ 1 := by
  unfold hermiteRamp
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1 h2
    constructor
    · have : 3 * x ^ 2 - 2 * x ^ 3 = x ^ 2 * (3 - 2 * x) := by ring
      rw [this]; nlinarith [sq_nonneg x]
    · have : 1 - (3 * x ^ 2 - 2 * x ^ 3) = (1 - x) ^ 2 * (1 + 2 * x) := by ring
      nlinarith [sq_nonneg (1 - x)]

lemma hermiteRampDeriv_bound (x : ℝ) : |hermiteRampDeriv x| ≤ 3 / 2 := by
  unfold hermiteRampDeriv
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith [sq_nonneg (x - 1 / 2)]

lemma hasDerivAt_hermiteRamp (x : ℝ) :
    HasDerivAt hermiteRamp (hermiteRampDeriv x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hev : hermiteRamp =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp [hermiteRamp, hy.le]
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have hval : hermiteRampDeriv x = 0 := by simp [hermiteRampDeriv, hx0.le]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · -- At `x = 0`: `hermiteRamp y / y → 0`
    have hval : hermiteRampDeriv 0 = 0 := by simp [hermiteRampDeriv]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : hermiteRamp 0 = 0 := by simp [hermiteRamp]
    simp only [h0, zero_add, sub_zero, smul_eq_mul]
    refine squeeze_zero_norm' (a := fun t : ℝ => 3 * |t|) ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
      rw [Real.norm_eq_abs]
      by_cases ht0 : t ≤ 0
      · simp [hermiteRamp, ht0]
      · push Not at ht0
        have ht1 : ¬(1 ≤ t) := not_le.mpr ht.2
        simp only [hermiteRamp, not_le.mpr ht0, ht1, ↓reduceIte]
        have heq : t⁻¹ * (3 * t ^ 2 - 2 * t ^ 3) = t * (3 - 2 * t) := by
          field_simp
        rw [heq, abs_mul, abs_of_pos ht0, abs_of_pos (by linarith [ht.2])]
        nlinarith
    · have h0' : Tendsto (fun t : ℝ => 3 * |t|) (𝓝 0) (𝓝 (3 * |(0 : ℝ)|)) :=
        tendsto_const_nhds.mul continuous_abs.continuousAt.tendsto
      simpa using h0'.mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hev : hermiteRamp =ᶠ[𝓝 x] (fun y => 3 * y ^ 2 - 2 * y ^ 3) := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
        simp [hermiteRamp, not_le.mpr hy.1, not_le.mpr hy.2]
      have hd : HasDerivAt (fun y : ℝ => 3 * y ^ 2 - 2 * y ^ 3) (6 * x * (1 - x)) x := by
        have h2 := ((hasDerivAt_id' x).pow 2).const_mul 3
        have h3 := ((hasDerivAt_id' x).pow 3).const_mul 2
        convert h2.sub h3 using 1; ring
      have hval : hermiteRampDeriv x = 6 * x * (1 - x) := by
        simp [hermiteRampDeriv, not_le.mpr hx0, not_le.mpr hx1]
      rw [hval]
      exact hd.congr_of_eventuallyEq hev
    · -- At `x = 1`: `(hermiteRamp (1 + t) - 1) / t → 0`
      have hval : hermiteRampDeriv 1 = 0 := by simp [hermiteRampDeriv]
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      have h1 : hermiteRamp 1 = 1 := by simp [hermiteRamp]
      simp only [h1, smul_eq_mul]
      refine squeeze_zero_norm' (a := fun t : ℝ => 3 * |t|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with t ht
        rw [Real.norm_eq_abs]
        by_cases ht0 : 0 ≤ t
        · simp [hermiteRamp, show ¬(1 + t ≤ 0) by linarith, show 1 ≤ 1 + t by linarith]
        · push Not at ht0
          have hpos : ¬(1 + t ≤ 0) := by linarith [ht.1]
          have hlt1 : ¬(1 ≤ 1 + t) := by linarith
          simp only [hermiteRamp, hpos, hlt1, ↓reduceIte]
          have heq : t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1) = (-t) * (3 + 2 * t) := by
            have htne : t ≠ 0 := ht0.ne
            field_simp; ring
          rw [heq, abs_mul, abs_neg, abs_of_neg ht0, abs_of_pos (by linarith [ht.1])]
          nlinarith
      · have h0' : Tendsto (fun t : ℝ => 3 * |t|) (𝓝 0) (𝓝 (3 * |(0 : ℝ)|)) :=
          tendsto_const_nhds.mul continuous_abs.continuousAt.tendsto
        simpa using h0'.mono_left nhdsWithin_le_nhds
    · have hev : hermiteRamp =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hy1 : 1 < y := hy
        simp [hermiteRamp, show ¬(y ≤ 0) by linarith, hy1.le]
      have hd : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have hval : hermiteRampDeriv x = 0 := by
        simp [hermiteRampDeriv, show ¬(x ≤ 0) by linarith, hx1.le]
      rw [hval]
      exact hd.congr_of_eventuallyEq hev

/-- Explicit `C^1` cutoff `χ(t) = hermiteRamp ((|t| - 2ε) / ε)` satisfying `SmoothCutoff eps (3/2)`. -/
def explicitCutoff {eps : ℝ} (heps : 0 < eps) : SmoothCutoff eps (3 / 2) where
  χ t := hermiteRamp ((|t| - 2 * eps) / eps)
  χ' t := if 0 ≤ t then hermiteRampDeriv ((t - 2 * eps) / eps) / eps
          else -(hermiteRampDeriv ((-t - 2 * eps) / eps) / eps)
  hC_chi := by norm_num
  range_bound t := hermiteRamp_range _
  zero_on_inner t ht := by
    have hle : (|t| - 2 * eps) / eps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
    simp [hermiteRamp, hle]
  one_on_outer t ht := by
    have hge : 1 ≤ (|t| - 2 * eps) / eps := (one_le_div heps).mpr (by linarith)
    simp [hermiteRamp, show ¬((|t| - 2 * eps) / eps ≤ 0) by linarith, hge]
  hasDeriv t _ := by
    by_cases ht0 : t = 0
    · subst ht0
      have hev : (fun y : ℝ => hermiteRamp ((|y| - 2 * eps) / eps)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (by linarith : -eps < 0) heps] with y hy
        have habs : |y| ≤ 2 * eps := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        have hle : (|y| - 2 * eps) / eps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
        simp [hermiteRamp, hle]
      have hval : (if (0 : ℝ) ≤ 0 then hermiteRampDeriv ((0 - 2 * eps) / eps) / eps
          else -(hermiteRampDeriv ((-0 - 2 * eps) / eps) / eps)) = 0 := by
        have hle : (0 - 2 * eps) / eps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
        simp only [le_refl, ↓reduceIte, hermiteRampDeriv, hle, zero_div]
      rw [hval]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hneg))]
        have hev : (fun y : ℝ => hermiteRamp ((|y| - 2 * eps) / eps)) =ᶠ[𝓝 t]
            (fun y => hermiteRamp ((-y - 2 * eps) / eps)) := by
          filter_upwards [Iio_mem_nhds hneg] with y hy
          rw [abs_of_neg hy]
        have hlin : HasDerivAt (fun y : ℝ => (-y - 2 * eps) / eps) (-(1 / eps)) t := by
          convert (((hasDerivAt_id' t).neg.sub_const (2 * eps)).div_const eps) using 1
          ring
        have hcomp := (hasDerivAt_hermiteRamp ((-t - 2 * eps) / eps)).comp t hlin
        dsimp only [Function.comp_def] at hcomp
        have hval : hermiteRampDeriv ((-t - 2 * eps) / eps) * -(1 / eps) =
            -(hermiteRampDeriv ((-t - 2 * eps) / eps) / eps) := by ring
        rw [hval] at hcomp
        exact hcomp.congr_of_eventuallyEq hev
      · rw [ite_eq_left_iff.mpr (fun h => absurd hpos.le h)]
        have hev : (fun y : ℝ => hermiteRamp ((|y| - 2 * eps) / eps)) =ᶠ[𝓝 t]
            (fun y => hermiteRamp ((y - 2 * eps) / eps)) := by
          filter_upwards [Ioi_mem_nhds hpos] with y hy
          rw [abs_of_pos hy]
        have hlin : HasDerivAt (fun y : ℝ => (y - 2 * eps) / eps) (1 / eps) t := by
          simpa using ((hasDerivAt_id' t).sub_const (2 * eps)).div_const eps
        have hcomp := (hasDerivAt_hermiteRamp ((t - 2 * eps) / eps)).comp t hlin
        dsimp only [Function.comp_def] at hcomp
        have hval : hermiteRampDeriv ((t - 2 * eps) / eps) * (1 / eps) =
            hermiteRampDeriv ((t - 2 * eps) / eps) / eps := by ring
        rw [hval] at hcomp
        exact hcomp.congr_of_eventuallyEq hev
  deriv_bound t _ := by
    split_ifs
    · rw [abs_div, abs_of_pos heps]
      exact div_le_div_of_nonneg_right (hermiteRampDeriv_bound _) heps.le
    · rw [abs_neg, abs_div, abs_of_pos heps]
      exact div_le_div_of_nonneg_right (hermiteRampDeriv_bound _) heps.le
  deriv_zero_inner t ht := by
    split_ifs with h
    · have hle : (t - 2 * eps) / eps ≤ 0 := by
        rw [abs_of_nonneg h] at ht
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
      simp [hermiteRampDeriv, hle]
    · push Not at h
      have hle : (-t - 2 * eps) / eps ≤ 0 := by
        rw [abs_of_neg h] at ht
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) heps.le
      simp [hermiteRampDeriv, hle]
  deriv_zero_outer t ht := by
    split_ifs with h
    · have hge : 1 ≤ (t - 2 * eps) / eps := by
        rw [abs_of_nonneg h] at ht
        exact (one_le_div heps).mpr (by linarith)
      simp [hermiteRampDeriv, show ¬((t - 2 * eps) / eps ≤ 0) by linarith, hge]
    · push Not at h
      have hge : 1 ≤ (-t - 2 * eps) / eps := by
        rw [abs_of_neg h] at ht
        exact (one_le_div heps).mpr (by linarith)
      simp [hermiteRampDeriv, show ¬((-t - 2 * eps) / eps ≤ 0) by linarith, hge]
  measurable_χ := by
    have hcont : Continuous (fun t : ℝ => hermiteRamp ((|t| - 2 * eps) / eps)) := by
      have hr : Continuous hermiteRamp :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hermiteRamp x).continuousAt
      exact hr.comp (((continuous_abs.sub continuous_const).div_const eps))
    exact hcont.measurable
  measurable_χ' := by
    have hmd : Measurable hermiteRampDeriv := by
      unfold hermiteRampDeriv
      refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
      refine Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const ?_
      fun_prop
    refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ ?_
    · exact (hmd.comp (by fun_prop)).div_const eps
    · exact ((hmd.comp (by fun_prop)).div_const eps).neg

/-! ### Section 3: Proposition 9 (Page 11, Eq. (25)) -/

/-- **Proposition 9 (`v = 0` case, p. 11)**:
At `v = 0`, `a_L = π` is fixed below/at threshold, so Theorem 7's `O(L^{-2})` rate yields
`L [P_L(π) - P_∞(π)] → 0`. -/
theorem proposition9_v_zero
    (data : ResolventBoundaryData π)
    (hedge : EdgePointwiseHyp π data.D_a data.E_L) :
    Tendsto (fun L : ℕ => (L : ℝ) * (data.P_L L - P_inf π data.D_a)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hrate⟩ := theorem7_below_threshold_rate le_rfl data hedge
  have hzero : Tendsto (fun L : ℕ => C / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hLpos]
  calc
    (L : ℝ) * |data.P_L L - P_inf π data.D_a|
      ≤ (L : ℝ) * (C / (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hrate L hL) hLpos.le
    _ = C / (L : ℝ) := by field_simp

/-- Upstream boundary data at `a_L = π - π v^2 / (8 L^2)` (`v > 0`) for Proposition 9 (p. 11):
combines `PeakPointwiseInput` (at `A = π`, `R = 1/2`) with the exact p. 3 boundary integral for
`P_L(a_L)` and the outer-region (`|t| ≥ ε_L`) single-open-channel + pointwise closed-channel
decomposition. The outer integral error `O(L^{-2})` and local peak contribution are proved below. -/
structure FirstThresholdData (v : ℝ) where
  hv : 0 < v
  peak : PeakPointwiseInput
  hA : peak.A = π
  hR : peak.R = 1 / 2
  hM : (v / 2) * Real.sqrt (π / 2) ≤ peak.M
  P_L : ℕ → ℝ
  P_inf_seq : ℕ → ℝ
  openTerm : ℕ → ℝ → ℂ
  closedTerm : ℕ → ℝ → ℂ
  open_measurable : ∀ L, Measurable (openTerm L)
  closed_measurable : ∀ L, Measurable (closedTerm L)
  /-- Exact p. 3 boundary integral for `P_L(a_L)` in centered coordinate `t = ω - π`. -/
  P_L_eq : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    P_L L = (2 * π)⁻¹ * ∫ t in (-π)..π, ‖peak.F_minus L (peakEps v L) t‖ ^ 2
  /-- On `|t| ≥ ε_L`, `F_- = openTerm + closedTerm` (single open channel + closed channels). -/
  outer_split : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    ∀ t ∈ Icc (-π) π, peakEps v L ≤ |t| →
      peak.F_minus L (peakEps v L) t = openTerm L t + closedTerm L t
  /-- Single open channel gives the limiting integrand `P_∞(a_L)` on `|t| ≥ ε_L`,
  while `|t| < ε_L` has no open channels. -/
  P_inf_eq : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    P_inf_seq L = (2 * π)⁻¹ *
      ((∫ t in (-π)..(-peakEps v L), ‖openTerm L t‖ ^ 2) +
       (∫ t in (peakEps v L)..π, ‖openTerm L t‖ ^ 2))
  /-- Open channel is bounded by `1` on `|t| ≥ ε_L` (`|O_L / D_a| ≤ 1`). -/
  open_bound : ∀ L : ℕ, 1 ≤ L → ∀ t ∈ Icc (-π) π, peakEps v L ≤ |t| → ‖openTerm L t‖ ≤ 1
  /-- Pointwise closed-channel bounds on `|t| ≥ ε_L` (p. 11). -/
  M_cl : ℝ
  C_sep : ℝ
  c_sep : ℝ
  C_edge : ℝ
  c_edge : ℝ
  hM_cl : 0 ≤ M_cl
  hC_sep : 0 ≤ C_sep
  hc_sep : 0 < c_sep
  hC_edge : 0 ≤ C_edge
  hc_edge : 0 < c_edge
  closed_unif : ∀ L : ℕ, 1 ≤ L → ∀ t ∈ Icc (-π) π, peakEps v L ≤ |t| → ‖closedTerm L t‖ ≤ M_cl
  closed_decay : ∀ L : ℕ, 1 ≤ L → ∀ t ∈ Icc (-π) π, peakEps v L ≤ |t| →
    ‖closedTerm L t‖ ≤
      C_sep * Real.exp (-c_sep * (L : ℝ)) + C_edge * Real.exp (-c_edge * (L : ℝ) * Real.sqrt |t|)

/-- Outer-region (`|t| ≥ ε_L`) integrated difference between `P_L(a_L)` and `P_∞(a_L)` is `O(L^{-2})`. -/
lemma outer_region_diff_bound {v : ℝ} (d : FirstThresholdData v) :
    ∃ C_out : ℝ, 0 ≤ C_out ∧ ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
      |((2 * π)⁻¹ * ((∫ t in (-π)..(-peakEps v L), ‖d.peak.F_minus L (peakEps v L) t‖ ^ 2) +
          (∫ t in (peakEps v L)..π, ‖d.peak.F_minus L (peakEps v L) t‖ ^ 2))) -
        d.P_inf_seq L| ≤ C_out / (L : ℝ) ^ 2 := by
  let C_out := (2 + d.M_cl) *
    (2 * d.C_sep / d.c_sep ^ 2 + (2 * π)⁻¹ * (8 * d.C_edge / d.c_edge ^ 2))
  refine ⟨C_out, by dsimp only [C_out]; have := d.hM_cl; have := d.hC_sep; have := d.hC_edge; positivity, ?_⟩
  intro L hL heps_lt
  set eps := peakEps v L
  have heps_pos : 0 < eps := by
    have := d.hv; have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    dsimp only [eps, peakEps]; positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h2pi_pos : 0 < 2 * π := by positivity
  -- Helper: bound `|∫_a^b (‖F_-‖^2 - ‖openTerm‖^2)|` on any interval `[a, b] ⊆ [-π, π]` where `eps ≤ |t|`
  have hseg : ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
      (∀ t ∈ Icc a b, eps ≤ |t|) →
      |(∫ t in a..b, ‖d.peak.F_minus L eps t‖ ^ 2) - (∫ t in a..b, ‖d.openTerm L t‖ ^ 2)| ≤
        (2 + d.M_cl) * ((b - a) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
          d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2)) := by
    intro a b ha hab hb hge
    have hF_int : IntervalIntegrable (fun t => ‖d.peak.F_minus L eps t‖ ^ 2) volume a b := by
      refine (intervalIntegrable_const (c := (1 + d.M_cl) ^ 2)).mono_fun' ?_ ?_
      · exact ((d.peak.F_measurable L eps).norm.pow_const 2).aestronglyMeasurable
      · rw [uIoc_of_le hab]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hticc : t ∈ Icc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hteps : eps ≤ |t| := hge t (Ioc_subset_Icc_self ht)
        rw [Real.norm_of_nonneg (sq_nonneg _), d.outer_split L hL heps_lt t hticc hteps]
        have htri : ‖d.openTerm L t + d.closedTerm L t‖ ≤ 1 + d.M_cl :=
          (norm_add_le _ _).trans (add_le_add (d.open_bound L hL t hticc hteps) (d.closed_unif L hL t hticc hteps))
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hO_int : IntervalIntegrable (fun t => ‖d.openTerm L t‖ ^ 2) volume a b := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
      · exact ((d.open_measurable L).norm.pow_const 2).aestronglyMeasurable
      · rw [uIoc_of_le hab]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hticc : t ∈ Icc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := d.open_bound L hL t hticc (hge t (Ioc_subset_Icc_self ht))
        nlinarith [norm_nonneg (d.openTerm L t)]
    let maj : ℝ → ℝ := fun t =>
      (2 + d.M_cl) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ)) +
        d.C_edge * Real.exp (-(d.c_edge * (L : ℝ)) * Real.sqrt |t - 0|))
    have hmaj_cont : Continuous maj := by unfold maj; fun_prop
    rw [← intervalIntegral.integral_sub hF_int hO_int]
    have hpt : ∀ t ∈ Icc a b,
        |‖d.peak.F_minus L eps t‖ ^ 2 - ‖d.openTerm L t‖ ^ 2| ≤ maj t := by
      intro t ht
      have hticc : t ∈ Icc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hteps : eps ≤ |t| := hge t ht
      rw [d.outer_split L hL heps_lt t hticc hteps]
      have h1 := abs_norm_add_sq_sub_norm_sq_le (d.openTerm L t) (d.closedTerm L t)
      have h2 := d.open_bound L hL t hticc hteps
      have h3 := d.closed_unif L hL t hticc hteps
      have h4 := d.closed_decay L hL t hticc hteps
      have h5 : 2 * ‖d.openTerm L t‖ + ‖d.closedTerm L t‖ ≤ 2 + d.M_cl := by linarith
      calc
        |‖d.openTerm L t + d.closedTerm L t‖ ^ 2 - ‖d.openTerm L t‖ ^ 2|
          ≤ (2 * ‖d.openTerm L t‖ + ‖d.closedTerm L t‖) * ‖d.closedTerm L t‖ := h1
        _ ≤ (2 + d.M_cl) * ‖d.closedTerm L t‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
        _ ≤ (2 + d.M_cl) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ)) +
              d.C_edge * Real.exp (-d.c_edge * (L : ℝ) * Real.sqrt |t|)) :=
            mul_le_mul_of_nonneg_left h4 (by linarith [d.hM_cl])
        _ = maj t := by unfold maj; simp only [sub_zero, neg_mul]
    calc
      |∫ t in a..b, (‖d.peak.F_minus L eps t‖ ^ 2 - ‖d.openTerm L t‖ ^ 2)|
        ≤ ∫ t in a..b, |‖d.peak.F_minus L eps t‖ ^ 2 - ‖d.openTerm L t‖ ^ 2| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t => ‖d.peak.F_minus L eps t‖ ^ 2 - ‖d.openTerm L t‖ ^ 2) hab
      _ ≤ ∫ t in a..b, maj t :=
          intervalIntegral.integral_mono_on hab (hF_int.sub hO_int).norm
            (hmaj_cont.intervalIntegrable a b) hpt
      _ = (2 + d.M_cl) * ((b - a) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
            d.C_edge * ∫ t in a..b, Real.exp (-(d.c_edge * (L : ℝ)) * Real.sqrt |t - 0|)) := by
          unfold maj
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const
              ((by fun_prop : Continuous fun t : ℝ =>
                d.C_edge * Real.exp (-(d.c_edge * (L : ℝ)) * Real.sqrt |t - 0|)).intervalIntegrable a b),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      _ ≤ (2 + d.M_cl) * ((b - a) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
            d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2)) := by
          have hint_le := integral_exp_neg_mul_sqrt_abs_sub_le (e := 0) (mul_pos d.hc_edge hLpos) hab
          have h1 : d.C_edge * ∫ t in a..b, Real.exp (-(d.c_edge * (L : ℝ)) * Real.sqrt |t - 0|) ≤
              d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le d.hC_edge
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [d.hM_cl])
  rw [d.P_inf_eq L hL heps_lt, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)]
  have hseg_l := hseg (-π) (-eps) le_rfl (by linarith) (by linarith) fun t ht => by
    rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
  have hseg_r := hseg eps π (by linarith) heps_lt.le le_rfl fun t ht => by
    rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
  have htri : |((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
        (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2)) -
      ((∫ t in (-π)..(-eps), ‖d.openTerm L t‖ ^ 2) +
        (∫ t in eps..π, ‖d.openTerm L t‖ ^ 2))| ≤
      |(∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) -
        (∫ t in (-π)..(-eps), ‖d.openTerm L t‖ ^ 2)| +
      |(∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2) -
        (∫ t in eps..π, ‖d.openTerm L t‖ ^ 2)| := by
    have heq : ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
          (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2)) -
        ((∫ t in (-π)..(-eps), ‖d.openTerm L t‖ ^ 2) +
          (∫ t in eps..π, ‖d.openTerm L t‖ ^ 2)) =
        ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) -
          (∫ t in (-π)..(-eps), ‖d.openTerm L t‖ ^ 2)) +
        ((∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2) -
          (∫ t in eps..π, ‖d.openTerm L t‖ ^ 2)) := by ring
    rw [heq]; exact abs_add_le _ _
  have hsep : d.C_sep * Real.exp (-d.c_sep * (L : ℝ)) ≤
      (2 * d.C_sep / d.c_sep ^ 2) / (L : ℝ) ^ 2 := by
    have h1 := exp_neg_le_two_div_sq (mul_pos d.hc_sep hLpos)
    have h2 : d.C_sep * Real.exp (-(d.c_sep * (L : ℝ))) ≤
        d.C_sep * (2 / (d.c_sep * (L : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h1 d.hC_sep
    have h3 : d.C_sep * (2 / (d.c_sep * (L : ℝ)) ^ 2) = (2 * d.C_sep / d.c_sep ^ 2) / (L : ℝ) ^ 2 := by
      ring
    simpa [neg_mul] using h2.trans_eq h3
  have hlen_sum : (-eps - -π) + (π - eps) ≤ 2 * π := by linarith
  have hsum_le :
      (2 + d.M_cl) * ((-eps - -π) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
          d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2)) +
      (2 + d.M_cl) * ((π - eps) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
          d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2)) ≤
      (2 + d.M_cl) * ((2 * π) * ((2 * d.C_sep / d.c_sep ^ 2) / (L : ℝ) ^ 2) +
          (8 * d.C_edge / d.c_edge ^ 2) / (L : ℝ) ^ 2) := by
    have h1 : (-eps - -π) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
        (π - eps) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) ≤
        (2 * π) * ((2 * d.C_sep / d.c_sep ^ 2) / (L : ℝ) ^ 2) := by
      rw [← add_mul]
      exact mul_le_mul hlen_sum hsep (mul_nonneg d.hC_sep (Real.exp_pos _).le) h2pi_pos.le
    have h2 : d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2) + d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2) =
        (8 * d.C_edge / d.c_edge ^ 2) / (L : ℝ) ^ 2 := by ring
    have h3 : (2 + d.M_cl) * ((-eps - -π) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
            d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2)) +
          (2 + d.M_cl) * ((π - eps) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
            d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2)) =
        (2 + d.M_cl) * (((-eps - -π) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ))) +
            (π - eps) * (d.C_sep * Real.exp (-d.c_sep * (L : ℝ)))) +
          (d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2) + d.C_edge * (4 / (d.c_edge * (L : ℝ)) ^ 2))) := by
      ring
    rw [h3, h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [d.hM_cl])
  calc
    (2 * π)⁻¹ * |((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
          (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2)) -
        ((∫ t in (-π)..(-eps), ‖d.openTerm L t‖ ^ 2) +
          (∫ t in eps..π, ‖d.openTerm L t‖ ^ 2))|
      ≤ (2 * π)⁻¹ * ((2 + d.M_cl) * ((2 * π) * ((2 * d.C_sep / d.c_sep ^ 2) / (L : ℝ) ^ 2) +
          (8 * d.C_edge / d.c_edge ^ 2) / (L : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (htri.trans ((add_le_add hseg_l hseg_r).trans hsum_le))
          (inv_nonneg.mpr h2pi_pos.le)
    _ = C_out / (L : ℝ) ^ 2 := by
        dsimp only [C_out]
        have h2pi_ne : (2 * π : ℝ) ≠ 0 := h2pi_pos.ne'
        field_simp

/-- **Proposition 9 (p. 11, Eq. (25))**: For fixed `v > 0` and `a_L = π - π v^2 / (8 L^2)`,
`L [P_L(a_L) - P_∞(a_L)] = o · v e^{-v} + o(1)` as `L → ∞`. -/
theorem proposition9_scaling {v : ℝ} (d : FirstThresholdData v) :
    Tendsto (fun L : ℕ => (L : ℝ) * (d.P_L L - d.P_inf_seq L) - oddInd L * v * Real.exp (-v))
      atTop (𝓝 0) := by
  obtain ⟨eps1, C_loc, heps1, hC_loc, hloc⟩ := local_peak_integral_asymptotic d.peak
  obtain ⟨C_out, hC_out, hout⟩ := outer_region_diff_bound d
  -- Eventually `peakEps v L ≤ min eps1 (π / 2)`
  have heps_zero : Tendsto (fun L : ℕ => peakEps v L) atTop (𝓝 0) := by
    unfold peakEps
    have hpow : Tendsto (fun L : ℕ => 8 * (L : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    exact tendsto_const_nhds.div_atTop hpow
  have hev_small : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ peakEps v L ≤ min eps1 (π / 2) := by
    have hmin_pos : 0 < min eps1 (π / 2) := lt_min heps1 (by positivity)
    filter_upwards [eventually_ge_atTop 1,
      heps_zero.eventually (Iic_mem_nhds hmin_pos)] with L hL hle
    exact ⟨hL, hle⟩
  -- Dominating rate `C_loc * (v/2 * √(π/2)) * √((v/(2L)) * √(π/2)) + C_out / L → 0`
  have hrhs_zero : Tendsto (fun L : ℕ =>
      C_loc * ((v / 2) * Real.sqrt (π / 2)) * Real.sqrt (Real.sqrt (peakEps v L)) + C_out / (L : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => Real.sqrt (Real.sqrt (peakEps v L))) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => Real.sqrt (Real.sqrt x)) (𝓝 0) (𝓝 (Real.sqrt (Real.sqrt 0))) :=
        (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousAt.tendsto
      simpa [Function.comp_def] using this.comp heps_zero
    have h2 : Tendsto (fun L : ℕ => C_out / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul (C_loc * ((v / 2) * Real.sqrt (π / 2)))).add h2
  refine squeeze_zero_norm' ?_ hrhs_zero
  filter_upwards [hev_small] with L ⟨hL, heps_le⟩
  set eps := peakEps v L
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have heps_pos : 0 < eps := by
    have := d.hv; dsimp only [eps, peakEps]; positivity
  have heps_le1 : eps ≤ eps1 := heps_le.trans (min_le_left _ _)
  have heps_lt_pi : eps < π := lt_of_le_of_lt (heps_le.trans (min_le_right _ _)) (by linarith [Real.pi_pos])
  have hLM : (L : ℝ) * Real.sqrt eps ≤ d.peak.M := by
    rw [first_threshold_L_mul_eta d.hv hL]; exact d.hM
  -- Split `P_L L = inner + outer`
  have hsplit : d.P_L L =
      ((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖d.peak.F_minus L eps t‖ ^ 2) +
      ((2 * π)⁻¹ * ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
        (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2))) := by
    rw [d.P_L_eq L hL heps_lt_pi, ← mul_add]
    congr 1
    -- Integrability on `[-π, -eps]`, `[-eps, eps]`, `[eps, π]`
    have hint_out : ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π → (∀ t ∈ Icc a b, eps ≤ |t|) →
        IntervalIntegrable (fun t => ‖d.peak.F_minus L eps t‖ ^ 2) volume a b := by
      intro a b ha hab hb hge
      refine (intervalIntegrable_const (c := (1 + d.M_cl) ^ 2)).mono_fun' ?_ ?_
      · exact ((d.peak.F_measurable L eps).norm.pow_const 2).aestronglyMeasurable
      · rw [uIoc_of_le hab]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hticc : t ∈ Icc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hteps : eps ≤ |t| := hge t (Ioc_subset_Icc_self ht)
        rw [Real.norm_of_nonneg (sq_nonneg _), d.outer_split L hL heps_lt_pi t hticc hteps]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_add_le _ _).trans (add_le_add (d.open_bound L hL t hticc hteps) (d.closed_unif L hL t hticc hteps))) 2
    have hint_in : IntervalIntegrable (fun t => ‖d.peak.F_minus L eps t‖ ^ 2) volume (-eps) eps := by
      set eta := Real.sqrt eps
      have heta_pos : 0 < eta := Real.sqrt_pos.mpr heps_pos
      let c := (Real.sqrt (2 * d.peak.A))⁻¹
      have hc_pos : 0 < c := by dsimp only [c]; have := d.peak.hA; positivity
      let M_in := max (d.peak.C3 / d.peak.c1 + 2 * c / (eta * d.peak.c1)) d.peak.CF
      refine (intervalIntegrable_const (c := M_in ^ 2)).mono_fun' ?_ ?_
      · exact ((d.peak.F_measurable L eps).norm.pow_const 2).aestronglyMeasurable
      · rw [uIoc_of_le (by linarith)]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htabs : |t| ≤ eps := abs_le.mpr (Ioc_subset_Icc_self ht)
        have hF_le : ‖d.peak.F_minus L eps t‖ ≤ M_in := by
          by_cases h1 : |t| ≤ eps / 2
          · set y := t / (eps * eta)
            set w := 1 + |y|
            have hw_pos : 0 < w := by dsimp only [w]; linarith [abs_nonneg y]
            have hD_low := d.peak.D_lower L eps heps_pos hLM t h1
            have hPdiff := d.peak.P_diff L eps heps_pos hLM t h1
            set b := (L : ℝ) * Real.sqrt (2 * eps / d.peak.A)
            have hb_nn : 0 ≤ b := by dsimp only [b]; have := d.peak.hA; positivity
            set P0 : ℂ := -2 * I * (c : ℂ) * (oddInd L : ℂ) * Complex.exp (-(b : ℂ))
            have hP0_bound : ‖P0‖ ≤ 2 * c := by
              dsimp only [P0]
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
                Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Real.norm_eq_abs,
                ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
              have hprod : |oddInd L| * Real.exp (-b) ≤ 1 := by
                calc
                  _ ≤ 1 * 1 := mul_le_mul (norm_oddInd_le_one L) (Real.exp_le_one_iff.mpr (by linarith))
                    (Real.exp_pos _).le zero_le_one
                  _ = 1 := one_mul 1
              nlinarith
            have hP_bound : ‖d.peak.P_scaled L eps y‖ ≤ d.peak.C3 * eta * w + 2 * c := by
              have := norm_sub_norm_le (d.peak.P_scaled L eps y) P0; linarith
            have hq := d.peak.quotient_eq L eps heps_pos hLM t h1
            have heta_ne : (eta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heta_pos.ne'
            have hF_eq : d.peak.F_minus L eps t = (d.peak.P_scaled L eps y / d.peak.D_scaled L eps y) / (eta : ℂ) := by
              rw [← hq]; dsimp only [eta]; field_simp
            rw [hF_eq, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg heta_pos.le]
            have hdiv : ‖d.peak.P_scaled L eps y‖ / ‖d.peak.D_scaled L eps y‖ ≤
                (d.peak.C3 * eta * w + 2 * c) / (d.peak.c1 * w) :=
              div_le_div₀ (by have := d.peak.hC3; positivity) hP_bound (mul_pos d.peak.hc1 hw_pos) hD_low
            have hle : (d.peak.C3 * eta * w + 2 * c) / (d.peak.c1 * w) / eta ≤
                d.peak.C3 / d.peak.c1 + 2 * c / (eta * d.peak.c1) := by
              have hw1 : 1 ≤ w := by dsimp only [w]; linarith [abs_nonneg y]
              have h1' : (d.peak.C3 * eta * w + 2 * c) / (d.peak.c1 * w) / eta =
                  d.peak.C3 / d.peak.c1 + (2 * c / (eta * d.peak.c1)) / w := by
                have hc1_ne : d.peak.c1 ≠ 0 := d.peak.hc1.ne'
                have hw_ne : w ≠ 0 := hw_pos.ne'
                have heta_ne' : eta ≠ 0 := heta_pos.ne'
                field_simp
              rw [h1']
              linarith [div_le_self (by have := d.peak.hc1; positivity : 0 ≤ 2 * c / (eta * d.peak.c1)) hw1]
            exact ((div_le_div_of_nonneg_right hdiv heta_pos.le).trans hle).trans (le_max_left _ _)
          · push Not at h1
            exact (d.peak.F_transition_bound L eps heps_pos hLM t h1.le (by linarith)).trans (le_max_right _ _)
        exact pow_le_pow_left₀ (norm_nonneg _) hF_le 2
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_out (-π) (-eps) le_rfl (by linarith) (by linarith) fun t ht => by
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
      (hint_in.trans (hint_out eps π (by linarith) heps_lt_pi.le le_rfl fun t ht => by
        rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      hint_in
      (hint_out eps π (by linarith) heps_lt_pi.le le_rfl fun t ht => by
        rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
    linarith
  -- Apply `hloc` with our explicit `C^1` cutoff `explicitCutoff heps_pos`
  have hloc_L := hloc L eps (3 / 2) (explicitCutoff heps_pos) heps_pos heps_le1 hLM
  dsimp only at hloc_L
  rw [d.hA, d.hR] at hloc_L
  have hpref_L := first_threshold_prefactor (L := L) d.hv hL
  dsimp only at hpref_L
  have hout_L := hout L hL heps_lt_pi
  rw [Real.norm_eq_abs, hsplit]
  have hdecomp :
      (L : ℝ) * ((((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖d.peak.F_minus L eps t‖ ^ 2) +
          (2 * π)⁻¹ * ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
            (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2))) - d.P_inf_seq L) -
        oddInd L * v * Real.exp (-v) =
      (L : ℝ) * (((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖d.peak.F_minus L eps t‖ ^ 2) -
          2 * oddInd L * Real.sqrt eps * Real.exp (-2 * ((L : ℝ) * Real.sqrt (2 * eps / π))) /
            ((1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹)) +
      (L : ℝ) * (((2 * π)⁻¹ * ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
            (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2))) - d.P_inf_seq L) := by
    rw [← hpref_L]; ring
  rw [hdecomp]
  calc
    |(L : ℝ) * (((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖d.peak.F_minus L eps t‖ ^ 2) -
          2 * oddInd L * Real.sqrt eps * Real.exp (-2 * ((L : ℝ) * Real.sqrt (2 * eps / π))) /
            ((1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹)) +
      (L : ℝ) * (((2 * π)⁻¹ * ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
            (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2))) - d.P_inf_seq L)|
      ≤ |(L : ℝ) * (((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖d.peak.F_minus L eps t‖ ^ 2) -
          2 * oddInd L * Real.sqrt eps * Real.exp (-2 * ((L : ℝ) * Real.sqrt (2 * eps / π))) /
            ((1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹))| +
        |(L : ℝ) * (((2 * π)⁻¹ * ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
            (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2))) - d.P_inf_seq L)| := abs_add_le _ _
    _ = (L : ℝ) * |((2 * π)⁻¹ * ∫ t in (-eps)..eps, ‖d.peak.F_minus L eps t‖ ^ 2) -
          2 * oddInd L * Real.sqrt eps * Real.exp (-2 * ((L : ℝ) * Real.sqrt (2 * eps / π))) /
            ((1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹)| +
        (L : ℝ) * |((2 * π)⁻¹ * ((∫ t in (-π)..(-eps), ‖d.peak.F_minus L eps t‖ ^ 2) +
            (∫ t in eps..π, ‖d.peak.F_minus L eps t‖ ^ 2))) - d.P_inf_seq L| := by
        rw [abs_mul, abs_mul, abs_of_pos hLpos]
    _ ≤ (L : ℝ) * (C_loc * Real.sqrt eps * Real.sqrt (Real.sqrt eps)) +
        (L : ℝ) * (C_out / (L : ℝ) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hloc_L hLpos.le)
          (mul_le_mul_of_nonneg_left hout_L hLpos.le)
    _ = C_loc * ((L : ℝ) * Real.sqrt eps) * Real.sqrt (Real.sqrt eps) + C_out / (L : ℝ) := by
        have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
        field_simp
    _ = C_loc * ((v / 2) * Real.sqrt (π / 2)) * Real.sqrt (Real.sqrt eps) + C_out / (L : ℝ) := by
        rw [first_threshold_L_mul_eta d.hv hL]

/-! ### Section 4: General Parseval Derivative Tail Bound -/

/-- **Parseval derivative tail bound**:
If `g : ℝ → ℂ` is continuous on `[-π, π]` with `g (-π) = g π`, has derivative `g'` on `(-π, π)`,
and `g' ∈ L^2((-π, π])`, then for every `N ≥ 1`:
`∑_{n=0}^∞ ‖c_{-(N + 1 + n)}(g)‖^2 ≤ N^{-2} * (2π)⁻¹ ∫_{-π}^π ‖g'(t)‖^2 dt`. -/
theorem parseval_derivative_tail_bound {g g' : ℝ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hcont : ContinuousOn g (Icc (-π) π))
    (hper : g (-π) = g π)
    (hderiv : ∀ t ∈ Ioo (-π) π, HasDerivAt g (g' t) t)
    (hL2 : MemLp g' 2 (volume.restrict (Ioc (-π) π))) :
    Summable (fun n : ℕ => ‖circFourierCoeff g (-((N + 1 + n : ℕ) : ℤ))‖ ^ 2) ∧
    (∑' n : ℕ, ‖circFourierCoeff g (-((N + 1 + n : ℕ) : ℤ))‖ ^ 2) ≤
      ((N : ℝ) ^ 2)⁻¹ * ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖g' t‖ ^ 2) := by
  have hpi : -π < π := by linarith [Real.pi_pos]
  have hpi_le : -π ≤ π := hpi.le
  have h2pi_pos : 0 < 2 * π := by positivity
  have hg'_int : IntervalIntegrable g' volume (-π) π := by
    have h1 : IntegrableOn g' (Ioc (-π) π) volume :=
      (hL2.integrable (by norm_num : (1 : ENNReal) ≤ 2))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr h1
  -- Step 1: Integration by parts for Fourier coefficients: `c_k(g) = (I * k)⁻¹ * c_k(g')` for `k ≠ 0`
  have hibp : ∀ k : ℤ, k ≠ 0 →
      ‖circFourierCoeff g k‖ ^ 2 = ((k : ℝ) ^ 2)⁻¹ * ‖circFourierCoeff g' k‖ ^ 2 := by
    intro k hk
    have hcoeff := AddCircle.fourierCoeffOn_of_hasDerivAt_Ioo hpi hk
      (by rwa [uIcc_of_le hpi_le]) (by simpa [min_eq_left hpi_le, max_eq_right hpi_le] using hderiv)
      hg'_int
    change circFourierCoeff g k =
      1 / (-2 * ↑π * I * ↑k) *
        (AddCircle.fourier (-k) ↑(-π) * (g π - g (-π)) - (↑π - ↑(-π)) * circFourierCoeff g' k) at hcoeff
    rw [hper, sub_self, mul_zero, zero_sub] at hcoeff
    have hlen : ((π : ℂ) - ((-π : ℝ) : ℂ)) = (2 * π : ℂ) := by push_cast; ring
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hsimp : 1 / (-2 * ↑π * I * ↑k) * -(((π : ℂ) - ((-π : ℝ) : ℂ)) * circFourierCoeff g' k) =
        (I * (k : ℂ))⁻¹ * circFourierCoeff g' k := by
      rw [hlen]
      field_simp
    have heq : circFourierCoeff g k = (I * (k : ℂ))⁻¹ * circFourierCoeff g' k :=
      hcoeff.trans hsimp
    rw [heq, norm_mul, mul_pow, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, inv_pow, sq_abs]
  -- Step 2: Parseval on `g'`
  have hparseval : HasSum (fun k : ℤ => ‖circFourierCoeff g' k‖ ^ 2)
      ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖g' t‖ ^ 2) := by
    have hp := AddCircle.hasSum_sq_fourierCoeffOn hpi hL2
    have hlen_r : (π - -π)⁻¹ = (2 * π)⁻¹ := by congr 1; ring
    rw [hlen_r, smul_eq_mul] at hp
    exact hp
  -- Step 3: Restrict `ℤ` sum of `‖c_k(g')‖^2` to the injective tail `n ↦ -(N + 1 + n)`
  let emb : ℕ → ℤ := fun n => -((N + 1 + n : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb := fun m n h => by dsimp only [emb] at h; omega
  have hsum_g'_tail : Summable (fun n : ℕ => ‖circFourierCoeff g' (emb n)‖ ^ 2) :=
    hparseval.summable.comp_injective hemb_inj
  have htsum_le_Z : ∑' n : ℕ, ‖circFourierCoeff g' (emb n)‖ ^ 2 ≤
      ∑' k : ℤ, ‖circFourierCoeff g' k‖ ^ 2 := by
    exact hsum_g'_tail.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ => sq_nonneg _)
      (fun _ => le_rfl) hparseval.summable
  have hpt : ∀ n : ℕ, ‖circFourierCoeff g (emb n)‖ ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ * ‖circFourierCoeff g' (emb n)‖ ^ 2 := by
    intro n
    have hk_ne : emb n ≠ 0 := by dsimp only [emb]; omega
    rw [hibp (emb n) hk_ne]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : (N : ℝ) ^ 2 ≤ ((emb n : ℤ) : ℝ) ^ 2 := by
      dsimp only [emb]; push_cast
      have h1 : (N : ℝ) ≤ (N : ℝ) + 1 + (n : ℝ) := by linarith
      nlinarith
    exact inv_anti₀ (sq_pos_of_pos hNpos) hle
  have hsum_g_tail : Summable (fun n : ℕ => ‖circFourierCoeff g (emb n)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt (hsum_g'_tail.mul_left _)
  refine ⟨hsum_g_tail, ?_⟩
  calc
    ∑' n : ℕ, ‖circFourierCoeff g (emb n)‖ ^ 2
      ≤ ∑' n : ℕ, ((N : ℝ) ^ 2)⁻¹ * ‖circFourierCoeff g' (emb n)‖ ^ 2 :=
        hsum_g_tail.tsum_le_tsum hpt (hsum_g'_tail.mul_left _)
    _ = ((N : ℝ) ^ 2)⁻¹ * ∑' n : ℕ, ‖circFourierCoeff g' (emb n)‖ ^ 2 := tsum_mul_left
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑' k : ℤ, ‖circFourierCoeff g' k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htsum_le_Z (by positivity)
    _ = ((N : ℝ) ^ 2)⁻¹ * ((2 * π)⁻¹ * ∫ t in (-π)..π, ‖g' t‖ ^ 2) := by
        rw [hparseval.tsum_eq]

/-! ### Section 5: Outer Cutoff Derivative `L^2` Bound (`O(ε^{-1} + L^2 log(π / (2ε)))`) -/

lemma integral_inv_eq_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t⁻¹ = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hcont : ContinuousOn Real.log (Icc a b) :=
    ContinuousOn.log continuousOn_id fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt Real.log t⁻¹ t := fun t ht =>
    Real.hasDerivAt_log (lt_trans ha ht.1).ne'
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ContinuousOn.inv₀ continuousOn_id fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint,
    Real.log_div hb.ne' ha.ne']

/-- **Outer cutoff derivative `L^2` bound (Page 12)**:
For `0 < eps` with `3 * eps ≤ π`, `χ : SmoothCutoff eps C_chi`, and `F, F' : ℝ → ℂ` satisfying
`‖F(t)‖ ≤ CF` on `2ε ≤ |t| ≤ 3ε` and `‖F'(t)‖ ≤ C_d (|t|⁻¹ + L / √|t|)` on `2ε ≤ |t| ≤ π`,
we have `g := χ * F` has derivative `g'` on `(-π, π)` with `g' ∈ L^2((-π, π])` and
`(2π)⁻¹ ∫_{-π}^π ‖g'(t)‖^2 dt ≤ C_tot * (eps⁻¹ + L^2 * log(π / (2 * eps)))`. -/
theorem cutoff_deriv_L2_bound {L : ℕ} {eps C_chi CF Cd : ℝ} (heps : 0 < eps)
    (h3eps : 3 * eps ≤ π) (_hCF : 0 ≤ CF) (_hCd : 0 ≤ Cd)
    (cut : SmoothCutoff eps C_chi) {F F' : ℝ → ℂ}
    (hF_meas : Measurable F) (hF'_meas : Measurable F')
    (hF_deriv : ∀ t ∈ Icc (-π) π, (3 / 2 : ℝ) * eps ≤ |t| → HasDerivAt F (F' t) t)
    (hF_trans : ∀ t ∈ Icc (-π) π, 2 * eps ≤ |t| → |t| ≤ 3 * eps → ‖F t‖ ≤ CF)
    (hF'_bound : ∀ t ∈ Icc (-π) π, 2 * eps ≤ |t| →
      ‖F' t‖ ≤ Cd * (|t|⁻¹ + (L : ℝ) / Real.sqrt |t|)) :
    let g : ℝ → ℂ := fun t => (cut.χ t : ℂ) * F t
    let g' : ℝ → ℂ := fun t =>
      if |t| < 2 * eps then 0 else (cut.χ' t : ℂ) * F t + (cut.χ t : ℂ) * F' t
    ContinuousOn g (Icc (-π) π) ∧
    (∀ t ∈ Ioo (-π) π, HasDerivAt g (g' t) t) ∧
    MemLp g' 2 (volume.restrict (Ioc (-π) π)) ∧
    (2 * π)⁻¹ * ∫ t in (-π)..π, ‖g' t‖ ^ 2 ≤
      ((2 * π)⁻¹ * (4 * C_chi ^ 2 * CF ^ 2 + 4 * Cd ^ 2)) * eps⁻¹ +
      ((2 * π)⁻¹ * (8 * Cd ^ 2)) * ((L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by
  intro g g'
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * π := by positivity
  -- Step 1: Derivative of `g` at every `t ∈ [-π, π]`
  have hderiv_all : ∀ t ∈ Icc (-π) π, HasDerivAt g (g' t) t := by
    intro t ht
    by_cases hlt : |t| < 2 * eps
    · have hev : g =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
        have hopen : IsOpen {y : ℝ | |y| < 2 * eps} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hlt] with y hy
        dsimp only [g]; rw [cut.zero_on_inner y hy.le]; simp
      dsimp only [g']
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
    · push Not at hlt
      dsimp only [g']
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt))]
      have hχd : HasDerivAt (fun y : ℝ => (cut.χ y : ℂ)) (cut.χ' t : ℂ) t :=
        (cut.hasDeriv t ht).ofReal_comp
      have hFd : HasDerivAt F (F' t) t := hF_deriv t ht (by linarith)
      exact hχd.mul hFd
  have hcont : ContinuousOn g (Icc (-π) π) := fun t ht =>
    (hderiv_all t ht).continuousAt.continuousWithinAt
  -- Step 2: Pointwise upper bound on `‖g' t‖^2` on `[-π, π]`
  have hg'_meas : Measurable g' := by
    unfold g'
    have hset : MeasurableSet {t : ℝ | |t| < 2 * eps} :=
      measurableSet_lt continuous_abs.measurable measurable_const
    refine Measurable.ite hset measurable_const ?_
    have := cut.measurable_χ; have := cut.measurable_χ'
    fun_prop
  have hpt_bound : ∀ t ∈ Icc (-π) π,
      ‖g' t‖ ^ 2 ≤
        (if 2 * eps ≤ |t| ∧ |t| ≤ 3 * eps then 2 * (C_chi / eps) ^ 2 * CF ^ 2 else 0) +
        (if 2 * eps ≤ |t| then 4 * Cd ^ 2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * |t|⁻¹) else 0) := by
    intro t ht
    dsimp only [g']
    by_cases hlt : |t| < 2 * eps
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), norm_zero, zero_pow two_ne_zero]
      split_ifs <;> positivity
    · push Not at hlt
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt)),
        ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      have hsq2 : ‖(cut.χ' t : ℂ) * F t + (cut.χ t : ℂ) * F' t‖ ^ 2 ≤
          2 * ‖(cut.χ' t : ℂ) * F t‖ ^ 2 + 2 * ‖(cut.χ t : ℂ) * F' t‖ ^ 2 := by
        have htri := norm_add_le ((cut.χ' t : ℂ) * F t) ((cut.χ t : ℂ) * F' t)
        nlinarith [sq_nonneg (‖(cut.χ' t : ℂ) * F t‖ - ‖(cut.χ t : ℂ) * F' t‖),
          norm_nonneg ((cut.χ' t : ℂ) * F t), norm_nonneg ((cut.χ t : ℂ) * F' t),
          norm_nonneg ((cut.χ' t : ℂ) * F t + (cut.χ t : ℂ) * F' t)]
      have hterm1 : 2 * ‖(cut.χ' t : ℂ) * F t‖ ^ 2 ≤
          if 2 * eps ≤ |t| ∧ |t| ≤ 3 * eps then 2 * (C_chi / eps) ^ 2 * CF ^ 2 else 0 := by
        by_cases h3 : |t| ≤ 3 * eps
        · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hlt, h3⟩ h)]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have h1 := cut.deriv_bound t ht
          have h2 := hF_trans t ht hlt h3
          have h1sq : |cut.χ' t| ^ 2 ≤ (C_chi / eps) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          have h2sq : ‖F t‖ ^ 2 ≤ CF ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          have hmul := mul_le_mul h1sq h2sq (sq_nonneg _) (sq_nonneg _)
          linarith
        · push Not at h3
          rw [ite_eq_right_iff.mpr (fun h => absurd h.2 (not_le.mpr h3)),
            cut.deriv_zero_outer t h3, Complex.ofReal_zero, zero_mul, norm_zero,
            zero_pow two_ne_zero, mul_zero]
      have hterm2 : 2 * ‖(cut.χ t : ℂ) * F' t‖ ^ 2 ≤
          4 * Cd ^ 2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * |t|⁻¹) := by
        have hchi := cut.range_bound t
        have h1 : ‖(cut.χ t : ℂ) * F' t‖ ≤ ‖F' t‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hchi.1]
          nlinarith [norm_nonneg (F' t)]
        have h2 := h1.trans (hF'_bound t ht hlt)
        have hsq : ‖(cut.χ t : ℂ) * F' t‖ ^ 2 ≤ Cd ^ 2 * (|t|⁻¹ + (L : ℝ) / Real.sqrt |t|) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          rwa [mul_pow] at this
        have hsum2 : (|t|⁻¹ + (L : ℝ) / Real.sqrt |t|) ^ 2 ≤
            2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * |t|⁻¹) := by
          have htpos : 0 < |t| := lt_of_lt_of_le (by positivity) hlt
          have h1' : (|t|⁻¹) ^ 2 = (t ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
          have h2' : ((L : ℝ) / Real.sqrt |t|) ^ 2 = (L : ℝ) ^ 2 * |t|⁻¹ := by
            rw [div_pow, Real.sq_sqrt htpos.le, div_eq_mul_inv]
          nlinarith [sq_nonneg (|t|⁻¹ - (L : ℝ) / Real.sqrt |t|)]
        have h3 : Cd ^ 2 * (|t|⁻¹ + (L : ℝ) / Real.sqrt |t|) ^ 2 ≤
            Cd ^ 2 * (2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * |t|⁻¹)) :=
          mul_le_mul_of_nonneg_left hsum2 (sq_nonneg Cd)
        linarith
      linarith
  -- Step 3: Uniform bound on `‖g' t‖` on `[-π, π]` gives `MemLp g' 2` and `IntervalIntegrable`
  let M_g' := Real.sqrt (2 * (C_chi / eps) ^ 2 * CF ^ 2 +
      4 * Cd ^ 2 * (((2 * eps) ^ 2)⁻¹ + (L : ℝ) ^ 2 * (2 * eps)⁻¹))
  have hg'_bdd : ∀ t ∈ Icc (-π) π, ‖g' t‖ ^ 2 ≤ M_g' ^ 2 := by
    intro t ht
    rw [Real.sq_sqrt (by have := cut.hC_chi; positivity)]
    have hpt := hpt_bound t ht
    have h1 : (if 2 * eps ≤ |t| ∧ |t| ≤ 3 * eps then 2 * (C_chi / eps) ^ 2 * CF ^ 2 else 0) ≤
        2 * (C_chi / eps) ^ 2 * CF ^ 2 := by
      split_ifs
      · exact le_rfl
      · positivity
    have h2 : (if 2 * eps ≤ |t| then 4 * Cd ^ 2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * |t|⁻¹) else 0) ≤
        4 * Cd ^ 2 * (((2 * eps) ^ 2)⁻¹ + (L : ℝ) ^ 2 * (2 * eps)⁻¹) := by
      split_ifs with hge
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsq : (2 * eps) ^ 2 ≤ t ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hge 2; rwa [sq_abs] at this
        have hi1 : (t ^ 2)⁻¹ ≤ ((2 * eps) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
        have hi2 : |t|⁻¹ ≤ (2 * eps)⁻¹ := inv_anti₀ (by positivity) hge
        have hi3 : (L : ℝ) ^ 2 * |t|⁻¹ ≤ (L : ℝ) ^ 2 * (2 * eps)⁻¹ :=
          mul_le_mul_of_nonneg_left hi2 (sq_nonneg _)
        linarith
      · positivity
    linarith
  have hL2 : MemLp g' 2 (volume.restrict (Ioc (-π) π)) := by
    refine MemLp.of_bound hg'_meas.aestronglyMeasurable M_g' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := hg'_bdd t (Ioc_subset_Icc_self ht)
    nlinarith [norm_nonneg (g' t), Real.sqrt_nonneg (2 * (C_chi / eps) ^ 2 * CF ^ 2 +
      4 * Cd ^ 2 * (((2 * eps) ^ 2)⁻¹ + (L : ℝ) ^ 2 * (2 * eps)⁻¹))]
  refine ⟨hcont, fun t ht => hderiv_all t (Ioo_subset_Icc_self ht), hL2, ?_⟩
  -- Step 4: Split `∫_{-π}^π ‖g' t‖^2 dt` into `[-π, -3ε]`, `[-3ε, -2ε]`, `[-2ε, 2ε]`, `[2ε, 3ε]`, `[3ε, π]`
  have hg'_int : ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
      IntervalIntegrable (fun t => ‖g' t‖ ^ 2) volume a b := by
    intro a b ha hab hb
    refine (intervalIntegrable_const (c := M_g' ^ 2)).mono_fun'
      (hg'_meas.norm.pow_const 2).aestronglyMeasurable ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg'_bdd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hinv_int_pos : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume u v := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le huv]
    exact ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (lt_of_lt_of_le hu ht.1).ne'
  have hrec_int_pos : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => t⁻¹) volume u v := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le huv]
    exact ContinuousOn.inv₀ continuousOn_id fun t ht => (lt_of_lt_of_le hu ht.1).ne'
  have hinv_int_neg : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-v) (-u) := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.2])
  have hrec_int_neg : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => (-t)⁻¹) volume (-v) (-u) := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact ContinuousOn.inv₀ continuousOn_id.neg fun t ht => by linarith [ht.2]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hg'_int (-π) (-(2 * eps)) le_rfl (by linarith) (by linarith))
    (hg'_int (-(2 * eps)) π (by linarith) (by linarith) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hg'_int (-(2 * eps)) (2 * eps) (by linarith) (by linarith) (by linarith))
    (hg'_int (2 * eps) π (by linarith) (by linarith) le_rfl)
  -- Middle `[-2ε, 2ε]` vanishes a.e.
  have hmid_zero : ∫ t in (-(2 * eps))..(2 * eps), ‖g' t‖ ^ 2 = 0 := by
    rw [← intervalIntegral.integral_zero (a := -(2 * eps)) (b := 2 * eps)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le (by linarith)]
    have hae : ∀ᵐ t ∂volume, t ≠ 2 * eps := by simp [ae_iff]
    filter_upwards [hae] with t hne ht
    have hlt : |t| < 2 * eps := abs_lt.mpr ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    dsimp only [g']
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), norm_zero, zero_pow two_ne_zero]
  -- Right `[2ε, π]`: split into `[2ε, 3ε]` and `[3ε, π]` for the cutoff term
  have hsplit_r := intervalIntegral.integral_add_adjacent_intervals
    (hg'_int (2 * eps) (3 * eps) (by linarith) (by linarith) h3eps)
    (hg'_int (3 * eps) π (by linarith) h3eps le_rfl)
  have hright_bound : ∫ t in (2 * eps)..π, ‖g' t‖ ^ 2 ≤
      2 * C_chi ^ 2 * CF ^ 2 * eps⁻¹ +
      4 * Cd ^ 2 * ((2 * eps)⁻¹ + (L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by
    have hr1 : ∫ t in (2 * eps)..(3 * eps), ‖g' t‖ ^ 2 ≤
        2 * C_chi ^ 2 * CF ^ 2 * eps⁻¹ +
        4 * Cd ^ 2 * ((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (2 * eps)..(3 * eps), t⁻¹) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith)
        (hg'_int (2 * eps) (3 * eps) (by linarith) (by linarith) h3eps)
        ((intervalIntegrable_const (c := 2 * (C_chi / eps) ^ 2 * CF ^ 2)).add
          (((hinv_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith)).add
            ((hrec_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith)).const_mul ((L : ℝ) ^ 2))).const_mul (4 * Cd ^ 2)))
        (fun t ht => by
          have habs : |t| = t := abs_of_nonneg (by linarith [ht.1])
          have h := hpt_bound t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [habs, ite_eq_left_iff.mpr (fun h' => absurd ⟨ht.1, ht.2⟩ h'),
            ite_eq_left_iff.mpr (fun h' => absurd ht.1 h')] at h
          exact h)
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := 2 * (C_chi / eps) ^ 2 * CF ^ 2))
            (((hinv_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith)).add
              ((hrec_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith)).const_mul ((L : ℝ) ^ 2))).const_mul (4 * Cd ^ 2)),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hinv_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith))
            ((hrec_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith)).const_mul ((L : ℝ) ^ 2)),
          intervalIntegral.integral_const_mul] at h1
      have hterm : (3 * eps - 2 * eps) * (2 * (C_chi / eps) ^ 2 * CF ^ 2) =
          2 * C_chi ^ 2 * CF ^ 2 * eps⁻¹ := by
        field_simp; ring
      linarith
    have hr2 : ∫ t in (3 * eps)..π, ‖g' t‖ ^ 2 ≤
        4 * Cd ^ 2 * ((∫ t in (3 * eps)..π, (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (3 * eps)..π, t⁻¹) := by
      have h1 : ∫ t in (3 * eps)..π, ‖g' t‖ ^ 2 ≤
          ∫ t in (3 * eps)..π, 4 * Cd ^ 2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * t⁻¹) := by
        refine intervalIntegral.integral_mono_ae_restrict h3eps
          (hg'_int (3 * eps) π (by linarith) h3eps le_rfl)
          (((hinv_int_pos (3 * eps) π (by positivity) h3eps).add
            ((hrec_int_pos (3 * eps) π (by positivity) h3eps).const_mul ((L : ℝ) ^ 2))).const_mul (4 * Cd ^ 2)) ?_
        have hae : ∀ᵐ t ∂volume, t ≠ 3 * eps := by simp [ae_iff]
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t hne ht
        have hgt3 : 3 * eps < t := lt_of_le_of_ne ht.1 hne.symm
        have habs : |t| = t := abs_of_nonneg (by linarith)
        have h := hpt_bound t ⟨by linarith, ht.2⟩
        rw [habs, ite_eq_right_iff.mpr (fun h' => absurd h'.2 (not_le.mpr hgt3)),
          ite_eq_left_iff.mpr (fun h' => absurd (by linarith : 2 * eps ≤ t) h'),
          zero_add] at h
        exact h
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hinv_int_pos (3 * eps) π (by positivity) h3eps)
          ((hrec_int_pos (3 * eps) π (by positivity) h3eps).const_mul ((L : ℝ) ^ 2)),
        intervalIntegral.integral_const_mul] at h1
      exact h1
    have hinv_add : (∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) + (∫ t in (3 * eps)..π, (t ^ 2)⁻¹) ≤
        (2 * eps)⁻¹ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hinv_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith))
        (hinv_int_pos (3 * eps) π (by positivity) h3eps)]
      exact integral_inv_sq_le (by positivity) (by linarith)
    have hrec_add : (∫ t in (2 * eps)..(3 * eps), t⁻¹) + (∫ t in (3 * eps)..π, t⁻¹) =
        Real.log (π / (2 * eps)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hrec_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith))
        (hrec_int_pos (3 * eps) π (by positivity) h3eps)]
      exact integral_inv_eq_log_div (by positivity) (by linarith)
    have hcomb : 4 * Cd ^ 2 * ((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (2 * eps)..(3 * eps), t⁻¹) +
        4 * Cd ^ 2 * ((∫ t in (3 * eps)..π, (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (3 * eps)..π, t⁻¹) ≤
        4 * Cd ^ 2 * ((2 * eps)⁻¹ + (L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by
      have heq : 4 * Cd ^ 2 * ((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
            (L : ℝ) ^ 2 * ∫ t in (2 * eps)..(3 * eps), t⁻¹) +
          4 * Cd ^ 2 * ((∫ t in (3 * eps)..π, (t ^ 2)⁻¹) +
            (L : ℝ) ^ 2 * ∫ t in (3 * eps)..π, t⁻¹) =
          4 * Cd ^ 2 * (((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
            (∫ t in (3 * eps)..π, (t ^ 2)⁻¹)) +
            (L : ℝ) ^ 2 * ((∫ t in (2 * eps)..(3 * eps), t⁻¹) +
              (∫ t in (3 * eps)..π, t⁻¹))) := by ring
      rw [heq, hrec_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- Left `[-π, -2ε]`: split into `[-π, -3ε]` and `[-3ε, -2ε]` and reflect to `[2ε, π]`
  have hsplit_l := intervalIntegral.integral_add_adjacent_intervals
    (hg'_int (-π) (-(3 * eps)) le_rfl (by linarith) (by linarith))
    (hg'_int (-(3 * eps)) (-(2 * eps)) (by linarith) (by linarith) (by linarith))
  have hinv_neg_eq : ∀ u v : ℝ, 0 < u → u ≤ v →
      ∫ t in (-v)..(-u), (t ^ 2)⁻¹ = ∫ t in u..v, (t ^ 2)⁻¹ := fun u v _ _ => by
    have h := intervalIntegral.integral_comp_neg (fun t : ℝ => (t ^ 2)⁻¹) (a := u) (b := v)
    simp only [neg_sq] at h
    exact h.symm
  have hrec_neg_eq : ∀ u v : ℝ, 0 < u → u ≤ v →
      ∫ t in (-v)..(-u), (-t)⁻¹ = ∫ t in u..v, t⁻¹ := fun u v _ _ => by
    simpa [neg_neg] using (intervalIntegral.integral_comp_neg (fun t : ℝ => (-t)⁻¹) (a := u) (b := v)).symm
  have hleft_bound : ∫ t in (-π)..(-(2 * eps)), ‖g' t‖ ^ 2 ≤
      2 * C_chi ^ 2 * CF ^ 2 * eps⁻¹ +
      4 * Cd ^ 2 * ((2 * eps)⁻¹ + (L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by
    have hl1 : ∫ t in (-(3 * eps))..(-(2 * eps)), ‖g' t‖ ^ 2 ≤
        2 * C_chi ^ 2 * CF ^ 2 * eps⁻¹ +
        4 * Cd ^ 2 * ((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (2 * eps)..(3 * eps), t⁻¹) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith)
        (hg'_int (-(3 * eps)) (-(2 * eps)) (by linarith) (by linarith) (by linarith))
        ((intervalIntegrable_const (c := 2 * (C_chi / eps) ^ 2 * CF ^ 2)).add
          (((hinv_int_neg (2 * eps) (3 * eps) (by positivity) (by linarith)).add
            ((hrec_int_neg (2 * eps) (3 * eps) (by positivity) (by linarith)).const_mul ((L : ℝ) ^ 2))).const_mul (4 * Cd ^ 2)))
        (fun t ht => by
          have habs : |t| = -t := abs_of_nonpos (by linarith [ht.2])
          have h := hpt_bound t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [habs, ite_eq_left_iff.mpr (fun h' => absurd ⟨by linarith [ht.2], by linarith [ht.1]⟩ h'),
            ite_eq_left_iff.mpr (fun h' => absurd (by linarith [ht.2] : 2 * eps ≤ -t) h')] at h
          exact h)
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := 2 * (C_chi / eps) ^ 2 * CF ^ 2))
            (((hinv_int_neg (2 * eps) (3 * eps) (by positivity) (by linarith)).add
              ((hrec_int_neg (2 * eps) (3 * eps) (by positivity) (by linarith)).const_mul ((L : ℝ) ^ 2))).const_mul (4 * Cd ^ 2)),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hinv_int_neg (2 * eps) (3 * eps) (by positivity) (by linarith))
            ((hrec_int_neg (2 * eps) (3 * eps) (by positivity) (by linarith)).const_mul ((L : ℝ) ^ 2)),
          intervalIntegral.integral_const_mul,
          hinv_neg_eq (2 * eps) (3 * eps) (by positivity) (by linarith),
          hrec_neg_eq (2 * eps) (3 * eps) (by positivity) (by linarith)] at h1
      have hterm : (-(2 * eps) - -(3 * eps)) * (2 * (C_chi / eps) ^ 2 * CF ^ 2) =
          2 * C_chi ^ 2 * CF ^ 2 * eps⁻¹ := by
        field_simp; ring
      linarith
    have hl2 : ∫ t in (-π)..(-(3 * eps)), ‖g' t‖ ^ 2 ≤
        4 * Cd ^ 2 * ((∫ t in (3 * eps)..π, (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (3 * eps)..π, t⁻¹) := by
      have h1 : ∫ t in (-π)..(-(3 * eps)), ‖g' t‖ ^ 2 ≤
          ∫ t in (-π)..(-(3 * eps)), 4 * Cd ^ 2 * ((t ^ 2)⁻¹ + (L : ℝ) ^ 2 * (-t)⁻¹) := by
        refine intervalIntegral.integral_mono_ae_restrict (by linarith)
          (hg'_int (-π) (-(3 * eps)) le_rfl (by linarith) (by linarith))
          (((hinv_int_neg (3 * eps) π (by positivity) h3eps).add
            ((hrec_int_neg (3 * eps) π (by positivity) h3eps).const_mul ((L : ℝ) ^ 2))).const_mul (4 * Cd ^ 2)) ?_
        have hae : ∀ᵐ t ∂volume, t ≠ -(3 * eps) := by simp [ae_iff]
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t hne ht
        have hlt3 : t < -(3 * eps) := lt_of_le_of_ne ht.2 hne
        have habs : |t| = -t := abs_of_nonpos (by linarith)
        have h := hpt_bound t ⟨ht.1, by linarith⟩
        rw [habs, ite_eq_right_iff.mpr (fun h' => absurd h'.2 (by linarith)),
          ite_eq_left_iff.mpr (fun h' => absurd (by linarith : 2 * eps ≤ -t) h'),
          zero_add] at h
        exact h
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hinv_int_neg (3 * eps) π (by positivity) h3eps)
          ((hrec_int_neg (3 * eps) π (by positivity) h3eps).const_mul ((L : ℝ) ^ 2)),
        intervalIntegral.integral_const_mul,
        hinv_neg_eq (3 * eps) π (by positivity) h3eps,
        hrec_neg_eq (3 * eps) π (by positivity) h3eps] at h1
      exact h1
    have hinv_add : (∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) + (∫ t in (3 * eps)..π, (t ^ 2)⁻¹) ≤
        (2 * eps)⁻¹ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hinv_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith))
        (hinv_int_pos (3 * eps) π (by positivity) h3eps)]
      exact integral_inv_sq_le (by positivity) (by linarith)
    have hrec_add : (∫ t in (2 * eps)..(3 * eps), t⁻¹) + (∫ t in (3 * eps)..π, t⁻¹) =
        Real.log (π / (2 * eps)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hrec_int_pos (2 * eps) (3 * eps) (by positivity) (by linarith))
        (hrec_int_pos (3 * eps) π (by positivity) h3eps)]
      exact integral_inv_eq_log_div (by positivity) (by linarith)
    have hcomb : 4 * Cd ^ 2 * ((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (2 * eps)..(3 * eps), t⁻¹) +
        4 * Cd ^ 2 * ((∫ t in (3 * eps)..π, (t ^ 2)⁻¹) +
          (L : ℝ) ^ 2 * ∫ t in (3 * eps)..π, t⁻¹) ≤
        4 * Cd ^ 2 * ((2 * eps)⁻¹ + (L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by
      have heq : 4 * Cd ^ 2 * ((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
            (L : ℝ) ^ 2 * ∫ t in (2 * eps)..(3 * eps), t⁻¹) +
          4 * Cd ^ 2 * ((∫ t in (3 * eps)..π, (t ^ 2)⁻¹) +
            (L : ℝ) ^ 2 * ∫ t in (3 * eps)..π, t⁻¹) =
          4 * Cd ^ 2 * (((∫ t in (2 * eps)..(3 * eps), (t ^ 2)⁻¹) +
            (∫ t in (3 * eps)..π, (t ^ 2)⁻¹)) +
            (L : ℝ) ^ 2 * ((∫ t in (2 * eps)..(3 * eps), t⁻¹) +
              (∫ t in (3 * eps)..π, t⁻¹))) := by ring
      rw [heq, hrec_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have htotal : ∫ t in (-π)..π, ‖g' t‖ ^ 2 ≤
      (4 * C_chi ^ 2 * CF ^ 2 + 4 * Cd ^ 2) * eps⁻¹ +
      (8 * Cd ^ 2) * ((L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by
    have h1 : 8 * Cd ^ 2 * (2 * eps)⁻¹ = 4 * Cd ^ 2 * eps⁻¹ := by field_simp; ring
    linarith
  calc
    (2 * π)⁻¹ * ∫ t in (-π)..π, ‖g' t‖ ^ 2
      ≤ (2 * π)⁻¹ * ((4 * C_chi ^ 2 * CF ^ 2 + 4 * Cd ^ 2) * eps⁻¹ +
          (8 * Cd ^ 2) * ((L : ℝ) ^ 2 * Real.log (π / (2 * eps)))) :=
        mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr h2pi_pos.le)
    _ = ((2 * π)⁻¹ * (4 * C_chi ^ 2 * CF ^ 2 + 4 * Cd ^ 2)) * eps⁻¹ +
        ((2 * π)⁻¹ * (8 * Cd ^ 2)) * ((L : ℝ) ^ 2 * Real.log (π / (2 * eps))) := by ring

/-! ### Section 6: `ℓ^2` Tail Perturbation Lemma and Theorem 10 (Page 12, Eq. (27)) -/

/-- `ℓ^2` squared-norm perturbation inequality for square-summable complex sequences:
`|∑' ‖u_n + v_n‖^2 - ∑' ‖u_n‖^2| ≤ √(∑' ‖v_n‖^2) * (2 √(∑' ‖u_n‖^2) + √(∑' ‖v_n‖^2))`. -/
lemma tsum_sq_add_sub_le {u v : ℕ → ℂ}
    (hu : Summable (fun n => ‖u n‖ ^ 2)) (hv : Summable (fun n => ‖v n‖ ^ 2)) :
    Summable (fun n => ‖u n + v n‖ ^ 2) ∧
    |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - (∑' n : ℕ, ‖u n‖ ^ 2)| ≤
      Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2) *
        (2 * Real.sqrt (∑' n : ℕ, ‖u n‖ ^ 2) + Real.sqrt (∑' n : ℕ, ‖v n‖ ^ 2)) := by
  have huv : Summable (fun n => ‖u n + v n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hu.mul_left 2).add (hv.mul_left 2))
    have htri := norm_add_le (u n) (v n)
    nlinarith [sq_nonneg (‖u n‖ - ‖v n‖), norm_nonneg (u n), norm_nonneg (v n), norm_nonneg (u n + v n)]
  refine ⟨huv, ?_⟩
  set Su := ∑' n : ℕ, ‖u n‖ ^ 2
  set Sv := ∑' n : ℕ, ‖v n‖ ^ 2
  have hSu_nn : 0 ≤ Su := tsum_nonneg fun _ => sq_nonneg _
  have hSv_nn : 0 ≤ Sv := tsum_nonneg fun _ => sq_nonneg _
  have hcs : ∀ s : ℝ, 0 < s →
      |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - Su| ≤ s * Su + (1 + s⁻¹) * Sv := by
    intro s hs
    have hdiff_sum : Summable (fun n => ‖u n + v n‖ ^ 2 - ‖u n‖ ^ 2) := huv.sub hu
    have hmaj : ∀ n : ℕ, |‖u n + v n‖ ^ 2 - ‖u n‖ ^ 2| ≤
        s * ‖u n‖ ^ 2 + (1 + s⁻¹) * ‖v n‖ ^ 2 := by
      intro n
      have h1 := abs_norm_add_sq_sub_norm_sq_le (u n) (v n)
      have ham : 2 * ‖u n‖ * ‖v n‖ ≤ s * ‖u n‖ ^ 2 + s⁻¹ * ‖v n‖ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt s * ‖u n‖ - (Real.sqrt s)⁻¹ * ‖v n‖) ^ 2 := sq_nonneg _
        have h1' : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne'
        have h2' : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
        have h3' : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, h2']
        have hexp : (Real.sqrt s * ‖u n‖ - (Real.sqrt s)⁻¹ * ‖v n‖) ^ 2 =
            (Real.sqrt s) ^ 2 * ‖u n‖ ^ 2 - 2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (‖u n‖ * ‖v n‖) +
              ((Real.sqrt s)⁻¹) ^ 2 * ‖v n‖ ^ 2 := by ring
        rw [hexp, h1', h2', h3'] at hsq
        linarith
      linarith
    have habs_sum : Summable (fun n => |‖u n + v n‖ ^ 2 - ‖u n‖ ^ 2|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hmaj ((hu.mul_left s).add (hv.mul_left (1 + s⁻¹)))
    rw [← huv.tsum_sub hu]
    calc
      |∑' n : ℕ, (‖u n + v n‖ ^ 2 - ‖u n‖ ^ 2)|
        ≤ ∑' n : ℕ, |‖u n + v n‖ ^ 2 - ‖u n‖ ^ 2| := by
          have habs_norm : Summable (fun n => ‖‖u n + v n‖ ^ 2 - ‖u n‖ ^ 2‖) := by
            simpa only [Real.norm_eq_abs] using habs_sum
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_norm
      _ ≤ ∑' n : ℕ, (s * ‖u n‖ ^ 2 + (1 + s⁻¹) * ‖v n‖ ^ 2) :=
          habs_sum.tsum_le_tsum hmaj ((hu.mul_left s).add (hv.mul_left (1 + s⁻¹)))
      _ = s * Su + (1 + s⁻¹) * Sv := by
          rw [(hu.mul_left s).tsum_add (hv.mul_left (1 + s⁻¹)), tsum_mul_left, tsum_mul_left]
  by_cases hv0 : Sv = 0
  · have hle_zero : |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - Su| ≤ 0 := by
      by_contra hgt; push Not at hgt
      set A := |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - Su|
      let s := A / (2 * (Su + 1))
      have hs : 0 < s := by dsimp only [s]; positivity
      have h := hcs s hs
      rw [hv0, mul_zero, add_zero] at h
      have hlt : s * Su < A := by
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    rw [hv0, Real.sqrt_zero, zero_mul]; exact hle_zero
  · by_cases hu0 : Su = 0
    · have hle_v : |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - Su| ≤ Sv := by
        by_contra hgt; push Not at hgt
        set gap := |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - Su| - Sv
        have hgap : 0 < gap := sub_pos.mpr hgt
        have hSv_pos : 0 < Sv := lt_of_le_of_ne hSv_nn (Ne.symm hv0)
        let s := 2 * Sv / gap
        have hs : 0 < s := by dsimp only [s]; positivity
        have h := hcs s hs
        rw [hu0, mul_zero, zero_add] at h
        have hcalc : (1 + s⁻¹) * Sv = Sv + gap / 2 := by
          dsimp only [s]; field_simp
        have hgap_eq : gap = |(∑' n : ℕ, ‖u n + v n‖ ^ 2) - 0| - Sv := by
          dsimp only [gap]; rw [hu0]
        linarith
      rw [hu0, Real.sqrt_zero, mul_zero, zero_add, Real.mul_self_sqrt hSv_nn]
      rwa [hu0] at hle_v
    · have hSv_pos : 0 < Sv := lt_of_le_of_ne hSv_nn (Ne.symm hv0)
      have hSu_pos : 0 < Su := lt_of_le_of_ne hSu_nn (Ne.symm hu0)
      set nu := Real.sqrt Su
      set nv := Real.sqrt Sv
      have hnu_pos : 0 < nu := Real.sqrt_pos.mpr hSu_pos
      have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hSv_pos
      have h := hcs (nv / nu) (div_pos hnv_pos hnu_pos)
      have hnu2 : nu ^ 2 = Su := Real.sq_sqrt hSu_nn
      have hnv2 : nv ^ 2 = Sv := Real.sq_sqrt hSv_nn
      have hrhs : (nv / nu) * Su + (1 + (nv / nu)⁻¹) * Sv = nv * (2 * nu + nv) := by
        rw [← hnu2, ← hnv2]; field_simp; ring
      linarith

/-- Upstream boundary + derivative data for Theorem 10 (Page 12):
extends `FirstThresholdData v` with the p. 3 Parseval representation of `P_L^{[N]}(a_L)` and
the p. 12 pointwise outer derivative bound `‖F_-'(t)‖ ≤ Cd (|t|⁻¹ + L / √|t|)` on `|t| ≥ 2ε_L`.
No Parseval tail bound, `L^2` peak bound, or cubic-horizon limit is assumed. -/
structure CubicHorizonData (v : ℝ) extends FirstThresholdData v where
  P_L_trunc : ℕ → ℕ → ℝ
  F_minus_deriv : ℕ → ℝ → ℝ → ℂ
  F_deriv_measurable : ∀ L eps, Measurable (F_minus_deriv L eps)
  /-- Periodicity at the circle endpoints `-π` and `π` (p. 3 regularity). -/
  F_periodic_ends : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    peak.F_minus L (peakEps v L) (-π) = peak.F_minus L (peakEps v L) π
  /-- `F_-` is in `L^2((-π, π])` (from `‖F_-‖ ≤ 1 + M_cl` outside and bounded near `0`). -/
  F_memLp : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    MemLp (peak.F_minus L (peakEps v L)) 2 (volume.restrict (Ioc (-π) π))
  /-- Causal Fourier series from `Φ_L(z) = ∑_{n ≥ 1} φ_n z^n` (p. 3): nonnegative modes vanish. -/
  causal_fourier : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    ∀ k : ℤ, 0 ≤ k → circFourierCoeff (peak.F_minus L (peakEps v L)) k = 0
  /-- Finite-horizon detection probability `P_L^{[N]}(a_L) = ∑_{n=1}^N |φ_n|^2` (Eq. (1) & p. 3). -/
  P_L_trunc_eq : ∀ L N : ℕ, 1 ≤ L → peakEps v L < π →
    P_L_trunc L N = ∑ n ∈ Finset.range N,
      ‖circFourierCoeff (peak.F_minus L (peakEps v L)) (-((n + 1 : ℕ) : ℤ))‖ ^ 2
  /-- Outer derivative existence on `(3/2) ε_L ≤ |t| ≤ π` and pointwise bound on `2 ε_L ≤ |t| ≤ π` (p. 12). -/
  Cd : ℝ
  hCd : 0 ≤ Cd
  F_hasDeriv_outer : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    ∀ t ∈ Icc (-π) π, (3 / 2 : ℝ) * peakEps v L ≤ |t| →
      HasDerivAt (peak.F_minus L (peakEps v L)) (F_minus_deriv L (peakEps v L) t) t
  F_deriv_bound : ∀ L : ℕ, 1 ≤ L → peakEps v L < π →
    ∀ t ∈ Icc (-π) π, 2 * peakEps v L ≤ |t| →
      ‖F_minus_deriv L (peakEps v L) t‖ ≤ Cd * (|t|⁻¹ + (L : ℝ) / Real.sqrt |t|)

/-- Exact Parseval tail identity: `P_L(a_L) - P_L^{[N]}(a_L) = ∑'_{n=0}^∞ ‖c_{-(N + 1 + n)}(F_-)‖^2`. -/
lemma prob_tail_eq_tsum {v : ℝ} (d : CubicHorizonData v) {L N : ℕ}
    (hL : 1 ≤ L) (heps_lt : peakEps v L < π) :
    Summable (fun n : ℕ => ‖circFourierCoeff (d.peak.F_minus L (peakEps v L)) (-((N + 1 + n : ℕ) : ℤ))‖ ^ 2) ∧
    d.P_L L - d.P_L_trunc L N =
      ∑' n : ℕ, ‖circFourierCoeff (d.peak.F_minus L (peakEps v L)) (-((N + 1 + n : ℕ) : ℤ))‖ ^ 2 := by
  have hpi : -π < π := by linarith [Real.pi_pos]
  set F := d.peak.F_minus L (peakEps v L)
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hpi (d.F_memLp L hL heps_lt)
  have hlen : (π - -π)⁻¹ = (2 * π)⁻¹ := by congr 1; ring
  rw [hlen, smul_eq_mul, ← d.P_L_eq L hL heps_lt] at hparseval
  -- Restrict `ℤ` sum to `ℕ` via `n ↦ -(n + 1 : ℤ)` since nonnegative modes vanish
  let emb : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb := fun m n h => by dsimp only [emb] at h; omega
  have hsupp : Function.support (fun k : ℤ => ‖circFourierCoeff F k‖ ^ 2) ⊆ Set.range emb := by
    intro k hk
    by_contra hnot
    have hge : 0 ≤ k := by
      by_contra hlt; push Not at hlt
      apply hnot; exact ⟨((-k) - 1).toNat, by dsimp only [emb]; omega⟩
    have h0 := d.causal_fourier L hL heps_lt k hge
    change circFourierCoeff F k = 0 at h0
    simp [Function.mem_support, h0] at hk
  have hnat_sum : HasSum (fun n : ℕ => ‖circFourierCoeff F (emb n)‖ ^ 2) (d.P_L L) := by
    have hsub := (hasSum_subtype_iff_of_support_subset hsupp).mpr hparseval
    exact (Equiv.ofInjective emb hemb_inj).hasSum_iff.mpr hsub
  have htail_sum : HasSum (fun n : ℕ => ‖circFourierCoeff F (emb (N + n))‖ ^ 2)
      (d.P_L L - ∑ n ∈ Finset.range N, ‖circFourierCoeff F (emb n)‖ ^ 2) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => ‖circFourierCoeff F (emb n)‖ ^ 2) N).mpr hnat_sum
    exact h.congr_fun fun n => by simp [add_comm]
  have hidx : ∀ n : ℕ, emb (N + n) = -((N + 1 + n : ℕ) : ℤ) := fun n => by
    dsimp only [emb]; omega
  simp_rw [hidx] at htail_sum
  rw [← d.P_L_trunc_eq L N hL heps_lt] at htail_sum
  exact ⟨htail_sum.summable, htail_sum.tsum_eq.symm⟩

/-- Elementary bound `log x ≤ 2 √x` for `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have hxsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
    conv_lhs => rw [hxsq]
    rw [Real.log_pow]
    push_cast; rfl
  linarith

/-- If `N(L) / L^3 → s > 0` or `N(L) / L^3 → atTop`, then `(L^3 * log L) / N(L)^2 → 0`. -/
lemma tendsto_cube_log_div_sq_of_pos_limit {N : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hN : Tendsto (fun L : ℕ => (N L : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 s)) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2) atTop (𝓝 0) := by
  have hzero : Tendsto (fun L : ℕ => (8 / s ^ 2) / (L : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hzero
  have hev_ge : ∀ᶠ L : ℕ in atTop, s / 2 ≤ (N L : ℝ) / (L : ℝ) ^ 3 :=
    hN.eventually (Ici_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 2, hev_ge] with L hL hNge
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hNge' : (s / 2) * (L : ℝ) ^ 3 ≤ (N L : ℝ) := (le_div_iff₀ (by positivity)).mp hNge
  have hNpos : 0 < (N L : ℝ) := lt_of_lt_of_le (by positivity) hNge'
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  rw [Real.norm_of_nonneg (by positivity)]
  have hlog_le : Real.log (L : ℝ) ≤ 2 * (L : ℝ) := by
    have h1 := log_le_two_sqrt hLpos
    have h2 : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
      nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg (L : ℝ)]
    linarith
  have hNsq : (s / 2) ^ 2 * (L : ℝ) ^ 6 ≤ (N L : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hNge' 2
    simpa [mul_pow, ← pow_mul] using this
  calc
    (L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2
      ≤ ((L : ℝ) ^ 3 * (2 * (L : ℝ))) / ((s / 2) ^ 2 * (L : ℝ) ^ 6) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (by positivity) hNsq
    _ = (8 / s ^ 2) / (L : ℝ) ^ 2 := by field_simp; ring

lemma tendsto_cube_log_div_sq_of_atTop {N : ℕ → ℕ}
    (hN : Tendsto (fun L : ℕ => (N L : ℝ) / (L : ℝ) ^ 3) atTop atTop) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2) atTop (𝓝 0) := by
  have hzero : Tendsto (fun L : ℕ => 2 / (L : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hzero
  have hev_ge : ∀ᶠ L : ℕ in atTop, (1 : ℝ) ≤ (N L : ℝ) / (L : ℝ) ^ 3 :=
    hN.eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hev_ge] with L hL hNge
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hNge' : (L : ℝ) ^ 3 ≤ (N L : ℝ) := by
    have := (le_div_iff₀ (by positivity)).mp hNge; linarith
  have hNpos : 0 < (N L : ℝ) := lt_of_lt_of_le (by positivity) hNge'
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  rw [Real.norm_of_nonneg (by positivity)]
  have hlog_le : Real.log (L : ℝ) ≤ 2 * (L : ℝ) := by
    have h1 := log_le_two_sqrt hLpos
    have h2 : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
      nlinarith [Real.sq_sqrt hLpos.le, Real.sqrt_nonneg (L : ℝ)]
    linarith
  have hNsq : (L : ℝ) ^ 6 ≤ (N L : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hNge' 2
    simpa [← pow_mul] using this
  calc
    (L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2
      ≤ ((L : ℝ) ^ 3 * (2 * (L : ℝ))) / (L : ℝ) ^ 6 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (by positivity) hNsq
    _ = 2 / (L : ℝ) ^ 2 := by field_simp

/-- **General finite-horizon tail asymptotic (Page 12)**:
Whenever `L^3 * log L / N(L)^2 → 0` (equivalently `N(L) / (L^{3/2} √(log L)) → ∞`) and `N(L) ≥ 1`
eventually,
`L [P_L(a_L) - P_L^{[N(L)]}(a_L)] - o · v · exp(-v - π^2 v^3 (N(L) / L^3) / 16) → 0`. -/
theorem tail_asymptotic_general {v : ℝ} (d : CubicHorizonData v) {N : ℕ → ℕ}
    (hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ N L)
    (hN_rate : Tendsto (fun L : ℕ => (L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto
      (fun L : ℕ =>
        (L : ℝ) * (d.P_L L - d.P_L_trunc L (N L)) -
          oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16))
      atTop (𝓝 0) := by
  obtain ⟨eps0, K, heps0, hK, hpeak⟩ := uniform_peak_L2_estimate d.peak
  let lam := Real.sqrt (π / 2)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_eq : d.peak.R / (Real.sqrt (2 * d.peak.A))⁻¹ = lam := by
    rw [d.hA, d.hR]; exact first_threshold_lam
  -- Eventually `L ≥ 2`, `1 ≤ N L`, `peakEps v L ≤ min eps0 (min (π/6) (1/(4*lam+1)))`
  have heps_zero : Tendsto (fun L : ℕ => peakEps v L) atTop (𝓝 0) := by
    unfold peakEps
    exact tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num))
  let eps_thr := min eps0 (min (π / 6) (min 1 (1 / (4 * lam + 1))))
  have heps_thr_pos : 0 < eps_thr := by
    dsimp only [eps_thr]
    refine lt_min heps0 (lt_min (by positivity) (lt_min one_pos (div_pos one_pos (by linarith))))
  have hev : ∀ᶠ L : ℕ in atTop, 2 ≤ L ∧ 1 ≤ N L ∧ peakEps v L ≤ eps_thr := by
    filter_upwards [eventually_ge_atTop 2, hN_pos,
      heps_zero.eventually (Iic_mem_nhds heps_thr_pos)] with L hL hNL heps
    exact ⟨hL, hNL, heps⟩
  -- Constants for the `R_2 = χ F_-` derivative bound and `R_1 = (1 - χ) F_- - ℬ` bound
  let C_chi : ℝ := 3 / 2
  let A_d1 : ℝ := (2 * π)⁻¹ * (4 * C_chi ^ 2 * d.peak.CF ^ 2 + 4 * d.Cd ^ 2)
  let A_d2 : ℝ := (2 * π)⁻¹ * (8 * d.Cd ^ 2)
  let C_d_tot : ℝ := A_d1 * (8 / (π * v ^ 2)) / Real.log 2 +
    A_d2 * (2 + max (Real.log (4 / v ^ 2)) 0 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAd1_nn : 0 ≤ A_d1 := by dsimp only [A_d1]; have := d.peak.hCF; have := d.hCd; positivity
  have hAd2_nn : 0 ≤ A_d2 := by dsimp only [A_d2]; have := d.hCd; positivity
  have hCd_tot_nn : 0 ≤ C_d_tot := by
    dsimp only [C_d_tot]; have := d.hv; positivity
  -- Define the dominating sequence `rem L → 0`
  let tailR_bound : ℕ → ℝ := fun L =>
    2 * K * peakEps v L * (L : ℝ) + 2 * C_d_tot * ((L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2)
  let err_bound : ℕ → ℝ := fun L =>
    Real.sqrt (tailR_bound L) * (2 * Real.sqrt v + Real.sqrt (tailR_bound L)) +
      (L : ℝ) * (4 * Real.sqrt (peakEps v L) * (peakEps v L * Real.sqrt (peakEps v L)))
  have htailR_zero : Tendsto tailR_bound atTop (𝓝 0) := by
    dsimp only [tailR_bound]
    have h1 : Tendsto (fun L : ℕ => 2 * K * peakEps v L * (L : ℝ)) atTop (𝓝 0) := by
      have hrew : ∀ L : ℕ, 1 ≤ L →
          2 * K * peakEps v L * (L : ℝ) = (2 * K * π * v ^ 2 / 8) / (L : ℝ) := by
        intro L hL
        have hLne : (L : ℝ) ≠ 0 := by positivity
        unfold peakEps; field_simp
      have ht : Tendsto (fun L : ℕ => (2 * K * π * v ^ 2 / 8) / (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL using (hrew L hL).symm
    have h2 : Tendsto (fun L : ℕ => 2 * C_d_tot * ((L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2))
        atTop (𝓝 0) := by
      simpa using hN_rate.const_mul (2 * C_d_tot)
    simpa using h1.add h2
  have herr_zero : Tendsto err_bound atTop (𝓝 0) := by
    dsimp only [err_bound]
    have hsq : Tendsto (fun L : ℕ => Real.sqrt (tailR_bound L)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto).comp htailR_zero
    have hterm1 : Tendsto (fun L : ℕ =>
        Real.sqrt (tailR_bound L) * (2 * Real.sqrt v + Real.sqrt (tailR_bound L))) atTop (𝓝 0) := by
      have := hsq.mul ((tendsto_const_nhds (x := 2 * Real.sqrt v)).add hsq)
      simpa using this
    have hterm2 : Tendsto (fun L : ℕ =>
        (L : ℝ) * (4 * Real.sqrt (peakEps v L) * (peakEps v L * Real.sqrt (peakEps v L)))) atTop (𝓝 0) := by
      have hrew : ∀ L : ℕ, 1 ≤ L →
          (L : ℝ) * (4 * Real.sqrt (peakEps v L) * (peakEps v L * Real.sqrt (peakEps v L))) =
            (4 * (π * v ^ 2 / 8) ^ 2) / (L : ℝ) ^ 3 := by
        intro L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
        have heps_nn : 0 ≤ peakEps v L := by unfold peakEps; positivity
        have hsq' : Real.sqrt (peakEps v L) * Real.sqrt (peakEps v L) = peakEps v L :=
          Real.mul_self_sqrt heps_nn
        calc
          (L : ℝ) * (4 * Real.sqrt (peakEps v L) * (peakEps v L * Real.sqrt (peakEps v L)))
            = 4 * (L : ℝ) * peakEps v L * (Real.sqrt (peakEps v L) * Real.sqrt (peakEps v L)) := by ring
          _ = 4 * (L : ℝ) * peakEps v L ^ 2 := by rw [hsq']; ring
          _ = (4 * (π * v ^ 2 / 8) ^ 2) / (L : ℝ) ^ 3 := by unfold peakEps; field_simp
      have ht : Tendsto (fun L : ℕ => (4 * (π * v ^ 2 / 8) ^ 2) / (L : ℝ) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL using (hrew L hL).symm
    simpa using hterm1.add hterm2
  refine squeeze_zero_norm' ?_ herr_zero
  filter_upwards [hev] with L ⟨hL2, hNL, heps_le⟩
  have hL : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set eps := peakEps v L
  set eta := Real.sqrt eps
  set delta := eps * eta
  set alpha := lam * delta
  set b := (L : ℝ) * Real.sqrt (2 * eps / π)
  have heps_pos : 0 < eps := by have := d.hv; dsimp only [eps, peakEps]; positivity
  have heta_pos : 0 < eta := Real.sqrt_pos.mpr heps_pos
  have hdelta_pos : 0 < delta := mul_pos heps_pos heta_pos
  have halpha_pos : 0 < alpha := mul_pos hlam_pos hdelta_pos
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have heps_le0 : eps ≤ eps0 := heps_le.trans (min_le_left _ _)
  have h3eps_le_pi : 3 * eps ≤ π := by
    have h1 : eps ≤ π / 6 := heps_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have heps_lt_pi : eps < π := by linarith
  have heps_le1 : eps ≤ 1 :=
    heps_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h2alpha_le1 : 2 * alpha ≤ 1 := by
    have h1 : eps ≤ 1 / (4 * lam + 1) :=
      heps_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : eps * (4 * lam + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * lam + 1)
      have hcalc : 1 / (4 * lam + 1) * (4 * lam + 1) = 1 := by field_simp
      linarith
    have heta_le1 : eta ≤ 1 := by
      have := Real.sqrt_le_sqrt heps_le1; simpa [eta] using this
    have hdel_le : delta ≤ eps := by dsimp only [delta]; nlinarith
    dsimp only [alpha]; nlinarith
  have hLM : (L : ℝ) * eta ≤ d.peak.M := by
    rw [first_threshold_L_mul_eta d.hv hL]; exact d.hM
  -- Construct our explicit smooth cutoff `χ`
  let cut := explicitCutoff heps_pos
  let F := d.peak.F_minus L eps
  let B := peakTemplate (oddInd L) eps alpha b
  let R1 : ℝ → ℂ := fun t => ((1 - cut.χ t : ℝ) : ℂ) * F t - B t
  let R2 : ℝ → ℂ := fun t => (cut.χ t : ℂ) * F t
  have hF_decomp : ∀ t : ℝ, F t = B t + (R1 t + R2 t) := by
    intro t; dsimp only [R1, R2]; push_cast; ring
  have hpi : -π < π := by linarith [Real.pi_pos]
  -- Check `MemLp 2` for `B`, `R2`, and `R1`
  have hB_memLp : MemLp B 2 (volume.restrict (Ioc (-π) π)) := by
    refine MemLp.of_bound (by unfold B peakTemplate; exact (by fun_prop : Measurable _).aestronglyMeasurable)
      ((2 * Real.sqrt 2 * π) * eps / alpha) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := norm_peakTemplate_le (L := L) heps_pos halpha_pos hb_nn (abs_le.mpr (Ioc_subset_Icc_self ht))
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) halpha_pos (by linarith [abs_nonneg t]))
  have hF_memLp : MemLp F 2 (volume.restrict (Ioc (-π) π)) := d.F_memLp L hL heps_lt_pi
  have hR2_memLp : MemLp R2 2 (volume.restrict (Ioc (-π) π)) := by
    refine hF_memLp.norm.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp cut.measurable_χ).mul
        (d.peak.F_measurable L eps)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      dsimp only [R2]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cut.range_bound t).1]
      nlinarith [(cut.range_bound t).2, norm_nonneg (F t)]
  have hR1_memLp : MemLp R1 2 (volume.restrict (Ioc (-π) π)) := by
    have heq : R1 = fun t => F t - R2 t - B t := by
      ext t; dsimp only [R1, R2]; push_cast; ring
    rw [heq]
    exact (hF_memLp.sub hR2_memLp).sub hB_memLp
  -- Linearity of `circFourierCoeff` on `F = B + (R1 + R2)`
  have hcoeff_add : ∀ k : ℤ,
      circFourierCoeff F k = circFourierCoeff B k + (circFourierCoeff R1 k + circFourierCoeff R2 k) := by
    intro k
    have h1 : IntegrableOn B (Ioc (-π) π) volume := hB_memLp.integrable (by norm_num)
    have h2 : IntegrableOn R1 (Ioc (-π) π) volume := hR1_memLp.integrable (by norm_num)
    have h3 : IntegrableOn R2 (Ioc (-π) π) volume := hR2_memLp.integrable (by norm_num)
    have hm : AEStronglyMeasurable
        (fun t : ℝ => AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)))
        (volume.restrict (Ioc (-π) π)) :=
      ((map_continuous (AddCircle.fourier (T := π - -π) (-k))).comp
        (AddCircle.continuous_mk' _)).aestronglyMeasurable
    have hnorm1 : ∀ t : ℝ, ‖AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π))‖ ≤ 1 := fun t => by
      rw [AddCircle.fourier_apply, Circle.norm_coe]
    have hI1 : IntervalIntegrable (fun t : ℝ => AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • B t)
        volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr
        (h1.bdd_mul (c := (1 : ℝ)) hm (Eventually.of_forall hnorm1))
    have hI2 : IntervalIntegrable (fun t : ℝ => AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • R1 t)
        volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr
        (h2.bdd_mul (c := (1 : ℝ)) hm (Eventually.of_forall hnorm1))
    have hI3 : IntervalIntegrable (fun t : ℝ => AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • R2 t)
        volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr
        (h3.bdd_mul (c := (1 : ℝ)) hm (Eventually.of_forall hnorm1))
    unfold circFourierCoeff
    rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral,
      AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral]
    have hfn : (fun t : ℝ => AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • F t) =
        (fun t : ℝ => AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • B t +
          (AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • R1 t +
            AddCircle.fourier (T := π - -π) (-k) (t : AddCircle (π - -π)) • R2 t)) := by
      ext t; rw [hF_decomp t, smul_add, smul_add]
    rw [hfn, intervalIntegral.integral_add hI1 (hI2.add hI3), intervalIntegral.integral_add hI2 hI3,
      smul_add, smul_add]
  -- Define tail sequences indexed by `n : ℕ` for `k = -(N L + 1 + n)`
  let emb : ℕ → ℤ := fun n => -((N L + 1 + n : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb := fun m n h => by dsimp only [emb] at h; omega
  let uB : ℕ → ℂ := fun n => circFourierCoeff B (emb n)
  let u1 : ℕ → ℂ := fun n => circFourierCoeff R1 (emb n)
  let u2 : ℕ → ℂ := fun n => circFourierCoeff R2 (emb n)
  let uR : ℕ → ℂ := fun n => u1 n + u2 n
  -- Bound 1: `∑' ‖u1 n‖^2 ≤ K * eps` via Parseval + `uniform_peak_L2_estimate`
  have hP1 : HasSum (fun k : ℤ => ‖circFourierCoeff R1 k‖ ^ 2)
      ((2 * π)⁻¹ * ∫ x in (-π)..π, ‖R1 x‖ ^ 2) := by
    have hp := AddCircle.hasSum_sq_fourierCoeffOn hpi hR1_memLp
    have hlen : (π - -π)⁻¹ = (2 * π)⁻¹ := by congr 1; ring
    rw [hlen, smul_eq_mul] at hp
    exact hp
  have hu1_sum : Summable (fun n => ‖u1 n‖ ^ 2) := hP1.summable.comp_injective hemb_inj
  have hu1_bound : ∑' n : ℕ, ‖u1 n‖ ^ 2 ≤ K * eps := by
    have h1 : ∑' n : ℕ, ‖u1 n‖ ^ 2 ≤ ∑' k : ℤ, ‖circFourierCoeff R1 k‖ ^ 2 :=
      hu1_sum.tsum_le_tsum_of_inj emb hemb_inj (fun _ _ => sq_nonneg _) (fun _ => le_rfl) hP1.summable
    rw [hP1.tsum_eq] at h1
    have hpk := hpeak L eps (3 / 2) cut heps_pos heps_le0 hLM
    dsimp only at hpk
    rw [d.hA, d.hR] at hpk
    have hlam' : (1 / 2 : ℝ) / (Real.sqrt (2 * π))⁻¹ * (eps * Real.sqrt eps) = alpha := by
      rw [first_threshold_lam]
    rw [hlam'] at hpk
    exact h1.trans hpk
  -- Bound 2: `∑' ‖u2 n‖^2 ≤ C_d_tot * (L^2 * log L / N(L)^2)` via `parseval_derivative_tail_bound` + `cutoff_deriv_L2_bound`
  have hcut_L2 := cutoff_deriv_L2_bound (L := L) (CF := d.peak.CF) (Cd := d.Cd)
    heps_pos h3eps_le_pi d.peak.hCF d.hCd cut (d.peak.F_measurable L eps)
    (d.F_deriv_measurable L eps)
    (d.F_hasDeriv_outer L hL heps_lt_pi)
    (fun t _ h1 h2 => d.peak.F_transition_bound L eps heps_pos hLM t (by linarith) h2)
    (d.F_deriv_bound L hL heps_lt_pi)
  have hR2_per : R2 (-π) = R2 π := by
    dsimp only [R2, F]
    have h1 : cut.χ (-π) = 1 := cut.one_on_outer (-π) (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith)
    have h2 : cut.χ π = 1 := cut.one_on_outer π (by rw [abs_of_pos Real.pi_pos]; linarith)
    rw [h1, h2, d.F_periodic_ends L hL heps_lt_pi]
  obtain ⟨hu2_sum, hu2_parseval⟩ := parseval_derivative_tail_bound hNL hcut_L2.1 hR2_per hcut_L2.2.1 hcut_L2.2.2.1
  have hu2_bound : ∑' n : ℕ, ‖u2 n‖ ^ 2 ≤ C_d_tot * ((L : ℝ) ^ 2 * Real.log (L : ℝ) / (N L : ℝ) ^ 2) := by
    have hL2_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    have hlogL_ge : Real.log 2 ≤ Real.log (L : ℝ) := Real.log_le_log (by norm_num) hL2_r
    have heps_inv : eps⁻¹ = (8 / (π * v ^ 2)) * (L : ℝ) ^ 2 := by
      dsimp only [eps, peakEps]; field_simp
    have hlog_eps : Real.log (π / (2 * eps)) ≤ (2 + max (Real.log (4 / v ^ 2)) 0 / Real.log 2) * Real.log (L : ℝ) := by
      have harg : π / (2 * eps) = (4 / v ^ 2) * (L : ℝ) ^ 2 := by
        dsimp only [eps, peakEps]; have := d.hv; field_simp; ring
      rw [harg, Real.log_mul (by have := d.hv; positivity) (by positivity), Real.log_pow]
      push_cast
      have h1 : Real.log (4 / v ^ 2) ≤ (max (Real.log (4 / v ^ 2)) 0 / Real.log 2) * Real.log (L : ℝ) := by
        calc
          Real.log (4 / v ^ 2) ≤ max (Real.log (4 / v ^ 2)) 0 := le_max_left _ _
          _ = (max (Real.log (4 / v ^ 2)) 0 / Real.log 2) * Real.log 2 := by field_simp
          _ ≤ (max (Real.log (4 / v ^ 2)) 0 / Real.log 2) * Real.log (L : ℝ) :=
              mul_le_mul_of_nonneg_left hlogL_ge (div_nonneg (le_max_right _ _) hlog2_pos.le)
      linarith
    have h1 : A_d1 * eps⁻¹ ≤ (A_d1 * (8 / (π * v ^ 2)) / Real.log 2) * ((L : ℝ) ^ 2 * Real.log (L : ℝ)) := by
      rw [heps_inv]
      have hcoeff : 0 ≤ A_d1 * (8 / (π * v ^ 2)) / Real.log 2 := by have := d.hv; positivity
      calc
        A_d1 * ((8 / (π * v ^ 2)) * (L : ℝ) ^ 2)
          = (A_d1 * (8 / (π * v ^ 2)) / Real.log 2) * ((L : ℝ) ^ 2 * Real.log 2) := by field_simp
        _ ≤ (A_d1 * (8 / (π * v ^ 2)) / Real.log 2) * ((L : ℝ) ^ 2 * Real.log (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogL_ge (sq_nonneg _)) hcoeff
    have h2 : A_d2 * ((L : ℝ) ^ 2 * Real.log (π / (2 * eps))) ≤
        (A_d2 * (2 + max (Real.log (4 / v ^ 2)) 0 / Real.log 2)) * ((L : ℝ) ^ 2 * Real.log (L : ℝ)) := by
      calc
        A_d2 * ((L : ℝ) ^ 2 * Real.log (π / (2 * eps)))
          ≤ A_d2 * ((L : ℝ) ^ 2 * ((2 + max (Real.log (4 / v ^ 2)) 0 / Real.log 2) * Real.log (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_eps (sq_nonneg _)) hAd2_nn
        _ = (A_d2 * (2 + max (Real.log (4 / v ^ 2)) 0 / Real.log 2)) * ((L : ℝ) ^ 2 * Real.log (L : ℝ)) := by ring
    have hderiv_le : (2 * π)⁻¹ * ∫ t in (-π)..π, ‖(if |t| < 2 * eps then (0 : ℂ)
        else (cut.χ' t : ℂ) * F t + (cut.χ t : ℂ) * d.F_minus_deriv L eps t)‖ ^ 2 ≤
        C_d_tot * ((L : ℝ) ^ 2 * Real.log (L : ℝ)) := by
      have h3 := hcut_L2.2.2.2
      dsimp only [A_d1, A_d2, C_d_tot, C_chi] at h1 h2 ⊢
      linarith
    calc
      ∑' n : ℕ, ‖u2 n‖ ^ 2
        ≤ ((N L : ℝ) ^ 2)⁻¹ * (C_d_tot * ((L : ℝ) ^ 2 * Real.log (L : ℝ))) :=
          hu2_parseval.trans (mul_le_mul_of_nonneg_left hderiv_le (by positivity))
      _ = C_d_tot * ((L : ℝ) ^ 2 * Real.log (L : ℝ) / (N L : ℝ) ^ 2) := by ring
  -- Combine `uR = u1 + u2`: `L * ∑' ‖uR n‖^2 ≤ tailR_bound L`
  have huR_sum : Summable (fun n => ‖uR n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hu1_sum.mul_left 2).add (hu2_sum.mul_left 2))
    have htri := norm_add_le (u1 n) (u2 n)
    nlinarith [sq_nonneg (‖u1 n‖ - ‖u2 n‖), norm_nonneg (u1 n), norm_nonneg (u2 n), norm_nonneg (u1 n + u2 n)]
  have huR_bound : (L : ℝ) * ∑' n : ℕ, ‖uR n‖ ^ 2 ≤ tailR_bound L := by
    have hts : ∑' n : ℕ, ‖uR n‖ ^ 2 ≤ 2 * (∑' n : ℕ, ‖u1 n‖ ^ 2) + 2 * (∑' n : ℕ, ‖u2 n‖ ^ 2) := by
      have h := huR_sum.tsum_le_tsum (fun n => by
        have htri := norm_add_le (u1 n) (u2 n)
        nlinarith [sq_nonneg (‖u1 n‖ - ‖u2 n‖), norm_nonneg (u1 n), norm_nonneg (u2 n), norm_nonneg (u1 n + u2 n)])
        ((hu1_sum.mul_left 2).add (hu2_sum.mul_left 2))
      rwa [(hu1_sum.mul_left 2).tsum_add (hu2_sum.mul_left 2), tsum_mul_left, tsum_mul_left] at h
    calc
      (L : ℝ) * ∑' n : ℕ, ‖uR n‖ ^ 2
        ≤ (L : ℝ) * (2 * (K * eps) + 2 * (C_d_tot * ((L : ℝ) ^ 2 * Real.log (L : ℝ) / (N L : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) hLpos.le
      _ = tailR_bound L := by dsimp only [tailR_bound]; ring
  -- Bound 3: Exact tail of `B` via `peakTemplate_tail_sq`
  have hB_tail := peakTemplate_tail_sq (L := L) (N := N L) (eps := eps) (alpha := alpha) (b := b) halpha_pos
  have huB_sum : Summable (fun n => ‖uB n‖ ^ 2) := hB_tail.summable
  have huB_eq : ∑' n : ℕ, ‖uB n‖ ^ 2 =
      (4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)) *
        Real.exp (-2 * (N L : ℝ) * alpha) := hB_tail.tsum_eq
  have huB_le : (L : ℝ) * ∑' n : ℕ, ‖uB n‖ ^ 2 ≤ v := by
    rw [huB_eq]
    have h1 : 2 * alpha ≤ Real.exp (2 * alpha) - 1 := by linarith [Real.add_one_le_exp (2 * alpha)]
    have ho : oddInd L ≤ 1 := (le_abs_self _).trans (norm_oddInd_le_one L)
    have hexp1 : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp2 : Real.exp (-2 * (N L : ℝ) * alpha) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (N L)])
    have hprod1 : oddInd L * Real.exp (-2 * b) ≤ 1 := by
      calc
        _ ≤ 1 * 1 := mul_le_mul ho hexp1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hfrac : 4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1) ≤
        2 * eta / lam := by
      calc
        4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)
          ≤ (4 * eps ^ 2) / (2 * alpha) :=
            div_le_div₀ (by positivity) (by nlinarith [sq_nonneg eps]) (by positivity) h1
        _ = 2 * eta / lam := by
            have hsq : eta ^ 2 = eps := Real.sq_sqrt heps_pos.le
            dsimp only [alpha, delta]
            have hlam_ne : lam ≠ 0 := hlam_pos.ne'
            have heta_ne : eta ≠ 0 := heta_pos.ne'
            have heps_ne : eps ≠ 0 := heps_pos.ne'
            field_simp; nlinarith [hsq]
    have hstep1 : (4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)) *
        Real.exp (-2 * (N L : ℝ) * alpha) ≤ (2 * eta / lam) * 1 :=
      mul_le_mul hfrac hexp2 (Real.exp_pos _).le (by positivity)
    calc
      (L : ℝ) * ((4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * alpha) - 1)) *
          Real.exp (-2 * (N L : ℝ) * alpha))
        ≤ (L : ℝ) * (2 * eta / lam) := mul_le_mul_of_nonneg_left (by linarith) hLpos.le
      _ = v := by
          dsimp only [eta, lam]
          rw [first_threshold_eta d.hv hL]
          have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
          have hsqne : Real.sqrt (π / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp
  -- Apply `tsum_sq_add_sub_le` to `uF = uB + uR`
  have hpert := (tsum_sq_add_sub_le huB_sum huR_sum).2
  have htail_F := (prob_tail_eq_tsum d (N := N L) hL heps_lt_pi).2
  have htail_F_eq : d.P_L L - d.P_L_trunc L (N L) = ∑' n : ℕ, ‖uB n + uR n‖ ^ 2 := by
    rw [htail_F]
    congr 1; ext n; exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hcoeff_add (emb n))
  -- Compare `L * ∑' ‖uB n‖^2` with `oddInd L * v * exp(-v - π^2 v^3 (N L / L^3) / 16)`
  have hB_main : |(L : ℝ) * (∑' n : ℕ, ‖uB n‖ ^ 2) -
      oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)| ≤
      (L : ℝ) * (4 * eta * delta) := by
    rw [huB_eq]
    have hpref_L := first_threshold_prefactor (L := L) d.hv hL
    dsimp only at hpref_L
    have hexp_L := first_threshold_exponent (L := L) (N := N L) d.hv hL
    dsimp only at hexp_L
    have htarget : oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) =
        (L : ℝ) * ((2 * oddInd L * eta * Real.exp (-2 * b) / lam) * Real.exp (-2 * (N L : ℝ) * alpha)) := by
      have hsub_exp : -v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16 =
          -v + (-2 * (N L : ℝ) * alpha) := by
        dsimp only [alpha, delta, eta, lam]
        rw [← first_threshold_lam] at *
        linarith
      rw [hsub_exp, Real.exp_add, ← mul_assoc, ← hpref_L, first_threshold_lam]
      dsimp only [eta, b, lam]; ring
    rw [htarget, ← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos hLpos,
      abs_of_pos (Real.exp_pos _)]
    have hpf := peakTemplate_prefactor_sub_le (L := L) (b := b) heps_pos hlam_pos
      (by dsimp only [alpha, delta] at h2alpha_le1; linarith)
    have h2a : 2 * alpha = 2 * lam * (eps * Real.sqrt eps) := by dsimp only [alpha, delta, eta]; ring
    rw [h2a]
    have ho : oddInd L ≤ 1 := (le_abs_self _).trans (norm_oddInd_le_one L)
    have hexp1 : Real.exp (-2 * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp2 : Real.exp (-2 * (N L : ℝ) * alpha) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (N L)])
    have hprod : oddInd L * Real.exp (-2 * b) ≤ 1 := by
      calc
        _ ≤ 1 * 1 := mul_le_mul ho hexp1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hpf' : |4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) / (Real.exp (2 * lam * (eps * Real.sqrt eps)) - 1) -
        2 * oddInd L * eta * Real.exp (-2 * b) / lam| ≤ 4 * eta * delta := by
      calc
        _ ≤ 4 * oddInd L * Real.exp (-2 * b) * eta * delta := hpf
        _ = 4 * (oddInd L * Real.exp (-2 * b)) * (eta * delta) := by ring
        _ ≤ 4 * 1 * (eta * delta) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * eta * delta := by ring
    calc
      (L : ℝ) * (|4 * oddInd L * eps ^ 2 * Real.exp (-2 * b) /
          (Real.exp (2 * lam * (eps * Real.sqrt eps)) - 1) -
          2 * oddInd L * eta * Real.exp (-2 * b) / lam| * Real.exp (-2 * (N L : ℝ) * alpha))
        ≤ (L : ℝ) * ((4 * eta * delta) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpf' hexp2 (Real.exp_pos _).le (by positivity)) hLpos.le
      _ = (L : ℝ) * (4 * eta * delta) := by ring
  -- Combine `hpert` (scaled by `L`) and `hB_main`
  rw [Real.norm_eq_abs, htail_F_eq]
  have htri : |(L : ℝ) * (∑' n : ℕ, ‖uB n + uR n‖ ^ 2) -
        oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)| ≤
      (L : ℝ) * |(∑' n : ℕ, ‖uB n + uR n‖ ^ 2) - (∑' n : ℕ, ‖uB n‖ ^ 2)| +
      |(L : ℝ) * (∑' n : ℕ, ‖uB n‖ ^ 2) -
        oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)| := by
    have h1 := abs_sub_le ((L : ℝ) * (∑' n : ℕ, ‖uB n + uR n‖ ^ 2))
      ((L : ℝ) * (∑' n : ℕ, ‖uB n‖ ^ 2))
      (oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16))
    rw [← mul_sub, abs_mul, abs_of_pos hLpos] at h1
    exact h1
  have hpert_scaled : (L : ℝ) * |(∑' n : ℕ, ‖uB n + uR n‖ ^ 2) - (∑' n : ℕ, ‖uB n‖ ^ 2)| ≤
      Real.sqrt (tailR_bound L) * (2 * Real.sqrt v + Real.sqrt (tailR_bound L)) := by
    have hscale : (L : ℝ) * (Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2) *
        (2 * Real.sqrt (∑' n : ℕ, ‖uB n‖ ^ 2) + Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2))) =
        Real.sqrt ((L : ℝ) * ∑' n : ℕ, ‖uR n‖ ^ 2) *
          (2 * Real.sqrt ((L : ℝ) * ∑' n : ℕ, ‖uB n‖ ^ 2) +
            Real.sqrt ((L : ℝ) * ∑' n : ℕ, ‖uR n‖ ^ 2)) := by
      rw [Real.sqrt_mul hLpos.le, Real.sqrt_mul hLpos.le]
      have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
      calc
        (L : ℝ) * (Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2) *
            (2 * Real.sqrt (∑' n : ℕ, ‖uB n‖ ^ 2) + Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2)))
          = (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) * (Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2) *
            (2 * Real.sqrt (∑' n : ℕ, ‖uB n‖ ^ 2) + Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2))) := by rw [hsq]
        _ = _ := by ring
    calc
      (L : ℝ) * |(∑' n : ℕ, ‖uB n + uR n‖ ^ 2) - (∑' n : ℕ, ‖uB n‖ ^ 2)|
        ≤ (L : ℝ) * (Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2) *
            (2 * Real.sqrt (∑' n : ℕ, ‖uB n‖ ^ 2) + Real.sqrt (∑' n : ℕ, ‖uR n‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hpert hLpos.le
      _ = Real.sqrt ((L : ℝ) * ∑' n : ℕ, ‖uR n‖ ^ 2) *
            (2 * Real.sqrt ((L : ℝ) * ∑' n : ℕ, ‖uB n‖ ^ 2) +
              Real.sqrt ((L : ℝ) * ∑' n : ℕ, ‖uR n‖ ^ 2)) := hscale
      _ ≤ Real.sqrt (tailR_bound L) * (2 * Real.sqrt v + Real.sqrt (tailR_bound L)) := by
          apply mul_le_mul (Real.sqrt_le_sqrt huR_bound)
            (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huB_le) two_pos.le)
              (Real.sqrt_le_sqrt huR_bound))
            (by positivity) (by positivity)
  dsimp only [err_bound]
  linarith

/-- **Theorem 10 (p. 12, Eq. (27), finite scaled horizon `s ∈ (0, ∞)`)**:
At `a_L = π - π v^2 / (8 L^2)` (`v > 0` fixed), if `N(L) / L^3 → s > 0`, then
`L [P_L^{[N(L)]}(a_L) - P_∞(a_L)] - o · v e^{-v} (1 - e^{-π^2 v^3 s / 16}) → 0`. -/
theorem theorem10_cubic_horizon_finite {v s : ℝ} (hs : 0 < s)
    (d : CubicHorizonData v) {N : ℕ → ℕ}
    (hN : Tendsto (fun L : ℕ => (N L : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 s)) :
    Tendsto
      (fun L : ℕ =>
        (L : ℝ) * (d.P_L_trunc L (N L) - d.P_inf_seq L) -
          oddInd L * v * Real.exp (-v) * (1 - Real.exp (-π ^ 2 * v ^ 3 * s / 16)))
      atTop (𝓝 0) := by
  have hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ N L := by
    have hev : ∀ᶠ L : ℕ in atTop, s / 2 ≤ (N L : ℝ) / (L : ℝ) ^ 3 :=
      hN.eventually (Ici_mem_nhds (by linarith))
    have hL_big : ∀ᶠ L : ℕ in atTop, (1 : ℝ) ≤ (s / 2) * (L : ℝ) ^ 3 := by
      have ht : Tendsto (fun L : ℕ => (s / 2) * (L : ℝ) ^ 3) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity)
      exact ht.eventually (eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop 1, hev, hL_big] with L hL h1 h2
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    have h3 : (1 : ℝ) ≤ (N L : ℝ) := h2.trans ((le_div_iff₀ hLpos).mp h1)
    exact_mod_cast h3
  have hprop9 := proposition9_scaling d.toFirstThresholdData
  have htail := tail_asymptotic_general d hN_pos (tendsto_cube_log_div_sq_of_pos_limit hs hN)
  -- `exp(-π^2 v^3 (N L / L^3) / 16) → exp(-π^2 v^3 s / 16)`
  have hexp_lim : Tendsto (fun L : ℕ =>
      oddInd L * v * Real.exp (-v) *
        (Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
          Real.exp (-π ^ 2 * v ^ 3 * s / 16))) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun L : ℕ =>
        Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
          Real.exp (-π ^ 2 * v ^ 3 * s / 16)) atTop (𝓝 0) := by
      have harg : Tendsto (fun L : ℕ => -π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)
          atTop (𝓝 (-π ^ 2 * v ^ 3 * s / 16)) :=
        ((hN.const_mul (-π ^ 2 * v ^ 3)).div_const 16)
      have hsub := (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const
        (Real.exp (-π ^ 2 * v ^ 3 * s / 16))
      rw [sub_self] at hsub
      exact hsub
    refine squeeze_zero_norm' (a := fun L => v * Real.exp (-v) *
        |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
          Real.exp (-π ^ 2 * v ^ 3 * s / 16)|) ?_ ?_
    · filter_upwards with L
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos d.hv, abs_of_pos (Real.exp_pos _)]
      have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
      have hnn : 0 ≤ v * Real.exp (-v) *
          |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
            Real.exp (-π ^ 2 * v ^ 3 * s / 16)| := by
        have := d.hv; positivity
      calc
        |oddInd L| * v * Real.exp (-v) *
            |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
              Real.exp (-π ^ 2 * v ^ 3 * s / 16)|
          = |oddInd L| * (v * Real.exp (-v) *
            |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
              Real.exp (-π ^ 2 * v ^ 3 * s / 16)|) := by ring
        _ ≤ 1 * (v * Real.exp (-v) *
            |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) -
              Real.exp (-π ^ 2 * v ^ 3 * s / 16)|) :=
            mul_le_mul_of_nonneg_right ho hnn
        _ = _ := one_mul _
    · simpa using (hdiff.abs).const_mul (v * Real.exp (-v))
  have hcomb := (hprop9.sub htail).sub hexp_lim
  simp only [sub_zero] at hcomb
  refine hcomb.congr fun L => ?_
  have hexp_eq : Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) =
      Real.exp (-v) * Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  ring

/-- **Theorem 10 (p. 12, Eq. (27), infinite scaled horizon `s = ∞`)**:
At `a_L = π - π v^2 / (8 L^2)` (`v > 0` fixed), if `N(L) / L^3 → ∞`, then
`L [P_L^{[N(L)]}(a_L) - P_∞(a_L)] - o · v e^{-v} → 0`. -/
theorem theorem10_cubic_horizon_infty {v : ℝ}
    (d : CubicHorizonData v) {N : ℕ → ℕ}
    (hN : Tendsto (fun L : ℕ => (N L : ℝ) / (L : ℝ) ^ 3) atTop atTop) :
    Tendsto
      (fun L : ℕ =>
        (L : ℝ) * (d.P_L_trunc L (N L) - d.P_inf_seq L) - oddInd L * v * Real.exp (-v))
      atTop (𝓝 0) := by
  have hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ N L := by
    filter_upwards [eventually_ge_atTop 1, hN.eventually (eventually_ge_atTop 1)] with L hL h1
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    have h2 : (L : ℝ) ^ 3 ≤ (N L : ℝ) := by have := (le_div_iff₀ hLpos).mp h1; linarith
    have h3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith [sq_nonneg (L : ℝ)]
    have h4 : (1 : ℝ) ≤ (N L : ℝ) := h3.trans h2
    exact_mod_cast h4
  have hprop9 := proposition9_scaling d.toFirstThresholdData
  have htail := tail_asymptotic_general d hN_pos (tendsto_cube_log_div_sq_of_atTop hN)
  have hexp_zero : Tendsto (fun L : ℕ =>
      oddInd L * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun L : ℕ => -v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)
        atTop atBot := by
      have hpos : 0 < π ^ 2 * v ^ 3 / 16 := by have := d.hv; positivity
      have h1 : Tendsto (fun L : ℕ => (π ^ 2 * v ^ 3 / 16) * ((N L : ℝ) / (L : ℝ) ^ 3))
          atTop atTop := hN.const_mul_atTop hpos
      have h2 : Tendsto (fun L : ℕ => -((π ^ 2 * v ^ 3 / 16) * ((N L : ℝ) / (L : ℝ) ^ 3)))
          atTop atBot := tendsto_neg_atTop_atBot.comp h1
      have h3 : Tendsto (fun L : ℕ => -v + -((π ^ 2 * v ^ 3 / 16) * ((N L : ℝ) / (L : ℝ) ^ 3)))
          atTop atBot := tendsto_atBot_add_const_left atTop (-v) h2
      refine h3.congr fun L => by ring
    have hexp : Tendsto (fun L : ℕ =>
        Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    refine squeeze_zero_norm' (a := fun L =>
        v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)) ?_ ?_
    · filter_upwards with L
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos d.hv, abs_of_pos (Real.exp_pos _)]
      have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
      have hnn : 0 ≤ v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) := by
        have := d.hv; positivity
      calc
        |oddInd L| * v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)
          = |oddInd L| * (v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)) := by ring
        _ ≤ 1 * (v * Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)) :=
            mul_le_mul_of_nonneg_right ho hnn
        _ = _ := one_mul _
    · simpa using hexp.const_mul v
  have hcomb := (hprop9.sub htail).sub hexp_zero
  simp only [sub_zero] at hcomb
  refine hcomb.congr fun L => by ring

/-- **Theorem 10 remark (`s = 0` case, p. 12)**:
If `N(L) / L^3 → 0` while `L^3 log L / N(L)^2 → 0` (i.e. `N / (L^{3/2} √(log L)) → ∞`),
then `L [P_L^{[N(L)]}(a_L) - P_∞(a_L)] → 0`. -/
theorem theorem10_cubic_horizon_zero {v : ℝ}
    (d : CubicHorizonData v) {N : ℕ → ℕ}
    (hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ N L)
    (hN_rate : Tendsto (fun L : ℕ => (L : ℝ) ^ 3 * Real.log (L : ℝ) / (N L : ℝ) ^ 2) atTop (𝓝 0))
    (hN_zero : Tendsto (fun L : ℕ => (N L : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => (L : ℝ) * (d.P_L_trunc L (N L) - d.P_inf_seq L)) atTop (𝓝 0) := by
  have hprop9 := proposition9_scaling d.toFirstThresholdData
  have htail := tail_asymptotic_general d hN_pos hN_rate
  have hexp_lim : Tendsto (fun L : ℕ =>
      oddInd L * v * Real.exp (-v) *
        (Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun L : ℕ =>
        Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1) atTop (𝓝 0) := by
      have harg : Tendsto (fun L : ℕ => -π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℕ => (-π ^ 2 * v ^ 3) * ((N L : ℝ) / (L : ℝ) ^ 3) / 16)
            atTop (𝓝 ((-π ^ 2 * v ^ 3) * 0 / 16)) :=
          (hN_zero.const_mul (-π ^ 2 * v ^ 3)).div_const 16
        simpa using h1.congr fun L => by ring
      simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const 1
    refine squeeze_zero_norm' (a := fun L => v * Real.exp (-v) *
        |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1|) ?_ ?_
    · filter_upwards with L
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos d.hv, abs_of_pos (Real.exp_pos _)]
      have ho : |oddInd L| ≤ 1 := norm_oddInd_le_one L
      have hnn : 0 ≤ v * Real.exp (-v) *
          |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1| := by
        have := d.hv; positivity
      calc
        |oddInd L| * v * Real.exp (-v) *
            |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1|
          = |oddInd L| * (v * Real.exp (-v) *
            |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1|) := by ring
        _ ≤ 1 * (v * Real.exp (-v) *
            |Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) - 1|) :=
            mul_le_mul_of_nonneg_right ho hnn
        _ = _ := one_mul _
    · simpa using (hdiff.abs).const_mul (v * Real.exp (-v))
  have hcomb := (hprop9.sub htail).sub hexp_lim
  simp only [sub_zero] at hcomb
  refine hcomb.congr fun L => ?_
  have hexp_eq : Real.exp (-v - π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) =
      Real.exp (-v) * Real.exp (-π ^ 2 * v ^ 3 * ((N L : ℝ) / (L : ℝ) ^ 3) / 16) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  ring

end QD.LargeL

