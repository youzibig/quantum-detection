module

public import QuantumDetectionLean.LargeL.Interface
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology Real ComplexConjugate

namespace QD.LargeL

set_option maxHeartbeats 1000000

/-!
# Theorem 7 (Page 10): The Large-Distance Limit `P_∞(a)`

This file formalizes Theorem 7 of the paper (p. 10, Eqs. (22')–(23)):
1. Bounds `0 ≤ diagSum / |D_a|^2 ≤ 1`, `‖O_L / D_a‖ ≤ 1`, and `0 ≤ P_∞(a) ≤ 1`.
2. **Edge control**: explicit closed-channel `arcosh` decay, the exact antiderivative bound
   `∫_0^{r_0} e^{-κ √r} dr ≤ 2 / κ^2`, `‖E_L / D_a‖_1 = O_a(L^{-2})`, and dropping `E_L / D_a`
   from `P_L(a)` at cost `O_a(L^{-2})`.
3. **Unfolding and dephasing**: unfolding the off-diagonal cross terms into the finite sum
   `∑_{1 ≤ q < a/π} C_q(L)`, AM-GM uniform bound `0 ≤ F_q(t) ≤ 1/4`, strict monotonicity of
   `ψ_q(t) = arccos((t - b)/a) - arccos((t + b)/a)` on `(0, a - b)` (and `-ψ_q'` on `(-(a-b), 0)`),
   change of variables `u = ψ_q(t)` to an `L^1` cosine integral, and Riemann–Lebesgue lemma
   yielding `C_q(L) → 0`.
4. **Theorem 7** (`theorem7_large_distance_limit`) and the `O_a(L^{-2})` rate for `0 < a ≤ π`
   (`theorem7_below_threshold_rate`).
-/

/-! ### Section 1: In-band positivity, `‖O_L / D_a‖ ≤ 1`, and `0 ≤ P_∞(a) ≤ 1` -/

lemma dBand_pos {a x : ℝ} (h : |x| < a) : 0 < dBand a x := by
  unfold dBand
  apply Real.sqrt_pos.mpr
  have h1 : x ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg x) h)])
  linarith

lemma openReSum_nonneg (a ω : ℝ) : 0 ≤ openReSum a ω := by
  unfold openReSum
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · exact le_rfl

lemma diagSum_nonneg (a ω : ℝ) : 0 ≤ diagSum a ω := by
  unfold diagSum
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · positivity
  · exact le_rfl

lemma finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith

lemma diagSum_le_sq_openReSum (a ω : ℝ) : diagSum a ω ≤ (openReSum a ω) ^ 2 := by
  unfold diagSum openReSum
  have hterm : ∀ m ∈ channelFinset a,
      (if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ ^ 2 else (0 : ℝ)) =
      (if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ else 0) ^ 2 := by
    intro m _; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm]
  apply finset_sum_sq_le_sq_sum
  intro m _
  split_ifs
  · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · exact le_rfl

lemma norm_D_a_ge_half_add_openReSum {a : ℝ} (data : ResolventBoundaryData a)
    {ω : ℝ} (hω : ω ∈ Icc (-π) π) :
    1 / 2 + openReSum a ω ≤ ‖data.D_a ω‖ := by
  calc
    1 / 2 + openReSum a ω ≤ (data.D_a ω).re := data.D_a_re_ge ω hω
    _ ≤ |(data.D_a ω).re| := le_abs_self _
    _ ≤ ‖data.D_a ω‖ := Complex.abs_re_le_norm _

lemma norm_D_a_pos {a : ℝ} (data : ResolventBoundaryData a)
    {ω : ℝ} (hω : ω ∈ Icc (-π) π) : 0 < ‖data.D_a ω‖ := by
  have h1 := norm_D_a_ge_half_add_openReSum data hω
  have h2 := openReSum_nonneg a ω
  linarith

lemma diagSum_div_norm_sq_nonneg {a : ℝ} (data : ResolventBoundaryData a) (ω : ℝ) :
    0 ≤ diagSum a ω / ‖data.D_a ω‖ ^ 2 :=
  div_nonneg (diagSum_nonneg a ω) (sq_nonneg _)

lemma diagSum_div_norm_sq_le_one {a : ℝ} (data : ResolventBoundaryData a)
    {ω : ℝ} (hω : ω ∈ Icc (-π) π) :
    diagSum a ω / ‖data.D_a ω‖ ^ 2 ≤ 1 := by
  have hD : 0 < ‖data.D_a ω‖ := norm_D_a_pos data hω
  rw [div_le_one (sq_pos_of_pos hD)]
  have h1 : diagSum a ω ≤ (openReSum a ω) ^ 2 := diagSum_le_sq_openReSum a ω
  have h2 : openReSum a ω ≤ ‖data.D_a ω‖ := by
    have := norm_D_a_ge_half_add_openReSum data hω
    linarith
  have h3 : 0 ≤ openReSum a ω := openReSum_nonneg a ω
  nlinarith

lemma norm_O_L_le_openReSum (a : ℝ) (L : ℕ) (ω : ℝ) :
    ‖O_L a L ω‖ ≤ openReSum a ω := by
  unfold O_L openReSum
  calc
    ‖∑ m ∈ channelFinset a,
        if |xCoord ω m| < a then
          Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ)) / (dBand a (xCoord ω m) : ℂ)
        else 0‖
      ≤ ∑ m ∈ channelFinset a,
        ‖if |xCoord ω m| < a then
          Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ)) / (dBand a (xCoord ω m) : ℂ)
        else 0‖ := norm_sum_le _ _
    _ = ∑ m ∈ channelFinset a,
        if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with h
      · rw [norm_div]
        have hexp : ‖Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ))‖ = 1 := by
          have : I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ) = (((L : ℝ) * kBand a (xCoord ω m) : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ dBand a (xCoord ω m) from Real.sqrt_nonneg _), one_div]
      · simp

lemma norm_O_L_div_D_a_le_one {a : ℝ} (data : ResolventBoundaryData a) (L : ℕ)
    {ω : ℝ} (hω : ω ∈ Icc (-π) π) :
    ‖O_L a L ω / data.D_a ω‖ ≤ 1 := by
  rw [norm_div]
  have hD : 0 < ‖data.D_a ω‖ := norm_D_a_pos data hω
  rw [div_le_one hD]
  have h1 := norm_O_L_le_openReSum a L ω
  have h2 := norm_D_a_ge_half_add_openReSum data hω
  linarith

lemma measurable_dBand (a : ℝ) : Measurable (dBand a) := by
  unfold dBand; fun_prop

lemma measurable_kBand (a : ℝ) : Measurable (kBand a) := by
  unfold kBand; fun_prop

lemma measurable_O_L (a : ℝ) (L : ℕ) : Measurable (O_L a L) := by
  unfold O_L
  refine Finset.measurable_sum _ fun m _ => ?_
  have hset : MeasurableSet {ω : ℝ | |xCoord ω m| < a} :=
    measurableSet_lt (by unfold xCoord; fun_prop) measurable_const
  refine Measurable.ite hset ?_ measurable_const
  unfold xCoord kBand dBand
  fun_prop

lemma measurable_diagSum (a : ℝ) : Measurable (diagSum a) := by
  unfold diagSum
  refine Finset.measurable_sum _ fun m _ => ?_
  have hset : MeasurableSet {ω : ℝ | |xCoord ω m| < a} :=
    measurableSet_lt (by unfold xCoord; fun_prop) measurable_const
  refine Measurable.ite hset ?_ measurable_const
  unfold xCoord dBand
  fun_prop

lemma intervalIntegrable_diagSum_div {a : ℝ} (data : ResolventBoundaryData a) :
    IntervalIntegrable (fun ω => diagSum a ω / ‖data.D_a ω‖ ^ 2) volume (-π) π := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact ((measurable_diagSum a).div (data.D_a_measurable.norm.pow_const 2)).aestronglyMeasurable
  · rw [uIoc_of_le hpi]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
    rw [Real.norm_of_nonneg (diagSum_div_norm_sq_nonneg data ω)]
    exact diagSum_div_norm_sq_le_one data (Ioc_subset_Icc_self hω)

lemma P_inf_mem_Icc {a : ℝ} (data : ResolventBoundaryData a) :
    P_inf a data.D_a ∈ Icc 0 1 := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2pi : 0 < 2 * π := by positivity
  unfold P_inf
  constructor
  · apply mul_nonneg (inv_nonneg.mpr h2pi.le)
    exact intervalIntegral.integral_nonneg hpi fun ω _ => diagSum_div_norm_sq_nonneg data ω
  · have hint : ∫ ω in (-π)..π, diagSum a ω / ‖data.D_a ω‖ ^ 2 ≤ ∫ _ in (-π)..π, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hpi (intervalIntegrable_diagSum_div data)
        intervalIntegrable_const fun ω hω => diagSum_div_norm_sq_le_one data hω
    have hconst : ∫ _ in (-π)..π, (1 : ℝ) = 2 * π := by
      simp [intervalIntegral.integral_const]; ring
    rw [hconst] at hint
    calc
      (2 * π)⁻¹ * ∫ ω in (-π)..π, diagSum a ω / ‖data.D_a ω‖ ^ 2
        ≤ (2 * π)⁻¹ * (2 * π) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi.le)
      _ = 1 := inv_mul_cancel₀ h2pi.ne'

/-! ### Section 2: Edge control (`‖E_L / D_a‖_1 = O_a(L^{-2})` and dropping error `O_a(L^{-2})`) -/

/-- Elementary lower bound `u / (1 + u) ≤ log (1 + u)` for `u ≥ 0`. -/
lemma div_one_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have hpos : 0 < (1 + u)⁻¹ := inv_pos.mpr (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv] at h1
  have h2 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
    have hne : (1 + u : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Near-edge lower bound `arcosh (1 + r / a) ≥ c * √r` for `0 ≤ r ≤ r0`. -/
lemma arcosh_one_add_ge_sqrt {a r0 r : ℝ} (ha : 0 < a) (_hr0 : 0 ≤ r0)
    (hr : 0 ≤ r) (hrr0 : r ≤ r0) :
    (Real.sqrt (2 / a) / (1 + Real.sqrt (2 * r0 / a))) * Real.sqrt r ≤
      Real.log ((a + r) / a + Real.sqrt (((a + r) / a) ^ 2 - 1)) := by
  set u := Real.sqrt (2 * r / a) with hu_def
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_le : u ≤ Real.sqrt (2 * r0 / a) := Real.sqrt_le_sqrt (by gcongr)
  have hy_ge : 1 + u ≤ (a + r) / a + Real.sqrt (((a + r) / a) ^ 2 - 1) := by
    have h1 : (a + r) / a = 1 + r / a := by field_simp
    have h2 : 2 * r / a ≤ ((a + r) / a) ^ 2 - 1 := by
      rw [h1]
      have hexp : (1 + r / a) ^ 2 - 1 = 2 * r / a + (r / a) ^ 2 := by ring
      rw [hexp]
      linarith [sq_nonneg (r / a)]
    have h3 : u ≤ Real.sqrt (((a + r) / a) ^ 2 - 1) := Real.sqrt_le_sqrt h2
    have h4 : 0 ≤ r / a := div_nonneg hr ha.le
    linarith
  have hlog : Real.log (1 + u) ≤ Real.log ((a + r) / a + Real.sqrt (((a + r) / a) ^ 2 - 1)) :=
    Real.log_le_log (by linarith) hy_ge
  have hdiv : u / (1 + u) ≤ Real.log (1 + u) := div_one_add_le_log_one_add hu_nonneg
  have hmono : u / (1 + Real.sqrt (2 * r0 / a)) ≤ u / (1 + u) := by
    apply div_le_div_of_nonneg_left hu_nonneg (by linarith) (by linarith)
  have hsplit : u = Real.sqrt (2 / a) * Real.sqrt r := by
    rw [hu_def, show 2 * r / a = (2 / a) * r by ring, Real.sqrt_mul (by positivity)]
  calc
    (Real.sqrt (2 / a) / (1 + Real.sqrt (2 * r0 / a))) * Real.sqrt r
      = u / (1 + Real.sqrt (2 * r0 / a)) := by rw [hsplit]; ring
    _ ≤ u / (1 + u) := hmono
    _ ≤ Real.log (1 + u) := hdiv
    _ ≤ Real.log ((a + r) / a + Real.sqrt (((a + r) / a) ^ 2 - 1)) := hlog

/-- Single closed-channel near-edge decay from p. 3 formulas:
if `|x| = a + r` with `0 < r ≤ r0` and `cD / √r ≤ ‖D‖`, then
`‖hClosed a x * rhoClosed a x ^ L / D‖ ≤ (cD * √(2a))⁻¹ * exp(-c * L * √r)`. -/
lemma closed_channel_near_edge_decay {a r0 r cD : ℝ} {x : ℝ} {D : ℂ} (L : ℕ)
    (ha : 0 < a) (hr0 : 0 ≤ r0) (hcD : 0 < cD)
    (hr : 0 < r) (hrr0 : r ≤ r0) (hx : |x| = a + r)
    (hD : cD / Real.sqrt r ≤ ‖D‖) :
    let c := Real.sqrt (2 / a) / (1 + Real.sqrt (2 * r0 / a))
    ‖((hClosed a x * (rhoClosed a x) ^ L : ℝ) : ℂ) / D‖ ≤
      (cD * Real.sqrt (2 * a))⁻¹ * Real.exp (-c * (L : ℝ) * Real.sqrt r) := by
  intro c
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (div_pos hcD (Real.sqrt_pos.mpr hr)) hD
  have hsq : 2 * a * r ≤ x ^ 2 - a ^ 2 := by
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [this, hx]
    nlinarith
  have hsqrt_ge : Real.sqrt (2 * a) * Real.sqrt r ≤ Real.sqrt (x ^ 2 - a ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < Real.sqrt (2 * a) * Real.sqrt r :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hr)
  have hh_bound : |hClosed a x| ≤ (Real.sqrt (2 * a) * Real.sqrt r)⁻¹ := by
    unfold hClosed
    rw [abs_div]
    have hsgn : |(if 0 ≤ x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [hsgn, abs_of_nonneg (Real.sqrt_nonneg _), one_div]
    exact inv_anti₀ hsqrt_pos hsqrt_ge
  have hrho_bound : |rhoClosed a x| ≤ Real.exp (-c * Real.sqrt r) := by
    unfold rhoClosed
    rw [abs_mul]
    have hsgn : |(if 0 ≤ x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [hsgn, one_mul, abs_of_pos (Real.exp_pos _), hx]
    apply Real.exp_le_exp.mpr
    have har := arcosh_one_add_ge_sqrt ha hr0 hr.le hrr0
    linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow : |rhoClosed a x| ^ L ≤ Real.exp (-c * (L : ℝ) * Real.sqrt r) := by
    calc
      |rhoClosed a x| ^ L ≤ (Real.exp (-c * Real.sqrt r)) ^ L :=
        pow_le_pow_left₀ (abs_nonneg _) hrho_bound L
      _ = Real.exp ((L : ℝ) * (-c * Real.sqrt r)) := (Real.exp_natCast_mul L (-c * Real.sqrt r)).symm
      _ = Real.exp (-c * (L : ℝ) * Real.sqrt r) := by ring_nf
  have hdiv_bound : |hClosed a x| / ‖D‖ ≤ (cD * Real.sqrt (2 * a))⁻¹ := by
    calc
      |hClosed a x| / ‖D‖
        ≤ (Real.sqrt (2 * a) * Real.sqrt r)⁻¹ / (cD / Real.sqrt r) := by
          apply div_le_div₀ (by positivity) hh_bound (div_pos hcD (Real.sqrt_pos.mpr hr)) hD
      _ = (cD * Real.sqrt (2 * a))⁻¹ := by
          have h1 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
          have h2 : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have h3 : cD ≠ 0 := hcD.ne'
          field_simp
  calc
    |hClosed a x| * |rhoClosed a x| ^ L / ‖D‖
      = (|hClosed a x| / ‖D‖) * |rhoClosed a x| ^ L := by ring
    _ ≤ (cD * Real.sqrt (2 * a))⁻¹ * Real.exp (-c * (L : ℝ) * Real.sqrt r) :=
        mul_le_mul hdiv_bound hpow (pow_nonneg (abs_nonneg _) L) (by positivity)

/-- Core edge integral bound: `∫_0^{r0} exp(-κ √r) dr ≤ 2 / κ^2` for `κ > 0`, `r0 ≥ 0`,
proved via the exact antiderivative `G(r) = -(2/κ^2) (1 + κ √r) exp(-κ √r)`. -/
lemma integral_exp_neg_mul_sqrt_le {κ r0 : ℝ} (hκ : 0 < κ) (hr0 : 0 ≤ r0) :
    ∫ r in (0 : ℝ)..r0, Real.exp (-κ * Real.sqrt r) ≤ 2 / κ ^ 2 := by
  let G : ℝ → ℝ := fun r => -(2 / κ ^ 2) * (1 + κ * Real.sqrt r) * Real.exp (-κ * Real.sqrt r)
  have hcont : ContinuousOn G (Icc 0 r0) := by
    unfold G; fun_prop
  have hderiv : ∀ r ∈ Ioo 0 r0, HasDerivAt G (Real.exp (-κ * Real.sqrt r)) r := by
    intro r hr
    have hrpos : 0 < r := hr.1
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
    have hdsq := Real.hasDerivAt_sqrt hrpos.ne'
    have hd1 : HasDerivAt (fun x => 1 + κ * Real.sqrt x) (κ * (1 / (2 * Real.sqrt r))) r := by
      convert (hasDerivAt_const r (1 : ℝ)).add (hdsq.const_mul κ) using 1
      ring
    have hd2 : HasDerivAt (fun x => Real.exp (-κ * Real.sqrt x))
        (Real.exp (-κ * Real.sqrt r) * (-κ * (1 / (2 * Real.sqrt r)))) r := by
      have harg : HasDerivAt (fun x => -κ * Real.sqrt x) (-κ * (1 / (2 * Real.sqrt r))) r :=
        hdsq.const_mul (-κ)
      exact harg.exp
    have hdprod := (hd1.const_mul (-(2 / κ ^ 2))).mul hd2
    convert hdprod using 1
    have hκne : κ ≠ 0 := hκ.ne'
    have hsqne : Real.sqrt r ≠ 0 := hsq_pos.ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun r => Real.exp (-κ * Real.sqrt r)) volume 0 r0 := by
    exact (by fun_prop : Continuous fun r => Real.exp (-κ * Real.sqrt r)).intervalIntegrable 0 r0
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0 hcont hderiv hint
  rw [heq]
  have hG0 : G 0 = -(2 / κ ^ 2) := by simp [G]
  have hGr0 : G r0 ≤ 0 := by
    unfold G
    have h1 : 0 ≤ (2 / κ ^ 2) * (1 + κ * Real.sqrt r0) * Real.exp (-κ * Real.sqrt r0) := by
      positivity
    linarith
  linarith

/-- Two-sided edge integral bound: `∫_α^β exp(-κ √|ω - e|) dω ≤ 4 / κ^2`. -/
lemma integral_exp_neg_mul_sqrt_abs_sub_le {κ α β e : ℝ} (hκ : 0 < κ) (hab : α ≤ β) :
    ∫ ω in α..β, Real.exp (-κ * Real.sqrt |ω - e|) ≤ 4 / κ ^ 2 := by
  have hcont : Continuous (fun ω : ℝ => Real.exp (-κ * Real.sqrt |ω - e|)) := by fun_prop
  have hright : ∀ u v : ℝ, e ≤ u → u ≤ v →
      ∫ ω in u..v, Real.exp (-κ * Real.sqrt |ω - e|) ≤ 2 / κ ^ 2 := by
    intro u v heu huv
    have hcongr : ∫ ω in u..v, Real.exp (-κ * Real.sqrt |ω - e|) =
        ∫ ω in u..v, Real.exp (-κ * Real.sqrt (ω - e)) := by
      refine intervalIntegral.integral_congr fun ω hω => ?_
      rw [uIcc_of_le huv] at hω
      rw [abs_of_nonneg (by linarith [hω.1])]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r => Real.exp (-κ * Real.sqrt r)) e]
    have hle : ∫ r in (u - e)..(v - e), Real.exp (-κ * Real.sqrt r) ≤
        ∫ r in (0 : ℝ)..(v - e), Real.exp (-κ * Real.sqrt r) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun r => Real.exp (-κ * Real.sqrt r)).intervalIntegrable (μ := volume) 0 (u - e))
        ((by fun_prop : Continuous fun r => Real.exp (-κ * Real.sqrt r)).intervalIntegrable (μ := volume) (u - e) (v - e))
      have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..(u - e), Real.exp (-κ * Real.sqrt r) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      linarith
    exact hle.trans (integral_exp_neg_mul_sqrt_le hκ (by linarith))
  have hleft : ∀ u v : ℝ, u ≤ v → v ≤ e →
      ∫ ω in u..v, Real.exp (-κ * Real.sqrt |ω - e|) ≤ 2 / κ ^ 2 := by
    intro u v huv hve
    have hcongr : ∫ ω in u..v, Real.exp (-κ * Real.sqrt |ω - e|) =
        ∫ ω in u..v, Real.exp (-κ * Real.sqrt (e - ω)) := by
      refine intervalIntegral.integral_congr fun ω hω => ?_
      rw [uIcc_of_le huv] at hω
      rw [abs_of_nonpos (by linarith [hω.2]), neg_sub]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun r => Real.exp (-κ * Real.sqrt r)) e]
    have hle : ∫ r in (e - v)..(e - u), Real.exp (-κ * Real.sqrt r) ≤
        ∫ r in (0 : ℝ)..(e - u), Real.exp (-κ * Real.sqrt r) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun r => Real.exp (-κ * Real.sqrt r)).intervalIntegrable (μ := volume) 0 (e - v))
        ((by fun_prop : Continuous fun r => Real.exp (-κ * Real.sqrt r)).intervalIntegrable (μ := volume) (e - v) (e - u))
      have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..(e - v), Real.exp (-κ * Real.sqrt r) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
      linarith
    exact hle.trans (integral_exp_neg_mul_sqrt_le hκ (by linarith))
  have h24 : 2 / κ ^ 2 ≤ 4 / κ ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg κ)
  by_cases h1 : e ≤ α
  · exact (hright α β h1 hab).trans h24
  · by_cases h2 : β ≤ e
    · exact (hleft α β hab h2).trans h24
    · push Not at h1 h2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) α e) (hcont.intervalIntegrable (μ := volume) e β)
      have hl := hleft α e h1.le le_rfl
      have hr := hright e β le_rfl h2.le
      calc
        ∫ ω in α..β, Real.exp (-κ * Real.sqrt |ω - e|)
          = (∫ ω in α..e, Real.exp (-κ * Real.sqrt |ω - e|)) +
            (∫ ω in e..β, Real.exp (-κ * Real.sqrt |ω - e|)) := hsplit.symm
        _ ≤ 2 / κ ^ 2 + 2 / κ ^ 2 := add_le_add hl hr
        _ = 4 / κ ^ 2 := by ring

/-- Elementary bound `exp(-x) ≤ 2 / x^2` for `x > 0`. -/
lemma exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hx)]
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have h1 : x ^ 2 / 2 ≤ Real.exp x := by linarith
  have h2 : (Real.exp x)⁻¹ * x ^ 2 ≤ 2 := by
    rw [inv_mul_le_iff₀ (Real.exp_pos x)]
    linarith
  exact h2

lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {u v : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume u v) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {u v : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume u v) :
    ∫ x in u..v, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in u..v, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Edge control (`L^1` bound)**: `‖E_L / D_a‖_1 = O_a(L^{-2})`. -/
theorem edge_L1_bound {a : ℝ} (data : ResolventBoundaryData a)
    (hedge : EdgePointwiseHyp a data.D_a data.E_L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖ ≤ C / (L : ℝ) ^ 2 := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2pi : 0 < 2 * π := by positivity
  let C := 2 * hedge.C_sep / hedge.c_sep ^ 2 +
    (2 * π)⁻¹ * (hedge.edges.card : ℝ) * (4 * hedge.C_edge / hedge.c_edge ^ 2)
  refine ⟨C, by unfold C; have := hedge.hC_sep; have := hedge.hC_edge; positivity, ?_⟩
  intro L hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let g : ℝ → ℝ := fun ω =>
    hedge.C_sep * Real.exp (-hedge.c_sep * (L : ℝ)) +
      ∑ e ∈ hedge.edges, hedge.C_edge * Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|)
  have hg_cont : Continuous g := by
    unfold g
    refine continuous_const.add ?_
    exact continuous_finset_sum' _ _ fun e _ => by fun_prop
  have hE_int : IntervalIntegrable (fun ω => ‖data.E_L L ω / data.D_a ω‖) volume (-π) π := by
    refine (intervalIntegrable_const (c := hedge.M_E)).mono_fun' ?_ ?_
    · exact ((data.E_L_measurable L).div data.D_a_measurable).norm.aestronglyMeasurable
    · rw [uIoc_of_le hpi]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hedge.unif_bound L hL ω (Ioc_subset_Icc_self hω)
  have hmono : ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖ ≤ ∫ ω in (-π)..π, g ω :=
    intervalIntegral.integral_mono_on hpi hE_int (hg_cont.intervalIntegrable (-π) π)
      fun ω hω => hedge.pointwise_decay L hL ω hω
  have hg_eval : ∫ ω in (-π)..π, g ω =
      (2 * π) * (hedge.C_sep * Real.exp (-hedge.c_sep * (L : ℝ))) +
        ∑ e ∈ hedge.edges,
          hedge.C_edge * ∫ ω in (-π)..π, Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|) := by
    unfold g
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_finset_sum' _ _ fun e _ => by fun_prop).intervalIntegrable (-π) π)]
    congr 1
    · simp [intervalIntegral.integral_const]; ring
    · rw [intervalIntegral_finset_sum']
      · refine Finset.sum_congr rfl fun e _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · intro e _
        exact (by fun_prop : Continuous fun ω =>
          hedge.C_edge * Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|)).intervalIntegrable _ _
  have hsep : hedge.C_sep * Real.exp (-hedge.c_sep * (L : ℝ)) ≤
      (2 * hedge.C_sep / hedge.c_sep ^ 2) / (L : ℝ) ^ 2 := by
    have hexp := exp_neg_le_two_div_sq (mul_pos hedge.hc_sep hLpos)
    have h1 : hedge.C_sep * Real.exp (-(hedge.c_sep * (L : ℝ))) ≤
        hedge.C_sep * (2 / (hedge.c_sep * (L : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp hedge.hC_sep
    have h2 : hedge.C_sep * (2 / (hedge.c_sep * (L : ℝ)) ^ 2) =
        (2 * hedge.C_sep / hedge.c_sep ^ 2) / (L : ℝ) ^ 2 := by ring
    simpa [neg_mul] using h1.trans_eq h2
  have hedge_sum : ∑ e ∈ hedge.edges,
      hedge.C_edge * ∫ ω in (-π)..π, Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|) ≤
      (hedge.edges.card : ℝ) * (4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2 := by
    have hterm : ∀ e ∈ hedge.edges,
        hedge.C_edge * ∫ ω in (-π)..π, Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|) ≤
          (4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2 := by
      intro e _
      have hκ : 0 < hedge.c_edge * (L : ℝ) := mul_pos hedge.hc_edge hLpos
      have hint := integral_exp_neg_mul_sqrt_abs_sub_le (e := e) hκ hpi
      have heq : (fun ω : ℝ => Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|)) =
          (fun ω : ℝ => Real.exp (-(hedge.c_edge * (L : ℝ)) * Real.sqrt |ω - e|)) := by
        ext ω; ring_nf
      rw [heq]
      calc
        hedge.C_edge * ∫ ω in (-π)..π, Real.exp (-(hedge.c_edge * (L : ℝ)) * Real.sqrt |ω - e|)
          ≤ hedge.C_edge * (4 / (hedge.c_edge * (L : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hint hedge.hC_edge
        _ = (4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2 := by ring
    calc
      ∑ e ∈ hedge.edges,
          hedge.C_edge * ∫ ω in (-π)..π, Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|)
        ≤ ∑ _e ∈ hedge.edges, (4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (hedge.edges.card : ℝ) * ((4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2) := by
          simp
      _ = (hedge.edges.card : ℝ) * (4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2 := by ring
  calc
    (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖
      ≤ (2 * π)⁻¹ * ∫ ω in (-π)..π, g ω := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi.le)
    _ = hedge.C_sep * Real.exp (-hedge.c_sep * (L : ℝ)) +
        (2 * π)⁻¹ * ∑ e ∈ hedge.edges,
          hedge.C_edge * ∫ ω in (-π)..π, Real.exp (-hedge.c_edge * (L : ℝ) * Real.sqrt |ω - e|) := by
      rw [hg_eval, mul_add, ← mul_assoc, inv_mul_cancel₀ h2pi.ne', one_mul]
    _ ≤ (2 * hedge.C_sep / hedge.c_sep ^ 2) / (L : ℝ) ^ 2 +
        (2 * π)⁻¹ * ((hedge.edges.card : ℝ) * (4 * hedge.C_edge / hedge.c_edge ^ 2) / (L : ℝ) ^ 2) := by
      gcongr
    _ = C / (L : ℝ) ^ 2 := by unfold C; ring

/-- Elementary complex norm-squared perturbation inequality:
`|‖u + v‖^2 - ‖u‖^2| ≤ (2 ‖u‖ + ‖v‖) ‖v‖`. -/
lemma abs_norm_add_sq_sub_norm_sq_le (u v : ℂ) :
    |‖u + v‖ ^ 2 - ‖u‖ ^ 2| ≤ (2 * ‖u‖ + ‖v‖) * ‖v‖ := by
  have h1 : ‖u + v‖ ^ 2 - ‖u‖ ^ 2 = (‖u + v‖ - ‖u‖) * (‖u + v‖ + ‖u‖) := by ring
  rw [h1, abs_mul]
  have h2 : |‖u + v‖ - ‖u‖| ≤ ‖v‖ := by
    simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (u + v) u
  have h3 : |‖u + v‖ + ‖u‖| ≤ 2 * ‖u‖ + ‖v‖ := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith [norm_add_le u v]
  calc
    |‖u + v‖ - ‖u‖| * |‖u + v‖ + ‖u‖| ≤ ‖v‖ * (2 * ‖u‖ + ‖v‖) :=
      mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
    _ = (2 * ‖u‖ + ‖v‖) * ‖v‖ := mul_comm _ _

/-- Integrability of `‖O_L / D_a‖^2` on `[-π, π]`. -/
lemma intervalIntegrable_O_L_div_sq {a : ℝ} (data : ResolventBoundaryData a) (L : ℕ) :
    IntervalIntegrable (fun ω => ‖O_L a L ω / data.D_a ω‖ ^ 2) volume (-π) π := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact (((measurable_O_L a L).div data.D_a_measurable).norm.pow_const 2).aestronglyMeasurable
  · rw [uIoc_of_le hpi]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_O_L_div_D_a_le_one data L (Ioc_subset_Icc_self hω)
    nlinarith [norm_nonneg (O_L a L ω / data.D_a ω)]

/-- **Edge control (dropping `E_L / D_a`)**: dropping `E_L / D_a` from `P_L(a)` costs `O_a(L^{-2})`. -/
theorem edge_drop_bound {a : ℝ} (data : ResolventBoundaryData a)
    (hedge : EdgePointwiseHyp a data.D_a data.E_L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      |data.P_L L - (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖O_L a L ω / data.D_a ω‖ ^ 2| ≤
        C / (L : ℝ) ^ 2 := by
  obtain ⟨C1, hC1, hL1⟩ := edge_L1_bound data hedge
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2pi : 0 < 2 * π := by positivity
  refine ⟨(2 + hedge.M_E) * C1, by have := hedge.hM_E; positivity, ?_⟩
  intro L hL
  rw [data.P_L_eq L hL, ← mul_sub]
  have hfull_int : IntervalIntegrable (fun ω => ‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2)
      volume (-π) π := by
    refine (intervalIntegrable_const (c := (1 + hedge.M_E) ^ 2)).mono_fun' ?_ ?_
    · exact ((((measurable_O_L a L).add (data.E_L_measurable L)).div
        data.D_a_measurable).norm.pow_const 2).aestronglyMeasurable
    · rw [uIoc_of_le hpi]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _), add_div]
      have h1 : ‖O_L a L ω / data.D_a ω + data.E_L L ω / data.D_a ω‖ ≤ 1 + hedge.M_E := by
        calc
          ‖O_L a L ω / data.D_a ω + data.E_L L ω / data.D_a ω‖
            ≤ ‖O_L a L ω / data.D_a ω‖ + ‖data.E_L L ω / data.D_a ω‖ := norm_add_le _ _
          _ ≤ 1 + hedge.M_E := add_le_add (norm_O_L_div_D_a_le_one data L (Ioc_subset_Icc_self hω))
              (hedge.unif_bound L hL ω (Ioc_subset_Icc_self hω))
      nlinarith [norm_nonneg (O_L a L ω / data.D_a ω + data.E_L L ω / data.D_a ω), hedge.hM_E]
  have hO_int := intervalIntegrable_O_L_div_sq data L
  rw [← intervalIntegral.integral_sub hfull_int hO_int, abs_mul, abs_of_pos (inv_pos.mpr h2pi)]
  have hE_int : IntervalIntegrable (fun ω => ‖data.E_L L ω / data.D_a ω‖) volume (-π) π := by
    refine (intervalIntegrable_const (c := hedge.M_E)).mono_fun' ?_ ?_
    · exact ((data.E_L_measurable L).div data.D_a_measurable).norm.aestronglyMeasurable
    · rw [uIoc_of_le hpi]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hedge.unif_bound L hL ω (Ioc_subset_Icc_self hω)
  have hpt : ∀ ω ∈ Icc (-π) π,
      |‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2 - ‖O_L a L ω / data.D_a ω‖ ^ 2| ≤
        (2 + hedge.M_E) * ‖data.E_L L ω / data.D_a ω‖ := by
    intro ω hω
    rw [add_div]
    have h1 := abs_norm_add_sq_sub_norm_sq_le (O_L a L ω / data.D_a ω) (data.E_L L ω / data.D_a ω)
    have h2 := norm_O_L_div_D_a_le_one data L hω
    have h3 := hedge.unif_bound L hL ω hω
    have h4 : 2 * ‖O_L a L ω / data.D_a ω‖ + ‖data.E_L L ω / data.D_a ω‖ ≤ 2 + hedge.M_E := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have hint_le : |∫ ω in (-π)..π, (‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2 -
        ‖O_L a L ω / data.D_a ω‖ ^ 2)| ≤
      (2 + hedge.M_E) * ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖ := by
    calc
      |∫ ω in (-π)..π, (‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2 -
            ‖O_L a L ω / data.D_a ω‖ ^ 2)|
        ≤ ∫ ω in (-π)..π, |‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2 -
            ‖O_L a L ω / data.D_a ω‖ ^ 2| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun ω : ℝ => ‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2 -
                ‖O_L a L ω / data.D_a ω‖ ^ 2) hpi
      _ ≤ ∫ ω in (-π)..π, (2 + hedge.M_E) * ‖data.E_L L ω / data.D_a ω‖ :=
          intervalIntegral.integral_mono_on hpi (hfull_int.sub hO_int).norm
            (hE_int.const_mul (2 + hedge.M_E)) hpt
      _ = (2 + hedge.M_E) * ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖ :=
          intervalIntegral.integral_const_mul _ _
  calc
    (2 * π)⁻¹ * |∫ ω in (-π)..π, (‖(O_L a L ω + data.E_L L ω) / data.D_a ω‖ ^ 2 -
          ‖O_L a L ω / data.D_a ω‖ ^ 2)|
      ≤ (2 * π)⁻¹ * ((2 + hedge.M_E) * ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi.le)
    _ = (2 + hedge.M_E) * ((2 * π)⁻¹ * ∫ ω in (-π)..π, ‖data.E_L L ω / data.D_a ω‖) := by ring
    _ ≤ (2 + hedge.M_E) * (C1 / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hL1 L hL) (by linarith [hedge.hM_E])
    _ = (2 + hedge.M_E) * C1 / (L : ℝ) ^ 2 := by ring

/-! ### Section 3: Unfolding off-diagonal channel pairs into `C_q(L)` (Eq. (23)) -/

/-- Pair phase `ψ_q(t) = k(t - b) - k(t + b) = arccos((t - b)/a) - arccos((t + b)/a)`. -/
def psi_q (a b t : ℝ) : ℝ := kBand a (t - b) - kBand a (t + b)

/-- Pair weight `W(x) = |D_a(x)|^{-2}`. -/
def weightW (D_a : ℝ → ℂ) (x : ℝ) : ℝ := (‖D_a x‖ ^ 2)⁻¹

/-- Pair amplitude `F_q(t) = W(t - b) / (d(t - b) d(t + b))` from Eq. (23). -/
def F_q (a : ℝ) (D_a : ℝ → ℂ) (b t : ℝ) : ℝ :=
  weightW D_a (t - b) / (dBand a (t - b) * dBand a (t + b))

/-- Pair correlation integral `C_q(L)` from Eq. (23), with `b = π q`. -/
def C_q (a : ℝ) (D_a : ℝ → ℂ) (q L : ℕ) : ℝ :=
  let b := π * (q : ℝ)
  π⁻¹ * ∫ t in (-(a - b))..(a - b), F_q a D_a b t * Real.cos ((L : ℝ) * psi_q a b t)

/-- Finite index set of overlapping pair differences `q ≥ 1` with `π q < a`. -/
def pairIndices (a : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (a / π))).filter (fun q => π * (q : ℝ) < a)

lemma pairIndices_empty_of_le_pi {a : ℝ} (ha : a ≤ π) : pairIndices a = ∅ := by
  ext q
  simp only [pairIndices, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
  intro hq
  have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
  have h2 : π ≤ π * (q : ℝ) := by nlinarith [Real.pi_pos]
  linarith

/-- Any `x ∈ ℝ` can be folded by an integer multiple of `2π` into `[-π, π]`. -/
lemma exists_fold_mem_Icc (x : ℝ) :
    ∃ (k : ℤ) (ω : ℝ), ω ∈ Icc (-π) π ∧ x = ω + 2 * π * (k : ℝ) := by
  have h2pi : 0 < 2 * π := by positivity
  let k : ℤ := ⌊(x + π) / (2 * π)⌋
  refine ⟨k, x - 2 * π * (k : ℝ), ?_, by ring⟩
  have h1 : (k : ℝ) ≤ (x + π) / (2 * π) := Int.floor_le _
  have h2 : (x + π) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := (le_div_iff₀ h2pi).mp h1; linarith
  · have := (div_lt_iff₀ h2pi).mp h2; linarith

/-- AM-GM bound on `F_q`: since both `t - b` and `t + b` are distinct open channels separated by
`2π q`, `Re D_a(t - b) ≥ 1/d(t-b) + 1/d(t+b)`, hence `0 ≤ F_q(t) ≤ 1/4` on `(-(a-b), a-b)`. -/
lemma F_q_nonneg {a : ℝ} (D_a : ℝ → ℂ) (b t : ℝ) : 0 ≤ F_q a D_a b t := by
  unfold F_q weightW dBand
  positivity

lemma F_q_le_quarter {a : ℝ} (data : ResolventBoundaryData a) {q : ℕ} (hq : 1 ≤ q)
    {t : ℝ} (ht : |t| < a - π * (q : ℝ)) :
    F_q a data.D_a (π * (q : ℝ)) t ≤ 1 / 4 := by
  set b := π * (q : ℝ)
  have hb : 0 < b := mul_pos Real.pi_pos (by exact_mod_cast hq)
  have hxm : |t - b| < a := by
    rw [abs_lt] at ht ⊢; constructor <;> linarith
  have hxp : |t + b| < a := by
    rw [abs_lt] at ht ⊢; constructor <;> linarith
  have hdm : 0 < dBand a (t - b) := dBand_pos hxm
  have hdp : 0 < dBand a (t + b) := dBand_pos hxp
  obtain ⟨k, ω, hω, hfold⟩ := exists_fold_mem_Icc (t - b)
  have hD_eq : data.D_a (t - b) = data.D_a ω := by
    rw [hfold]
    simpa [zsmul_eq_mul, mul_comm] using data.D_a_periodic.int_mul k ω
  have hcoord1 : xCoord ω k = t - b := by unfold xCoord; linarith
  have hcoord2 : xCoord ω (k + (q : ℤ)) = t + b := by
    unfold xCoord; push_cast; linarith
  have hmem1 : k ∈ channelFinset a :=
    mem_channelFinset_of_abs_lt data.ha hω (by rwa [hcoord1])
  have hmem2 : k + (q : ℤ) ∈ channelFinset a :=
    mem_channelFinset_of_abs_lt data.ha hω (by rwa [hcoord2])
  have hne : k ≠ k + (q : ℤ) := by
    have hq0 : (q : ℤ) ≠ 0 := by omega
    omega
  have hsum_ge : (dBand a (t - b))⁻¹ + (dBand a (t + b))⁻¹ ≤ openReSum a ω := by
    unfold openReSum
    have hpair : ({k, k + (q : ℤ)} : Finset ℤ) ⊆ channelFinset a := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    calc
      (dBand a (t - b))⁻¹ + (dBand a (t + b))⁻¹
        = ∑ m ∈ ({k, k + (q : ℤ)} : Finset ℤ),
            if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ else 0 := by
          rw [Finset.sum_pair hne, hcoord1, hcoord2, ite_eq_left hxm, ite_eq_left hxp]
      _ ≤ ∑ m ∈ channelFinset a,
            if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hpair
          intro m _ _
          split_ifs
          · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
          · exact le_rfl
  have hD_ge : (dBand a (t - b))⁻¹ + (dBand a (t + b))⁻¹ ≤ ‖data.D_a (t - b)‖ := by
    rw [hD_eq]
    have := norm_D_a_ge_half_add_openReSum data hω
    linarith
  have hamgm : 4 / (dBand a (t - b) * dBand a (t + b)) ≤ ‖data.D_a (t - b)‖ ^ 2 := by
    have h1 : 4 * ((dBand a (t - b))⁻¹ * (dBand a (t + b))⁻¹) ≤
        ((dBand a (t - b))⁻¹ + (dBand a (t + b))⁻¹) ^ 2 := by
      nlinarith [sq_nonneg ((dBand a (t - b))⁻¹ - (dBand a (t + b))⁻¹)]
    have h2 : ((dBand a (t - b))⁻¹ + (dBand a (t + b))⁻¹) ^ 2 ≤ ‖data.D_a (t - b)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD_ge 2
    have h3 : 4 / (dBand a (t - b) * dBand a (t + b)) =
        4 * ((dBand a (t - b))⁻¹ * (dBand a (t + b))⁻¹) := by field_simp
    linarith
  have hDpos : 0 < ‖data.D_a (t - b)‖ ^ 2 := by
    rw [hD_eq]; exact sq_pos_of_pos (norm_D_a_pos data hω)
  unfold F_q weightW
  rw [div_le_iff₀ (mul_pos hdm hdp), inv_eq_one_div, div_le_iff₀ hDpos]
  have h4 := (div_le_iff₀ (mul_pos hdm hdp)).mp hamgm
  linarith

/-- Finite complex sum norm-squared expansion into diagonal + twice upper-triangular real part. -/
lemma norm_sum_sq_eq_diag_add_offdiag (s : Finset ℤ) (f : ℤ → ℂ) :
    ‖∑ m ∈ s, f m‖ ^ 2 =
      ∑ m ∈ s, ‖f m‖ ^ 2 +
        2 * ∑ m ∈ s, ∑ n ∈ s.filter (fun n => m < n), (f m * conj (f n)).re := by
  have hsq : (‖∑ m ∈ s, f m‖ ^ 2 : ℝ) = ((∑ m ∈ s, f m) * conj (∑ n ∈ s, f n)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  have hsplit : ∀ m ∈ s,
      ∑ n ∈ s, (f m * conj (f n)).re =
        ‖f m‖ ^ 2 +
          (∑ n ∈ s.filter (fun n => m < n), (f m * conj (f n)).re) +
          (∑ n ∈ s.filter (fun n => n < m), (f m * conj (f n)).re) := by
    intro m hm
    have h1 : s = insert m (s.erase m) := (Finset.insert_erase hm).symm
    conv_lhs => rw [h1, Finset.sum_insert (Finset.notMem_erase m s)]
    have hdiag : (f m * conj (f m)).re = ‖f m‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hdiag]
    have hpart : s.erase m = s.filter (fun n => m < n) ∪ s.filter (fun n => n < m) := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hne, hn⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hn, hlt⟩
        · exact Or.inl ⟨hn, hgt⟩
      · rintro (⟨hn, hgt⟩ | ⟨hn, hlt⟩)
        · exact ⟨ne_of_gt hgt, hn⟩
        · exact ⟨ne_of_lt hlt, hn⟩
    have hdisj : Disjoint (s.filter (fun n => m < n)) (s.filter (fun n => n < m)) := by
      rw [Finset.disjoint_left]
      intro n h1' h2'
      simp only [Finset.mem_filter] at h1' h2'
      omega
    rw [hpart, Finset.sum_union hdisj, add_assoc]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsymm :
      ∑ m ∈ s, ∑ n ∈ s.filter (fun n => n < m), (f m * conj (f n)).re =
      ∑ m ∈ s, ∑ n ∈ s.filter (fun n => m < n), (f m * conj (f n)).re := by
    trans ∑ p ∈ (s ×ˢ s).filter (fun p => p.2 < p.1), (f p.1 * conj (f p.2)).re
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
    · trans ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 < p.2), (f p.1 * conj (f p.2)).re
      · refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p1 _ p2 _ h
          exact Prod.swap_injective h
        · intro p hp
          refine ⟨p.swap, ?_, Prod.swap_swap p⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p _
          dsimp only [Prod.swap]
          rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.conj_re, Complex.conj_im]
          ring
      · rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter]
  rw [hsymm]
  simp_rw [← Finset.mul_sum]
  linarith

/-- Pointwise expansion of `‖O_L / D_a‖^2` into the diagonal term and pair-difference sum. -/
lemma norm_O_L_div_sq_eq {a : ℝ} (data : ResolventBoundaryData a) (L : ℕ)
    {ω : ℝ} (hω : ω ∈ Icc (-π) π) :
    ‖O_L a L ω / data.D_a ω‖ ^ 2 =
      diagSum a ω / ‖data.D_a ω‖ ^ 2 +
        2 * ∑ q ∈ pairIndices a, ∑ m ∈ channelFinset a,
          if |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a then
            weightW data.D_a ω *
              Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) /
              (dBand a (xCoord ω m) * dBand a (xCoord ω (m + (q : ℤ))))
          else 0 := by
  let f : ℤ → ℂ := fun m =>
    if |xCoord ω m| < a then
      Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ)) / (dBand a (xCoord ω m) : ℂ)
    else 0
  have hdiv : ‖O_L a L ω / data.D_a ω‖ ^ 2 = weightW data.D_a ω * ‖O_L a L ω‖ ^ 2 := by
    rw [norm_div, div_pow, weightW, div_eq_inv_mul]
  rw [hdiv]
  have hexp := norm_sum_sq_eq_diag_add_offdiag (channelFinset a) f
  change weightW data.D_a ω * ‖∑ m ∈ channelFinset a, f m‖ ^ 2 = _
  rw [hexp, mul_add]
  congr 1
  · rw [weightW, div_eq_inv_mul]
    congr 1
    unfold diagSum
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [f]
    split_ifs with h
    · rw [norm_div, div_pow]
      have h1 : ‖Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ))‖ = 1 := by
        have : I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ) = (((L : ℝ) * kBand a (xCoord ω m) : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_pow, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ dBand a (xCoord ω m) from Real.sqrt_nonneg _), one_div, inv_pow]
    · simp
  · rw [← mul_assoc, mul_comm (weightW data.D_a ω) 2, mul_assoc, Finset.mul_sum]
    congr 1
    -- Reindex `(m, n)` with `m < n` by `q = (n - m).toNat`
    have hterm : ∀ m n : ℤ,
        weightW data.D_a ω * (f m * conj (f n)).re =
          if |xCoord ω m| < a ∧ |xCoord ω n| < a then
            weightW data.D_a ω *
              Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω n))) /
              (dBand a (xCoord ω m) * dBand a (xCoord ω n))
          else 0 := by
      intro m n
      dsimp only [f]
      by_cases hm : |xCoord ω m| < a
      · by_cases hn : |xCoord ω n| < a
        · rw [ite_eq_left hm, ite_eq_left hn, ite_eq_left ⟨hm, hn⟩]
          have hconj : conj (Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω n) : ℂ)) /
              (dBand a (xCoord ω n) : ℂ)) =
              Complex.exp (-(I * (L : ℂ) * (kBand a (xCoord ω n) : ℂ))) /
              (dBand a (xCoord ω n) : ℂ) := by
            rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
            simp
          rw [hconj, div_mul_div_comm, ← Complex.exp_add]
          have harg : I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ) +
              -(I * (L : ℂ) * (kBand a (xCoord ω n) : ℂ)) =
              (((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω n)) : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [harg, ← Complex.ofReal_mul, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
          ring
        · simp only [hm, hn, and_false, ↓reduceIte, mul_zero, map_zero, Complex.zero_re]
      · simp only [hm, false_and, ↓reduceIte, zero_mul, Complex.zero_re, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun n _ => hterm m n]
    -- Show ∑_{n ∈ s, m < n} T(m, n) = ∑_{q ∈ pairIndices a} T(m, m + q)
    refine Finset.sum_bij_ne_zero (fun n _ _ => (n - m).toNat) ?_ ?_ ?_ ?_
    · intro n hn hne
      simp only [Finset.mem_filter] at hn
      have hcond : |xCoord ω m| < a ∧ |xCoord ω n| < a := by
        by_contra hc; exact hne (ite_eq_right hc)
      have hpos : 0 < n - m := sub_pos.mpr hn.2
      have hq1 : 1 ≤ (n - m).toNat := by omega
      have hdiff : xCoord ω n - xCoord ω m = 2 * π * ((n - m : ℤ) : ℝ) := by
        unfold xCoord; push_cast; ring
      have hlt2a : xCoord ω n - xCoord ω m < 2 * a := by
        have h1 := (abs_lt.mp hcond.1).1
        have h2 := (abs_lt.mp hcond.2).2
        linarith
      have hpiq : π * ((n - m).toNat : ℝ) < a := by
        have hcast : ((n - m).toNat : ℝ) = ((n - m : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpos.le
        rw [hcast]; linarith
      have hfloor : (n - m).toNat ≤ Nat.floor (a / π) := by
        apply Nat.le_floor
        rw [le_div_iff₀ Real.pi_pos]
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hfloor⟩, hpiq⟩
    · intro n1 hn1 _ n2 hn2 _ heq
      simp only [Finset.mem_filter] at hn1 hn2
      omega
    · intro q hq hne
      have hcond : |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a := by
        by_contra hc; exact hne (ite_eq_right hc)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      refine ⟨m + (q : ℤ), Finset.mem_filter.mpr ⟨mem_channelFinset_of_abs_lt data.ha hω hcond.2, by omega⟩,
        hne, by omega⟩
    · intro n hn _
      simp only [Finset.mem_filter] at hn
      have hadd : m + ((n - m).toNat : ℤ) = n := by omega
      rw [hadd]

/-- Unfolding identity: integrating the `q`-th off-diagonal channel sum over `[-π, π]` yields
`C_q(L)` from Eq. (23). -/
theorem unfold_pair_integral {a : ℝ} (data : ResolventBoundaryData a)
    {q : ℕ} (hq : q ∈ pairIndices a) (L : ℕ) :
    (2 * π)⁻¹ * ∫ ω in (-π)..π, (2 * ∑ m ∈ channelFinset a,
      if |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a then
        weightW data.D_a ω *
          Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) /
          (dBand a (xCoord ω m) * dBand a (xCoord ω (m + (q : ℤ))))
      else 0) = C_q a data.D_a q L := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have h2pi : 0 < 2 * π := by positivity
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hba : π * (q : ℝ) < a := (Finset.mem_filter.mp hq).2
  set b := π * (q : ℝ)
  let g : ℝ → ℝ := fun x =>
    if |x| < a ∧ |x + 2 * b| < a then
      weightW data.D_a x * Real.cos ((L : ℝ) * (kBand a x - kBand a (x + 2 * b))) /
        (dBand a x * dBand a (x + 2 * b))
    else 0
  have hg_meas : Measurable g := by
    unfold g
    have hset : MeasurableSet {x : ℝ | |x| < a ∧ |x + 2 * b| < a} :=
      (measurableSet_lt continuous_abs.measurable measurable_const).inter
        (measurableSet_lt (continuous_abs.comp (continuous_id.add continuous_const)).measurable
          measurable_const)
    refine Measurable.ite hset ?_ measurable_const
    unfold weightW kBand dBand
    have hD := data.D_a_measurable
    fun_prop
  have hg_bound : ∀ x : ℝ, |g x| ≤ 1 / 4 := by
    intro x
    unfold g
    split_ifs with h
    · have ht : |x + b| < a - b := by
        obtain ⟨h1, h2⟩ := h
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have hF := F_q_le_quarter data hq1 ht
      have hFnn := F_q_nonneg (a := a) data.D_a b (x + b)
      have hcos : |Real.cos ((L : ℝ) * (kBand a x - kBand a (x + 2 * b)))| ≤ 1 :=
        Real.abs_cos_le_one _
      have heq : weightW data.D_a x * Real.cos ((L : ℝ) * (kBand a x - kBand a (x + 2 * b))) /
          (dBand a x * dBand a (x + 2 * b)) =
          F_q a data.D_a b (x + b) * Real.cos ((L : ℝ) * (kBand a x - kBand a (x + 2 * b))) := by
        unfold F_q
        have h1 : x + b - b = x := by ring
        have h2 : x + b + b = x + 2 * b := by ring
        rw [h1, h2]; ring
      rw [heq, abs_mul, abs_of_nonneg hFnn]
      calc
        F_q a data.D_a b (x + b) * |Real.cos _| ≤ F_q a data.D_a b (x + b) * 1 :=
          mul_le_mul_of_nonneg_left hcos hFnn
        _ ≤ 1 / 4 := by linarith
    · simp
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v =>
    (intervalIntegrable_const (c := (1 / 4 : ℝ))).mono_fun' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg_bound x)
  -- Express each summand via `g (ω + 2πm)` using periodicity of `D_a`
  have hterm_eq : ∀ (m : ℤ) (ω : ℝ),
      (if |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a then
        weightW data.D_a ω *
          Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) /
          (dBand a (xCoord ω m) * dBand a (xCoord ω (m + (q : ℤ))))
      else 0) = g (ω + 2 * π * (m : ℝ)) := by
    intro m ω
    have hx1 : xCoord ω m = ω + 2 * π * (m : ℝ) := rfl
    have hx2 : xCoord ω (m + (q : ℤ)) = ω + 2 * π * (m : ℝ) + 2 * b := by
      unfold xCoord; push_cast; ring
    have hW : weightW data.D_a (ω + 2 * π * (m : ℝ)) = weightW data.D_a ω := by
      unfold weightW
      have hper : data.D_a (ω + 2 * π * (m : ℝ)) = data.D_a ω := by
        simpa [zsmul_eq_mul, mul_comm] using data.D_a_periodic.int_mul m ω
      rw [hper]
    unfold g
    rw [hx1, hx2, hW]
  simp_rw [hterm_eq]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc,
    show (2 * π)⁻¹ * 2 = π⁻¹ by field_simp]
  congr 1
  rw [intervalIntegral_finset_sum']
  swap
  · intro m _
    simpa [add_comm] using (hg_int (-π + 2 * π * (m : ℝ)) (π + 2 * π * (m : ℝ))).comp_add_right (2 * π * (m : ℝ))
  -- Translate each interval `[-π, π]` by `2πm` and glue adjacent intervals
  have hshift : ∀ m : ℤ,
      ∫ ω in (-π)..π, g (ω + 2 * π * (m : ℝ)) =
      ∫ x in (-π + 2 * π * (m : ℝ))..(π + 2 * π * (m : ℝ)), g x := fun m =>
    intervalIntegral.integral_comp_add_right g (2 * π * (m : ℝ))
  simp_rw [hshift]
  set M := openBound a
  have hglue : ∑ m ∈ channelFinset a,
      ∫ x in (-π + 2 * π * (m : ℝ))..(π + 2 * π * (m : ℝ)), g x =
      ∫ x in (-(2 * (M : ℝ) + 1) * π)..((2 * (M : ℝ) + 1) * π), g x := by
    let F : ℕ → ℝ := fun k => (2 * ((k : ℝ) - (M : ℝ)) - 1) * π
    have hsum_eq : ∑ m ∈ channelFinset a,
        ∫ x in (-π + 2 * π * (m : ℝ))..(π + 2 * π * (m : ℝ)), g x =
        ∑ k ∈ Finset.range (2 * M + 1), ∫ x in F k..F (k + 1), g x := by
      refine Finset.sum_nbij (fun m => (m + (M : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [channelFinset, Finset.mem_Icc] at hm
        simp only [Finset.mem_range]; omega
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_coe, channelFinset, Finset.mem_Icc] at hm1 hm2
        dsimp only at heq
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨(k : ℤ) - (M : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro m hm
        simp only [channelFinset, Finset.mem_Icc] at hm
        have hcast : (((m + (M : ℤ)).toNat : ℕ) : ℝ) = (m : ℝ) + (M : ℝ) := by
          have : ((m + (M : ℤ)).toNat : ℤ) = m + (M : ℤ) := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hF1 : F (m + (M : ℤ)).toNat = -π + 2 * π * (m : ℝ) := by
          dsimp only [F]; rw [hcast]; ring
        have hF2 : F ((m + (M : ℤ)).toNat + 1) = π + 2 * π * (m : ℝ) := by
          dsimp only [F]; push_cast; rw [hcast]; ring
        rw [hF1, hF2]
    rw [hsum_eq, intervalIntegral.sum_integral_adjacent_intervals fun k _ => hg_int (F k) (F (k + 1))]
    have hF0 : F 0 = -(2 * (M : ℝ) + 1) * π := by dsimp only [F]; push_cast; ring
    have hFend : F (2 * M + 1) = (2 * (M : ℝ) + 1) * π := by dsimp only [F]; push_cast; ring
    rw [hF0, hFend]
  rw [hglue]
  -- Support of `g` lies inside `[-a, a - 2b] ⊆ [-(2M+1)π, (2M+1)π]`
  have ha_le_R : a ≤ (2 * (M : ℝ) + 1) * π := by
    have hfl : a / (2 * π) < (Nat.floor (a / (2 * π)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : a < ((Nat.floor (a / (2 * π)) : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp hfl
    have hM : (M : ℝ) = (Nat.floor (a / (2 * π)) : ℝ) + 2 := by
      dsimp only [M, openBound]; push_cast; rfl
    nlinarith [Real.pi_pos]
  have hb : 0 < b := mul_pos Real.pi_pos (by exact_mod_cast hq1)
  have hleft_zero : ∫ x in (-(2 * (M : ℝ) + 1) * π)..(-a), g x = 0 := by
    rw [← intervalIntegral.integral_zero (a := -(2 * (M : ℝ) + 1) * π) (b := -a)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    unfold g
    rw [ite_eq_right_iff]
    intro ⟨h1, _⟩
    linarith [(abs_lt.mp h1).1, hx.2]
  have hright_zero : ∫ x in (a - 2 * b)..((2 * (M : ℝ) + 1) * π), g x = 0 := by
    have hle : a - 2 * b ≤ (2 * (M : ℝ) + 1) * π := by linarith
    rw [← intervalIntegral.integral_zero (a := a - 2 * b) (b := (2 * (M : ℝ) + 1) * π)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hle] at hx
    unfold g
    rw [ite_eq_right_iff]
    intro ⟨_, h2⟩
    linarith [(abs_lt.mp h2).2, hx.1]
  have hcut1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-(2 * (M : ℝ) + 1) * π) (-a)) (hg_int (-a) ((2 * (M : ℝ) + 1) * π))
  have hcut2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-a) (a - 2 * b)) (hg_int (a - 2 * b) ((2 * (M : ℝ) + 1) * π))
  have hrestrict : ∫ x in (-(2 * (M : ℝ) + 1) * π)..((2 * (M : ℝ) + 1) * π), g x =
      ∫ x in (-a)..(a - 2 * b), g x := by
    linarith
  rw [hrestrict]
  -- Shift `x = t - b` so `[-a, a - 2b]` becomes `[-(a - b), a - b]`
  have hsub : ∫ t in (-(a - b))..(a - b), g (t - b) = ∫ x in (-a)..(a - 2 * b), g x := by
    have := intervalIntegral.integral_comp_sub_right g b (a := -(a - b)) (b := a - b)
    have h1 : -(a - b) - b = -a := by ring
    have h2 : a - b - b = a - 2 * b := by ring
    rwa [h1, h2] at this
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  have hle : -(a - b) ≤ a - b := by linarith
  rw [uIoc_of_le hle]
  have hmeas : MeasurableSet (Ioo (-(a - b)) (a - b)) := measurableSet_Ioo
  have hae : ∀ᵐ t ∂volume, t ∈ Ioc (-(a - b)) (a - b) → t ∈ Ioo (-(a - b)) (a - b) := by
    have hne : ∀ᵐ t ∂volume, t ≠ a - b := by
      simp [ae_iff]
    filter_upwards [hne] with t htn ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 htn⟩
  filter_upwards [hae] with t ht hmem
  have htoo := ht hmem
  unfold g F_q psi_q
  have h1 : |t - b| < a := by rw [abs_lt]; constructor <;> linarith [htoo.1, htoo.2]
  have h2 : |t - b + 2 * b| < a := by rw [abs_lt]; constructor <;> linarith [htoo.1, htoo.2]
  rw [ite_eq_left ⟨h1, h2⟩, show t - b + 2 * b = t + b by ring]
  ring

/-! ### Section 4: Phase derivative, monotone substitution, and Riemann–Lebesgue dephasing -/

/-- The pair phase `ψ_q(t)` is an even function of `t`. -/
lemma psi_q_neg (a b t : ℝ) : psi_q a b (-t) = psi_q a b t := by
  unfold psi_q kBand
  have h1 : (-t - b) / a = -((t + b) / a) := by ring
  have h2 : (-t + b) / a = -((t - b) / a) := by ring
  rw [h1, h2, Real.arccos_neg, Real.arccos_neg]
  ring

/-- Derivative of `ψ_q(t)` on `(-(a - b), a - b)`: `ψ_q'(t) = 1/d(t + b) - 1/d(t - b)`. -/
lemma hasDerivAt_psi_q {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| < a - b) :
    HasDerivAt (psi_q a b) ((dBand a (t + b))⁻¹ - (dBand a (t - b))⁻¹) t := by
  have hxm : |t - b| < a := by rw [abs_lt] at ht ⊢; constructor <;> linarith
  have hxp : |t + b| < a := by rw [abs_lt] at ht ⊢; constructor <;> linarith
  have hdiv_lt : ∀ x : ℝ, |x| < a → x / a ≠ -1 ∧ x / a ≠ 1 := by
    intro x hx
    have hlt := abs_lt.mp hx
    constructor
    · intro heq; have := (div_eq_iff ha.ne').mp heq; linarith
    · intro heq; have := (div_eq_iff ha.ne').mp heq; linarith
  have hsqrt_scale : ∀ x : ℝ, |x| < a →
      a * Real.sqrt (1 - (x / a) ^ 2) = dBand a x := by
    intro x hx
    unfold dBand
    have h1 : a * Real.sqrt (1 - (x / a) ^ 2) = Real.sqrt (a ^ 2) * Real.sqrt (1 - (x / a) ^ 2) := by
      rw [Real.sqrt_sq ha.le]
    rw [h1, ← Real.sqrt_mul (sq_nonneg a)]
    congr 1
    have hane : a ≠ 0 := ha.ne'
    field_simp
  have hd_term : ∀ c : ℝ, |t + c| < a →
      HasDerivAt (fun s => kBand a (s + c)) (-(dBand a (t + c))⁻¹) t := by
    intro c hc
    obtain ⟨hn1, h1⟩ := hdiv_lt (t + c) hc
    have hlin : HasDerivAt (fun s => (s + c) / a) (1 / a) t := by
      simpa using ((hasDerivAt_id' t).add_const c).div_const a
    have harc : HasDerivAt (fun s => kBand a (s + c))
        (-(1 / Real.sqrt (1 - ((t + c) / a) ^ 2)) * (1 / a)) t :=
      (Real.hasDerivAt_arccos hn1 h1).comp t hlin
    have hval : -(1 / Real.sqrt (1 - ((t + c) / a) ^ 2)) * (1 / a) = -(dBand a (t + c))⁻¹ := by
      have hsc := hsqrt_scale (t + c) hc
      have hdp := (dBand_pos hc).ne'
      have hsqp : Real.sqrt (1 - ((t + c) / a) ^ 2) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsc; exact hdp hsc.symm
      have hane : a ≠ 0 := ha.ne'
      rw [← hsc]
      field_simp
    rwa [hval] at harc
  have h1 : HasDerivAt (fun s => kBand a (s - b)) (-(dBand a (t - b))⁻¹) t := by
    simpa [sub_eq_add_neg] using hd_term (-b) (by simpa [sub_eq_add_neg] using hxm)
  have h2 : HasDerivAt (fun s => kBand a (s + b)) (-(dBand a (t + b))⁻¹) t :=
    hd_term b hxp
  have hsub := h1.sub h2
  have hfun : (fun s => kBand a (s - b)) - (fun s => kBand a (s + b)) = psi_q a b := rfl
  rw [hfun] at hsub
  have hval : -(dBand a (t - b))⁻¹ - -(dBand a (t + b))⁻¹ = (dBand a (t + b))⁻¹ - (dBand a (t - b))⁻¹ := by
    ring
  rwa [hval] at hsub

/-- `ψ_q'(t) > 0` for `t ∈ (0, a - b)`. -/
lemma psi_q_deriv_pos {a b t : ℝ} (hb : 0 < b) (ht1 : 0 < t) (ht2 : t < a - b) :
    0 < (dBand a (t + b))⁻¹ - (dBand a (t - b))⁻¹ := by
  have hxm : |t - b| < a := by rw [abs_lt]; constructor <;> linarith
  have hxp : |t + b| < a := by rw [abs_lt]; constructor <;> linarith
  have hdm : 0 < dBand a (t - b) := dBand_pos hxm
  have hdp : 0 < dBand a (t + b) := dBand_pos hxp
  have hlt : dBand a (t + b) < dBand a (t - b) := by
    unfold dBand
    apply Real.sqrt_lt_sqrt (by nlinarith [sq_abs (t + b), abs_lt.mp hxp])
    nlinarith
  have := inv_strictAnti₀ hdp hlt
  linarith

/-- `ψ_q'(t) < 0` for `t ∈ (-(a - b), 0)`. -/
lemma psi_q_deriv_neg {a b t : ℝ} (hb : 0 < b) (ht1 : -(a - b) < t) (ht2 : t < 0) :
    (dBand a (t + b))⁻¹ - (dBand a (t - b))⁻¹ < 0 := by
  have hpos := psi_q_deriv_pos (a := a) hb (neg_pos.mpr ht2) (by linarith)
  have hd1 : dBand a (-t + b) = dBand a (t - b) := by unfold dBand; congr 1; ring
  have hd2 : dBand a (-t - b) = dBand a (t + b) := by unfold dBand; congr 1; ring
  rw [hd1, hd2] at hpos
  linarith

/-- On `(-(a - b), a - b)`, `ψ_q'(t) = 0` if and only if `t = 0`. -/
theorem psi_q_deriv_eq_zero_iff {a b t : ℝ} (hb : 0 < b) (ht : |t| < a - b) :
    (dBand a (t + b))⁻¹ - (dBand a (t - b))⁻¹ = 0 ↔ t = 0 := by
  constructor
  · intro h0
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact absurd h0 (psi_q_deriv_neg hb (abs_lt.mp ht).1 hlt).ne
    · rfl
    · exact absurd h0 (psi_q_deriv_pos hb hgt (abs_lt.mp ht).2).ne'
  · rintro rfl
    have : dBand a (0 + b) = dBand a (0 - b) := by unfold dBand; congr 1; ring
    rw [this, sub_self]

/-- `ψ_q` is continuous on `ℝ` and strictly increasing on `[0, a - b]`. -/
lemma continuous_psi_q (a b : ℝ) : Continuous (psi_q a b) := by
  unfold psi_q kBand; fun_prop

lemma strictMonoOn_psi_q_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    StrictMonoOn (psi_q a b) (Icc 0 (a - b)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (a - b))
  · exact (continuous_psi_q a b).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hta : |t| < a - b := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [(hasDerivAt_psi_q ha hb hta).deriv]
    exact psi_q_deriv_pos hb ht.1 ht.2

/-- Change of variables `u = ψ_q(t)` on `[0, a - b]`: for any bounded measurable `H`,
there is an `L^1` density `ρ` on `[ψ_q 0, ψ_q (a - b)]` such that
`∫_0^{a-b} H(t) cos(L ψ_q(t)) dt = ∫_{ψ_q 0}^{ψ_q(a-b)} ρ(u) cos(L u) du` for all `L : ℝ`. -/
theorem change_of_variables_psi_q {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {H : ℝ → ℝ} (hH_meas : Measurable H) {M : ℝ} (hH_bdd : ∀ t ∈ Ioo 0 (a - b), |H t| ≤ M) :
    ∃ ρ : ℝ → ℝ,
      IntervalIntegrable ρ volume (psi_q a b 0) (psi_q a b (a - b)) ∧
      ∀ L : ℝ, ∫ t in (0 : ℝ)..(a - b), H t * Real.cos (L * psi_q a b t) =
        ∫ u in (psi_q a b 0)..(psi_q a b (a - b)), ρ u * Real.cos (L * u) := by
  have hδ : 0 < a - b := sub_pos.mpr hba
  set ψ := psi_q a b
  set ψ' : ℝ → ℝ := fun t => (dBand a (t + b))⁻¹ - (dBand a (t - b))⁻¹
  set u0 := ψ 0
  set u1 := ψ (a - b)
  have hmono : StrictMonoOn ψ (Icc 0 (a - b)) := strictMonoOn_psi_q_right ha hb hba
  have hu01 : u0 < u1 := hmono (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le) hδ
  -- Construct continuous inverse `φ : [u0, u1] → [0, a - b]` via `Function.invFunOn`
  let φ : ℝ → ℝ := Function.invFunOn ψ (Icc 0 (a - b))
  have hsurj : Icc u0 u1 ⊆ ψ '' Icc 0 (a - b) :=
    intermediate_value_Icc hδ.le (continuous_psi_q a b).continuousOn
  have hφ_right : ∀ u ∈ Icc u0 u1, φ u ∈ Icc 0 (a - b) ∧ ψ (φ u) = u := by
    intro u hu
    have hmem : u ∈ ψ '' Icc 0 (a - b) := hsurj hu
    exact ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩
  have hφ_left : ∀ t ∈ Icc 0 (a - b), φ (ψ t) = t := by
    intro t ht
    have hmem : ψ t ∈ Icc u0 u1 :=
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hδ.le) ht ht.1,
       hmono.monotoneOn ht (right_mem_Icc.mpr hδ.le) ht.2⟩
    have h1 := hφ_right (ψ t) hmem
    exact hmono.injOn h1.1 ht h1.2
  let ρ : ℝ → ℝ := fun u => if u ∈ Ioo u0 u1 then H (φ u) / ψ' (φ u) else 0
  have hψ_cont : ContinuousOn ψ (uIcc 0 (a - b)) := (continuous_psi_q a b).continuousOn
  have hψ_deriv : ∀ t ∈ Ioo (min 0 (a - b)) (max 0 (a - b)), HasDerivAt ψ (ψ' t) t := by
    intro t ht
    rw [min_eq_left hδ.le, max_eq_right hδ.le] at ht
    exact hasDerivAt_psi_q ha hb (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
  have hψ_nonneg : ∀ t ∈ Ioo (min 0 (a - b)) (max 0 (a - b)), 0 ≤ ψ' t := by
    intro t ht
    rw [min_eq_left hδ.le, max_eq_right hδ.le] at ht
    exact (psi_q_deriv_pos hb ht.1 ht.2).le
  -- Key identity on `(0, a - b)`: `ρ (ψ t) * ψ' t = H t`
  have hcomp_eq : ∀ t ∈ Ioo 0 (a - b), ρ (ψ t) * ψ' t = H t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 (a - b) := Ioo_subset_Icc_self ht
    have hu_ioo : ψ t ∈ Ioo u0 u1 :=
      ⟨hmono (left_mem_Icc.mpr hδ.le) ht_icc ht.1, hmono ht_icc (right_mem_Icc.mpr hδ.le) ht.2⟩
    have hψ'_pos : 0 < ψ' t := psi_q_deriv_pos hb ht.1 ht.2
    dsimp only [ρ]
    rw [ite_eq_left hu_ioo, hφ_left t ht_icc, div_mul_cancel₀ _ hψ'_pos.ne']
  -- Step 1: `ρ` is `IntervalIntegrable` on `[u0, u1]` via `integrable_comp_mul_deriv_iff_of_deriv_nonneg`
  have hH_int : IntervalIntegrable H volume 0 (a - b) := by
    refine (intervalIntegrable_const (c := max M 0)).mono_fun' hH_meas.aestronglyMeasurable ?_
    rw [uIoc_of_le hδ.le]
    have hae : ∀ᵐ t ∂volume, t ≠ a - b := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with t hne ht
    rw [Real.norm_eq_abs]
    exact (hH_bdd t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).trans (le_max_left M 0)
  have hcomp_int : IntervalIntegrable (fun t => (ρ ∘ ψ) t * ψ' t) volume 0 (a - b) := by
    refine hH_int.congr_ae ?_
    rw [uIoc_of_le hδ.le]
    have hae : ∀ᵐ t ∂volume, t ≠ a - b := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with t hne ht
    exact (hcomp_eq t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).symm
  have hρ_int : IntervalIntegrable ρ volume u0 u1 :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hψ_cont hψ_deriv hψ_nonneg).mp
      hcomp_int
  refine ⟨ρ, hρ_int, ?_⟩
  -- Step 2: For every `L : ℝ`, apply `integral_comp_mul_deriv_of_deriv_nonneg` to `u ↦ ρ u * cos(L u)`
  intro L
  have hEq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun u => ρ u * Real.cos (L * u)) hψ_cont hψ_deriv hψ_nonneg
  rw [← hEq]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hδ.le]
  have hae : ∀ᵐ t ∂volume, t ≠ a - b := by simp [ae_iff]
  filter_upwards [hae] with t hne ht
  have htoo : t ∈ Ioo 0 (a - b) := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  dsimp only [Function.comp_apply]
  rw [mul_right_comm, hcomp_eq t htoo]

/-- Riemann–Lebesgue cosine lemma on a finite interval `[u0, u1]` via Mathlib's
`Real.tendsto_integral_exp_smul_cocompact`. -/
theorem tendsto_integral_cos_mul_zero {u0 u1 : ℝ} (hu : u0 ≤ u1)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume u0 u1) :
    Tendsto (fun L : ℕ => ∫ u in u0..u1, ρ u * Real.cos ((L : ℝ) * u)) atTop (𝓝 0) := by
  let f : ℝ → ℂ := Set.indicator (Ioc u0 u1) (fun u => (ρ u : ℂ))
  have hRL : Tendsto (fun w : ℝ => ∫ u : ℝ, Real.fourierChar (-(u * w)) • f u) (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_integral_exp_smul_cocompact f
  have hdiv : Tendsto (fun L : ℕ => (L : ℝ) / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  have hre : Tendsto (fun L : ℕ => (∫ u : ℝ, Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) • f u).re)
      atTop (𝓝 (0 : ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hRL.comp hdiv)
  simp only [Complex.zero_re] at hre
  refine hre.congr fun L => ?_
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn (fun u => (ρ u : ℂ)) (Ioc u0 u1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hρ |>.ofReal
    exact (integrable_indicator_iff measurableSet_Ioc).mpr h1
  have hsmul_int : Integrable (fun u : ℝ => Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) • f u) volume := by
    have hsmul_eq : (fun u : ℝ => Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) • f u) =
        (fun u : ℝ => ((Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) : Circle) : ℂ) * f u) := by
      ext u; rfl
    rw [hsmul_eq]
    have hcont : Continuous (fun u : ℝ => ((Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) : Circle) : ℂ)) :=
      continuous_subtypeVal.comp (by fun_prop)
    exact hf_int.bdd_mul (c := (1 : ℝ)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun u => by simp [Circle.norm_coe])
  have hre_comm : (∫ u : ℝ, Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) • f u).re =
      ∫ u : ℝ, (Real.fourierChar (-(u * ((L : ℝ) / (2 * π)))) • f u).re := by
    exact (Complex.reCLM.integral_comp_comm hsmul_int).symm
  rw [hre_comm, intervalIntegral.integral_of_le hu,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hmem : u ∈ Ioc u0 u1
  · simp only [Set.indicator_of_mem hmem, f, Circle.smul_def, Real.fourierChar_apply]
    have harg : (2 * π * -(u * ((L : ℝ) / (2 * π))) : ℝ) = -((L : ℝ) * u) := by
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [harg, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  · simp [Set.indicator_of_notMem hmem, f]

/-- **Dephasing of distinct channels**: for every overlapping pair `q ∈ pairIndices a`,
`C_q(L) → 0` as `L → ∞`. -/
theorem tendsto_C_q_zero {a : ℝ} (data : ResolventBoundaryData a)
    {q : ℕ} (hq : q ∈ pairIndices a) :
    Tendsto (fun L : ℕ => C_q a data.D_a q L) atTop (𝓝 0) := by
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hba : π * (q : ℝ) < a := (Finset.mem_filter.mp hq).2
  set b := π * (q : ℝ)
  have hb : 0 < b := mul_pos Real.pi_pos (by exact_mod_cast hq1)
  have hδ : 0 < a - b := sub_pos.mpr hba
  -- Fold `(-(a - b), a - b)` onto `(0, a - b)` using evenness of `ψ_q`
  let H : ℝ → ℝ := fun t => F_q a data.D_a b t + F_q a data.D_a b (-t)
  have hH_meas : Measurable H := by
    unfold H F_q weightW dBand
    have hD := data.D_a_measurable
    fun_prop
  have hH_bdd : ∀ t ∈ Ioo 0 (a - b), |H t| ≤ 1 / 2 := by
    intro t ht
    have ht1 : |t| < a - b := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have ht2 : |-t| < a - b := by rwa [abs_neg]
    have h1 := F_q_le_quarter data hq1 ht1
    have h2 := F_q_le_quarter data hq1 ht2
    have hnn : 0 ≤ H t := add_nonneg (F_q_nonneg _ _ _) (F_q_nonneg _ _ _)
    rw [abs_of_nonneg hnn]
    linarith
  obtain ⟨ρ, hρ_int, hρ_eq⟩ := change_of_variables_psi_q data.ha hb hba hH_meas hH_bdd
  have hmono := strictMonoOn_psi_q_right data.ha hb hba
  have hu01 : psi_q a b 0 ≤ psi_q a b (a - b) :=
    hmono.monotoneOn (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le) hδ.le
  have hRL := (tendsto_integral_cos_mul_zero hu01 hρ_int).const_mul (π⁻¹)
  simp only [mul_zero] at hRL
  refine hRL.congr fun L => ?_
  unfold C_q
  dsimp only
  congr 1
  rw [← hρ_eq (L : ℝ)]
  -- Split `∫_{-(a-b)}^{a-b} = ∫_{-(a-b)}^0 + ∫_0^{a-b}` and reflect the left half
  have hF_int : ∀ u v : ℝ, -(a - b) ≤ u → u ≤ v → v ≤ a - b →
      IntervalIntegrable (fun t => F_q a data.D_a b t * Real.cos ((L : ℝ) * psi_q a b t))
        volume u v := by
    intro u v hu huv hv
    refine (intervalIntegrable_const (c := (1 / 4 : ℝ))).mono_fun' ?_ ?_
    · unfold F_q weightW dBand psi_q kBand
      have hD := data.D_a_measurable
      fun_prop
    · rw [uIoc_of_le huv]
      have hae : ∀ᵐ t ∂volume, t ≠ a - b := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with t hne ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F_q_nonneg _ _ _)]
      have htab : |t| < a - b := abs_lt.mpr ⟨lt_of_le_of_lt hu ht.1, lt_of_le_of_ne (ht.2.trans hv) hne⟩
      calc
        F_q a data.D_a b t * |Real.cos ((L : ℝ) * psi_q a b t)|
          ≤ F_q a data.D_a b t * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (F_q_nonneg _ _ _)
        _ ≤ 1 / 4 := by linarith [F_q_le_quarter data hq1 htab]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF_int (-(a - b)) 0 le_rfl (by linarith) hδ.le)
    (hF_int 0 (a - b) (by linarith) hδ.le le_rfl)
  rw [← hsplit]
  have hrefl : ∫ t in (-(a - b))..(0 : ℝ), F_q a data.D_a b t * Real.cos ((L : ℝ) * psi_q a b t) =
      ∫ t in (0 : ℝ)..(a - b), F_q a data.D_a b (-t) * Real.cos ((L : ℝ) * psi_q a b t) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t => F_q a data.D_a b t * Real.cos ((L : ℝ) * psi_q a b t)) (a := 0) (b := a - b)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [psi_q_neg]
  have hFneg_int : IntervalIntegrable
      (fun t => F_q a data.D_a b (-t) * Real.cos ((L : ℝ) * psi_q a b t)) volume 0 (a - b) := by
    refine (intervalIntegrable_const (c := (1 / 4 : ℝ))).mono_fun' ?_ ?_
    · unfold F_q weightW dBand psi_q kBand
      have hD := data.D_a_measurable
      fun_prop
    · rw [uIoc_of_le hδ.le]
      have hae : ∀ᵐ t ∂volume, t ≠ a - b := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with t hne ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F_q_nonneg _ _ _)]
      have htab : |-t| < a - b := by
        rw [abs_neg]; exact abs_lt.mpr ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 hne⟩
      calc
        F_q a data.D_a b (-t) * |Real.cos ((L : ℝ) * psi_q a b t)|
          ≤ F_q a data.D_a b (-t) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (F_q_nonneg _ _ _)
        _ ≤ 1 / 4 := by linarith [F_q_le_quarter data hq1 htab]
  rw [hrefl, ← intervalIntegral.integral_add hFneg_int (hF_int 0 (a - b) (by linarith) hδ.le le_rfl)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [H]; ring

/-! ### Section 5: Theorem 7 and the `O_a(L^{-2})` rate for `0 < a ≤ π` -/

/-- Exact decomposition of the open-channel probability into `P_∞(a)` plus `∑_{q ∈ pairIndices a} C_q(L)`. -/
theorem open_channel_prob_eq {a : ℝ} (data : ResolventBoundaryData a) (L : ℕ) :
    (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖O_L a L ω / data.D_a ω‖ ^ 2 =
      P_inf a data.D_a + ∑ q ∈ pairIndices a, C_q a data.D_a q L := by
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hcongr : ∫ ω in (-π)..π, ‖O_L a L ω / data.D_a ω‖ ^ 2 =
      ∫ ω in (-π)..π, (diagSum a ω / ‖data.D_a ω‖ ^ 2 +
        ∑ q ∈ pairIndices a, (2 * ∑ m ∈ channelFinset a,
          if |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a then
            weightW data.D_a ω *
              Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) /
              (dBand a (xCoord ω m) * dBand a (xCoord ω (m + (q : ℤ))))
          else 0)) := by
    refine intervalIntegral.integral_congr fun ω hω => ?_
    rw [uIcc_of_le hpi] at hω
    rw [norm_O_L_div_sq_eq data L hω, Finset.mul_sum]
  rw [hcongr]
  have hint_q : ∀ q ∈ pairIndices a, IntervalIntegrable (fun ω =>
      2 * ∑ m ∈ channelFinset a,
        if |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a then
          weightW data.D_a ω *
            Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) /
            (dBand a (xCoord ω m) * dBand a (xCoord ω (m + (q : ℤ))))
        else 0) volume (-π) π := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hba : π * (q : ℝ) < a := (Finset.mem_filter.mp hq).2
    refine IntervalIntegrable.const_mul ?_ 2
    refine intervalIntegrable_finset_sum' _ _ fun m _ => ?_
    refine (intervalIntegrable_const (c := (1 / 4 : ℝ))).mono_fun' ?_ ?_
    · have hset : MeasurableSet {ω : ℝ | |xCoord ω m| < a ∧ |xCoord ω (m + (q : ℤ))| < a} := by
        have hm1 : Continuous (fun ω : ℝ => |xCoord ω m|) := by unfold xCoord; fun_prop
        have hm2 : Continuous (fun ω : ℝ => |xCoord ω (m + (q : ℤ))|) := by unfold xCoord; fun_prop
        exact (measurableSet_lt hm1.measurable measurable_const).inter
          (measurableSet_lt hm2.measurable measurable_const)
      refine (Measurable.ite hset ?_ measurable_const).aestronglyMeasurable
      unfold weightW xCoord kBand dBand
      have hD := data.D_a_measurable
      fun_prop
    · refine Eventually.of_forall fun ω => ?_
      dsimp only
      rw [Real.norm_eq_abs]
      split_ifs with h
      · have hW : weightW data.D_a (xCoord ω m) = weightW data.D_a ω := by
          unfold weightW xCoord
          have hper : data.D_a (ω + 2 * π * (m : ℝ)) = data.D_a ω := by
            simpa [zsmul_eq_mul, mul_comm] using data.D_a_periodic.int_mul m ω
          rw [hper]
        have hx2 : xCoord ω (m + (q : ℤ)) = xCoord ω m + 2 * (π * (q : ℝ)) := by
          unfold xCoord; push_cast; ring
        have ht : |xCoord ω m + π * (q : ℝ)| < a - π * (q : ℝ) := by
          obtain ⟨h1, h2⟩ := h
          rw [hx2] at h2
          rw [abs_lt] at h1 h2 ⊢
          constructor <;> linarith
        have hF := F_q_le_quarter data hq1 ht
        have hFnn := F_q_nonneg (a := a) data.D_a (π * (q : ℝ)) (xCoord ω m + π * (q : ℝ))
        have heq : weightW data.D_a ω *
            Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) /
            (dBand a (xCoord ω m) * dBand a (xCoord ω (m + (q : ℤ)))) =
            F_q a data.D_a (π * (q : ℝ)) (xCoord ω m + π * (q : ℝ)) *
              Real.cos ((L : ℝ) * (kBand a (xCoord ω m) - kBand a (xCoord ω (m + (q : ℤ))))) := by
          unfold F_q
          rw [show xCoord ω m + π * (q : ℝ) - π * (q : ℝ) = xCoord ω m by ring,
            show xCoord ω m + π * (q : ℝ) + π * (q : ℝ) = xCoord ω (m + (q : ℤ)) by linarith,
            hW]
          ring
        rw [heq, abs_mul, abs_of_nonneg hFnn]
        calc
          _ ≤ F_q a data.D_a (π * (q : ℝ)) (xCoord ω m + π * (q : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hFnn
          _ ≤ 1 / 4 := by linarith
      · simp
  rw [intervalIntegral.integral_add (intervalIntegrable_diagSum_div data)
      (intervalIntegrable_finset_sum' _ _ hint_q),
    mul_add, intervalIntegral_finset_sum' _ _ hint_q, Finset.mul_sum]
  unfold P_inf
  congr 1
  refine Finset.sum_congr rfl fun q hq => unfold_pair_integral data hq L

/-- **Theorem 7 (p. 10, Eq. (22'))**: For every fixed `a > 0`,
`lim_{L → ∞} P_L(a) = P_∞(a)`. -/
theorem theorem7_large_distance_limit {a : ℝ}
    (data : ResolventBoundaryData a)
    (hedge : EdgePointwiseHyp a data.D_a data.E_L) :
    Tendsto data.P_L atTop (𝓝 (P_inf a data.D_a)) := by
  obtain ⟨C, hC, hdrop⟩ := edge_drop_bound data hedge
  have hsum_zero : Tendsto (fun L : ℕ => ∑ q ∈ pairIndices a, C_q a data.D_a q L) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum' (pairIndices a) _ (fun _ => 0) fun q hq => tendsto_C_q_zero data hq
  have hopen : Tendsto (fun L : ℕ => (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖O_L a L ω / data.D_a ω‖ ^ 2)
      atTop (𝓝 (P_inf a data.D_a)) := by
    simp_rw [open_channel_prob_eq data]
    simpa using tendsto_const_nhds.add hsum_zero
  have herr_zero : Tendsto (fun L : ℕ => C / (L : ℝ) ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun L : ℕ => (L : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hpow
  have hdiff_zero : Tendsto (fun L : ℕ =>
      data.P_L L - (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖O_L a L ω / data.D_a ω‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [eventually_ge_atTop 1] with L hL
    simpa [Real.norm_eq_abs] using hdrop L hL
  have hcomb := hopen.add hdiff_zero
  simp only [add_zero] at hcomb
  exact hcomb.congr fun L => by ring

/-- **Consequence below threshold (p. 10)**: For `0 < a ≤ π`, no distinct open channels overlap,
so only the evanescent correction remains and `|P_L(a) - P_∞(a)| ≤ C_a / L^2`. -/
theorem theorem7_below_threshold_rate {a : ℝ} (ha_le : a ≤ π)
    (data : ResolventBoundaryData a)
    (hedge : EdgePointwiseHyp a data.D_a data.E_L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      |data.P_L L - P_inf a data.D_a| ≤ C / (L : ℝ) ^ 2 := by
  obtain ⟨C, hC, hdrop⟩ := edge_drop_bound data hedge
  refine ⟨C, hC, ?_⟩
  intro L hL
  have hopen := open_channel_prob_eq data L
  rw [pairIndices_empty_of_le_pi ha_le, Finset.sum_empty, add_zero] at hopen
  rw [← hopen]
  exact hdrop L hL

end QD.LargeL
