module
public import QuantumDetectionLean.Bessel.Decay
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

lemma integrable_tail {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ} (hp : p < -1)
    (h : f =O[atTop] (fun x : ℝ => x ^ p)) (a : ℝ) : IntegrableOn f (Ioi a) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  obtain ⟨b,hb⟩ := eventually_atTop.1 hC
  let d := max (max a 1) b
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  have ha : a ≤ d := (le_max_left _ _).trans (le_max_left _ _)
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  refine IntegrableOn.union (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  apply ((integrableOn_Ioi_rpow_of_lt hp hd).norm.const_mul C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
    hb x ((le_max_right _ _).trans (le_of_lt (mem_Ioi.mp hx)))

lemma decay_K : K =O[atTop] (fun x : ℝ => x ^ (-(3:ℝ)/2)) := by
  obtain ⟨C,hC,h⟩ := bound_J
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h' : 0 < x := by linarith
  rw [K_eq h'.ne', Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos h',
    abs_of_nonneg (by positivity : 0 ≤ x ^ (-(3:ℝ)/2)),
    show -(3:ℝ)/2 = -1/2 - 1 by norm_num, Real.rpow_sub_one h'.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x hx).2 h'.le

theorem intK (a : ℝ) : IntegrableOn K (Ioi a) := integrable_tail cK (by norm_num) decay_K a

def h₁ (x : ℝ) := ∫ t in Ioi x, K t

theorem h₁_def (x : ℝ) (hx : 0 ≤ x) : h₁ x = ∫ t in Ioi x, J₁ t / t := by
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => K_eq (hx.trans_lt ht).ne'

theorem dh₁_aux (x : ℝ) : HasDerivAt h₁ (-K x) x := by
  have e : h₁ = fun y => h₁ 0 - ∫ t in (0:ℝ)..y, K t := by
    funext y
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (intK 0) (intK y))
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (cK.intervalIntegrable _ _)
    cK.stronglyMeasurable.stronglyMeasurableAtFilter cK.continuousAt).const_sub _

theorem dh₁ {x : ℝ} (hx : 0 < x) : HasDerivAt h₁ (-(J₁ x / x)) x := by
  rw [← K_eq hx.ne']
  exact dh₁_aux x

@[fun_prop] theorem ch₁ : Continuous h₁ :=
  continuous_iff_continuousAt.mpr fun x => (dh₁_aux x).continuousAt

private theorem remainder_bound {C : ℝ} (h : ∀ x : ℝ, 1 ≤ x → |J₀ x| ≤ C * x ^ (-(1:ℝ)/2))
    {x : ℝ} (hx : 1 ≤ x) : |J₀ x / x ^ 2| ≤ C * x ^ (-(5:ℝ)/2) := by
  have xp : 0 < x := by linarith
  rw [abs_div, abs_of_pos (by positivity : 0 < x^2), show -(5:ℝ)/2 = -1/2 - (↑(2:ℕ):ℝ) by norm_num,
    Real.rpow_sub_natCast xp.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x hx) (sq_nonneg _)

lemma intR {x : ℝ} (hx : 1 ≤ x) : IntegrableOn (fun t => J₀ t / t ^ 2) (Ioi x) := by
  obtain ⟨C,_,h⟩ := bound_J
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1)
    (zero_lt_one.trans_le hx)).const_mul C).mono' (cJ₀.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact remainder_bound (fun y hy => (h y hy).1) (hx.trans (le_of_lt ht))

theorem h₁_parts {x : ℝ} (hx : 1 ≤ x) :
    h₁ x = J₀ x / x - ∫ t in Ioi x, J₀ t / t ^ 2 := by
  have hd (t : ℝ) (ht : t ∈ Ici x) :
      HasDerivAt (fun y => -(J₀ y / y)) (K t + J₀ t / t ^ 2) t := by
    have hp := (zero_lt_one.trans_le (hx.trans ht)).ne'
    rw [K_eq hp]
    convert ((dJ₀ t).div (hasDerivAt_id' t) hp).neg using 1
    field_simp
    ring
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((intK x).add (intR hx))
    ((zero_J₀.div_atTop tendsto_id).neg)
  simpa [integral_add (intK x) (intR hx), h₁, ← eq_sub_iff_add_eq] using e

theorem decay_h₁ : h₁ =O[atTop] (fun x : ℝ => x ^ (-(3:ℝ)/2)) := by
  obtain ⟨C,hC,h⟩ := bound_J
  refine isBigO_iff.mpr ⟨2*C, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have xp := zero_lt_one.trans_le hx
  have a : |J₀ x / x| ≤ C * x ^ (-(3:ℝ)/2) := by
    rw [abs_div, abs_of_pos xp, show -(3:ℝ)/2 = -1/2 - 1 by norm_num,
      Real.rpow_sub_one xp.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h x hx).1 xp.le
  have b : |∫ t in Ioi x, J₀ t / t ^ 2| ≤ C * x ^ (-(3:ℝ)/2) := by
    apply (abs_integral_le_integral_abs).trans
    apply (integral_mono_ae (intR hx).abs
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5:ℝ)/2 < -1) xp).const_mul C) ?_).trans
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) xp,
        show -(5:ℝ)/2+1 = -3/2 by norm_num]
      nlinarith [show 0 ≤ C * x ^ (-(3:ℝ)/2) by positivity]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact remainder_bound (fun y hy => (h y hy).1) (hx.trans (le_of_lt ht))
  rw [h₁_parts hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ (-(3:ℝ)/2))]
  exact (abs_sub _ _).trans (by linarith)

theorem inth₁ (a : ℝ) : IntegrableOn h₁ (Ioi a) := integrable_tail ch₁ (by norm_num) decay_h₁ a

#print axioms dh₁
#print axioms decay_h₁

