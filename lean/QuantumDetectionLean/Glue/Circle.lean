module
public import QuantumDetectionLean.Glue.Radial
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory

lemma shifted_gap {t : ℝ} (ht : |t| ≤ π) (m : ℤ) :
    |t| ≤ |t+2*π*m| := by
  rcases lt_trichotomy m 0 with h|h|h
  · have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hπ := Real.pi_pos
    exact le_trans ht (le_abs.mpr (.inr (by nlinarith [(abs_le.mp ht).2])))
  · simp [h]
  · have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hπ := Real.pi_pos
    exact le_trans ht (le_abs.mpr (.inl (by nlinarith [(abs_le.mp ht).1])))

lemma no_collision (p : ℕ) {e t : ℝ} (ht : |t| ≤ π) (he : |e| < π)
    (hne : |t| ≠ |e|) (m : ℤ) :
    |thresholdA p+t+2*π*m| ≠ thresholdA p+e := by
  have aux (n : ℤ) : |t+2*π*n| ≠ |e| := by
    intro h
    by_cases hn : n = 0
    · simp [hn,hne] at h
    have hπ := Real.pi_pos
    have hu := abs_lt.mp (h.trans_lt he)
    rcases lt_or_gt_of_ne hn with hl|hr
    · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [(abs_le.mp ht).2]
    · have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [(abs_le.mp ht).1]
  intro h
  rcases le_total 0 (thresholdA p+t+2*π*m) with hx|hx
  · rw [abs_of_nonneg hx] at h
    exact aux m (congrArg abs (by linarith))
  · rw [abs_of_nonpos hx] at h
    apply aux (m+p)
    rw [abs_eq_abs]
    right
    unfold thresholdA at h
    push_cast; linarith

lemma ends (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (ha : 0 < thresholdA p+e) (he : |e| < π) :
    boundary p L e (-π) = boundary p L e π := by
  have hm := no_collision p (t := -π) (by simp) he (by simp [he.ne'])
  have hp := no_collision p (t := π) (by simp) he (by simp [he.ne'])
  have eq (ξ : ℝ) : exp (-(ξ:ℂ)-I*↑(thresholdA p-π:ℝ)) =
      exp (-(ξ:ℂ)-I*↑(thresholdA p+π:ℝ)) := by
    rw [show -(ξ:ℂ)-I*↑(thresholdA p-π:ℝ) = -(ξ:ℂ)-I*↑(thresholdA p+π:ℝ)+2*π*I by
      push_cast; ring,exp_add,exp_two_pi_mul_I,mul_one]
  rw [off (by simp [he.ne'] : |-π| ≠ |e|),
    off (by simp [he.ne'] : |π| ≠ |e|)]
  congr 1
  · apply tendsto_nhds_unique (tendsto_G_L_boundary ha hL hm)
    simpa only [← sub_eq_add_neg,eq] using tendsto_G_L_boundary ha hL hp
  · apply tendsto_nhds_unique (tendsto_G_zero_boundary ha hm)
    simpa only [← sub_eq_add_neg,eq] using tendsto_G_zero_boundary ha hp

def wrap (F : ℝ → ℂ) (t : ℝ) := AddCircle.liftIoc (2*π) (-π) F (t : Model.Circle)

lemma wrap_periodic (F : ℝ → ℂ) : Function.Periodic (wrap F) (2*π) := by
  intro t
  rw [wrap,wrap,AddCircle.coe_add_period]

lemma wrap_eq {F : ℝ → ℂ} {t : ℝ} (ht : t ∈ Ioc (-π) π) : wrap F t = F t :=
  AddCircle.liftIoc_coe_apply (by rwa [show -π + 2*π = π by ring])

lemma wrap_germ (F : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (-π) π) :
    wrap F =ᶠ[𝓝 t] F := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using wrap_eq (Ioo_subset_Ioc_self hx)

lemma wrap_cont {F : ℝ → ℂ} (he : F (-π) = F π) (hc : ContinuousOn F (Icc (-π) π)) :
    Continuous (wrap F) := by
  have h := AddCircle.liftIoc_continuous (p := 2*π) (a := -π) (f := F)
    (by rwa [show -π + 2*π = π by ring]) (by rwa [show -π + 2*π = π by ring])
  exact h.comp (by fun_prop : Continuous (fun t : ℝ => (t : Model.Circle)))

lemma coeff_wrap (F : ℝ → ℂ) (n : ℤ) : fourierCoeffNeg (wrap F) n = fourierCoeffNeg F n := by
  rw [fourierCoeffNeg,fourierCoeffNeg,intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    intervalIntegral.integral_of_le neg_pi_lt_pi.le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [wrap_eq ht]

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
include hp hL in
lemma critical_smooth {t : ℝ} (ht : 0 < |t|) (ht' : |t| ≤ π) :
    ContDiffAt ℝ 2 (boundary p L 0) t := by
  let S := mkSeparated p L hp hL
  have hn : S.den (0,t) ≠ 0 := by
    intro hh
    have := S.lower t ht ht'
    rw [hh,zero_re] at this
    norm_num at this
  have hf := divN (S.numAnalytic t ht ht').contDiffAt (S.denAnalytic t ht ht').contDiffAt hn
  apply (hf.comp t (by fun_prop : ContDiffAt ℝ 2 (fun r : ℝ => ((0:ℝ),r)) t)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with r hr
  exact off (by rw [abs_zero]; exact hr.ne')

def arc (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) (τ x : ℝ) :=
  if x < 0 then (mkChannels p L hp hL).J τ (x,0) else boundary p L 0 (τ*x^2)

lemma arc_smooth {τ x : ℝ} (ht : |τ| = 1) (hx : x ∈ Icc 0 (√π)) :
    ContDiffAt ℝ 2 (arc p L hp hL τ) x := by
  rcases hx.1.eq_or_lt with h|h
  · subst x
    have hj := (mkChannels p L hp hL).J_smooth τ 0 (by constructor <;> norm_num)
    apply (hj.comp (f := fun x : ℝ => (x,(0:ℝ))) 0 (by fun_prop : ContDiffAt ℝ 2 (fun x : ℝ => (x,(0:ℝ))) 0)).congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.pow 2).eventually
      (gt_mem_nhds (show id (0:ℝ)^2 < π/4 by simp; positivity))] with x hx
    unfold arc
    split
    · rfl
    · rename_i hn
      change x^2 < π/4 at hx
      rw [critical hp hL ht (sq_nonneg _) hx,Real.sqrt_sq (not_lt.mp hn)]
      rfl
  · have he : |τ*x^2| = x^2 := by rw [abs_mul,ht,one_mul,abs_of_nonneg (sq_nonneg _)]
    have hh := critical_smooth hp hL (t := τ*x^2) (by rw [he]; positivity) (by
      rw [he]; exact (Real.le_sqrt hx.1 Real.pi_pos.le).mp hx.2)
    apply (hh.comp x (by fun_prop : ContDiffAt ℝ 2 (fun r : ℝ => τ*r^2) x)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact ite_eq_right (not_lt_of_ge hy.le)

include hp hL in
lemma arc_bound {τ : ℝ} (ht : |τ| = 1) :
    ContinuousOn (fun r => boundary p L 0 (τ*r)) (Icc 0 π) ∧
    ∃ B M : ℝ, IntBound (fun r => boundary p L 0 (τ*r)) 0 π B M := by
  let f := arc p L hp hL τ
  have hc : ContinuousOn f (Icc 0 (√π)) := fun x hx =>
    (arc_smooth hp hL ht hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv f) (Icc 0 (√π)) := fun x hx =>
    ((arc_smooth hp hL ht hx).derivWithin (m := 1) (by decide)).continuousAt.continuousWithinAt
  have he (r : ℝ) (hr : r ∈ Icc 0 π) : boundary p L 0 (τ*r) = f (√r) := by
    simp [f,arc,Real.sq_sqrt hr.1,not_lt.mpr (Real.sqrt_nonneg _)]
  constructor
  · exact (hc.comp (Real.continuous_sqrt.continuousOn (s := Icc 0 π)) (fun r hr =>
      ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt hr.2⟩)).congr he
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  have hb := BoundOn.of_sqrt (f := f) (Real.sqrt_nonneg π) (B := B) (D := D) fun x hx =>
    ⟨(arc_smooth hp hL ht hx).differentiableAt (by decide),hB _ hx,hD _ hx⟩
  rw [Real.sq_sqrt Real.pi_pos.le] at hb
  exact ⟨_,_,(BoundOn.congr_Icc Real.pi_pos.le hb he).toIntBound⟩

include hp hL in
lemma critical_reg : ContinuousOn (boundary p L 0) (Icc (-π) π) ∧
    IntervalIntegrable (deriv (boundary p L 0)) volume (-π) π := by
  obtain ⟨hr,B,M,hb⟩ := arc_bound hp hL (by simp : |(1:ℝ)|=1)
  obtain ⟨hl,B',M',hb'⟩ := arc_bound hp hL (by norm_num : |(-1:ℝ)|=1)
  simp only [one_mul] at hr hb
  simp only [neg_one_mul] at hl hb'
  have hl' : ContinuousOn (boundary p L 0) (Icc (-π) 0) := by
    have := hl.comp (f := fun x : ℝ => -x) continuous_neg.continuousOn
      (show MapsTo (fun x : ℝ => -x) (Icc (-π) 0) (Icc 0 π) from
        fun x hx => ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    simpa [Function.comp_def] using this
  have h := (IntBound.reflect Real.pi_pos.le hb').trans (by linarith [Real.pi_pos]) Real.pi_pos.le hb
  refine ⟨?_,?_⟩
  · rw [← Icc_union_Icc_eq_Icc (by linarith [Real.pi_pos] : -π ≤ 0) Real.pi_pos.le]
    exact hl'.union_of_isClosed hr isClosed_Icc isClosed_Icc
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mp h.int).mono'
        (measurable_deriv _).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl))

lemma wrap_deriv_int {F : ℝ → ℂ} (h : IntervalIntegrable (deriv F) volume (-π) π) :
    IntervalIntegrable (deriv (wrap F)) volume (-π) π := by
  apply h.congr_ae
  filter_upwards [ae_Ioo_of_uIoc neg_pi_lt_pi.le] with t ht using (wrap_germ F ht).deriv_eq.symm

include hp hL in
theorem critical_finite : Summable (fun n : ℕ =>
    ((n:ℝ)+1)*‖phi (thresholdA p) L (n+1)‖^2) := by
  have ha : 0 < thresholdA p + 0 := by simpa using thresholdA_pos hp
  let F := wrap (boundary p L 0)
  have hc : Continuous F := wrap_cont (ends p hL ha (by simpa using Real.pi_pos)) (critical_reg hp hL).1
  have hi : IntervalIntegrable (deriv F) volume (-π) π := wrap_deriv_int (critical_reg hp hL).2
  have hd : ∀ t ∈ Ioo (-π) π, t ∉ ({0} : Finset ℝ) → DifferentiableAt ℝ F t := by
    intro t ht hn
    simp only [Finset.mem_singleton] at hn
    exact ((critical_smooth hp hL (abs_pos.mpr hn)
      (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)).differentiableAt (by decide)).congr_of_eventuallyEq
        (wrap_germ _ ht)
  have hf := ftc_prefix_of_piecewise_deriv neg_pi_lt_pi.le {0} hc.continuousOn hd hi
  have he (k : ℤ) : fourierCoeffNeg F k = modes (amp p L 0) k :=
    (coeff_wrap _ _).trans (boundary_coeff p hL ha k)
  have ho : ∀ n : ℤ, n < 0 → fourierCoeffNeg F n = 0 := by
    intro n hn
    rw [he,modes,ite_eq_right hn.not_ge]
  refine (area_identity (wrap_periodic _) hc hi hf ho).summable.congr fun n => ?_
  rw [he,modes,ite_eq_left (by omega),amp_norm]
  simp
