module
public import QuantumDetectionLean.StationaryPhase.Channel
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

variable {a b : ℝ} {W : ℝ → ℝ}

/-- The two signs are independent; their limiting values need not agree. -/
theorem folded_quotient (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W)
    (hz : W (-b) = 0) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), F a b W (σ*t) / velocity a b t = A (√t) := by
  obtain ⟨q,hq,he⟩ := hw (-b) σ
  have hh : AnalyticAt ℝ (fun x : ℝ => width a b (x^2)) 0 :=
    (width_analytic hb ha).comp_of_eq (analyticAt_id.pow 2) (by simp)
  refine ⟨_, hq.mul hh, ?_⟩
  filter_upwards [he.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr ha))] with t ht ht₀ ht'
  have hi : t ∈ Ioo 0 (a-b) := ⟨ht₀,ht'⟩
  have e := (channel_side hb ha hw σ hs).identity t hi
  rw [ht, hz, zero_add] at e
  have hv := (channel_phase hb ha).pos t hi
  simp only [Pi.mul_apply, Real.sq_sqrt hi.1.le]
  rw [div_eq_iff hv.ne']
  apply mul_left_cancel₀ hi.1.ne'
  linear_combination e

lemma sqrt_expansion_derivative {A : ℝ → ℝ} (h : AnalyticAt ℝ A 0) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (deriv (fun t => A (√t))) (Ioo 0 r) := by
  have ht : Tendsto Real.sqrt (𝓝 (0:ℝ)) (𝓝 0) := by simpa using continuous_sqrt.tendsto 0
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ht.eventually h.eventually_analyticAt)
  have he (t : ℝ) (ht : t ∈ Icc 0 (r/2)) : AnalyticAt ℝ A (√t) := by
    apply hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  let v (t : ℝ) := 1 / (2 * √t)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (r/2)) : HasDerivAt Real.sqrt (v t) t :=
    Real.hasDerivAt_sqrt ht.1.ne'
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg continuous_sqrt.continuousOn hd
    (by intro t _; unfold v; positivity)
  have hc : ContinuousOn (fun t => deriv A (√t)) (Icc 0 (r/2)) :=
    fun t ht => ((he _ ht).deriv.continuousAt.comp (f := Real.sqrt) continuous_sqrt.continuousAt).continuousWithinAt
  refine ⟨r/2, by positivity, ?_⟩
  have hh := (hi.mono_set Ioo_subset_Ioc_self).continuousOn_mul_of_subset hc
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  refine hh.congr_fun ?_ measurableSet_Ioo
  intro t ht
  exact ((he t (Ioo_subset_Icc_self ht)).differentiableAt.hasDerivAt.comp t (hd t ht)).deriv.symm

theorem folded_derivative (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W)
    (hz : W (-b) = 0) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (deriv (fun t => F a b W (σ*t) / velocity a b t)) (Ioo 0 r) := by
  obtain ⟨A,hA,h⟩ := folded_quotient hb ha hw hz σ hs
  obtain ⟨r,hr,hi⟩ := sqrt_expansion_derivative hA
  obtain ⟨s,hs',he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < s at hs'
  refine ⟨min r s, lt_min hr hs', (hi.mono_set (Ioo_subset_Ioo_right (min_le_left r s))).congr_fun
    ?_ measurableSet_Ioo⟩
  intro t ht
  symm
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans_le (min_le_right r s))] with y hy using he hy

lemma folded_linear_side (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W)
    (hz : W (-b) = 0) (σ : ℝ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), |F a b W (σ*|t|)| ≤ C * |t| := by
  obtain ⟨q,hq,he⟩ := hw (-b) σ
  let f := fun t => q (√|t|) / (d a (σ*|t|-b) * d a (σ*|t|+b))
  have hp := d_pos (a := a) (x := b) (by rwa [abs_of_pos hb])
  have hc : ContinuousAt f 0 := by
    have hc' : ContinuousAt (fun t : ℝ => q (√|t|)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => √|t|) (by simpa using hq.continuousAt) (by fun_prop)
    exact hc'.div (by unfold d; fun_prop) (by simp [hp.ne'])
  have ht : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using continuous_abs.tendsto (0:ℝ),
      Eventually.of_forall abs_nonneg⟩
  refine ⟨|f 0| + 1, ?_⟩
  filter_upwards [ht.eventually he, hc.abs.eventually (gt_mem_nhds (lt_add_one _))] with t ht hl
  have e : F a b W (σ*|t|) = |t| * f t := by
    unfold F f
    rw [sub_eq_neg_add, ht, hz, zero_add, ← mul_div_assoc]
  rw [e, abs_mul, abs_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)

theorem folded_linear (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W)
    (hz : W (-b) = 0) : F a b W =O[𝓝 0] (fun t : ℝ => |t|) := by
  obtain ⟨C,hC⟩ := folded_linear_side hb ha hw hz 1
  obtain ⟨D,hD⟩ := folded_linear_side hb ha hw hz (-1)
  refine isBigO_iff.mpr ⟨max C D,?_⟩
  filter_upwards [hC,hD] with t hc hd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  rcases le_total 0 t with h|h
  · simpa [abs_of_nonneg h] using hc.trans (mul_le_mul_of_nonneg_right (le_max_left C D) (abs_nonneg t))
  · simpa [abs_of_nonpos h] using hd.trans (mul_le_mul_of_nonneg_right (le_max_right C D) (abs_nonneg t))

theorem folded_half (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W)
    (hz : W (-b) = 0) (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
    |∫ t in (0:ℝ)..(a-b), F a b W (σ*t) * cos (L*psi a b t)| ≤ C/L := by
  obtain ⟨C,hC,h⟩ := stationary_half (channel_phase hb ha) (channel_side hb ha hw σ hs)
  exact ⟨C,hC,fun L hL => by simpa [mainTerm,F_zero,hz] using (h L hL).2⟩

#print axioms folded_quotient
#print axioms folded_derivative
#print axioms folded_linear
#print axioms folded_half

