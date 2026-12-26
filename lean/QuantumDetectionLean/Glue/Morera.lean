module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Complex Filter Set MeasureTheory Metric
open scoped Topology Interval
namespace QD.Glue
set_option maxHeartbeats 800000

/-- Rectangles crossing the real axis can be split into two closed rectangles. -/
lemma glue_holomorphic {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_,hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  have sub (a b : ℝ) (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]]) :
      Rectangle ⟨z.re,a⟩ ⟨w.re,b⟩ ⊆ U :=
    fun _ hx => hzw ⟨hx.1,uIcc_subset_uIcc ha hb hx.2⟩
  have rect (a b : ℝ) (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]])
      (hn : 0 ∉ Ioo (min a b) (max a b)) :=
    integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      ⟨z.re,a⟩ ⟨w.re,b⟩ (hc.mono (sub a b ha hb)) (by
        intro u hu
        have hmem : u ∈ U := sub a b ha hb
          ⟨Ioo_subset_Icc_self hu.1,Ioo_subset_Icc_self hu.2⟩
        exact (hd u hmem (fun he => hn (he ▸ (show u.im ∈ Ioo (min a b) (max a b) from hu.2)))).differentiableWithinAt)
  by_cases h : (0:ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have h0 : (0:ℝ) ∈ [[z.im,w.im]] := Ioo_subset_Icc_self h
    have hh (x : ℝ) (hx : x ∈ [[z.re,w.re]]) (a b : ℝ)
        (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]]) :
        IntervalIntegrable (fun y : ℝ => f (x+y*I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      apply hc.comp (f := fun y : ℝ => (x:ℂ)+y*I) (by fun_prop)
      intro y hy
      apply hzw
      exact ⟨by simpa using hx,by simpa using uIcc_subset_uIcc ha hb hy⟩
    have join (x : ℝ) (hx : x ∈ [[z.re,w.re]]) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hh x hx _ _ left_mem_uIcc h0) (hh x hx _ _ h0 right_mem_uIcc)
    have h1 := rect z.im 0 left_mem_uIcc h0 (by simp [Set.mem_Ioo]; grind)
    have h2 := rect 0 w.im h0 right_mem_uIcc (by simp [Set.mem_Ioo]; grind)
    dsimp only at h1 h2
    rw [← join w.re right_mem_uIcc,← join z.re left_mem_uIcc,smul_add,smul_add]
    linear_combination h1 + h2
  · exact rect _ _ left_mem_uIcc right_mem_uIcc h

/-- A continuous zero trace forces a holomorphic lower-half germ to vanish. -/
lemma zero_trace {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ ball (0:ℂ) r, z.im < 0 → DifferentiableAt ℂ f z)
    (ht : ∀ z ∈ ball (0:ℂ) r, z.im = 0 →
      Tendsto f (𝓝[{x : ℂ | x.im < 0}] z) (𝓝 0)) :
    ∀ z ∈ ball (0:ℂ) r, z.im < 0 → f z = 0 := by
  let g := fun z : ℂ => if z.im < 0 then f z else 0
  have he (z : ℂ) (hz : 0 < z.im) : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with x hx
    exact ite_eq_right hx.not_gt
  have hdiff (z : ℂ) (hz : z ∈ ball (0:ℂ) r) (hne : z.im ≠ 0) : DifferentiableAt ℂ g z := by
    rcases lt_or_gt_of_ne hne with h|h
    · apply (hd z hz h).congr_of_eventuallyEq
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h)] with x hx
      exact ite_eq_left hx
    · exact differentiableAt_const _ |>.congr_of_eventuallyEq (he z h)
  have hc : ContinuousOn g (ball (0:ℂ) r) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases h : z.im = 0
    · rw [ContinuousAt,show g z = 0 by simp [g,h],tendsto_def]
      intro V hV
      have hh := (ht z hz h).eventually hV
      filter_upwards [eventually_nhdsWithin_iff.mp hh] with x hx
      change (if x.im < 0 then f x else 0) ∈ V
      split
      · exact hx (by assumption)
      · exact mem_of_mem_nhds hV
    exact (hdiff z hz h).continuousAt
  have hg := (glue_holomorphic isOpen_ball hc hdiff).analyticOnNhd isOpen_ball
  have hx : (↑(r/2:ℝ):ℂ)*I ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have eq := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0:ℂ) r).isPreconnected hx (he _ (by simp; positivity))
  intro z hz h
  simpa only [g,ite_eq_left h] using eq hz
