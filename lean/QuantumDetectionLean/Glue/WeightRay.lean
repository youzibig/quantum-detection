module
public import QuantumDetectionLean.Glue.WeightSplit
public import QuantumDetectionLean.StationaryPhase.Proposition8
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace WeightProof
open LargeL


open scoped ContDiff

lemma analytic_sqrt {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (h : 0 < f x) :
    AnalyticAt ℝ (fun t => (↑(√(f t)):ℂ)⁻¹) x := by
  have hh := ((show ContDiffAt ℝ ω f x from hf.contDiffAt).sqrt h.ne').analyticAt
  exact ((ofRealCLM.analyticAt _).comp hh).inv (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne')

lemma analytic_chan {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) : AnalyticAt ℝ (chanDen a) x := by
  rcases hx.lt_or_gt with h|h
  · have hs : 0 < a^2-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    apply (analytic_sqrt (f := fun t => a^2-t^2) (analyticAt_const.sub (analyticAt_id.pow 2)) hs).congr
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact (ite_eq_left ht).symm
  have hs : 0 < x^2-a^2 := by nlinarith [sq_abs x]
  have hp := analytic_sqrt (f := fun t => t^2-a^2) ((analyticAt_id.pow 2).sub analyticAt_const) hs
  have hh : ∀ᶠ t in 𝓝 x, 0 ≤ t ↔ 0 ≤ x := by
    rcases lt_or_ge x 0 with hh|hh
    · filter_upwards [gt_mem_nhds hh] with t ht; simp [ht.not_ge,hh.not_ge]
    rw [abs_of_nonneg hh] at h
    filter_upwards [lt_mem_nhds (ha.trans h)] with t ht; simp [ht.le,hh]
  apply ((analyticAt_const (v := if 0 ≤ x then -I else I)).mul hp).congr
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h),hh] with t ht hh
  simp only [Pi.mul_apply,chanDen,ite_eq_right ht.not_gt,ite_eq_left ht,outH,hh]
  split <;> push_cast <;> ring

def score (σ : ℝ) (z : ℂ) := z.re - σ*z.im

lemma ray {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) (x : ℝ) :
    ∃ H : ℝ → ℂ, AnalyticAt ℝ H 0 ∧
      (∀ᶠ s in 𝓝[>] (0:ℝ), H s = s*chanDen a (x+σ*s^2)) ∧
      0 ≤ score σ (H 0) ∧ (|x| = a → 0 < score σ (H 0)) := by
  by_cases hx : |x| = a
  swap
  · have ht : AnalyticAt ℝ (fun s : ℝ => x+σ*s^2) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
    exact ⟨_,(ofRealCLM.analyticAt _).mul ((analytic_chan ha hx).comp_of_eq ht (by simp)),
      Eventually.of_forall fun _ => rfl,by simp [score],fun h => (hx h).elim⟩
  have hx0 : x ≠ 0 := abs_pos.mp (ha.trans_eq hx.symm)
  have he : x^2 = a^2 := by rw [← sq_abs x,hx]
  have hxs := mul_ne_zero hx0 hσ
  let f := fun s : ℝ => 2*x*σ+σ^2*s^2
  have hf : AnalyticAt ℝ f 0 := analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  have hr (s : ℝ) : (x+σ*s^2)^2-a^2 = s^2*f s := by unfold f; linear_combination he
  rcases hxs.lt_or_gt with h|h
  · have hp : 0 < -f 0 := by unfold f; nlinarith
    have hh := analytic_sqrt hf.neg hp
    have hn : 0 < score σ ((↑(√(-f 0)):ℂ)⁻¹) := by
      rw [← ofReal_inv,score,ofReal_re,ofReal_im,mul_zero,sub_zero]; positivity
    refine ⟨_,hh,?_,hn.le,fun _ => hn⟩
    filter_upwards [self_mem_nhdsWithin, (hf.neg.continuousAt.eventually
      (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with s hs hh
    change 0 < s at hs
    change 0 < -f s at hh
    have h1 : a^2-(x+σ*s^2)^2 = s^2*(-f s) := by linarith [hr s]
    have h2 : |x+σ*s^2| < a := by
      nlinarith [sq_abs (x+σ*s^2),mul_pos (sq_pos_of_pos hs) hh]
    simp only [Pi.neg_apply,chanDen,ite_eq_left h2,bandD,h1,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
    push_cast; rw [mul_inv,← mul_assoc,mul_inv_cancel₀ (ofReal_ne_zero.mpr hs.ne'),one_mul]
  have hp : 0 < f 0 := by unfold f; nlinarith
  let z : ℂ := if 0 < x then -I else I
  let H := fun s => z*(↑(√(f s)):ℂ)⁻¹
  have hn : 0 < score σ (H 0) := by
    unfold H z
    rw [← ofReal_inv]
    split
    · have hσ' : 0 < σ := by nlinarith
      simp [score]; positivity
    have hσ' : σ < 0 := by nlinarith
    simp [score]; exact mul_neg_of_neg_of_pos hσ' (by positivity)
  refine ⟨H,analyticAt_const.mul (analytic_sqrt hf hp),?_,hn.le,fun _ => hn⟩
  have ht : Tendsto (fun s : ℝ => x+σ*s^2) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x+σ*s^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ x+σ*s^2 ↔ 0 < x := by
    rcases hx0.lt_or_gt with hh|hh
    · filter_upwards [ht.eventually (gt_mem_nhds hh)] with s hs; simp [hs.not_ge,hh.not_gt]
    filter_upwards [ht.eventually (lt_mem_nhds hh)] with s hs; simp [hs.le,hh]
  filter_upwards [self_mem_nhdsWithin, (hf.continuousAt.eventually (lt_mem_nhds hp)).filter_mono
    nhdsWithin_le_nhds,hu] with s hs hh hu
  change 0 < s at hs
  have h2 : a < |x+σ*s^2| := by
    nlinarith [sq_abs (x+σ*s^2),mul_pos (sq_pos_of_pos hs) hh,hr s,abs_nonneg (x+σ*s^2)]
  simp only [H,z,chanDen,ite_eq_right h2.not_gt,ite_eq_left h2,outH,hu,hr s,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  split <;> push_cast <;> field_simp

lemma scaled_den {a x σ : ℝ} (ha : 0 < a) (hx : folded a x) (hσ : σ ≠ 0) :
    ∃ H : ℝ → ℂ, AnalyticAt ℝ H 0 ∧ H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), H s = s*D_a a (x+σ*s^2) := by
  obtain ⟨S,g,hg,he,hm⟩ := decompose ha x
  choose h hh hf hp hq using fun k => ray ha hσ (xCoord x k)
  let H := fun s : ℝ => (s:ℂ)*g (x+σ*s^2) + ∑ k ∈ S, h k s
  refine ⟨H,?_,?_,?_⟩
  · have ht : AnalyticAt ℝ (fun s : ℝ => x+σ*s^2) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
    exact ((ofRealCLM.analyticAt _).mul (hg.comp_of_eq ht (by simp))).add
      (Finset.analyticAt_fun_sum S (fun k _ => hh k))
  · obtain ⟨k,hk⟩ := hx
    have hu : 0 < ∑ j ∈ S, score σ (h j 0) :=
      Finset.sum_pos' (fun j _ => hp j) ⟨k,hm k hk,hq k hk⟩
    have h1 : score σ (H 0) = ∑ j ∈ S, score σ (h j 0) := by
      simp [H,score,Complex.re_sum,Complex.im_sum,Finset.sum_sub_distrib,Finset.mul_sum]
    intro hz
    rw [hz] at h1
    rw [← h1] at hu
    simp [score] at hu
  filter_upwards [(eventually_all_finset S).mpr (fun j _ => hf j)] with s hs
  unfold H
  rw [he,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hs j hj,show xCoord x j+σ*s^2 = xCoord (x+σ*s^2) j by unfold xCoord; ring]
