module
public import QuantumDetectionLean.Glue.WeightRay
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


open scoped Classical

lemma analytic_inverse {x : ℝ} {g : ℝ → ℂ} (hg : AnalyticAt ℝ g x) (hn : g x ≠ 0) :
    AnalyticAt ℝ (weightW g) x := by
  have hr : AnalyticAt ℝ (fun y => (g y).re) x := (reCLM.analyticAt _).comp hg
  have hi : AnalyticAt ℝ (fun y => (g y).im) x := (imCLM.analyticAt _).comp hg
  have hh : AnalyticAt ℝ (fun y => ‖g y‖^2) x := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  exact hh.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))

lemma analytic_weight {a x : ℝ} (ha : 0 < a) (hx : ¬folded a x) :
    AnalyticAt ℝ (W a) x := by
  obtain ⟨S,g,hg,he,_⟩ := decompose ha x
  have hd : AnalyticAt ℝ (D_a a) x := by
    rw [funext he]
    apply hg.add
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (analytic_chan ha (show |xCoord x k| ≠ a from fun h => hx ⟨k,h⟩)).comp
      (f := fun y => xCoord y k) (analyticAt_id.add analyticAt_const)
  apply (analytic_inverse hd (nonzero ha x)).congr
  filter_upwards [isolated a x] with y hy
  rw [W,ite_eq_right (fun h => hx ((hy h) ▸ h))]

lemma regular {a : ℝ} (ha : 0 < a) : StationaryPhase.EdgeRegular (W a) := by
  intro x σ
  by_cases hσ : σ = 0
  · exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall (by simp [hσ])⟩
  by_cases hx : folded a x
  swap
  · have hh := (analytic_weight ha hx).dslope x
    have hg : AnalyticAt ℝ (fun s : ℝ => x+σ*s^2) 0 :=
      analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
    refine ⟨fun s => σ*dslope (W a) x (x+σ*s^2),
      analyticAt_const.mul (hh.comp_of_eq hg (by simp)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.sq_sqrt ht]
    have he := sub_smul_dslope (W a) x (x+σ*t)
    rw [smul_eq_mul] at he
    linear_combination -he
  obtain ⟨H,hH,hn,he⟩ := scaled_den ha hx hσ
  refine ⟨weightW H,analytic_inverse hH hn,?_⟩
  have ht : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.mpr ht
  have hu : Tendsto (fun t : ℝ => x+σ*t) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+σ*t) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  rw [← nhdsGT_sup_nhdsWithin_singleton,eventually_sup,nhdsWithin_singleton,eventually_pure]
  refine ⟨?_,by simp⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually he,hu.eventually (isolated a x)] with t ht' h1 h2
  change 0 < t at ht'
  have hf : ¬folded a (x+σ*t) := by
    intro h
    exact (mul_ne_zero hσ ht'.ne') (add_left_cancel (show x+σ*t = x+0 by rw [h2 h,add_zero]))
  rw [W,ite_eq_right hf,W,ite_eq_left hx,zero_add,weightW,weightW,h1,Real.sq_sqrt ht'.le,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ht'.le,mul_inv,← mul_assoc,mul_inv_cancel₀ ht'.ne',one_mul]

theorem weight {a : ℝ} (ha : 0 < a) : StationaryPhase.Weight a (W a) := by
  refine ⟨periodic ha,?_,?_,regular ha⟩
  · exact ite_eq_left (show folded a (-a) from ⟨0,by simp [xCoord,abs_of_pos ha]⟩)
  exact ite_eq_left (show folded a a from ⟨0,by simp [xCoord,abs_of_pos ha]⟩)

open MeasureTheory StationaryPhase

lemma representative (a b : ℝ) :
    ∀ᵐ t : ℝ, W a (t-b) = weightW (D_a a) (t-b) := by
  have hh : ∀ᵐ t : ℝ, ∀ k : ℤ, |xCoord (t-b) k| ≠ a := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [Measure.ae_ne volume (a+b-2*π*k),
      Measure.ae_ne volume (-a+b-2*π*k)] with t h1 h2 h
    unfold xCoord at h
    rcases le_total 0 (t-b+2*π*k) with hp|hp
    · rw [abs_of_nonneg hp] at h; apply h1; linarith
    rw [abs_of_nonpos hp] at h; apply h2; linarith
  filter_upwards [hh] with t ht
  exact ite_eq_right (show ¬folded a (t-b) from fun ⟨k,h⟩ => ht k h)

lemma pair_integral (a : ℝ) (q L : ℕ) :
    C_q a (D_a a) q L = Cq a (bq q) (W a) L := by
  unfold C_q Cq
  rw [div_eq_inv_mul]
  dsimp only
  apply congrArg ((π:ℝ)⁻¹ * ·)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [representative a (bq q)] with t ht _
  dsimp only [StationaryPhase.F]
  rw [ht]
  rfl

lemma indices_eq (a : ℝ) : pairIndices a = indices a := by
  ext q
  rw [mem_indices,pairIndices,Finset.mem_filter,Finset.mem_Icc,lt_div_iff₀ Real.pi_pos,
    mul_comm (q:ℝ)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.le_floor
    ((le_div_iff₀ Real.pi_pos).mpr (by rw [mul_comm]; exact h.2.le))⟩,h.2⟩⟩

lemma closed_error {a : ℝ} (ha : 0 < a) :
    (fun L : ℕ => probability a L - openPart a (W a) (P_inf a (D_a a)) L)
      =O[atTop] (fun L => ((L:ℝ)^2)⁻¹) := by
  obtain ⟨C,hC,h⟩ := edge_drop_bound (resolventData ha) (edgeData ha)
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
  have hh := h L hL
  rw [open_channel_prob_eq,indices_eq] at hh
  change |probability a L - (P_inf a (D_a a) + ∑ q ∈ indices a, C_q a (D_a a) q L)| ≤ _ at hh
  simp_rw [pair_integral] at hh
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ ((L:ℝ)^2)⁻¹),← div_eq_mul_inv]
  exact hh
