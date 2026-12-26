module
public import QuantumDetectionLean.Regular

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

lemma profile_algebra (a b u o c : ℂ) (ha : a^2 = 1+u) (hb : b^2 = 1-u)
    (han : a ≠ 0) (hbn : b ≠ 0) (hd : 1+a*b ≠ 0) :
    u*(-(I*(c/a - (1-2*o)*(c/b)))) =
    (u*(1-o+o*(u/(1+a*b))) - 2*o)*(-(I*(c/a-c/b))) := by
  have he : u*(u/(1+a*b)) = 1-a*b := by
    rw [← mul_div_assoc,div_eq_iff hd]
    linear_combination b^2*ha + (1+u)*hb
  have h : u*(1-o+o*(u/(1+a*b))) - 2*o = u-o*a*(a+b) := by
    linear_combination o*he + o*ha
  rw [h]
  field_simp
  ring_nf
  linear_combination c*a*o*(ha-hb)


namespace Channels.Root
variable {P : Channels} (Z : P.Root)
lemma limit_shape : (fun u => Z.regular (u,0)) =ᶠ[𝓝 0] (fun u => 1-P.o + P.o * shape u) := by
  have ht : Tendsto (fun u : ℂ => (u,(0:ℂ))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have h1 := (art.comp_of_eq (analyticAt_const.add analyticAt_id)
    (show (1:ℂ)+id 0 = 1 by simp)).continuousAt
  have h2 := (art.comp_of_eq (analyticAt_const.sub analyticAt_id)
    (show (1:ℂ)-id 0 = 1 by simp)).continuousAt
  have h3 := (continuousAt_const (y := (1:ℂ))).add (h1.mul h2)
  have hc : ContinuousAt (fun u => Z.regular (u,0)) 0 := Z.smooth.continuousAt.tendsto.comp ht
  have hs : ContinuousAt (fun u => 1-P.o + P.o * shape u) 0 :=
    continuousAt_const.add (continuousAt_const.mul ashape.continuousAt)
  apply (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hs).mp
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (h1.eventually_ne (y := 0) (by simp)),
    nhdsWithin_le_nhds (h2.eventually_ne (y := 0) (by simp)),
    nhdsWithin_le_nhds (h3.eventually_ne (y := 0) (by simp)),
    nhdsWithin_le_nhds (ht.eventually (Z.d1smooth.continuousAt.eventually_ne
      (show Z.D₁ 0 ≠ 0 by rw [Z.d10]; exact mul_ne_zero I_ne_zero P.cn)))] with u hu ha hb hd hn
  change u ≠ 0 at hu
  have eq : u*Z.D₁ (u,0) = P.D (u,0) := by
    simpa [Z.z0,D₁,D] using q_mul P.D Z.z (u,0)
  have e : u*Z.regular (u,0) = Z.K (u,0) - Z.r 0 := by
    simpa [regular,r,Z.z0] using q_mul Z.K Z.z (u,0)
  apply mul_left_cancel₀ hu
  rw [e,Z.rzero,sub_eq_iff_eq_add,K,div_eq_iff hn]
  apply mul_left_cancel₀ hu
  rw [mul_left_comm u _ (Z.D₁ _), eq]
  simpa [N,D,b,h,w,y,P.sign,shape,sub_eq_add_neg] using
    profile_algebra (rt (1+u)) (rt (1-u)) u P.o P.c (rt_sq _) (rt_sq _) ha hb hd

lemma uniform_diff {F : Pair → ℂ} (h : ContDiffAt ℂ 1 F 0) :
    (fun x : Pair => F x - F (x.1,0)) =O[𝓝 0] (fun x => x.2) := by
  obtain ⟨C,U,hU,hC⟩ := h.exists_lipschitzOnWith
  have t : Tendsto (fun x : Pair => (x.1,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [hU,t hU] with x hx hx'
  simpa [dist_eq_norm,Prod.norm_def] using hC.dist_le_mul x hx (x.1,0) hx'

lemma estimate : (fun x : Pair => ‖Z.regular x - (1-P.o + P.o * shape x.1)‖ +
    ‖part Z.regular x - P.o * deriv shape x.1‖) =O[𝓝 0] (fun x => x.2) := by
  have h : ContDiffAt ℂ 1 (part Z.regular) 0 :=
    (Z.smooth.fderiv_right (by decide)).clm_apply contDiffAt_const
  have a := uniform_diff (Z.smooth.of_le (by decide))
  have b := uniform_diff h
  have ht : Tendsto (fun x : Pair => (x.1,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.tendsto _).prodMk_nhds tendsto_const_nhds
  have tf := continuous_fst.tendsto (0 : Pair)
  refine (a.norm_left.add b.norm_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually (Z.smooth.eventually (by decide)),
    tf.eventually Z.limit_shape.eventuallyEq_nhds, tf.eventually ashape.eventually_analyticAt] with x hx he hs
  have eq := (part_deriv (hx.differentiableAt (by decide))).deriv
  have d := (hs.differentiableAt.hasDerivAt.const_mul P.o).const_add (1-P.o)
  simp only [← eq, he.deriv_eq, d.deriv,he.eq_of_nhds]

/-- The extension at the removed pole in the physical frequency variable. -/
def filled (s t : ℂ) := Z.regular (t/s^2,s)

lemma filled_eq : ∀ᶠ x : Pair in 𝓝 0, x.2 ≠ 0 → x.1 ≠ Z.z x.2 →
    Z.T x.2 (x.2^2*x.1) = Z.filled x.2 (x.2^2*x.1) := by
  filter_upwards [Z.exact_subtraction] with x hx hs hu
  rw [hx hs hu,filled,mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]

lemma scaled_deriv : ∀ᶠ x : Pair in 𝓝 0, x.2 ≠ 0 →
    x.2^2 * deriv (Z.filled x.2) (x.2^2*x.1) = part Z.regular x := by
  filter_upwards [Z.smooth.eventually (by decide)] with x h hs
  have hn := pow_ne_zero 2 hs
  have hd := (part_deriv (h.differentiableAt (by decide))).comp_of_eq (x.2^2*x.1)
    ((hasDerivAt_id' (x.2^2*x.1)).div_const (x.2^2)) (mul_div_cancel_left₀ _ hn).symm
  have he : deriv (Z.filled x.2) (x.2^2*x.1) = part Z.regular x * (1/x.2^2) := hd.deriv
  rw [he]; field_simp

theorem uniform_C1 : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ u s : ℂ, ‖u‖ < ρ → ‖s‖ < ρ → s ≠ 0 →
    ‖Z.filled s (s^2*u) - (1-P.o + P.o * shape u)‖ +
      ‖s^2 * deriv (Z.filled s) (s^2*u) - P.o * deriv shape u‖ ≤ C*‖s‖ := by
  obtain ⟨C,h⟩ := isBigO_iff.mp Z.estimate
  obtain ⟨ρ,hρ,hh⟩ := Metric.mem_nhds_iff.mp (h.and Z.scaled_deriv)
  refine ⟨C,ρ,hρ,?_⟩
  intro u s hu hs hn
  obtain ⟨a,b⟩ := hh (show (u,s) ∈ Metric.ball (0:Pair) ρ by
    simpa [Metric.mem_ball,Prod.norm_def] using And.intro hu hs)
  rw [b hn,filled,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  simpa [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using a
