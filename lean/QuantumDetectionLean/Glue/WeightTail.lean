module
public import QuantumDetectionLean.Glue.CubicData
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


open Metric

def summand (a b : ℝ) (z : ℂ) :=
  -I*((Model.S a (b+z))⁻¹-(Model.S a (b-z))⁻¹)

lemma side {a b : ℝ} (ha : 0 < a) (hb : 4*a ≤ b) {z : ℂ} (hz : b/2 ≤ z.re) :
    AnalyticAt ℂ (Model.S a) z ∧ b/4 ≤ (Model.S a z).re := by
  refine ⟨?_,by linarith [re_S_ge_half_re ha (w := z) (by linarith)]⟩
  unfold Model.S
  exact ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const
    (Or.inl (by simp; linarith))).mul ((analyticAt_id.add analyticAt_const).cpow
      analyticAt_const (Or.inl (by simp; linarith)))

lemma summand_bound {a b U : ℝ} (ha : 0 < a) (hb : 4*a ≤ b) (hu : 2*U ≤ b)
    {z : ℂ} (hz : ‖z‖ ≤ U) :
    DifferentiableAt ℂ (summand a b) z ∧ ‖summand a b z‖ ≤ 128*U*(b^2)⁻¹ := by
  let p := Model.S a (b+z)
  let m := Model.S a (b-z)
  obtain ⟨ap,hp⟩ := side ha hb (z := b+z) (by simp; linarith [(abs_le.mp (abs_re_le_norm z)).1])
  obtain ⟨am,hm⟩ := side ha hb (z := b-z) (by simp; linarith [re_le_norm z])
  have h1 : b/4 ≤ ‖p‖ := hp.trans (re_le_norm _)
  have h2 : b/4 ≤ ‖m‖ := hm.trans (re_le_norm _)
  have h3 : b/2 ≤ ‖p+m‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re]; unfold p m; linarith
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm0 : m ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs : p+m ≠ 0 := norm_pos_iff.mp (by linarith)
  constructor
  · exact (analyticAt_const.mul (((ap.comp (analyticAt_const.add analyticAt_id)).inv hp0).sub
      ((am.comp (analyticAt_const.sub analyticAt_id)).inv hm0))).differentiableAt
  have h4 : m^2-p^2 = -4*b*z := by unfold p m; rw [Model.S_sq,Model.S_sq]; ring
  have he : p⁻¹-m⁻¹ = -4*b*z / (p*m*(p+m)) := by rw [← h4]; field_simp; ring
  have hb' : 0 < b := by linarith
  change ‖-I*(p⁻¹-m⁻¹)‖ ≤ _
  rw [he,norm_mul,norm_neg,norm_I,one_mul,norm_div,norm_mul,norm_mul,norm_neg,
    norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos hb',norm_mul,norm_mul]
  have := (norm_nonneg _).trans hz
  calc
    _ ≤ 4*b*U/(b/4*(b/4)*(b/2)) := by gcongr
    _ = _ := by field_simp; ring

lemma S_real {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    Model.S a x = ↑(√(x^2-a^2)) := by
  rw [Model.S,← ofReal_sub,← ofReal_add,cpow_half_ofReal (by linarith),
    cpow_half_ofReal (by linarith),← ofReal_mul,← Real.sqrt_mul (by linarith),sq_sub_sq,mul_comm]

lemma summand_real {a b t : ℝ} (ha : 0 < a) (hb : 4*a ≤ b) (ht : |t| ≤ b/2) :
    summand a b t = chanDen a (t+b)+chanDen a (t-b) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have h1 : a < t+b := by linarith
  have h2 : a < b-t := by linarith
  rw [summand,← ofReal_add,← ofReal_sub,add_comm b,S_real ha h1,S_real ha h2]
  have h3 : t-b < 0 := by linarith
  have h4 : a < -(t-b) := by linarith
  simp only [chanDen,abs_of_pos (ha.trans h1),abs_of_neg h3,ite_eq_right h1.not_gt,
    ite_eq_left h1,ite_eq_right h4.not_gt,ite_eq_left h4,outH,ite_eq_left (ha.trans h1).le,
    ite_eq_right h3.not_ge,show (t-b)^2 = (b-t)^2 by ring]
  push_cast; ring

def center (n : ℕ) := 2*π*((n+1:ℕ):ℝ)
def term (a : ℝ) (n : ℕ) (x : ℝ) := chanDen a (x+center n)+chanDen a (x-center n)

lemma tail {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ N : ℕ, (∀ n ≥ N, a+|x| < center n) ∧
      AnalyticAt ℝ (fun t => ∑' n : ℕ, term a (n+N) t) x := by
  let U := |x|+1
  have hu : 0 < U := by unfold U; positivity
  have hc : Tendsto center atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pi_pos).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (eventually_ge_atTop (4*a+2*U)))
  refine ⟨N,fun n hn => by dsimp [U] at hN; linarith [hN n hn,abs_nonneg x],?_⟩
  have hg (n : ℕ) : 4*a ≤ center (n+N) ∧ 2*U ≤ center (n+N) := by
    constructor <;> linarith [hN (n+N) (by omega)]
  let f := fun n => summand a (center (n+N))
  have hs : Summable (fun n => 128*U*((center (n+N))^2)⁻¹) := by
    apply (summable_nat_add_iff (f := fun n => 128*U*((center n)^2)⁻¹) N).mpr
    simp only [center,mul_pow,mul_inv]
    apply Summable.mul_left
    apply Summable.mul_left
    exact (summable_nat_add_iff (f := fun n => ((n:ℝ)^2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  have h (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) U) :=
    summand_bound ha (hg n).1 (hg n).2 (z := w) (by simpa [mem_ball] using (ball_subset_closedBall hw))
  have hd : DifferentiableOn ℂ (fun w => ∑' n, f n w) (ball (0:ℂ) U) :=
    Complex.differentiableOn_tsum_of_summable_norm hs
      (fun n w hw => (h n w hw).1.differentiableWithinAt) isOpen_ball (fun n w hw => (h n w hw).2)
  have hx : (x:ℂ) ∈ ball (0:ℂ) U := by simp [mem_ball,U]
  have hh : AnalyticAt ℝ (fun w : ℂ => ∑' n, f n w) x :=
    (hd.analyticAt (isOpen_ball.mem_nhds hx)).restrictScalars
  apply (hh.comp (f := fun t : ℝ => (t:ℂ)) (ofRealCLM.analyticAt _)).congr
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
    (show |x| < U from lt_add_one _))] with t ht
  exact tsum_congr fun n => summand_real ha (hg n).1 (by linarith [(hg n).2])
