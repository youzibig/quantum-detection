module
public import QuantumDetectionLean.Glue.Continuity
public import QuantumDetectionLean.Glue.Morera
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open Metric
def series (p L : ℕ) (e : ℝ) (z : ℂ) :=
  ∑' n : ℕ, amp p L e n * exp (-I*z)^n

lemma amp_le (p L : ℕ) (e : ℝ) (n : ℕ) : ‖amp p L e n‖ ≤ 1 := by
  rw [amp_norm]; exact norm_phi_le_one _ _ _

lemma series_diff (p L : ℕ) (e : ℝ) {z : ℂ} (hz : z.im < 0) :
    DifferentiableAt ℂ (series p L e) z := by
  let U := {x : ℂ | x.im < z.im/2}
  have ho : IsOpen U := isOpen_lt continuous_im continuous_const
  have hm := summable_geometric_of_lt_one (Real.exp_pos (z.im/2)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  have hd : DifferentiableOn ℂ (series p L e) U := by
    refine differentiableOn_tsum_of_summable_norm
      (F := fun n x => amp p L e n * exp (-I*x)^n) hm (fun _ => by fun_prop) ho ?_
    intro n x hx
    rw [norm_mul,norm_pow,norm_exp,show (-I*x).re = x.im by simp]
    exact (mul_le_of_le_one_left (by positivity) (amp_le p L e n)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (le_of_lt hx)) _)
  exact hd.differentiableAt (ho.mem_nhds (show z.im < z.im/2 by linarith))

lemma series_sum (p L : ℕ) (e : ℝ) {z : ℂ} (hz : z.im < 0) :
    HasSum (fun n : ℕ => amp p L e (n+1)*exp (-I*z)^(n+1)) (series p L e z) := by
  have h : Summable (fun n : ℕ => amp p L e n * exp (-I*z)^n) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos z.im).le
      (Real.exp_lt_one_iff.mpr hz))
    intro n
    rw [norm_mul,norm_pow,norm_exp,show (-I*z).re = z.im by simp]
    exact mul_le_of_le_one_left (by positivity) (amp_le p L e n)
  have he := (hasSum_nat_add_iff' (f := fun n : ℕ => amp p L e n * exp (-I*z)^n) 1).mpr h.hasSum
  have hz0 : amp p L e 0 = 0 := by simp [amp,phi,firstAmp]
  simpa only [series,Finset.sum_range_one,hz0,zero_mul,sub_zero] using he

def lower := {z : ℂ | z.im < 0}

lemma series_trace {p L : ℕ} (hL : 1 ≤ L) {e : ℝ} (ha : 0 < thresholdA p+e)
    (he : |e| < π) (hc : ContinuousOn (boundary p L e) (Icc (-π) π))
    {z : ℂ} (hz : z.im = 0) :
    Tendsto (series p L e) (𝓝[lower] z) (𝓝 (wrap (boundary p L e) z.re)) := by
  let F := wrap (boundary p L e)
  have hper : Function.Periodic F (2*π) := wrap_periodic _
  have hcont : Continuous F := wrap_cont (ends p hL ha he) hc
  have hf (k : ℤ) : fourierCoeffNeg F k = modes (amp p L e) k :=
    (coeff_wrap _ _).trans (boundary_coeff p hL ha k)
  have hone (k : ℤ) (hk : k < 0) : fourierCoeffNeg F k = 0 := by
    rw [hf,modes,ite_eq_right hk.not_ge]
  have hsm (w : ℂ) (hw : w.im < 0) :
      series p L e w = poissonSmooth F (Real.exp w.im) w.re := by
    have h := poissonSmooth_hasSum_of_oneSided hper hcont hone (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr hw) w.re
    rw [series,← h.tsum_eq]
    apply tsum_congr
    intro n
    rw [hf,modes,ite_eq_left (by omega),Int.toNat_natCast,ofReal_exp,← exp_natCast_mul,
      ← exp_natCast_mul,mul_comm _ (amp _ _ _ _),mul_assoc,← exp_add]
    congr 2
    nth_rw 1 [← re_add_im w]
    ring_nf
    simp [I_sq]
  have hr : Tendsto (fun w : ℂ => Real.exp w.im) (𝓝[lower] z) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [hz] using (continuous_im.tendsto z).rexp.mono_left
        (nhdsWithin_le_nhds (s := lower))
    · filter_upwards [self_mem_nhdsWithin] with w hw using Real.exp_lt_one_iff.mpr hw
  have hlim : Tendsto (fun w : ℂ => F w.re) (𝓝[lower] z) (𝓝 (F z.re)) :=
    (hcont.comp continuous_re).continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hr.eventually (poissonSmooth_tendsto_uniform hper hcont (ε/2) (by positivity)),
    Metric.tendsto_nhds.mp hlim (ε/2) (by positivity),self_mem_nhdsWithin] with w hw hw' hw''
  rw [hsm w hw'']
  exact (dist_triangle _ (F w.re) _).trans_lt (by
    rw [dist_eq_norm]
    change dist (F w.re) (F z.re) < ε/2 at hw'
    change ‖poissonSmooth F (Real.exp w.im) w.re - F w.re‖ + dist (F w.re) (F z.re) < ε
    linarith [hw w.re])

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
local notation "Ch" => mkChannels p L hp hL

theorem physical_series : ∀ᶠ x : ℂ × ℝ in 𝓝 0, 0 < x.2 → x.1.im < 0 →
    HasSum (fun n : ℕ => amp p L (-(x.2^2)) (n+1)*exp (-I*((x.2:ℂ)^2*x.1))^(n+1))
      (Root.Fminus (P := Ch) x.2 ((x.2:ℂ)^2*x.1)) := by
  let Z := pole p L hp hL
  have hn := (Ch).analyticN.eventually_analyticAt
  have hd := (Ch).analyticD.eventually_analyticAt
  obtain ⟨r,hr,hrect⟩ := Metric.eventually_nhds_iff.mp (hn.and (hd.and Z.unique))
  have hs₀ : ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 < s ∧ s^2 < π/8 ∧ 0 < Z.alpha s ∧
      ContinuousOn (boundary p L (-(s^2))) (Icc (-π) π) := by
    filter_upwards [small,Z.height,boundary_cont hp hL (by norm_num : |(-1:ℝ)|=1)] with s h h' hc
    exact ⟨h.1,h.2,h'.2.1,by simpa only [neg_one_mul] using hc⟩
  let R := min r 1
  have hR : 0 < R := by unfold R; positivity
  filter_upwards [(continuous_fst.tendsto (0 : ℂ × ℝ)).eventually (ball_mem_nhds _ hR),
    (continuous_snd.tendsto (0 : ℂ × ℝ)).eventually (gt_mem_nhds hr),
    (continuous_snd.tendsto (0 : ℂ × ℝ)).eventually (eventually_nhdsWithin_iff.mp hs₀)]
    with x hx hxs hx' hs hu
  let s := x.2
  obtain ⟨_,hsmall,hα,hc⟩ := hx' hs
  have hs' : 0 < s := hs
  have ha : 0 < thresholdA p + -(s^2) := by linarith [pi_le hp,Real.pi_pos]
  have he : |-(s^2)| < π := by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; linarith [Real.pi_pos]
  let T := fun u : ℂ => (s:ℂ)^2*u
  have hi (u) : (T u).im = s^2*u.im := by simp [T, pow_two]
  have hl (u : ℂ) (h : u.im < 0) : (T u).im < 0 := by
    rw [hi]; exact mul_neg_of_pos_of_neg (by positivity) h
  let G := fun u : ℂ => (Ch).N (u,s)/(Ch).D (u,s)
  have hg (u : ℂ) (h : u ∈ ball (0:ℂ) R) (hu' : u.im ≤ 0) : DifferentiableAt ℂ G u := by
    have hu0 : ‖u‖ < R := by simpa [mem_ball] using h
    have ht : dist (u,(s:ℂ)) (0:Pair) < r := by
      rw [dist_zero_right,Prod.norm_def,norm_real,Real.norm_of_nonneg hs'.le]
      exact max_lt (hu0.trans_le (min_le_left _ _)) hxs
    obtain ⟨hn',hd',hz⟩ := hrect ht
    have hne : (Ch).D (u,s) ≠ 0 := by
      intro hzero
      have hh : u = Z.z s := hz hzero
      have hbad : Z.alpha s ≤ 0 := by
        rw [Root.alpha,← hh]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu'
      exact hα.not_ge hbad
    have hh : DifferentiableAt ℂ (fun u : ℂ => (u,(s:ℂ))) u := by fun_prop
    exact (hn'.differentiableAt.comp (g := (Ch).N) u hh).div (hd'.differentiableAt.comp (g := (Ch).D) u hh) hne
  let F := fun u : ℂ => series p L (-(s^2)) (T u) - G u
  have hdiff (u : ℂ) (h : u ∈ ball (0:ℂ) R) (hu' : u.im < 0) : DifferentiableAt ℂ F u :=
    ((series_diff p L _ (hl u hu')).comp u (by unfold T; fun_prop : DifferentiableAt ℂ T u)).sub
      (hg u h hu'.le)
  have htrace (u : ℂ) (h : u ∈ ball (0:ℂ) R) (hu' : u.im = 0) :
      Tendsto F (𝓝[lower] u) (𝓝 0) := by
    have hu0 : ‖u‖ < R := by simpa [mem_ball] using h
    have hu1 : |u.re| < 1 := (abs_re_le_norm _).trans_lt (hu0.trans_le (min_le_right _ _))
    have ht : Tendsto T (𝓝[lower] u) (𝓝[lower] (T u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by unfold T; fun_prop : Continuous T).continuousWithinAt,
        by filter_upwards [self_mem_nhdsWithin] with x hx using hl x hx⟩
    have ha' := (series_trace hL ha he hc (show (T u).im = 0 by rw [hi,hu',mul_zero])).comp ht
    have hmem : (T u).re ∈ Ioc (-π) π := by
      have hlt : |s^2*u.re| < s^2 := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
        exact mul_lt_of_lt_one_right (by positivity) hu1
      have heq : (T u).re = s^2*u.re := by simp [T, pow_two]
      rw [heq]
      exact Ioo_subset_Ioc_self (abs_lt.mp (hlt.trans (by linarith [Real.pi_pos])))
    rw [wrap_eq hmem,show (T u).re = s^2*u.re by simp [T, pow_two],
      left_value hp hL hs' (by linarith [Real.pi_pos]) hu1,
      show (u.re:ℂ) = u by simpa [hu'] using re_add_im u] at ha'
    have hb' := ha'.sub ((hg u h hu'.le).continuousAt.continuousWithinAt (s := lower)).tendsto
    change Tendsto F _ (𝓝 (G u - G u)) at hb'
    rwa [sub_self] at hb'
  have eq := zero_trace hR hdiff htrace x.1 hx hu
  change series p L (-(s^2)) (T x.1) - G x.1 = 0 at eq
  have hh := series_sum p L (-(s^2)) (hl _ hu)
  rw [sub_eq_zero.mp eq] at hh
  rw [Root.Fminus,mul_div_cancel_left₀ _ (show (x.2:ℂ)^2 ≠ 0 by positivity)]
  exact hh
