module
public import QuantumDetectionLean.Glue.Train
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable {P : Channels} (Z : P.Root)

lemma long_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N,
      part (fun n => (factor P.L s:ℂ)*Z.Bn s (n+1)-mainPole P s n) N ≤ C*s^2 := by
  obtain ⟨A,hA,h⟩ := coarse Z
  obtain ⟨B,hB,h'⟩ := residue_scaled Z
  have hl := P.lp
  let k := P.lam/4
  have hk : 0 < k := by unfold k; positivity
  let D := A/k
  let C := B+‖leading P‖*D
  have hd : 0 ≤ D := by unfold D; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C^2/(4*k^2),by positivity,?_⟩
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), A*s < P.lam/2 :=
    nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show A*id (0:ℝ)<P.lam/2 by simp; positivity)))
  filter_upwards [h,h',ht,small] with s h h' hu hs N
  have h0 := hs.1
  have hv : 2*(k*s^3) ≤ Z.alpha s := by
    unfold k
    nlinarith [(abs_le.mp h.2.2).1,mul_le_mul_of_nonneg_right hu.le (pow_nonneg h0.le 3)]
  let d : ℂ := ↑(C*s^4)
  have he (n : ℕ) :
      ‖(factor P.L s:ℂ)*Z.Bn s (n+1)-mainPole P s n‖ ≤ ‖train (k*s^3) d n‖ := by
    let m : ℝ := n+1
    have hm : 0 < m := by unfold m; positivity
    let u : ℂ := Real.exp (-(m*Z.alpha s))
    let v : ℂ := Real.exp (-(m*(P.lam*s^3)))
    let w := Real.exp (-(m*(k*s^3)))
    have hw : 0 ≤ w := (Real.exp_pos _).le
    have h1 : 2*(m*(k*s^3)) ≤ m*Z.alpha s := by rw [mul_left_comm]; gcongr
    have h2 : 2*(m*(k*s^3)) ≤ m*(P.lam*s^3) := by
      rw [mul_left_comm,← mul_assoc 2]; gcongr; unfold k; linarith
    have eu : ‖u‖ ≤ w := by
      unfold u w
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      nlinarith [show 0 ≤ m*(k*s^3) by positivity]
    have ev : ‖u-v‖ ≤ D*s*w := by
      unfold u v w
      rw [← ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      refine exp_gap_rate (by positivity) (by positivity) h1 h2 ?_
      rw [← mul_sub,abs_mul,abs_of_pos hm]
      exact (mul_le_mul_of_nonneg_left h.2.2 hm.le).trans (le_of_eq (by unfold D; field_simp))
    rw [Root.Bn,exp_power,train_norm]
    have hn : ‖d‖ = C*s^4 := by unfold d; rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [hn]
    change ‖(factor P.L s:ℂ)*(I*(s:ℂ)^2*Z.r s*u) - I*(s:ℂ)^3*leading P*v‖ ≤ C*s^4*w
    rw [show (factor P.L s:ℂ)*(I*(s:ℂ)^2*Z.r s*u) - I*(s:ℂ)^3*leading P*v =
      I*(s:ℂ)^2*((↑(factor P.L s)*Z.r s - s*leading P)*u) +
        I*(s:ℂ)^3*leading P*(u-v) by ring]
    refine le_trans (norm_add_le _ _) ?_
    simp only [norm_mul,norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h0.le]
    calc
      _ ≤ s^2*(B*s^2*w) + s^3*‖leading P‖*(D*s*w) := by gcongr
      _ = _ := by unfold C; ring
  calc
    _ ≤ part (train (k*s^3) d) N := by
      exact Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (he n) 2) (by positivity))
    _ ≤ _ := by
      refine le_trans (train_bound (by positivity) d N) (le_of_eq ?_)
      unfold d
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      field_simp

lemma main_pole_bound (P : Channels) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (N : ℕ) :
    part (mainPole P s) N ≤ ‖leading P‖^2/(4*P.lam^2) ∧
    ∀ n : ℕ, ‖mainPole P s n‖ ≤ s^2*(‖leading P‖*(1+1/P.lam)/(1+((n:ℝ)+1)*s^2)) := by
  have hl := P.lp
  constructor
  · refine (train_bound (show 0 < P.lam*s^3 by positivity) _ N).trans (le_of_eq ?_)
    rw [norm_mul,norm_mul,norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.le]
    field_simp
  intro n
  rw [mainPole,train_norm,norm_mul,norm_mul,norm_I,one_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hs.le,Real.exp_neg,← div_eq_mul_inv]
  let t := ((n:ℝ)+1)*(P.lam*s^3)
  have ht : 0 ≤ t := by unfold t; positivity
  have h : s*(1+((n:ℝ)+1)*s^2) ≤ (1+1/P.lam)*Real.exp t := by
    calc
      _ = s+t/P.lam := by unfold t; field_simp
      _ ≤ (1+1/P.lam)*(t+1) := by
        rw [show (1+1/P.lam)*(t+1) = t+1+t/P.lam+1/P.lam by ring]
        linarith [show 0 < 1/P.lam by positivity]
      _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ s^2*‖leading P‖ by positivity) using 1 <;> ring

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
local notation "Ch" => mkChannels p L hp hL

theorem long_error :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N,
      part (fun n => (factor L s:ℂ)*leftSeq p L s n-(factor L s:ℂ)*base p L n-mainPole (Ch) s n) N ≤
        E*s^2 := by
  let Z := pole p L hp hL
  obtain ⟨A,hA,h⟩ := errors hp hL
  obtain ⟨B,hB,hb⟩ := long_bound Z
  obtain ⟨D,hD,hd⟩ := pulse_bound L
  refine ⟨2*(2*(A+(1+D))+B),by positivity,?_⟩
  filter_upwards [h,hb,small] with s h hb hs N
  let m := factor L s
  have hs' := hs.1
  have h1 : s^2 ≤ 1 := by linarith [hs.2,Real.pi_lt_four]
  have hm : m^2 ≤ 1 := by unfold m factor; split <;> simp [h1]
  let e := err p L s (regSeq hp hL s)
  let d := fun n => (m:ℂ)*Z.Bn s (n+1)-mainPole (Ch) s n
  have he : part (scale m e) N ≤ A*s^2 := by
    obtain ⟨hi,hj⟩ := h (regSeq hp hL s) (by simp)
    rw [part_scale]
    exact (mul_le_of_le_one_left (show 0 ≤ part e N from Finset.sum_nonneg fun n _ =>
      nonneg e n) hm).trans ((part_le hi N).trans hj)
  have hv : part (scale m (pulse L s)) N ≤ (1+D)*s^2 := by
    rw [part_scale]
    by_cases ho : Even L
    · simp [part,weight,pulse,ho]; positivity
    obtain ⟨_,hi,hj⟩ := hd s hs'
    rw [show m = s from ite_eq_right ho,mul_comm]
    exact mul_le_mul_of_nonneg_right ((part_le hi N).trans (hj.trans (by nlinarith))) (sq_nonneg _)
  have heq : (fun n => (factor L s:ℂ)*leftSeq p L s n-(factor L s:ℂ)*base p L n-mainPole (Ch) s n) =
      fun n => (scale m e n + scale m (pulse L s) n) + d n := by
    funext n
    simp only [scale,m,d,e,err,regSeq,leftSeq,Z]
    ring
  rw [heq]
  refine (part_add _ d N).trans ?_
  have hq := part_add (scale m e) (scale m (pulse L s)) N
  have hq' : part d N ≤ B*s^2 := hb N
  linarith

def amplitude (p L : ℕ) :=
  if Even L then H_val p L ^ 2 / (4*R_val p ^ 2) else 1/rate p ^ 2

lemma amplitude_eq : ‖leading (Ch)‖^2/(4*(Ch).lam^2) = amplitude p L := by
  by_cases ho : Even L
  · have he : Even (Ch).L := ho
    have hu := (Ch).cp
    have hr := (Ch).rpos
    rw [leading,ite_eq_left he,norm_div,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_pow,sq_abs,amplitude,ite_eq_left ho]
    change _ = (Ch).H^2/(4*(Ch).R^2)
    rw [lam]; field_simp
  have he : ¬Even (Ch).L := ho
  rw [leading,ite_eq_right he,amplitude,ite_eq_right ho]
  change _ = 1/(Ch).lam^2
  norm_num
  ring

include hp hL in
theorem long_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N : ℕ,
      |factor L s ^ 2*(momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N) -
        amplitude p L * V (rate p*(N*s^3))| ≤ C*s := by
  obtain ⟨E,_,he⟩ := long_error hp hL
  have hl := (Ch).lp
  obtain ⟨C,hC,hc⟩ := compare hp hL (‖leading (Ch)‖*(1+1/(Ch).lam))
    (‖leading (Ch)‖^2/(4*(Ch).lam^2)) E (by positivity)
  obtain ⟨D,hD,hd⟩ := pole_mesh (Ch)
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [he,small] with s h hs N
  have h1 : s ≤ 1 := by nlinarith [hs.2,Real.pi_lt_four]
  have hm : |factor L s| ≤ 1 := by unfold factor; split <;> simp [abs_of_pos hs.1,h1]
  obtain ⟨hx,hy⟩ := main_pole_bound (Ch) hs.1 h1 N
  have hw := hc s _ N _ hs.1 h1 hm (fun n _ => hy n) hx (h N)
  have ht := hd N s hs.1
  rw [amplitude_eq hp hL,show (Ch).lam = rate p from rfl] at ht
  obtain ⟨ha,hb⟩ := abs_le.mp hw
  obtain ⟨ha',hb'⟩ := abs_le.mp ht
  have h3 : s^3 ≤ s := by nlinarith [hs.1,mul_nonneg hs.1.le (show 0 ≤ 1-s^2 by nlinarith [hs.1])]
  apply abs_le.mpr
  constructor <;> nlinarith

lemma limit_V : Tendsto V atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp ht
  have hf := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
  unfold V
  simpa [Function.comp_def,add_mul] using (he.add hf).const_sub 1

include hp hL in
lemma long_infinite :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    (∀ N : ℕ, |factor L s ^ 2*(momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N) -
      amplitude p L * V (rate p*(N*s^3))| ≤ C*s) ∧
    |factor L s ^ 2*(moment (thresholdA p-s^2) L - moment (thresholdA p) L) -
      amplitude p L| ≤ C*s := by
  obtain ⟨C,hC,h⟩ := long_window hp hL
  refine ⟨C,hC,?_⟩
  filter_upwards [h,finite_left hp hL,small] with s h hf hs
  have hr : 0 < rate p := (Ch).lp
  have hs' := hs.1
  have hv : Tendsto (fun N : ℕ => V (rate p*(N*s^3))) atTop (𝓝 1) :=
    limit_V.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).const_mul_atTop hr)
  have hh : Tendsto (momentAt (thresholdA p-s^2) L) atTop (𝓝 (moment (thresholdA p-s^2) L)) :=
    hf.hasSum.tendsto_sum_nat
  have hb : Tendsto (momentAt (thresholdA p) L) atTop (𝓝 (moment (thresholdA p) L)) :=
    (critical_finite hp hL).hasSum.tendsto_sum_nat
  refine ⟨h,?_⟩
  simpa only [mul_one] using le_of_tendsto
    ((((hh.sub hb).const_mul (factor L s ^ 2)).sub (hv.const_mul (amplitude p L))).abs)
    (Eventually.of_forall h)
