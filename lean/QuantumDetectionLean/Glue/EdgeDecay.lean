module
public import QuantumDetectionLean.Glue.ResolventData
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open LargeL

def farWeight (a : ℝ) (m : ℤ) := if m = 0 then 1/(2*a)^2 else 1/(m:ℝ)^2
lemma far_sum (a : ℝ) : Summable (farWeight a) := by
  refine (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).congr_cofinite ?_
  filter_upwards [(Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with m hm using (ite_eq_right hm).symm

lemma farWeight_bound {a ω : ℝ} {m : ℤ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π)
    (hx : 2*a ≤ |xCoord ω m|) : 1/|xCoord ω m|^2 ≤ farWeight a m := by
  unfold farWeight
  split
  · gcongr
  rename_i h
  have hn : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| from abs_pos.mpr h)
  have he : |(m:ℝ)| ≤ |xCoord ω m| := by
    have hh := abs_sub (xCoord ω m) ω
    rw [xCoord,add_sub_cancel_left,abs_mul,abs_of_pos two_pi_pos] at hh
    unfold xCoord
    nlinarith [abs_le.mpr hw,Real.pi_gt_three]
  rw [← sq_abs (m:ℝ)]
  gcongr

lemma exterior_norm {a x : ℝ} (ha : 0 < a) (hx : a < |x|) (L : ℕ) :
    ‖chanNum a L x‖ = ‖chanDen a x‖ * Real.exp (-(L:ℝ)*Real.arcosh (|x|/a)) := by
  rw [chanNum,norm_mul,norm_pow,chanRho_out_band_eq_exp_arcosh ha hx,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  split <;> simp only [norm_neg,norm_one,one_mul,← Real.exp_natCast_mul,mul_neg,neg_mul]

lemma far_decay {a x : ℝ} (ha : 0 < a) (hx : 2*a ≤ |x|) {L : ℕ} (hL : 1 ≤ L) :
    ‖chanNum a L x‖ ≤ 4*a*(1/|x|^2)*Real.exp (-Real.log 2*L) := by
  have hh : a < |x| := by linarith
  have hp : 0 < |x| := by linarith
  have hd : ‖chanDen a x‖ ≤ 2/|x| := by
    have hu : |x|/2 ≤ √(x^2-a^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_abs x])
    have hv : 0 < √(x^2-a^2) := by linarith
    rw [chanDen,ite_eq_right hh.not_gt,ite_eq_left hh]
    simp [outH,abs_of_pos hv]
    split <;> simp <;> rw [inv_le_iff_one_le_mul₀ hv] <;> field_simp <;> linarith
  have ht : 2 ≤ |x|/a := (le_div_iff₀ ha).mpr hx
  let z := Real.arcosh (|x|/a)
  have hz : |x|/a ≤ Real.exp z := by
    rw [Real.exp_arcosh (by linarith : 1 ≤ |x|/a)]
    exact le_add_of_nonneg_right (by positivity)
  have hz' : Real.log 2 ≤ z := (Real.log_le_iff_le_exp (by norm_num)).mpr (ht.trans hz)
  have hu : -(L:ℝ)*z ≤ -z + Real.log 2 + -Real.log 2*L := by
    nlinarith [show (1:ℝ) ≤ L by exact_mod_cast hL]
  have hv : Real.exp (-z) ≤ a/|x| := by
    rw [Real.exp_neg,← inv_div]; gcongr
  rw [exterior_norm ha hh]
  refine le_trans (mul_le_mul hd (Real.exp_le_exp.mpr hu) (by positivity) (by positivity)) ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
  calc
    _ ≤ 2/|x| *(a/|x| *2*Real.exp (-Real.log 2*L)) := by gcongr
    _ = _ := by field_simp; ring

lemma near_rate {a x : ℝ} (ha : 0 < a) (hx : a < |x|) (hu : |x| < 2*a) :
    1/(2*√a) * √(|x|-a) ≤ Real.arcosh (|x|/a) := by
  let y := |x|/a
  have hy : 1 < y := (one_lt_div ha).mpr hx
  have hy' : y < 2 := (div_lt_iff₀ ha).mpr hu
  let t := √(y-1)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t^2 = y-1 := Real.sq_sqrt (by linarith)
  have ht' : t ≤ 1 := by nlinarith
  have he : 1+t ≤ Real.exp (Real.arcosh y) := by
    rw [Real.exp_arcosh hy.le]
    exact add_le_add hy.le (Real.sqrt_le_sqrt (by nlinarith))
  have hv : 1-Real.arcosh y ≤ (1+t)⁻¹ := by
    refine le_trans ?_ (inv_anti₀ (by positivity) he)
    rw [← Real.exp_neg,sub_eq_neg_add]; exact Real.add_one_le_exp _
  have hw : (1+t)⁻¹ ≤ 1-t/2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
  have hh : 1/(2*√a) * √(|x|-a) = t/2 := by
    unfold t y
    rw [show |x|/a-1 = (|x|-a)/a by field_simp,Real.sqrt_div (by linarith)]
    ring
  rw [hh]
  change t/2 ≤ Real.arcosh y
  linarith

lemma channel_sum {a ω : ℝ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π) {L : ℕ} (hL : 1 ≤ L) :
    HasSum (fun m => chanNum a L (xCoord ω m)) (N_L a L ω) := by
  have hs : Summable (fun m => chanNum a L (xCoord ω m)) := by
    refine Summable.of_norm_bounded_eventually (((far_sum a).mul_left (4*a)).mul_right
      (Real.exp (-Real.log 2*L))) ?_
    filter_upwards [(channelFinset (2*a)).finite_toSet.compl_mem_cofinite] with m hm
    have hu : 2*a ≤ |xCoord ω m| :=
      le_of_not_gt fun h => hm (mem_channelFinset_of_abs_lt (by positivity) hw h)
    exact (far_decay ha hu hL).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (farWeight_bound ha hw hu) (by positivity)) (by positivity))
  rw [hs.hasSum_iff]
  simpa only [N_L,xCoord,Int.cast_zero,mul_zero,add_zero,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,mul_neg,← sub_eq_add_neg] using paired_sum hs.hasSum

lemma closed_sum {a ω : ℝ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π) {L : ℕ} (hL : 1 ≤ L) :
    HasSum (fun m => if a < |xCoord ω m| then chanNum a L (xCoord ω m) else 0)
      (evanescent a L ω) := by
  have ho : HasSum (fun m => if |xCoord ω m| < a then chanNum a L (xCoord ω m) else 0)
      (O_L a L ω) := by
    convert open_part ha hw (chanNum a L) using 1
    unfold O_L
    apply Finset.sum_congr rfl
    intro m _
    split
    · rename_i h
      rw [chanNum,chanDen,ite_eq_left h,chanRho_in_band_eq_exp ha h,← exp_natCast_mul]
      unfold dBand kBand
      rw [show (L:ℂ)*(I*↑(Real.arccos (xCoord ω m/a))) = I*L*↑(Real.arccos (xCoord ω m/a)) by ring]
      exact div_eq_inv_mul _ _
    rfl
  apply ((channel_sum ha hw hL).sub ho).congr_fun
  intro m
  rcases lt_trichotomy |xCoord ω m| a with h|h|h
  · simp [h,h.not_gt]
  · simp [chanNum,chanDen,h]
  · simp [h,h.not_gt]

def folds (a : ℝ) :=
  ((channelFinset (2*a)).image fun m : ℤ => a-2*π*m) ∪
  ((channelFinset (2*a)).image fun m : ℤ => -a-2*π*m)

def bump (a : ℝ) (L : ℕ) (ω e : ℝ) :=
  Real.exp (-(1/(2*√a))*(L:ℝ)*√|ω-e|)

lemma term_bump {a ω C : ℝ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π) (hc : 0 ≤ C)
    (h : ∀ m : ℤ, a < |xCoord ω m| → ‖chanDen a (xCoord ω m)‖ ≤ C*‖D_a a ω‖)
    {L : ℕ} (hL : 1 ≤ L) (m : ℤ) :
    ‖(if a < |xCoord ω m| then chanNum a L (xCoord ω m) else 0) / D_a a ω‖ ≤
      8*a*farWeight a m*Real.exp (-Real.log 2*L) +
      (if m ∈ channelFinset (2*a) then C*∑ e ∈ folds a, bump a L ω e else 0) := by
  have hd := half_den ha hw
  have hpos : 0 < ‖D_a a ω‖ := by linarith
  have hf : 0 ≤ farWeight a m := by unfold farWeight; split <;> positivity
  have hb (e : ℝ) : 0 ≤ bump a L ω e := (Real.exp_pos _).le
  have hg := Finset.sum_nonneg (s := folds a) (fun e _ => hb e)
  rw [norm_div]
  split
  · rename_i hx
    rcases lt_or_ge |xCoord ω m| (2*a) with hu|hu
    · have hm := mem_channelFinset_of_abs_lt (by positivity) hw hu
      rw [ite_eq_left hm,exterior_norm ha hx]
      have he : ∃ e ∈ folds a, |ω-e| = |xCoord ω m|-a := by
        rcases le_total 0 (xCoord ω m) with h1|h1
        · refine ⟨a-2*π*m,Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hm)),?_⟩
          rw [abs_of_nonneg h1] at hx ⊢
          unfold xCoord at *
          rw [abs_of_pos (by linarith)]; ring
        · refine ⟨-a-2*π*m,Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hm)),?_⟩
          rw [abs_of_nonpos h1] at hx ⊢
          unfold xCoord at *
          rw [abs_of_neg (by linarith)]; ring
      obtain ⟨e,he,hx'⟩ := he
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [div_le_iff₀ hpos,mul_right_comm C]
      refine mul_le_mul (h m hx) (le_trans ?_ (Finset.single_le_sum (fun e _ => hb e) he))
        (by positivity) (by positivity)
      rw [bump,hx',Real.exp_le_exp,neg_mul,neg_mul,neg_mul,neg_le_neg_iff]
      rw [mul_comm (1/(2*√a)),mul_assoc]
      exact mul_le_mul_of_nonneg_left (near_rate ha hx hu) (by positivity)
    · have hn : 0 ≤ (if m ∈ channelFinset (2*a) then C*∑ e ∈ folds a, bump a L ω e else 0) := by
        split <;> positivity
      refine le_trans ?_ (le_add_of_nonneg_right hn)
      rw [div_le_iff₀ hpos]
      refine (far_decay ha hu hL).trans ?_
      calc
        _ ≤ 4*a*farWeight a m*Real.exp (-Real.log 2*L) := by gcongr; exact farWeight_bound ha hw hu
        _ = 8*a*farWeight a m*Real.exp (-Real.log 2*L)*(1/2) := by ring
        _ ≤ _ := by gcongr
  rw [norm_zero,zero_div]; split <;> positivity

lemma edge_est {a : ℝ} (ha : 0 < a) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ L : ℕ, 1 ≤ L → ∀ ω ∈ Icc (-π) π,
      ‖evanescent a L ω / D_a a ω‖ ≤ A*Real.exp (-Real.log 2*L) +
        ∑ e ∈ folds a, B*bump a L ω e := by
  obtain ⟨C,hC,h⟩ := closed_bound ha
  have hf : 0 ≤ ∑' m, farWeight a m := tsum_nonneg fun m => by unfold farWeight; split <;> positivity
  let S := channelFinset (2*a)
  refine ⟨8*a*(∑' m, farWeight a m), S.card*C, by positivity,by positivity,fun L hL ω hw => ?_⟩
  let T := C * ∑ e ∈ folds a, bump a L ω e
  have ht : HasSum (fun m => if m ∈ S then T else 0) (S.card*T) := by
    have hh : HasSum (fun m => if m ∈ S then T else 0) (∑ m ∈ S, if m ∈ S then T else 0) :=
      hasSum_sum_of_ne_finset_zero fun _ hm => ite_eq_right hm
    simpa using hh
  have hu := ((((far_sum a).hasSum.mul_left (8*a)).mul_right (Real.exp (-Real.log 2*L))).add ht)
  have he := (closed_sum ha hw hL).div_const (D_a a ω)
  rw [← Finset.mul_sum,mul_assoc (S.card:ℝ)]
  exact he.norm_le_of_bounded hu (term_bump ha hw hC (h ω hw) hL)

def edgeData {a : ℝ} (ha : 0 < a) : EdgePointwiseHyp a (D_a a) (evanescent a) := by
  classical
  let A := (edge_est ha).choose
  let B := (edge_est ha).choose_spec.choose
  obtain ⟨hA,hB,h⟩ := (show 0 ≤ A ∧ 0 ≤ B ∧ _ from (edge_est ha).choose_spec.choose_spec)
  refine ⟨folds a,A+(folds a).card*B,by positivity,A,Real.log 2,hA,Real.log_pos (by norm_num),
    B,1/(2*√a),hB,by positivity,?_,h⟩
  intro L hL ω hw
  refine le_trans (h L hL ω hw) (add_le_add (mul_le_of_le_one_right hA ?_) ?_)
  · rw [Real.exp_le_one_iff,neg_mul]
    exact neg_nonpos.mpr (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right hB ?_
  rw [bump,Real.exp_le_one_iff,neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity)
