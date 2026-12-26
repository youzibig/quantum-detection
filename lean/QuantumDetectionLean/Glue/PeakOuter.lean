module
public import QuantumDetectionLean.Glue.PeakNumerator
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

def X (t : ℝ) := if t ≤ 0 then π+t else -π+t
def Z (t : ℝ) := if t ≤ 0 then -π+t else π+t
def F (L : ℕ) (e t : ℝ) := boundary 1 L (-e) t
def O (L : ℕ) (e t : ℝ) :=
  if |t| = e then F L e t else chanNum (π-e) L (X t) / D_a (π-e) (π+t)

lemma abs_x {t : ℝ} (ht : |t| ≤ π) : |X t| = π-|t| := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  unfold X; split
  · rw [abs_of_nonneg (by linarith : 0 ≤ π+t),abs_of_nonpos (by linarith : t ≤ 0)]; ring
  · rw [abs_of_nonpos (by linarith : -π+t ≤ 0),abs_of_pos (by linarith : 0 < t)]; ring

lemma abs_z (t : ℝ) : |Z t| = π+|t| := by
  unfold Z; split
  · rw [abs_of_nonpos (by linarith [Real.pi_pos] : -π+t ≤ 0),abs_of_nonpos (by linarith : t ≤ 0)]; ring
  · rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < π+t),abs_of_pos (by linarith : 0 < t)]

lemma den_shift {a : ℝ} (ha : 0 < a) (t : ℝ) : D_a a (π+t) = D_a a (X t) := by
  unfold X; split
  · rfl
  · rw [show π+t = -π+t+2*π by ring,den_periodic ha]

lemma half {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ π) : 1/2 ≤ ‖D_a a (π+t)‖ := by
  rw [den_shift ha]
  exact half_den ha (abs_le.mp (by rw [abs_x ht]; linarith [abs_nonneg t]))

lemma decomp {e t : ℝ} (he : 0 < e) (he' : e ≤ π/4) (ht : |t| ≤ 5*π/4)
    {L : ℕ} (hL : 1 ≤ L) :
    D_a (π-e) (π+t) = RD (π-e) t + chanDen (π-e) (X t) + chanDen (π-e) (Z t) ∧
    N_L (π-e) L (π+t) = RN (π-e) L t + chanNum (π-e) L (X t) + chanNum (π-e) L (Z t) := by
  have ha : |π-e-thresholdA 1| ≤ π/4 := by rw [threshold_one]; simpa [abs_of_pos he]
  have hd := D_a_eq_Dreg_add_edges (p := 1) le_rfl ha ht
  have hn := N_L_eq_Nreg_add_edges (p := 1) le_rfl hL ha ht
  rw [threshold_one] at hd hn
  rw [hd,hn]
  unfold X Z RD RN
  split <;> constructor <;> ring

lemma exterior {a x : ℝ} (hx : a < |x|) :
    ‖chanDen a x‖ = (√(x^2-a^2))⁻¹ := by
  rw [chanDen,ite_eq_right hx.not_gt,ite_eq_left hx,norm_mul,norm_neg,norm_I,one_mul,
    norm_real,Real.norm_eq_abs,outH,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  split <;> simp

lemma interior {a x : ℝ} (ha : 0 < a) (hx : |x| < a) (L : ℕ) :
    ‖chanNum a L x‖ = (dBand a x)⁻¹ ∧ ‖chanDen a x‖ = (dBand a x)⁻¹ := by
  have hd : ‖chanDen a x‖ = (dBand a x)⁻¹ := by
    simp [chanDen,hx,dBand,bandD,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [chanNum,norm_mul,norm_pow,hd,chanRho_in_band_eq_exp ha hx]
  simp [Complex.norm_exp]

lemma dominant {e t : ℝ} (he : 0 < e) (he' : e ≤ π/4) (ht : |t| ≤ π) (ho : e < |t|) :
    let a := π-e
    ‖chanDen a (Z t)‖ ≤ (dBand a (X t))⁻¹ ∧ (dBand a (X t))⁻¹ ≤ ‖D_a a (π+t)‖ := by
  let a := π-e
  have ha : 0 < a := by unfold a; linarith [Real.pi_pos]
  have hx : |X t| < a := by rw [abs_x ht]; unfold a; linarith
  have hz : a < |Z t| := by rw [abs_z]; unfold a; linarith
  change ‖chanDen a _‖ ≤ _ ∧ _ ≤ ‖D_a a _‖
  constructor
  · rw [exterior hz]
    have hp : 0 < a^2-(X t)^2 := by nlinarith [sq_abs (X t),abs_nonneg (X t)]
    apply inv_anti₀ (Real.sqrt_pos.mpr hp)
    apply Real.sqrt_le_sqrt
    rw [← sq_abs (X t),← sq_abs (Z t),abs_x ht,abs_z]
    unfold a; nlinarith [mul_nonneg (sub_nonneg.mpr ho.le) (add_nonneg (abs_nonneg t) he.le),
      mul_nonneg Real.pi_pos.le he.le]
  have hw : X t ∈ Icc (-π) π := abs_le.mp (hx.le.trans (by unfold a; linarith))
  rw [den_shift ha]
  apply le_trans _ (re_le_norm _)
  rw [re_den ha hw]
  apply le_add_of_nonneg_of_le (by norm_num)
  unfold openReSum
  have h0 := mem_channelFinset_of_abs_lt (m := 0) ha hw (by simpa [xCoord])
  have h := Finset.single_le_sum (f := fun m => if |xCoord (X t) m| < a then
      (dBand a (xCoord (X t) m))⁻¹ else 0)
    (fun m _ => by unfold dBand; split <;> positivity) h0
  simpa [xCoord,hx] using h

def β := min (1/(2*√π)) (Real.arcosh 2 / √π)
lemma βpos : 0 < β := by have := Real.arcosh_pos (show (1:ℝ) < 2 by norm_num); unfold β; positivity

lemma rateZ {e t : ℝ} (he : 0 < e) (he' : e ≤ π/4) (ht : |t| ≤ π) :
    β*√|t| ≤ Real.arcosh (|Z t|/(π-e)) := by
  have ha : 0 < π-e := by linarith [Real.pi_pos]
  have hz : π-e < |Z t| := by rw [abs_z]; linarith [abs_nonneg t]
  rcases lt_or_ge |Z t| (2*(π-e)) with h|h
  · apply le_trans _ (near_rate ha hz h)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply (min_le_left ..).trans
      gcongr; linarith
    · gcongr; rw [abs_z]; linarith
  have hf : 2 ≤ |Z t|/(π-e) := (le_div_iff₀ ha).mpr h
  have hp := Real.arcosh_pos (show (1:ℝ) < 2 by norm_num)
  calc
    _ ≤ Real.arcosh 2 / √π * √π := mul_le_mul (min_le_right ..) (Real.sqrt_le_sqrt ht)
      (by positivity) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)
    _ ≤ _ := (Real.arcosh_le_arcosh (by norm_num) (by linarith)).mpr hf

def err (L : ℕ) (t : ℝ) :=
  2*size*Real.exp (-Real.log 2*L) + 1*Real.exp (-β*L*√|t|)

lemma error_bounds (L : ℕ) (t : ℝ) : 0 ≤ err L t ∧ err L t ≤ 2*size+1 := by
  have := size_nonneg
  have := βpos
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold err
  refine ⟨by positivity,add_le_add (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))) ?_⟩
  rw [one_mul,Real.exp_le_one_iff,neg_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

lemma F_eq {e t : ℝ} (he : 0 < e) (h : |t| ≠ e) (L : ℕ) :
    F L e t = N_L (π-e) L (π+t) / D_a (π-e) (π+t) := by
  rw [F,off (by rwa [abs_neg,abs_of_pos he]),threshold_one,sub_eq_add_neg]

lemma outer {e t : ℝ} (he : 0 < e) (he' : e ≤ π/4) (ht : |t| ≤ π) (ho : e ≤ |t|)
    {L : ℕ} (hL : 1 ≤ L) :
    ‖O L e t‖ ≤ 1 ∧ ‖F L e t - O L e t‖ ≤ err L t := by
  rcases ho.eq_or_lt with h|h
  · rw [O,ite_eq_left h.symm,sub_self,norm_zero]
    refine ⟨?_,(error_bounds ..).1⟩
    rw [F,boundary,ite_eq_right (by simp [he.ne'])]
    rcases le_total 0 t with hp|hp
    · rw [abs_of_nonneg hp] at h
      rw [ite_eq_right (by linarith : t ≠ -e),neg_neg,ite_eq_left h.symm]; simp
    rw [abs_of_nonpos hp] at h
    rw [ite_eq_left (by linarith : t = -e),norm_one]
  let a := π-e
  have ha : 0 < a := by unfold a; linarith [Real.pi_pos]
  have hx : |X t| < a := by rw [abs_x ht]; unfold a; linarith
  have hz : a < |Z t| := by rw [abs_z]; unfold a; linarith
  obtain ⟨hd,hb⟩ := dominant he he' ht h
  have hp := half ha ht
  have hp' : 0 < ‖D_a a (π+t)‖ := by linarith
  rw [O,ite_eq_right h.ne',F_eq he h.ne', (decomp he he' (by linarith [Real.pi_pos]) hL).2]
  constructor
  · rw [norm_div,(interior ha hx L).1]
    exact (div_le_one hp').mpr hb
  rw [← sub_div,add_right_comm,add_sub_cancel_right,norm_div]
  apply (div_le_iff₀ hp').mpr
  rw [err,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have hh := (RN_control (a := π-e) hL (by simpa [abs_of_pos he]) (by linarith) ht).1
    rw [show (1/2:ℝ)^L = Real.exp (-Real.log 2*L) by
      rw [mul_comm,Real.exp_natCast_mul,Real.exp_neg,Real.exp_log (by norm_num),one_div]] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ size * Real.exp (-Real.log 2*L) from mul_nonneg size_nonneg (Real.exp_pos _).le)])
  rw [exterior_norm ha hz,one_mul,mul_comm (Real.exp _)]
  apply mul_le_mul (hd.trans hb) _ (Real.exp_pos _).le (norm_nonneg _)
  rw [Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (rateZ he he' ht) (Nat.cast_nonneg (α := ℝ) L)]

lemma outer_bound {e t : ℝ} (he : 0 < e) (he' : e ≤ π/4) (ht : |t| ≤ π) (ho : e ≤ |t|)
    {L : ℕ} (hL : 1 ≤ L) : ‖F L e t‖ ≤ 2*size+2 := by
  obtain ⟨h1,h2⟩ := outer he he' ht ho hL
  linarith [(error_bounds L t).2,norm_le_norm_sub_add (F L e t) (O L e t)]

lemma closed_le {a x : ℝ} (ha : 0 < a) (hx : a < |x|) (L : ℕ) :
    ‖chanNum a L x‖ ≤ ‖chanDen a x‖ := by
  rw [exterior_norm ha hx]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.exp_le_one_iff,neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (Real.arcosh_nonneg ((one_lt_div ha).mpr hx).le))

lemma transition :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (L : ℕ) (e t : ℝ), 1 ≤ L → 0 < e → e ≤ r →
      e/2 ≤ |t| → |t| ≤ 3*e → ‖F L e t‖ ≤ C := by
  obtain ⟨r,A,hr,hA,h⟩ := RD_control
  have hs := size_nonneg
  refine ⟨min r (π/4),2*size+10+10*A*π,by positivity,by positivity,fun L e t hL he he' ht hu => ?_⟩
  obtain ⟨hr',he1⟩ := le_min_iff.mp he'
  have ht1 : |t| ≤ π := by linarith
  rcases le_or_gt e |t| with ho|ho
  · exact (outer_bound he he1 ht1 ho hL).trans (by nlinarith [Real.pi_pos])
  let a := π-e
  have ha : 0 < a := by unfold a; linarith
  have hx : a < |X t| := by rw [abs_x ht1]; unfold a; linarith
  have hz : a < |Z t| := by rw [abs_z]; unfold a; linarith
  have hm : 3*‖chanDen a (Z t)‖ ≤ 2*‖chanDen a (X t)‖ := by
    rw [exterior hx,exterior hz]
    have hp : 0 < X t ^2-a^2 := by nlinarith [sq_abs (X t)]
    have hp' : 0 < Z t ^2-a^2 := by nlinarith [sq_abs (Z t)]
    field_simp
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hp'.le,
      ← sq_abs (X t),← sq_abs (Z t),abs_x ht1,abs_z]
    unfold a
    nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le,sq_abs t,abs_nonneg t]
  have hd : ‖RD a t‖ ≤ A*π+1/2 := by
    have hh := (h e (by rwa [abs_of_pos he]) t ht1).1.trans (mul_le_mul_of_nonneg_left ht1 hA)
    apply (norm_le_norm_sub_add _ (1/2:ℂ)).trans
    exact add_le_add hh (by norm_num)
  have hn := (RN_control (a := a) hL (by unfold a; simpa [abs_of_pos he]) (by unfold a; linarith) ht1).1
  have hn' := hn.trans (mul_le_of_le_one_left hs (pow_le_one₀ (by norm_num) (by norm_num)))
  obtain ⟨h1,h2⟩ := decomp (t := t) he he1 (by linarith) hL
  have hb : ‖chanDen a (X t)‖ ≤ ‖D_a a (π+t)‖+‖RD a t‖+‖chanDen a (Z t)‖ := by
    have hg : chanDen a (X t) = D_a a (π+t)-RD a t-chanDen a (Z t) := by
      unfold a; rw [h1]; ring
    rw [hg]
    exact (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
  have hp := half ha ht1
  rw [F_eq he ho.ne,norm_div,h2]
  apply (div_le_iff₀ (show 0 < ‖D_a a (π+t)‖ by linarith)).mpr
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) (closed_le ha hz L)).trans
  change ‖RN a L t‖ + ‖chanNum a L (X t)‖ + ‖chanDen a (Z t)‖ ≤ _ * ‖D_a a (π+t)‖
  nlinarith only [hp,hm,hb,hn',hd,closed_le ha hx L,
    mul_le_mul_of_nonneg_left hp hs,mul_le_mul_of_nonneg_left hp (mul_nonneg hA Real.pi_pos.le)]
