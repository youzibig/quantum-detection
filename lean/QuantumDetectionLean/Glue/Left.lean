module
public import QuantumDetectionLean.Glue.Boundary
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)


lemma closed_value (P : Channels) {s u : ℝ} (hs : 0 < s) (ha : s^2 < P.A) (hu : -1 < u) :
    let a := P.A - s^2
    let x := P.A + s^2*u
    (s:ℂ)*chanDen a x = -I*P.h u s ∧ (s:ℂ)*chanDen a (-x) = I*P.h u s ∧
    (s:ℂ)*chanNum a P.L x = -I*P.b u s ∧
    (s:ℂ)*chanNum a P.L (-x) = I*P.σ*P.b u s := by
  let a := P.A - s^2
  let x := P.A + s^2*u
  have ha0 : 0 < a := sub_pos.mpr ha
  have hx : a < x := by dsimp [a,x]; nlinarith [mul_pos (sq_pos_of_pos hs) (show 0 < 1+u by linarith)]
  have hx0 := ha0.trans hx
  have hx1 : a < |x| := by rwa [abs_of_pos hx0]
  have hx2 : a < |-x| := by rwa [abs_neg]
  have hroot : √(x^2-a^2) = s*√((1+u)*(2*P.A+s^2*(u-1))) := by
    rw [show x^2-a^2 = s^2*((1+u)*(2*P.A+s^2*(u-1))) by unfold x a; ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  obtain ⟨hh,hq⟩ := P.real_branch u s hu hs ha
  have hd : (s:ℂ)*chanDen a x = -I*P.h u s := by
    simp only [chanDen,ite_eq_right hx1.not_gt,ite_eq_left hx1,outH,ite_eq_left hx0.le,hroot,hh]
    push_cast; field_simp
  have hd' : (s:ℂ)*chanDen a (-x) = I*P.h u s := by
    simp only [chanDen,ite_eq_right hx2.not_gt,ite_eq_left hx2,outH,
      ite_eq_right (by linarith : ¬0 ≤ -x),neg_sq,hroot,hh]
    push_cast; field_simp
  have hb : P.b u s = P.h u s * (↑(Real.exp (-Real.arcosh (x/a))):ℂ)^P.L := by
    rw [b,hq,ofReal_div,← ofReal_pow,← Real.exp_natCast_mul,ofReal_exp]
    congr 2
    push_cast
    dsimp [x,a]
    field_simp
  refine ⟨hd,hd',?_,?_⟩
  · change (s:ℂ)*chanNum a P.L x = _
    rw [chanNum,← mul_assoc,hd,chanRho_out_band_eq_exp_arcosh ha0 hx1,abs_of_pos hx0,
      ite_eq_left hx0.le,hb]
    ring
  · change (s:ℂ)*chanNum a P.L (-x) = _
    rw [chanNum,← mul_assoc,hd',chanRho_out_band_eq_exp_arcosh ha0 hx2,abs_neg,abs_of_pos hx0,
      ite_eq_right (by linarith : ¬0 ≤ -x),hb,mul_pow,σ]
    ring

local notation "P" => mkChannels p L hp hL
lemma left_value {s u : ℝ} (hs : 0 < s) (hsmall : s^2 < π/4) (hu : |u| < 1) :
    boundary p L (-(s^2)) (s^2*u) = (P).N (u,s)/(P).D (u,s) := by
  have ha := pi_le hp
  have ht : |s^2*u| < s^2 := by
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hs)]
    exact mul_lt_of_lt_one_right (by positivity) hu
  have hA : s^2 < (P).A := by change s^2 < thresholdA p; linarith [Real.pi_pos]
  obtain ⟨hd,_,hn,_⟩ := closed_value (P) hs hA (abs_lt.mp hu).1
  obtain ⟨_,hd',_,hn'⟩ := closed_value (P) (u := -u) hs hA (by linarith [(abs_lt.mp hu).2])
  rw [show -((P).A+s^2*(-u)) = -(P).A+s^2*u by ring,ofReal_neg] at hd' hn'
  rw [raw p L hp hL (by rw [abs_neg,abs_of_pos (sq_pos_of_pos hs)]; exact hsmall.le)
    (by linarith [Real.pi_pos]) (by rw [abs_neg,abs_of_pos (sq_pos_of_pos hs)]; exact ht.ne)
    (w := 1) (by simp)]
  simp only [one_mul,neg_mul,← sub_eq_add_neg]
  rw [← mul_div_mul_left _ _ (ofReal_ne_zero.mpr hs.ne')]
  simp only [mul_add]
  simp only [show (P).A = thresholdA p from rfl,show (P).L = L from rfl] at hd hd' hn hn'
  rw [hd,hd',hn,hn']
  simp only [N,D,coords,ofReal_sub,ofReal_mul,ofReal_pow]
  simp only [mkChannels]
  ring
