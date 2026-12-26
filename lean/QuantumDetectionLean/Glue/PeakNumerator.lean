module
public import QuantumDetectionLean.Glue.PeakKernel
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

abbrev channel (L : ℕ) (hL : 1 ≤ L) := mkChannels 1 L le_rfl hL
def Q (s u : ℝ) := Real.arcosh ((π+s^2*u)/(π-s^2)) / s
def q₀ := √(2/π)
lemma cpos : 0 < c₀ := by unfold c₀; positivity

lemma parts {L : ℕ} (hL : 1 ≤ L) {s u : ℝ} (hs : 0 < s) (he : s^2 < π)
    (hu : -1 < u) :
    (channel L hL).h u s = ↑(Hs (s^2) u) ∧ (channel L hL).q u s = ↑(Q s u) := by
  have ha : (channel L hL).A = π := threshold_one
  simpa only [ha,Hs,Y,Q] using (channel L hL).real_branch u s hu hs (he.trans_eq ha.symm)

lemma qpos {s u : ℝ} (hs : 0 < s) (he : s^2 < π) (hu : -1 < u) : 0 ≤ Q s u := by
  refine div_nonneg (Real.arcosh_nonneg ((le_div_iff₀ (by linarith : 0 < π-s^2)).mpr ?_)) hs.le
  nlinarith [mul_pos (sq_pos_of_pos hs) (show 0 < 1+u by linarith)]

lemma local_parts :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ s u : ℝ, 0 < s → s^2 < π → -1 < u → |u|+s < r →
    |Hs (s^2) u-c₀| ≤ C*(|u|+s) ∧ |Q s u-q₀| ≤ C*(|u|+s) := by
  let P := channel 1 le_rfl
  have ha : P.A = π := threshold_one
  have hc : P.c = c₀ := by rw [c,ha]; rfl
  have hh : P.h 0 0 = c₀ := by simp [h,w,y,hc]
  have hq : P.q 0 0 = q₀ := by
    have eq : 1/c₀/π = q₀ := by
      unfold c₀ q₀
      rw [one_div,inv_inv,Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num)]
      field_simp
      nlinarith [Real.sq_sqrt Real.pi_pos.le]
    simp only [q,zero_mul,add_zero,dslope_same,Complex.deriv_log (by simp : (1:ℂ) ∈ slitPlane),
      inv_one,mul_one,j,w,y,zero_pow (by decide : 2 ≠ 0),zero_div,rt_one,zero_add,sub_zero,hc,ha]
    rw [← eq]; push_cast; ring
  obtain ⟨C,hC,h⟩ := (P.ah.prod P.aq).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp h.bound
  refine ⟨r,C,hr,hC,fun s u hs he hu hd => ?_⟩
  have hm : ‖((u:ℂ),(s:ℂ))‖ ≤ |u|+s := by
    simp [Prod.norm_def,abs_of_pos hs]; linarith [abs_nonneg u]
  have hx := (hb ((u:ℂ),(s:ℂ)) (by rw [Metric.mem_ball,dist_zero_right]; exact hm.trans_lt hd))
  obtain ⟨h1,h2⟩ := parts (L := 1) le_rfl hs he hu
  simp only [P,Prod.fst_zero,Prod.snd_zero,h1,h2,sub_zero] at hx
  change ‖((↑(Hs (s^2) u):ℂ),(↑(Q s u):ℂ)) - (P.h 0 0,P.q 0 0)‖ ≤ _ at hx
  rw [hh,hq,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,← ofReal_sub,← ofReal_sub,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hx
  exact max_le_iff.mp (hx.trans (mul_le_mul_of_nonneg_left hm hC.le))

lemma exp_neg_lip {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x-Real.exp y| ≤ |x-y| := by
  have bound (a b : ℝ) (ha : a ≤ 0) : Real.exp a - Real.exp b ≤ |a-b| := by
    have h := Real.add_one_le_exp (b-a)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (Real.exp_pos a).le,
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ha) (abs_nonneg (a-b))]
  exact abs_sub_le_iff.mpr ⟨bound _ _ hx,by rw [abs_sub_comm]; exact bound _ _ hy⟩

def B (L : ℕ) (s u : ℝ) := Hs (s^2) u * Real.exp (-((L:ℝ)*s)*Q s u)
def B₀ (L : ℕ) (s : ℝ) := c₀ * Real.exp (-((L:ℝ)*s)*q₀)

lemma b_bound {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (s u : ℝ), 0 < s → s^2 ≤ π/4 → |u| ≤ 1/2 → L*s ≤ M →
    |B L s u - B₀ L s| ≤ C*(|u|+s) := by
  obtain ⟨r,C,hr,hC,h⟩ := local_parts
  have hc := cpos
  refine ⟨C+c₀*M*C+(1+c₀)/r,by positivity,fun L s u hs he hu hl => ?_⟩
  have hu1 : -1 < u := by linarith [(abs_le.mp hu).1]
  have he1 : s^2 < π := by linarith [Real.pi_pos]
  have hq := qpos hs he1 hu1
  have hq0 : 0 ≤ q₀ := by unfold q₀; positivity
  have hn : -((L:ℝ)*s)*Q s u ≤ 0 := by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  have hn' : -((L:ℝ)*s)*q₀ ≤ 0 := by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  have h1 := Real.exp_le_one_iff.mpr hn
  have h2 := Real.exp_le_one_iff.mpr hn'
  by_cases hd : |u|+s < r
  · obtain ⟨ha,hb⟩ := h _ _ hs he1 hu1 hd
    have hh := exp_neg_lip hn hn'
    rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)*s)] at hh
    have hg := hh.trans (mul_le_mul hl hb (abs_nonneg _) hM.le)
    unfold B B₀
    rw [show ∀ x y : ℝ, Hs (s^2) u * x - c₀*y = (Hs (s^2) u-c₀)*x+c₀*(x-y) by intros; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (Real.exp_pos _)]
    nlinarith only [mul_le_mul ha h1 (Real.exp_pos _).le (by positivity),
      mul_le_mul_of_nonneg_left hg hc.le,
      mul_nonneg (show 0 ≤ (1+c₀)/r by positivity) (show 0 ≤ |u|+s by positivity)]
  have hy : 1 ≤ Y (s^2) u := by
    have hu' := (abs_le.mp hu).1
    have hv : 2 ≤ 2*π+s^2*(u-1) := by nlinarith [Real.pi_gt_three]
    unfold Y; nlinarith
  have hf : Hs (s^2) u ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hy)
  have hp : 0 ≤ Hs (s^2) u := by unfold Hs; positivity
  have hh : |B L s u - B₀ L s| ≤ 1+c₀ := by
    refine (abs_sub _ _).trans ?_
    rw [B,B₀,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact add_le_add ((mul_le_of_le_one_left (Real.exp_pos _).le hf).trans h1) (mul_le_of_le_one_right hc.le h2)
  apply hh.trans
  calc
    _ = (1+c₀)/r*r := (div_mul_cancel₀ _ hr.ne').symm
    _ ≤ _ := mul_le_mul (by linarith [show 0 < c₀*M*C by positivity]) (le_of_not_gt hd)
      hr.le (by positivity)

def num (L : ℕ) (s y : ℝ) : ℂ :=
  s * RN (π-s^2) L (s^2*(s*y)) - I*(↑(B L s (s*y))-(-1:ℂ)^L * ↑(B L s (-(s*y))))

def lead (L : ℕ) (e : ℝ) : ℂ :=
  -2*I*c₀*oddInd L*Complex.exp (-↑((L:ℝ)*√(2*e/π)))

lemma lead_eq (L : ℕ) {s : ℝ} (hs : 0 < s) :
    lead L (s^2) = -I*(↑(B₀ L s)-(-1:ℂ)^L * ↑(B₀ L s)) := by
  have he : √(2*s^2/π) = s*q₀ := by
    rw [show 2*s^2/π = s^2*(2/π) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]; rfl
  rw [lead,he,B₀,neg_mul,mul_assoc]
  push_cast
  rcases Nat.even_or_odd L with h|h
  · simp [h.neg_one_pow,oddInd,Nat.not_odd_iff_even.mpr h]
  · simp [h.neg_one_pow,oddInd,h]; ring_nf

lemma num_bound {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (s y : ℝ), 1 ≤ L → 0 < s → s^2 ≤ π/4 →
      |s*y| ≤ 1/2 → L*s ≤ M →
      ‖num L s y - lead L (s^2)‖ ≤ C*s*(1+|y|) := by
  obtain ⟨C,hC,h⟩ := b_bound hM
  have hz := size_nonneg
  refine ⟨size+2*C,by positivity,fun L s y hL hs he hy hl => ?_⟩
  have hp := h L s _ hs he hy hl
  have hm := h L s (-(s*y)) hs he (by rwa [abs_neg]) hl
  rw [abs_neg] at hm
  have ht : |s^2*(s*y)| ≤ π := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg s)]; nlinarith [Real.pi_pos]
  have hr := (RN_control (a := π-s^2) hL (by simpa [abs_of_nonneg (sq_nonneg s)])
    (by nlinarith) ht).1.trans (mul_le_of_le_one_left hz (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [lead_eq L hs,num,show ∀ z x y b a : ℂ, z-I*(x-a*y)- -I*(b-a*b) =
      z-I*((x-b)-a*(y-b)) by intros; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr hs.le) (norm_sub_le ..)).trans ?_
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,← ofReal_sub,← ofReal_sub,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add le_rfl (add_le_add hp hm)).trans ?_
  rw [abs_mul,abs_of_pos hs]
  nlinarith only [show 0 ≤ size*s*|y| by positivity]

lemma quotient {L : ℕ} (hL : 1 ≤ L) {s y : ℝ} (hs : 0 < s)
    (he : s^2 < π/4) (hy : |s*y| ≤ 1/2) :
    (s:ℂ)*boundary 1 L (-(s^2)) (s^2*(s*y)) = num L s y / den s y := by
  let P := channel L hL
  have ha : P.A = π := threshold_one
  have hb : P.L = L := rfl
  have hpart (u : ℝ) (hu : -1 < u) : P.h u s = ↑(Hs (s^2) u) ∧ P.b u s = ↑(B L s u) := by
    obtain ⟨hh,hq⟩ := parts hL hs (by linarith [Real.pi_pos]) hu
    change P.h u s = _ at hh
    change P.q u s = _ at hq
    refine ⟨hh,?_⟩
    rw [b,hh,hq,hb,B]; push_cast; ring_nf
  have h1 := hpart (s*y) (by linarith [(abs_le.mp hy).1])
  have h2 := hpart (-(s*y)) (by linarith [(abs_le.mp hy).2])
  have h3 := difference (e := s^2) (u := s*y) ⟨sq_nonneg _,he.le⟩ (by linarith)
  have hn : P.N (↑(s*y),s) = num L s y := by
    simp only [N,coords,← ofReal_neg,h1.2,h2.2,ha,σ,hb,num,RN]
    push_cast
    rfl
  have hd : P.D (↑(s*y),s) = (s:ℂ)*den s y := by
    simp only [D,coords,← ofReal_neg,h1.1,h2.1,ha]
    rw [← ofReal_sub,← neg_sub (Hs _ (-(s*y))) (Hs _ (s*y)),h3]
    simp only [P,mkChannels]
    unfold den RD
    push_cast; ring
  rw [left_value le_rfl hL hs he (by linarith),hn,hd,← mul_div_assoc,
    mul_div_mul_left _ _ (ofReal_ne_zero.mpr hs.ne')]
