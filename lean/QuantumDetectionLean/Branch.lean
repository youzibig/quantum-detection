module
public import QuantumDetectionLean.Profile

public import Mathlib.Analysis.SpecialFunctions.Arcosh
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

lemma rt_real {x : ℝ} (h : 0 ≤ x) : rt x = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow,ofReal_cpow h]; simp [rt]
lemma shape_inner {u : ℝ} (hu : |u| ≤ 1) :
    shape u = ((u / (1 + Real.sqrt (1-u^2)) : ℝ) : ℂ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  rw [shape,← ofReal_one,← ofReal_add,← ofReal_sub,rt_real (by linarith),rt_real (by linarith),
    ← ofReal_mul,← Real.sqrt_mul (by linarith),show (1+u)*(1-u) = 1-u^2 by ring]
  push_cast; rfl

namespace Channels
variable (P : Channels)
theorem real_branch (u s : ℝ) (hu : -1 < u) (hs : 0 < s) (hA : s^2 < P.A) :
    P.h u s = ((Real.sqrt ((1+u)*(2*P.A+s^2*(u-1))))⁻¹ : ℝ) ∧
    P.q u s = ((Real.arcosh ((P.A+s^2*u)/(P.A-s^2)) / s : ℝ) : ℂ) := by
  let Y := 1+s^2*(u-1)/(2*P.A)
  have a := P.pos
  have b : 0 < P.A-s^2 := by linarith
  have d : 0 < 1+u := by linarith
  have y0 : 0 < Y := by
    unfold Y
    field_simp
    nlinarith [mul_pos (sq_pos_of_pos hs) d]
  let W := Real.sqrt (1+u)*Real.sqrt Y/P.c
  have wp : 0 < W := div_pos (by positivity) P.cp
  have ew : P.w u s / P.c = (W : ℂ) := by
    have e : P.y u s = (Y : ℂ) := by simp [Y,y]
    rw [w,e,← ofReal_one,← ofReal_add,rt_real d.le,rt_real y0.le]
    simp [W]
  have hw : W^2 = (1+u)*(2*P.A+s^2*(u-1)) := by
    have e := P.rad u s
    rw [ew] at e
    exact_mod_cast e
  constructor
  · rw [← hw,Real.sqrt_sq wp.le,ofReal_inv,← ew,h,inv_div]
  let X := (P.A+s^2*u)/(P.A-s^2)
  have xp : 1 ≤ X := by
    unfold X; rw [le_div_iff₀ b]
    nlinarith [mul_pos (sq_pos_of_pos hs) d]
  have ex : Real.sqrt (X^2-1) = s*W/(P.A-s^2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).mpr
    unfold X
    field_simp
    linear_combination -s^2*hw
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hs.ne')
  rw [q_log,ofReal_div,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hs.ne'),Real.arcosh,
    ofReal_log (show 0 ≤ X + Real.sqrt (X^2-1) by linarith [Real.sqrt_nonneg (X^2-1)])]
  rw [ex,j,ew]
  have bn : (P.A:ℂ)-s^2 ≠ 0 := by exact_mod_cast b.ne'
  congr 1
  unfold X
  push_cast
  field_simp
  ring

lemma h_rad (u s : ℂ) : P.h u s ^ 2 = ((1+u)*(2*P.A+s^2*(u-1)))⁻¹ := by
  rw [← P.rad,← inv_pow,inv_div,h]

namespace Root
variable {P} (Z : P.Root)
lemma periodic (s : ℂ) : Function.Periodic (Z.B s) (2*Real.pi) := by
  intro t
  unfold B
  rw [show -I*s^2*Z.z s + I*(t+2*Real.pi) =
    -I*s^2*Z.z s + I*t + 2*Real.pi*I by ring,exp_periodic]

def Bn (s : ℝ) (n : ℕ) := I*(s:ℂ)^2*Z.r s * (Real.exp (-Z.alpha s) : ℂ)^n

lemma fourier_B : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℂ, t.im ≤ 0 →
    HasSum (fun n : ℕ => Z.Bn s (n+1) * (exp (-I*t))^(n+1)) (Z.B s t) := by
  filter_upwards [Z.height] with s h t ht
  let v := (Real.exp (-Z.alpha s) : ℂ) * exp (-I*t)
  have hv : ‖v‖ < 1 := by
    simp [v,norm_exp,← Real.exp_add]; linarith [h.2.1]
  have hv0 : v ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne') (exp_ne_zero _)
  have he : exp (-I*(s:ℂ)^2*Z.z s + I*t) = v⁻¹ := by
    rw [← h.2.2]
    simp [v,ofReal_exp,← exp_add,← exp_neg,add_comm]
  have hn := sub_ne_zero.mpr (show 1 ≠ v from fun h' => by rw [← h',norm_one] at hv; exact lt_irrefl _ hv)
  convert ((hasSum_geometric_of_norm_lt_one hv).mul_left (I*(s:ℂ)^2*Z.r s*v)) using 1
  · ext n
    simp only [Bn,v,mul_pow,pow_succ]; ring
  · rw [B,he,show v⁻¹-1 = (1-v)/v by field_simp]
    field_simp
