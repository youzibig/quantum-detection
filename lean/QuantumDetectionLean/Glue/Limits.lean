module
public import QuantumDetectionLean.Glue.Boundary
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable (P : Channels)

lemma weighted {w : ℝ} (hw : |w| = 1) {b c F : ℂ}
    (hne : b^2 ≠ c^2) (he : (w:ℂ)*(b-c)^2 = F*(b^2-c^2)) :
    (b*(w:ℂ)^P.L+c*(-(w:ℂ))^P.L)/(b+c) = 1-P.o+P.o*F := by
  have hn : b+c ≠ 0 := by
    intro h
    apply hne
    rw [eq_neg_of_add_eq_zero_left h,neg_sq]
  have h : (w:ℂ)*(b-c) = F*(b+c) := by
    apply mul_right_cancel₀ (show b-c ≠ 0 from sub_ne_zero.mpr (fun e => hne (e ▸ rfl)))
    linear_combination he
  apply (div_eq_iff hn).mpr
  rcases Nat.even_or_odd P.L with hL|hL
  · rcases unit_cases hw with rfl|rfl <;> simp [o,hL,hL.neg_one_pow]
  · have ho : P.o = 1 := by simp [o,Nat.not_even_iff_odd.mpr hL]
    rw [ho,sub_self,zero_add,one_mul,← h]
    rcases unit_cases hw with rfl|rfl <;> simp [hL.neg_one_pow] <;> ring

lemma J_zero {τ z : ℝ} (hτ : |τ| = 1) (hz : |z| ≤ 1/2) :
    P.J τ (0,z) = 1-P.o+P.o*((τ:ℂ)*z-I*√(1-z^2)) := by
  have ha := P.pos
  have h1 : 0 < 1-z := by linarith [(abs_le.mp hz).2]
  have h2 : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  have hc : P.cl (0,z) = √(1-z)*√(2*P.A) := by simp [cl,Real.sqrt_mul h1.le]
  have ho : P.op (0,z) = √(1+z)*√(2*P.A) := by simp [op,Real.sqrt_mul h2.le]
  have hp : P.closedPhase τ (0,z) = τ := by simp [closedPhase,band,ha.ne']
  have hm : P.openPhase τ (0,z) = -(τ:ℂ) := by simp [openPhase,band,neg_div,ha.ne']
  have hA : (↑(√(2*P.A)):ℂ) ≠ 0 := by positivity
  have hs : √(1-z^2) = √(1+z)*√(1-z) := by rw [← Real.sqrt_mul h2.le]; congr 1; ring
  let b := -I*(τ:ℂ)*↑(√(1+z))
  let c := (↑(√(1-z)):ℂ)
  have hb : b^2 = -(1+(z:ℂ)) := by
    unfold b
    rw [mul_pow,mul_pow,neg_sq,I_sq,← ofReal_pow,unit_sq hτ,← ofReal_pow,Real.sq_sqrt h2.le]
    push_cast; ring
  have hd : c^2 = 1-(z:ℂ) := by rw [show c = _ from rfl,← ofReal_pow,Real.sq_sqrt h1.le]; push_cast; rfl
  have hne : b^2 ≠ c^2 := by
    rw [hb,hd]
    intro h
    have h' : (2:ℂ) = 0 := by linear_combination -h
    norm_num at h'
  have he : (τ:ℂ)*(b-c)^2 = ((τ:ℂ)*z-I*√(1-z^2))*(b^2-c^2) := by
    rw [sub_sq,hb,hd,hs,ofReal_mul]
    unfold b c
    rcases unit_cases hτ with rfl|rfl <;> push_cast <;> ring
  rw [← weighted P hτ hne he]
  unfold J
  rw [hp,hm,hc,ho]
  nth_rw 2 [← mul_div_mul_left _ _ hA]
  simp only [ofReal_zero,zero_mul,zero_sub,ofReal_mul,b,c]
  ring

lemma edge_reduce {κ τ d v : ℝ} (hu : 0 < 1+d*v^2) :
    let b := β (-κ*d) (κ*τ)*↑(√(2+d*v^2))
    let c := β κ (-κ*τ)*(v:ℂ)
    P.edge κ τ d (0,v) =
      (b*((κ*τ:ℝ):ℂ)^P.L+c*(-((κ*τ:ℝ):ℂ))^P.L)/(b+c) := by
  have ha := P.pos
  have hA : (↑(√(2*P.A)):ℂ) ≠ 0 := by positivity
  have hx : P.X κ d (0,v) = √(2*P.A) := by simp [X]
  have hy : P.Y κ d (0,v) = √(2+d*v^2)*√(2*P.A) := by
    simp [Y,Real.sqrt_mul (show 0 ≤ 2+d*v^2 by linarith)]
  have hp (w : Plane → ℝ) (b : ℂ) (l : ℝ) : P.phase κ τ d l w b (0,v) = l := by
    simp [phase,EA,ET,ha.ne']
  dsimp only
  rw [← mul_div_mul_left _ _ hA]
  simp only [edge,hp,hx,hy,zero_mul,ofReal_zero,zero_add,ofReal_mul,ofReal_neg]
  ring

lemma edge_zero {κ τ d v : ℝ} (hk : |κ| = 1) (ht : |τ| = 1) (hd : |d| = 1)
    (hu : 0 < 1+d*v^2) :
    P.edge κ τ d (0,v) = 1-P.o+P.o*
      (((κ:ℂ)*τ - (if d < 0 then (τ:ℂ) else I)*↑(√(2+d*v^2))*v)/↑(1+d*v^2:ℝ)) := by
  rw [edge_reduce P hu]
  have hden : (↑(1+d*v^2:ℝ):ℂ) ≠ 0 := by positivity
  have hsq : (↑(√(2+d*v^2)):ℂ)^2 = 2+(d:ℂ)*v^2 := by
    rw [← ofReal_pow,Real.sq_sqrt (by linarith)]
    push_cast; rfl
  have hτ : (τ:ℂ)^2 = 1 := by rw [← ofReal_pow,unit_sq ht,ofReal_one]
  have hτ3 : (τ:ℂ)^3 = τ := by rw [pow_succ,hτ,one_mul]
  apply weighted P (by rw [abs_mul,hk,ht,one_mul] : |κ*τ| = 1)
  · rcases unit_cases hk with rfl|rfl <;> rcases unit_cases hd with rfl|rfl <;>
      norm_num at hsq hden <;> norm_num [β,mul_pow,I_sq,hτ,hsq] <;> intro he
    all_goals
      first
      | apply hden; linear_combination he/2
      | apply hden; linear_combination -he/2
  · rw [div_mul_eq_mul_div,eq_div_iff hden,sub_sq]
    rcases unit_cases hk with rfl|rfl <;> rcases unit_cases hd with rfl|rfl <;>
      norm_num at hsq <;> norm_num [β,mul_pow,I_sq,hτ,hsq] <;> ring_nf
    all_goals simp only [hτ,hτ3,I_sq]
    all_goals ring

lemma edge_profile {κ τ d v : ℝ} (hk : |κ| = 1) (ht : |τ| = 1) (hd : |d| = 1)
    (hv : 0 ≤ v) (hu : 0 < 1+d*v^2) :
    let u := τ*(1+d*v^2)
    P.edge κ τ d (0,v) = 1-P.o+P.o*Bessel.f u + P.o*((κ:ℂ)-1)/u := by
  let U := 1+d*v^2
  let Y := √(2+d*v^2)
  have hy : 0 < Y := Real.sqrt_pos.mpr (by linarith)
  have hy2 : Y^2 = 2+d*v^2 := Real.sq_sqrt (by linarith)
  have hU : 0 < U := hu
  have hn : (↑U:ℂ) ≠ 0 := by positivity
  have huabs : |τ*U| = U := by rw [abs_mul,ht,one_mul,abs_of_pos hU]
  have hq : (τ*U)^2 = U^2 := by rw [mul_pow,unit_sq ht,one_mul]
  rw [edge_zero P hk ht hd hu]
  change 1-P.o+P.o*(((κ:ℂ)*τ - (if d < 0 then (τ:ℂ) else I)*Y*v)/U) =
    1-P.o+P.o*Bessel.f (τ*U) + P.o*((κ:ℂ)-1)/↑(τ*U:ℝ)
  unfold Bessel.f
  rw [huabs,hq]
  rcases unit_cases hd with rfl|rfl
  · have hs : √(1-(U^2)⁻¹) = Y*v/U := by
      have hh : 1-(U^2)⁻¹ = (Y*v/U)^2 := by
        rw [div_pow,mul_pow,hy2]
        field_simp
        unfold U
        ring
      rw [hh,Real.sqrt_sq (by positivity)]
    rw [hs,ite_eq_right (by norm_num : ¬(1:ℝ)<0)]
    by_cases h : U ≤ 1
    · have h0 : v = 0 := by unfold U at h; nlinarith
      rw [ite_eq_left h,h0,show U = 1 by simp [U,h0]]
      rcases unit_cases ht with rfl|rfl <;> norm_num <;> ring
    rw [ite_eq_right h]
    rcases unit_cases ht with rfl|rfl <;> push_cast <;> field_simp <;> ring
  · have hs : √(1-U^2) = Y*v := by
      rw [show 1-U^2 = (Y*v)^2 by rw [mul_pow,hy2]; unfold U; ring,Real.sqrt_sq (by positivity)]
    have hf : U/(1+√(1-U^2)) = (1-Y*v)/U := by
      rw [hs,div_eq_div_iff (by positivity) hU.ne']
      have hy3 : (Y*v)^2 = 1-U^2 := by rw [mul_pow,hy2]; unfold U; ring
      nlinarith
    rw [ite_eq_left (show U ≤ 1 by unfold U; nlinarith),ite_eq_left (by norm_num : (-1:ℝ)<0),
      mul_div_assoc, hf]
    rcases unit_cases ht with rfl|rfl <;> push_cast <;> field_simp <;> ring
