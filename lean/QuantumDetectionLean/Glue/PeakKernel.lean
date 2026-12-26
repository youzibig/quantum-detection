module
public import QuantumDetectionLean.Glue.ClosedSeries
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

def c₀ := (√(2*π))⁻¹
def Y (e u : ℝ) := (1+u)*(2*π+e*(u-1))
def Hs (e u : ℝ) := (√(Y e u))⁻¹
def T (p : Plane) := 2*π-p.1*(1-p.2)
def R (p : Plane) := √((T p)^2-4*π^2*p.2)
def K (p : Plane) := 4*π/(R p*√(2*T p+2*R p))
def box := Icc (0:ℝ) (π/4) ×ˢ Icc (0:ℝ) (1/4)

lemma positive_Y {e u : ℝ} (he : e ∈ Icc 0 (π/4)) (hu : |u| < 1) : 0 < Y e u := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  exact mul_pos (by linarith) (by nlinarith [he.1,he.2,Real.pi_pos])

lemma difference {e u : ℝ} (he : e ∈ Icc 0 (π/4)) (hu : |u| < 1) :
    Hs e (-u)-Hs e u = u*K (e,u^2) := by
  have hp := positive_Y he hu
  have hm := positive_Y he (show |-u| < 1 by simpa)
  have he1 : R (e,u^2) = √(Y e u)*√(Y e (-u)) := by
    rw [← Real.sqrt_mul hp.le]
    unfold R T Y; congr 1; dsimp; ring
  have he2 : √(2*T (e,u^2)+2*R (e,u^2)) = √(Y e u)+√(Y e (-u)) := by
    rw [he1,← Real.sqrt_sq (show 0 ≤ √(Y e u)+√(Y e (-u)) by positivity)]
    congr 1
    rw [add_sq,Real.sq_sqrt hp.le,Real.sq_sqrt hm.le]
    unfold T Y; dsimp; ring
  unfold Hs K
  rw [he2,he1]
  have eq : (√(Y e u)-√(Y e (-u)))*(√(Y e u)+√(Y e (-u))) = 4*π*u := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hp.le,Real.sq_sqrt hm.le]
    unfold Y; ring
  field_simp
  linear_combination eq

lemma K_reg {p : Plane} (hp : p ∈ box) : ContDiffAt ℝ 1 K p ∧ 0 < K p := by
  have ht : π < T p := by unfold T; nlinarith [hp.1.1,hp.1.2,hp.2.1,Real.pi_pos]
  have ht' := Real.pi_pos.trans ht
  have hr : 0 < T p ^ 2 - 4*π^2*p.2 := by
    nlinarith [Real.pi_pos,hp.2.2,mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hp.2.2)]
  have hs : 0 < R p := Real.sqrt_pos.mpr hr
  have hc : ContDiffAt ℝ 1 T p := by unfold T; fun_prop
  have hu : ContDiffAt ℝ 1 R p := by unfold R; fun_prop (disch := positivity)
  exact ⟨by unfold K; fun_prop (disch := positivity),by unfold K; positivity⟩

lemma K_zero : K (0,0) = c₀ := by
  have hr : R (0,0) = 2*π := by simp [R,T,Real.sqrt_sq (by positivity : 0 ≤ 2*π)]
  rw [K,hr,show 2*T (0,0)+2*(2*π) = 2^2*(2*π) by simp [T]; ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  unfold c₀; field_simp; norm_num

lemma K_bounds :
    ∃ k C : ℝ, 0 < k ∧ 0 ≤ C ∧ ∀ e u : ℝ, e ∈ Icc 0 (π/4) → |u| ≤ 1/2 →
      k ≤ K (e,u^2) ∧ |K (e,u^2)-c₀| ≤ C*(e+u^2) := by
  have hc : ContDiffOn ℝ 1 K box := fun _ h => (K_reg h).1.contDiffWithinAt
  have hk : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have h0 : ((0:ℝ),(0:ℝ)) ∈ box :=
    ⟨⟨le_rfl,by positivity⟩,⟨le_rfl,by norm_num⟩⟩
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn ⟨_,h0⟩ hc.continuousOn
  obtain ⟨C,hC⟩ := hc.exists_lipschitzOnWith one_ne_zero ((convex_Icc ..).prod (convex_Icc ..)) hk
  refine ⟨K x,C,(K_reg hx).2,by positivity,fun e u he hu => ?_⟩
  have hp : (e,u^2) ∈ box := ⟨he,⟨sq_nonneg _,by nlinarith [sq_abs u,abs_nonneg u]⟩⟩
  have h := hC.dist_le_mul _ hp _ h0
  rw [Real.dist_eq,K_zero,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_nonneg he.1,abs_of_nonneg (sq_nonneg u)] at h
  exact ⟨hm hp,h.trans (mul_le_mul_of_nonneg_left (max_le (by nlinarith) (by linarith [he.1])) (by positivity))⟩

def den (s y : ℝ) : ℂ := RD (π-s^2) (s^2*(s*y)) + I*↑(y*K (s^2,(s*y)^2))

lemma den_bounds :
    ∃ r k B : ℝ, 0 < r ∧ 0 < k ∧ 0 ≤ B ∧ ∀ s y : ℝ, 0 < s → s^2 ≤ r → |s*y| ≤ 1/2 →
    k*(1+|y|) ≤ ‖den s y‖ ∧
    ‖den s y - (1/2+I*c₀*y)‖ ≤ B*s^2*(1+|y|)^3 := by
  obtain ⟨r,A,hr,hA,h⟩ := RD_control
  obtain ⟨k,B,hk,hB,hk'⟩ := K_bounds
  refine ⟨min (min r (π/4)) (1/(8*(A+1))),min (1/8) (k/2),A+B,by positivity,by positivity,
    by positivity,fun s y hs hs' hy => ?_⟩
  have he := (le_min_iff.mp hs').1
  have hs1 := (le_min_iff.mp he).2
  obtain ⟨hl,hu⟩ := hk' _ _ ⟨sq_nonneg s,hs1⟩ hy
  have ht : |s^2*(s*y)| ≤ s^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg s)]; nlinarith
  have hd := (h _ (by rw [abs_of_nonneg (sq_nonneg s)]; exact (le_min_iff.mp he).1)
    _ (ht.trans (by linarith [Real.pi_pos]))).1.trans (mul_le_mul_of_nonneg_left ht hA)
  let d := RD (π-s^2) (s^2*(s*y)) - 1/2
  let z := (1/2:ℂ)+I*↑(y*K (s^2,(s*y)^2))
  have eq : den s y = z+d := by unfold den z d; ring
  change ‖d‖ ≤ _ at hd
  constructor
  · have hh : A*s^2 ≤ 1/8 := by
      have hh := (le_div_iff₀ (by positivity)).mp (le_min_iff.mp hs').2
      nlinarith
    have hz : 1/2 ≤ ‖z‖ := by simpa [z] using re_le_norm z
    have hz' : |y| * k ≤ ‖z‖ := by
      have hx := abs_im_le_norm z
      simp [z,abs_mul,abs_of_pos (hk.trans_le hl)] at hx ⊢
      exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hx
    have hh' := norm_le_norm_sub_add z (-d)
    rw [sub_neg_eq_add,norm_neg,← eq] at hh'
    have hb := min_le_left (1/8:ℝ) (k/2)
    have hb' := mul_le_mul_of_nonneg_left (min_le_right (1/8:ℝ) (k/2)) (abs_nonneg y)
    linarith
  rw [eq,show z+d-(1/2+I*c₀*y) = d+I*y*↑(K (s^2,(s*y)^2)-c₀) by unfold z; push_cast; ring]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans (add_le_add hd (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) ?_
  rw [mul_pow s y,← sq_abs y]
  apply sub_nonneg.mp
  ring_nf
  positivity
