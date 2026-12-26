module
public import QuantumDetectionLean.Upstream

public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

def rt (z : ℂ) := z ^ (2⁻¹ : ℂ)
@[simp] lemma rt_one : rt 1 = 1 := one_cpow _
lemma rt_sq (z : ℂ) : rt z ^ 2 = z := by
  unfold rt
  rw [← cpow_mul_nat]
  norm_num

lemma art : AnalyticAt ℂ rt 1 :=
  analyticAt_id.cpow analyticAt_const (by simp)

lemma drt : HasDerivAt rt (1/2) 1 := by
  have hd := art.differentiableAt.hasDerivAt
  have h := (hd.pow 2).unique (show HasDerivAt (fun z => rt z ^ 2) 1 1 by
    simp_rw [rt_sq]; exact hasDerivAt_id' _)
  simp at h
  convert hd using 1
  linear_combination -h / 2

lemma rt_conj {z : ℂ} (hz : z ∈ slitPlane) : rt (conj z) = conj (rt z) := by
  simp [map_ofNat, rt, conj_cpow z _ (slitPlane_arg_ne_pi hz)]

namespace Channels
variable (P : Channels)
def c := (Real.sqrt (2*P.A))⁻¹
lemma cp : 0 < P.c := by have := P.pos; unfold c; positivity
lemma cn : (P.c : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.cp.ne'
def lam := P.R / P.c
lemma lp : 0 < P.lam := div_pos P.rpos P.cp
def o : ℂ := if Even P.L then 0 else 1
def σ : ℂ := (-1 : ℂ)^P.L
lemma sign : P.σ = 1 - 2*P.o := by
  rcases Nat.even_or_odd P.L with h|h
  · simp [σ, o, h, h.neg_one_pow]
  · simp [σ, o, h.neg_one_pow, Nat.not_even_iff_odd.mpr h]; ring

def coords (x : ℂ × ℂ) : ℂ × ℂ := (P.A - x.2^2, x.2^2*x.1)
def y (u s : ℂ) := 1 + s^2*(u-1)/(2*P.A)
def w (u s : ℂ) := rt (1+u) * rt (P.y u s)
def h (u s : ℂ) := (P.c : ℂ) / P.w u s
def j (u s : ℂ) := (s*(1+u) + P.w u s / P.c) / (P.A - s^2)
def q (u s : ℂ) := P.j u s * dslope log 1 (1 + s * P.j u s)
def b (u s : ℂ) := P.h u s * exp (-(P.L : ℂ)*s*P.q u s)
def D (x : ℂ × ℂ) := x.2 * P.Dreg (P.coords x) - I*(P.h x.1 x.2 - P.h (-x.1) x.2)
def N (x : ℂ × ℂ) := x.2 * P.Nreg (P.coords x) - I*(P.b x.1 x.2 - P.σ * P.b (-x.1) x.2)

lemma q_log (u s : ℂ) : s * P.q u s = log (1 + s * P.j u s) := by
  simpa [q, mul_assoc] using sub_smul_dslope log 1 (1 + s * P.j u s)

lemma rad (u s : ℂ) :
    (P.w u s / P.c)^2 = (1+u)*(2*P.A+s^2*(u-1)) := by
  have hc : (P.c : ℂ)^2 = (2*P.A : ℂ)⁻¹ := by
    have := P.pos
    rw [← ofReal_pow,c,inv_pow,Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hn := ofReal_ne_zero.mpr P.pos.ne'
  rw [div_pow,hc,w,mul_pow,rt_sq,rt_sq,y]
  field_simp

lemma coordinates : AnalyticAt ℂ P.coords 0 := (analyticAt_const.sub (analyticAt_snd.pow 2)).prod ((analyticAt_snd.pow 2).mul analyticAt_fst)
@[simp] lemma co_zero : P.coords 0 = ((P.A : ℂ),0) := by simp [coords]
lemma ay : AnalyticAt ℂ (fun x : ℂ × ℂ => P.y x.1 x.2) 0 := by
  have := ofReal_ne_zero.mpr P.pos.ne'
  exact analyticAt_const.add ((((analyticAt_snd.pow 2).mul (analyticAt_fst.sub analyticAt_const))).div analyticAt_const (by simp [*]))
lemma aw : AnalyticAt ℂ (fun x : ℂ × ℂ => P.w x.1 x.2) 0 :=
  (art.comp_of_eq (analyticAt_const.add analyticAt_fst) (by simp)).mul
    (art.comp_of_eq P.ay (by simp [y]))
lemma ah : AnalyticAt ℂ (fun x : ℂ × ℂ => P.h x.1 x.2) 0 :=
  analyticAt_const.div P.aw (by simp [w,y])
lemma aq : AnalyticAt ℂ (fun x : ℂ × ℂ => P.q x.1 x.2) 0 := by
  have aj : AnalyticAt ℂ (fun x : ℂ × ℂ => P.j x.1 x.2) 0 :=
    ((analyticAt_snd.mul (analyticAt_const.add analyticAt_fst)).add
      (P.aw.div analyticAt_const P.cn)).div (analyticAt_const.sub (analyticAt_snd.pow 2))
        (by simp [P.pos.ne'])
  exact aj.mul (((analyticAt_clog (z := 1) (by simp)).dslope 1).comp_of_eq
    (analyticAt_const.add (analyticAt_snd.mul aj)) (by simp))
lemma ab : AnalyticAt ℂ (fun x : ℂ × ℂ => P.b x.1 x.2) 0 :=
  P.ah.mul (((analyticAt_const.mul analyticAt_snd).mul P.aq).cexp)
lemma flip : AnalyticAt ℂ (fun x : ℂ × ℂ => (-x.1,x.2)) 0 := analyticAt_fst.neg.prod analyticAt_snd
lemma analyticD : AnalyticAt ℂ P.D 0 :=
  (analyticAt_snd.mul (P.ad.comp_of_eq P.coordinates P.co_zero)).sub
    (analyticAt_const.mul (P.ah.sub (P.ah.comp_of_eq flip (by simp))))
lemma analyticN : AnalyticAt ℂ P.N 0 :=
  (analyticAt_snd.mul (P.an.comp_of_eq P.coordinates P.co_zero)).sub
    (analyticAt_const.mul (P.ab.sub (analyticAt_const.mul (P.ab.comp_of_eq flip (by simp)))))

@[simp] lemma Dzero : P.D 0 = 0 := by simp [D]
lemma reflect : ∀ᶠ x : ℂ × ℂ in 𝓝 0,
    P.D (-conj x.1, conj x.2) = conj (P.D x) := by
  have hh : ∀ᶠ x : ℂ × ℂ in 𝓝 0, P.h (conj x.1) (conj x.2) = conj (P.h x.1 x.2) := by
    have a : ContinuousAt (fun x : ℂ × ℂ => 1+x.1) 0 := by fun_prop
    filter_upwards [a.eventually (isOpen_slitPlane.eventually_mem (by simp)),
      P.ay.continuousAt.eventually (isOpen_slitPlane.eventually_mem (by simp [y]))] with x h1 h2
    have hy : P.y (conj x.1) (conj x.2) = conj (P.y x.1 x.2) := by simp [map_ofNat,y]
    simp only [h,w,hy,show 1+conj x.1 = conj (1+x.1) by simp,rt_conj h1,rt_conj h2,
      map_div₀,map_mul,conj_ofReal]
  have hc : Tendsto P.coords (𝓝 0) (𝓝 ((P.A : ℂ),0)) := by simpa using P.coordinates.continuousAt.tendsto
  have hf := flip.continuousAt.tendsto
  simp only [Prod.fst_zero,Prod.snd_zero,neg_zero,Prod.mk_zero_zero] at hf
  filter_upwards [hh,hf.eventually hh,hc.eventually P.reflection] with x h1 h2 hr
  have he : P.coords (-conj x.1,conj x.2) = (conj (P.coords x).1,-conj (P.coords x).2) := by
    simp [coords]
  simp only [map_neg] at h2
  simp only [D,he,hr,neg_neg,h1,h2,map_sub,map_mul,conj_I]
  ring
