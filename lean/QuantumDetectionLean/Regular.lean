module
public import QuantumDetectionLean.Division

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

lemma q_mul (F : Pair → ℂ) (z : ℂ → ℂ) (x : Pair) :
    (x.1-z x.2)*quotient F z x = F x - F (z x.2,x.2) :=
  sub_smul_dslope (fun u => F (u,x.2)) (z x.2) x.1

def ex := dslope exp 0
@[simp] lemma ex0 : ex 0 = 1 := by simp [ex]
lemma aex : AnalyticAt ℂ ex 0 := (analyticAt_id.cexp).dslope 0
def corr := dslope (fun a => (ex a)⁻¹) 0
lemma acorr : AnalyticAt ℂ corr 0 := (aex.inv (by simp)).dslope 0

def shape (u : ℂ) := u / (1 + rt (1+u)*rt (1-u))
lemma ashape : AnalyticAt ℂ shape 0 :=
  analyticAt_id.div (analyticAt_const.add
    ((art.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).mul
     (art.comp_of_eq (analyticAt_const.sub analyticAt_id) (by simp)))) (by simp)

namespace Channels.Root
variable {P : Channels} (Z : P.Root)
def D₁ := quotient P.D Z.z
def K (x : Pair) := P.N x / Z.D₁ x
def r (s : ℂ) := Z.K (Z.z s,s)
def argB (x : Pair) := I*x.2^2*(x.1-Z.z x.2)
def regular (x : Pair) := quotient Z.K Z.z x - Z.r x.2 * (I*x.2^2) * corr (Z.argB x)
def B (s t : ℂ) := I*s^2*Z.r s / (exp (-I*s^2*Z.z s + I*t) - 1)
def Fminus (s t : ℂ) := P.N (t/s^2,s) / P.D (t/s^2,s)
def T (s t : ℂ) := Fminus (P := P) s t - Z.B s t
lemma d10 : Z.D₁ 0 = I*P.c := by
  simp [D₁,quotient,Z.z0,P.du.deriv]
lemma d1smooth : ContDiffAt ℂ 3 Z.D₁ 0 :=
  smooth_quotient (n := 3) P.analyticD.contDiffAt Z.az Z.z0
lemma ksmooth : ContDiffAt ℂ 3 Z.K 0 :=
  P.analyticN.contDiffAt.div Z.d1smooth (by rw [Z.d10]; exact mul_ne_zero I_ne_zero P.cn)
lemma graph : AnalyticAt ℂ (fun s => (Z.z s,s)) 0 := Z.az.prod analyticAt_id
lemma rsmooth : ContDiffAt ℂ 3 Z.r 0 := by
  have h : ContDiffAt ℂ 3 Z.K (Z.z 0,0) := by rw [Z.z0]; exact Z.ksmooth
  exact h.comp (f := fun s => (Z.z s,s)) _ Z.graph.contDiffAt
lemma residue : ∀ s, Z.r s = P.N (Z.z s,s) / deriv (fun u => P.D (u,s)) (Z.z s) := by
  intro s
  simp [r,K,D₁,quotient]
lemma rzero : Z.r 0 = -2*P.o := by
  unfold r K
  rw [Z.z0,show ((0:ℂ),(0:ℂ)) = 0 from rfl,Z.d10,div_eq_iff (mul_ne_zero I_ne_zero P.cn)]
  simp [N,b,h,w,y,P.sign]
  ring
lemma residue_estimate : (fun s => Z.r s - -2*P.o) =O[𝓝 (0:ℂ)] (fun s => s) := by
  simpa only [Z.rzero,sub_zero] using (Z.rsmooth.differentiableAt (by decide)).isBigO_sub
lemma argA : AnalyticAt ℂ Z.argB 0 :=
  (analyticAt_const.mul (analyticAt_snd.pow 2)).mul
    (analyticAt_fst.sub (Z.az.comp_of_eq analyticAt_snd rfl))
lemma smooth : ContDiffAt ℂ 2 Z.regular 0 := by
  have hq : ContDiffAt ℂ 2 (quotient Z.K Z.z) 0 :=
    smooth_quotient (n := 2) Z.ksmooth Z.az Z.z0
  have hs : ContDiffAt ℂ 2 (fun x : Pair => Z.r x.2) 0 :=
    ContDiffAt.comp (0:Pair) (f := Prod.snd) (g := Z.r) (Z.rsmooth.of_le (by decide)) contDiffAt_snd
  exact hq.sub ((hs.mul (contDiffAt_const.mul (contDiffAt_snd.pow 2))).mul
    (acorr.comp_of_eq Z.argA (by simp [argB])).contDiffAt)

lemma B_identity (u s : ℂ) (hs : s ≠ 0) (hu : u ≠ Z.z s)
    (he : ex (Z.argB (u,s)) ≠ 0) :
    (u-Z.z s)*Z.B s (s^2*u) = Z.r s + (u-Z.z s)*(Z.r s * (I*s^2)*corr (Z.argB (u,s))) := by
  let a := Z.argB (u,s)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero (pow_ne_zero _ hs)) (sub_ne_zero.mpr hu)
  have e : a * ex a = exp a - 1 := by simpa [ex] using sub_smul_dslope exp 0 a
  have ec : a * corr a = (ex a)⁻¹ - 1 := by
    simpa [corr] using sub_smul_dslope (fun x => (ex x)⁻¹) 0 a
  have ea : -I*s^2*Z.z s + I*(s^2*u) = a := by simp [a,argB]; ring
  rw [B,ea,← e]
  calc
    _ = Z.r s * (ex a)⁻¹ := by
      change ex a ≠ 0 at he
      field_simp
      simp [a,argB]; ring
    _ = Z.r s + Z.r s * (a * corr a) := by rw [ec]; ring
    _ = _ := by simp [a,argB]; ring

lemma exact_subtraction : ∀ᶠ x : Pair in 𝓝 0, x.2 ≠ 0 → x.1 ≠ Z.z x.2 →
    Z.T x.2 (x.2^2*x.1) = Z.regular x := by
  have h := (aex.comp_of_eq Z.argA (by simp [argB])).continuousAt
  have h0 : Z.D₁ 0 ≠ 0 := by rw [Z.d10]; exact mul_ne_zero I_ne_zero P.cn
  filter_upwards [h.eventually_ne (show (ex ∘ Z.argB) 0 ≠ 0 by simp [argB]),
    Z.d1smooth.continuousAt.eventually_ne h0,
    (continuous_snd.tendsto (0 : Pair)).eventually Z.zero] with x he hd hz hs hu
  have eq : (x.1-Z.z x.2)*Z.D₁ x = P.D x := by rw [D₁,q_mul,hz,sub_zero]
  have en := sub_ne_zero.mpr hu
  have hF : (x.1-Z.z x.2)*Fminus (P := P) x.2 (x.2^2*x.1) = Z.K x := by
    rw [Fminus,mul_div_cancel_left₀ _ (pow_ne_zero _ hs),← Prod.mk.eta (p := x),← eq,K]
    field_simp
  apply mul_left_cancel₀ en
  rw [T,mul_sub,hF,Z.B_identity _ _ hs hu he,regular,mul_sub,q_mul]
  unfold r
  ring
