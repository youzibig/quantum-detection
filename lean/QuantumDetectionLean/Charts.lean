module
public import QuantumDetectionLean.Middle

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open Variation
@[fun_prop] lemma liftR {p : Plane} {f : Plane → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 2 (fun x => (f x : ℂ)) p :=
  ofRealCLM.contDiff.contDiffAt.comp _ hf

lemma divN {p : Plane} {f g : Plane → ℂ} (hf : ContDiffAt ℝ 2 f p)
    (hg : ContDiffAt ℝ 2 g p) (h : g p ≠ 0) : ContDiffAt ℝ 2 (fun x => f x / g x) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

namespace Channels
variable (P : Channels)
def cl (p : Plane) := √((1-p.2)*(2*P.A+p.1^2*(1+p.2)))
def op (p : Plane) := √((1+p.2)*(2*P.A+p.1^2*(p.2-1)))
def band (p : Plane) := P.A+p.1^2*p.2
def regAt (τ : ℝ) (p : Plane) : Pair := (P.band p,τ*p.1^2)
def closedPhase (τ : ℝ) (p : Plane) : ℂ :=
  τ*((P.A:ℂ)+p.1^2-p.1*P.cl p) / P.band p
def openPhase (τ : ℝ) (p : Plane) : ℂ :=
  (-(τ:ℂ)*((P.A:ℂ)-p.1^2)+I*p.1*P.op p) / P.band p
/-- t = τ θ² with τ = ±1. The two sums in (7)–(8) are multiplied by θ cl op. -/
def J (τ : ℝ) (p : Plane) : ℂ :=
  (p.1*P.cl p*P.op p*P.Nreg (P.regAt τ p)
    - I*τ*P.op p*P.closedPhase τ p ^ P.L + P.cl p*P.openPhase τ p ^ P.L) /
  (p.1*P.cl p*P.op p*P.Dreg (P.regAt τ p) - I*τ*P.op p + P.cl p)

lemma J_smooth (τ z : ℝ) (hz : z ∈ Icc (-(1/2):ℝ) (1/2)) :
    ContDiffAt ℝ 2 (P.J τ) (0,z) := by
  have ha := P.pos
  have h1 : 0 < 1-z := by linarith [hz.2]
  have h2 : 0 < 1+z := by linarith [hz.1]
  have hc : ContDiffAt ℝ 2 P.cl (0,z) := by
    unfold cl; apply ContDiffAt.sqrt
    · fun_prop
    · simp only [pow_two,zero_mul,add_zero]; positivity
  have ho : ContDiffAt ℝ 2 P.op (0,z) := by
    unfold op; apply ContDiffAt.sqrt
    · fun_prop
    · simp only [pow_two,zero_mul,add_zero]; positivity
  have hb : ContDiffAt ℝ 2 P.band (0,z) := by unfold band; fun_prop
  have hn : (P.band (0,z):ℂ) ≠ 0 := by simp [band,ha.ne']
  have hu : ContDiffAt ℝ 2 (P.regAt τ) (0,z) := by unfold regAt; fun_prop
  have hd : ContDiffAt ℝ 2 (P.Dreg ∘ P.regAt τ) (0,z) := by
    apply ContDiffAt.comp _ _ hu
    simp [regAt,band]
    exact P.ad.contDiffAt.restrict_scalars ℝ
  have hm : ContDiffAt ℝ 2 (P.Nreg ∘ P.regAt τ) (0,z) := by
    apply ContDiffAt.comp _ _ hu
    simp [regAt,band]
    exact P.an.contDiffAt.restrict_scalars ℝ
  have hph : ContDiffAt ℝ 2 (P.closedPhase τ) (0,z) := by
    unfold closedPhase; apply divN _ (liftR hb) hn; fun_prop
  have hpo : ContDiffAt ℝ 2 (P.openPhase τ) (0,z) := by
    unfold openPhase; apply divN _ (liftR hb) hn; fun_prop
  have hr : 0 < P.cl (0,z) := by simp [cl]; positivity
  unfold J
  simp only [Function.comp_def] at hd hm
  apply divN
  · fun_prop
  · fun_prop
  · intro h
    have := congrArg Complex.re h
    simp at this
    exact hr.ne' this

theorem middle (τ : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ e t : ℝ, 0 < t → 2*|e| ≤ t → √t ≤ r →
      ‖mid (P.J τ) e t‖ ≤ C*|e| / √t ∧
      ‖deriv (mid (P.J τ) e) t‖ ≤ C*|e| / (√t)^3 := by
  obtain ⟨r,hr,h⟩ := tube isCompact_Icc (P.J_smooth τ)
  obtain ⟨C,hC,h'⟩ := middle_rates (a := r) (J := P.J τ) (fun p hp =>
    h p ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2⟩)
  exact ⟨r,C,hr,hC,h'⟩
