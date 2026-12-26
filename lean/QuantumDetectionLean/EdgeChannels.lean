module
public import QuantumDetectionLean.Edge

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open Variation
namespace Channels
variable (P : Channels)
/-- κ = sign(a-A), τ = edge in u, d = ±1 for the two sides.
The near frequency has sign κτ, u = τ (1+d v²). -/
def β (gap sign : ℝ) : ℂ := if gap > 0 then 1 else -I*sign
def X (κ d : ℝ) (p : Plane) := √(2*P.A+κ*p.1^2*(2+d*p.2^2))
def Y (κ d : ℝ) (p : Plane) := √((2+d*p.2^2)*(2*P.A-κ*p.1^2*d*p.2^2))
def EA (κ : ℝ) (p : Plane) := P.A+κ*p.1^2
def ET (τ d : ℝ) (p : Plane) := τ*p.1^2*(1+d*p.2^2)
def ER (κ τ d : ℝ) (p : Plane) : Pair := (P.EA κ p,ET τ d p)
def phase (κ τ d sign : ℝ) (w : Plane → ℝ) (b : ℂ) (p : Plane) : ℂ :=
  ((sign:ℂ)*P.A + ET τ d p + I*p.1*w p/b)/P.EA κ p
def edge (κ τ d : ℝ) (p : Plane) : ℂ :=
  let near := β (-κ*d) (κ*τ)
  let far := β κ (-κ*τ)
  let m := (p.1*p.2*P.X κ d p*P.Y κ d p : ℝ)
  let u := near * P.Y κ d p
  let v := far * p.2 * P.X κ d p
  let hn := P.phase κ τ d (κ*τ) (fun x => x.2*P.X κ d x) near p
  let hf := P.phase κ τ d (-κ*τ) (P.Y κ d) far p
  (m*P.Nreg (P.ER κ τ d p) + u*hn^P.L + v*hf^P.L) /
    (m*P.Dreg (P.ER κ τ d p) + u + v)

lemma beta_norm {g w : ℝ} (h : |w| = 1) : ‖β g w‖ = 1 := by
  unfold β; split <;> simp [h]

theorem edge_smooth {κ τ d v : ℝ} (hk : |κ| = 1) (ht : |τ| = 1)
    (hv : 0 ≤ v) (hd : v^2 < 2+d*v^2) :
    ContDiffAt ℝ 2 (P.edge κ τ d) (0,v) := by
  have ha := P.pos
  have hp : 0 < 2+d*v^2 := lt_of_le_of_lt (sq_nonneg v) hd
  have hx : ContDiffAt ℝ 2 (P.X κ d) (0,v) := by
    unfold X; apply ContDiffAt.sqrt
    · fun_prop
    · simp [ha.ne']
  have hy : ContDiffAt ℝ 2 (P.Y κ d) (0,v) := by
    unfold Y; apply ContDiffAt.sqrt
    · fun_prop
    · simp only [pow_two (0:ℝ),zero_mul,mul_zero,sub_zero]; positivity
  have he : ContDiffAt ℝ 2 (P.EA κ) (0,v) := by unfold EA; fun_prop
  have ht' : ContDiffAt ℝ 2 (ET τ d) (0,v) := by unfold ET; fun_prop
  have hr : ContDiffAt ℝ 2 (P.ER κ τ d) (0,v) := by unfold ER; fun_prop
  have hd' : ContDiffAt ℝ 2 (P.Dreg ∘ P.ER κ τ d) (0,v) := by
    apply ContDiffAt.comp _ _ hr
    simp [ER,EA,ET]
    exact P.ad.contDiffAt.restrict_scalars ℝ
  have hn' : ContDiffAt ℝ 2 (P.Nreg ∘ P.ER κ τ d) (0,v) := by
    apply ContDiffAt.comp _ _ hr
    simp [ER,EA,ET]
    exact P.an.contDiffAt.restrict_scalars ℝ
  have ph (w : Plane → ℝ) (hw : ContDiffAt ℝ 2 w (0,v)) (b : ℂ) (l : ℝ) :
      ContDiffAt ℝ 2 (P.phase κ τ d l w b) (0,v) := by
    unfold phase
    apply divN _ (liftR he) (by simp [EA,ha.ne'])
    exact (contDiffAt_const.add (liftR ht')).add
      (((contDiffAt_const.mul (liftR contDiffAt_fst)).mul (liftR hw)).div_const b)
  have ph₁ := ph (fun x => x.2*P.X κ d x) (contDiffAt_snd.mul hx) (β (-κ*d) (κ*τ)) (κ*τ)
  have ph₂ := ph (P.Y κ d) hy (β κ (-κ*τ)) (-κ*τ)
  simp only [Function.comp_def] at hd' hn'
  unfold edge
  dsimp only
  apply divN
  · fun_prop
  · fun_prop
  · simp only [zero_mul,ofReal_zero,zero_add]
    intro h
    have e := congrArg norm (eq_neg_of_add_eq_zero_left h)
    have hβ : |κ*τ| = 1 := by rw [abs_mul,hk,ht,one_mul]
    have hβ' : |-κ*τ| = 1 := by simpa using hβ
    simp only [norm_neg,norm_mul,beta_norm hβ,beta_norm hβ',one_mul,Real.norm_eq_abs,
      Complex.norm_real,X,Y,pow_two (0:ℝ),zero_mul,mul_zero,sub_zero,
      add_zero,abs_of_nonneg hv,abs_of_nonneg (Real.sqrt_nonneg _)] at e
    have e' := congrArg (· ^ 2) e
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at e'
    exact (mul_lt_mul_of_pos_right hd (show 0 < 2*P.A by positivity)).ne e'.symm

open scoped NNReal ENNReal
theorem edge_total {κ τ d b : ℝ} (hk : |κ| = 1) (ht : |τ| = 1)
    (hd : |d| = 1) (hb : ∀ v ∈ Icc 0 b, v^2 < 2+d*v^2) :
    ∃ r : ℝ, ∃ C : ℝ≥0, 0 < r ∧ ∀ s : ℝ, |s| ≤ r →
    eVariationOn (fun u => diff (P.edge κ τ d) s (√|u-τ|))
      (edgeMap τ (τ*d) '' Icc 0 b) ≤ ENNReal.ofReal (C * |s|) * ENNReal.ofReal b := by
  obtain ⟨r,C,hr,h⟩ := edge_TV (J := P.edge κ τ d) (b := b)
    (fun v hv => P.edge_smooth hk ht hv.1 (hb v hv))
  exact ⟨r,C,hr,fun s hs => h s hs τ (τ*d) (by rw [abs_mul,ht,hd,one_mul])⟩
