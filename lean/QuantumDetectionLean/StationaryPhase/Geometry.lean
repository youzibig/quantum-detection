module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import QuantumDetectionLean.StationaryPhase.Stationary
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

open scoped ContDiff

def d (a x : ℝ) := √(a^2-x^2)
def k (a x : ℝ) := arccos (x/a)
def psi (a b t : ℝ) := k a (t-b) - k a (t+b)
def velocity (a b t : ℝ) := 1 / d a (t+b) - 1 / d a (t-b)
def curvature (a b : ℝ) := 2*b / d a b ^ 3

variable {a b x t : ℝ}

@[simp] lemma d_neg (a x : ℝ) : d a (-x) = d a x := by simp [d]
lemma d_pos (hx : |x| < a) : 0 < d a x := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_abs x,abs_nonneg x]
lemma d_sq (hx : |x| < a) : d a x ^ 2 = a^2-x^2 :=
  Real.sq_sqrt (by nlinarith [sq_abs x,abs_nonneg x])

lemma band (hb : 0 < b) (ht : |t| < a-b) : |t-b| < a ∧ |t+b| < a := by
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

lemma reparam (hx : |x| < a) : x/a ≠ -1 ∧ x/a ≠ 1 := by
  have ha := (abs_nonneg x).trans_lt hx
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  exact ⟨ne_of_gt ((lt_div_iff₀ ha).mpr (by linarith)),ne_of_lt ((div_lt_iff₀ ha).mpr (by linarith))⟩

lemma dk (hx : |x| < a) : HasDerivAt (k a) (-(1/d a x)) x := by
  have ha := (abs_nonneg x).trans_lt hx
  have hp := d_pos hx
  have e : √(1-(x/a)^2) = d a x / a := by
    rw [show 1-(x/a)^2 = (a^2-x^2)/a^2 by field_simp,
      Real.sqrt_div (by nlinarith [sq_abs x,abs_nonneg x]), Real.sqrt_sq ha.le]
    rfl
  convert (Real.hasDerivAt_arccos (reparam hx).1 (reparam hx).2).comp x
    ((hasDerivAt_id' x).div_const a) using 1
  · rfl
  rw [e]
  field_simp

lemma ak (hx : |x| < a) : AnalyticAt ℝ (k a) x :=
  ((Real.contDiffAt_arccos (reparam hx).1 (reparam hx).2).comp x
    (contDiffAt_id.div_const a)).analyticAt

lemma dpsi (hb : 0 < b) (ht : |t| < a-b) : HasDerivAt (psi a b) (velocity a b t) t := by
  have h := band hb ht
  convert ((dk h.1).comp t ((hasDerivAt_id' t).sub_const b)).sub
    ((dk h.2).comp t ((hasDerivAt_id' t).add_const b)) using 1
  · rfl
  unfold velocity
  ring

lemma psi_zero (a b : ℝ) : psi a b 0 = 2*arcsin (b/a) := by
  simp [psi,k, neg_div, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

lemma psi_even (a b t : ℝ) : psi a b (-t) = psi a b t := by
  unfold psi k
  rw [show -t-b = -(t+b) by ring, show -t+b = -(t-b) by ring, neg_div, neg_div,
    Real.arccos_neg, Real.arccos_neg]
  ring

lemma rationalize (hb : 0 < b) (ht : |t| < a-b) :
    velocity a b t = 4*b*t / (d a (t-b) * d a (t+b) * (d a (t-b) + d a (t+b))) := by
  obtain ⟨h,k⟩ := band hb ht
  have hp := d_pos h
  have hq := d_pos k
  unfold velocity
  field_simp
  linear_combination d_sq h - d_sq k

lemma dd (hx : |x| < a) : HasDerivAt (d a) (-x / d a x) x := by
  have hn : a^2-x^2 ≠ 0 := by nlinarith [sq_abs x,abs_nonneg x]
  convert (((hasDerivAt_id' x).pow 2).const_sub (a^2)).sqrt hn using 1
  · rfl
  simp only [Pi.pow_apply,d]
  ring

lemma curvature_eq (hb : 0 < b) (ha : b < a) :
    deriv (deriv (psi a b)) 0 = curvature a b := by
  have he : deriv (psi a b) =ᶠ[𝓝 0] velocity a b := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |(0:ℝ)| < a-b by simpa))] with t ht using (dpsi hb ht).deriv
  have hp : |b| < a := by rwa [abs_of_pos hb]
  have hq : |-b| < a := by simpa using hp
  have hd {y} (h : |y| < a) : HasDerivAt (fun z => 1 / d a z) (y / d a y ^ 3) y := by
    have H := d_pos h
    convert (dd h).inv (H.ne') using 1
    · funext z; simp [one_div]
    · field_simp
  have e : HasDerivAt (velocity a b) (curvature a b) 0 := by
    convert ((hd (y := 0+b) (by simpa)).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const b)).sub
      ((hd (y := 0-b) (by simpa)).comp 0 ((hasDerivAt_id' (0:ℝ)).sub_const b)) using 1
    · rfl
    simp [curvature]
    ring
  exact (e.congr_of_eventuallyEq he).deriv

theorem channel_phase (hb : 0 < b) (ha : b < a) :
    Phase (a-b) (psi a b) (velocity a b) (curvature a b) := by
  have h0 : |(0:ℝ)| < a-b := by simp [ha]
  obtain ⟨h1,h2⟩ := band hb h0
  have hi (x : ℝ) (hx : x ∈ Ioo 0 (a-b)) : |x| < a-b := by rw [abs_of_pos hx.1]; exact hx.2
  refine ⟨sub_pos.mpr ha, div_pos (by positivity) (pow_pos (d_pos (by rwa [abs_of_pos hb])) _),
    ?_, ?_, by rw [(dpsi hb h0).deriv]; simp [velocity], curvature_eq hb ha,
    fun x hx => dpsi hb (hi x hx), ?_⟩
  · unfold psi k; fun_prop
  · exact ((ak h1).comp (f := fun x => x-b) (analyticAt_id.sub analyticAt_const)).sub
      ((ak h2).comp (f := fun x => x+b) (analyticAt_id.add analyticAt_const))
  · intro x hx
    rw [rationalize hb (hi x hx)]
    have hp := d_pos (band hb (hi x hx)).1
    have hq := d_pos (band hb (hi x hx)).2
    have := hx.1
    positivity

#print axioms channel_phase
#print axioms curvature_eq

