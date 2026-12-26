module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

def J₀ (x : ℝ) := (∫ t in (0:ℝ)..π, cos (x * sin t)) / π
def J₁ (x : ℝ) := (∫ t in (0:ℝ)..π, sin (x * sin t) * sin t) / π

/-- Continuous extension of J₁(x)/x. -/
def K (x : ℝ) := (∫ t in (0:ℝ)..π, cos (x * sin t) * cos t ^ 2) / π

@[simp] theorem J₀_zero : J₀ 0 = 1 := by simp [J₀, Real.pi_ne_zero]
@[simp] theorem J₁_zero : J₁ 0 = 0 := by simp [J₁]

private theorem diff (f g : ℝ → ℝ → ℝ) (x : ℝ)
    (hf : ∀ x, Continuous (f x)) (hg : ∀ x, Continuous (g x))
    (hb : ∀ x t, |g x t| ≤ 1) (hd : ∀ x t, HasDerivAt (fun y => f y t) (g x t) x) :
    HasDerivAt (fun y => (∫ t in (0:ℝ)..π, f y t) / π) ((∫ t in (0:ℝ)..π, g x t) / π) x := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => 1) (μ := volume) (a := 0) (b := π)
    univ_mem (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    ((hf x).intervalIntegrable _ _) (hg x).aestronglyMeasurable
    (Eventually.of_forall fun t _ y _ => by simpa using hb y t)
    intervalIntegrable_const (Eventually.of_forall fun t _ y _ => hd y t)).2.div_const _

theorem dJ₀ (x : ℝ) : HasDerivAt J₀ (-J₁ x) x := by
  unfold J₀ J₁
  rw [← neg_div, ← intervalIntegral.integral_neg]
  refine diff _ (fun y t => -(sin (y * sin t) * sin t)) x (by intro; fun_prop)
    (by intro; fun_prop) ?_ ?_
  · intro y t
    rw [abs_neg, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)
  · intro y t
    simpa using ((hasDerivAt_id' y).mul_const (sin t)).cos

theorem J₁_eq (x : ℝ) : J₁ x = x * K x := by
  have hd (t : ℝ) : HasDerivAt (fun u => sin (x * sin u) * cos u)
      (x * (cos (x * sin t) * cos t ^ 2) - sin (x * sin t) * sin t) t := by
    convert (((Real.hasDerivAt_sin t).const_mul x).sin.mul (Real.hasDerivAt_cos t)) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun t _ => hd t) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
  simp at h
  unfold J₁ K
  rw [← mul_div_assoc, sub_eq_zero.mp h]

theorem K_eq {x : ℝ} (hx : x ≠ 0) : K x = J₁ x / x := by
  rw [J₁_eq, mul_div_cancel_left₀ _ hx]

theorem dJ₁_aux (x : ℝ) : HasDerivAt J₁ (J₀ x - K x) x := by
  unfold J₀ K J₁
  rw [← sub_div, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine diff _ (fun y t => cos (y * sin t) - cos (y * sin t) * cos t ^ 2) x
    (by intro; fun_prop) (by intro; fun_prop) ?_ ?_
  · intro y t
    rw [← mul_one_sub, ← Real.sin_sq, abs_mul, abs_of_nonneg (sq_nonneg (sin t))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (abs_cos_le_one _)).trans (sin_sq_le_one _)
  · intro y t
    convert (((hasDerivAt_id' y).mul_const (sin t)).sin.mul_const (sin t)) using 1
    linear_combination -cos (y * sin t) * (Real.sin_sq_add_cos_sq t)

theorem dJ₁ {x : ℝ} (hx : 0 < x) : HasDerivAt J₁ (J₀ x - J₁ x / x) x :=
  K_eq hx.ne' ▸ dJ₁_aux x

@[fun_prop] theorem cJ₀ : Continuous J₀ := continuous_iff_continuousAt.mpr fun x => (dJ₀ x).continuousAt
@[fun_prop] theorem cJ₁ : Continuous J₁ := continuous_iff_continuousAt.mpr fun x => (dJ₁_aux x).continuousAt
@[fun_prop] theorem cK : Continuous K := by
  have h : ContDiff ℝ 1 (fun p : ℝ × ℝ => cos (p.1 * sin p.2) * cos p.2 ^ 2) := by fun_prop
  exact (h.parametric_intervalIntegral (μ := volume) (a := 0) (b := π)).continuous.div_const _

#print axioms dJ₀
#print axioms dJ₁

