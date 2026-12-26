module
public import QuantumDetectionLean.Bessel.Laplace
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

def density (x : ℝ) := x * h₁ x ^ 2
def G (s : ℝ) := ∫ x in (0:ℝ)..s, density x

def primitive (s : ℝ) :=
  1 + s^2*h₁ s^2 - 2*s*J₀ s*h₁ s - (J₁ s - h₁ s)^2

lemma dPrimitive (x : ℝ) : HasDerivAt primitive (2 * density x) x := by
  have a := hasDerivAt_id' x
  have b := dh₁_aux x
  have c := dJ₀ x
  have d := dJ₁_aux x
  unfold primitive density
  convert ((((a.pow 2).mul (b.pow 2)).const_add 1).sub
    (((a.const_mul 2).mul c).mul b)).sub ((d.sub b).pow 2) using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, J₁_eq]
  ring

@[fun_prop] lemma cdensity : Continuous density := by unfold density; fun_prop

/-- Equation (15). The regularized derivative also works at the origin. -/
theorem antiderivative (s : ℝ) : 2 * G s =
    1 + s^2*h₁ s^2 - 2*s*J₀ s*h₁ s - (J₁ s - h₁ s)^2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun x _ => dPrimitive x) ((continuous_const.mul cdensity).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, show primitive 0 = 0 by simp [primitive, h₁_zero], sub_zero] at h
  exact h

lemma xh₁_zero : Tendsto (fun x : ℝ => x * h₁ x) atTop (𝓝 0) := by
  have hi : (fun x : ℝ => x) =O[atTop] fun x => x ^ (1:ℝ) := by simpa using isBigO_refl (fun x : ℝ => x) atTop
  have h := hi.mul_atTop_rpow_of_isBigO_rpow _ _ decay_h₁ (c := -(1:ℝ)/2) (by norm_num)
  exact h.trans_tendsto (by simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2))

theorem G_infty : Tendsto G atTop (𝓝 (1/2)) := by
  have he : G = fun x => (1 + (x*h₁ x)^2 - 2*(x*h₁ x)*J₀ x - (J₁ x-h₁ x)^2)/2 := by
    funext x
    linear_combination (antiderivative x)/2
  rw [he]
  simpa using ((((xh₁_zero.pow 2).const_add 1).sub
    ((xh₁_zero.const_mul 2).mul zero_J₀)).sub ((zero_J₁.sub zero_h₁).pow 2)).div_const 2

def slope (x : ℝ) := h₁ x^2 - 2*h₁ x*J₁ x
@[fun_prop] lemma cslope : Continuous slope := by unfold slope; fun_prop

lemma ddensity (x : ℝ) : HasDerivAt density (slope x) x := by
  unfold density slope
  convert (hasDerivAt_id' x).mul ((dh₁_aux x).pow 2) using 1
  simp only [Pi.pow_apply, J₁_eq]
  ring

theorem int_slope : IntegrableOn slope (Ioi 0) := by
  refine integrable_tail cslope (p := -2) (by norm_num) ?_ 0
  have h := decay_h₁.mul_atTop_rpow_of_isBigO_rpow _ _ decay_h₁ (c := -2) (by norm_num)
  have k := decay_h₁.mul_atTop_rpow_of_isBigO_rpow _ _ decay_J₁ (c := -2) (by norm_num)
  unfold slope
  simpa only [sq, Pi.mul_def, Pi.sub_def, mul_assoc] using h.sub (k.const_mul_left 2)

private lemma cell {a b : ℝ} (hab : a ≤ b) :
    |(b-a)*density b - ∫ x in a..b, density x| ≤ (b-a) * ∫ x in a..b, |slope x| := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ => (hasDerivAt_id' x).sub_const a) (fun x _ => ddensity x)
    intervalIntegrable_const (cslope.intervalIntegrable _ _)
  simp only [sub_self, zero_mul, sub_zero, one_mul] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
  intro x hx
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact mul_le_mul_of_nonneg_right (by linarith [hx.2] : x-a ≤ b-a) (abs_nonneg _)

/-- The same constant works for every mesh width and every cutoff. -/
theorem quadrature : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ε : ℝ), 0 < ε →
    |(∑ k ∈ Finset.range N, ((k:ℝ)+1) * ε^2 * h₁ (((k:ℝ)+1)*ε)^2) - G (N*ε)| ≤ C * ε := by
  let C := ∫ t in Ioi (0:ℝ), |slope t|
  refine ⟨C, integral_nonneg (fun _ => abs_nonneg _), ?_⟩
  intro N ε hε
  let a := fun k : ℕ => (k:ℝ)*ε
  have he (k : ℕ) : a (k+1) - a k = ε := by simp [a, add_mul]
  have hi (k : ℕ) : a k ≤ a (k+1) := sub_nonneg.mp ((he k).symm ▸ hε.le)
  have ht (f : ℝ → ℝ) (hf : Continuous f) :
      ∑ k ∈ Finset.range N, (∫ x in a k..a (k+1), f x) = ∫ x in (0:ℝ)..(N*ε), f x := by
    simpa [a] using intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
  unfold G
  rw [← ht density cdensity, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ k ∈ Finset.range N, ε * ∫ x in a k..a (k+1), |slope x|)
  · apply Finset.sum_le_sum
    intro k _
    have h := cell (hi k)
    rw [he] at h
    convert h using 3
    simp [a, density]
    ring
  · rw [← Finset.mul_sum, ht _ cslope.abs, mul_comm C, intervalIntegral.integral_of_le (by positivity)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set int_slope.abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => h.1)) hε.le

#print axioms antiderivative
#print axioms G_infty
#print axioms quadrature

