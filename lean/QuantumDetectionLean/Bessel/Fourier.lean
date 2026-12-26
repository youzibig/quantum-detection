module
public import QuantumDetectionLean.Bessel.Laplace
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

open Complex (I)
open scoped ComplexConjugate

def f (u : ℝ) : ℂ :=
  if |u| ≤ 1 then ↑(u / (1 + √(1-u^2)))
  else ↑(1/u) - I * ↑√(1 - (u^2)⁻¹)

def g (u : ℝ) := f u + I

private lemma root_pos {v : ℝ} (hv : 0 ≤ v) :
    ((v:ℂ)*I).sqrt = ↑√(v/2) * (1+I) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [abs_of_nonneg hv, hv, mul_add]

private lemma root_neg {v : ℝ} (hv : v ≤ 0) :
    ((v:ℂ)*I).sqrt = ↑√(-v/2) * (1-I) := by
  rcases hv.eq_or_lt with rfl|h
  · simp
  rw [Complex.sqrt_eq_real_add_ite]
  simp [abs_of_neg h, not_le.mpr h]
  ring

lemma R_inner {u : ℝ} (hu : |u| ≤ 1) : R (u*I) = ↑√(1-u^2) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  rw [R, show (u:ℂ)*I+I = ↑(u+1)*I by push_cast; ring,
    show (u:ℂ)*I-I = ↑(u-1)*I by push_cast; ring, root_pos (by linarith), root_neg (by linarith)]
  have he : √((u+1)/2) * √(-(u-1)/2) * 2 = √(1-u^2) := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ (u+1)/2), show (u+1)/2 * (-(u-1)/2) =
      (1-u^2)/2^2 by ring, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [← he, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination - (↑√((u+1)/2) : ℂ) * ↑√(-(u-1)/2) * Complex.I_sq

lemma R_outer {u : ℝ} (hu : 1 < |u|) :
    R (u*I) = u * ↑√(1 - (u^2)⁻¹) * I := by
  have up : 1 < u^2 := by nlinarith [sq_abs u]
  have e : √(1-(u^2)⁻¹) * |u| = √(u^2-1) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sub_nonneg.mpr (inv_le_one_of_one_le₀ up.le)),
      sub_mul, one_mul, inv_mul_cancel₀ (by linarith : u^2 ≠ 0)]
  rw [R, show (u:ℂ)*I+I = ↑(u+1)*I by push_cast; ring,
    show (u:ℂ)*I-I = ↑(u-1)*I by push_cast; ring]
  rcases (show u < -1 ∨ 1 < u by rcases lt_abs.mp hu with h|h <;> [right; left] <;> linarith) with h|h
  · rw [root_neg (by linarith), root_neg (by linarith)]
    rw [abs_of_neg (by linarith : u < 0)] at e
    have hh : √(-(u+1)/2) * √(-(u-1)/2) * 2 = √(1-(u^2)⁻¹) * (-u) := by
      rw [e, ← Real.sqrt_mul (by linarith : 0 ≤ -(u+1)/2), show -(u+1)/2 * (-(u-1)/2) =
        (u^2-1)/2^2 by ring, Real.sqrt_div (by linarith), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      ring
    have h' := congrArg Complex.ofReal hh
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at h'
    linear_combination (↑√(-(u+1)/2) : ℂ) * ↑√(-(u-1)/2) * Complex.I_sq - I * h'
  · rw [root_pos (by linarith), root_pos (by linarith)]
    rw [abs_of_pos (by linarith : 0 < u)] at e
    have hh : √((u+1)/2) * √((u-1)/2) * 2 = √(1-(u^2)⁻¹) * u := by
      rw [e, ← Real.sqrt_mul (by linarith : 0 ≤ (u+1)/2), show (u+1)/2 * ((u-1)/2) =
        (u^2-1)/2^2 by ring, Real.sqrt_div (by linarith), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      ring
    have h' := congrArg Complex.ofReal hh
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h'
    linear_combination (↑√((u+1)/2) : ℂ) * ↑√((u-1)/2) * Complex.I_sq + I * h'

theorem g_lap (u : ℝ) : g u = I * lap h₁ (u*I) := by
  have h := lap_h₁ (z := u*I) (by simp)
  unfold g f
  split_ifs with hu
  · rw [R_inner hu] at h
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    have hn : (1:ℂ) + ↑√(1-u^2) ≠ 0 := by exact_mod_cast (show 1 + √(1-u^2) ≠ 0 by positivity)
    apply mul_right_cancel₀ hn
    rw [add_mul, div_mul_cancel₀ _ hn]
    linear_combination -I*h + (u:ℂ)*Complex.I_sq
  · have hn : u ≠ 0 := by intro e; simp [e] at hu
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hn
    have he := R_sq (u*I)
    have h' : u*I * lap h₁ (u*I) = 1 + u*I - R (u*I) := by
      apply mul_left_cancel₀ (show (u:ℂ)*I ≠ 0 by exact mul_ne_zero hu' Complex.I_ne_zero)
      linear_combination (R (u*I)-1)*h - (lap h₁ (u*I)-1)*he
    rw [R_outer (lt_of_not_ge hu)] at h'
    rw [Complex.ofReal_div, Complex.ofReal_one]
    apply mul_left_cancel₀ hu'
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hu']
    linear_combination -h'

/-- Equation (14), including the two branch points and the origin. -/
theorem fourier (u : ℝ) :
    g u = I * ∫ t in Ioi (0:ℝ), (h₁ t : ℂ) * Complex.exp (-I * u * t) := by
  rw [g_lap, lap]
  simp only [wave, neg_mul, mul_comm (u:ℂ) I, mul_comm (h₁ _ : ℂ)]

#print axioms fourier

