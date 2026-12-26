module
public import QuantumDetectionLean.Glue.Comparison
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory
section
variable {density slope : ℝ → ℝ} (cslope : Continuous slope)
  (ddensity : ∀ x : ℝ, HasDerivAt density (slope x) x)
include cslope ddensity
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


lemma mesh (S : Set ℝ) (int_slope : IntegrableOn slope S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (ε : ℝ), 0 < ε → Ioc 0 (N*ε) ⊆ S →
    |(∑ k ∈ Finset.range N, ε*density (((k:ℝ)+1)*ε)) -
      ∫ x in (0:ℝ)..(N*ε), density x| ≤ C * ε := by
  have cdensity : Continuous density := continuous_iff_continuousAt.mpr fun x =>
    (ddensity x).continuousAt
  let C := ∫ t in S, |slope t|
  refine ⟨C, integral_nonneg (fun _ => abs_nonneg _), ?_⟩
  intro N ε hε hS
  let a := fun k : ℕ => (k:ℝ)*ε
  have he (k : ℕ) : a (k+1) - a k = ε := by simp [a, add_mul]
  have hi (k : ℕ) : a k ≤ a (k+1) := sub_nonneg.mp ((he k).symm ▸ hε.le)
  have ht (f : ℝ → ℝ) (hf : Continuous f) :
      ∑ k ∈ Finset.range N, (∫ x in a k..a (k+1), f x) = ∫ x in (0:ℝ)..(N*ε), f x := by
    simpa [a] using intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
  rw [← ht density cdensity, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ k ∈ Finset.range N, ε * ∫ x in a k..a (k+1), |slope x|)
  · apply Finset.sum_le_sum
    intro k _
    have h := cell cslope ddensity (hi k)
    rw [he] at h
    simpa [a] using h
  · rw [← Finset.mul_sum, ht _ cslope.abs, mul_comm C, intervalIntegral.integral_of_le (by positivity)]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set int_slope.abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hS h)) hε.le


end
open Bessel
def earlyWave (L : ℕ) (s : ℝ) (n : ℕ) :=
  pulse L s n + I*(s:ℂ)^2*(-2*(odd L:ℂ))
def earlyG (x : ℝ) := ∫ t in (0:ℝ)..x, t*(h₁ t-2)^2

lemma early_mesh (L : ℕ) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (s : ℝ), 0 < s → N*s^2 ≤ S →
      |part (earlyWave L s) N - odd L * earlyG (N*s^2)| ≤ C*s^2 := by
  let f := fun t => t*(h₁ t-2)^2
  let g := fun t => (h₁ t-2)^2 - 2*J₁ t*(h₁ t-2)
  have hc : Continuous g := by unfold g; fun_prop
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    convert (hasDerivAt_id' x).mul (((dh₁_aux x).sub_const 2).pow 2) using 1
    simp only [Pi.pow_apply,J₁_eq]
    ring
  obtain ⟨C,hC,h⟩ := mesh hc hd (Ioc 0 S) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine ⟨C,hC,fun N s hs hn => ?_⟩
  by_cases ho : Even L
  · simp [part,weight,earlyWave,pulse,odd,ho]; positivity
  have he (n : ℕ) : weight (earlyWave L s) n = s^2*f (((n:ℝ)+1)*s^2) := by
    have hu : earlyWave L s n = I*(s:ℂ)^2*↑(h₁ (((n:ℝ)+1)*s^2)-2) := by
      simp [earlyWave,odd,pulse,wave,ho]; ring
    simp only [weight,hu,norm_mul,norm_I,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,f]
    ring
  simp only [part,he,odd,ite_eq_right ho,one_mul]
  exact h N _ (sq_pos_of_pos hs) (Ioc_subset_Ioc le_rfl hn)
