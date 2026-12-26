module
public import QuantumDetectionLean.Glue.Remainder
public import QuantumDetectionLean.Glue.Decay
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open Bessel

lemma tail_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |h₁ x| ≤ C/(1+x) := by
  let f := fun x => (1+x)*h₁ x
  have ht : Tendsto f atTop (𝓝 0) := by simpa [f,add_mul] using zero_h₁.add xh₁_zero
  obtain ⟨r,hr⟩ := eventually_atTop.1 (ht.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1)))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn f (Icc 0 r) by unfold f; fun_prop)
  refine ⟨max 1 M,by positivity,fun x hx => ?_⟩
  have hh : ‖f x‖ ≤ max 1 M := by
    rcases le_total x r with h|h
    · exact (hM x ⟨hx,h⟩).trans (le_max_right _ _)
    · exact (hr x h).le.trans (le_max_left _ _)
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa only [f,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1+x)] using hh

def step (s : ℝ) (n : ℕ) := s^2*√(n:ℝ)/(1+s*√(n:ℝ))

lemma step_le {s : ℝ} (hs : 0 < s) (n : ℕ) : step s n ≤ s := by
  rw [step,div_le_iff₀ (by positivity)]
  nlinarith

lemma step_lower {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s^2 / (√((n:ℝ)+1)*(1+((n:ℝ)+1)*s^2)) ≤ 4*(step s (n+1)-step s n) := by
  let x := √(n:ℝ)
  let y := √((n:ℝ)+1)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 < y := by unfold y; positivity
  have he : y^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have he' : (y-x)*(y+x) = 1 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    show x^2 = (n:ℝ) from Real.sq_sqrt (by positivity)]
  have heq : step s (n+1)-step s n = s^2/((y+x)*(1+s*y)*(1+s*x)) := by
    unfold step
    push_cast
    change s^2*y/(1+s*y)-s^2*x/(1+s*x) = _
    field_simp
    linear_combination he'
  rw [heq,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ s^2*((y+y)*(1+s*y)*(1+s*y)) := by gcongr
    _ = s^2*2*y*(1+s*y)^2 := by ring
    _ ≤ s^2*2*y*(2*(1+((n:ℝ)+1)*s^2)) := by
      gcongr
      rw [← he]
      nlinarith [sq_nonneg (1-s*y)]
    _ = _ := by unfold y; ring

lemma wave_norm (s : ℝ) (n : ℕ) : ‖wave s n‖ = s^2*|h₁ (((n:ℝ)+1)*s^2)| := by
  simp [wave]

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
include hp hL in
lemma cross_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ N : ℕ,
    (∑ n ∈ Finset.range N, ((n:ℝ)+1)*‖base p L n‖*‖pulse L s n‖) ≤ C*s := by
  obtain ⟨A,hA,ha⟩ := critical_decay hp hL
  obtain ⟨B,hB,hb⟩ := tail_bound
  refine ⟨A*B*4,by positivity,fun s hs N => ?_⟩
  calc
    _ ≤ ∑ n ∈ Finset.range N, A*B*4*(step s (n+1)-step s n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hu : ‖base p L n‖ ≤ A / (((n:ℝ)+1)*√((n:ℝ)+1)) := by
        simpa [base] using ha (n+1) (by omega)
      have hv : ‖pulse L s n‖ ≤ s^2 * (B/(1+((n:ℝ)+1)*s^2)) := by
        unfold pulse
        split
        · rw [norm_zero]; positivity
        · rw [wave_norm]; gcongr; exact hb _ (by positivity)
      calc
        _ ≤ ((n:ℝ)+1)*(A/(((n:ℝ)+1)*√((n:ℝ)+1))) * (s^2*(B/(1+((n:ℝ)+1)*s^2))) := by gcongr
        _ = A*B*(s^2/(√((n:ℝ)+1)*(1+((n:ℝ)+1)*s^2))) := by field_simp
        _ ≤ A*B*(4*(step s (n+1)-step s n)) := by gcongr; exact step_lower hs n
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_range_sub,show step s 0 = 0 by simp [step],sub_zero]
      exact mul_le_mul_of_nonneg_left (step_le hs N) (by positivity)
