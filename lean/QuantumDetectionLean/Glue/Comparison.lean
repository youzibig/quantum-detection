module
public import QuantumDetectionLean.Glue.Observables
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

def scale (m : ℝ) (a : ℕ → ℂ) (n : ℕ) := (m:ℂ)*a n
def leftSeq (p L : ℕ) (s : ℝ) (n : ℕ) := amp p L (-(s^2)) (n+1)
lemma part_scale (m : ℝ) (a : ℕ → ℂ) (N : ℕ) :
    part (scale m a) N = m^2*part a N := by
  simp only [part,Finset.mul_sum,weight,scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma part_add (a b : ℕ → ℂ) (N : ℕ) :
    part (fun n => a n+b n) N ≤ 2*(part a N + part b N) := by
  rw [part,part,part,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  unfold weight
  rw [← mul_add,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a n) (b n)) 2,
    sq_nonneg (‖a n‖-‖b n‖)]

lemma flat_bound {a : ℕ → ℂ} {N : ℕ} {M : ℝ} (h : ∀ n < N, ‖a n‖ ≤ M) :
    part a N ≤ ((N:ℝ)*M)^2 := by
  calc
    _ ≤ ∑ _n ∈ Finset.range N, (N:ℝ)*M^2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_range.mp hn
      unfold weight
      exact mul_le_mul (by exact_mod_cast hn') (pow_le_pow_left₀ (norm_nonneg _) (h n hn') 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by simp; ring

lemma approx_error {s : ℝ} (hs : 0 < s) (a b c : ℕ → ℂ) (N : ℕ) :
    |part a N - part b N - part c N| ≤
      2*(∑ n ∈ Finset.range N, ((n:ℝ)+1)*‖b n‖*‖c n‖) +
      s*(part b N + part c N) + (1+2/s)*part (fun n => a n-b n-c n) N := by
  unfold part
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
  unfold weight
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  refine le_trans (mul_le_mul_of_nonneg_left (deviation hs _ _ _) (by positivity)) (le_of_eq ?_)
  ring


variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
include hp hL in
lemma compare (B D E : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s m : ℝ) (N : ℕ) (c : ℕ → ℂ), 0 < s → s ≤ 1 → |m| ≤ 1 →
      (∀ n < N, ‖c n‖ ≤ s^2*(B/(1+((n:ℝ)+1)*s^2))) → part c N ≤ D →
      part (fun n => (m:ℂ)*leftSeq p L s n-(m:ℂ)*base p L n-c n) N ≤ E*s^2 →
      |m^2*(momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N) - part c N| ≤ C*s := by
  obtain ⟨A,hA,ha⟩ := critical_decay hp hL
  let C := 2*(A*B*4)+energy (base p L)+D+3*|E|
  refine ⟨|C|,abs_nonneg _,fun s m N c hs hs' hm hc hd he => ?_⟩
  have hb (n : ℕ) : ‖scale m (base p L) n‖ ≤ ‖base p L n‖ := by
    rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hm
  have hx : (∑ n ∈ Finset.range N, ((n:ℝ)+1)*‖scale m (base p L) n‖*‖c n‖) ≤ A*B*4*s := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, A*B*4*(step s (n+1)-step s n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hu : ‖scale m (base p L) n‖ ≤ A / (((n:ℝ)+1)*√((n:ℝ)+1)) := by
          refine (hb n).trans ?_
          simpa [base] using ha (n+1) (by omega)
        have hv := hc n (Finset.mem_range.mp hn)
        calc
          _ ≤ ((n:ℝ)+1)*(A/(((n:ℝ)+1)*√((n:ℝ)+1))) * (s^2*(B/(1+((n:ℝ)+1)*s^2))) := by gcongr
          _ = A*B*(s^2/(√((n:ℝ)+1)*(1+((n:ℝ)+1)*s^2))) := by field_simp
          _ ≤ A*B*(4*(step s (n+1)-step s n)) := by gcongr; exact step_lower hs n
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum,Finset.sum_range_sub,show step s 0 = 0 by simp [step],sub_zero]
        exact mul_le_mul_of_nonneg_left (step_le hs N) (by positivity)
  have hy : part (scale m (base p L)) N ≤ energy (base p L) := by
    refine le_trans ?_ (part_le (finite_base hp hL) N)
    exact Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) (by positivity))
  have hz := approx_error hs (scale m (leftSeq p L s)) (scale m (base p L)) c N
  have hu : part (leftSeq p L s) N = momentAt (thresholdA p-s^2) L N := by
    rw [sub_eq_add_neg]; exact amp_part p L N _
  have hv : part (base p L) N = momentAt (thresholdA p) L N := by
    simpa only [add_zero] using! amp_part p L N 0
  have hw : |part (scale m (leftSeq p L s)) N - part (scale m (base p L)) N - part c N| ≤ |C| *s := by
    refine hz.trans ?_
    calc
      _ ≤ 2*(A*B*4*s)+s*(energy (base p L)+D)+(1+2/s)*(|E| *s^2) := by
        gcongr
        exact he.trans (by gcongr; exact le_abs_self _)
      _ ≤ C*s := by
        rw [show (1+2/s)*(|E| *s^2) = |E| *(s^2+2*s) by field_simp]
        unfold C; nlinarith [mul_nonneg (abs_nonneg E) (show 0 ≤ s-s^2 by nlinarith)]
      _ ≤ _ := by gcongr; exact le_abs_self _
  rwa [part_scale,part_scale,hu,hv,← mul_sub] at hw
