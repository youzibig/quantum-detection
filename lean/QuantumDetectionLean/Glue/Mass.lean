module
public import QuantumDetectionLean.Glue.Contrast
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

def mass (a : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Finset.range N, ‖a n‖^2

lemma mass_error (a b : ℕ → ℂ) (N : ℕ) :
    |mass a N - mass b N| ≤ mass (fun n => a n-b n) N +
      2*∑ n ∈ Finset.range N, ‖b n‖*‖a n-b n‖ := by
  rw [mass,mass,mass,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
  have h := cross_sq (b n) (a n-b n)
  rw [add_sub_cancel] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [sq_nonneg ‖a n-b n‖],by linarith⟩

lemma mass_pulse (L : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → ∀ N, mass (pulse L s) N ≤ B*s^2 := by
  obtain ⟨B,hB,h⟩ := tail_bound
  refine ⟨B^2,by positivity,fun s hs N => ?_⟩
  let f := fun n : ℕ => B^2*s^2/(1+n*s^2)
  calc
    _ ≤ ∑ n ∈ Finset.range N, (f n-f (n+1)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hv : ‖pulse L s n‖ ≤ s^2 * (B/(1+((n:ℝ)+1)*s^2)) := by
        unfold pulse
        split
        · rw [norm_zero]; positivity
        · rw [wave_norm]; gcongr; exact h _ (by positivity)
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hv 2) ?_
      have he : f n-f (n+1) = s^2 * (B/(1+((n:ℝ)+1)*s^2)) * (s^2 * (B/(1+n*s^2))) := by
        unfold f; push_cast; field_simp; ring
      rw [he,sq]
      gcongr
      linarith
    _ ≤ _ := by
      rw [Finset.sum_range_sub',show f 0 = B^2*s^2 by simp [f]]
      exact sub_le_self _ (by unfold f; positivity)

lemma base_sum {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    Summable (fun n => ‖base p L n‖) := by
  obtain ⟨A,hA,h⟩ := critical_decay hp hL
  have ht := ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))).mul_left A
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr ht)
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hn,Real.rpow_one,← Real.sqrt_eq_rpow,
    ← mul_div_assoc,mul_one]
  exact h (n+1) (by omega)

lemma mass_pair (a b : ℕ → ℂ) (N : ℕ) :
    mass (fun n => a n+b n) N ≤ 2*(mass a N + mass b N) := by
  rw [mass,mass,mass,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a n) (b n)) 2,
    sq_nonneg (‖a n‖-‖b n‖)]

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
lemma reg_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j N,
      |mass (regularSeq p L hp hL s j) N - mass (base p L) N| ≤ C*s^2*|Real.log s| := by
  obtain ⟨A,hA,h⟩ := errors hp hL
  obtain ⟨B,hB,hb⟩ := mass_pulse L
  obtain ⟨D,hD,hd⟩ := contrast_modes hp hL
  let M := ∑' n, ‖base p L n‖
  have hm : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨2*(A+B)+2*M*D,by positivity,?_⟩
  filter_upwards [h,hd,tiny] with s h hd hs j N
  let a := regularSeq p L hp hL s j
  have hu := h a (by cases j <;> simp [a,regularSeq])
  have he : mass (err p L s a) N ≤ A*s^2 := by
    refine le_trans ?_ ((part_le hu.1 N).trans hu.2)
    exact Finset.sum_le_sum fun n _ => le_mul_of_one_le_left (sq_nonneg _) (by simp)
  have hy : mass (fun n => a n-base p L n) N ≤ 2*((A+B)*s^2) := by
    rw [show (fun n => a n-base p L n) = fun n => err p L s a n+pulse L s n from
      funext fun n => (sub_add_cancel _ _).symm]
    exact (mass_pair _ _ N).trans (by linarith [hb s hs.1 N])
  refine (mass_error a (base p L) N).trans ?_
  have hw : (∑ n ∈ Finset.range N, ‖base p L n‖*‖a n-base p L n‖) ≤ M*(D*s^2*|Real.log s|) := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖base p L n‖*(D*s^2*|Real.log s|) :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hd j n) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((base_sum hp hL).sum_le_tsum _ (by intros; positivity)) (by positivity)
  have hl := mul_le_mul_of_nonneg_left hs.2.2 (show 0 ≤ 2*((A+B)*s^2) by positivity)
  linarith
