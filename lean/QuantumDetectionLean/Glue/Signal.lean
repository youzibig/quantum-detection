module
public import QuantumDetectionLean.Glue.Atlas
public import QuantumDetectionLean.Area
public import QuantumDetectionLean.Bessel.Lemma4
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory

lemma paired_sum {f : ℤ → ℂ} {a : ℂ} (h : HasSum f a) :
    a = f 0 + ∑' n : ℕ, (f ((n:ℤ)+1) + f (-((n:ℤ)+1))) := by
  have hp : Summable (fun n : ℕ => f n) := h.summable.comp_injective Nat.cast_injective
  have hm : Summable (fun n : ℕ => f (-((n:ℤ)+1))) :=
    h.summable.comp_injective (by intro i j he; dsimp at he; omega)
  rw [← h.nat_add_neg_add_one.tsum_eq,hp.tsum_add hm,hp.tsum_eq_zero_add]
  have hp' : Summable (fun n : ℕ => f ((n:ℤ)+1)) := by
    simpa using (summable_nat_add_iff 1).mpr hp
  rw [hp'.tsum_add hm]
  simp [add_assoc]

lemma signal_eq_Q {s t : ℝ} (hs : 0 < s) (hs' : s^2 < π) (ht : |t| ≤ π) :
    signal s t = Bessel.Q (s^2) t := by
  have hπ := Real.pi_pos
  rw [Bessel.Q, paired_sum (Bessel.sum_P (by positivity : 0 < s^2/(2*π)) (t/(2*π))),signal]
  congr 1
  · simp [Bessel.term,Bessel.scaled]
    congr 1; field_simp
  · unfold Periodization.tail
    apply tsum_congr
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have ht1 : s^2 < |t+2*π*((n:ℝ)+1)| := by
      apply lt_abs.mpr; left; nlinarith [(abs_le.mp ht).1]
    have ht2 : s^2 < |t-2*π*((n:ℝ)+1)| := by
      apply lt_abs.mpr; right; nlinarith [(abs_le.mp ht).2]
    rw [Periodization.pair,← g_far hs ht1,← g_far hs ht2]
    simp only [Bessel.term,ContinuousMap.coe_mk,Bessel.scaled,Int.cast_add,Int.cast_one,
      Int.cast_neg,Int.cast_natCast,div_neg,ofReal_neg]
    rw [show (t/(2*π)+((n:ℝ)+1))/(s^2/(2*π)) = (t+2*π*(n+1))/s^2 by field_simp,
      show (t/(2*π)+-((n:ℝ)+1))/(s^2/(2*π)) = (t-2*π*(n+1))/s^2 by field_simp; ring]
    ring

def pole (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :=
  Classical.choice (mkChannels p L hp hL).root_exists

/-- Uniform full-circle bounds for the remainders of the physical quotient. -/
theorem physical_variation (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ t ∈ Icc (-π) π, ‖plus hp hL s t‖ ≤ C*s) ∧
      (∀ t ∈ Icc (-π) π, ‖minus hp hL (pole p L hp hL) s t‖ ≤ C*s) ∧
      IntervalIntegrable (fun t => ‖deriv (plus hp hL s) t‖) volume (-π) π ∧
      IntervalIntegrable (fun t => ‖deriv (minus hp hL (pole p L hp hL) s) t‖) volume (-π) π ∧
      (∫ t in (-π)..π, ‖deriv (plus hp hL s) t‖) ≤ C*s ∧
      (∫ t in (-π)..π, ‖deriv (minus hp hL (pole p L hp hL) s) t‖) ≤ C*s :=
  lemma3 (atlas hp hL (pole p L hp hL))

lemma coeff_Q {e : ℝ} (he : 0 < e) (n : ℤ) :
    fourierCoeffNeg (Bessel.Q e) n = Bessel.coeff e n := by
  let f : ℝ → ℂ := fun t => Bessel.Q e t * exp (I*n*t)
  have hp : Function.Periodic f (2*π) := by
    intro t
    unfold f
    rw [Bessel.Q_periodic he,show I*n*↑(t+2*π:ℝ) = I*n*t + n*(2*π*I) by push_cast; ring,
      exp_add,exp_int_mul_two_pi_mul_I,mul_one]
  have hi := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add] at hi
  have hc := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f two_pi_pos.ne'
  rw [mul_zero,mul_one,Complex.real_smul,ofReal_inv,ofReal_mul,ofReal_ofNat] at hc
  change (2*π:ℂ)⁻¹ * (∫ t in (-π)..π, f t) = _
  rw [hi,← hc,Bessel.coeff]
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _

theorem signal_coeff {s : ℝ} (hs : 0 < s) (hs' : s^2 < π) (n : ℤ) :
    fourierCoeffNeg (signal s) n = Bessel.coeff (s^2) n := by
  rw [← coeff_Q (by positivity),fourierCoeffNeg,fourierCoeffNeg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le neg_pi_lt_pi.le] at ht
  dsimp only
  rw [signal_eq_Q hs hs' (abs_le.mpr ht)]

theorem coefficient16 {s : ℝ} (hs : 0 < s) (hs' : s^2 < π) {n : ℤ} (hn : 1 ≤ n) :
    fourierCoeffNeg (signal s) n = I * ↑(s^2:ℝ) * (Bessel.h₁ (n*s^2):ℂ) := by
  rw [signal_coeff hs hs',Bessel.coeff_pos (by positivity) hn]
