module
public import QuantumDetectionLean.Glue.Outer
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory

lemma tiny : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s ≤ 1 ∧ 1 ≤ |Real.log s| := by
  filter_upwards [small,nhdsWithin_le_nhds (gt_mem_nhds (Real.exp_pos (-1)))] with s h hs
  have hh : Real.log s < -1 := (Real.log_lt_iff_lt_exp h.1).mpr hs
  exact ⟨h.1,by nlinarith [h.2,Real.pi_lt_four],by linarith [neg_le_abs (Real.log s)]⟩

lemma kernel_mass {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (hl : 1 ≤ |Real.log s|) :
    (∫ t in (-π)..π, (s^2+|t|)⁻¹) ≤ 12*|Real.log s| := by
  let f := fun t : ℝ => (s^2+|t|)⁻¹
  have hc : Continuous f := by unfold f; fun_prop (disch := intro x; positivity)
  have he : (∫ t in (0:ℝ)..π, f t) = Real.log (s^2+π)-Real.log (s^2) := by
    have hu : ∀ t ∈ uIcc (0:ℝ) π, HasDerivAt (fun x => Real.log (s^2+x)) (f t) t := by
      intro t ht
      rw [uIcc_of_le Real.pi_pos.le] at ht
      have hh := ht.1
      simpa [f,abs_of_nonneg hh,one_div] using
        (((hasDerivAt_id' t).const_add (s^2)).log (by positivity))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hu (hc.intervalIntegrable _ _)
  have hn : (∫ t in (-π)..0, f t) = ∫ t in (0:ℝ)..π, f t := by
    simpa [f] using (intervalIntegral.integral_comp_neg f (a := 0) (b := π)).symm
  change (∫ t in (-π)..π, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π),hn,he,Real.log_pow]
  norm_num
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < s^2+π by positivity),Real.pi_lt_four,neg_le_abs (Real.log s)]

def regularSeq (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) (s : ℝ) (j : Bool) :=
  if j then regSeq hp hL s else rightSeq p L s

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)

lemma contrast_coeff :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, ContinuousOn (contrast hp hL s j) (Icc (-π) π) ∧
    ∀ n : ℕ, fourierCoeffNeg (contrast hp hL s j) (n+1) =
      regularSeq p L hp hL s j n - base p L n := by
  let Z := pole p L hp hL
  filter_upwards [small,pole_modes Z,boundary_cont hp hL (by simp : |(1:ℝ)|=1),
    boundary_cont hp hL (by norm_num : |(-1:ℝ)|=1)] with s h hz hc hc' j
  simp only [one_mul,neg_one_mul] at hc hc'
  have ha : 0 < thresholdA p+s^2 := by linarith [thresholdA_pos hp,sq_nonneg s]
  have ha' : 0 < thresholdA p+ -(s^2) := by linarith [pi_le hp,h.2,Real.pi_pos]
  have h0 : 0 < thresholdA p+0 := by simpa using thresholdA_pos hp
  have hb : ContinuousOn (fun t : ℝ => Z.B s t) (Icc (-π) π) :=
    fun t _ => (hz.1 t).continuousAt.continuousWithinAt
  have hu := (critical_reg hp hL).1
  cases j
  · refine ⟨hc.sub hu,fun n => ?_⟩
    rw [show contrast hp hL s false = fun t => boundary p L (s^2) t-boundary p L 0 t from rfl,
      coeff_sub hc hu,boundary_coeff p hL ha,boundary_coeff p hL h0]
    simp [modes,show (0:ℤ) ≤ n+1 by omega,regularSeq,rightSeq,base]
  · have hw : ContinuousOn (fun t : ℝ => boundary p L (-(s^2)) t-Z.B s t) (Icc (-π) π) := hc'.sub hb
    refine ⟨hw.sub hu,fun n => ?_⟩
    rw [show contrast hp hL s true =
      fun t => boundary p L (-(s^2)) t-Z.B s t-boundary p L 0 t from rfl,
      coeff_sub hw hu,coeff_sub hc' hb,boundary_coeff p hL ha',boundary_coeff p hL h0,hz.2]
    simp [modes,show (0:ℤ) ≤ n+1 by omega,regularSeq,regSeq,base,Z]

lemma contrast_modes :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j n,
      ‖regularSeq p L hp hL s j n-base p L n‖ ≤ C*s^2*|Real.log s| := by
  obtain ⟨A,hA,h⟩ := contrast_bound hp hL
  refine ⟨‖(2*π:ℂ)⁻¹‖*A*12,by positivity,?_⟩
  filter_upwards [tiny,contrast_coeff hp hL,h] with s hs hh h j n
  have hs0 := hs.1
  rw [← (hh j).2,fourierCoeffNeg,norm_mul]
  let g := fun t : ℝ => contrast hp hL s j t * exp (I*↑((n:ℤ)+1)*t)
  have hc : ContinuousOn g (Icc (-π) π) := (hh j).1.mul (by fun_prop)
  have hi : Continuous (fun t : ℝ => A*s^2*(s^2+|t|)⁻¹) := by fun_prop (disch := intro x; positivity)
  have he (t : ℝ) (ht : t ∈ Icc (-π) π) : ‖g t‖ ≤ A*s^2*(s^2+|t|)⁻¹ := by
    unfold g
    rw [norm_mul,norm_exp_I_int_real,mul_one]
    exact h j t (abs_le.mpr ht)
  have hv := intervalIntegral.integral_mono_on (μ := volume) neg_pi_lt_pi.le
    (hc.norm.intervalIntegrable_of_Icc neg_pi_lt_pi.le) (hi.intervalIntegrable _ _) he
  rw [intervalIntegral.integral_const_mul] at hv
  have ht := (intervalIntegral.norm_integral_le_integral_norm neg_pi_lt_pi.le).trans hv
  refine le_trans (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left (kernel_mass hs0 hs.2.1 hs.2.2) (by positivity))) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)
