module
public import QuantumDetectionLean.Glue.Modes
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory
open scoped ENNReal

lemma L2_est {f : ℝ → ℂ} (hf : Continuous f)
    (hb : (∫ t, ‖f t‖^2 ∂circleVol) ≤ 2*π) :
    eLpNorm f 2 circleVol ≤ ENNReal.ofReal (2*π) ^ (1/2:ℝ) := by
  have hi : Integrable (fun t => ‖f t‖^2) circleVol :=
    (hf.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  simp [ENNReal.ofReal_pow,ofReal_norm]

lemma L2_weak {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} (hf : ∀ n, Continuous (f n))
    (hb : ∀ n, (∫ t, ‖f n t‖^2 ∂circleVol) ≤ 2*π)
    (ht : ∀ᵐ t ∂circleVol, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => ∫ t, f n t ∂circleVol) atTop (𝓝 (∫ t, g t ∂circleVol)) := by
  let B := ENNReal.ofReal (2*π) ^ (1/2:ℝ)
  have hB : B ≠ ∞ := by unfold B; finiteness
  have hm (n : ℕ) : AEStronglyMeasurable (f n) circleVol := (hf n).aestronglyMeasurable
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hl (n : ℕ) : eLpNorm (f n) 2 circleVol ≤ B := L2_est (hf n) (hb n)
  have hg : MemLp g 2 circleVol := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr (lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall hl) hm hgm ht) (lt_top_iff_ne_top.mpr hB))
  have hui : UnifIntegrable f 1 circleVol := by
    refine unifIntegrable_iff.mpr fun ε hε => ?_
    have htend : Tendsto (fun δ : ℝ≥0∞ => B * δ ^ (1/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun δ : ℝ≥0∞ => B * δ ^ (1/2:ℝ)) 0 := by
        exact (ENNReal.continuous_const_mul hB).continuousAt.comp
          (ENNReal.continuous_rpow_const.continuousAt)
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)] using
        (hh.continuousWithinAt (s := Ioi 0)).tendsto
    obtain ⟨δ,hδ,hδε⟩ := ((eventually_mem_nhdsWithin).and (htend.eventually (gt_mem_nhds hε))).exists
    refine ⟨δ,hδ,fun i S hS => ?_⟩
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (hm i).restrict).trans ?_
    rw [Measure.restrict_apply_univ,show 1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal = (1/2:ℝ) by norm_num]
    exact (mul_le_mul ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hl i))
      (ENNReal.rpow_le_rpow hS (by norm_num : (0:ℝ) ≤ 1/2)) (by positivity) (by positivity)).trans hδε.le
  have hint (n : ℕ) : Integrable (f n) circleVol :=
    (show MemLp (f n) 2 circleVol from (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr ((hl n).trans_lt (lt_top_iff_ne_top.mpr hB))).integrable
      (by norm_num)
  exact tendsto_integral_of_L1' g (Eventually.of_forall hint)
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm (hg.mono_exponent (by norm_num)) hui ht)

lemma inside {ξ : ℝ} (hξ : 0 < ξ) (ω : ℝ) :
    ‖exp (-(ξ:ℂ)-I*ω)‖ < 1 := by
  rw [norm_exp,Real.exp_lt_one_iff]
  simpa

lemma den_lower {a ω : ℝ} (ha : 0 < a) (hoff : ∀ m : ℤ, |ω+2*π*m| ≠ a) :
    1/2 ≤ (D_a a ω).re := by
  have ht := continuous_re.continuousAt.tendsto.comp (tendsto_G_zero_boundary ha hoff)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (re_G_zero_gt_half a (inside hξ ω)).le

lemma radial_ae (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (ha : 0 < thresholdA p+e) :
    ∀ᵐ t ∂circleVol, Tendsto (fun ξ => radial p L e ξ t) (𝓝[>] 0) (𝓝 (boundary p L e t)) := by
  have ho : ∀ᵐ t ∂(volume : Measure ℝ), ∀ m : ℤ,
      |thresholdA p+t+2*π*m| ≠ thresholdA p+e := by
    refine ae_all_iff.mpr fun m => ?_
    filter_upwards [Measure.ae_ne volume (e-2*π*m),
      Measure.ae_ne volume (-2*thresholdA p-e-2*π*m)] with t h1 h2
    intro he
    rcases le_total 0 (thresholdA p+t+2*π*m) with hp|hp
    · rw [abs_of_nonneg hp] at he; exact h1 (by linarith)
    · rw [abs_of_nonpos hp] at he; exact h2 (by linarith)
  filter_upwards [ae_restrict_of_ae ho,ae_restrict_of_ae (Measure.ae_ne volume e),
    ae_restrict_of_ae (Measure.ae_ne volume (-e))] with t hoff h1 h2
  have hne : |t| ≠ |e| := by
    intro h
    rcases abs_eq_abs.mp h with h|h
    · exact h1 h
    · exact h2 h
  have hd : D_a (thresholdA p+e) (thresholdA p+t) ≠ 0 := by
    intro h
    have := den_lower ha hoff
    rw [h,zero_re] at this
    norm_num at this
  rw [off hne]
  refine ((tendsto_G_L_boundary ha hL hoff).div (tendsto_G_zero_boundary ha hoff) hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (Phi_eq_G_div_G_zero _ (by omega : (L:ℤ) ≠ 0) (inside hξ _)).symm

theorem boundary_coeff (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (ha : 0 < thresholdA p+e)
    (k : ℤ) :
    fourierCoeffNeg (boundary p L e) k = modes (amp p L e) k := by
  obtain ⟨ξ, _, hξ, hξ0⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  let f := fun n (t : ℝ) => radial p L e (ξ n) t * exp (I*k*t)
  let g := fun t : ℝ => boundary p L e t * exp (I*k*t)
  have hc (n : ℕ) : Continuous (f n) := (radial_cont p L e (hξ n)).mul (by fun_prop)
  have hb (n : ℕ) : (∫ t, ‖f n t‖^2 ∂circleVol) ≤ 2*π := by
    simp only [f,norm_mul,norm_exp_I_int_real,mul_one]
    exact radial_bound p L e (hξ n)
  have ht : ∀ᵐ t ∂circleVol, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
    filter_upwards [radial_ae p hL ha] with t h
    exact (h.comp hξ0).mul tendsto_const_nhds
  have hh : Tendsto (fun n => fourierCoeffNeg (radial p L e (ξ n)) k) atTop
      (𝓝 (fourierCoeffNeg (boundary p L e) k)) := by
    simp only [fourierCoeffNeg,intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    exact tendsto_const_nhds.mul (L2_weak hc hb ht)
  simp_rw [fun n => coeff_of_series (damp_sum p L e (hξ n)) (radial_series p L e (hξ n)) k] at hh
  apply tendsto_nhds_unique hh
  unfold modes
  split
  · have hh0 : Tendsto ξ atTop (𝓝 0) := hξ0.mono_right nhdsWithin_le_nhds
    simpa [damp] using (tendsto_const_nhds (x := amp p L e k.toNat)).mul
      ((continuous_ofReal.continuousAt.tendsto.comp hh0.neg.rexp).pow k.toNat)
  · exact tendsto_const_nhds
