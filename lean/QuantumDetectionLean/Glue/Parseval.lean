module
public import QuantumDetectionLean.Glue.Probability
public import QuantumDetectionLean.LargeL.Theorem7
public import QuantumDetectionLean.LargeL.Theorem10
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory LargeL
open scoped ENNReal

lemma boundary_L2 (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (ha : 0 < thresholdA p+e) :
    MemLp (boundary p L e) 2 circleVol := by
  obtain ⟨ξ, _, hξ, hξ0⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  let f := fun n => radial p L e (ξ n)
  have hf (n : ℕ) : Continuous (f n) := radial_cont p L e (hξ n)
  have hb (n : ℕ) := radial_bound p L e (hξ n)
  let g := boundary p L e
  have ht : ∀ᵐ t ∂circleVol, Tendsto (fun n => f n t) atTop (𝓝 (g t)) :=
    (radial_ae p hL ha).mono fun _ h => h.comp hξ0
  let B := ENNReal.ofReal (2*π) ^ (1/2:ℝ)
  have hB : B ≠ ∞ := by unfold B; finiteness
  have hm (n : ℕ) : AEStronglyMeasurable (f n) circleVol := (hf n).aestronglyMeasurable
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hl (n : ℕ) : eLpNorm (f n) 2 circleVol ≤ B := L2_est (hf n) (hb n)
  have hg : MemLp g 2 circleVol := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr (lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall hl) hm hgm ht) (lt_top_iff_ne_top.mpr hB))
  exact hg

lemma boundary_parseval (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (ha : 0 < thresholdA p+e) :
    probability (thresholdA p+e) L =
      (2*π)⁻¹ * ∫ t in (-π)..π, ‖boundary p L e t‖^2 := by
  have he := AddCircle.hasSum_sq_fourierCoeffOn neg_pi_lt_pi (boundary_L2 p hL ha)
  have hs := summable_phi_sq (thresholdA p+e) L
  have hh : HasSum (fun n => ‖amp p L e n‖^2) (probability (thresholdA p+e) L) := by
    simp only [amp_norm,probability]
    rw [← hasSum_nat_add_iff' 1]
    simp [phi,firstAmp]
    exact ((summable_nat_add_iff 1).mpr hs).hasSum
  rw [smul_eq_mul,show π - -π = 2*π by ring] at he
  exact (sum_modes hh).unique (he.congr_fun (fun k => by
    simp only [← boundary_coeff p hL ha,fourierCoeffNeg_eq_fourierCoeffOn,neg_neg]))

lemma raw_parseval {a : ℝ} (ha : 0 < a) {L : ℕ} (hL : 1 ≤ L) :
    probability a L = (2*π)⁻¹ * ∫ t in (-π)..π, ‖N_L a L t / D_a a t‖^2 := by
  have he : thresholdA 0+a = a := by simp [thresholdA]
  have h := boundary_parseval 0 hL (he.trans_gt ha)
  rw [he] at h
  rw [h,intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    intervalIntegral.integral_of_le neg_pi_lt_pi.le]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a),
    ae_restrict_of_ae (Measure.ae_ne volume (-a))] with t ht ht'
  have hu : |t| ≠ |a| := fun hu => (abs_eq_abs.mp hu).elim ht ht'
  simp only [off hu,thresholdA,Nat.cast_zero,zero_mul,zero_add]
