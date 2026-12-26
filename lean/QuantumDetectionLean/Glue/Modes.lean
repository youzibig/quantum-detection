module
public import QuantumDetectionLean.Glue.Signal
public import Mathlib.MeasureTheory.Function.UniformIntegrable
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory
open scoped ENNReal

def modes (c : ℕ → ℂ) (k : ℤ) := if 0 ≤ k then c k.toNat else 0

lemma sum_modes {c : ℕ → ℂ} {a : ℝ} (h : HasSum (fun n => ‖c n‖^2) a) :
    HasSum (fun k : ℤ => ‖modes c (-k)‖^2) a := by
  rw [← (Equiv.neg ℤ).hasSum_iff]
  simp only [Function.comp_def,Equiv.neg_apply,neg_neg]
  rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (Nat.cast : ℕ → ℤ)) (by
    intro k hk
    by_cases h : 0 ≤ k
    · exact ⟨k.toNat,by omega⟩
    · simp [Function.mem_support,modes,h] at hk)]
  rw [← (Equiv.ofInjective _ Nat.cast_injective).hasSum_iff]
  simpa [Function.comp_def,modes] using h

lemma coeff_of_series {c : ℕ → ℂ} {F : ℝ → ℂ} (hc : Summable (fun n => ‖c n‖))
    (hf : ∀ t : ℝ, HasSum (fun n : ℕ => c n * exp (-I*n*t)) (F t)) (k : ℤ) :
    fourierCoeffNeg F k = modes c k := by
  let C : ℤ → ℂ := fun i => modes c (-i)
  let emb : ℕ → ℤ := fun n => -(n:ℤ)
  have hi : Function.Injective emb := by intro m n e; dsimp [emb] at e; omega
  let eqv := Equiv.ofInjective emb hi
  have hz (i : ℤ) (h : i ∉ Set.range emb) : C i = 0 := by
    have hh : ¬0 ≤ -i := fun hu => h ⟨(-i).toNat,by dsimp [emb]; omega⟩
    simp only [C,modes,ite_eq_right hh]
  have hs : Summable (fun i => ‖C i‖) := by
    have hs' : Summable (fun i : Set.range emb => ‖C i.val‖) := by
      rw [← eqv.summable_iff]
      simpa [Function.comp_def,eqv,C,modes,emb] using hc
    exact ((hasSum_subtype_iff_of_support_subset (s := Set.range emb) (f := fun i => ‖C i‖)
      (by intro i h; by_contra hn; exact h (by simp [hz i hn]))).mp hs'.hasSum).summable
  have hper : Function.Periodic F (2*π) := by
    intro t
    apply (hf (t+2*π)).unique
    refine (hf t).congr_fun fun n => ?_
    rw [show -I*(n:ℂ)*↑(t+2*π:ℝ) = -I*n*t + ↑(-(n:ℤ))*(2*π*I) by push_cast; ring,
      exp_add,exp_int_mul_two_pi_mul_I,mul_one]
  have hcirc : AddCircle.fourierCoeff (T := 2*π) hper.lift = C := by
    refine AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm ?_ hs
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      rw [Function.Periodic.lift_coe,← hasSum_subtype_iff_of_support_subset
        (s := Set.range emb) (by intro i h; by_contra hn; exact h (by simp [hz i hn])),
        ← eqv.hasSum_iff]
      refine (hf t).congr_fun fun n => ?_
      simp only [Function.comp_apply,eqv,Equiv.ofInjective_apply,emb,C,modes,neg_neg,
        Int.natCast_nonneg,ite_true,Int.toNat_natCast,smul_eq_mul,AddCircle.fourier_coe_apply]
      rw [mul_comm (c n)]
      congr 2
      push_cast
      have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp
  have h := congrFun hcirc (-k)
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-π),
    show (-π:ℝ)+2*π = π by ring] at h
  simp only [Function.Periodic.lift_coe,neg_neg,C,Complex.real_smul,one_div,
    ofReal_inv,ofReal_mul,ofReal_ofNat,smul_eq_mul] at h
  rw [← h,fourierCoeffNeg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_comm,AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

def amp (p L : ℕ) (e : ℝ) (n : ℕ) :=
  phi (thresholdA p + e) L n * exp (-I*n*thresholdA p)

def radial (p L : ℕ) (e ξ t : ℝ) :=
  Phi (thresholdA p+e) L (exp (-ξ - I*↑(thresholdA p+t:ℝ)))

def damp (p L : ℕ) (e ξ : ℝ) (n : ℕ) := amp p L e n * (Real.exp (-ξ):ℂ)^n

lemma amp_norm (p L : ℕ) (e : ℝ) (n : ℕ) :
    ‖amp p L e n‖ = ‖phi (thresholdA p+e) L n‖ := by
  rw [amp,norm_mul,norm_exp_neg_I_nat_real,mul_one]

lemma damp_bound (p L : ℕ) (e ξ : ℝ) (n : ℕ) :
    ‖damp p L e ξ n‖ ≤ Real.exp (-ξ)^n := by
  rw [damp,norm_mul,amp_norm,norm_pow,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (by positivity) (norm_phi_le_one _ _ _)

lemma damp_sum (p L : ℕ) (e : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun n => ‖damp p L e ξ n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (damp_bound p L e ξ)
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))

lemma radial_series (p L : ℕ) (e : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    HasSum (fun n : ℕ => damp p L e ξ n * exp (-I*n*t)) (radial p L e ξ t) := by
  have h : Summable (fun n : ℕ => damp p L e ξ n * exp (-I*n*t)) :=
    Summable.of_norm_bounded (damp_sum p L e hξ) (fun n => by
      rw [norm_mul,norm_exp_neg_I_nat_real,mul_one])
  rw [h.hasSum_iff]
  unfold radial Phi
  apply tsum_congr
  intro n
  unfold damp amp
  rw [ofReal_exp,← exp_natCast_mul,← exp_natCast_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 2
  push_cast
  ring

abbrev circleVol := volume.restrict (Ioc (-π) π)

lemma radial_cont (p L : ℕ) (e : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Continuous (radial p L e ξ) := by
  rw [show radial p L e ξ = fun t : ℝ => ∑' n : ℕ, damp p L e ξ n * exp (-I*n*t)
    from funext fun t => (radial_series p L e hξ t).tsum_eq.symm]
  apply continuous_tsum (u := fun n => ‖damp p L e ξ n‖) (fun n => by fun_prop)
    (damp_sum p L e hξ)
  intro n t
  rw [norm_mul,norm_exp_neg_I_nat_real,mul_one]

lemma damp_sq (p L : ℕ) (e : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ B : ℝ, B ≤ 1 ∧ HasSum (fun n => ‖damp p L e ξ n‖^2) B := by
  have hb (n : ℕ) : ‖damp p L e ξ n‖^2 ≤ ‖phi (thresholdA p+e) L n‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [damp,norm_mul,amp_norm,norm_pow,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)))
  have hs := summable_phi_sq (thresholdA p+e) L
  have hd := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hb hs
  exact ⟨_,(hd.tsum_le_tsum hb hs).trans (tsum_phi_sq_le_one _ _),hd.hasSum⟩

lemma radial_bound (p L : ℕ) (e : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∫ t, ‖radial p L e ξ t‖^2 ∂circleVol) ≤ 2*π := by
  have hm : MemLp (radial p L e ξ) 2 circleVol := by
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
      (radial_cont p L e hξ).continuousOn
    apply MemLp.of_bound (radial_cont p L e hξ).aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB _ (Ioc_subset_Icc_self ht)
  have he := AddCircle.hasSum_sq_fourierCoeffOn neg_pi_lt_pi hm
  obtain ⟨B,hB,hb⟩ := damp_sq p L e hξ
  have h := (sum_modes hb).unique (he.congr_fun (fun k => by
    simp only [← coeff_of_series (damp_sum p L e hξ) (radial_series p L e hξ),
      fourierCoeffNeg_eq_fourierCoeffOn,neg_neg]))
  rw [smul_eq_mul,show π - -π = 2*π by ring,intervalIntegral.integral_of_le neg_pi_lt_pi.le] at h
  change (∫ t in Ioc (-π) π, ‖radial p L e ξ t‖^2) ≤ 2*π
  rw [h,inv_mul_le_iff₀ two_pi_pos,mul_one] at hB
  exact hB
