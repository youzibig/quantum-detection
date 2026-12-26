module
public import QuantumDetectionLean.Bessel.Inversion
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

open Complex (I)
open scoped ComplexConjugate

open TopologicalSpace ContinuousMap
open scoped FourierTransform

def Q (ε t : ℝ) := P (ε/(2*π)) (t/(2*π))

theorem Q_symmetric {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc (-(m:ℤ)) m, g ((t+2*π*j)/ε))
      atTop (𝓝 (Q ε t)) := by
  refine (sym_P (a := ε/(2*π)) (by positivity) (t/(2*π))).congr ?_
  intro m
  apply Finset.sum_congr rfl
  intro j _
  unfold scaled
  congr 1
  field_simp

def χ (n : ℤ) (x : ℝ) := AddCircle.fourier n (x : UnitAddCircle)

lemma shift_coeff {a : ℝ} (ha : 0 < a) {n : ℤ} (hn : n ≠ 0) :
    𝓕 (⇑(diffMap a (1/2/n))) (-(n:ℝ)) =
    2 * ∫ t in (0:ℝ)..1, χ n t * P a t := by
  let d : ℝ := 1/2/n
  let F (t : ℝ) := χ n t * P a t
  have cp : Continuous (χ n) := (AddCircle.fourier n).continuous.comp continuous_quotient_mk'
  have cf : Continuous F := cp.mul (P a).continuous
  have hper : Function.Periodic F 1 := by
    intro x
    unfold F χ
    rw [periodic_P ha, AddCircle.coe_add_period]
  have hs : (∫ t in (0:ℝ)..1, χ n t * P a (t+d)) = -(∫ t in (0:ℝ)..1, F t) := by
    have e : (fun t => χ n t * P a (t+d)) = fun t => -F (t+d) := by
      funext t
      unfold F χ
      rw [AddCircle.coe_add, AddCircle.fourier_add_half_inv_index hn zero_lt_one]
      ring
    rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right,
      zero_add, add_comm 1 d, hper.intervalIntegral_add_eq d 0, zero_add]
  rw [← Int.cast_neg, ← Real.fourierCoeff_tsum_comp_add (sum_diff ha d),
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [one_div, inv_one, one_smul, zero_add, neg_neg, smul_eq_mul, Function.Periodic.lift_coe,
    zsmul_one, tsum_apply (summable_of_locally_summable_norm (sum_diff ha d)), comp_apply,
    coe_addRight, diff_sum ha]
  change (∫ t in (0:ℝ)..1, χ n t * (P a t - P a (t+d))) = 2 * ∫ t in (0:ℝ)..1, F t
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (f := fun t => χ n t * P a t) (g := fun t => χ n t * P a (t+d)) (cf.intervalIntegrable _ _)
    ((cp.mul ((P a).continuous.comp (continuous_id.add continuous_const))).intervalIntegrable _ _), hs]
  change (∫ t in (0:ℝ)..1, F t) - _ = _
  ring

/-- Positive exponential convention, in turns rather than radians. -/
def coeff (ε : ℝ) (n : ℤ) :=
  ∫ t in (0:ℝ)..1, Complex.exp (I * n * (↑(2*π*t):ℂ)) * Q ε (2*π*t)

theorem coeff_eq {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0) :
    coeff ε n = H ε n := by
  have hh : E (1/2/n) n = -1 := by
    unfold E
    rw [show -2 * π * (n:ℝ) * (1/2/n) = -π by
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp]
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h := shift_coeff (a := ε/(2*π)) (by positivity) hn
  rw [invert_diff hε _ (by exact_mod_cast hn : (n:ℝ) ≠ 0), kernel, hh] at h
  have hc : coeff ε n = ∫ t in (0:ℝ)..1, χ n t * P (ε/(2*π)) t := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [χ, Q]
    rw [AddCircle.fourier_coe_apply, mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]
    push_cast
    ring_nf
  rw [hc]
  linear_combination -h / 2

theorem coeff_pos {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : 1 ≤ n) :
    coeff ε n = I * ε * (h₁ (n*ε):ℂ) := by
  rw [coeff_eq hε (by omega : n ≠ 0), H, indicator_of_mem
    (show (n:ℝ) ∈ Ioi 0 from by rw [mem_Ioi]; exact_mod_cast (show 0 < n by omega)), mul_comm ε]

theorem coeff_neg {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n < 0) :
    coeff ε n = 0 := by
  rw [coeff_eq hε hn.ne, H, indicator_of_notMem]
  simp only [mem_Ioi, not_lt]
  exact_mod_cast hn.le

#print axioms Q_symmetric
#print axioms coeff_pos
#print axioms coeff_neg

