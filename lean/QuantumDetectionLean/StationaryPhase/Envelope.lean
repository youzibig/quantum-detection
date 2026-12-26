module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QuantumDetectionLean.StationaryPhase.Variation
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000


def envelope (k x : ℝ) := exp (-k*√|x|)

@[fun_prop] lemma envelope_cont (k : ℝ) : Continuous (envelope k) := by unfold envelope; fun_prop

lemma envelope_half {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, envelope k x) ≤ 2/k^2 := by
  let G := fun x => -2 * (1+k*√x) * exp (-k*√x) / k^2
  have hd (x : ℝ) (hx : x ∈ Ioo 0 R) : HasDerivAt G (envelope k x) x := by
    have hp := hx.1
    have h := Real.hasDerivAt_sqrt hp.ne'
    unfold G envelope
    rw [abs_of_pos hp]
    convert ((((h.const_mul k).const_add 1).const_mul (-2)).mul
      ((h.const_mul (-k)).exp)).div_const (k^2) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR (f := G)
    (by unfold G; fun_prop) hd ((envelope_cont k).intervalIntegrable _ _)]
  have he : G 0 = -(2/k^2) := by simp [G,neg_div]
  have hn : G R ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith

lemma envelope_shift {k : ℝ} (hk : 0 < k) (z : ℝ) :
    (∫ x in (0:ℝ)..2*π, envelope k (x-z)) ≤ 4 / k^2 := by
  let R := 2*π + |z|
  have hR : 0 ≤ R := by unfold R; positivity
  have c := envelope_cont k
  rw [intervalIntegral.integral_comp_sub_right]
  refine le_trans (intervalIntegral.integral_mono_interval (c := -R) (d := R)
    (by unfold R; linarith [le_abs_self z, pi_pos]) (by linarith [pi_pos])
    (by unfold R; linarith [neg_le_abs z]) (Eventually.of_forall fun x => (exp_pos _).le)
    (c.intervalIntegrable _ _)) ?_
  have e : (∫ x in -R..0, envelope k x) = ∫ x in (0:ℝ)..R, envelope k x := by
    simpa [envelope] using (intervalIntegral.integral_comp_neg (envelope k) (a := 0) (b := R)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0)
    (c.intervalIntegrable _ _), e]
  linear_combination 2 * envelope_half hk hR

def mass (f : ℝ → ℂ) := (∫ x in (0:ℝ)..2*π, ‖f x‖^2) / (2*π)

/-- Pointwise closed-channel estimate integrated over a period. Centers can include
translated copies of folded edges outside the chosen fundamental interval. -/
theorem mass_error {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k)
    {O E : ℝ → ℂ} (S : Finset ℝ)
    (hi : IntervalIntegrable (fun x => ‖O x + E x‖^2) volume 0 (2*π))
    (hj : IntervalIntegrable (fun x => ‖O x‖^2) volume 0 (2*π))
    (ho : ∀ x ∈ Icc 0 (2*π), ‖O x‖ ≤ 1)
    (he : ∀ x ∈ Icc 0 (2*π), ‖E x‖ ≤ K * ∑ z ∈ S, envelope k (x-z)) :
    |mass (fun x => O x + E x) - mass O| ≤
      (2+K*S.card)*K * (S.card * (4/k^2)) / (2*π) := by
  let G (x : ℝ) := ∑ z ∈ S, envelope k (x-z)
  have hc : Continuous G := by unfold G; fun_prop
  have hπ : 0 < 2*π := by positivity
  have hG (x : ℝ) : G x ≤ S.card := by
    have h (z : ℝ) : envelope k (x-z) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))
    simpa [G] using Finset.sum_le_sum (s := S) (fun z _ => h z)
  have hm (x : ℝ) (hx : x ∈ Icc 0 (2*π)) :
      |‖O x + E x‖^2 - ‖O x‖^2| ≤ (2+K*S.card)*K * G x := by
    have h1 : ‖O x + E x‖ + ‖O x‖ ≤ 2 + K*S.card := by
      have hl := (he x hx).trans (mul_le_mul_of_nonneg_left (hG x) hK)
      linarith [norm_add_le (O x) (E x), ho x hx]
    have h2 : |‖O x + E x‖ - ‖O x‖| ≤ ‖E x‖ := by
      simpa using abs_norm_sub_norm_le (O x + E x) (O x)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖O x + E x‖ + ‖O x‖), mul_assoc]
    exact mul_le_mul h1 (h2.trans (he x hx)) (abs_nonneg _) (by positivity)
  unfold mass
  rw [← sub_div, abs_div, abs_of_pos hπ, ← intervalIntegral.integral_sub hi hj]
  apply div_le_div_of_nonneg_right _ hπ.le
  refine (intervalIntegral.abs_integral_le_integral_abs hπ.le).trans ?_
  refine (intervalIntegral.integral_mono_on hπ.le (hi.sub hj).abs
    ((continuous_const.mul hc).intervalIntegrable _ _) hm).trans ?_
  change (∫ x in (0:ℝ)..2*π, (2+K*S.card)*K * G x) ≤ _
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold G
  rw [intervalIntegral.integral_finsetSum (by intro i _; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simpa using Finset.sum_le_sum (s := S) (fun z _ => envelope_shift hk z)

#print axioms envelope_shift
#print axioms mass_error

