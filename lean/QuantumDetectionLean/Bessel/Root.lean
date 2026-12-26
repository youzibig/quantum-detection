module
public import QuantumDetectionLean.Bessel.Transform
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

open Complex (I)
open scoped ComplexConjugate

/-- Branch extending continuously to the closed right half-plane. -/
def R (z : ℂ) := (z + I).sqrt * (z - I).sqrt

lemma sqRoot (z : ℂ) : z.sqrt ^ 2 = z := by
  simp [Complex.sqrt]

lemma R_sq (z : ℂ) : R z ^ 2 = 1 + z^2 := by
  rw [R, mul_pow, sqRoot, sqRoot]
  linear_combination -Complex.I_sq

lemma R_real (s : ℝ) : R s = ↑√(1 + s^2) := by
  have hc : ((s:ℂ)-I).sqrt = conj ((s:ℂ)+I).sqrt := by
    have e : ‖(s:ℂ)-I‖ = ‖(s:ℂ)+I‖ := by
      simpa [sub_eq_add_neg] using (Complex.norm_conj ((s:ℂ)+I))
    rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite (a := (s:ℂ)+I), e]
    norm_num
  rw [R, hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, sqRoot, Complex.norm_def]
  simp [Complex.normSq_apply, sq, add_comm]

lemma R_ne {z : ℂ} (h : 0 < z.re) : R z ≠ 0 := by
  have aux (w : ℂ) (hw : 0 < w.re) : w.sqrt ≠ 0 := by
    intro he
    have := sqRoot w
    rw [he, zero_pow (by decide : 2 ≠ 0)] at this
    simp [← this] at hw
  exact mul_ne_zero (aux (z+I) (by simpa)) (aux (z-I) (by simpa))

lemma R_cont {z : ℂ} (h : 0 ≤ z.re) : ContinuousAt R z := by
  exact ((Complex.continuousAt_sqrt (z := z+I) (Or.inl (by simpa))).comp (f := fun w => w + I) (x := z)
    (continuousAt_id.add_const I)).mul
    ((Complex.continuousAt_sqrt (z := z-I) (Or.inl (by simpa))).comp (f := fun w => w - I) (x := z)
    (continuousAt_id.sub continuousAt_const))

lemma R_diff {z : ℂ} (h : 0 < z.re) : DifferentiableAt ℂ R z := by
  exact ((Complex.differentiableAt_sqrt (z := z+I) (Or.inl (by simpa))).comp z
    (differentiableAt_id.add_const I)).mul
    ((Complex.differentiableAt_sqrt (z := z-I) (Or.inl (by simpa))).comp z
    (differentiableAt_id.sub_const I))

lemma dR_mul {z : ℂ} (hz : 0 < z.re) : deriv R z * R z = z := by
  have d := ((R_diff hz).hasDerivAt.pow 2)
  have e : R ^ 2 = fun z : ℂ => 1 + z ^ 2 := funext R_sq
  rw [e] at d
  have eq := d.unique (((hasDerivAt_id' z).pow 2).const_add 1)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at eq
  linear_combination eq / 2

def ratio (z : ℂ) := (lap K z + z) / R z

lemma dratio {z : ℂ} (hz : 0 < z.re) : HasDerivAt ratio 0 z := by
  have e : lap K z + z = R z ^ 2 * lap J₀ z := by rw [R_sq, lap_K_aux hz]
  convert ((dLap_K hz).add (hasDerivAt_id' z)).div
    (R_diff hz).hasDerivAt (R_ne hz) using 1
  · rfl
  simp only [Pi.add_apply, lap_J₁_aux hz, e]
  rw [eq_comm, div_eq_zero_iff]
  left
  linear_combination -R z * lap J₀ z * (dR_mul hz)

lemma ratio_eq {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) : ratio z = ratio w := by
  have ho : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ {v : ℂ | 0 < v.re} := convex_halfSpace_gt Complex.reLm.isLinear 0
  exact ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun _ h => (dratio h).differentiableAt.differentiableWithinAt)
    (fun _ h => (dratio h).deriv) hz hw

theorem ratio_one {z : ℂ} (hz : 0 < z.re) : ratio z = 1 := by
  let M := ∫ t in Ioi (0:ℝ), ‖K t‖
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨s,hs⟩ := exists_gt (max 0 ((M+1) / ‖ratio z - 1‖))
  have hs₀ : 0 < s := (le_max_left _ _).trans_lt hs
  have hs' := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hs)
  have le : ‖lap K s‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (intWave cK zero_K (z := s) hs₀).norm (intK 0).norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      wave_le (z := s) hs₀.le (le_of_lt ht) _
  have sr : s ≤ √(1+s^2) := le_sqrt_of_sq_le (by linarith)
  have ub : √(1+s^2) ≤ s+1 := by
    apply sqrt_le_iff.mpr
    constructor <;> nlinarith
  have e : R s * (ratio z - 1) = lap K s + ((s:ℂ) - R s) := by
    rw [ratio_eq hz (w := s) hs₀, ratio]
    field_simp [R_ne (z := s) hs₀]
    ring
  have lt : M + 1 < ‖R s * (ratio z - 1)‖ := by
    rw [norm_mul, R_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact hs'.trans_le (mul_le_mul_of_nonneg_right sr hp.le)
  rw [e] at lt
  apply lt.not_ge
  refine (norm_add_le _ _).trans (add_le_add le ?_)
  rw [R_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr sr)]
  linarith

theorem lap_K {z : ℂ} (hz : 0 < z.re) : lap K z = R z - z := by
  have h := (div_eq_iff (R_ne hz)).mp (ratio_one hz)
  linear_combination h

#print axioms lap_K

