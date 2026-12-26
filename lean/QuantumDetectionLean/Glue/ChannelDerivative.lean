module
public import QuantumDetectionLean.Glue.ThresholdData
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

def root (a x : ℝ) : ℂ :=
  if |x| < a then ↑(bandD a x) else (if 0 ≤ x then I else -I)*↑(√(x^2-a^2))

lemma root_id {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) :
    root a x ≠ 0 ∧ chanDen a x = (root a x)⁻¹ ∧
    root a x ^ 2 = (a:ℂ)^2 - (x:ℂ)^2 := by
  rcases hx.lt_or_gt with h|h
  · have hp : 0 < a^2-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    simp only [root,chanDen,ite_eq_left h,bandD,← ofReal_pow,Real.sq_sqrt hp.le]
    exact ⟨ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne',trivial,ofReal_sub ..⟩
  have hp : 0 < x^2-a^2 := by nlinarith [sq_abs x]
  have hn := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  simp only [root,chanDen,ite_eq_right h.not_gt,ite_eq_left h,outH]
  split <;> simp [mul_pow,← ofReal_pow,Real.sq_sqrt hp.le,hn,I_sq] <;> ring

lemma root_diff {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) :
    DifferentiableAt ℝ (root a) x := by
  rcases hx.lt_or_gt with h|h
  · have hp : 0 < a^2-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have he : root a =ᶠ[𝓝 x] fun y : ℝ => (↑(√(a^2-y^2)):ℂ) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact ite_eq_left hy
    exact (show DifferentiableAt ℝ (fun y : ℝ => (↑(√(a^2-y^2)):ℂ)) x by
      fun_prop (disch := positivity)).congr_of_eventuallyEq he
  have hp : 0 < x^2-a^2 := by nlinarith [sq_abs x]
  have hs : ∀ᶠ y in 𝓝 x, (0 ≤ y ↔ 0 ≤ x) := by
    rcases lt_or_ge x 0 with h'|h'
    · filter_upwards [gt_mem_nhds h'] with y hy
      simp [hy.not_ge,h'.not_ge]
    rw [abs_of_nonneg h'] at h
    filter_upwards [lt_mem_nhds (ha.trans h)] with y hy
    simp [hy.le,h']
  have he : root a =ᶠ[𝓝 x] fun y : ℝ => (if 0 ≤ x then I else -I)*↑(√(y^2-a^2)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h),hs] with y hy hh
    simp only [root,ite_eq_right (not_lt.mpr hy.le),hh]
  exact (show DifferentiableAt ℝ (fun y : ℝ => (if 0 ≤ x then I else -I)*↑(√(y^2-a^2))) x by
    fun_prop (disch := positivity)).congr_of_eventuallyEq he

lemma rho_id (a x : ℝ) : chanRho a x = (↑x + I * root a x) / a := by
  unfold chanRho root
  split
  · rfl
  split <;> simp [← mul_assoc,I_mul_I,sub_eq_add_neg]

lemma branch_deriv {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) :
    HasDerivAt (chanDen a) (x*chanDen a x ^ 3) x ∧
    HasDerivAt (chanRho a) (-I*chanDen a x * chanRho a x) x ∧ ‖chanRho a x‖ ≤ 1 := by
  obtain ⟨hn,hd,_⟩ := root_id ha hx
  have hh : ∀ᶠ y in 𝓝 x, |y| ≠ a :=
    continuous_abs.continuousAt.eventually (isOpen_ne.mem_nhds hx)
  have hr := (root_diff ha hx).hasDerivAt
  have hg := (hr.pow 2).congr_of_eventuallyEq
    (show (fun y : ℝ => (a:ℂ)^2 - (y:ℂ)^2) =ᶠ[𝓝 x] root a ^ 2 from
      hh.mono fun y hy => (root_id ha hy).2.2.symm)
  have hi := (hasDerivAt_id' x).ofReal_comp
  have hq := hg.unique ((hi.fun_pow 2).const_sub ((a:ℂ)^2))
  have he : deriv (root a) x = -(x:ℂ)/root a x := by
    push_cast at hq
    field_simp
    linear_combination hq/2
  rw [he] at hr
  refine ⟨?_,?_,?_⟩
  · have h := (hr.inv hn).congr_of_eventuallyEq
      (show chanDen a =ᶠ[𝓝 x] (root a)⁻¹ from hh.mono fun y hy => (root_id ha hy).2.1)
    convert h using 1
    rw [hd]; field_simp
  · have h := (hi.add (hr.const_mul I)).div_const (a:ℂ)
    simp_rw [funext (rho_id a)]
    convert h using 1
    rw [hd]; push_cast
    have := ofReal_ne_zero.mpr ha.ne'
    field_simp
    linear_combination -(root a x)*I_sq
  rcases hx.lt_or_gt with h|h
  · simp [chanRho_in_band_eq_exp ha h,Complex.norm_exp]
  rw [chanRho_out_band_eq_exp_arcosh ha h,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.arcosh_nonneg ((one_lt_div ha).mpr h).le))
  split <;> simpa using h1

def scale (L : ℕ) (d : ℝ) := 2*π*d^2 + L*d

lemma channel_derivatives {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) (hx' : |x| ≤ 2*π)
    {d : ℝ} (hb : ‖chanDen a x‖ ≤ d) (L : ℕ) :
    DifferentiableAt ℝ (chanDen a) x ∧ DifferentiableAt ℝ (chanNum a L) x ∧
    ‖deriv (chanDen a) x‖ ≤ d*scale L d ∧ ‖deriv (chanNum a L) x‖ ≤ d*scale L d := by
  obtain ⟨hd,hr,hu⟩ := branch_deriv ha hx
  have hn := hd.mul (hr.pow L)
  have he : chanNum a L = chanDen a * chanRho a ^ L := rfl
  have hp := (norm_nonneg _).trans hb
  have hm : ‖(x:ℂ)*chanDen a x^3‖ ≤ 2*π*d^3 := by
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
    gcongr
  rw [he,hd.deriv,hn.deriv]
  refine ⟨hd.differentiableAt,hn.differentiableAt,hm.trans ?_,(norm_add_le ..).trans ?_⟩
  · unfold scale
    nlinarith only [show 0 ≤ (L:ℝ)*d^2 by positivity]
  rw [norm_mul,Pi.pow_apply,norm_pow]
  conv_lhs => rhs; simp only [norm_mul,norm_pow,norm_natCast,norm_neg,norm_I,one_mul]
  have h1 := pow_le_one₀ (norm_nonneg _) hu (n := L)
  have h2 := pow_le_one₀ (norm_nonneg _) hu (n := L-1)
  apply (add_le_add (mul_le_mul hm h1 (by positivity) (by positivity))
    (mul_le_mul hb (mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L))
      (mul_le_mul hb hu (by positivity) hp) (by positivity) (by positivity))
      (by positivity) (by positivity))).trans
  unfold scale; exact le_of_eq (by ring)

lemma scale_bound {e t : ℝ} (he : 0 < e) (he' : e ≤ π/4) (ht : |t| ≤ π) (ho : 2*e ≤ |t|)
    (L : ℕ) :
    1+scale L (dBand (π-e) (X t))⁻¹ ≤ 3*π*(|t|⁻¹ + (L:ℝ)/√|t|) := by
  have hp : 0 < |t| := by linarith
  have hs : |t| ≤ (π-e)^2-X t^2 := by
    rw [← sq_abs (X t),abs_x ht]
    have h1 : 2 ≤ 2*π-e-|t| := by linarith [Real.pi_gt_three]
    nlinarith [mul_le_mul ho h1 (by norm_num) (by positivity)]
  have hd : (dBand (π-e) (X t))⁻¹ ≤ (√|t|)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hs)
  have hd' := pow_le_pow_left₀ (by unfold dBand; positivity) hd 2
  rw [inv_pow (√|t|),Real.sq_sqrt hp.le] at hd'
  have h1 : 1 ≤ π*|t|⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hp).mpr ht
  unfold scale
  rw [div_eq_mul_inv]
  nlinarith only [h1,mul_le_mul_of_nonneg_left hd' Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_right (show 1 ≤ 3*π by linarith [Real.pi_pos,Real.pi_gt_three])
      (show 0 ≤ (L:ℝ)*(√|t|)⁻¹ by positivity)]
