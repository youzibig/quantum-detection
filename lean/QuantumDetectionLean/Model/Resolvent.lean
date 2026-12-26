module

public import QuantumDetectionLean.Model.Renewal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate Real BigOperators

namespace QD.Model

/-!
# Cotangent partial-fraction expansion, single-channel integral, and boundary values (Paper p. 3)

We establish:
1. Symmetric paired cotangent expansion of `(1 - z e^{i a cos k})^{-1}` for `z = e^{-ξ - i ω}`
   (`ξ > 0`) with uniform `O(n^{-2})` paired-tail control.
2. Single-channel branch functions `S(a, w)`, `ρ(a, w)` off `[-a, a]` and the exact integral
   `(2π)⁻¹ ∫_{-π}^{π} e^{i j k} / (w - a cos k) dk = ρ(a, w)^j / S(a, w)` for `j : ℕ`.
3. Channel-sum formulas for `G_0(e^{-ξ - i ω})` and `G_L(e^{-ξ - i ω})`, and boundary limits
   `D_a(ω)`, `N_L(ω)` as `ξ ↓ 0⁺` away from band edges (Eqs. (7)–(8)).
-/

section ElementaryHelpers

lemma cpow_half_sq (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_mul_nat]
  norm_num

lemma cpow_half_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (2⁻¹ : ℂ)) = (Real.sqrt r : ℂ) := by
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  rw [h2, ← Complex.ofReal_cpow hr, Real.sqrt_eq_rpow, one_div]

lemma cpow_half_re_nonneg (z : ℂ) : 0 ≤ (z ^ (2⁻¹ : ℂ)).re := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    have him : (Complex.log z * (2⁻¹ : ℂ)).im = z.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    rw [him]
    have harg1 : -(Real.pi / 2) ≤ z.arg / 2 := by linarith [Complex.neg_pi_lt_arg z]
    have harg2 : z.arg / 2 ≤ Real.pi / 2 := by linarith [Complex.arg_le_pi z]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨harg1, harg2⟩)

lemma cpow_half_im_sign {z : ℂ} :
    (0 < z.im → 0 < (z ^ (2⁻¹ : ℂ)).re ∧ 0 < (z ^ (2⁻¹ : ℂ)).im) ∧
    (z.im < 0 → 0 < (z ^ (2⁻¹ : ℂ)).re ∧ (z ^ (2⁻¹ : ℂ)).im < 0) := by
  have hsq : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := cpow_half_sq z
  set r := z ^ (2⁻¹ : ℂ)
  have hre : 0 ≤ r.re := cpow_half_re_nonneg z
  have him_eq : 2 * r.re * r.im = z.im := by
    have := congrArg Complex.im hsq
    simp only [pow_two, Complex.mul_im] at this
    linarith
  constructor
  · intro hz
    have hne : r.re ≠ 0 := by intro h; rw [h] at him_eq; linarith
    have hre_pos : 0 < r.re := lt_of_le_of_ne hre (Ne.symm hne)
    exact ⟨hre_pos, by nlinarith⟩
  · intro hz
    have hne : r.re ≠ 0 := by intro h; rw [h] at him_eq; linarith
    have hre_pos : 0 < r.re := lt_of_le_of_ne hre (Ne.symm hne)
    exact ⟨hre_pos, by nlinarith⟩

lemma cpow_half_of_im_neg {z : ℂ} (hz : z.im < 0) :
    z ^ (2⁻¹ : ℂ) = -Complex.I * ((-z) ^ (2⁻¹ : ℂ)) := by
  set u := z ^ (2⁻¹ : ℂ)
  set v := (-z) ^ (2⁻¹ : ℂ)
  have hsq : u ^ 2 = (-Complex.I * v) ^ 2 := by
    rw [cpow_half_sq, mul_pow, neg_sq, Complex.I_sq, cpow_half_sq]; ring
  have hfac : (u - (-Complex.I * v)) * (u + (-Complex.I * v)) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hu_eq : u = Complex.I * v := by linear_combination h2
    have hv_im : 0 < v.im := (cpow_half_im_sign.1 (by simpa using hz)).2
    have hu_re : u.re = -v.im := by rw [hu_eq]; simp
    have hu_nonneg : 0 ≤ u.re := cpow_half_re_nonneg z
    linarith

lemma cpow_half_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    z ^ (2⁻¹ : ℂ) = Complex.I * ((-z) ^ (2⁻¹ : ℂ)) := by
  have h := cpow_half_of_im_neg (z := -z) (by simpa using hz)
  rw [neg_neg] at h
  calc z ^ (2⁻¹ : ℂ) = Complex.I * (-Complex.I * (z ^ (2⁻¹ : ℂ))) := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I]; ring
    _ = Complex.I * ((-z) ^ (2⁻¹ : ℂ)) := by rw [← h]

lemma cpow_half_neg_ofReal {r : ℝ} (hr : 0 < r) :
    ((-r : ℂ) ^ (2⁻¹ : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  set u := (-r : ℂ) ^ (2⁻¹ : ℂ)
  have hsq : u ^ 2 = (Complex.I * (Real.sqrt r : ℂ)) ^ 2 := by
    rw [cpow_half_sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]; ring
  have hfac : (u - Complex.I * (Real.sqrt r : ℂ)) * (u + Complex.I * (Real.sqrt r : ℂ)) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hu_eq : u = -Complex.I * (Real.sqrt r : ℂ) := by linear_combination h2
    have hne : (-r : ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hr.ne')
    have harg : (-r : ℂ).arg = Real.pi := by
      have hneg : (-r : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; rfl
      rw [hneg, Complex.arg_ofReal_of_neg (by linarith)]
    have him : u.im = Real.exp ((Complex.log (-r : ℂ) * (2⁻¹ : ℂ)).re) * Real.sin (Real.pi / 2) := by
      dsimp only [u]
      rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_im]
      congr 2
      simp [Complex.mul_im, Complex.log_im, harg]; ring
    rw [Real.sin_pi_div_two, mul_one] at him
    have him_pos : 0 < u.im := by rw [him]; exact Real.exp_pos _
    have hu_im : u.im = -Real.sqrt r := by rw [hu_eq]; simp
    have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    linarith

/-- Orthogonality of Fourier modes on `[-π, π]`. -/
lemma integral_exp_I_int (m : ℤ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * m * k) =
    if m = 0 then 1 else 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    field_simp [hpi]
    ring
  · simp only [hm, ↓reduceIte]
    have him : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ => (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * m * x))
          (Complex.exp (Complex.I * m * k)) k := by
      intro k _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * m) k := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul (Complex.I * (m : ℂ))
      have h2 := (h1.cexp).const_mul (Complex.I * (m : ℂ))⁻¹
      convert h2 using 1
      field_simp [him]
    have hint : IntervalIntegrable (fun k : ℝ => Complex.exp (Complex.I * m * k))
        volume (-Real.pi) Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have heq : Complex.exp (Complex.I * m * Real.pi) = Complex.exp (Complex.I * m * (-Real.pi)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * (-Real.pi : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [heq]

end ElementaryHelpers

/-!
## Part 1: Cotangent partial-fraction expansion with uniform paired tail
-/

section CotangentExpansion

/-- Symmetric paired term for `m = ±(n + 1)` in the cotangent expansion of `(1 - z e^{i a cos k})^{-1}`. -/
def cotPair (ω ξ a k : ℝ) (n : ℕ) : ℂ :=
  ((ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹ +
  ((ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹

lemma cotPair_eq_div (ω ξ a k : ℝ) (hξ : 0 < ξ) (n : ℕ) :
    let w : ℂ := (ω : ℂ) - Complex.I * ξ - a * Real.cos k
    let c : ℂ := 2 * Real.pi * (n + 1 : ℕ)
    cotPair ω ξ a k n = 2 * w / (w ^ 2 - c ^ 2) := by
  intro w c
  have hw_im : w.im = -ξ := by simp [w]
  have h1 : w + c ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [w, c] at this
    linarith
  have h2 : w - c ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [w, c] at this
    linarith
  have hrew1 : ((ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ)) = w + c := by
    dsimp [w, c]; ring
  have hrew2 : ((ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ)) = w - c := by
    dsimp [w, c]; ring
  unfold cotPair
  rw [hrew1, hrew2]
  have hsq : w ^ 2 - c ^ 2 = (w + c) * (w - c) := by ring
  rw [hsq]
  field_simp [h1, h2]
  ring

/-- Uniform `O(n^{-2})` bound for `cotPair` independent of `k ∈ ℝ`. -/
lemma norm_cotPair_bound {ω ξ a : ℝ} (hξ : 0 < ξ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (n : ℕ) (k : ℝ), ‖cotPair ω ξ a k n‖ ≤ M n := by
  set B : ℝ := |ω| + ξ + |a| + 1
  have hB : 0 < B := by positivity
  set N₀ : ℕ := Nat.ceil (B / Real.pi)
  let M : ℕ → ℝ := fun n =>
    if n < N₀ then 2 / ξ else (B / Real.pi ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹
  refine ⟨M, ?_, ?_⟩
  · have htail : Summable (fun n : ℕ => (B / Real.pi ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      simpa [Nat.cast_add, Nat.cast_one] using hs.mul_left (B / Real.pi ^ 2)
    refine htail.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat N₀).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq, M] at hn
    by_contra hge
    simp only [Set.mem_ofPred_eq, not_lt] at hge
    exact hn (by simp [not_lt.mpr hge])
  · intro n k
    dsimp only [M]
    split_ifs with hlt
    · unfold cotPair
      have hbd : ∀ c : ℝ, ‖((ω + c - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹‖ ≤ 1 / ξ := by
        intro c
        rw [norm_inv, one_div]
        refine inv_anti₀ hξ ?_
        have him : ((ω + c - Complex.I * ξ - a * Real.cos k : ℂ)).im = -ξ := by simp
        calc ξ = |-ξ| := by rw [abs_neg, abs_of_pos hξ]
          _ = |((ω + c - Complex.I * ξ - a * Real.cos k : ℂ)).im| := by rw [him]
          _ ≤ ‖((ω + c - Complex.I * ξ - a * Real.cos k : ℂ))‖ := Complex.abs_im_le_norm _
      have h1 : ‖((ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹‖ ≤ 1 / ξ := by
        convert hbd (2 * Real.pi * (n + 1 : ℕ)) using 2; push_cast; ring
      have h2' : ‖((ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹‖ ≤ 1 / ξ := by
        convert hbd (-(2 * Real.pi * (n + 1 : ℕ))) using 2; push_cast; ring
      calc ‖((ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹ +
              ((ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹‖
          ≤ ‖((ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹‖ +
            ‖((ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹‖ :=
            norm_add_le _ _
        _ ≤ 1 / ξ + 1 / ξ := add_le_add h1 h2'
        _ = 2 / ξ := by ring
    · have hlt' : N₀ ≤ n := le_of_not_gt hlt
      rw [cotPair_eq_div ω ξ a k hξ n]
      set w : ℂ := (ω : ℂ) - Complex.I * ξ - a * Real.cos k
      set cR : ℝ := 2 * Real.pi * (n + 1 : ℝ)
      have hc_eq : (2 * (Real.pi : ℂ) * (n + 1 : ℕ) : ℂ) = (cR : ℂ) := by
        simp [cR]
      rw [hc_eq, norm_div, norm_mul, Complex.norm_ofNat]
      have hw_le : ‖w‖ ≤ B := by
        have h1 : ‖(ω : ℂ) - Complex.I * ξ‖ ≤ |ω| + ξ := by
          calc ‖(ω : ℂ) - Complex.I * ξ‖
              ≤ ‖(ω : ℂ)‖ + ‖Complex.I * (ξ : ℂ)‖ := norm_sub_le _ _
            _ = |ω| + ξ := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ]
        have h2 : ‖(a : ℂ) * Real.cos k‖ ≤ |a| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |a| * |Real.cos k| ≤ |a| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one k) (abs_nonneg a)
            _ = |a| := mul_one _
        calc ‖w‖ ≤ ‖(ω : ℂ) - Complex.I * ξ‖ + ‖(a : ℂ) * Real.cos k‖ := norm_sub_le _ _
          _ ≤ (|ω| + ξ) + |a| := add_le_add h1 h2
          _ ≤ B := by dsimp [B]; linarith
      have hc_pos : 0 < cR := by positivity
      have hB_le_half : 2 * B ≤ cR := by
        have hn : (B / Real.pi) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlt')
        have hpi : 0 < Real.pi := Real.pi_pos
        have h1 : B ≤ Real.pi * n := (div_le_iff₀ hpi).mp hn |>.trans_eq (mul_comm _ _)
        dsimp [cR]
        nlinarith
      have hden_ge : cR ^ 2 / 2 ≤ ‖w ^ 2 - (cR : ℂ) ^ 2‖ := by
        have htri := norm_sub_norm_le ((cR : ℂ) ^ 2) (w ^ 2)
        rw [norm_sub_rev] at htri
        rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos] at htri
        have hw_sq : ‖w‖ ^ 2 ≤ cR ^ 2 / 4 := by nlinarith [norm_nonneg w]
        nlinarith
      have hden_pos : 0 < cR ^ 2 / 2 := by positivity
      calc 2 * ‖w‖ / ‖w ^ 2 - (cR : ℂ) ^ 2‖
          ≤ 2 * B / (cR ^ 2 / 2) := by
            refine div_le_div₀ (by positivity) (by linarith) hden_pos hden_ge
        _ = (B / Real.pi ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
            dsimp [cR]
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hpi, hn1]

/-- Exact cotangent partial-fraction expansion (Paper p. 3):
`1 / (1 - e^{-ξ - i ω} e^{i a cos k}) = 1/2 - i [ (ω - i ξ - a cos k)^{-1} + ∑_{n=0}^∞ cotPair ]`. -/
theorem hasSum_cotPair {ω ξ a k : ℝ} (hξ : 0 < ξ) :
    HasSum (fun n : ℕ => cotPair ω ξ a k n)
      (Complex.I * (1 / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) - 1 / 2)
        - ((ω - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹) := by
  set w : ℂ := (ω : ℂ) - Complex.I * ξ - a * Real.cos k
  set x : ℂ := -w / (2 * Real.pi)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hx_im : x.im = ξ / (2 * Real.pi) := by
    have : x = (-w) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      simp [x, div_eq_mul_inv]
    rw [this, Complex.mul_im]
    simp [w, div_eq_mul_inv]
  have hx_mem : x ∈ integerComplement := by
    intro ⟨m, hm⟩
    have him := congrArg Complex.im hm
    rw [hx_im] at him
    simp only [Complex.intCast_im] at him
    have : 0 < ξ / (2 * Real.pi) := div_pos hξ (by positivity)
    linarith
  have hcot := cot_series_rep' hx_mem
  have hsum : HasSum (fun n : ℕ => cotTerm x n)
      (Real.pi * Complex.cot (Real.pi * x) - 1 / x) := by
    rw [hcot]
    exact (summable_cotTerm hx_mem).hasSum
  have hscaled := hsum.mul_left (-(2 * (Real.pi : ℂ))⁻¹)
  have hq : Complex.exp (2 * Real.pi * Complex.I * x) =
      Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [x, w]
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h1q_ne : 1 - Complex.exp (2 * Real.pi * Complex.I * x) ≠ 0 := by
    intro h0
    have h1 : Complex.exp (2 * Real.pi * Complex.I * x) = 1 := by linear_combination -h0
    have hnorm := congrArg norm h1
    rw [hq, norm_mul, norm_exp_I_cos, mul_one, Complex.norm_exp, norm_one] at hnorm
    have hre : (-((ξ : ℂ)) - Complex.I * (ω : ℂ)).re = -ξ := by simp
    rw [hre] at hnorm
    have hlt : Real.exp (-ξ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hcot_rel : -(2 * (Real.pi : ℂ))⁻¹ * (Real.pi * Complex.cot (Real.pi * x) - 1 / x) =
      Complex.I * (1 / (1 - Complex.exp (2 * Real.pi * Complex.I * x)) - 1 / 2) - w⁻¹ := by
    rw [Complex.cot_pi_eq_exp_ratio x]
    have hinv_x : 1 / x = -(2 * Real.pi) / w := by
      have hw_ne : w ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp [w] at this
        linarith
      dsimp [x]
      field_simp [hpi, hw_ne]
    rw [hinv_x]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_ne : w ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp [w] at this
      linarith
    field_simp [hpi0, h1q_ne, hw_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcot_rel, hq] at hscaled
  refine hscaled.congr_fun (fun n => ?_)
  unfold cotPair
  have hrew1 : ((ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ)) =
      w + 2 * Real.pi * (n + 1 : ℕ) := by dsimp [w]; ring
  have hrew2 : ((ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ)) =
      w - 2 * Real.pi * (n + 1 : ℕ) := by dsimp [w]; ring
  rw [hrew1, hrew2]
  have hn1 : w + 2 * Real.pi * (n + 1 : ℕ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [w] at this; linarith
  have hn2 : w - 2 * Real.pi * (n + 1 : ℕ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [w] at this; linarith
  have hden1 : x - ((n : ℂ) + 1) = -(w + 2 * Real.pi * (n + 1 : ℕ)) / (2 * Real.pi) := by
    dsimp [x]; push_cast; field_simp [hpi]; ring
  have hden2 : x + ((n : ℂ) + 1) = -(w - 2 * Real.pi * (n + 1 : ℕ)) / (2 * Real.pi) := by
    dsimp [x]; push_cast; field_simp [hpi]; ring
  dsimp only [cotTerm]
  rw [hden1, hden2]
  field_simp [hpi, hn1, hn2]
  ring

theorem resolvent_kernel_eq_cot_tsum {ω ξ a k : ℝ} (hξ : 0 < ξ) :
    1 / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) =
      1 / 2 - Complex.I * (((ω - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹ +
        ∑' n : ℕ, cotPair ω ξ a k n) := by
  have h := (hasSum_cotPair (ω := ω) (ξ := ξ) (a := a) (k := k) hξ).tsum_eq
  rw [h]
  ring_nf
  rw [Complex.I_sq]
  ring

end CotangentExpansion

/-!
## Part 2: Single-channel branch functions `S(a, w)`, `ρ(a, w)` and exact integral
-/

section SingleChannel

/-- Condition `w ∉ [-a, a]`. -/
def OffBand (a : ℝ) (w : ℂ) : Prop := w.im ≠ 0 ∨ a < |w.re|

/-- Branch `S(a, w) = (w - a)^{1/2} (w + a)^{1/2}` with `S(a, w) ~ w` at infinity. -/
def S (a : ℝ) (w : ℂ) : ℂ :=
  (w - a) ^ (2⁻¹ : ℂ) * (w + a) ^ (2⁻¹ : ℂ)

/-- Contracting root `ρ(a, w) = (w - S(a, w)) / a` of `u² - (2 w / a) u + 1 = 0`. -/
def rho (a : ℝ) (w : ℂ) : ℂ :=
  (w - S a w) / a

lemma S_sq (a : ℝ) (w : ℂ) : S a w ^ 2 = w ^ 2 - (a : ℂ) ^ 2 := by
  unfold S
  rw [mul_pow, cpow_half_sq, cpow_half_sq]
  ring

lemma S_ne_zero {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : OffBand a w) : S a w ≠ 0 := by
  intro h0
  have hsq : w ^ 2 - (a : ℂ) ^ 2 = 0 := by rw [← S_sq, h0, zero_pow (by norm_num)]
  have hfac : (w - a) * (w + a) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hw_eq : w = a := sub_eq_zero.mp h1
    rcases hw with him | hre
    · exact him (by simp [hw_eq])
    · simp [hw_eq, abs_of_pos ha] at hre
  · have hw_eq : w = -a := by linear_combination h2
    rcases hw with him | hre
    · exact him (by simp [hw_eq])
    · simp [hw_eq, abs_of_pos ha] at hre

lemma S_neg_of_im_neg (a : ℝ) {w : ℂ} (hw : w.im < 0) :
    S a w = -S a (-w) := by
  unfold S
  have h1 : (w - a).im < 0 := by simpa using hw
  have h2 : (w + a).im < 0 := by simpa using hw
  rw [cpow_half_of_im_neg h1, cpow_half_of_im_neg h2]
  have he1 : -(w - a) = -w + a := by ring
  have he2 : -(w + a) = -w - a := by ring
  rw [he1, he2]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_rho_lt_one {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : OffBand a w) :
    ‖rho a w‖ < 1 := by
  set u := (w - a) ^ (2⁻¹ : ℂ)
  set v := (w + a) ^ (2⁻¹ : ℂ)
  have hu2 : u ^ 2 = w - a := cpow_half_sq _
  have hv2 : v ^ 2 = w + a := cpow_half_sq _
  have hadd : w + S a w = (u + v) ^ 2 / 2 := by
    have : S a w = u * v := rfl
    rw [this]; linear_combination -(hu2 + hv2) / 2
  have hsub : w - S a w = (u - v) ^ 2 / 2 := by
    have : S a w = u * v := rfl
    rw [this]; linear_combination -(hu2 + hv2) / 2
  have hprod : (w - S a w) * (w + S a w) = (a : ℂ) ^ 2 := by
    linear_combination -S_sq a w
  have hdot : 0 < u.re * v.re + u.im * v.im := by
    rcases hw with him | hre
    · rcases lt_or_gt_of_ne him with hneg | hpos
      · have hu : 0 < u.re ∧ u.im < 0 := (cpow_half_im_sign (z := w - a)).2 (by simpa using hneg)
        have hv : 0 < v.re ∧ v.im < 0 := (cpow_half_im_sign (z := w + a)).2 (by simpa using hneg)
        nlinarith
      · have hu : 0 < u.re ∧ 0 < u.im := (cpow_half_im_sign (z := w - a)).1 (by simpa using hpos)
        have hv : 0 < v.re ∧ 0 < v.im := (cpow_half_im_sign (z := w + a)).1 (by simpa using hpos)
        nlinarith
    · by_cases him0 : w.im = 0
      · set xr : ℝ := w.re
        have hw_real : w = (xr : ℂ) := by apply Complex.ext <;> simp [xr, him0]
        rcases lt_or_gt_of_ne (by
          intro h0; rw [h0, abs_zero] at hre; linarith : xr ≠ 0) with hneg | hpos
        · have hlt : xr < -a := by rw [abs_of_neg hneg] at hre; linarith
          have hu_eq : u = Complex.I * (Real.sqrt (a - xr) : ℂ) := by
            dsimp [u]
            have h1 : w - a = -(((a - xr : ℝ) : ℂ)) := by rw [hw_real]; push_cast; ring
            rw [h1, cpow_half_neg_ofReal (by linarith)]
          have hv_eq : v = Complex.I * (Real.sqrt (-a - xr) : ℂ) := by
            dsimp [v]
            have h1 : w + a = -(((-a - xr : ℝ) : ℂ)) := by rw [hw_real]; push_cast; ring
            rw [h1, cpow_half_neg_ofReal (by linarith)]
          rw [hu_eq, hv_eq]
          simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, zero_add]
          exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
        · have hgt : a < xr := by rw [abs_of_pos hpos] at hre; linarith
          have hu_eq : u = (Real.sqrt (xr - a) : ℂ) := by
            dsimp [u]
            have h1 : w - a = ((xr - a : ℝ) : ℂ) := by rw [hw_real]; push_cast; ring
            rw [h1, cpow_half_ofReal (by linarith)]
          have hv_eq : v = (Real.sqrt (xr + a) : ℂ) := by
            dsimp [v]
            have h1 : w + a = ((xr + a : ℝ) : ℂ) := by rw [hw_real]; push_cast; ring
            rw [h1, cpow_half_ofReal (by linarith)]
          rw [hu_eq, hv_eq]
          simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
          exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
      · rcases lt_or_gt_of_ne him0 with hneg | hpos
        · have hu : 0 < u.re ∧ u.im < 0 := (cpow_half_im_sign (z := w - a)).2 (by simpa using hneg)
          have hv : 0 < v.re ∧ v.im < 0 := (cpow_half_im_sign (z := w + a)).2 (by simpa using hneg)
          nlinarith
        · have hu : 0 < u.re ∧ 0 < u.im := (cpow_half_im_sign (z := w - a)).1 (by simpa using hpos)
          have hv : 0 < v.re ∧ 0 < v.im := (cpow_half_im_sign (z := w + a)).1 (by simpa using hpos)
          nlinarith
  have hlt_sq : ‖u - v‖ ^ 2 < ‖u + v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linarith
  have hlt_uv : ‖w - S a w‖ < ‖w + S a w‖ := by
    rw [hsub, hadd, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_ofNat]
    linarith
  have hprod_norm : ‖w - S a w‖ * ‖w + S a w‖ = a ^ 2 := by
    have := congrArg norm hprod
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
    exact this
  have hpos_sub : 0 < ‖w - S a w‖ := by
    by_contra h
    have h0 : ‖w - S a w‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h0, zero_mul] at hprod_norm
    nlinarith
  have hsq_lt : ‖w - S a w‖ ^ 2 < a ^ 2 := by
    nlinarith [norm_nonneg (w + S a w)]
  unfold rho
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_lt_one ha]
  nlinarith [norm_nonneg (w - S a w)]

lemma rho_inv_mul_eq (a : ℝ) (ha : 0 < a) (w : ℂ) :
    rho a w * ((w + S a w) / a) = 1 := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold rho
  have hprod : (w - S a w) * (w + S a w) = (a : ℂ) ^ 2 := by linear_combination -S_sq a w
  field_simp [ha0]
  exact hprod

lemma rho_ne_zero {a : ℝ} (ha : 0 < a) (w : ℂ) : rho a w ≠ 0 := by
  intro h0
  have := rho_inv_mul_eq a ha w
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-- Algebraic partial-fraction identity for the single-channel integrand. -/
lemma single_channel_partial_fraction {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : OffBand a w) (k : ℝ) :
    (w - a * Real.cos k)⁻¹ =
      (S a w)⁻¹ * ((1 - rho a w * Complex.exp (Complex.I * k))⁻¹ +
        (rho a w * Complex.exp (-Complex.I * k)) *
          (1 - rho a w * Complex.exp (-Complex.I * k))⁻¹) := by
  set r := rho a w
  set u := Complex.exp (Complex.I * k)
  set uinv := Complex.exp (-Complex.I * k)
  have hu_prod : u * uinv = 1 := by
    dsimp [u, uinv]; rw [← Complex.exp_add]; simp
  have hcos : (Real.cos k : ℂ) = (u + uinv) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    dsimp [u, uinv]
    congr 1
    ring_nf
  have hr_norm : ‖r‖ < 1 := norm_rho_lt_one ha hw
  have h1ru : 1 - r * u ≠ 0 := by
    intro h0
    have h1 : r * u = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    have hu1 : ‖u‖ = 1 := by
      dsimp [u]
      have : Complex.I * (k : ℂ) = (k : ℂ) * Complex.I := mul_comm _ _
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hu1, mul_one, norm_one] at h2
    linarith
  have h1rui : 1 - r * uinv ≠ 0 := by
    intro h0
    have h1 : r * uinv = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    have hu1 : ‖uinv‖ = 1 := by
      dsimp [uinv]
      have : -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hu1, mul_one, norm_one] at h2
    linarith
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hS0 : S a w ≠ 0 := S_ne_zero ha hw
  have hr0 : r ≠ 0 := rho_ne_zero ha w
  have hr_sum : a * (1 + r ^ 2) = 2 * w * r := by
    have h1 : r * (a : ℂ) = w - S a w := by dsimp [r, rho]; field_simp [ha0]
    have h2 : (a : ℂ) ^ 2 * r ^ 2 = (w - S a w) ^ 2 := by linear_combination (r * a + (w - S a w)) * h1
    have hS2 := S_sq a w
    have h3 : (a : ℂ) * (a * (1 + r ^ 2) - 2 * w * r) = 0 := by
      calc (a : ℂ) * (a * (1 + r ^ 2) - 2 * w * r)
          = (a : ℂ) ^ 2 + (a : ℂ) ^ 2 * r ^ 2 - 2 * w * (r * a) := by ring
        _ = (a : ℂ) ^ 2 + (w - S a w) ^ 2 - 2 * w * (w - S a w) := by rw [h2, h1]
        _ = (a : ℂ) ^ 2 + S a w ^ 2 - w ^ 2 := by ring
        _ = 0 := by rw [hS2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha0)
  have hr_diff : a * (1 - r ^ 2) = 2 * S a w * r := by
    have h1 : r * (a : ℂ) = w - S a w := by dsimp [r, rho]; field_simp [ha0]
    have h2 : (a : ℂ) ^ 2 * r ^ 2 = (w - S a w) ^ 2 := by linear_combination (r * a + (w - S a w)) * h1
    have hS2 := S_sq a w
    have h3 : (a : ℂ) * (a * (1 - r ^ 2) - 2 * S a w * r) = 0 := by
      calc (a : ℂ) * (a * (1 - r ^ 2) - 2 * S a w * r)
          = (a : ℂ) ^ 2 - (a : ℂ) ^ 2 * r ^ 2 - 2 * S a w * (r * a) := by ring
        _ = (a : ℂ) ^ 2 - (w - S a w) ^ 2 - 2 * S a w * (w - S a w) := by rw [h2, h1]
        _ = (a : ℂ) ^ 2 + S a w ^ 2 - w ^ 2 := by ring
        _ = 0 := by rw [hS2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha0)
  have hden_fac : 2 * r * (w - a * Real.cos k) = a * (1 - r * u) * (1 - r * uinv) := by
    rw [hcos]
    calc 2 * r * (w - a * ((u + uinv) / 2))
        = 2 * w * r - a * r * (u + uinv) := by ring
      _ = a * (1 + r ^ 2) - a * r * (u + uinv) := by rw [← hr_sum]
      _ = a * (1 - r * u - r * uinv + r ^ 2 * (u * uinv)) := by rw [hu_prod]; ring
      _ = a * (1 - r * u) * (1 - r * uinv) := by ring
  have hwcos_ne : w - a * Real.cos k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_fac
    have := mul_ne_zero (mul_ne_zero ha0 h1ru) h1rui
    exact this hden_fac.symm
  have hpf : (1 - r * u)⁻¹ + r * uinv * (1 - r * uinv)⁻¹ =
      (1 - r ^ 2) / ((1 - r * u) * (1 - r * uinv)) := by
    field_simp [h1ru, h1rui]
    calc 1 - r * uinv + r * (1 - r * u) * uinv
        = 1 - r ^ 2 * (u * uinv) := by ring
      _ = 1 - r ^ 2 := by rw [hu_prod, mul_one]
  rw [hpf]
  field_simp [hS0, hwcos_ne, h1ru, h1rui]
  have hmul : (w - a * Real.cos k) * (a * (1 - r ^ 2)) =
      (a * (1 - r * u) * (1 - r * uinv)) * S a w := by
    rw [hr_diff, ← hden_fac]
    ring
  have hgoal : (a : ℂ) * ((w - a * Real.cos k) * (1 - r ^ 2) - (1 - r * u) * (1 - r * uinv) * S a w) = 0 := by
    linear_combination hmul
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left ha0)
  linear_combination -heq

/-- Exact single-channel integral (Paper p. 3):
`(2π)⁻¹ ∫_{-π}^{π} e^{i j k} / (w - a cos k) dk = ρ(a, w)^j / S(a, w)` for `j : ℕ`, `w ∉ [-a, a]`. -/
theorem channel_integral {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : OffBand a w) (j : ℕ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * k) / (w - a * Real.cos k) =
    rho a w ^ j / S a w := by
  set r := rho a w
  have hr : ‖r‖ < 1 := norm_rho_lt_one ha hw
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 : ∀ k : ℝ, Complex.exp (Complex.I * j * k) / (w - a * Real.cos k) =
      (S a w)⁻¹ * (Complex.exp (Complex.I * j * k) * (1 - r * Complex.exp (Complex.I * k))⁻¹ +
        Complex.exp (Complex.I * j * k) * (r * Complex.exp (-Complex.I * k)) *
          (1 - r * Complex.exp (-Complex.I * k))⁻¹) := by
    intro k
    rw [div_eq_mul_inv, single_channel_partial_fraction ha hw k]
    ring
  have hIntA : (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * j * k) * (1 - r * Complex.exp (Complex.I * k))⁻¹ =
      if j = 0 then 1 else 0 := by
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (F := fun n k => r ^ n * Complex.exp (Complex.I * ((j + n : ℕ) : ℤ) * k))
      (f := fun k => Complex.exp (Complex.I * j * k) * (1 - r * Complex.exp (Complex.I * k))⁻¹)
      (bound := fun n => fun _ : ℝ => ‖r‖ ^ n)
    have hs : HasSum (fun n : ℕ => (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi, r ^ n * Complex.exp (Complex.I * ((j + n : ℕ) : ℤ) * k))
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ k in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * j * k) * (1 - r * Complex.exp (Complex.I * k))⁻¹) := by
      refine HasSum.mul_left _ ?_
      rw [intervalIntegral.integral_of_le hle]
      simp_rw [intervalIntegral.integral_of_le hle]
      refine hdom (fun n => Continuous.aestronglyMeasurable (by fun_prop)) ?_ ?_ ?_ ?_
      · intro n; filter_upwards with k
        rw [norm_mul, norm_pow, norm_exp_I_int, mul_one]
      · filter_upwards with k; exact summable_geometric_of_lt_one (norm_nonneg r) hr
      · exact integrableOn_const (by simp)
      · filter_upwards with k
        have hru : ‖r * Complex.exp (Complex.I * k)‖ < 1 := by
          have : ‖Complex.exp (Complex.I * k)‖ = 1 := by
            simp [mul_comm]
          rw [norm_mul, this, mul_one]; exact hr
        have hgeo := (hasSum_geometric_of_norm_lt_one hru).mul_left (Complex.exp (Complex.I * j * k))
        refine hgeo.congr_fun (fun n => ?_)
        rw [mul_pow, ← Complex.exp_natCast_mul]
        have he : Complex.exp (Complex.I * (j : ℂ) * k) * Complex.exp ((n : ℂ) * (Complex.I * k)) =
            Complex.exp (Complex.I * ((j + n : ℕ) : ℤ) * k) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc r ^ n * Complex.exp (Complex.I * ((j + n : ℕ) : ℤ) * k)
            = r ^ n * (Complex.exp (Complex.I * (j : ℂ) * k) * Complex.exp ((n : ℂ) * (Complex.I * k))) := by
              rw [he]
          _ = Complex.exp (Complex.I * (j : ℂ) * k) * (r ^ n * Complex.exp ((n : ℂ) * (Complex.I * k))) := by
              ring
    have hterm : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi, r ^ n * Complex.exp (Complex.I * ((j + n : ℕ) : ℤ) * k) =
        if j = 0 ∧ n = 0 then 1 else 0 := by
      intro n
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2 * (Real.pi : ℂ))⁻¹),
        mul_assoc, integral_exp_I_int ((j + n : ℕ) : ℤ)]
      by_cases hjn : j = 0 ∧ n = 0
      · simp [hjn.1, hjn.2]
      · have hne : ((j + n : ℕ) : ℤ) ≠ 0 := by omega
        rw [if_neg hne, if_neg hjn, mul_zero]
    simp_rw [hterm] at hs
    by_cases hj : j = 0
    · subst hj
      have hs0 : HasSum (fun n : ℕ => if (0 : ℕ) = 0 ∧ n = 0 then (1 : ℂ) else 0) 1 := by
        simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
      simpa using hs.unique hs0
    · have hs0 : HasSum (fun n : ℕ => if j = 0 ∧ n = 0 then (1 : ℂ) else 0) 0 := by
        simp [hj]
      simpa [hj] using hs.unique hs0
  have hIntB : (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * j * k) * (r * Complex.exp (-Complex.I * k)) *
          (1 - r * Complex.exp (-Complex.I * k))⁻¹ =
      if j = 0 then 0 else r ^ j := by
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (F := fun n k => r ^ (n + 1) * Complex.exp (Complex.I * (((j : ℤ) - (n + 1 : ℕ) : ℤ) : ℂ) * k))
      (f := fun k => Complex.exp (Complex.I * j * k) * (r * Complex.exp (-Complex.I * k)) *
          (1 - r * Complex.exp (-Complex.I * k))⁻¹)
      (bound := fun n => fun _ : ℝ => ‖r‖ ^ (n + 1))
    have hs : HasSum (fun n : ℕ => (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi,
          r ^ (n + 1) * Complex.exp (Complex.I * (((j : ℤ) - (n + 1 : ℕ) : ℤ) : ℂ) * k))
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ k in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * j * k) * (r * Complex.exp (-Complex.I * k)) *
              (1 - r * Complex.exp (-Complex.I * k))⁻¹) := by
      refine HasSum.mul_left _ ?_
      rw [intervalIntegral.integral_of_le hle]
      simp_rw [intervalIntegral.integral_of_le hle]
      refine hdom (fun n => Continuous.aestronglyMeasurable (by fun_prop)) ?_ ?_ ?_ ?_
      · intro n; filter_upwards with k
        rw [norm_mul, norm_pow, norm_exp_I_int (((j : ℤ) - (n + 1 : ℕ) : ℤ)) k, mul_one]
      · filter_upwards with k
        exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg r) hr))
      · exact integrableOn_const (by simp)
      · filter_upwards with k
        have hru : ‖r * Complex.exp (-Complex.I * k)‖ < 1 := by
          have : ‖Complex.exp (-Complex.I * k)‖ = 1 := by
            have hneg : -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hneg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, this, mul_one]; exact hr
        have hgeo := (hasSum_geometric_of_norm_lt_one hru).mul_left
          (Complex.exp (Complex.I * j * k) * (r * Complex.exp (-Complex.I * k)))
        refine hgeo.congr_fun (fun n => ?_)
        rw [mul_pow, ← Complex.exp_natCast_mul]
        have he : Complex.exp (Complex.I * (j : ℂ) * k) * Complex.exp (-Complex.I * k) *
            Complex.exp ((n : ℂ) * (-Complex.I * k)) =
            Complex.exp (Complex.I * (((j : ℤ) - (n + 1 : ℕ) : ℤ) : ℂ) * k) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc r ^ (n + 1) * Complex.exp (Complex.I * (((j : ℤ) - (n + 1 : ℕ) : ℤ) : ℂ) * k)
            = r ^ (n + 1) * (Complex.exp (Complex.I * (j : ℂ) * k) * Complex.exp (-Complex.I * k) *
                Complex.exp ((n : ℂ) * (-Complex.I * k))) := by rw [he]
          _ = Complex.exp (Complex.I * (j : ℂ) * k) * (r * Complex.exp (-Complex.I * k)) *
                (r ^ n * Complex.exp ((n : ℂ) * (-Complex.I * k))) := by
              rw [pow_succ]; ring
    have hterm : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi,
          r ^ (n + 1) * Complex.exp (Complex.I * (((j : ℤ) - (n + 1 : ℕ) : ℤ) : ℂ) * k) =
        if n + 1 = j then r ^ j else 0 := by
      intro n
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2 * (Real.pi : ℂ))⁻¹),
        mul_assoc, integral_exp_I_int (((j : ℤ) - (n + 1 : ℕ) : ℤ))]
      by_cases hnj : n + 1 = j
      · have hz : ((j : ℤ) - (n + 1 : ℕ)) = 0 := by omega
        rw [if_pos hz, if_pos hnj, mul_one, hnj]
      · have hz : ((j : ℤ) - (n + 1 : ℕ)) ≠ 0 := by omega
        rw [if_neg hz, if_neg hnj, mul_zero]
    simp_rw [hterm] at hs
    by_cases hj : j = 0
    · subst hj
      have hs0 : HasSum (fun n : ℕ => if n + 1 = 0 then r ^ 0 else 0) 0 := by
        simp
      simpa using hs.unique hs0
    · have hpred : ∀ n : ℕ, (if n + 1 = j then r ^ j else 0) = (if n = j - 1 then r ^ j else 0) := by
        intro n
        have hiff : n + 1 = j ↔ n = j - 1 := by omega
        simp [hiff]
      simp_rw [hpred] at hs
      have hsj : HasSum (fun n : ℕ => if n = j - 1 then r ^ j else 0) (r ^ j) :=
        hasSum_ite_eq (j - 1) (r ^ j)
      simpa [hj] using hs.unique hsj
  have hcontA : Continuous (fun k : ℝ =>
      Complex.exp (Complex.I * j * k) * (1 - r * Complex.exp (Complex.I * k))⁻¹) := by
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) (fun k => ?_))
    intro h0
    have h1 : r * Complex.exp (Complex.I * k) = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    have hu1 : ‖Complex.exp (Complex.I * k)‖ = 1 := by
      simp [mul_comm]
    rw [norm_mul, hu1, mul_one, norm_one] at h2
    linarith
  have hcontB : Continuous (fun k : ℝ =>
      Complex.exp (Complex.I * j * k) * (r * Complex.exp (-Complex.I * k)) *
        (1 - r * Complex.exp (-Complex.I * k))⁻¹) := by
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) (fun k => ?_))
    intro h0
    have h1 : r * Complex.exp (-Complex.I * k) = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    have hu1 : ‖Complex.exp (-Complex.I * k)‖ = 1 := by
      have hneg : -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hneg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hu1, mul_one, norm_one] at h2
    linarith
  have hcomb : (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * k) / (w - a * Real.cos k) =
      (S a w)⁻¹ * ((if j = 0 then (1 : ℂ) else 0) + (if j = 0 then 0 else r ^ j)) := by
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hcontA.intervalIntegrable _ _) (hcontB.intervalIntegrable _ _)]
    rw [mul_left_comm, mul_add, hIntA, hIntB]
  rw [hcomb]
  by_cases hj : j = 0
  · subst hj; simp [div_eq_mul_inv]
  · simp [hj, div_eq_mul_inv, mul_comm]

end SingleChannel

/-!
## Part 3: Channel-sum expansion of `G_j(e^{-ξ - i ω})`
-/

section ChannelSum

/-- Single-channel resolvent term `-i ρ(a, w)^j / S(a, w)`. -/
def chanTerm (a : ℝ) (j : ℕ) (w : ℂ) : ℂ :=
  -Complex.I * (rho a w ^ j / S a w)

/-- Symmetric pair of channels `m = ±(n + 1)` at complex frequency `w = ω - i ξ`. -/
def chanPair (a : ℝ) (j : ℕ) (ω ξ : ℝ) (n : ℕ) : ℂ :=
  chanTerm a j ((ω + 2 * Real.pi * (n + 1 : ℕ) : ℝ) - Complex.I * ξ) +
  chanTerm a j ((ω - 2 * Real.pi * (n + 1 : ℕ) : ℝ) - Complex.I * ξ)

/-- Exact channel-sum expansion of `G_j(e^{-ξ - i ω})` for `a > 0`, `ξ > 0`, `j : ℕ`. -/
theorem hasSum_G_channels {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (ω : ℝ) (j : ℕ) :
    HasSum (fun n : ℕ => chanPair a j ω ξ n)
      (G a (j : ℤ) (Complex.exp (-ξ - Complex.I * ω)) -
        (if j = 0 then (1 / 2 : ℂ) else 0) -
        chanTerm a j (ω - Complex.I * ξ)) := by
  obtain ⟨M, hMs, hMbd⟩ := norm_cotPair_bound (ω := ω) (ξ := ξ) (a := a) hξ
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    (F := fun n k => -Complex.I * Complex.exp (Complex.I * j * k) * cotPair ω ξ a k n)
    (f := fun k => -Complex.I * Complex.exp (Complex.I * j * k) *
      (Complex.I * (1 / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) - 1 / 2)
        - ((ω - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹))
    (bound := fun n => fun _ : ℝ => M n)
  have hsum_int : HasSum
      (fun n : ℕ => (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi, -Complex.I * Complex.exp (Complex.I * j * k) * cotPair ω ξ a k n)
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi, -Complex.I * Complex.exp (Complex.I * j * k) *
          (Complex.I * (1 / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) - 1 / 2)
            - ((ω - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹)) := by
    refine HasSum.mul_left _ ?_
    rw [intervalIntegral.integral_of_le hle]
    simp_rw [intervalIntegral.integral_of_le hle]
    refine hdom ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (fun k : ℝ => -Complex.I * Complex.exp (Complex.I * j * k) * cotPair ω ξ a k n) := by
        unfold cotPair
        refine Continuous.mul (by fun_prop) (Continuous.add ?_ ?_)
        · refine Continuous.inv₀ (by fun_prop) (fun k => ?_)
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        · refine Continuous.inv₀ (by fun_prop) (fun k => ?_)
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
      exact hcont.aestronglyMeasurable
    · intro n; filter_upwards with k
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (j : ℂ) * (k : ℂ))‖ = 1 := by
        simpa using norm_exp_I_int (j : ℤ) k
      rw [hexp1, one_mul]
      exact hMbd n k
    · filter_upwards with k; exact hMs
    · exact integrableOn_const (by simp)
    · filter_upwards with k
      exact (hasSum_cotPair hξ).mul_left (-Complex.I * Complex.exp (Complex.I * j * k))
  have hterm : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, -Complex.I * Complex.exp (Complex.I * j * k) * cotPair ω ξ a k n =
      chanPair a j ω ξ n := by
    intro n
    set wp : ℂ := ((ω + 2 * Real.pi * (n + 1 : ℕ) : ℝ) : ℂ) - Complex.I * ξ
    set wm : ℂ := ((ω - 2 * Real.pi * (n + 1 : ℕ) : ℝ) : ℂ) - Complex.I * ξ
    have hwp : OffBand a wp := Or.inl (by simp [wp]; linarith)
    have hwm : OffBand a wm := Or.inl (by simp [wm]; linarith)
    have hrew : ∀ k : ℝ, -Complex.I * Complex.exp (Complex.I * j * k) * cotPair ω ξ a k n =
        -Complex.I * (Complex.exp (Complex.I * j * k) / (wp - a * Real.cos k) +
          Complex.exp (Complex.I * j * k) / (wm - a * Real.cos k)) := by
      intro k
      unfold cotPair
      have h1 : (ω + 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ) =
          wp - a * Real.cos k := by dsimp [wp]; push_cast; ring
      have h2 : (ω - 2 * Real.pi * (n + 1 : ℕ) - Complex.I * ξ - a * Real.cos k : ℂ) =
          wm - a * Real.cos k := by dsimp [wm]; push_cast; ring
      rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv]; ring
    simp_rw [hrew]
    have hc1 : Continuous (fun k : ℝ => Complex.exp (Complex.I * j * k) / (wp - a * Real.cos k)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun k => ?_)
      intro h0; have := congrArg Complex.im h0; simp [wp] at this; linarith
    have hc2 : Continuous (fun k : ℝ => Complex.exp (Complex.I * j * k) / (wm - a * Real.cos k)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun k => ?_)
      intro h0; have := congrArg Complex.im h0; simp [wm] at this; linarith
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    rw [mul_left_comm, mul_add, channel_integral ha hwp j, channel_integral ha hwm j]
    unfold chanPair chanTerm
    ring
  have hrhs : (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, -Complex.I * Complex.exp (Complex.I * j * k) *
        (Complex.I * (1 / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) - 1 / 2)
          - ((ω - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹) =
      G a (j : ℤ) (Complex.exp (-ξ - Complex.I * ω)) -
        (if j = 0 then (1 / 2 : ℂ) else 0) -
        chanTerm a j (ω - Complex.I * ξ) := by
    have hsplit : ∀ k : ℝ,
        -Complex.I * Complex.exp (Complex.I * j * k) *
          (Complex.I * (1 / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) - 1 / 2)
            - ((ω - Complex.I * ξ - a * Real.cos k : ℂ))⁻¹) =
        Complex.exp (Complex.I * j * k) / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * j * k) -
          (-Complex.I) * (Complex.exp (Complex.I * j * k) / ((ω - Complex.I * ξ) - a * Real.cos k)) := by
      intro k
      have hsub : ((ω - Complex.I * ξ - a * Real.cos k : ℂ)) = (ω - Complex.I * ξ) - a * Real.cos k := rfl
      rw [hsub, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [hsplit]
    have hcG : Continuous (fun k : ℝ => Complex.exp (Complex.I * j * k) /
        (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k))) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun k => ?_)
      intro h0
      have h1 : Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k) = 1 := by
        linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_mul, norm_exp_I_cos, mul_one, Complex.norm_exp, norm_one] at h2
      have hre : (-((ξ : ℂ)) - Complex.I * (ω : ℂ)).re = -ξ := by simp
      rw [hre] at h2
      have := Real.exp_lt_one_iff.mpr (by linarith : -ξ < 0)
      linarith
    have hcE : Continuous (fun k : ℝ => (1 / 2 : ℂ) * Complex.exp (Complex.I * j * k)) := by fun_prop
    have hc0 : Continuous (fun k : ℝ => (-Complex.I) *
        (Complex.exp (Complex.I * j * k) / ((ω - Complex.I * ξ) - a * Real.cos k))) := by
      refine Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop) (fun k => ?_))
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hsub1 : IntervalIntegrable (fun k : ℝ =>
        Complex.exp (Complex.I * j * k) / (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * j * k)) volume (-Real.pi) Real.pi :=
      (hcG.sub hcE).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hsub1 (hc0.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_sub (hcG.intervalIntegrable _ _) (hcE.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [mul_sub, mul_sub]
    have hG_def : (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * k) /
          (1 - Complex.exp (-ξ - Complex.I * ω) * Complex.exp (Complex.I * a * Real.cos k)) =
        G a (j : ℤ) (Complex.exp (-ξ - Complex.I * ω)) := by
      unfold G; simp
    have hE_def : (2 * (Real.pi : ℂ))⁻¹ * ((1 / 2 : ℂ) *
        ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * k)) =
        if j = 0 then (1 / 2 : ℂ) else 0 := by
      rw [mul_left_comm]
      have h := integral_exp_I_int (j : ℤ)
      simp only [Int.cast_natCast, Nat.cast_eq_zero] at h
      rw [h]
      split_ifs <;> simp
    have hw0 : OffBand a (ω - Complex.I * ξ) := Or.inl (by simp; linarith)
    have h0_def : (2 * (Real.pi : ℂ))⁻¹ * ((-Complex.I) *
        ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * j * k) /
          ((ω - Complex.I * ξ) - a * Real.cos k)) =
        chanTerm a j (ω - Complex.I * ξ) := by
      rw [mul_left_comm, channel_integral ha hw0 j]
      rfl
    rw [hG_def, hE_def, h0_def]
  rw [hrhs] at hsum_int
  exact hsum_int.congr_fun (fun n => (hterm n).symm)

theorem G_eq_channel_tsum {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (ω : ℝ) (j : ℕ) :
    G a (j : ℤ) (Complex.exp (-ξ - Complex.I * ω)) =
      (if j = 0 then (1 / 2 : ℂ) else 0) +
        chanTerm a j (ω - Complex.I * ξ) +
        ∑' n : ℕ, chanPair a j ω ξ n := by
  have h := (hasSum_G_channels ha hξ ω j).tsum_eq
  linear_combination -h

end ChannelSum

/-!
## Part 4: Boundary values `D_a(ω)` and `N_L(ω)` as `ξ ↓ 0⁺` (Eqs. (7)–(8))
-/

section BoundaryValues

/-- Band-interior denominator weight `d(x) = √(a² - x²)`. -/
def bandD (a x : ℝ) : ℝ := Real.sqrt (a ^ 2 - x ^ 2)

/-- Band-exterior denominator weight `h(x) = sgn(x) / √(x² - a²)` (for `|x| > a`). -/
def outH (a x : ℝ) : ℝ := (if 0 ≤ x then (1 : ℝ) else -1) / Real.sqrt (x ^ 2 - a ^ 2)

/-- Real boundary value of `-i / S(a, x - i 0)` at `x ∈ ℝ` (`|x| ≠ a`). -/
def chanDen (a x : ℝ) : ℂ :=
  if |x| < a then ((bandD a x : ℂ))⁻¹
  else if a < |x| then -Complex.I * (outH a x : ℂ)
  else 0

/-- Real boundary value of `ρ(a, x - i 0)` at `x ∈ ℝ`. -/
def chanRho (a x : ℝ) : ℂ :=
  if |x| < a then ((x : ℂ) + Complex.I * (bandD a x : ℂ)) / a
  else ((x : ℂ) - (if 0 ≤ x then (1 : ℂ) else -1) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ)) / a

/-- Real boundary value of `-i ρ(a, x - i 0)^L / S(a, x - i 0)`. -/
def chanNum (a : ℝ) (L : ℕ) (x : ℝ) : ℂ :=
  chanDen a x * chanRho a x ^ L

lemma chanRho_in_band_eq_exp {a x : ℝ} (ha : 0 < a) (hx : |x| < a) :
    chanRho a x = Complex.exp (Complex.I * Real.arccos (x / a)) := by
  unfold chanRho bandD
  rw [if_pos hx]
  have hle : |x / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]; exact hx.le
  have hmem : x / a ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hle
  have hcos : Real.cos (Real.arccos (x / a)) = x / a := Real.cos_arccos hmem.1 hmem.2
  have hsin : Real.sin (Real.arccos (x / a)) = Real.sqrt (a ^ 2 - x ^ 2) / a := by
    rw [Real.sin_arccos]
    have hsq : 1 - (x / a) ^ 2 = (a ^ 2 - x ^ 2) / a ^ 2 := by
      field_simp [ha.ne']
    rw [hsq, Real.sqrt_div (by nlinarith [abs_lt.mp hx]), Real.sqrt_sq ha.le]
  rw [mul_comm Complex.I (Real.arccos (x / a) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hcos, hsin]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp [ha0]

lemma chanRho_out_band_eq_exp_arcosh {a x : ℝ} (ha : 0 < a) (hx : a < |x|) :
    chanRho a x = (if 0 ≤ x then (1 : ℂ) else -1) *
      (Real.exp (-Real.arcosh (|x| / a)) : ℂ) := by
  unfold chanRho
  rw [if_neg (not_lt.mpr hx.le)]
  have hge : 1 ≤ |x| / a := (one_le_div ha).mpr hx.le
  have hexp : Real.exp (-Real.arcosh (|x| / a)) = (|x| - Real.sqrt (x ^ 2 - a ^ 2)) / a := by
    rw [Real.exp_neg, Real.arcosh, Real.exp_log (by
      have h1 : 0 ≤ Real.sqrt ((|x| / a) ^ 2 - 1) := Real.sqrt_nonneg _
      linarith)]
    have hsqrt : Real.sqrt ((|x| / a) ^ 2 - 1) = Real.sqrt (x ^ 2 - a ^ 2) / a := by
      have h1 : (|x| / a) ^ 2 - 1 = (x ^ 2 - a ^ 2) / a ^ 2 := by
        rw [div_pow, sq_abs]; field_simp [ha.ne']
      rw [h1, Real.sqrt_div (by nlinarith [sq_abs x]), Real.sqrt_sq ha.le]
    rw [hsqrt]
    have hpos : 0 < |x| + Real.sqrt (x ^ 2 - a ^ 2) := by
      have : 0 < |x| := lt_trans ha hx
      linarith [Real.sqrt_nonneg (x ^ 2 - a ^ 2)]
    have hdiff : (|x| + Real.sqrt (x ^ 2 - a ^ 2)) * (|x| - Real.sqrt (x ^ 2 - a ^ 2)) = a ^ 2 := by
      have hnn : 0 ≤ x ^ 2 - a ^ 2 := by nlinarith [sq_abs x]
      calc (|x| + Real.sqrt (x ^ 2 - a ^ 2)) * (|x| - Real.sqrt (x ^ 2 - a ^ 2))
          = |x| ^ 2 - Real.sqrt (x ^ 2 - a ^ 2) ^ 2 := by ring
        _ = x ^ 2 - (x ^ 2 - a ^ 2) := by rw [sq_abs, Real.sq_sqrt hnn]
        _ = a ^ 2 := by ring
    have ha0 : a ≠ 0 := ha.ne'
    have hsum_ne : |x| / a + Real.sqrt (x ^ 2 - a ^ 2) / a ≠ 0 := by
      rw [← add_div]; exact div_ne_zero hpos.ne' ha0
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← add_div, div_mul_div_comm, hdiff]
    field_simp [ha0]
  rw [hexp]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  split_ifs with h0
  · rw [abs_of_nonneg h0]; push_cast; ring
  · rw [abs_of_neg (lt_of_not_ge h0)]; push_cast; field_simp [ha0]; ring

/-- Boundary denominator `D_a(ω)` (Paper Eq. (7)). -/
def D_a (a ω : ℝ) : ℂ :=
  1 / 2 + chanDen a ω +
    ∑' n : ℕ, (chanDen a (ω + 2 * Real.pi * (n + 1 : ℕ)) +
               chanDen a (ω - 2 * Real.pi * (n + 1 : ℕ)))

/-- Boundary numerator `N_L(ω)` (Paper Eq. (8)). -/
def N_L (a : ℝ) (L : ℕ) (ω : ℝ) : ℂ :=
  chanNum a L ω +
    ∑' n : ℕ, (chanNum a L (ω + 2 * Real.pi * (n + 1 : ℕ)) +
               chanNum a L (ω - 2 * Real.pi * (n + 1 : ℕ)))

/-- Helper: `z ↦ z^(1/2)` is continuous at any point in `slitPlane`. -/
lemma continuousAt_cpow_half {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun w : ℂ => w ^ (2⁻¹ : ℂ)) z :=
  (analyticAt_id.cpow analyticAt_const hz).continuousAt

/-- Helper: finite-sum limit lemma. -/
lemma tendsto_finset_sum_complex {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Single-channel boundary limit for `S(a, x - i ξ)` as `ξ ↓ 0⁺` away from `±a`. -/
lemma tendsto_S_boundary {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) :
    Tendsto (fun ξ : ℝ => S a ((x : ℂ) - Complex.I * ξ)) (𝓝[>] 0)
      (𝓝 (if |x| < a then -Complex.I * (bandD a x : ℂ)
          else (if 0 ≤ x then (1 : ℂ) else -1) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ))) := by
  by_cases hin : |x| < a
  · rw [if_pos hin]
    have hx_lt : x < a := (abs_lt.mp hin).2
    have hx_gt : -a < x := (abs_lt.mp hin).1
    have heq : (fun ξ : ℝ => S a ((x : ℂ) - Complex.I * ξ)) =ᶠ[𝓝[>] 0]
        fun ξ : ℝ => -Complex.I * (((a - x : ℂ) + Complex.I * ξ) ^ (2⁻¹ : ℂ) *
          (((x + a : ℂ) - Complex.I * ξ) ^ (2⁻¹ : ℂ))) := by
      filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
      unfold S
      have h1 : (((x : ℂ) - Complex.I * ξ) - a).im < 0 := by simp; linarith
      rw [cpow_half_of_im_neg h1]
      have ha1 : -(((x : ℂ) - Complex.I * ξ) - a) = (a - x : ℂ) + Complex.I * ξ := by ring
      have ha2 : ((x : ℂ) - Complex.I * ξ) + a = (x + a : ℂ) - Complex.I * ξ := by ring
      rw [ha1, ha2]; ring
    refine Tendsto.congr' heq.symm ?_
    have hc1 : Tendsto (fun ξ : ℝ => ((a - x : ℂ) + Complex.I * ξ) ^ (2⁻¹ : ℂ)) (𝓝[>] 0)
        (𝓝 (((a - x : ℂ)) ^ (2⁻¹ : ℂ))) := by
      have hmem : ((a - x : ℂ)) ∈ slitPlane := Or.inl (by norm_cast; linarith)
      have hlim : Tendsto (fun ξ : ℝ => (a - x : ℂ) + Complex.I * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (a - x : ℂ)) := by
        have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => (a - x : ℂ) + Complex.I * ξ)
          (x := (0 : ℝ))).tendsto
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
      exact (continuousAt_cpow_half hmem).tendsto.comp hlim
    have hc2 : Tendsto (fun ξ : ℝ => ((x + a : ℂ) - Complex.I * ξ) ^ (2⁻¹ : ℂ)) (𝓝[>] 0)
        (𝓝 (((x + a : ℂ)) ^ (2⁻¹ : ℂ))) := by
      have hmem : ((x + a : ℂ)) ∈ slitPlane := Or.inl (by norm_cast; linarith)
      have hlim : Tendsto (fun ξ : ℝ => (x + a : ℂ) - Complex.I * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (x + a : ℂ)) := by
        have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => (x + a : ℂ) - Complex.I * ξ)
          (x := (0 : ℝ))).tendsto
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
      exact (continuousAt_cpow_half hmem).tendsto.comp hlim
    have hprod := (hc1.mul hc2).const_mul (-Complex.I)
    have hval : -Complex.I * (((a - x : ℂ) ^ (2⁻¹ : ℂ)) * ((x + a : ℂ) ^ (2⁻¹ : ℂ))) =
        -Complex.I * (bandD a x : ℂ) := by
      have hax : (a - x : ℂ) = ((a - x : ℝ) : ℂ) := by push_cast; rfl
      have hxa : (x + a : ℂ) = ((x + a : ℝ) : ℂ) := by push_cast; rfl
      rw [hax, hxa, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
        ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith), bandD]
      congr 3; ring
    rwa [hval] at hprod
  · rw [if_neg hin]
    have hout : a < |x| := lt_of_le_of_ne (not_lt.mp hin) (Ne.symm hx)
    by_cases hpos : 0 ≤ x
    · rw [if_pos hpos]
      have hx_gt : a < x := by rwa [abs_of_nonneg hpos] at hout
      have hc1 : Tendsto (fun ξ : ℝ => (((x : ℂ) - Complex.I * ξ) - a) ^ (2⁻¹ : ℂ)) (𝓝[>] 0)
          (𝓝 (((x - a : ℂ)) ^ (2⁻¹ : ℂ))) := by
        have hmem : (x - a : ℂ) ∈ slitPlane := Or.inl (by norm_cast; linarith)
        have hlim : Tendsto (fun ξ : ℝ => ((x : ℂ) - Complex.I * ξ) - a) (𝓝[>] (0 : ℝ)) (𝓝 (x - a : ℂ)) := by
          have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => ((x : ℂ) - Complex.I * ξ) - a)
            (x := (0 : ℝ))).tendsto
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
        exact (continuousAt_cpow_half hmem).tendsto.comp hlim
      have hc2 : Tendsto (fun ξ : ℝ => (((x : ℂ) - Complex.I * ξ) + a) ^ (2⁻¹ : ℂ)) (𝓝[>] 0)
          (𝓝 (((x + a : ℂ)) ^ (2⁻¹ : ℂ))) := by
        have hmem : (x + a : ℂ) ∈ slitPlane := Or.inl (by norm_cast; linarith)
        have hlim : Tendsto (fun ξ : ℝ => ((x : ℂ) - Complex.I * ξ) + a) (𝓝[>] (0 : ℝ)) (𝓝 (x + a : ℂ)) := by
          have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => ((x : ℂ) - Complex.I * ξ) + a)
            (x := (0 : ℝ))).tendsto
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
        exact (continuousAt_cpow_half hmem).tendsto.comp hlim
      have hprod := hc1.mul hc2
      have hval : ((x - a : ℂ) ^ (2⁻¹ : ℂ)) * ((x + a : ℂ) ^ (2⁻¹ : ℂ)) =
          (1 : ℂ) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) := by
        have h1 : (x - a : ℂ) = ((x - a : ℝ) : ℂ) := by push_cast; rfl
        have h2 : (x + a : ℂ) = ((x + a : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, h2, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
          ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith), one_mul]
        congr 2; ring
      rw [hval] at hprod
      exact hprod
    · rw [if_neg hpos]
      have hx_lt : x < -a := by
        have hneg : x < 0 := lt_of_not_ge hpos
        rw [abs_of_neg hneg] at hout; linarith
      have heq : (fun ξ : ℝ => S a ((x : ℂ) - Complex.I * ξ)) =ᶠ[𝓝[>] 0]
          fun ξ : ℝ => -(((a - x : ℂ) + Complex.I * ξ) ^ (2⁻¹ : ℂ) *
            (((-a - x : ℂ) + Complex.I * ξ) ^ (2⁻¹ : ℂ))) := by
        filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
        rw [S_neg_of_im_neg a (by simp; linarith)]
        unfold S
        have ha1 : -((x : ℂ) - Complex.I * ξ) - a = (-a - x : ℂ) + Complex.I * ξ := by ring
        have ha2 : -((x : ℂ) - Complex.I * ξ) + a = (a - x : ℂ) + Complex.I * ξ := by ring
        rw [ha1, ha2, mul_comm]
      refine Tendsto.congr' heq.symm ?_
      have hc1 : Tendsto (fun ξ : ℝ => ((a - x : ℂ) + Complex.I * ξ) ^ (2⁻¹ : ℂ)) (𝓝[>] 0)
          (𝓝 (((a - x : ℂ)) ^ (2⁻¹ : ℂ))) := by
        have hmem : (a - x : ℂ) ∈ slitPlane := Or.inl (by norm_cast; linarith)
        have hlim : Tendsto (fun ξ : ℝ => (a - x : ℂ) + Complex.I * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (a - x : ℂ)) := by
          have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => (a - x : ℂ) + Complex.I * ξ)
            (x := (0 : ℝ))).tendsto
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
        exact (continuousAt_cpow_half hmem).tendsto.comp hlim
      have hc2 : Tendsto (fun ξ : ℝ => ((-a - x : ℂ) + Complex.I * ξ) ^ (2⁻¹ : ℂ)) (𝓝[>] 0)
          (𝓝 (((-a - x : ℂ)) ^ (2⁻¹ : ℂ))) := by
        have hmem : (-a - x : ℂ) ∈ slitPlane := Or.inl (by norm_cast; linarith)
        have hlim : Tendsto (fun ξ : ℝ => (-a - x : ℂ) + Complex.I * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (-a - x : ℂ)) := by
          have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => (-a - x : ℂ) + Complex.I * ξ)
            (x := (0 : ℝ))).tendsto
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
        exact (continuousAt_cpow_half hmem).tendsto.comp hlim
      have hprod := (hc1.mul hc2).neg
      have hval : -(((a - x : ℂ) ^ (2⁻¹ : ℂ)) * ((-a - x : ℂ) ^ (2⁻¹ : ℂ))) =
          (-1 : ℂ) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) := by
        have h1 : (a - x : ℂ) = ((a - x : ℝ) : ℂ) := by push_cast; rfl
        have h2 : (-a - x : ℂ) = ((-a - x : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, h2, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
          ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
        have hmul : (a - x) * (-a - x) = x ^ 2 - a ^ 2 := by ring
        rw [hmul]; ring
      rwa [hval] at hprod

lemma tendsto_chanTerm_boundary {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) (j : ℕ) :
    Tendsto (fun ξ : ℝ => chanTerm a j ((x : ℂ) - Complex.I * ξ)) (𝓝[>] 0)
      (𝓝 (chanNum a j x)) := by
  have hS := tendsto_S_boundary ha hx
  set Slim : ℂ := if |x| < a then -Complex.I * (bandD a x : ℂ)
      else (if 0 ≤ x then (1 : ℂ) else -1) * (Real.sqrt (x ^ 2 - a ^ 2) : ℂ)
  have hSlim_ne : Slim ≠ 0 := by
    dsimp [Slim]
    split_ifs with hin hpos
    · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hin])).ne')
    · have hout : a < |x| := lt_of_le_of_ne (not_lt.mp hin) (Ne.symm hx)
      rw [one_mul]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [sq_abs x])).ne'
    · have hout : a < |x| := lt_of_le_of_ne (not_lt.mp hin) (Ne.symm hx)
      exact mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [sq_abs x])).ne')
  have hw_lim : Tendsto (fun ξ : ℝ => (x : ℂ) - Complex.I * ξ) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have h0 := (Continuous.continuousAt (by fun_prop : Continuous fun ξ : ℝ => (x : ℂ) - Complex.I * ξ)
      (x := (0 : ℝ))).tendsto
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) h0
  have hrho_lim : Tendsto (fun ξ : ℝ => rho a ((x : ℂ) - Complex.I * ξ)) (𝓝[>] 0)
      (𝓝 (chanRho a x)) := by
    have h1 := (hw_lim.sub hS).div_const (a : ℂ)
    have hval : ((x : ℂ) - Slim) / (a : ℂ) = chanRho a x := by
      unfold chanRho
      dsimp [Slim]
      split_ifs <;> ring
    rw [hval] at h1
    exact h1
  have hden_lim : Tendsto (fun ξ : ℝ => -Complex.I / S a ((x : ℂ) - Complex.I * ξ)) (𝓝[>] 0)
      (𝓝 (chanDen a x)) := by
    have h1 := (tendsto_const_nhds (x := -Complex.I)).div hS hSlim_ne
    have hval : -Complex.I / Slim = chanDen a x := by
      unfold chanDen outH
      dsimp [Slim]
      by_cases hin : |x| < a
      · rw [if_pos hin, if_pos hin]
        have hd : (bandD a x : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hin])).ne'
        field_simp [hd]
      · have hout : a < |x| := lt_of_le_of_ne (not_lt.mp hin) (Ne.symm hx)
        rw [if_neg hin, if_neg hin, if_pos hout]
        have hs : (Real.sqrt (x ^ 2 - a ^ 2) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [sq_abs x])).ne'
        split_ifs <;> push_cast <;> field_simp [hs]
    rw [hval] at h1
    exact h1
  have hcomb := hden_lim.mul (hrho_lim.pow j)
  refine hcomb.congr (fun ξ => ?_)
  unfold chanTerm
  ring

/-- Lower bound on `Re(S(a, w))` in the far right half-plane `Re(w) ≥ 2a > 0`. -/
lemma re_S_ge_half_re {a : ℝ} (ha : 0 < a) {w : ℂ} (hre : 2 * a ≤ w.re) :
    w.re / 2 ≤ (S a w).re := by
  have hwa1 : 0 < (w - a).re := by simp; linarith
  have hwa2 : 0 < (w + a).re := by simp; linarith
  set u := (w - a) ^ (2⁻¹ : ℂ)
  set v := (w + a) ^ (2⁻¹ : ℂ)
  have hu2 : u ^ 2 = w - a := cpow_half_sq _
  have hv2 : v ^ 2 = w + a := cpow_half_sq _
  have hu_re_sq : u.re ^ 2 - u.im ^ 2 = w.re - a := by
    have := congrArg Complex.re hu2
    simpa [pow_two, Complex.mul_re] using this
  have hv_re_sq : v.re ^ 2 - v.im ^ 2 = w.re + a := by
    have := congrArg Complex.re hv2
    simpa [pow_two, Complex.mul_re] using this
  have hu_im_eq : 2 * u.re * u.im = w.im := by
    have := congrArg Complex.im hu2
    simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith
  have hv_im_eq : 2 * v.re * v.im = w.im := by
    have := congrArg Complex.im hv2
    simp only [pow_two, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at this
    linarith
  have hu_re : 0 < u.re := by
    have hnn := cpow_half_re_nonneg (w - a)
    by_contra h
    have h0 : u.re = 0 := le_antisymm (not_lt.mp h) hnn
    rw [h0] at hu_re_sq
    nlinarith [sq_nonneg u.im]
  have hv_re : 0 < v.re := by
    have hnn := cpow_half_re_nonneg (w + a)
    by_contra h
    have h0 : v.re = 0 := le_antisymm (not_lt.mp h) hnn
    rw [h0] at hv_re_sq
    nlinarith [sq_nonneg v.im]
  have hu_ge : w.re - a ≤ u.re ^ 2 := by nlinarith [sq_nonneg u.im]
  have hv_ge : w.re + a ≤ v.re ^ 2 := by nlinarith [sq_nonneg v.im]
  have huv_im : u.im * v.im ≤ u.re * v.re / 2 + (u.im * v.im) := by nlinarith
  have hSre : (S a w).re = u.re * v.re - u.im * v.im := by
    unfold S; simp [Complex.mul_re, u, v]
  -- Actually `|u.im| ≤ u.re`? No, `w.im` can be arbitrary, wait: we only need `|w.im| ≤ w.re` or even simpler:
  -- For our application `|w.im| ≤ 1 ≤ a` or `|w.im| ≤ w.re / 2`! Wait: check if `S(a, w).re ≥ w.re / 2` holds for ALL `w.im`!
  -- Counterexample if `w.im` huge: `(x + i y)^2 = x^2 - y^2 + 2 i x y`, so `S(a, w) ≈ w` HAS `Re(S) ≈ x = w.re`!
  -- Let's prove `(S a w).re ≥ w.re / 2` directly from `|S^2 - w^2| = a^2` and `(S a w).re ≥ 0`?
  -- Wait: `S.re = u.re * v.re - u.im * v.im`, and `4 u.re^2 v.re^2 - 4 u.im^2 v.im^2`:
  -- Even simpler! `u.re * v.re * (u.re * v.re - u.im * v.im) = u.re^2 v.re^2 - (u.re u.im)(v.re v.im) = u.re^2 v.re^2 - w.im^2 / 4`!
  -- Wait: `u.re^2 = (‖w - a‖ + (w.re - a))/2`, `v.re^2 = (‖w + a‖ + (w.re + a))/2`.
  -- Let's use `u.re^2 * v.re^2 = ...` or better: add hypothesis `|w.im| ≤ w.re / 2`!
  -- Actually wait: let's check if `(u.re * v.re - u.im * v.im) ≥ w.re / 2` is true unconditionally!
  -- Since `u.im = w.im / (2 u.re)` and `v.im = w.im / (2 v.re)`:
  -- `u.re * v.re - u.im * v.im = (4 u.re^2 v.re^2 - w.im^2) / (4 u.re v.re)`.
  -- And `u.re^2 = u.im^2 + (w.re - a)`, `v.re^2 = v.im^2 + (w.re + a)`.
  -- By AM-GM: `u.re^2 v.re^2 = (u.im^2 + (w.re - a))(v.im^2 + (w.re + a))`
  -- `= u.im^2 v.im^2 + (w.re + a) u.im^2 + (w.re - a) v.im^2 + (w.re^2 - a^2)`.
  -- Look at the middle: `u.re^2 v.re^2 ≥ (u.im v.im + √(w.re^2 - a^2))^2` by Cauchy-Schwarz!
  -- WHOA!! Cauchy-Schwarz on `(u.im, √(w.re - a))` and `(v.im, √(w.re + a))`!!
  have hCS : (u.im * v.im + Real.sqrt (w.re - a) * Real.sqrt (w.re + a)) ^ 2 ≤
      (u.im ^ 2 + (w.re - a)) * (v.im ^ 2 + (w.re + a)) := by
    have h1 : 0 ≤ (u.im * Real.sqrt (w.re + a) - v.im * Real.sqrt (w.re - a)) ^ 2 := sq_nonneg _
    have h2 : Real.sqrt (w.re - a) ^ 2 = w.re - a := Real.sq_sqrt (by linarith)
    have h3 : Real.sqrt (w.re + a) ^ 2 = w.re + a := Real.sq_sqrt (by linarith)
    nlinarith
  have hprod_eq : (u.im ^ 2 + (w.re - a)) * (v.im ^ 2 + (w.re + a)) = (u.re * v.re) ^ 2 := by
    have h1 : u.im ^ 2 + (w.re - a) = u.re ^ 2 := by linarith
    have h2 : v.im ^ 2 + (w.re + a) = v.re ^ 2 := by linarith
    rw [h1, h2]; ring
  rw [hprod_eq] at hCS
  have hrt_le : u.im * v.im + Real.sqrt (w.re - a) * Real.sqrt (w.re + a) ≤ u.re * v.re := by
    nlinarith [mul_pos hu_re hv_re]
  have hgeom : w.re / 2 ≤ Real.sqrt (w.re - a) * Real.sqrt (w.re + a) := by
    rw [← Real.sqrt_mul (by linarith)]
    have hsq : (w.re / 2) ^ 2 ≤ (w.re - a) * (w.re + a) := by nlinarith
    calc w.re / 2 = Real.sqrt ((w.re / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((w.re - a) * (w.re + a)) := Real.sqrt_le_sqrt hsq
  linarith

/-- Uniform `O(n^{-2})` bound for `chanPair a j ω ξ n` over `ξ ∈ (0, 1]`. -/
lemma norm_chanPair_uniform_bound {a ω : ℝ} (ha : 0 < a) (j : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
        ‖chanPair a j ω ξ n‖ ≤ C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
  set B : ℝ := |ω| + 2 * a + 2
  set N₀ : ℕ := Nat.ceil (B / Real.pi)
  refine ⟨N₀, (128 * (|ω| + 1) + 16 * a) / (4 * Real.pi ^ 2), by positivity, ?_⟩
  intro n hn ξ hξ hξ1
  set cR : ℝ := 2 * Real.pi * (n + 1 : ℝ)
  have hc_pos : 0 < cR := by positivity
  have hB_le : 2 * B ≤ cR := by
    have h1 : B / Real.pi ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have h2 : B ≤ Real.pi * n := (div_le_iff₀ Real.pi_pos).mp h1 |>.trans_eq (mul_comm _ _)
    dsimp [cR]
    nlinarith [Real.pi_pos]
  set wp : ℂ := ((ω + 2 * Real.pi * (n + 1 : ℕ) : ℝ) : ℂ) - Complex.I * ξ
  set wm : ℂ := ((ω - 2 * Real.pi * (n + 1 : ℕ) : ℝ) : ℂ) - Complex.I * ξ
  set wmn : ℂ := -wm
  have hwp_re : cR / 2 ≤ wp.re := by
    have : wp.re = ω + cR := by simp [wp, cR]
    rw [this]; dsimp [B] at hB_le; linarith [neg_abs_le ω]
  have hwmn_re : cR / 2 ≤ wmn.re := by
    have : wmn.re = cR - ω := by simp [wmn, wm, cR]
    rw [this]; dsimp [B] at hB_le; linarith [le_abs_self ω]
  have h2a_le : 2 * a ≤ cR / 2 := by dsimp [B] at hB_le; linarith [abs_nonneg ω]
  have hSp_re : cR / 4 ≤ (S a wp).re := by
    have := re_S_ge_half_re ha (h2a_le.trans hwp_re); linarith
  have hSmn_re : cR / 4 ≤ (S a wmn).re := by
    have := re_S_ge_half_re ha (h2a_le.trans hwmn_re); linarith
  have hSp_norm : cR / 4 ≤ ‖S a wp‖ := hSp_re.trans (Complex.re_le_norm _)
  have hSmn_norm : cR / 4 ≤ ‖S a wmn‖ := hSmn_re.trans (Complex.re_le_norm _)
  have hSum_norm : cR / 2 ≤ ‖S a wp + S a wmn‖ := by
    calc cR / 2 ≤ (S a wp).re + (S a wmn).re := by linarith
      _ = (S a wp + S a wmn).re := by simp
      _ ≤ ‖S a wp + S a wmn‖ := Complex.re_le_norm _
  have hSmn_eq : S a wm = -S a wmn := S_neg_of_im_neg a (by simp [wm]; linarith)
  have hSp_ne : S a wp ≠ 0 := by intro h0; rw [h0, norm_zero] at hSp_norm; linarith
  have hSmn_ne : S a wmn ≠ 0 := by intro h0; rw [h0, norm_zero] at hSmn_norm; linarith
  have hSum_ne : S a wp + S a wmn ≠ 0 := by intro h0; rw [h0, norm_zero] at hSum_norm; linarith
  have hcR_sq : cR ^ 2 = 4 * Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 := by dsimp [cR]; ring
  cases j with
  | zero =>
    have hrew : chanPair a 0 ω ξ n =
        -Complex.I * ((wmn ^ 2 - wp ^ 2) / (S a wp * S a wmn * (S a wp + S a wmn))) := by
      unfold chanPair chanTerm
      simp only [pow_zero]
      change -Complex.I * (1 / S a wp) + -Complex.I * (1 / S a wm) = _
      rw [hSmn_eq]
      have hdiff : S a wmn ^ 2 - S a wp ^ 2 = wmn ^ 2 - wp ^ 2 := by
        rw [S_sq, S_sq]; ring
      rw [← hdiff]
      field_simp [hSp_ne, hSmn_ne, hSum_ne]
      ring
    rw [hrew, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_mul, norm_mul]
    have hnum_eq : wmn ^ 2 - wp ^ 2 = -4 * (cR : ℂ) * ((ω : ℂ) - Complex.I * ξ) := by
      have h1 : wmn - wp = -2 * ((ω : ℂ) - Complex.I * ξ) := by
        dsimp [wmn, wm, wp]; push_cast; ring
      have h2 : wmn + wp = 2 * (cR : ℂ) := by
        dsimp [wmn, wm, wp, cR]; push_cast; ring
      linear_combination (wmn + wp) * h1 - 2 * ((ω : ℂ) - Complex.I * ξ) * h2
    have hnum_le : ‖wmn ^ 2 - wp ^ 2‖ ≤ 4 * cR * (|ω| + 1) := by
      rw [hnum_eq, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc_pos]
      have hwx : ‖(ω : ℂ) - Complex.I * ξ‖ ≤ |ω| + 1 := by
        calc ‖(ω : ℂ) - Complex.I * ξ‖
            ≤ ‖(ω : ℂ)‖ + ‖Complex.I * (ξ : ℂ)‖ := norm_sub_le _ _
          _ = |ω| + ξ := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ]
          _ ≤ |ω| + 1 := by linarith
      nlinarith
    have hden_ge : cR ^ 3 / 32 ≤ ‖S a wp‖ * ‖S a wmn‖ * ‖S a wp + S a wmn‖ := by
      have h1 : (cR / 4) * (cR / 4) ≤ ‖S a wp‖ * ‖S a wmn‖ :=
        mul_le_mul hSp_norm hSmn_norm (by positivity) (norm_nonneg _)
      have h2 := mul_le_mul h1 hSum_norm (by positivity) (by positivity)
      linarith
    calc ‖wmn ^ 2 - wp ^ 2‖ / (‖S a wp‖ * ‖S a wmn‖ * ‖S a wp + S a wmn‖)
        ≤ (4 * cR * (|ω| + 1)) / (cR ^ 3 / 32) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 128 * (|ω| + 1) / cR ^ 2 := by
          field_simp [hc_pos.ne']; ring
      _ ≤ (128 * (|ω| + 1) + 16 * a) / cR ^ 2 := by
          gcongr; linarith
      _ = (128 * (|ω| + 1) + 16 * a) / (4 * Real.pi ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          rw [hcR_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hn1]
  | succ k =>
    have hwp_off : OffBand a wp := Or.inl (by simp [wp]; linarith)
    have hwm_off : OffBand a wm := Or.inl (by simp [wm]; linarith)
    have hrhop_lt : ‖rho a wp‖ < 1 := norm_rho_lt_one ha hwp_off
    have hrhom_lt : ‖rho a wm‖ < 1 := norm_rho_lt_one ha hwm_off
    have hrhop_le : ‖rho a wp‖ ≤ 2 * a / cR := by
      have heq : rho a wp * (wp + S a wp) = a := by
        have h := rho_inv_mul_eq a ha wp
        have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        rw [mul_div_assoc', div_eq_one_iff_eq ha0] at h
        exact h
      have hsum_ge : cR / 2 ≤ ‖wp + S a wp‖ := by
        calc cR / 2 ≤ wp.re + (S a wp).re := by linarith
          _ = (wp + S a wp).re := by simp
          _ ≤ ‖wp + S a wp‖ := Complex.re_le_norm _
      have hnorm : ‖rho a wp‖ * ‖wp + S a wp‖ = a := by
        have := congrArg norm heq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
        exact this
      have hpos : 0 < ‖wp + S a wp‖ := by linarith
      rw [le_div_iff₀ hc_pos]
      nlinarith [norm_nonneg (rho a wp)]
    have hrhom_le : ‖rho a wm‖ ≤ 2 * a / cR := by
      have heq : rho a wm * (wm + S a wm) = a := by
        have h := rho_inv_mul_eq a ha wm
        have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        rw [mul_div_assoc', div_eq_one_iff_eq ha0] at h
        exact h
      have hsum_eq : wm + S a wm = -(wmn + S a wmn) := by
        rw [hSmn_eq]; dsimp [wmn]; ring
      have hsum_ge : cR / 2 ≤ ‖wm + S a wm‖ := by
        rw [hsum_eq, norm_neg]
        calc cR / 2 ≤ wmn.re + (S a wmn).re := by linarith
          _ = (wmn + S a wmn).re := by simp
          _ ≤ ‖wmn + S a wmn‖ := Complex.re_le_norm _
      have hnorm : ‖rho a wm‖ * ‖wm + S a wm‖ = a := by
        have := congrArg norm heq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
        exact this
      rw [le_div_iff₀ hc_pos]
      nlinarith [norm_nonneg (rho a wm)]
    have hp_pow : ‖rho a wp‖ ^ (k + 1) ≤ ‖rho a wp‖ := by
      rw [pow_succ']
      calc ‖rho a wp‖ * ‖rho a wp‖ ^ k ≤ ‖rho a wp‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hrhop_lt.le) (norm_nonneg _)
        _ = ‖rho a wp‖ := mul_one _
    have hm_pow : ‖rho a wm‖ ^ (k + 1) ≤ ‖rho a wm‖ := by
      rw [pow_succ']
      calc ‖rho a wm‖ * ‖rho a wm‖ ^ k ≤ ‖rho a wm‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hrhom_lt.le) (norm_nonneg _)
        _ = ‖rho a wm‖ := mul_one _
    have htp : ‖chanTerm a (k + 1) wp‖ ≤ 8 * a / cR ^ 2 := by
      unfold chanTerm
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_pow]
      calc ‖rho a wp‖ ^ (k + 1) / ‖S a wp‖
          ≤ (2 * a / cR) / (cR / 4) :=
            div_le_div₀ (by positivity) (hp_pow.trans hrhop_le) (by positivity) hSp_norm
        _ = 8 * a / cR ^ 2 := by field_simp [hc_pos.ne']; ring
    have htm : ‖chanTerm a (k + 1) wm‖ ≤ 8 * a / cR ^ 2 := by
      unfold chanTerm
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_pow, hSmn_eq, norm_neg]
      calc ‖rho a wm‖ ^ (k + 1) / ‖S a wmn‖
          ≤ (2 * a / cR) / (cR / 4) :=
            div_le_div₀ (by positivity) (hm_pow.trans hrhom_le) (by positivity) hSmn_norm
        _ = 8 * a / cR ^ 2 := by field_simp [hc_pos.ne']; ring
    unfold chanPair
    change ‖chanTerm a (k + 1) wp + chanTerm a (k + 1) wm‖ ≤ _
    calc ‖chanTerm a (k + 1) wp + chanTerm a (k + 1) wm‖
        ≤ ‖chanTerm a (k + 1) wp‖ + ‖chanTerm a (k + 1) wm‖ := norm_add_le _ _
      _ ≤ 8 * a / cR ^ 2 + 8 * a / cR ^ 2 := add_le_add htp htm
      _ = 16 * a / cR ^ 2 := by ring
      _ ≤ (128 * (|ω| + 1) + 16 * a) / cR ^ 2 := by
          gcongr; linarith [abs_nonneg ω]
      _ = (128 * (|ω| + 1) + 16 * a) / (4 * Real.pi ^ 2) * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          rw [hcR_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hn1]

/-- Boundary limit for the paired channel series as `ξ ↓ 0⁺` away from band edges. -/
theorem tendsto_G_boundary {a ω : ℝ} (ha : 0 < a) (j : ℕ)
    (hoff : ∀ m : ℤ, |ω + 2 * Real.pi * m| ≠ a) :
    Tendsto (fun ξ : ℝ => G a (j : ℤ) (Complex.exp (-ξ - Complex.I * ω))) (𝓝[>] 0)
      (𝓝 ((if j = 0 then (1 / 2 : ℂ) else 0) + chanNum a j ω +
        ∑' n : ℕ, (chanNum a j (ω + 2 * Real.pi * (n + 1 : ℕ)) +
                   chanNum a j (ω - 2 * Real.pi * (n + 1 : ℕ))))) := by
  obtain ⟨N₀, C, hC, hbd⟩ := norm_chanPair_uniform_bound (a := a) (ω := ω) ha j
  have hterm_lim : ∀ n : ℕ, Tendsto (fun ξ : ℝ => chanPair a j ω ξ n) (𝓝[>] 0)
      (𝓝 (chanNum a j (ω + 2 * Real.pi * (n + 1 : ℕ)) +
          chanNum a j (ω - 2 * Real.pi * (n + 1 : ℕ)))) := by
    intro n
    have hp : |ω + 2 * Real.pi * (n + 1 : ℕ)| ≠ a := by
      have := hoff (n + 1 : ℕ)
      simpa using this
    have hm : |ω - 2 * Real.pi * (n + 1 : ℕ)| ≠ a := by
      have := hoff (-(n + 1 : ℕ))
      convert this using 2
      push_cast; ring
    exact (tendsto_chanTerm_boundary ha hp j).add (tendsto_chanTerm_boundary ha hm j)
  have htail_bound : Summable (fun n : ℕ => C * ((n + N₀ + 1 : ℝ) ^ 2)⁻¹) := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) (N₀ + 1)).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine (hs.mul_left C).congr (fun n => ?_)
    push_cast; ring_nf
  have htail_lim : Tendsto (fun ξ : ℝ => ∑' n : ℕ, chanPair a j ω ξ (n + N₀)) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, (chanNum a j (ω + 2 * Real.pi * ((n + N₀) + 1 : ℕ)) +
                      chanNum a j (ω - 2 * Real.pi * ((n + N₀) + 1 : ℕ))))) := by
    refine tendsto_tsum_of_dominated_convergence htail_bound (fun n => hterm_lim (n + N₀)) ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ξ hξ n
    have h1 := hbd (n + N₀) (by omega) ξ hξ.1 hξ.2.le
    convert h1 using 2
    push_cast; ring
  have htail_summable_lim : Summable (fun n : ℕ =>
      chanNum a j (ω + 2 * Real.pi * ((n + N₀) + 1 : ℕ)) +
      chanNum a j (ω - 2 * Real.pi * ((n + N₀) + 1 : ℕ))) := by
    refine Summable.of_norm_bounded htail_bound (fun n => ?_)
    have hlim_norm := (hterm_lim (n + N₀)).norm
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ξ hξ
    have h1 := hbd (n + N₀) (by omega) ξ hξ.1 hξ.2.le
    convert h1 using 2
    push_cast; ring
  have hfull_summable_lim : Summable (fun n : ℕ =>
      chanNum a j (ω + 2 * Real.pi * (n + 1 : ℕ)) +
      chanNum a j (ω - 2 * Real.pi * (n + 1 : ℕ))) :=
    (summable_nat_add_iff N₀).mp htail_summable_lim
  have hhead_lim : Tendsto (fun ξ : ℝ => ∑ n ∈ Finset.range N₀, chanPair a j ω ξ n) (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.range N₀,
        (chanNum a j (ω + 2 * Real.pi * (n + 1 : ℕ)) +
         chanNum a j (ω - 2 * Real.pi * (n + 1 : ℕ))))) :=
    tendsto_finset_sum_complex _ (fun n _ => hterm_lim n)
  have h0_off : |ω| ≠ a := by simpa using hoff 0
  have h0_lim : Tendsto (fun ξ : ℝ => chanTerm a j (ω - Complex.I * ξ)) (𝓝[>] 0)
      (𝓝 (chanNum a j ω)) := tendsto_chanTerm_boundary ha h0_off j
  have hsum_lim : Tendsto (fun ξ : ℝ =>
      (if j = 0 then (1 / 2 : ℂ) else 0) + chanTerm a j (ω - Complex.I * ξ) +
      (∑ n ∈ Finset.range N₀, chanPair a j ω ξ n +
        ∑' n : ℕ, chanPair a j ω ξ (n + N₀))) (𝓝[>] 0)
      (𝓝 ((if j = 0 then (1 / 2 : ℂ) else 0) + chanNum a j ω +
        (∑ n ∈ Finset.range N₀,
          (chanNum a j (ω + 2 * Real.pi * (n + 1 : ℕ)) +
           chanNum a j (ω - 2 * Real.pi * (n + 1 : ℕ))) +
         ∑' n : ℕ,
          (chanNum a j (ω + 2 * Real.pi * ((n + N₀) + 1 : ℕ)) +
           chanNum a j (ω - 2 * Real.pi * ((n + N₀) + 1 : ℕ)))))) :=
    ((tendsto_const_nhds.add h0_lim).add (hhead_lim.add htail_lim))
  rw [Summable.sum_add_tsum_nat_add N₀ hfull_summable_lim] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  rw [G_eq_channel_tsum ha hξ ω j]
  have hs_xi : Summable (fun n : ℕ => chanPair a j ω ξ n) := (hasSum_G_channels ha hξ ω j).summable
  rw [hs_xi.sum_add_tsum_nat_add N₀]

/-- Boundary limit `G_0(e^{-ξ - i ω}) → D_a(ω)` as `ξ ↓ 0⁺` away from band edges (Eq. (7)). -/
theorem tendsto_G_zero_boundary {a ω : ℝ} (ha : 0 < a)
    (hoff : ∀ m : ℤ, |ω + 2 * Real.pi * m| ≠ a) :
    Tendsto (fun ξ : ℝ => G a 0 (Complex.exp (-ξ - Complex.I * ω))) (𝓝[>] 0) (𝓝 (D_a a ω)) := by
  have h := tendsto_G_boundary ha 0 hoff
  simpa [D_a, chanNum] using h

/-- Boundary limit `G_L(e^{-ξ - i ω}) → N_L(ω)` as `ξ ↓ 0⁺` for `L ≥ 1` away from band edges (Eq. (8)). -/
theorem tendsto_G_L_boundary {a ω : ℝ} (ha : 0 < a) {L : ℕ} (hL : 1 ≤ L)
    (hoff : ∀ m : ℤ, |ω + 2 * Real.pi * m| ≠ a) :
    Tendsto (fun ξ : ℝ => G a (L : ℤ) (Complex.exp (-ξ - Complex.I * ω))) (𝓝[>] 0) (𝓝 (N_L a L ω)) := by
  have h := tendsto_G_boundary ha L hoff
  have hne : L ≠ 0 := by omega
  simpa [N_L, hne] using h

/-!
## Part 5: Finite index-shift invariance of symmetric channel sums (Paper p. 3)
-/

/-- Finite index shift leaves the symmetric paired sum unchanged whenever `f(±m) → 0`. -/
theorem symm_pair_shift (f : ℤ → ℂ) (p : ℕ)
    (hneg : Tendsto (fun m : ℕ => f (-(m : ℤ))) atTop (𝓝 0))
    (hs : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))))
    (hsp : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)))) :
    f 0 + ∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) =
      (∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m) +
        ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ))) := by
  have hS : Tendsto (fun M : ℕ => f 0 + ∑ n ∈ Finset.range M,
      (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)))) atTop
      (𝓝 (f 0 + ∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))))) :=
    tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
  have hT : Tendsto (fun M : ℕ => (∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m) +
      ∑ k ∈ Finset.range M, (f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)))) atTop
      (𝓝 ((∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m) +
        ∑' k : ℕ, (f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ))))) :=
    tendsto_const_nhds.add hsp.hasSum.tendsto_sum_nat
  have hS_eq : ∀ M : ℕ, f 0 + ∑ n ∈ Finset.range M,
      (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
  have hT_eq : ∀ M : ℕ, (∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m) +
      ∑ k ∈ Finset.range M, (f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ))) =
      ∑ m ∈ Finset.Icc (-(p : ℤ) - (M : ℤ)) (M : ℤ), f m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have h1 : Finset.Icc (-(p : ℤ) - ((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert ((M + 1 : ℕ) : ℤ)
            (insert (-(p : ℤ) - ((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(p : ℤ) - (M : ℤ)) (M : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
  have hdiff_eq : ∀ M : ℕ,
      (∑ m ∈ Finset.Icc (-(p : ℤ) - (M : ℤ)) (M : ℤ), f m) -
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m) =
      ∑ r ∈ Finset.range p, f (-((M + r + 1 : ℕ) : ℤ)) := by
    intro M
    have hsplit : Finset.Icc (-(p : ℤ) - (M : ℤ)) (M : ℤ) =
        Finset.Icc (-(p : ℤ) - (M : ℤ)) (-(M : ℤ) - 1) ∪ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(p : ℤ) - (M : ℤ)) (-(M : ℤ) - 1))
        (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_right]
    refine Finset.sum_nbij (fun m : ℤ => (-m - M - 1).toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at h
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨-((M + r + 1 : ℕ) : ℤ), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
      · dsimp only; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      congr 1
      omega
  have hdiff_lim : Tendsto (fun M : ℕ => ∑ r ∈ Finset.range p, f (-((M + r + 1 : ℕ) : ℤ)))
      atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∑ _r ∈ Finset.range p, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finset_sum_complex _ (fun r _ => ?_)
    exact hneg.comp (tendsto_add_atTop_nat (r + 1))
  have hT_sub_S := hT.sub hS
  have hcongr : (fun M : ℕ =>
      ((∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m) +
        ∑ k ∈ Finset.range M, (f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)))) -
      (f 0 + ∑ n ∈ Finset.range M, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))))) =
      (fun M : ℕ => ∑ r ∈ Finset.range p, f (-((M + r + 1 : ℕ) : ℤ))) := by
    ext M
    rw [hT_eq M, hS_eq M, hdiff_eq M]
  rw [hcongr] at hT_sub_S
  have hzero := tendsto_nhds_unique hT_sub_S hdiff_lim
  exact (sub_eq_zero.mp hzero).symm

end BoundaryValues

end QD.Model
