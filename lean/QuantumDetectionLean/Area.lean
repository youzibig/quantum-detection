module
public import QuantumDetectionLean.Lemma3
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology ComplexConjugate ContDiff Real NNReal
namespace QD
set_option maxHeartbeats 1000000

/-!
# Moment / Area Identity (Eq. (9)) and Critical Coefficient Decay `O(n^{-3/2})` (p. 4)

This module formalizes page 4 of *Two time scales in quantum first detection on the infinite chain*:
1. The Fourier convention `c_n(F) = (2π)⁻¹ ∫_{-π}^{π} F(t) e^{i n t} dt` (matching the `e^{-i n t}`
   expansion on pp. 3–4) and its bridge to `AddCircle.fourierCoeffOn`.
2. Integration by parts for absolutely continuous functions (characterized by FTC) and a piecewise
   differentiability criterion (`ftc_of_piecewise_deriv`) allowing finitely many singular points.
3. Poisson kernel smoothing `P_ρ * F` and uniform convergence on `ℝ` for `2π`-periodic continuous
   functions as `ρ ↑ 1`.
4. The area / first-moment identity (Eq. (9)): for `2π`-periodic absolutely continuous `F` with
   vanishing negative modes,
   `HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖c_{n+1}(F)‖^2) (∫ t in (-π)..π, conj (F t) * (I * deriv F t) / (2 * π)).re`
   and the `L^∞ · L^1` bound `‖F‖_𝒟^2 ≤ ‖F‖_∞ ‖F'‖_1`, together with the `O(ε)` energy bridge
   from `QD.lemma3` (Eq. (16)).
5. Critical Fourier coefficient decay `|(F₀)_n| = O(n^{-3/2})` via one integration by parts,
   direct `O(n^{-1/2})` estimation within `1/n` of each folded edge, and a second integration by
   parts outside (including boundary terms).
-/

/-! ### Section 1: Fourier convention and bridge to `AddCircle.fourierCoeffOn` -/

/-- The `n`-th Fourier coefficient in the paper's `e^{-i n t}` convention:
`c_n(F) = (1 / (2π)) ∫_{-π}^{π} F(t) e^{i n t} dt`. -/
def fourierCoeffNeg (F : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, F t * exp (I * n * t)

lemma neg_pi_lt_pi : (-π : ℝ) < π := by linarith [Real.pi_pos]

lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

lemma two_pi_ne_zero : (2 * π : ℂ) ≠ 0 := by
  exact_mod_cast two_pi_pos.ne'

lemma fourierCoeffNeg_eq_fourierCoeffOn (F : ℝ → ℂ) (n : ℤ) :
    fourierCoeffNeg F n = AddCircle.fourierCoeffOn neg_pi_lt_pi F (-n) := by
  rw [fourierCoeffNeg, AddCircle.fourierCoeffOn_eq_integral]
  have hlen : (π : ℝ) - (-π) = 2 * π := by ring
  simp only [neg_neg, hlen, smul_eq_mul, Complex.real_smul, one_div, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [AddCircle.fourier_coe_apply, mul_comm]
  congr 2
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp [hpi]
  ring

lemma norm_exp_I_int_real (n : ℤ) (t : ℝ) : ‖exp (I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  have h : I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_neg_I_int_real (n : ℤ) (t : ℝ) : ‖exp (-I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  have h : -I * (n : ℂ) * (t : ℂ) = (((-(n : ℝ)) * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_I_nat_real (n : ℕ) (t : ℝ) : ‖exp (I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  simpa using norm_exp_I_int_real (n : ℤ) t

lemma norm_exp_neg_I_nat_real (n : ℕ) (t : ℝ) : ‖exp (-I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  simpa using norm_exp_neg_I_int_real (n : ℤ) t

lemma norm_fourierCoeffNeg_le {F : ℝ → ℂ} {M : ℝ}
    (hsup : ∀ t ∈ Icc (-π) π, ‖F t‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffNeg F n‖ ≤ M := by
  rw [fourierCoeffNeg, norm_mul, norm_inv]
  have h2pi : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]
  rw [h2pi]
  have hbd : ‖∫ t in (-π)..π, F t * exp (I * (n : ℂ) * (t : ℂ))‖ ≤ M * |π - (-π)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le neg_pi_lt_pi.le] at ht
    rw [norm_mul, norm_exp_I_int_real, mul_one]
    exact hsup t ⟨ht.1.le, ht.2⟩
  have habs : |π - (-π)| = 2 * π := by
    rw [show (π : ℝ) - (-π) = 2 * π by ring, abs_of_pos two_pi_pos]
  rw [habs] at hbd
  calc (2 * π)⁻¹ * ‖∫ t in (-π)..π, F t * exp (I * (n : ℂ) * (t : ℂ))‖
      ≤ (2 * π)⁻¹ * (M * (2 * π)) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = M := by field_simp [two_pi_pos.ne']

/-! ### Section 2: Integration by parts from FTC and piecewise differentiability -/

/-- General integration by parts on `[a, b]` for an absolutely continuous function `F`
(characterized by FTC `F x - F a = ∫ s in a..x, F' s`) against a `C¹` function `g`. -/
theorem integral_mul_deriv_of_ftc {a b : ℝ} (hab : a ≤ b) {F F' g g' : ℝ → ℂ}
    (hF' : IntervalIntegrable F' volume a b)
    (hftc : ∀ x ∈ Icc a b, F x - F a = ∫ s in a..x, F' s)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (Icc a b)) :
    (∫ t in a..b, F t * g' t) = F b * g b - F a * g a - ∫ s in a..b, F' s * g s := by
  have hg_cont : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hF'_on : IntegrableOn F' (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hF'
    have hint_cont : ContinuousOn (fun x => ∫ s in a..x, F' s) (Icc a b) := by
      have hc := intervalIntegral.continuousOn_primitive_interval hF'_on
      simpa [uIcc_of_le hab] using hc
    have hcongr : EqOn F (fun x => (∫ s in a..x, F' s) + F a) (Icc a b) := fun x hx => by
      have := hftc x hx
      linear_combination this
    exact (hint_cont.add continuousOn_const).congr hcongr
  have hFg'_int : IntervalIntegrable (fun t => F t * g' t) volume a b :=
    (hF_cont.mul hg').intervalIntegrable_of_Icc hab
  have hg'_int : IntervalIntegrable g' volume a b := hg'.intervalIntegrable_of_Icc hab
  have hF'g_int : IntervalIntegrable (fun s => F' s * g s) volume a b :=
    hF'.mul_continuousOn (by simpa [uIcc_of_le hab] using hg_cont)
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let K : ℝ → ℝ → ℂ := fun t s => if s ≤ t ∧ t ∈ Ioc a b then F' s * g' t else 0
  have hF'_μ : Integrable F' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF'
  have hg'_μ : AEStronglyMeasurable g' μ :=
    (hg'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ∈ Ioc a b} :=
      (isClosed_le continuous_snd continuous_fst).measurableSet.inter
        (measurableSet_Ioc.preimage measurable_fst)
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => F' p.2 * g' p.1) (μ.prod μ) :=
      (hF'_μ.aestronglyMeasurable.comp_snd).mul (hg'_μ.comp_fst)
    exact hprod.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_const
  have hdom_int : Integrable (fun p : ℝ × ℝ => M * ‖F' p.2‖) (μ.prod μ) :=
    (integrable_const M).mul_prod hF'_μ.norm
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine hdom_int.mono' hK_meas (ae_of_all _ fun p => ?_)
    dsimp [Function.uncurry, K]
    split_ifs with h
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM p.1 (Ioc_subset_Icc_self h.2)) (norm_nonneg _)
    · rw [norm_zero]
      positivity
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ t, (∫ s, K t s ∂μ) ∂μ) = ∫ t in a..b, (F t - F a) * g' t := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hind : (fun s => K t s) = (Iic t).indicator (fun s => F' s * g' t) := by
      ext s; simp only [K, Set.indicator, mem_Iic, ht, and_true]
    have hset : Ioc a b ∩ Iic t = Ioc a t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
    rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, hset, ← intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_mul_const, ← hftc t (Ioc_subset_Icc_self ht)]
  have hrhs : (∫ s, (∫ t, K t s ∂μ) ∂μ) = ∫ s in a..b, F' s * (g b - g s) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hind : (fun t => K t s) = (Ici s ∩ Ioc a b).indicator (fun t => F' s * g' t) := by
      ext t; simp [K, Set.indicator]
    have hset : Ioc a b ∩ (Ici s ∩ Ioc a b) = Icc s b := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3, _⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hs.1.trans_le h1, h2⟩, h1, hs.1.trans_le h1, h2⟩⟩
    have hftc_g : (∫ t in s..b, g' t) = g b - g s := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
      · intro x hx
        rw [uIcc_of_le hs.2] at hx
        exact hg x ⟨hs.1.le.trans hx.1, hx.2⟩
      · exact hg'_int.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hab]; exact Icc_subset_Icc_left hs.1.le)
    rw [hind, integral_indicator (measurableSet_Ici.inter measurableSet_Ioc),
      Measure.restrict_restrict (measurableSet_Ici.inter measurableSet_Ioc),
      inter_comm, hset, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_const_mul, hftc_g]
  have heq : (∫ t in a..b, (F t - F a) * g' t) = ∫ s in a..b, F' s * (g b - g s) := by
    rw [← hlhs, ← hrhs, hswap]
  have h1 : (∫ t in a..b, (F t - F a) * g' t) =
      (∫ t in a..b, F t * g' t) - F a * (g b - g a) := by
    have hsub : (fun t => (F t - F a) * g' t) = fun t => F t * g' t - F a * g' t := by
      ext t; ring
    rw [hsub, intervalIntegral.integral_sub hFg'_int (hg'_int.const_mul (F a)),
      intervalIntegral.integral_const_mul]
    congr 2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hg x (by rwa [uIcc_of_le hab] at hx)) hg'_int
  have h2 : (∫ s in a..b, F' s * (g b - g s)) =
      (F b - F a) * g b - ∫ s in a..b, F' s * g s := by
    have hsub : (fun s => F' s * (g b - g s)) = fun s => F' s * g b - F' s * g s := by
      ext s; ring
    rw [hsub, intervalIntegral.integral_sub (hF'.mul_const (g b)) hF'g_int,
      intervalIntegral.integral_mul_const, ← hftc b ⟨hab, le_rfl⟩]
  rw [h1, h2] at heq
  linear_combination heq

/-- Piecewise differentiability (allowing finitely many singular points `S`) together with
continuity and integrability of `deriv F` implies the fundamental theorem of calculus. -/
theorem ftc_of_piecewise_deriv {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℂ} (S : Finset ℝ)
    (hcont : ContinuousOn F (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, x ∉ S → DifferentiableAt ℝ F x)
    (hint : IntervalIntegrable (deriv F) volume a b) :
    (∫ t in a..b, deriv F t) = F b - F a := by
  suffices ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card ≤ n →
      ContinuousOn F (Icc a b) →
      (∀ x ∈ Ioo a b, x ∉ S → DifferentiableAt ℝ F x) →
      IntervalIntegrable (deriv F) volume a b →
      (∫ t in a..b, deriv F t) = F b - F a from
    this (S.filter (fun x => a < x ∧ x < b)).card a b hab le_rfl hcont hdiff hint
  intro n
  induction n with
  | zero =>
    intro a b hab hcard hcont hdiff hint
    have hemp : S.filter (fun x => a < x ∧ x < b) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
    intro x hx
    have hxS : x ∉ S := by
      intro hmem
      have : x ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hmem, hx.1, hx.2⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    exact (hdiff x hx hxS).hasDerivAt
  | succ k ih =>
    intro a b hab hcard hcont hdiff hint
    by_cases hne : (S.filter (fun x => a < x ∧ x < b)).Nonempty
    · let m := (S.filter (fun x => a < x ∧ x < b)).min' hne
      have hm_mem : m ∈ S.filter (fun x => a < x ∧ x < b) := Finset.min'_mem _ hne
      have hm_lt : a < m ∧ m < b := (Finset.mem_filter.mp hm_mem).2
      have hleft_int : IntervalIntegrable (deriv F) volume a m :=
        hint.mono_set (by rw [uIcc_of_le hm_lt.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hm_lt.2.le)
      have hright_int : IntervalIntegrable (deriv F) volume m b :=
        hint.mono_set (by rw [uIcc_of_le hm_lt.2.le, uIcc_of_le hab]; exact Icc_subset_Icc_left hm_lt.1.le)
      have hleft : (∫ t in a..m, deriv F t) = F m - F a := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm_lt.1.le
          (hcont.mono (Icc_subset_Icc_right hm_lt.2.le)) ?_ hleft_int
        intro x hx
        have hxS : x ∉ S := by
          intro hmem
          have hx_in : x ∈ S.filter (fun y => a < y ∧ y < b) :=
            Finset.mem_filter.mpr ⟨hmem, hx.1, hx.2.trans hm_lt.2⟩
          exact not_le_of_gt hx.2 (Finset.min'_le _ x hx_in)
        exact (hdiff x ⟨hx.1, hx.2.trans hm_lt.2⟩ hxS).hasDerivAt
      have hsub : S.filter (fun x => m < x ∧ x < b) ⊂ S.filter (fun x => a < x ∧ x < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · obtain ⟨hxS, hmx, hxb⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxS, hm_lt.1.trans hmx, hxb⟩
        · have : m ∈ S.filter (fun x => m < x ∧ x < b) := heq ▸ hm_mem
          exact lt_irrefl m (Finset.mem_filter.mp this).2.1
      have hcard' : (S.filter (fun x => m < x ∧ x < b)).card ≤ k :=
        Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub).trans_le hcard)
      have hright : (∫ t in m..b, deriv F t) = F b - F m :=
        ih m b hm_lt.2.le hcard' (hcont.mono (Icc_subset_Icc_left hm_lt.1.le))
          (fun x hx => hdiff x ⟨hm_lt.1.trans hx.1, hx.2⟩) hright_int
      rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int, hleft, hright]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
      intro x hx
      have hxS : x ∉ S := by
        intro hmem
        have : x ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hmem, hx.1, hx.2⟩
        rw [hne] at this
        exact Finset.notMem_empty _ this
      exact (hdiff x hx hxS).hasDerivAt

lemma ftc_prefix_of_piecewise_deriv {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℂ} (S : Finset ℝ)
    (hcont : ContinuousOn F (Icc a b))
    (hdiff : ∀ x ∈ Ioo a b, x ∉ S → DifferentiableAt ℝ F x)
    (hint : IntervalIntegrable (deriv F) volume a b) :
    ∀ x ∈ Icc a b, F x - F a = ∫ t in a..x, deriv F t := by
  intro x hx
  have hint_x : IntervalIntegrable (deriv F) volume a x :=
    hint.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
  exact (ftc_of_piecewise_deriv hx.1 S (hcont.mono (Icc_subset_Icc_right hx.2))
    (fun y hy => hdiff y ⟨hy.1, hy.2.trans_le hx.2⟩) hint_x).symm

/-- For a periodic absolutely continuous function `F` (with `F (-π) = F π`),
`c_n(i F') = n · c_n(F)` for all `n : ℤ`. -/
theorem fourierCoeffNeg_I_deriv {F F' : ℝ → ℂ}
    (hper : F (-π) = F π)
    (hF' : IntervalIntegrable F' volume (-π) π)
    (hftc : ∀ x ∈ Icc (-π) π, F x - F (-π) = ∫ s in (-π)..x, F' s) (n : ℤ) :
    fourierCoeffNeg (fun t => I * F' t) n = (n : ℂ) * fourierCoeffNeg F n := by
  have hg : ∀ x ∈ Icc (-π) π,
      HasDerivAt (fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ)))
        ((I * (n : ℂ)) * exp (I * (n : ℂ) * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (I * (n : ℂ)) * (t : ℂ)) (I * (n : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * (n : ℂ))
    simpa [mul_comm] using h1.cexp
  have hg' : ContinuousOn (fun t : ℝ => (I * (n : ℂ)) * exp (I * (n : ℂ) * (t : ℂ))) (Icc (-π) π) := by
    fun_prop
  have hibp := integral_mul_deriv_of_ftc neg_pi_lt_pi.le hF' hftc hg hg'
  have hexp_eq : exp (I * (n : ℂ) * (π : ℂ)) = exp (I * (n : ℂ) * ((-π : ℝ) : ℂ)) := by
    have hdiff : I * (n : ℂ) * (π : ℂ) = I * (n : ℂ) * ((-π : ℝ) : ℂ) + (n : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hbdry : F π * exp (I * (n : ℂ) * (π : ℂ)) - F (-π) * exp (I * (n : ℂ) * ((-π : ℝ) : ℂ)) = 0 := by
    rw [hper, hexp_eq, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hlhs : (∫ t in (-π)..π, F t * ((I * (n : ℂ)) * exp (I * (n : ℂ) * (t : ℂ)))) =
      (I * (n : ℂ)) * ∫ t in (-π)..π, F t * exp (I * (n : ℂ) * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hlhs] at hibp
  have hrhs : (∫ t in (-π)..π, (I * F' t) * exp (I * (n : ℂ) * (t : ℂ))) =
      I * ∫ t in (-π)..π, F' t * exp (I * (n : ℂ) * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  unfold fourierCoeffNeg
  rw [hrhs]
  have hrel : I * ∫ t in (-π)..π, F' t * exp (I * (n : ℂ) * (t : ℂ)) =
      (n : ℂ) * ∫ t in (-π)..π, F t * exp (I * (n : ℂ) * (t : ℂ)) := by
    have hmul := congrArg (fun z : ℂ => -I * z) hibp
    linear_combination -hmul - ((n : ℂ) * ∫ t in (-π)..π, F t * exp (I * (n : ℂ) * (t : ℂ))) * I_sq
  rw [hrel]
  ring

/-! ### Section 3: Poisson kernel smoothing and uniform convergence -/

/-- The Poisson kernel `P_r(θ) = (1 - r²) / (1 - 2 r cos θ + r²)`. -/
def poissonKernel (r θ : ℝ) : ℝ :=
  (1 - r^2) / (1 - 2 * r * Real.cos θ + r^2)

lemma poissonKernel_denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r^2 := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h1 : 0 < (1 - r)^2 := sq_pos_of_pos (by linarith)
  have h2 : 0 ≤ 2 * r * (1 - Real.cos θ) := by nlinarith
  nlinarith

lemma poissonKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < poissonKernel r θ :=
  div_pos (by nlinarith) (poissonKernel_denom_pos hr0 hr1 θ)

lemma poissonKernel_continuous {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonKernel r) := by
  unfold poissonKernel
  exact continuous_const.div (by fun_prop) (fun θ => (poissonKernel_denom_pos hr0 hr1 θ).ne')

lemma poissonKernel_periodic (r : ℝ) : Function.Periodic (poissonKernel r) (2 * π) := by
  intro θ
  simp [poissonKernel, Real.cos_add_two_pi]

/-- Series expansion of the Poisson kernel in paired `ℕ`-indexed form:
`∑_{n=0}^∞ (r^n e^{-i n θ} + r^{n+1} e^{i (n+1) θ}) = P_r(θ)`. -/
lemma poissonKernel_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun n : ℕ =>
      (r : ℂ) ^ n * exp (-I * (n : ℂ) * (θ : ℂ)) +
      (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)))
      (poissonKernel r θ : ℂ) := by
  let z : ℂ := (r : ℂ) * exp (-I * (θ : ℂ))
  have hz_norm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hzc_norm : ‖conj z‖ < 1 := by simpa using hz_norm
  have hsum1 : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hz_norm
  have hsum2 : HasSum (fun n : ℕ => (conj z) ^ (n + 1)) (conj z * (1 - conj z)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hzc_norm).mul_left (conj z)
  have hterm : ∀ n : ℕ,
      z ^ n + (conj z) ^ (n + 1) =
        (r : ℂ) ^ n * exp (-I * (n : ℂ) * (θ : ℂ)) +
        (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
    intro n
    have hcz : conj z = (r : ℂ) * exp (I * (θ : ℂ)) := by
      dsimp [z]
      rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
    rw [hcz]
    dsimp [z]
    rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 2 <;> (congr 1; ring)
  have h1z : 1 - z ≠ 0 := by
    intro h
    have hzeq : z = 1 := sub_eq_zero.mp h |>.symm
    rw [hzeq, norm_one] at hz_norm
    exact lt_irrefl _ hz_norm
  have h1cz : 1 - conj z ≠ 0 := by
    intro h
    have hzeq : conj z = 1 := sub_eq_zero.mp h |>.symm
    rw [hzeq, norm_one] at hzc_norm
    exact lt_irrefl _ hzc_norm
  have hval : (1 - z)⁻¹ + conj z * (1 - conj z)⁻¹ = (poissonKernel r θ : ℂ) := by
    have hzz : z * conj z = ((r ^ 2 : ℝ) : ℂ) := by
      have hcz : conj z = (r : ℂ) * exp (I * (θ : ℂ)) := by
        dsimp [z]
        rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
      rw [hcz]
      dsimp [z]
      have hexp : exp (-I * (θ : ℂ)) * exp (I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (r : ℂ) * exp (-I * (θ : ℂ)) * ((r : ℂ) * exp (I * (θ : ℂ)))
          = (r : ℂ) ^ 2 * (exp (-I * (θ : ℂ)) * exp (I * (θ : ℂ))) := by ring
        _ = (r : ℂ) ^ 2 := by rw [hexp, mul_one]
        _ = ((r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hadd : z + conj z = (2 * r * Real.cos θ : ℝ) := by
      have hcz : conj z = (r : ℂ) * exp (I * (θ : ℂ)) := by
        dsimp [z]
        rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, conj_I, conj_ofReal, neg_neg]
      rw [hcz]
      dsimp [z]
      have hcos : exp (-I * (θ : ℂ)) + exp (I * (θ : ℂ)) = 2 * Complex.cos (θ : ℂ) := by
        rw [Complex.cos]
        have h1 : (θ : ℂ) * I = I * (θ : ℂ) := by ring
        have h2 : (-(θ : ℂ)) * I = -I * (θ : ℂ) := by ring
        rw [h1, h2]
        ring
      calc (r : ℂ) * exp (-I * (θ : ℂ)) + (r : ℂ) * exp (I * (θ : ℂ))
          = (r : ℂ) * (exp (-I * (θ : ℂ)) + exp (I * (θ : ℂ))) := by ring
        _ = (r : ℂ) * (2 * Complex.cos (θ : ℂ)) := by rw [hcos]
        _ = ((2 * r * Real.cos θ : ℝ) : ℂ) := by rw [← Complex.ofReal_cos]; push_cast; ring
    have hden : (1 - z) * (1 - conj z) = ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by
      have h1 : (1 - z) * (1 - conj z) = 1 - (z + conj z) + z * conj z := by ring
      rw [h1, hadd, hzz]
      push_cast; ring
    have hnum : 1 - z * conj z = ((1 - r ^ 2 : ℝ) : ℂ) := by
      rw [hzz]; push_cast; rfl
    have hden_ne : (1 - z) * (1 - conj z) ≠ 0 := mul_ne_zero h1z h1cz
    unfold poissonKernel
    rw [Complex.ofReal_div, ← hden, ← hnum]
    field_simp [h1z, h1cz]
    ring
  simpa only [hterm, hval] using hsum1.add hsum2

lemma integral_exp_I_int_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in (-π)..π, exp (I * (k : ℂ) * (θ : ℂ))) = 0 := by
  have hd : ∀ θ ∈ uIcc (-π) π,
      HasDerivAt (fun x : ℝ => (I * (k : ℂ))⁻¹ * exp (I * (k : ℂ) * (x : ℂ)))
        (exp (I * (k : ℂ) * (θ : ℂ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => (I * (k : ℂ)) * (x : ℂ)) (I * (k : ℂ)) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (k : ℂ))
    have hne : I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    convert (h1.cexp.const_mul (I * (k : ℂ))⁻¹) using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun θ : ℝ => exp (I * (k : ℂ) * (θ : ℂ))) volume (-π) π :=
    (by fun_prop : Continuous fun θ : ℝ => exp (I * (k : ℂ) * (θ : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hexp_eq : exp (I * (k : ℂ) * (π : ℂ)) = exp (I * (k : ℂ) * ((-π : ℝ) : ℂ)) := by
    have hdiff : I * (k : ℂ) * (π : ℂ) = I * (k : ℂ) * ((-π : ℝ) : ℂ) + (k : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq, sub_self]

lemma poissonKernel_integral_eq_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, poissonKernel r θ = 1 := by
  suffices h : (∫ θ in (-π)..π, (poissonKernel r θ : ℂ)) = (2 * π : ℂ) by
    have hre := congrArg Complex.re h
    have hcast : (∫ θ in (-π)..π, (poissonKernel r θ : ℂ)) =
        ((∫ θ in (-π)..π, poissonKernel r θ : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hcast] at hre
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hre
    rw [hre]
    field_simp [two_pi_pos.ne']
  let g : ℕ → ℝ → ℂ := fun n θ =>
    (r : ℂ) ^ n * exp (-I * (n : ℂ) * (θ : ℂ)) +
    (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))
  have hsum : ∀ θ : ℝ, (poissonKernel r θ : ℂ) = ∑' n : ℕ, g n θ := fun θ =>
    (poissonKernel_hasSum hr0 hr1 θ).tsum_eq.symm
  rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le]
  simp_rw [hsum]
  have hint_g : ∀ n : ℕ, Integrable (g n) (volume.restrict (Ioc (-π) π)) := fun n =>
    (by fun_prop : Continuous (g n)).integrableOn_Ioc
  have hnorm_sum : Summable (fun n : ℕ => ∫ θ in Ioc (-π) π, ‖g n θ‖) := by
    have hdom : ∀ n : ℕ, ∫ θ in Ioc (-π) π, ‖g n θ‖ ≤ (2 * π) * (r ^ n + r ^ (n + 1)) := by
      intro n
      have hle : ∀ θ : ℝ, ‖g n θ‖ ≤ r ^ n + r ^ (n + 1) := by
        intro θ
        dsimp [g]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_exp_neg_I_nat_real, norm_exp_I_nat_real, mul_one, mul_one]
      have h2 : (∫ θ in Ioc (-π) π, ‖g n θ‖) ≤ ∫ _θ in Ioc (-π) π, (r ^ n + r ^ (n + 1)) := by
        refine setIntegral_mono_on (hint_g n).norm (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun θ _ => hle θ
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        show (π : ℝ) - (-π) = 2 * π by ring, ENNReal.toReal_ofReal two_pi_pos.le,
        smul_eq_mul] at h2
      exact h2
    have hs1 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hs2 : Summable (fun n : ℕ => r ^ (n + 1)) := by
      simpa [pow_succ'] using hs1.mul_left r
    exact ((hs1.add hs2).mul_left (2 * π)).of_nonneg_of_le
      (fun n => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _) hdom
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_g hnorm_sum]
  have hterm_int : ∀ n : ℕ, (∫ θ in Ioc (-π) π, g n θ) = if n = 0 then (2 * π : ℂ) else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    dsimp [g]
    have hc1 : IntervalIntegrable (fun θ : ℝ => (r : ℂ) ^ n * exp (-I * (n : ℂ) * (θ : ℂ)))
        volume (-π) π := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ => (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)))
        volume (-π) π := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h2 : (∫ θ in (-π)..π, exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))) = 0 := by
      simpa using integral_exp_I_int_eq_zero (k := ((n + 1 : ℕ) : ℤ)) (by positivity)
    rw [h2, mul_zero, add_zero]
    cases n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, one_mul, ↓reduceIte,
        show (π : ℝ) - (-π) = 2 * π by ring]
      push_cast; ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h1 : (∫ θ in (-π)..π, exp (-I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) = 0 := by
        have heq : (fun θ : ℝ => exp (-I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) =
            fun θ : ℝ => exp (I * (((-(k + 1 : ℤ) : ℤ) : ℂ)) * (θ : ℂ)) := by
          ext θ; congr 1; push_cast; ring
        rw [heq]
        exact integral_exp_I_int_eq_zero (k := -(k + 1 : ℤ)) (by omega)
      rw [h1, mul_zero]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

/-- Poisson smoothing of `F` at radius `r ∈ [0, 1)`. -/
def poissonSmooth (F : ℝ → ℂ) (r t : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * F (t - θ)

/-- For a `2π`-periodic continuous function `F` with vanishing negative modes, its Poisson
smoothing equals the radial power series `∑_{n=0}^∞ r^n c_n(F) e^{-i n t}`. -/
theorem poissonSmooth_hasSum_of_oneSided {F : ℝ → ℂ} (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F) (hone : ∀ n : ℤ, n < 0 → fourierCoeffNeg F n = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasSum (fun n : ℕ => (r : ℂ) ^ n * fourierCoeffNeg F n * exp (-I * (n : ℂ) * (t : ℂ)))
      (poissonSmooth F r t) := by
  -- Change of variables `s = t - θ` and periodicity gives `∫_{-π}^{π} P_r(t - s) F(s) ds`
  have hconv : poissonSmooth F r t =
      (2 * π : ℂ)⁻¹ * ∫ s in (-π)..π, (poissonKernel r (t - s) : ℂ) * F s := by
    unfold poissonSmooth
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ => (poissonKernel r (t - s) : ℂ) * F s) (a := -π) (b := π) t
    simp only [sub_sub_cancel] at hsub
    rw [hsub]
    have hper_prod : Function.Periodic (fun s : ℝ => (poissonKernel r (t - s) : ℂ) * F s) (2 * π) := by
      intro s
      have h1 : poissonKernel r (t - (s + 2 * π)) = poissonKernel r (t - s) := by
        have heq : t - (s + 2 * π) + 2 * π = t - s := by ring
        rw [← poissonKernel_periodic r (t - (s + 2 * π)), heq]
      dsimp only
      rw [h1, hper s]
    have hshift := hper_prod.intervalIntegral_add_eq (t - π) (-π)
    have h1 : t - π + 2 * π = t - (-π) := by ring
    have h2 : (-π : ℝ) + 2 * π = π := by ring
    rw [h1, h2] at hshift
    exact hshift
  rw [hconv]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    (f := F) hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  let g : ℕ → ℝ → ℂ := fun n s =>
    ((r : ℂ) ^ n * exp (-I * (n : ℂ) * ((t - s : ℝ) : ℂ)) +
     (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * ((t - s : ℝ) : ℂ))) * F s
  have hsum_pt : ∀ s : ℝ, (poissonKernel r (t - s) : ℂ) * F s = ∑' n : ℕ, g n s := fun s => by
    have h1 := (poissonKernel_hasSum hr0 hr1 (t - s)).mul_right (F s)
    exact h1.tsum_eq.symm
  have hint_g : ∀ n : ℕ, Integrable (g n) (volume.restrict (Ioc (-π) π)) := fun n =>
    ((by fun_prop : Continuous (fun s : ℝ =>
      (r : ℂ) ^ n * exp (-I * (n : ℂ) * ((t - s : ℝ) : ℂ)) +
      (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * ((t - s : ℝ) : ℂ)))).mul hcont).integrableOn_Ioc
  have hnorm_sum : Summable (fun n : ℕ => ∫ s in Ioc (-π) π, ‖g n s‖) := by
    have hdom : ∀ n : ℕ, ∫ s in Ioc (-π) π, ‖g n s‖ ≤ (2 * π) * ((r ^ n + r ^ (n + 1)) * M) := by
      intro n
      have h2 : (∫ s in Ioc (-π) π, ‖g n s‖) ≤ ∫ _s in Ioc (-π) π, ((r ^ n + r ^ (n + 1)) * M) := by
        refine setIntegral_mono_on (hint_g n).norm (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun s hs => ?_
        dsimp [g]
        rw [norm_mul]
        refine mul_le_mul ?_ (hM s (Ioc_subset_Icc_self hs)) (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_exp_neg_I_nat_real, norm_exp_I_nat_real, mul_one, mul_one]
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        show (π : ℝ) - (-π) = 2 * π by ring, ENNReal.toReal_ofReal two_pi_pos.le,
        smul_eq_mul] at h2
      exact h2
    have hs1 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    have hs2 : Summable (fun n : ℕ => r ^ (n + 1)) := by
      simpa [pow_succ'] using hs1.mul_left r
    exact (((hs1.add hs2).mul_right M).mul_left (2 * π)).of_nonneg_of_le
      (fun n => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _) hdom
  have hterm_eq : ∀ n : ℕ,
      (2 * π : ℂ)⁻¹ * (∫ s in Ioc (-π) π, g n s) =
        (r : ℂ) ^ n * fourierCoeffNeg F n * exp (-I * (n : ℂ) * (t : ℂ)) := by
    intro n
    rw [← intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    have hsplit : ∀ s : ℝ, g n s =
        ((r : ℂ) ^ n * exp (-I * (n : ℂ) * (t : ℂ))) * (F s * exp (I * (n : ℂ) * (s : ℂ))) +
        ((r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) *
          (F s * exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ))) := by
      intro s
      dsimp [g]
      have e1 : exp (-I * (n : ℂ) * ((t - s : ℝ) : ℂ)) =
          exp (-I * (n : ℂ) * (t : ℂ)) * exp (I * (n : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : exp (I * ((n + 1 : ℕ) : ℂ) * ((t - s : ℝ) : ℂ)) =
          exp (I * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) *
          exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e1, e2]; ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable
        (fun s : ℝ => ((r : ℂ) ^ n * exp (-I * (n : ℂ) * (t : ℂ))) * (F s * exp (I * (n : ℂ) * (s : ℂ))))
        volume (-π) π :=
      ((continuous_const.mul (hcont.mul (by fun_prop : Continuous fun s : ℝ => exp (I * (n : ℂ) * (s : ℂ)))))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun s : ℝ => ((r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) *
          (F s * exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ))))
        volume (-π) π :=
      ((continuous_const.mul (hcont.mul (by fun_prop : Continuous fun s : ℝ =>
        exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ)))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, mul_add]
    have hneg_zero : (2 * π : ℂ)⁻¹ *
        ((r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) *
          ∫ s in (-π)..π, F s * exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ))) = 0 := by
      have h0 : fourierCoeffNeg F (-(n + 1 : ℤ)) = 0 := hone (-(n + 1 : ℤ)) (by omega)
      unfold fourierCoeffNeg at h0
      calc (2 * π : ℂ)⁻¹ *
            ((r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) *
              ∫ s in (-π)..π, F s * exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ)))
          = (r : ℂ) ^ (n + 1) * exp (I * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) *
            ((2 * π : ℂ)⁻¹ * ∫ s in (-π)..π, F s * exp (I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (s : ℂ))) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [hneg_zero, add_zero]
    unfold fourierCoeffNeg
    simp only [Int.cast_natCast]
    ring
  have hs_orig : Summable (fun n : ℕ => ∫ s in Ioc (-π) π, g n s) :=
    Summable.of_norm_bounded hnorm_sum (fun n => norm_integral_le_integral_norm _)
  have hhas : HasSum (fun n : ℕ => (2 * π : ℂ)⁻¹ * ∫ s in Ioc (-π) π, g n s)
      ((2 * π : ℂ)⁻¹ * ∫ s in (-π)..π, (poissonKernel r (t - s) : ℂ) * F s) := by
    rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    simp_rw [hsum_pt]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_g hnorm_sum]
    exact hs_orig.hasSum.mul_left (2 * π : ℂ)⁻¹
  simpa only [hterm_eq] using hhas

/-- Any `2π`-periodic continuous function on `ℝ` is uniformly continuous and bounded. -/
lemma periodic_continuous_uniformContinuous {F : ℝ → ℂ} (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F) : UniformContinuous F := by
  have huc := (isCompact_Icc (a := -(2 * π)) (b := 2 * π)).uniformContinuousOn_of_continuous
    hcont.continuousOn
  rw [Metric.uniformContinuous_iff]
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ, huc'⟩ := huc ε hε
  refine ⟨min δ π, lt_min hδ Real.pi_pos, ?_⟩
  intro x y hxy
  have hxy_d : |x - y| < min δ π := by simpa [Real.dist_eq] using hxy
  let k : ℤ := ⌊(x + π) / (2 * π)⌋
  let x' : ℝ := x - (k : ℝ) * (2 * π)
  let y' : ℝ := y - (k : ℝ) * (2 * π)
  have hx'_lo : -π ≤ x' := by
    have hfl : (k : ℝ) ≤ (x + π) / (2 * π) := Int.floor_le _
    have hmul : (k : ℝ) * (2 * π) ≤ x + π := (le_div_iff₀ two_pi_pos).mp hfl
    dsimp [x']; linarith
  have hx'_hi : x' < π := by
    have hfl : (x + π) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ two_pi_pos).mp hfl
    dsimp [x']; linarith
  have hx'_mem : x' ∈ Icc (-(2 * π)) (2 * π) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy'_mem : y' ∈ Icc (-(2 * π)) (2 * π) := by
    have hdiff : |x' - y'| < π := by
      have : x' - y' = x - y := by dsimp [x', y']; ring
      rw [this]; exact hxy_d.trans_le (min_le_right _ _)
    rw [abs_lt] at hdiff
    exact ⟨by linarith, by linarith⟩
  have hdist' : dist x' y' < δ := by
    have : x' - y' = x - y := by dsimp [x', y']; ring
    rw [Real.dist_eq, this]
    exact hxy_d.trans_le (min_le_left _ _)
  have hFx : F x' = F x := by
    have : x' = x + ((-k : ℤ) : ℝ) * (2 * π) := by dsimp [x']; push_cast; ring
    rw [this, hper.int_mul (-k) x]
  have hFy : F y' = F y := by
    have : y' = y + ((-k : ℤ) : ℝ) * (2 * π) := by dsimp [y']; push_cast; ring
    rw [this, hper.int_mul (-k) y]
  rw [← hFx, ← hFy]
  exact huc' x' hx'_mem y' hy'_mem hdist'

/-- Uniform convergence of Poisson smoothing `P_r * F → F` on `ℝ` as `r ↑ 1`. -/
theorem poissonSmooth_tendsto_uniform {F : ℝ → ℂ} (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F) :
    ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ t : ℝ, ‖poissonSmooth F r t - F t‖ ≤ ε := by
  have huc := periodic_continuous_uniformContinuous hper hcont
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hcont.continuousOn
  have hM_all : ∀ x : ℝ, ‖F x‖ ≤ M := by
    intro x
    let k : ℤ := ⌊(x + π) / (2 * π)⌋
    let x' : ℝ := x - (k : ℝ) * (2 * π)
    have hx'_lo : -π ≤ x' := by
      have hmul : (k : ℝ) * (2 * π) ≤ x + π := (le_div_iff₀ two_pi_pos).mp (Int.floor_le _)
      dsimp [x']; linarith
    have hx'_hi : x' ≤ π := by
      have hmul : x + π < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one _)
      dsimp [x']; linarith
    have hFx : F x' = F x := by
      have : x' = x + ((-k : ℤ) : ℝ) * (2 * π) := by dsimp [x']; push_cast; ring
      rw [this, hper.int_mul (-k) x]
    rw [← hFx]
    exact hM x' ⟨hx'_lo, hx'_hi⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM_all 0)
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc'⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  let δ : ℝ := min (δ₀ / 2) (π / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos Real.pi_pos)
  have hδ_lt_pi : δ < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hcos_pos : 0 < 1 - Real.cos δ := by
    have hlt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
    linarith
  -- Choose r close to 1 so that `2 * M * (1 - r²) / (1 - cos δ) ≤ ε / 2` and `1/2 ≤ r < 1`
  let r₀ : ℝ := max (1 / 2) (1 - (ε / 2) * (1 - Real.cos δ) / (4 * (M + 1)))
  have hr₀_lt : r₀ < 1 := by
    dsimp [r₀]
    rw [max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    have : 0 < (ε / 2) * (1 - Real.cos δ) / (4 * (M + 1)) := by positivity
    linarith
  have hmem : Ioo r₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hr₀_lt
  filter_upwards [hmem] with r ⟨hr_gt, hr_lt⟩ t
  have hr_half : (1 / 2 : ℝ) ≤ r := (le_max_left _ _).trans hr_gt.le
  have hr0 : 0 ≤ r := by linarith
  have h1r : 1 - r < (ε / 2) * (1 - Real.cos δ) / (4 * (M + 1)) := by
    have := (le_max_right (1 / 2 : ℝ) _).trans_lt hr_gt
    linarith
  have h1r2 : 1 - r ^ 2 ≤ (ε / 2) * (1 - Real.cos δ) / (2 * (M + 1)) := by
    have hfac : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
    rw [hfac]
    have h1pr : 1 + r ≤ 2 := by linarith
    calc (1 + r) * (1 - r) ≤ 2 * (1 - r) := mul_le_mul_of_nonneg_right h1pr (by linarith)
      _ ≤ 2 * ((ε / 2) * (1 - Real.cos δ) / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left h1r.le (by norm_num)
      _ = (ε / 2) * (1 - Real.cos δ) / (2 * (M + 1)) := by
          field_simp [(by linarith : M + 1 ≠ 0)]; ring
  -- Rewrite `poissonSmooth F r t - F t` as a single integral
  have hdiff_eq : poissonSmooth F r t - F t =
      (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * (F (t - θ) - F t) := by
    unfold poissonSmooth
    have hint1 : IntervalIntegrable (fun θ : ℝ => (poissonKernel r θ : ℂ) * F (t - θ)) volume (-π) π :=
      ((Complex.continuous_ofReal.comp (poissonKernel_continuous hr0 hr_lt)).mul
        (hcont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ : ℝ => (poissonKernel r θ : ℂ) * F t) volume (-π) π :=
      ((Complex.continuous_ofReal.comp (poissonKernel_continuous hr0 hr_lt)).mul
        continuous_const).intervalIntegrable _ _
    have hsub : (fun θ : ℝ => (poissonKernel r θ : ℂ) * (F (t - θ) - F t)) =
        fun θ : ℝ => (poissonKernel r θ : ℂ) * F (t - θ) - (poissonKernel r θ : ℂ) * F t := by
      ext θ; ring
    rw [hsub, intervalIntegral.integral_sub hint1 hint2, mul_sub,
      intervalIntegral.integral_mul_const]
    have hint_one : (2 * π : ℂ)⁻¹ * (∫ θ in (-π)..π, (poissonKernel r θ : ℂ)) = 1 := by
      rw [intervalIntegral.integral_ofReal]
      have := poissonKernel_integral_eq_one hr0 hr_lt
      have hcast : ((2 * π)⁻¹ * ∫ θ in (-π)..π, poissonKernel r θ : ℝ) = (1 : ℝ) := this
      exact_mod_cast hcast
    calc (2 * π : ℂ)⁻¹ * (∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * F (t - θ)) - F t
        = (2 * π : ℂ)⁻¹ * (∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * F (t - θ)) -
            ((2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π, (poissonKernel r θ : ℂ)) * F t := by
          rw [hint_one, one_mul]
      _ = (2 * π : ℂ)⁻¹ * (∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * F (t - θ)) -
            (2 * π : ℂ)⁻¹ * ((∫ θ in (-π)..π, (poissonKernel r θ : ℂ)) * F t) := by ring
  rw [hdiff_eq, norm_mul, norm_inv]
  have h2pi : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]
  rw [h2pi]
  -- Pointwise bound on `[-π, π]`: `‖P_r(θ) (F(t-θ) - F(t))‖ ≤ (ε/2) P_r(θ) + (ε/2)`
  have hpt : ∀ θ ∈ Icc (-π) π,
      ‖(poissonKernel r θ : ℂ) * (F (t - θ) - F t)‖ ≤ (ε / 2) * poissonKernel r θ + ε / 2 := by
    intro θ hθ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_pos hr0 hr_lt θ).le]
    by_cases hsmall : |θ| ≤ δ
    · have hdist : dist (t - θ) t < δ₀ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact hsmall.trans_lt hδ_lt_δ₀
      have hFdiff : ‖F (t - θ) - F t‖ ≤ ε / 2 := by
        have := huc' hdist
        rw [dist_eq_norm] at this
        exact this.le
      calc poissonKernel r θ * ‖F (t - θ) - F t‖
          ≤ poissonKernel r θ * (ε / 2) :=
            mul_le_mul_of_nonneg_left hFdiff (poissonKernel_pos hr0 hr_lt θ).le
        _ ≤ (ε / 2) * poissonKernel r θ + ε / 2 := by linarith
    · push Not at hsmall
      have hFdiff : ‖F (t - θ) - F t‖ ≤ 2 * M := by
        calc ‖F (t - θ) - F t‖ ≤ ‖F (t - θ)‖ + ‖F t‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM_all _) (hM_all _)
          _ = 2 * M := by ring
      have hcos_le : Real.cos θ ≤ Real.cos δ := by
        rw [← Real.cos_abs θ]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_lt_pi.le⟩
          ⟨abs_nonneg θ, abs_le.mpr hθ⟩ hsmall.le
      have hden_ge : 1 - Real.cos δ ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by
        have h1 : 1 - 2 * r * Real.cos θ + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) := by ring
        rw [h1]
        have h2 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
        have h3 : 1 - Real.cos δ ≤ 1 - Real.cos θ := by linarith
        nlinarith
      have hP_le : poissonKernel r θ ≤ (1 - r ^ 2) / (1 - Real.cos δ) := by
        unfold poissonKernel
        exact div_le_div_of_nonneg_left (by nlinarith) hcos_pos hden_ge
      have hprod_le : poissonKernel r θ * ‖F (t - θ) - F t‖ ≤ ε / 2 := by
        calc poissonKernel r θ * ‖F (t - θ) - F t‖
            ≤ ((1 - r ^ 2) / (1 - Real.cos δ)) * (2 * M) :=
              mul_le_mul hP_le hFdiff (norm_nonneg _) (div_nonneg (by nlinarith) hcos_pos.le)
          _ ≤ (((ε / 2) * (1 - Real.cos δ) / (2 * (M + 1))) / (1 - Real.cos δ)) * (2 * M) := by
              gcongr
          _ = (ε / 2) * (M / (M + 1)) := by
              field_simp [hcos_pos.ne', (by linarith : M + 1 ≠ 0)]
          _ ≤ (ε / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_one (by linarith)]
              linarith
          _ = ε / 2 := mul_one _
      have hnn : 0 ≤ (ε / 2) * poissonKernel r θ :=
        mul_nonneg (by positivity) (poissonKernel_pos hr0 hr_lt θ).le
      linarith
  have hint_lhs : IntervalIntegrable (fun θ : ℝ => ‖(poissonKernel r θ : ℂ) * (F (t - θ) - F t)‖)
      volume (-π) π :=
    ((Complex.continuous_ofReal.comp (poissonKernel_continuous hr0 hr_lt)).mul
      ((hcont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm.intervalIntegrable _ _
  have hint_P : IntervalIntegrable (poissonKernel r) volume (-π) π :=
    (poissonKernel_continuous hr0 hr_lt).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun θ : ℝ => (ε / 2) * poissonKernel r θ + ε / 2)
      volume (-π) π := (hint_P.const_mul (ε / 2)).add intervalIntegrable_const
  have hnorm_int : ‖∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * (F (t - θ) - F t)‖ ≤
      ∫ θ in (-π)..π, ((ε / 2) * poissonKernel r θ + ε / 2) := by
    calc ‖∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * (F (t - θ) - F t)‖
        ≤ ∫ θ in (-π)..π, ‖(poissonKernel r θ : ℂ) * (F (t - θ) - F t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm neg_pi_lt_pi.le
      _ ≤ ∫ θ in (-π)..π, ((ε / 2) * poissonKernel r θ + ε / 2) :=
          intervalIntegral.integral_mono_on neg_pi_lt_pi.le hint_lhs hint_rhs hpt
  have hrhs_eval : (2 * π)⁻¹ * ∫ θ in (-π)..π, ((ε / 2) * poissonKernel r θ + ε / 2) = ε := by
    rw [intervalIntegral.integral_add (hint_P.const_mul (ε / 2)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show (π : ℝ) - (-π) = 2 * π by ring, mul_add]
    have h1 : (2 * π)⁻¹ * (ε / 2 * ∫ θ in (-π)..π, poissonKernel r θ) = ε / 2 := by
      calc (2 * π)⁻¹ * (ε / 2 * ∫ θ in (-π)..π, poissonKernel r θ)
          = (ε / 2) * ((2 * π)⁻¹ * ∫ θ in (-π)..π, poissonKernel r θ) := by ring
        _ = ε / 2 := by rw [poissonKernel_integral_eq_one hr0 hr_lt, mul_one]
    have h2 : (2 * π)⁻¹ * (2 * π * (ε / 2)) = ε / 2 := by field_simp [two_pi_pos.ne']
    rw [h1, h2]
    ring
  calc (2 * π)⁻¹ * ‖∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * (F (t - θ) - F t)‖
      ≤ (2 * π)⁻¹ * ∫ θ in (-π)..π, ((ε / 2) * poissonKernel r θ + ε / 2) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = ε := hrhs_eval

/-! ### Section 4: Area / first-moment identity (Eq. (9)), `L^∞ · L^1` bound, and `QD.lemma3` bridge -/

/-- Smoothed area identity at radius `0 ≤ r < 1`:
`∑_{n=0}^∞ (n+1) r^{n+1} |c_{n+1}(F)|² = ∫_{-π}^{π} conj (P_r * F)(t) * (i F'(t)) / (2π) dt`. -/
theorem area_identity_rho {F F' : ℝ → ℂ} (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F)
    (hF' : IntervalIntegrable F' volume (-π) π)
    (hftc : ∀ x ∈ Icc (-π) π, F x - F (-π) = ∫ s in (-π)..x, F' s)
    (hone : ∀ n : ℤ, n < 0 → fourierCoeffNeg F n = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((((n : ℝ) + 1) * r ^ (n + 1) * ‖fourierCoeffNeg F (n + 1)‖ ^ 2 : ℝ) : ℂ))
      (∫ t in (-π)..π, conj (poissonSmooth F r t) * (I * F' t) / (2 * π)) := by
  have hper_eq : F (-π) = F π := by
    have := hper (-π)
    simpa [show (-π : ℝ) + 2 * π = π by ring] using this.symm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hcont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  have hcoeff_bd : ∀ n : ℕ, ‖fourierCoeffNeg F n‖ ≤ M := fun n =>
    norm_fourierCoeffNeg_le hM n
  let g : ℕ → ℝ → ℂ := fun n t =>
    ((r : ℂ) ^ n * conj (fourierCoeffNeg F n) * exp (I * (n : ℂ) * (t : ℂ))) * (I * F' t) / (2 * π)
  have hsum_pt : ∀ t : ℝ,
      conj (poissonSmooth F r t) * (I * F' t) / (2 * π) = ∑' n : ℕ, g n t := by
    intro t
    have h1 := poissonSmooth_hasSum_of_oneSided hper hcont hone hr0 hr1 t
    have h2 : HasSum (fun n : ℕ => conj ((r : ℂ) ^ n * fourierCoeffNeg F n * exp (-I * (n : ℂ) * (t : ℂ))))
        (conj (poissonSmooth F r t)) := h1.map Complex.conjCLE Complex.conjCLE.continuous
    have h3 := (h2.mul_right (I * F' t)).div_const (2 * π : ℂ)
    have heq : (fun n : ℕ =>
        conj ((r : ℂ) ^ n * fourierCoeffNeg F n * exp (-I * (n : ℂ) * (t : ℂ))) * (I * F' t) / (2 * π)) =
        fun n : ℕ => g n t := by
      ext n
      dsimp [g]
      have hce : conj (exp (-I * (n : ℂ) * (t : ℂ))) = exp (I * (n : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_conj]
        simp [map_mul, map_neg, conj_I, conj_ofReal]
      rw [map_mul, map_mul, map_pow, conj_ofReal, hce]
    rw [heq] at h3
    exact h3.tsum_eq.symm
  have hF'_Ioc : Integrable F' (volume.restrict (Ioc (-π) π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mp hF'
  have hint_g : ∀ n : ℕ, Integrable (g n) (volume.restrict (Ioc (-π) π)) := by
    intro n
    have hcont_fac : Continuous (fun t : ℝ =>
        ((r : ℂ) ^ n * conj (fourierCoeffNeg F n) * exp (I * (n : ℂ) * (t : ℂ))) * I / (2 * π)) := by
      fun_prop
    have hmul := hF'_Ioc.bdd_mul (c := r ^ n * M / (2 * π)) hcont_fac.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0, Complex.norm_conj, norm_exp_I_nat_real, norm_I,
          mul_one, mul_one,
          show ‖(2 * π : ℂ)‖ = 2 * π by
            rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]]
        gcongr
        exact hcoeff_bd n)
    refine hmul.congr (ae_of_all _ fun t => ?_)
    dsimp [g]; ring
  have hnorm_sum : Summable (fun n : ℕ => ∫ t in Ioc (-π) π, ‖g n t‖) := by
    let I1 : ℝ := ∫ t in Ioc (-π) π, ‖F' t‖
    have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _
    have hdom : ∀ n : ℕ, ∫ t in Ioc (-π) π, ‖g n t‖ ≤ (r ^ n * M / (2 * π)) * I1 := by
      intro n
      have hle : ∀ t : ℝ, ‖g n t‖ ≤ (r ^ n * M / (2 * π)) * ‖F' t‖ := by
        intro t
        dsimp [g]
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0, Complex.norm_conj, norm_exp_I_nat_real, norm_I,
          mul_one, one_mul,
          show ‖(2 * π : ℂ)‖ = 2 * π by
            rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le],
          mul_div_right_comm]
        gcongr
        exact hcoeff_bd n
      calc ∫ t in Ioc (-π) π, ‖g n t‖
          ≤ ∫ t in Ioc (-π) π, (r ^ n * M / (2 * π)) * ‖F' t‖ :=
            setIntegral_mono_on (hint_g n).norm (hF'_Ioc.norm.const_mul _) measurableSet_Ioc
              fun t _ => hle t
        _ = (r ^ n * M / (2 * π)) * I1 := integral_const_mul _ _
    have hgeom : Summable (fun n : ℕ => (r ^ n * M / (2 * π)) * I1) := by
      have hs := summable_geometric_of_lt_one hr0 hr1
      simpa [mul_assoc, mul_div_assoc] using (hs.mul_right (M / (2 * π) * I1))
    exact hgeom.of_nonneg_of_le
      (fun n => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _) hdom
  have hterm_int : ∀ n : ℕ,
      (∫ t in Ioc (-π) π, g n t) =
        (((n : ℝ) * r ^ n * ‖fourierCoeffNeg F n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [← intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    have hfac : ∀ t : ℝ, g n t =
        ((r : ℂ) ^ n * conj (fourierCoeffNeg F n)) *
          ((2 * π : ℂ)⁻¹ * ((I * F' t) * exp (I * (n : ℂ) * (t : ℂ)))) := by
      intro t; dsimp [g]; ring
    simp_rw [hfac]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcf : (2 * π : ℂ)⁻¹ * ∫ t in (-π)..π, (I * F' t) * exp (I * (n : ℂ) * (t : ℂ)) =
        (n : ℂ) * fourierCoeffNeg F n := by
      simpa [fourierCoeffNeg] using fourierCoeffNeg_I_deriv hper_eq hF' hftc (n : ℤ)
    rw [hcf]
    have hsq : conj (fourierCoeffNeg F n) * fourierCoeffNeg F n =
        ((‖fourierCoeffNeg F n‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (r : ℂ) ^ n * conj (fourierCoeffNeg F n) * ((n : ℂ) * fourierCoeffNeg F n)
        = (n : ℂ) * (r : ℂ) ^ n * (conj (fourierCoeffNeg F n) * fourierCoeffNeg F n) := by ring
      _ = (n : ℂ) * (r : ℂ) ^ n * ((‖fourierCoeffNeg F n‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
      _ = (((n : ℝ) * r ^ n * ‖fourierCoeffNeg F n‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hs_orig : Summable (fun n : ℕ => ∫ t in Ioc (-π) π, g n t) :=
    Summable.of_norm_bounded hnorm_sum (fun n => norm_integral_le_integral_norm _)
  have hhas_all : HasSum (fun n : ℕ => (((n : ℝ) * r ^ n * ‖fourierCoeffNeg F n‖ ^ 2 : ℝ) : ℂ))
      (∫ t in (-π)..π, conj (poissonSmooth F r t) * (I * F' t) / (2 * π)) := by
    rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    simp_rw [hsum_pt]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_g hnorm_sum]
    simpa only [hterm_int] using hs_orig.hasSum
  -- Drop the `n = 0` term (which vanishes) and shift index `n ↦ n + 1`
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ =>
    (((n : ℝ) * r ^ n * ‖fourierCoeffNeg F n‖ ^ 2 : ℝ) : ℂ)) 1).mpr hhas_all
  convert hshift using 1
  · ext n; push_cast; ring
  · simp

/-- **Area / first-moment identity (Paper Eq. (9))**:
For a `2π`-periodic continuous function `F : ℝ → ℂ` that is absolutely continuous on `[-π, π]`
(with integrable `deriv F` satisfying FTC) and has no negative Fourier modes,
`∑_{n ≥ 0} (n + 1) ‖c_{n+1}(F)‖² = Re (∫_{-π}^{π} conj (F t) * (I * deriv F t) / (2π) dt)`. -/
theorem area_identity {F : ℝ → ℂ} (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F)
    (hF' : IntervalIntegrable (deriv F) volume (-π) π)
    (hftc : ∀ x ∈ Icc (-π) π, F x - F (-π) = ∫ s in (-π)..x, deriv F s)
    (hone : ∀ n : ℤ, n < 0 → fourierCoeffNeg F n = 0) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖fourierCoeffNeg F (n + 1)‖ ^ 2)
      (∫ t in (-π)..π, conj (F t) * (I * deriv F t) / (2 * π)).re := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1) * ‖fourierCoeffNeg F (n + 1)‖ ^ 2
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n => by dsimp [a]; positivity
  let J : ℝ → ℂ := fun r => ∫ t in (-π)..π, conj (poissonSmooth F r t) * (I * deriv F t) / (2 * π)
  let J0 : ℂ := ∫ t in (-π)..π, conj (F t) * (I * deriv F t) / (2 * π)
  have hhas_r : ∀ r : ℝ, 0 ≤ r → r < 1 → HasSum (fun n : ℕ => a n * r ^ (n + 1)) (J r).re := by
    intro r hr0 hr1
    have h := (area_identity_rho hper hcont hF' hftc hone hr0 hr1).map
      Complex.reCLM Complex.reCLM.continuous
    convert h using 1
    · ext n
      dsimp [a]
      ring
    · rfl
  -- Convergence `J r → J0` as `r ↑ 1` by uniform convergence of `poissonSmooth F r → F`
  have hJ_tendsto : Tendsto (fun r => (J r).re) (𝓝[<] (1 : ℝ)) (𝓝 J0.re) := by
    have hJ_c : Tendsto J (𝓝[<] (1 : ℝ)) (𝓝 J0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let L1 : ℝ := ∫ t in (-π)..π, ‖deriv F t‖
      have hL1_nn : 0 ≤ L1 := intervalIntegral.integral_nonneg neg_pi_lt_pi.le fun _ _ => norm_nonneg _
      have hη_pos : 0 < ε * (2 * π) / (2 * (L1 + 1)) := by positivity
      have hunif := poissonSmooth_tendsto_uniform hper hcont _ hη_pos
      filter_upwards [hunif, Ioo_mem_nhdsLT zero_lt_one] with r hr ⟨hr0, hr1⟩
      rw [dist_eq_norm]
      have hcont_P : Continuous (poissonSmooth F r) := by
        have hsum_eq : poissonSmooth F r = fun t =>
            (2 * π : ℂ)⁻¹ * ∫ θ in (-π)..π, (poissonKernel r θ : ℂ) * F (t - θ) := rfl
        rw [hsum_eq]
        refine continuous_const.mul ?_
        have hjoint : Continuous (fun p : ℝ × ℝ => (poissonKernel r p.2 : ℂ) * F (p.1 - p.2)) :=
          (Complex.continuous_ofReal.comp ((poissonKernel_continuous hr0.le hr1).comp continuous_snd)).mul
            (hcont.comp (continuous_fst.sub continuous_snd))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-π) π
      have hint_P : IntervalIntegrable (fun t => conj (poissonSmooth F r t) * (I * deriv F t) / (2 * π))
          volume (-π) π :=
        (((hF'.const_mul I).continuousOn_mul (Complex.continuous_conj.comp hcont_P).continuousOn).div_const _)
      have hint_0 : IntervalIntegrable (fun t => conj (F t) * (I * deriv F t) / (2 * π))
          volume (-π) π :=
        (((hF'.const_mul I).continuousOn_mul (Complex.continuous_conj.comp hcont).continuousOn).div_const _)
      have hdiff : J r - J0 =
          ∫ t in (-π)..π, (conj (poissonSmooth F r t) - conj (F t)) * (I * deriv F t) / (2 * π) := by
        dsimp [J, J0]
        rw [← intervalIntegral.integral_sub hint_P hint_0]
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hdiff]
      have hint_diff : IntervalIntegrable
          (fun t => ‖(conj (poissonSmooth F r t) - conj (F t)) * (I * deriv F t) / (2 * π)‖)
          volume (-π) π :=
        (hint_P.sub hint_0).norm.congr_ae (ae_of_all _ fun t => by dsimp only; congr 1; ring)
      have hle : ‖∫ t in (-π)..π,
            (conj (poissonSmooth F r t) - conj (F t)) * (I * deriv F t) / (2 * π)‖ ≤
          (ε * (2 * π) / (2 * (L1 + 1))) / (2 * π) * L1 := by
        calc ‖∫ t in (-π)..π,
                (conj (poissonSmooth F r t) - conj (F t)) * (I * deriv F t) / (2 * π)‖
            ≤ ∫ t in (-π)..π,
                ‖(conj (poissonSmooth F r t) - conj (F t)) * (I * deriv F t) / (2 * π)‖ :=
              intervalIntegral.norm_integral_le_integral_norm neg_pi_lt_pi.le
          _ ≤ ∫ t in (-π)..π, ((ε * (2 * π) / (2 * (L1 + 1))) / (2 * π)) * ‖deriv F t‖ := by
              refine intervalIntegral.integral_mono_on neg_pi_lt_pi.le hint_diff
                (hF'.norm.const_mul _) fun t _ => ?_
              rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, ← map_sub, Complex.norm_conj,
                show ‖(2 * π : ℂ)‖ = 2 * π by
                  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le],
                mul_div_right_comm]
              gcongr
              exact hr t
          _ = ((ε * (2 * π) / (2 * (L1 + 1))) / (2 * π)) * L1 :=
              intervalIntegral.integral_const_mul _ _
      calc ‖∫ t in (-π)..π, (conj (poissonSmooth F r t) - conj (F t)) * (I * deriv F t) / (2 * π)‖
          ≤ ((ε * (2 * π) / (2 * (L1 + 1))) / (2 * π)) * L1 := hle
        _ = (ε / 2) * (L1 / (L1 + 1)) := by field_simp [two_pi_pos.ne', (by linarith : L1 + 1 ≠ 0)]
        _ ≤ (ε / 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by linarith)]; linarith
        _ < ε := by linarith
    exact (Complex.continuous_re.tendsto J0).comp hJ_c
  -- Step 1: Every finite partial sum of `a` is bounded by `J0.re`, hence `Summable a` and `∑' a ≤ J0.re`
  have hfin_le : ∀ s : Finset ℕ, ∑ n ∈ s, a n ≤ J0.re := by
    intro s
    have hfs : Tendsto (fun r : ℝ => ∑ n ∈ s, a n * r ^ (n + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ s, a n)) := by
      have hcont_s : Continuous (fun r : ℝ => ∑ n ∈ s, a n * r ^ (n + 1)) := by fun_prop
      simpa using (hcont_s.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hfs hJ_tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hhr := hhas_r r hr0.le hr1
    rw [← hhr.tsum_eq]
    exact hhr.summable.sum_le_tsum s (fun n _ => mul_nonneg (ha_nn n) (pow_nonneg hr0.le _))
  have ha_sum : Summable a := summable_of_sum_le ha_nn hfin_le
  have hle1 : ∑' n : ℕ, a n ≤ J0.re := ha_sum.tsum_le_of_sum_le hfin_le
  -- Step 2: Conversely, for `0 ≤ r < 1`, `(J r).re ≤ ∑' a`, so `J0.re ≤ ∑' a`
  have hle2 : J0.re ≤ ∑' n : ℕ, a n := by
    refine le_of_tendsto hJ_tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hhr := hhas_r r hr0.le hr1
    rw [← hhr.tsum_eq]
    refine hhr.summable.tsum_le_tsum (fun n => ?_) ha_sum
    have hpow : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    calc a n * r ^ (n + 1) ≤ a n * 1 := mul_le_mul_of_nonneg_left hpow (ha_nn n)
      _ = a n := mul_one _
  have heq : ∑' n : ℕ, a n = J0.re := le_antisymm hle1 hle2
  rw [← heq]
  exact ha_sum.hasSum

/-- **Paper Eq. (9) `L^∞ · L^1` bound**:
`∑_{n ≥ 0} (n + 1) ‖c_{n+1}(F)‖² ≤ M_inf * ((1 / (2π)) * ∫_{-π}^{π} ‖deriv F t‖ dt)`. -/
theorem area_le_sup_mul_L1 {F : ℝ → ℂ} {M_inf : ℝ}
    (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F)
    (hF' : IntervalIntegrable (deriv F) volume (-π) π)
    (hftc : ∀ x ∈ Icc (-π) π, F x - F (-π) = ∫ s in (-π)..x, deriv F s)
    (hone : ∀ n : ℤ, n < 0 → fourierCoeffNeg F n = 0)
    (hsup : ∀ t ∈ Icc (-π) π, ‖F t‖ ≤ M_inf) :
    (∑' n : ℕ, ((n : ℝ) + 1) * ‖fourierCoeffNeg F (n + 1)‖ ^ 2) ≤
      M_inf * ((1 / (2 * π)) * ∫ t in (-π)..π, ‖deriv F t‖) := by
  have hhas := area_identity hper hcont hF' hftc hone
  rw [hhas.tsum_eq]
  have hint_c : IntervalIntegrable (fun t => conj (F t) * (I * deriv F t) / (2 * π)) volume (-π) π :=
    ((hF'.const_mul I).continuousOn_mul (Complex.continuous_conj.comp hcont).continuousOn).div_const _
  calc (∫ t in (-π)..π, conj (F t) * (I * deriv F t) / (2 * π)).re
      ≤ ‖∫ t in (-π)..π, conj (F t) * (I * deriv F t) / (2 * π)‖ := Complex.re_le_norm _
    _ ≤ ∫ t in (-π)..π, ‖conj (F t) * (I * deriv F t) / (2 * π)‖ :=
        intervalIntegral.norm_integral_le_integral_norm neg_pi_lt_pi.le
    _ ≤ ∫ t in (-π)..π, (M_inf * (1 / (2 * π))) * ‖deriv F t‖ := by
        refine intervalIntegral.integral_mono_on neg_pi_lt_pi.le hint_c.norm
          (hF'.norm.const_mul _) fun t ht => ?_
        rw [norm_div, norm_mul, norm_mul, Complex.norm_conj, norm_I, one_mul,
          show ‖(2 * π : ℂ)‖ = 2 * π by
            rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]]
        have h1 : ‖F t‖ * ‖deriv F t‖ / (2 * π) = (‖F t‖ * (1 / (2 * π))) * ‖deriv F t‖ := by ring
        rw [h1]
        gcongr
        exact hsup t ht
    _ = (M_inf * (1 / (2 * π))) * ∫ t in (-π)..π, ‖deriv F t‖ :=
        intervalIntegral.integral_const_mul _ _
    _ = M_inf * ((1 / (2 * π)) * ∫ t in (-π)..π, ‖deriv F t‖) := by ring

/-- Piecewise differentiable version of Eq. (9): if `F` is `2π`-periodic, continuous, differentiable
outside a finite set `S`, with integrable `deriv F` and vanishing negative modes, then the
`L^∞ · L^1` energy bound holds. -/
theorem area_le_sup_mul_L1_piecewise {F : ℝ → ℂ} {M_inf : ℝ}
    (S : Finset ℝ) (hper : Function.Periodic F (2 * π))
    (hcont : Continuous F)
    (hdiff : ∀ x ∈ Ioo (-π) π, x ∉ S → DifferentiableAt ℝ F x)
    (hF' : IntervalIntegrable (deriv F) volume (-π) π)
    (hone : ∀ n : ℤ, n < 0 → fourierCoeffNeg F n = 0)
    (hsup : ∀ t ∈ Icc (-π) π, ‖F t‖ ≤ M_inf) :
    energy (fun n => fourierCoeffNeg F (n + 1)) ≤
      M_inf * ((1 / (2 * π)) * ∫ t in (-π)..π, ‖deriv F t‖) :=
  area_le_sup_mul_L1 hper hcont hF'
    (ftc_prefix_of_piecewise_deriv neg_pi_lt_pi.le S hcont.continuousOn hdiff hF') hone hsup

/-- Bridge to Eq. (16) (p. 7): if a one-sided periodic absolutely continuous error family `E s`
satisfies the `QD.lemma3` bounds `‖E s‖_∞ ≤ C s` and `∫_{-π}^{π} ‖deriv (E s)‖ ≤ C s`, then its
first-moment energy satisfies `∑_{n ≥ 0} (n + 1) ‖c_{n+1}(E s)‖² ≤ (C² / (2π)) s² = O(s²)`. -/
theorem energy_le_sq_of_variation {E : ℝ → ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) {s : ℝ} (hs : 0 ≤ s)
    (hper : Function.Periodic (E s) (2 * π))
    (hcont : Continuous (E s))
    (hF' : IntervalIntegrable (deriv (E s)) volume (-π) π)
    (hftc : ∀ x ∈ Icc (-π) π, E s x - E s (-π) = ∫ t in (-π)..x, deriv (E s) t)
    (hone : ∀ n : ℤ, n < 0 → fourierCoeffNeg (E s) n = 0)
    (hsup : ∀ t ∈ Icc (-π) π, ‖E s t‖ ≤ C * s)
    (hL1 : (∫ t in (-π)..π, ‖deriv (E s) t‖) ≤ C * s) :
    energy (fun n => fourierCoeffNeg (E s) (n + 1)) ≤ (C ^ 2 / (2 * π)) * s ^ 2 := by
  have h1 := area_le_sup_mul_L1 hper hcont hF' hftc hone hsup
  calc energy (fun n => fourierCoeffNeg (E s) (n + 1))
      ≤ (C * s) * ((1 / (2 * π)) * ∫ t in (-π)..π, ‖deriv (E s) t‖) := h1
    _ ≤ (C * s) * ((1 / (2 * π)) * (C * s)) := by gcongr
    _ = (C ^ 2 / (2 * π)) * s ^ 2 := by ring

/-- Asymptotic `O(ε)` (`ε = s²`) energy corollary directly combining `QD.lemma3` with Eq. (9)
for the global remainders `A.Eplus` and `A.Eminus` of a `CircleAtlas`. -/
theorem lemma3_energy_isBigO {P : Channels} {Z : P.Root} {S : Separated}
    (A : CircleAtlas P Z S)
    (hp_reg : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Function.Periodic (A.Eplus s) (2 * π) ∧ Continuous (A.Eplus s) ∧
      (∀ x ∈ Icc (-π) π, A.Eplus s x - A.Eplus s (-π) = ∫ t in (-π)..x, deriv (A.Eplus s) t) ∧
      (∀ n : ℤ, n < 0 → fourierCoeffNeg (A.Eplus s) n = 0))
    (hm_reg : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Function.Periodic (A.Eminus s) (2 * π) ∧ Continuous (A.Eminus s) ∧
      (∀ x ∈ Icc (-π) π, A.Eminus s x - A.Eminus s (-π) = ∫ t in (-π)..x, deriv (A.Eminus s) t) ∧
      (∀ n : ℤ, n < 0 → fourierCoeffNeg (A.Eminus s) n = 0)) :
    (fun s => energy (fun n => fourierCoeffNeg (A.Eplus s) (n + 1))) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 2) ∧
    (fun s => energy (fun n => fourierCoeffNeg (A.Eminus s) (n + 1))) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 2) := by
  obtain ⟨C, hC, h3⟩ := lemma3 A
  have henergy_nn : ∀ f : ℕ → ℂ, 0 ≤ energy f := fun f =>
    tsum_nonneg fun n => by positivity
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C ^ 2 / (2 * π), ?_⟩
    filter_upwards [h3, hp_reg, self_mem_nhdsWithin] with s ⟨hsup_p, _, hint_p, _, hval_p, _⟩
      ⟨hper, hcont, hftc, hone⟩ hs
    change 0 < s at hs
    have hF' : IntervalIntegrable (deriv (A.Eplus s)) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mp hint_p |>.mono'
          (measurable_deriv _).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl))
    have hbd := energy_le_sq_of_variation hC hs.le hper hcont hF' hftc hone hsup_p hval_p
    rw [Real.norm_of_nonneg (henergy_nn _), Real.norm_of_nonneg (sq_nonneg s)]
    exact hbd
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C ^ 2 / (2 * π), ?_⟩
    filter_upwards [h3, hm_reg, self_mem_nhdsWithin] with s ⟨_, hsup_m, _, hint_m, _, hval_m⟩
      ⟨hper, hcont, hftc, hone⟩ hs
    change 0 < s at hs
    have hF' : IntervalIntegrable (deriv (A.Eminus s)) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le).mp hint_m |>.mono'
          (measurable_deriv _).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl))
    have hbd := energy_le_sq_of_variation hC hs.le hper hcont hF' hftc hone hsup_m hval_m
    rw [Real.norm_of_nonneg (henergy_nn _), Real.norm_of_nonneg (sq_nonneg s)]
    exact hbd

/-! ### Section 5: Critical Fourier coefficient decay `|(F₀)_n| = O(n^{-3/2})` (p. 4) -/

/-- Distance from `t` to a nonempty finite set of folded edge points `S`. -/
def edgeDist (S : Finset ℝ) (hS : S.Nonempty) (t : ℝ) : ℝ :=
  S.inf' hS (fun s => |t - s|)

lemma edgeDist_le {S : Finset ℝ} (hS : S.Nonempty) {s : ℝ} (hs : s ∈ S) (t : ℝ) :
    edgeDist S hS t ≤ |t - s| :=
  Finset.inf'_le (f := fun s => |t - s|) hs

lemma le_edgeDist {S : Finset ℝ} (hS : S.Nonempty) {r t : ℝ} (h : ∀ s ∈ S, r ≤ |t - s|) :
    r ≤ edgeDist S hS t :=
  (Finset.le_inf'_iff hS _).mpr h

private lemma intervalIntegrable_sub_rpow_neg_half (a c d : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - a) ^ (-(1 / 2 : ℝ))) volume c d := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (c - a) (d - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  simpa only [sub_add_cancel] using h1.comp_sub_right a

private lemma integral_sub_rpow_neg_half (a b : ℝ) :
    (∫ t in a..b, (t - a) ^ (-(1 / 2 : ℝ))) = 2 * (b - a) ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) a,
    sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  ring

private lemma intervalIntegrable_sub_right_rpow_neg_half (b c d : ℝ) :
    IntervalIntegrable (fun t : ℝ => (b - t) ^ (-(1 / 2 : ℝ))) volume c d := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (b - d) (b - c) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  simpa using h1.symm.comp_sub_left b

private lemma integral_sub_right_rpow_neg_half (a b : ℝ) :
    (∫ t in a..b, (b - t) ^ (-(1 / 2 : ℝ))) = 2 * (b - a) ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) b,
    sub_self, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  ring

private lemma integral_sub_rpow_neg_three_halves_le {a c d : ℝ} (hac : a < c) (hcd : c ≤ d) :
    (∫ t in c..d, (t - a) ^ (-(3 / 2 : ℝ))) ≤ 2 * (c - a) ^ (-(1 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) ∉ uIcc (c - a) (d - a) := by
    rw [uIcc_of_le (by linarith)]
    intro hmem
    linarith [hmem.1]
  rw [intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => u ^ (-(3 / 2 : ℝ))) a,
    integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp]
  have hnn : 0 ≤ (d - a) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  linarith

private lemma integral_sub_right_rpow_neg_three_halves_le {b c d : ℝ} (hcd : c ≤ d) (hdb : d < b) :
    (∫ t in c..d, (b - t) ^ (-(3 / 2 : ℝ))) ≤ 2 * (b - d) ^ (-(1 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) ∉ uIcc (b - d) (b - c) := by
    rw [uIcc_of_le (by linarith)]
    intro hmem
    linarith [hmem.1]
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-(3 / 2 : ℝ))) b,
    integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp]
  have hnn : 0 ≤ (b - c) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  linarith

/-- Core single-interval oscillatory estimate for p. 4:
On an interval `[a, b]` free of interior edges, if `‖F₀'(t)‖ ≤ K d(t)^{-1/2}` and
`‖F₀''(t)‖ ≤ K d(t)^{-3/2}` where `d(t) = min (t - a) (b - t)`, then `deriv F₀` is integrable on
`[a, b]` and for every integer `n ≥ 1`,
`‖∫_a^b F₀'(t) e^{i n t} dt‖ ≤ 10 K n^{-1/2}` (independent of the interval length `b - a`). -/
theorem oscillatory_deriv_bound_Icc {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K) {F₀ : ℝ → ℂ}
    (hdiff2 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv F₀) t)
    (hbd1 : ∀ t ∈ Ioo a b, ‖deriv F₀ t‖ ≤ K * (min (t - a) (b - t)) ^ (-(1 / 2 : ℝ)))
    (hbd2 : ∀ t ∈ Ioo a b, ‖deriv (deriv F₀) t‖ ≤ K * (min (t - a) (b - t)) ^ (-(3 / 2 : ℝ))) :
    IntervalIntegrable (deriv F₀) volume a b ∧
    ∀ n : ℕ, 1 ≤ n →
      ‖∫ t in a..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ ≤
        10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hdom_l : IntervalIntegrable (fun t => K * (t - a) ^ (-(1 / 2 : ℝ))) volume a m :=
    (intervalIntegrable_sub_rpow_neg_half a a m).const_mul K
  have hdom_r : IntervalIntegrable (fun t => K * (b - t) ^ (-(1 / 2 : ℝ))) volume m b :=
    (intervalIntegrable_sub_right_rpow_neg_half b m b).const_mul K
  have hint_l : IntervalIntegrable (deriv F₀) volume a m := by
    refine hdom_l.mono_fun' (measurable_deriv F₀).aestronglyMeasurable ?_
    filter_upwards [ae_Ioo_of_uIoc ham.le] with t ht
    have hmin : min (t - a) (b - t) = t - a := min_eq_left (by dsimp [m] at ht; linarith [ht.2])
    rw [← hmin]
    exact hbd1 t ⟨ht.1, ht.2.trans hmb⟩
  have hint_r : IntervalIntegrable (deriv F₀) volume m b := by
    refine hdom_r.mono_fun' (measurable_deriv F₀).aestronglyMeasurable ?_
    filter_upwards [ae_Ioo_of_uIoc hmb.le] with t ht
    have hmin : min (t - a) (b - t) = b - t := min_eq_right (by dsimp [m] at ht; linarith [ht.1])
    rw [← hmin]
    exact hbd1 t ⟨ham.trans ht.1, ht.2⟩
  have hint_full : IntervalIntegrable (deriv F₀) volume a b := hint_l.trans hint_r
  refine ⟨hint_full, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hosc_int : IntervalIntegrable (fun t => deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) volume a b :=
    hint_full.mul_continuousOn (by fun_prop : Continuous fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ))).continuousOn
  by_cases hsmall : (n : ℝ)⁻¹ ≤ L / 4
  · -- Main regime: `δ = 1/n ≤ (b - a)/4`, split `[a, b]` into `[a, a+δ]`, `[a+δ, b-δ]`, `[b-δ, b]`
    let δ : ℝ := (n : ℝ)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hn_pos
    have haδ_le_m : a + δ ≤ m := by dsimp [m, L] at *; linarith
    have hm_le_bδ : m ≤ b - δ := by dsimp [m, L] at *; linarith
    have haδ_le_bδ : a + δ ≤ b - δ := haδ_le_m.trans hm_le_bδ
    have hi1 : IntervalIntegrable (fun t => deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) volume a (a + δ) :=
      hosc_int.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]; exact Icc_subset_Icc_right (by linarith))
    have hi2 : IntervalIntegrable (fun t => deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) volume (a + δ) (b - δ) :=
      hosc_int.mono_set (by rw [uIcc_of_le haδ_le_bδ, uIcc_of_le hab.le]; exact Icc_subset_Icc (by linarith) (by linarith))
    have hi3 : IntervalIntegrable (fun t => deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) volume (b - δ) b :=
      hosc_int.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]; exact Icc_subset_Icc_left (by linarith))
    have hsplit : (∫ t in a..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) =
        (∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) +
        (∫ t in (a + δ)..(b - δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) +
        (∫ t in (b - δ)..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hδ_rpow : δ ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [δ]; rw [Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    have hδ_neg_rpow : δ ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp [δ]; rw [Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv]
    -- Piece 1: `[a, a + δ]`, direct bound `≤ 2 K n^{-1/2}`
    have hP1 : ‖∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ ≤
        2 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hdom1 : IntervalIntegrable (fun t => K * (t - a) ^ (-(1 / 2 : ℝ))) volume a (a + δ) :=
        (intervalIntegrable_sub_rpow_neg_half a a (a + δ)).const_mul K
      calc ‖∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖
          ≤ ∫ t in a..(a + δ), ‖deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in a..(a + δ), K * (t - a) ^ (-(1 / 2 : ℝ)) := by
            refine intervalIntegral.integral_mono_ae_restrict (by linarith) hi1.norm hdom1 ?_
            filter_upwards [ae_Ioo_of_Icc] with t ht
            rw [norm_mul, norm_exp_I_nat_real, mul_one]
            have hmin : min (t - a) (b - t) = t - a :=
              min_eq_left (by dsimp [m] at haδ_le_m; linarith [ht.2])
            rw [← hmin]
            exact hbd1 t ⟨ht.1, ht.2.trans_le (haδ_le_m.trans hmb.le)⟩
        _ = K * ∫ t in a..(a + δ), (t - a) ^ (-(1 / 2 : ℝ)) :=
            intervalIntegral.integral_const_mul _ _
        _ = K * (2 * (a + δ - a) ^ (1 / 2 : ℝ)) := by rw [integral_sub_rpow_neg_half a (a + δ)]
        _ = 2 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [add_sub_cancel_left, hδ_rpow]; ring
    -- Piece 3: `[b - δ, b]`, direct bound `≤ 2 K n^{-1/2}`
    have hP3 : ‖∫ t in (b - δ)..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ ≤
        2 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hdom3 : IntervalIntegrable (fun t => K * (b - t) ^ (-(1 / 2 : ℝ))) volume (b - δ) b :=
        (intervalIntegrable_sub_right_rpow_neg_half b (b - δ) b).const_mul K
      calc ‖∫ t in (b - δ)..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖
          ≤ ∫ t in (b - δ)..b, ‖deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (b - δ)..b, K * (b - t) ^ (-(1 / 2 : ℝ)) := by
            refine intervalIntegral.integral_mono_ae_restrict (by linarith) hi3.norm hdom3 ?_
            filter_upwards [ae_Ioo_of_Icc] with t ht
            rw [norm_mul, norm_exp_I_nat_real, mul_one]
            have hmin : min (t - a) (b - t) = b - t :=
              min_eq_right (by dsimp [m] at hm_le_bδ; linarith [ht.1])
            rw [← hmin]
            exact hbd1 t ⟨(ham.trans_le hm_le_bδ).trans ht.1, ht.2⟩
        _ = K * ∫ t in (b - δ)..b, (b - t) ^ (-(1 / 2 : ℝ)) :=
            intervalIntegral.integral_const_mul _ _
        _ = K * (2 * (b - (b - δ)) ^ (1 / 2 : ℝ)) := by rw [integral_sub_right_rpow_neg_half (b - δ) b]
        _ = 2 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [sub_sub_cancel, hδ_rpow]; ring
    -- Piece 2: `[a + δ, b - δ]`, second integration by parts
    have hP2 : ‖∫ t in (a + δ)..(b - δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ ≤
        6 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hsub_in : ∀ t ∈ Icc (a + δ) (b - δ), t ∈ Ioo a b := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hu : ∀ t ∈ uIcc (a + δ) (b - δ), HasDerivAt (deriv F₀) (deriv (deriv F₀) t) t := by
        intro t ht
        rw [uIcc_of_le haδ_le_bδ] at ht
        exact (hdiff2 t (hsub_in t ht)).hasDerivAt
      have hv : ∀ t ∈ uIcc (a + δ) (b - δ),
          HasDerivAt (fun x : ℝ => (I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (x : ℂ)))
            (exp (I * (n : ℂ) * (t : ℂ))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => (I * (n : ℂ)) * (x : ℂ)) (I * (n : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * (n : ℂ))
        have hne : I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn_pos.ne')
        convert (h1.cexp.const_mul (I * (n : ℂ))⁻¹) using 1
        field_simp [hne]
      have hu'_int : IntervalIntegrable (deriv (deriv F₀)) volume (a + δ) (b - δ) := by
        refine (intervalIntegrable_const (c := K * δ ^ (-(3 / 2 : ℝ)))).mono_fun'
          (measurable_deriv (deriv F₀)).aestronglyMeasurable ?_
        rw [uIoc_of_le haδ_le_bδ]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hmin_ge : δ ≤ min (t - a) (b - t) := le_min (by linarith [ht.1]) (by linarith [ht.2])
        have hpow_le : (min (t - a) (b - t)) ^ (-(3 / 2 : ℝ)) ≤ δ ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos hmin_ge (by norm_num)
        exact (hbd2 t (hsub_in t (Ioc_subset_Icc_self ht))).trans
          (mul_le_mul_of_nonneg_left hpow_le hK)
      have hv'_int : IntervalIntegrable (fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ)))
          volume (a + δ) (b - δ) :=
        (by fun_prop : Continuous fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ))).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
      rw [hibp]
      have hbdry_hi : ‖deriv F₀ (b - δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((b - δ : ℝ) : ℂ)))‖ ≤
          K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_I, one_mul, Complex.norm_natCast,
          norm_exp_I_nat_real, mul_one]
        have hmin : min ((b - δ) - a) (b - (b - δ)) = δ := by
          rw [sub_sub_cancel]; exact min_eq_right (by dsimp [L] at *; linarith)
        have h1 := hbd1 (b - δ) (hsub_in (b - δ) ⟨haδ_le_bδ, le_rfl⟩)
        rw [hmin, hδ_neg_rpow] at h1
        calc ‖deriv F₀ (b - δ)‖ * (n : ℝ)⁻¹
            ≤ (K * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
          _ = K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      have hbdry_lo : ‖deriv F₀ (a + δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((a + δ : ℝ) : ℂ)))‖ ≤
          K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_I, one_mul, Complex.norm_natCast,
          norm_exp_I_nat_real, mul_one]
        have hmin : min ((a + δ) - a) (b - (a + δ)) = δ := by
          rw [add_sub_cancel_left]; exact min_eq_left (by dsimp [L] at *; linarith)
        have h1 := hbd1 (a + δ) (hsub_in (a + δ) ⟨le_rfl, haδ_le_bδ⟩)
        rw [hmin, hδ_neg_rpow] at h1
        calc ‖deriv F₀ (a + δ)‖ * (n : ℝ)⁻¹
            ≤ (K * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = K * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
          _ = K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      -- Second derivative integral split at midpoint `m`
      have hu'e_int : IntervalIntegrable
          (fun t => deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ))))
          volume (a + δ) (b - δ) :=
        hu'_int.mul_continuousOn (by fun_prop : Continuous fun t : ℝ =>
          (I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ))).continuousOn
      have h2_l_int : IntervalIntegrable (fun t => ‖deriv (deriv F₀) t‖) volume (a + δ) m :=
        hu'_int.norm.mono_set (by rw [uIcc_of_le haδ_le_m, uIcc_of_le haδ_le_bδ]; exact Icc_subset_Icc_right hm_le_bδ)
      have h2_r_int : IntervalIntegrable (fun t => ‖deriv (deriv F₀) t‖) volume m (b - δ) :=
        hu'_int.norm.mono_set (by rw [uIcc_of_le hm_le_bδ, uIcc_of_le haδ_le_bδ]; exact Icc_subset_Icc_left haδ_le_m)
      have hdom2_l : IntervalIntegrable (fun t => K * (t - a) ^ (-(3 / 2 : ℝ))) volume (a + δ) m := by
        refine (ContinuousOn.intervalIntegrable_of_Icc haδ_le_m ?_)
        refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) ?_)
        intro t ht; left; linarith [ht.1]
      have hdom2_r : IntervalIntegrable (fun t => K * (b - t) ^ (-(3 / 2 : ℝ))) volume m (b - δ) := by
        refine (ContinuousOn.intervalIntegrable_of_Icc hm_le_bδ ?_)
        refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_)
        intro t ht; left; linarith [ht.2]
      have hint2_l : (∫ t in (a + δ)..m, ‖deriv (deriv F₀) t‖) ≤ 2 * K * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc ∫ t in (a + δ)..m, ‖deriv (deriv F₀) t‖
            ≤ ∫ t in (a + δ)..m, K * (t - a) ^ (-(3 / 2 : ℝ)) := by
              refine intervalIntegral.integral_mono_on haδ_le_m h2_l_int hdom2_l fun t ht => ?_
              have hmin : min (t - a) (b - t) = t - a := min_eq_left (by dsimp [m] at ht; linarith [ht.2])
              rw [← hmin]
              exact hbd2 t ⟨by linarith [ht.1], ht.2.trans_lt hmb⟩
          _ = K * ∫ t in (a + δ)..m, (t - a) ^ (-(3 / 2 : ℝ)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ K * (2 * (a + δ - a) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (integral_sub_rpow_neg_three_halves_le (by linarith) haδ_le_m) hK
          _ = 2 * K * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [add_sub_cancel_left, hδ_neg_rpow]; ring
      have hint2_r : (∫ t in m..(b - δ), ‖deriv (deriv F₀) t‖) ≤ 2 * K * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc ∫ t in m..(b - δ), ‖deriv (deriv F₀) t‖
            ≤ ∫ t in m..(b - δ), K * (b - t) ^ (-(3 / 2 : ℝ)) := by
              refine intervalIntegral.integral_mono_on hm_le_bδ h2_r_int hdom2_r fun t ht => ?_
              have hmin : min (t - a) (b - t) = b - t := min_eq_right (by dsimp [m] at ht; linarith [ht.1])
              rw [← hmin]
              exact hbd2 t ⟨ham.trans_le ht.1, by linarith [ht.2]⟩
          _ = K * ∫ t in m..(b - δ), (b - t) ^ (-(3 / 2 : ℝ)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ K * (2 * (b - (b - δ)) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (integral_sub_right_rpow_neg_three_halves_le hm_le_bδ (by linarith)) hK
          _ = 2 * K * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [sub_sub_cancel, hδ_neg_rpow]; ring
      have hint2_bd : ‖∫ t in (a + δ)..(b - δ),
            deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖ ≤
          4 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hnorm_eq : ∀ t : ℝ,
            ‖deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖ =
              (n : ℝ)⁻¹ * ‖deriv (deriv F₀) t‖ := by
          intro t
          rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_I, one_mul, Complex.norm_natCast,
            norm_exp_I_nat_real, mul_one, mul_comm]
        calc ‖∫ t in (a + δ)..(b - δ),
                deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖
            ≤ ∫ t in (a + δ)..(b - δ),
                ‖deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖ :=
              intervalIntegral.norm_integral_le_integral_norm haδ_le_bδ
          _ = (n : ℝ)⁻¹ * ∫ t in (a + δ)..(b - δ), ‖deriv (deriv F₀) t‖ := by
              simp_rw [hnorm_eq]; rw [intervalIntegral.integral_const_mul]
          _ = (n : ℝ)⁻¹ * ((∫ t in (a + δ)..m, ‖deriv (deriv F₀) t‖) +
                ∫ t in m..(b - δ), ‖deriv (deriv F₀) t‖) := by
              rw [intervalIntegral.integral_add_adjacent_intervals h2_l_int h2_r_int]
          _ ≤ (n : ℝ)⁻¹ * (2 * K * (n : ℝ) ^ (1 / 2 : ℝ) + 2 * K * (n : ℝ) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = 4 * K * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
          _ = 4 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      calc ‖deriv F₀ (b - δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((b - δ : ℝ) : ℂ))) -
              deriv F₀ (a + δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((a + δ : ℝ) : ℂ))) -
              ∫ t in (a + δ)..(b - δ),
                deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖
          ≤ ‖deriv F₀ (b - δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((b - δ : ℝ) : ℂ))) -
              deriv F₀ (a + δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((a + δ : ℝ) : ℂ)))‖ +
            ‖∫ t in (a + δ)..(b - δ),
              deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖ := norm_sub_le _ _
        _ ≤ ‖deriv F₀ (b - δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((b - δ : ℝ) : ℂ)))‖ +
            ‖deriv F₀ (a + δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((a + δ : ℝ) : ℂ)))‖ +
            ‖∫ t in (a + δ)..(b - δ),
              deriv (deriv F₀) t * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * (t : ℂ)))‖ := by
            linarith [norm_sub_le
              (deriv F₀ (b - δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((b - δ : ℝ) : ℂ))))
              (deriv F₀ (a + δ) * ((I * (n : ℂ))⁻¹ * exp (I * (n : ℂ) * ((a + δ : ℝ) : ℂ))))]
        _ ≤ K * (n : ℝ) ^ (-(1 / 2 : ℝ)) + K * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            4 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
        _ = 6 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    rw [hsplit]
    calc ‖(∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) +
            (∫ t in (a + δ)..(b - δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) +
            (∫ t in (b - δ)..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ)))‖
        ≤ ‖(∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) +
            (∫ t in (a + δ)..(b - δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ)))‖ +
          ‖∫ t in (b - δ)..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ := norm_add_le _ _
      _ ≤ ‖∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ +
          ‖∫ t in (a + δ)..(b - δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ +
          ‖∫ t in (b - δ)..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ := by
          linarith [norm_add_le
            (∫ t in a..(a + δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ)))
            (∫ t in (a + δ)..(b - δ), deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ)))]
      _ ≤ 2 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) + 6 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          2 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      _ = 10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  · -- Small-`n` regime: `L / 4 < 1/n`, i.e. `L * n < 4`, direct `L^1` integral suffices
    push Not at hsmall
    have hLn : L * (n : ℝ) ≤ 4 := by
      have h1 : L / 4 * (n : ℝ) < (n : ℝ)⁻¹ * (n : ℝ) := mul_lt_mul_of_pos_right hsmall hn_pos
      rw [inv_mul_cancel₀ hn_pos.ne'] at h1
      linarith
    have hsqrt : (L / 2) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : L / 2 ≤ 4 * (n : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : L ≤ 4 * (n : ℝ)⁻¹ := by
          rw [le_mul_inv_iff₀ hn_pos]; exact hLn
        linarith
      have h2 : (L / 2) ^ (1 / 2 : ℝ) ≤ (4 * (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (4 * (n : ℝ)⁻¹) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hn_pos.le,
          Real.rpow_neg hn_pos.le]
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h4]
      exact h2.trans_eq h3
    have hL1_l : (∫ t in a..m, ‖deriv F₀ t‖) ≤ 2 * K * (L / 2) ^ (1 / 2 : ℝ) := by
      calc ∫ t in a..m, ‖deriv F₀ t‖
          ≤ ∫ t in a..m, K * (t - a) ^ (-(1 / 2 : ℝ)) := by
            refine intervalIntegral.integral_mono_ae_restrict ham.le hint_l.norm hdom_l ?_
            filter_upwards [ae_Ioo_of_Icc] with t ht
            have hmin : min (t - a) (b - t) = t - a := min_eq_left (by dsimp [m] at ht; linarith [ht.2])
            rw [← hmin]
            exact hbd1 t ⟨ht.1, ht.2.trans hmb⟩
        _ = K * ∫ t in a..m, (t - a) ^ (-(1 / 2 : ℝ)) := intervalIntegral.integral_const_mul _ _
        _ = K * (2 * (m - a) ^ (1 / 2 : ℝ)) := by rw [integral_sub_rpow_neg_half a m]
        _ = 2 * K * (L / 2) ^ (1 / 2 : ℝ) := by
            rw [show m - a = L / 2 by dsimp [m, L]; ring]; ring
    have hL1_r : (∫ t in m..b, ‖deriv F₀ t‖) ≤ 2 * K * (L / 2) ^ (1 / 2 : ℝ) := by
      calc ∫ t in m..b, ‖deriv F₀ t‖
          ≤ ∫ t in m..b, K * (b - t) ^ (-(1 / 2 : ℝ)) := by
            refine intervalIntegral.integral_mono_ae_restrict hmb.le hint_r.norm hdom_r ?_
            filter_upwards [ae_Ioo_of_Icc] with t ht
            have hmin : min (t - a) (b - t) = b - t := min_eq_right (by dsimp [m] at ht; linarith [ht.1])
            rw [← hmin]
            exact hbd1 t ⟨ham.trans ht.1, ht.2⟩
        _ = K * ∫ t in m..b, (b - t) ^ (-(1 / 2 : ℝ)) := intervalIntegral.integral_const_mul _ _
        _ = K * (2 * (b - m) ^ (1 / 2 : ℝ)) := by rw [integral_sub_right_rpow_neg_half m b]
        _ = 2 * K * (L / 2) ^ (1 / 2 : ℝ) := by
            rw [show b - m = L / 2 by dsimp [m, L]; ring]; ring
    calc ‖∫ t in a..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖
        ≤ ∫ t in a..b, ‖deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab.le
      _ = ∫ t in a..b, ‖deriv F₀ t‖ := by
          refine intervalIntegral.integral_congr fun t _ => by rw [norm_mul, norm_exp_I_nat_real, mul_one]
      _ = (∫ t in a..m, ‖deriv F₀ t‖) + ∫ t in m..b, ‖deriv F₀ t‖ := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint_l.norm hint_r.norm]
      _ ≤ 2 * K * (L / 2) ^ (1 / 2 : ℝ) + 2 * K * (L / 2) ^ (1 / 2 : ℝ) := add_le_add hL1_l hL1_r
      _ = 4 * K * (L / 2) ^ (1 / 2 : ℝ) := by ring
      _ ≤ 4 * K * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 8 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have : 0 ≤ K * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_nonneg hK (Real.rpow_nonneg hn_pos.le _)
          linarith

/-- Induction over finitely many interior edge points `S` assembling `oscillatory_deriv_bound_Icc`. -/
private lemma oscillatory_deriv_bound_piecewise {S : Finset ℝ} (hS : S.Nonempty)
    {K : ℝ} (hK : 0 ≤ K) {F₀ : ℝ → ℂ} :
    ∀ k : ℕ, ∀ a b : ℝ, a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card ≤ k →
      (∀ t ∈ Ioo a b, t ∉ S → DifferentiableAt ℝ (deriv F₀) t) →
      (∀ t ∈ Ioo a b, t ∉ S → ‖deriv F₀ t‖ ≤ K * (edgeDist S hS t) ^ (-(1 / 2 : ℝ))) →
      (∀ t ∈ Ioo a b, t ∉ S → ‖deriv (deriv F₀) t‖ ≤ K * (edgeDist S hS t) ^ (-(3 / 2 : ℝ))) →
      IntervalIntegrable (deriv F₀) volume a b ∧
      ∀ n : ℕ, 1 ≤ n →
        ‖∫ t in a..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ ≤
          ((k : ℝ) + 1) * (10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro k
  induction k with
  | zero =>
    intro a b hab hcard hdiff2 hbd1 hbd2
    rcases hab.eq_or_lt with rfl | hlt
    · refine ⟨IntervalIntegrable.refl, fun n hn => ?_⟩
      simp only [intervalIntegral.integral_same, norm_zero, Nat.cast_zero, zero_add, one_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
    · have hemp : S.filter (fun x => a < x ∧ x < b) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hnotS : ∀ t ∈ Ioo a b, t ∉ S := fun t ht hmem => by
        have : t ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hmem, ht.1, ht.2⟩
        rw [hemp] at this
        exact Finset.notMem_empty _ this
      have hdist_ge : ∀ t ∈ Ioo a b, min (t - a) (b - t) ≤ edgeDist S hS t := by
        intro t ht
        refine le_edgeDist hS fun s hs => ?_
        have hs_not : ¬(a < s ∧ s < b) := fun h => by
          have : s ∈ S.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hs, h.1, h.2⟩
          rw [hemp] at this
          exact Finset.notMem_empty _ this
        by_cases hsa : s ≤ a
        · exact (min_le_left _ _).trans (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith)
        · push Not at hsa
          have hsb : b ≤ s := by
            by_contra hlt'
            push Not at hlt'
            exact hs_not ⟨hsa, hlt'⟩
          exact (min_le_right _ _).trans (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith)
      have hmin_pos : ∀ t ∈ Ioo a b, 0 < min (t - a) (b - t) := fun t ht =>
        lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      obtain ⟨hint, hbd⟩ := oscillatory_deriv_bound_Icc hlt hK
        (fun t ht => hdiff2 t ht (hnotS t ht))
        (fun t ht => (hbd1 t ht (hnotS t ht)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (hmin_pos t ht) (hdist_ge t ht) (by norm_num)) hK))
        (fun t ht => (hbd2 t ht (hnotS t ht)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (hmin_pos t ht) (hdist_ge t ht) (by norm_num)) hK))
      exact ⟨hint, fun n hn => by simpa using hbd n hn⟩
  | succ k ih =>
    intro a b hab hcard hdiff2 hbd1 hbd2
    by_cases hne : (S.filter (fun x => a < x ∧ x < b)).Nonempty
    · let m := (S.filter (fun x => a < x ∧ x < b)).min' hne
      have hm_mem : m ∈ S.filter (fun x => a < x ∧ x < b) := Finset.min'_mem _ hne
      have hm_lt : a < m ∧ m < b := (Finset.mem_filter.mp hm_mem).2
      have hemp_l : (S.filter (fun x => a < x ∧ x < m)).card ≤ 0 := by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxS, hax, hxm⟩ := Finset.mem_filter.mp hx
        have hx_in : x ∈ S.filter (fun y => a < y ∧ y < b) :=
          Finset.mem_filter.mpr ⟨hxS, hax, hxm.trans hm_lt.2⟩
        exact not_le_of_gt hxm (Finset.min'_le _ x hx_in)
      have hsub_r : S.filter (fun x => m < x ∧ x < b) ⊂ S.filter (fun x => a < x ∧ x < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · obtain ⟨hxS, hmx, hxb⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxS, hm_lt.1.trans hmx, hxb⟩
        · have : m ∈ S.filter (fun x => m < x ∧ x < b) := heq ▸ hm_mem
          exact lt_irrefl m (Finset.mem_filter.mp this).2.1
      have hcard_r : (S.filter (fun x => m < x ∧ x < b)).card ≤ k :=
        Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub_r).trans_le hcard)
      -- Left piece `[a, m]` has 0 interior edges
      obtain ⟨hint_l, hbd_l⟩ := by
        have hnotS_l : ∀ t ∈ Ioo a m, t ∉ S := fun t ht hmem => by
          have : t ∈ S.filter (fun x => a < x ∧ x < m) := Finset.mem_filter.mpr ⟨hmem, ht.1, ht.2⟩
          have he := Finset.card_eq_zero.mp (Nat.le_zero.mp hemp_l)
          rw [he] at this; exact Finset.notMem_empty _ this
        have hdist_ge : ∀ t ∈ Ioo a m, min (t - a) (m - t) ≤ edgeDist S hS t := by
          intro t ht
          refine le_edgeDist hS fun s hs => ?_
          have hs_not : ¬(a < s ∧ s < m) := fun h => by
            have : s ∈ S.filter (fun x => a < x ∧ x < m) := Finset.mem_filter.mpr ⟨hs, h.1, h.2⟩
            have he := Finset.card_eq_zero.mp (Nat.le_zero.mp hemp_l)
            rw [he] at this; exact Finset.notMem_empty _ this
          by_cases hsa : s ≤ a
          · exact (min_le_left _ _).trans (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith)
          · push Not at hsa
            have hsm : m ≤ s := by
              by_contra hlt'; push Not at hlt'; exact hs_not ⟨hsa, hlt'⟩
            exact (min_le_right _ _).trans (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith)
        have hmin_pos : ∀ t ∈ Ioo a m, 0 < min (t - a) (m - t) := fun t ht =>
          lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
        exact oscillatory_deriv_bound_Icc hm_lt.1 hK
          (fun t ht => hdiff2 t ⟨ht.1, ht.2.trans hm_lt.2⟩ (hnotS_l t ht))
          (fun t ht => (hbd1 t ⟨ht.1, ht.2.trans hm_lt.2⟩ (hnotS_l t ht)).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (hmin_pos t ht) (hdist_ge t ht) (by norm_num)) hK))
          (fun t ht => (hbd2 t ⟨ht.1, ht.2.trans hm_lt.2⟩ (hnotS_l t ht)).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (hmin_pos t ht) (hdist_ge t ht) (by norm_num)) hK))
      -- Right piece `[m, b]` by IH
      obtain ⟨hint_r, hbd_r⟩ := ih m b hm_lt.2.le hcard_r
        (fun t ht => hdiff2 t ⟨hm_lt.1.trans ht.1, ht.2⟩)
        (fun t ht => hbd1 t ⟨hm_lt.1.trans ht.1, ht.2⟩)
        (fun t ht => hbd2 t ⟨hm_lt.1.trans ht.1, ht.2⟩)
      refine ⟨hint_l.trans hint_r, fun n hn => ?_⟩
      have hl_osc : IntervalIntegrable (fun t => deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) volume a m :=
        hint_l.mul_continuousOn (by fun_prop : Continuous fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ))).continuousOn
      have hr_osc : IntervalIntegrable (fun t => deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) volume m b :=
        hint_r.mul_continuousOn (by fun_prop : Continuous fun t : ℝ => exp (I * (n : ℂ) * (t : ℂ))).continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals hl_osc hr_osc]
      calc ‖(∫ t in a..m, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))) +
              ∫ t in m..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖
          ≤ ‖∫ t in a..m, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ +
            ‖∫ t in m..b, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ := norm_add_le _ _
        _ ≤ 10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            ((k : ℝ) + 1) * (10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            add_le_add (hbd_l n hn) (hbd_r n hn)
        _ = (((k + 1 : ℕ) : ℝ) + 1) * (10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            push_cast; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : (S.filter (fun x => a < x ∧ x < b)).card ≤ k := by
        rw [hne, Finset.card_empty]; exact Nat.zero_le k
      obtain ⟨hint, hbd⟩ := ih a b hab hcard0 hdiff2 hbd1 hbd2
      refine ⟨hint, fun n hn => (hbd n hn).trans ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hnn : 0 ≤ 10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _)
      have hkle : ((k : ℝ) + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right hkle hnn

/-- **Critical Fourier coefficient decay `|(F₀)_n| = O(n^{-3/2})` (Paper p. 4, paragraph 2)**:
Given a `2π`-periodic continuous function `F₀` that is twice differentiable outside a finite set
`S` of folded edges and satisfies `‖F₀'(t)‖ ≤ K r^{-1/2}` and `‖F₀''(t)‖ ≤ K r^{-3/2}` at distance
`r = edgeDist S hS t` from `S`, there exists `C ≥ 0` such that for all `n ≥ 1`,
`‖c_n(F₀)‖ ≤ C * n^{-3/2}`. -/
theorem critical_fourierCoeff_decay {F₀ : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (S : Finset ℝ) (hS : S.Nonempty)
    (hper : Function.Periodic F₀ (2 * π))
    (hcont : ContinuousOn F₀ (Icc (-π) π))
    (hdiff1 : ∀ t ∈ Ioo (-π) π, t ∉ S → DifferentiableAt ℝ F₀ t)
    (hdiff2 : ∀ t ∈ Ioo (-π) π, t ∉ S → DifferentiableAt ℝ (deriv F₀) t)
    (hbd1 : ∀ t ∈ Ioo (-π) π, t ∉ S → ‖deriv F₀ t‖ ≤ K * (edgeDist S hS t) ^ (-(1 / 2 : ℝ)))
    (hbd2 : ∀ t ∈ Ioo (-π) π, t ∉ S → ‖deriv (deriv F₀) t‖ ≤ K * (edgeDist S hS t) ^ (-(3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖fourierCoeffNeg F₀ n‖ ≤ C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let k : ℕ := (S.filter (fun x => -π < x ∧ x < π)).card
  obtain ⟨hint, hbd⟩ := oscillatory_deriv_bound_piecewise hS hK k (-π) π neg_pi_lt_pi.le le_rfl
    hdiff2 hbd1 hbd2
  have hper_eq : F₀ (-π) = F₀ π := by
    have := hper (-π)
    simpa [show (-π : ℝ) + 2 * π = π by ring] using this.symm
  have hftc := ftc_prefix_of_piecewise_deriv neg_pi_lt_pi.le S hcont hdiff1 hint
  refine ⟨(((k : ℝ) + 1) * (10 * K)) / (2 * π), fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  -- Step 1: One integration by parts gives `n * c_n(F₀) = c_n(i F₀')`
  have hibp := fourierCoeffNeg_I_deriv hper_eq hint hftc (n : ℤ)
  rw [Int.cast_natCast] at hibp
  have hcn : fourierCoeffNeg F₀ n = (n : ℂ)⁻¹ * fourierCoeffNeg (fun t => I * deriv F₀ t) n := by
    rw [hibp]
    field_simp [hn_ne]
  rw [hcn, norm_mul, norm_inv, Complex.norm_natCast]
  have hcf_norm : ‖fourierCoeffNeg (fun t => I * deriv F₀ t) n‖ =
      (2 * π)⁻¹ * ‖∫ t in (-π)..π, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖ := by
    unfold fourierCoeffNeg
    have hrw : (∫ t in (-π)..π, (I * deriv F₀ t) * exp (I * (n : ℂ) * (t : ℂ))) =
        I * ∫ t in (-π)..π, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    simp only [Int.cast_natCast, hrw, norm_mul, norm_inv, norm_I, one_mul,
      show ‖(2 * π : ℂ)‖ = 2 * π by
        rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]]
  rw [hcf_norm]
  calc (n : ℝ)⁻¹ * ((2 * π)⁻¹ * ‖∫ t in (-π)..π, deriv F₀ t * exp (I * (n : ℂ) * (t : ℂ))‖)
      ≤ (n : ℝ)⁻¹ * ((2 * π)⁻¹ * (((k : ℝ) + 1) * (10 * K * (n : ℝ) ^ (-(1 / 2 : ℝ))))) := by
        gcongr
        exact hbd n hn
    _ = (((k : ℝ) + 1) * (10 * K)) / (2 * π) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.rpow_neg_one]; ring
    _ = (((k : ℝ) + 1) * (10 * K)) / (2 * π) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 2; norm_num

end QD
