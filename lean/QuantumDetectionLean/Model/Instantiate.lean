module

public import QuantumDetectionLean.Model.Resolvent
public import QuantumDetectionLean.Upstream
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate Real BigOperators

namespace QD.Model

/-!
# Instantiation of `QD.Channels` and `QD.Separated` from the explicit channel sums

For any collision threshold `A = p * π` (`p ≥ 1`) and source distance `L ≥ 1`, we construct:
1. A general bivariate holomorphic-series analyticity theorem (`analyticAt_tsum_prod`) via
   iterated Cauchy integral formulas on a polydisk.
2. Explicit analytic continuations `Dreg`, `Nreg` of the separated-channel sums, proving
   `ad`, `an`, `d0`, `n0`, `reflection` to instantiate `QD.Channels`.
3. The full boundary denominator and numerator `(e, t) ↦ D_a(A + e, A + t)` and
   `(e, t) ↦ N_L(A + e, L, A + t)`, proving `denAnalytic`, `numAnalytic`, `lower` to
   instantiate `QD.Separated`.
-/

section BivariateAnalytic

/-- Monomial multilinear map `(v_0, ..., v_{d-1}) ↦ (∏_{i < m} v_i.1) * (∏_{i ≥ m} v_i.2)`. -/
def monoML (d m : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin d => ℂ × ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ d ℂ).compContinuousLinearMap
    (fun i : Fin d => if i.1 < m then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma monoML_apply_const (d m : ℕ) (hm : m ≤ d) (h : ℂ × ℂ) :
    monoML d m (fun _ => h) = h.1 ^ m * h.2 ^ (d - m) := by
  unfold monoML
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  have hprod : (List.ofFn (fun i : Fin d =>
      (if i.1 < m then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ) h)).prod =
      ∏ i : Fin d, (if i.1 < m then h.1 else h.2) := by
    rw [Fin.prod_ofFn]
    congr 1
    ext i
    split_ifs <;> rfl
  rw [hprod]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter (fun i : Fin d => i.1 < m)).card = m := by
    have hbij : (Finset.univ.filter (fun i : Fin d => i.1 < m)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, lt_of_lt_of_le hk hm⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hcard2 : (Finset.univ.filter (fun i : Fin d => ¬ i.1 < m)).card = d - m := by
    have hbij : (Finset.univ.filter (fun i : Fin d => ¬ i.1 < m)).card = (Finset.range (d - m)).card := by
      refine Finset.card_bij (fun i _ => i.1 - m) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        rw [Finset.mem_range]; omega
      · intro a ha b hb h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨m + k, by omega⟩, by simp, by dsimp only; omega⟩
    rw [hbij, Finset.card_range]
  rw [hcard1, hcard2]

lemma norm_monoML_le_one (d m : ℕ) : ‖monoML d m‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one (fun v => ?_)
  rw [one_mul]
  unfold monoML
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  have hprod : (List.ofFn (fun i : Fin d =>
      (if i.1 < m then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ) (v i))).prod =
      ∏ i : Fin d, (if i.1 < m then (v i).1 else (v i).2) := by
    rw [Fin.prod_ofFn]
    congr 1
    ext i
    split_ifs <;> rfl
  rw [hprod, norm_prod]
  gcongr with i _
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Formal multilinear series associated to bivariate Taylor coefficients `c : ℕ × ℕ → ℂ`. -/
def bivarSeries (c : ℕ × ℕ → ℂ) : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ :=
  fun d => ∑ m ∈ Finset.range (d + 1), c (m, d - m) • monoML d m

lemma bivarSeries_apply_const (c : ℕ × ℕ → ℂ) (d : ℕ) (h : ℂ × ℂ) :
    bivarSeries c d (fun _ => h) =
      ∑ m ∈ Finset.range (d + 1), c (m, d - m) * h.1 ^ m * h.2 ^ (d - m) := by
  unfold bivarSeries
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  rw [monoML_apply_const d m (by omega) h, mul_assoc]

lemma norm_bivarSeries_le {c : ℕ × ℕ → ℂ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hc : ∀ m n : ℕ, ‖c (m, n)‖ ≤ B * R⁻¹ ^ (m + n)) (d : ℕ) :
    ‖bivarSeries c d‖ ≤ (d + 1 : ℝ) * B * R⁻¹ ^ d := by
  unfold bivarSeries
  calc ‖∑ m ∈ Finset.range (d + 1), c (m, d - m) • monoML d m‖
      ≤ ∑ m ∈ Finset.range (d + 1), ‖c (m, d - m) • monoML d m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range (d + 1), B * R⁻¹ ^ d := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [Finset.mem_range] at hm
        rw [norm_smul]
        have hadd : m + (d - m) = d := by omega
        calc ‖c (m, d - m)‖ * ‖monoML d m‖
            ≤ ‖c (m, d - m)‖ * 1 := mul_le_mul_of_nonneg_left (norm_monoML_le_one d m) (norm_nonneg _)
          _ = ‖c (m, d - m)‖ := mul_one _
          _ ≤ B * R⁻¹ ^ (m + (d - m)) := hc m (d - m)
          _ = B * R⁻¹ ^ d := by rw [hadd]
    _ = (d + 1 : ℝ) * B * R⁻¹ ^ d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

lemma nat_add_one_le_two_pow_succ (d : ℕ) : (d + 1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    rw [pow_succ]
    linarith

lemma bivarSeries_radius_ge {c : ℕ × ℕ → ℂ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hc : ∀ m n : ℕ, ‖c (m, n)‖ ≤ B * R⁻¹ ^ (m + n)) :
    ENNReal.ofReal (R / 2) ≤ (bivarSeries c).radius := by
  set r : NNReal := ⟨R / 2, by positivity⟩
  have hr_eq : ENNReal.ofReal (R / 2) = (r : ENNReal) := by
    rw [ENNReal.ofReal]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [hr_eq]
  refine FormalMultilinearSeries.le_radius_of_bound (bivarSeries c) (2 * B) (fun d => ?_)
  have h1 := norm_bivarSeries_le hB hR hc d
  have hr_val : (r : ℝ) = R / 2 := rfl
  rw [hr_val]
  calc ‖bivarSeries c d‖ * (R / 2) ^ d
      ≤ ((d + 1 : ℝ) * B * R⁻¹ ^ d) * (R / 2) ^ d :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (d + 1 : ℝ) * (2 : ℝ)⁻¹ ^ d * B := by
        have hRne : R ≠ 0 := hR.ne'
        rw [div_pow, inv_pow, inv_pow]
        field_simp [hRne]
    _ ≤ (2 : ℝ) ^ (d + 1) * (2 : ℝ)⁻¹ ^ d * B := by
        have hle := nat_add_one_le_two_pow_succ d
        gcongr
    _ = 2 * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ d * B := by
        rw [pow_succ, mul_pow]; ring
    _ = 2 * B := by norm_num

/-- Parameterized Cauchy integral formula on `circleMap c R θ` for `w ∈ ball c R`. -/
lemma cauchy_param_integral {R : ℝ} (hR : 0 < R) {c w : ℂ} (hw : w ∈ Metric.ball c R)
    {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall c R))
    (hd : ∀ z ∈ Metric.ball c R, DifferentiableAt ℂ f z) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (circleMap c R θ) * (1 - (w - c) / (R * Complex.exp (θ * Complex.I)))⁻¹ = f w := by
  have hci := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) Set.countable_empty hw hc (by simpa using hd)
  rw [← hci]
  unfold circleIntegral
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  rw [deriv_circleMap]
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have hcm0 : circleMap 0 R θ = R * Complex.exp (θ * Complex.I) := by simp [circleMap]
  rw [hcm0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hden : circleMap c R θ - w ≠ 0 := by
    intro h0
    have h1 : circleMap c R θ = w := sub_eq_zero.mp h0
    have hdist : dist w c = R := by
      rw [← h1]
      simp [circleMap, dist_eq_norm, abs_of_pos hR]
    have hlt : dist w c < R := Metric.mem_ball.mp hw
    linarith
  have hcm : circleMap c R θ - w = R * Complex.exp (θ * Complex.I) - (w - c) := by
    simp [circleMap]; ring
  have h1sub : 1 - (w - c) / (R * Complex.exp (θ * Complex.I)) =
      (circleMap c R θ - w) / (R * Complex.exp (θ * Complex.I)) := by
    rw [hcm]
    field_simp [hR0, hexp0]
  rw [h1sub]
  field_simp [hpi, Complex.I_ne_zero, hR0, hexp0, hden]

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, g i x = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hgi := hg i (Finset.mem_insert_self i s)
    have hgs := intervalIntegrable_finset_sum s g a b (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hgi hgs, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]

lemma continuousOn_finset_sum_complex {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℂ) (S : Set α) (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, g i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

lemma continuous_finset_sum_complex {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

/-- Bivariate holomorphic-series analyticity theorem:
If `f_k : ℂ × ℂ → ℂ` are holomorphic on `ball a₀ R × ball t₀ R`, continuous on
`closedBall a₀ R × closedBall t₀ R`, and uniformly bounded on the closed polydisk by a summable
sequence `M k`, then `(a, t) ↦ ∑' k, f_k (a, t)` is complex analytic at `(a₀, t₀)`. -/
theorem analyticAt_tsum_prod {a₀ t₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℕ → ℂ × ℂ → ℂ} {M : ℕ → ℝ} (hMs : Summable M)
    (hcont : ∀ k, ContinuousOn (f k) (Metric.closedBall a₀ R ×ˢ Metric.closedBall t₀ R))
    (hdiff1 : ∀ k t, t ∈ Metric.closedBall t₀ R →
      ∀ a ∈ Metric.ball a₀ R, DifferentiableAt ℂ (fun z => f k (z, t)) a)
    (hdiff2 : ∀ k a, a ∈ Metric.closedBall a₀ R →
      ∀ t ∈ Metric.ball t₀ R, DifferentiableAt ℂ (fun w => f k (a, w)) t)
    (hbd : ∀ k x, x ∈ Metric.closedBall a₀ R ×ˢ Metric.closedBall t₀ R → ‖f k x‖ ≤ M k) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => ∑' k : ℕ, f k x) (a₀, t₀) := by
  let F : ℂ × ℂ → ℂ := fun x => ∑' k : ℕ, f k x
  have hMnn : ∀ k, 0 ≤ M k := fun k =>
    (norm_nonneg _).trans (hbd k (a₀, t₀) ⟨Metric.mem_closedBall_self hR.le, Metric.mem_closedBall_self hR.le⟩)
  set B : ℝ := ∑' k : ℕ, M k
  have hB : 0 ≤ B := tsum_nonneg hMnn
  have hF_bd : ∀ x ∈ Metric.closedBall a₀ R ×ˢ Metric.closedBall t₀ R, ‖F x‖ ≤ B := by
    intro x hx
    have hsn : Summable (fun k => ‖f k x‖) := (Summable.of_norm_bounded hMs (fun k => hbd k x hx)).norm
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun k => hbd k x hx) hMs)
  have hF_cont : ContinuousOn F (Metric.closedBall a₀ R ×ˢ Metric.closedBall t₀ R) := by
    have hunif : TendstoUniformlyOn (fun N x => ∑ k ∈ Finset.range N, f k x) F atTop
        (Metric.closedBall a₀ R ×ˢ Metric.closedBall t₀ R) :=
      tendstoUniformlyOn_tsum_nat hMs (fun k x hx => hbd k x hx)
    refine hunif.continuousOn (Filter.Frequently.of_forall (fun N => ?_))
    exact continuousOn_finset_sum_complex _ _ _ (fun k _ => hcont k)
  let c : ℕ × ℕ → ℂ := fun mn =>
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            F (circleMap a₀ R θ, circleMap t₀ R φ) *
              (R * Complex.exp (θ * Complex.I))⁻¹ ^ mn.1 *
              (R * Complex.exp (φ * Complex.I))⁻¹ ^ mn.2)
  have hcircle_mem : ∀ (z₀ : ℂ) (θ : ℝ), circleMap z₀ R θ ∈ Metric.closedBall z₀ R := by
    intro z₀ θ
    simp [Metric.mem_closedBall, circleMap, dist_eq_norm, abs_of_pos hR]
  have hcircle_cont : ∀ θ : ℝ, Continuous (fun φ : ℝ => F (circleMap a₀ R θ, circleMap t₀ R φ)) := by
    intro θ
    have hmap : Continuous (fun φ : ℝ => (circleMap a₀ R θ, circleMap t₀ R φ)) := by fun_prop
    exact hF_cont.comp_continuous hmap (fun φ => ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩)
  have hRexp_norm : ∀ θ : ℝ, ‖(R * Complex.exp (θ * Complex.I))⁻¹‖ = R⁻¹ := by
    intro θ
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc_bd : ∀ m n : ℕ, ‖c (m, n)‖ ≤ B * R⁻¹ ^ (m + n) := by
    intro m n
    dsimp only [c]
    have hle2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hinner : ∀ θ : ℝ, ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          F (circleMap a₀ R θ, circleMap t₀ R φ) *
            (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
            (R * Complex.exp (φ * Complex.I))⁻¹ ^ n‖ ≤ B * R⁻¹ ^ (m + n) := by
      intro θ
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hint_le : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
          F (circleMap a₀ R θ, circleMap t₀ R φ) *
            (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
            (R * Complex.exp (φ * Complex.I))⁻¹ ^ n‖ ≤
          (B * R⁻¹ ^ (m + n)) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun φ _ => ?_)
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hRexp_norm, hRexp_norm, mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (hF_bd _ ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩) (by positivity)
      rw [sub_zero, abs_of_pos hpi_pos] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * Real.pi), _‖
          ≤ (2 * Real.pi)⁻¹ * ((B * R⁻¹ ^ (m + n)) * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = B * R⁻¹ ^ (m + n) := by field_simp [hpi_pos.ne']
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have houter : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            F (circleMap a₀ R θ, circleMap t₀ R φ) *
              (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
              (R * Complex.exp (φ * Complex.I))⁻¹ ^ n‖ ≤
        (B * R⁻¹ ^ (m + n)) * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => hinner θ)
    rw [sub_zero, abs_of_pos hpi_pos] at houter
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), _‖
        ≤ (2 * Real.pi)⁻¹ * ((B * R⁻¹ ^ (m + n)) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left houter (by positivity)
      _ = B * R⁻¹ ^ (m + n) := by field_simp [hpi_pos.ne']
  -- Build HasFPowerSeriesOnBall on ball of radius R / 2
  have hrad_pos : (0 : ENNReal) < ENNReal.ofReal (R / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hrad_le : ENNReal.ofReal (R / 2) ≤ (bivarSeries c).radius := bivarSeries_radius_ge hB hR hc_bd
  refine ⟨bivarSeries c, ENNReal.ofReal (R / 2), ⟨hrad_le, hrad_pos, ?_⟩⟩
  intro h hh
  have hh_norm : ‖h‖ < R / 2 := by
    rw [Metric.mem_eball, edist_zero_right] at hh
    have := (ENNReal.lt_ofReal_iff_toReal_lt (enorm_ne_top)).mp hh
    simpa [toReal_enorm] using this
  have hu : ‖h.1‖ < R / 2 := lt_of_le_of_lt (le_max_left _ _) hh_norm
  have hv : ‖h.2‖ < R / 2 := lt_of_le_of_lt (le_max_right _ _) hh_norm
  have hq1 : ‖h.1‖ / R < 1 / 2 := by rw [div_lt_iff₀ hR]; linarith
  have hq2 : ‖h.2‖ / R < 1 / 2 := by rw [div_lt_iff₀ hR]; linarith
  have hq1_lt1 : ‖h.1‖ / R < 1 := by linarith
  have hq2_lt1 : ‖h.2‖ / R < 1 := by linarith
  -- Double sum equals iterated Cauchy integral of F
  have hle2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hF_cauchy : F ((a₀, t₀) + h) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (circleMap a₀ R θ, circleMap t₀ R φ) *
                (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
    have hk_cauchy : ∀ k : ℕ, f k ((a₀, t₀) + h) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                f k (circleMap a₀ R θ, circleMap t₀ R φ) *
                  (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                  (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
      intro k
      have ha_mem : a₀ + h.1 ∈ Metric.ball a₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      have ht_mem : t₀ + h.2 ∈ Metric.ball t₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      have ht_cmem : t₀ + h.2 ∈ Metric.closedBall t₀ R := Metric.ball_subset_closedBall ht_mem
      have hstep1 : f k (a₀ + h.1, t₀ + h.2) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              f k (circleMap a₀ R θ, t₀ + h.2) *
                (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ := by
        have hc1 : ContinuousOn (fun z => f k (z, t₀ + h.2)) (Metric.closedBall a₀ R) :=
          (hcont k).comp (Continuous.continuousOn (by fun_prop))
            (fun z hz => ⟨hz, ht_cmem⟩)
        have h1 := cauchy_param_integral hR ha_mem hc1 (hdiff1 k (t₀ + h.2) ht_cmem)
        simpa [add_sub_cancel_left] using h1.symm
      rw [Prod.mk_add_mk, hstep1]
      congr 1
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hstep2 : f k (circleMap a₀ R θ, t₀ + h.2) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              f k (circleMap a₀ R θ, circleMap t₀ R φ) *
                (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹ := by
        have hc2 : ContinuousOn (fun w => f k (circleMap a₀ R θ, w)) (Metric.closedBall t₀ R) :=
          (hcont k).comp (Continuous.continuousOn (by fun_prop))
            (fun w hw => ⟨hcircle_mem a₀ θ, hw⟩)
        have h2 := cauchy_param_integral hR ht_mem hc2 (hdiff2 k (circleMap a₀ R θ) (hcircle_mem a₀ θ))
        simpa [add_sub_cancel_left] using h2.symm
      rw [hstep2]
      have hmul_out : ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            f k (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) *
          (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            f k (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹ := by
        rw [mul_assoc, ← intervalIntegral.integral_mul_const]
        congr 1
        refine intervalIntegral.integral_congr (fun φ _ => by ring)
      exact hmul_out
    have hker1_bd : ∀ θ : ℝ, ‖(1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹‖ ≤ 2 := by
      intro θ
      rw [norm_inv]
      have hdiv : ‖h.1 / (R * Complex.exp (θ * Complex.I))‖ < 1 / 2 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq1
      have hlow : (1 / 2 : ℝ) ≤ ‖1 - h.1 / (R * Complex.exp (θ * Complex.I))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (h.1 / (R * Complex.exp (θ * Complex.I)))
        rw [norm_one] at htri; linarith
      calc ‖1 - h.1 / (R * Complex.exp (θ * Complex.I))‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hlow
        _ = 2 := by norm_num
    have hker2_bd : ∀ φ : ℝ, ‖(1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹‖ ≤ 2 := by
      intro φ
      rw [norm_inv]
      have hdiv : ‖h.2 / (R * Complex.exp (φ * Complex.I))‖ < 1 / 2 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq2
      have hlow : (1 / 2 : ℝ) ≤ ‖1 - h.2 / (R * Complex.exp (φ * Complex.I))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (h.2 / (R * Complex.exp (φ * Complex.I)))
        rw [norm_one] at htri; linarith
      calc ‖1 - h.2 / (R * Complex.exp (φ * Complex.I))‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hlow
        _ = 2 := by norm_num
    have hker1_ne : ∀ θ : ℝ, 1 - h.1 / (R * Complex.exp (θ * Complex.I)) ≠ 0 := by
      intro θ h0
      have hdiv : ‖h.1 / (R * Complex.exp (θ * Complex.I))‖ < 1 / 2 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq1
      have h1 : h.1 / (R * Complex.exp (θ * Complex.I)) = 1 := by linear_combination -h0
      rw [h1, norm_one] at hdiv; linarith
    have hker2_ne : ∀ φ : ℝ, 1 - h.2 / (R * Complex.exp (φ * Complex.I)) ≠ 0 := by
      intro φ h0
      have hdiv : ‖h.2 / (R * Complex.exp (φ * Complex.I))‖ < 1 / 2 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq2
      have h1 : h.2 / (R * Complex.exp (φ * Complex.I)) = 1 := by linear_combination -h0
      rw [h1, norm_one] at hdiv; linarith
    have hinner_hasSum : ∀ θ : ℝ, HasSum (fun k : ℕ =>
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            f k (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹)
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            F (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
      intro θ
      refine HasSum.mul_left _ ?_
      rw [intervalIntegral.integral_of_le hle2pi]
      simp_rw [intervalIntegral.integral_of_le hle2pi]
      refine MeasureTheory.hasSum_integral_of_dominated_convergence
        (bound := fun k _ => 4 * M k) ?_ ?_ ?_ ?_ ?_
      · intro k
        have hfk : Continuous (fun φ : ℝ => f k (circleMap a₀ R θ, circleMap t₀ R φ)) :=
          (hcont k).comp_continuous (by fun_prop) (fun φ => ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩)
        have hker2 : Continuous (fun φ : ℝ => (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) :=
          Continuous.inv₀ (Continuous.sub continuous_const (Continuous.div continuous_const
            (by fun_prop) (fun φ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)))) hker2_ne
        exact ((hfk.mul continuous_const).mul hker2).aestronglyMeasurable
      · intro k; filter_upwards with φ
        rw [norm_mul, norm_mul]
        calc ‖f k (circleMap a₀ R θ, circleMap t₀ R φ)‖ *
              ‖(1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹‖ *
              ‖(1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹‖
            ≤ M k * 2 * 2 := by
              have h1 := hbd k (circleMap a₀ R θ, circleMap t₀ R φ) ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩
              have h2 := hker1_bd θ
              have h3 := hker2_bd φ
              have h12 : ‖f k (circleMap a₀ R θ, circleMap t₀ R φ)‖ *
                  ‖(1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹‖ ≤ M k * 2 :=
                mul_le_mul h1 h2 (norm_nonneg _) (hMnn k)
              exact mul_le_mul h12 h3 (norm_nonneg _) (by linarith [hMnn k])
          _ = 4 * M k := by ring
      · filter_upwards with φ; exact hMs.mul_left 4
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards with φ
        have hsF : HasSum (fun k => f k (circleMap a₀ R θ, circleMap t₀ R φ))
            (F (circleMap a₀ R θ, circleMap t₀ R φ)) :=
          (Summable.of_norm_bounded hMs (fun k => hbd k (circleMap a₀ R θ, circleMap t₀ R φ)
            ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩)).hasSum
        exact (hsF.mul_right _).mul_right _
    have houter_hasSum : HasSum (fun k : ℕ => f k ((a₀, t₀) + h))
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                F (circleMap a₀ R θ, circleMap t₀ R φ) *
                  (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                  (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹)) := by
      simp_rw [hk_cauchy]
      refine HasSum.mul_left _ ?_
      have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
        (F := fun k θ => (2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            f k (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹)
        (f := fun θ => (2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            F (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹)
        (bound := fun k _ => 4 * M k)
      have hres : HasSum (fun k => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              f k (circleMap a₀ R θ, circleMap t₀ R φ) *
                (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹)
          (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (2 * (Real.pi : ℂ))⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                F (circleMap a₀ R θ, circleMap t₀ R φ) *
                  (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                  (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
        refine hdom ?_ ?_ ?_ ?_ ?_
        · intro k
          have hcont_in : Continuous (fun θ : ℝ =>
              (2 * (Real.pi : ℂ))⁻¹ *
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  f k (circleMap a₀ R θ, circleMap t₀ R φ) *
                    (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                    (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
            have hpair : Continuous (fun p : ℝ × ℝ =>
                f k (circleMap a₀ R p.1, circleMap t₀ R p.2) *
                  (1 - h.1 / (R * Complex.exp (p.1 * Complex.I)))⁻¹ *
                  (1 - h.2 / (R * Complex.exp (p.2 * Complex.I)))⁻¹) := by
              have h1 : Continuous (fun p : ℝ × ℝ => f k (circleMap a₀ R p.1, circleMap t₀ R p.2)) :=
                (hcont k).comp_continuous (by fun_prop) (fun p => ⟨hcircle_mem a₀ p.1, hcircle_mem t₀ p.2⟩)
              have h2 : Continuous (fun p : ℝ × ℝ => (1 - h.1 / (R * Complex.exp (p.1 * Complex.I)))⁻¹) :=
                Continuous.inv₀ (Continuous.sub continuous_const (Continuous.div continuous_const
                  (by fun_prop) (fun p => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))))
                  (fun p => hker1_ne p.1)
              have h3 : Continuous (fun p : ℝ × ℝ => (1 - h.2 / (R * Complex.exp (p.2 * Complex.I)))⁻¹) :=
                Continuous.inv₀ (Continuous.sub continuous_const (Continuous.div continuous_const
                  (by fun_prop) (fun p => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))))
                  (fun p => hker2_ne p.2)
              exact (h1.mul h2).mul h3
            exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hpair 0 (2 * Real.pi))
          exact hcont_in.aestronglyMeasurable
        · intro k; filter_upwards with θ
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
          have hint_le : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
              f k (circleMap a₀ R θ, circleMap t₀ R φ) *
                (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹‖ ≤
              (4 * M k) * |2 * Real.pi - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const (fun φ _ => ?_)
            rw [norm_mul, norm_mul]
            have h1 := hbd k (circleMap a₀ R θ, circleMap t₀ R φ) ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩
            have h2 := hker1_bd θ
            have h3 := hker2_bd φ
            have h12 : ‖f k (circleMap a₀ R θ, circleMap t₀ R φ)‖ *
                ‖(1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹‖ ≤ M k * 2 :=
              mul_le_mul h1 h2 (norm_nonneg _) (hMnn k)
            calc _ ≤ (M k * 2) * 2 := mul_le_mul h12 h3 (norm_nonneg _) (by linarith [hMnn k])
              _ = 4 * M k := by ring
          rw [sub_zero, abs_of_pos hpi_pos] at hint_le
          calc (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * Real.pi), _‖
              ≤ (2 * Real.pi)⁻¹ * ((4 * M k) * (2 * Real.pi)) :=
                mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = 4 * M k := by field_simp [hpi_pos.ne']
        · filter_upwards with θ; exact hMs.mul_left 4
        · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        · filter_upwards with θ; exact hinner_hasSum θ
      simpa only [← intervalIntegral.integral_of_le hle2pi] using hres
    have hF_def : HasSum (fun k : ℕ => f k ((a₀, t₀) + h)) (F ((a₀, t₀) + h)) := by
      have hmem : (a₀, t₀) + h ∈ Metric.closedBall a₀ R ×ˢ Metric.closedBall t₀ R := by
        constructor
        · rw [Prod.fst_add, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
        · rw [Prod.snd_add, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
      exact (Summable.of_norm_bounded hMs (fun k => hbd k _ hmem)).hasSum
    exact hF_def.unique houter_hasSum
  -- Now expand the Cauchy kernel as geometric series in `(u / (R e^{i θ}))` and `(v / (R e^{i φ}))`
  have hsum_d : HasSum (fun d : ℕ => bivarSeries c d (fun _ => h)) (F ((a₀, t₀) + h)) := by
    rw [hF_cauchy]
    simp_rw [bivarSeries_apply_const]
    have hinner_geo : ∀ θ : ℝ, HasSum (fun d : ℕ =>
        ∑ m ∈ Finset.range (d + 1),
          ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (circleMap a₀ R θ, circleMap t₀ R φ) *
                (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
            h.1 ^ m * h.2 ^ (d - m))
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            F (circleMap a₀ R θ, circleMap t₀ R φ) *
              (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
              (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
      intro θ
      have hterm_rew : ∀ d : ℕ,
          ∑ m ∈ Finset.range (d + 1),
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                F (circleMap a₀ R θ, circleMap t₀ R φ) *
                  (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                  (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
              h.1 ^ m * h.2 ^ (d - m) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (circleMap a₀ R θ, circleMap t₀ R φ) *
                (∑ m ∈ Finset.range (d + 1),
                  (h.1 / (R * Complex.exp (θ * Complex.I))) ^ m *
                  (h.2 / (R * Complex.exp (φ * Complex.I))) ^ (d - m)) := by
        intro d
        have hstep : ∀ m ∈ Finset.range (d + 1),
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                F (circleMap a₀ R θ, circleMap t₀ R φ) *
                  (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                  (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
              h.1 ^ m * h.2 ^ (d - m) =
            (2 * (Real.pi : ℂ))⁻¹ *
              ∫ φ in (0 : ℝ)..(2 * Real.pi),
                F (circleMap a₀ R θ, circleMap t₀ R φ) *
                  ((h.1 / (R * Complex.exp (θ * Complex.I))) ^ m *
                   (h.2 / (R * Complex.exp (φ * Complex.I))) ^ (d - m)) := by
          intro m _
          rw [mul_assoc, mul_assoc, ← intervalIntegral.integral_mul_const]
          congr 1
          refine intervalIntegral.integral_congr (fun φ _ => ?_)
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow]; ring
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        congr 1
        rw [← intervalIntegral_finset_sum]
        · refine intervalIntegral.integral_congr (fun φ _ => ?_)
          rw [Finset.mul_sum]
        · intro m _
          have h1 : Continuous (fun φ : ℝ => F (circleMap a₀ R θ, circleMap t₀ R φ) *
              ((h.1 / (R * Complex.exp (θ * Complex.I))) ^ m *
               (h.2 / (R * Complex.exp (φ * Complex.I))) ^ (d - m))) := by
            refine (hcircle_cont θ).mul (continuous_const.mul (Continuous.pow ?_ _))
            exact Continuous.div continuous_const (by fun_prop)
              (fun φ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))
          exact h1.intervalIntegrable _ _
      simp_rw [hterm_rew]
      refine HasSum.mul_left _ ?_
      rw [intervalIntegral.integral_of_le hle2pi]
      simp_rw [intervalIntegral.integral_of_le hle2pi]
      refine MeasureTheory.hasSum_integral_of_dominated_convergence
        (bound := fun d _ => (d + 1 : ℝ) * B * (1 / 2 : ℝ) ^ d) ?_ ?_ ?_ ?_ ?_
      · intro d
        have hc : Continuous (fun φ : ℝ => F (circleMap a₀ R θ, circleMap t₀ R φ) *
            ∑ m ∈ Finset.range (d + 1),
              (h.1 / (R * Complex.exp (θ * Complex.I))) ^ m *
              (h.2 / (R * Complex.exp (φ * Complex.I))) ^ (d - m)) := by
          refine (hcircle_cont θ).mul (continuous_finset_sum_complex _ _ (fun m _ => ?_))
          refine continuous_const.mul (Continuous.pow ?_ _)
          exact Continuous.div continuous_const (by fun_prop)
            (fun φ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))
        exact hc.aestronglyMeasurable
      · intro d; filter_upwards with φ
        rw [norm_mul]
        have hsum_le : ‖∑ m ∈ Finset.range (d + 1),
            (h.1 / (R * Complex.exp (θ * Complex.I))) ^ m *
            (h.2 / (R * Complex.exp (φ * Complex.I))) ^ (d - m)‖ ≤
            (d + 1 : ℝ) * (1 / 2 : ℝ) ^ d := by
          calc _ ≤ ∑ m ∈ Finset.range (d + 1),
                ‖(h.1 / (R * Complex.exp (θ * Complex.I))) ^ m *
                 (h.2 / (R * Complex.exp (φ * Complex.I))) ^ (d - m)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ d := by
                refine Finset.sum_le_sum (fun m hm => ?_)
                rw [Finset.mem_range] at hm
                rw [norm_mul, norm_pow, norm_pow, norm_div, norm_div, norm_mul, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
                  Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
                have h1 : (‖h.1‖ / R) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hq1.le m
                have h2 : (‖h.2‖ / R) ^ (d - m) ≤ (1 / 2 : ℝ) ^ (d - m) :=
                  pow_le_pow_left₀ (by positivity) hq2.le (d - m)
                have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
                rw [← pow_add, show m + (d - m) = d by omega] at h3
                exact h3
            _ = (d + 1 : ℝ) * (1 / 2 : ℝ) ^ d := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        have hF_le := hF_bd (circleMap a₀ R θ, circleMap t₀ R φ) ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩
        have hmul := mul_le_mul hF_le hsum_le (norm_nonneg _) hB
        linarith
      · filter_upwards with φ
        have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
        have hs2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hcomb : Summable (fun d : ℕ => ((d : ℝ) * (1 / 2 : ℝ) ^ d + (1 / 2 : ℝ) ^ d) * B) :=
          (hs1.add hs2).mul_right B
        refine hcomb.congr (fun d => by ring)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards with φ
        set q1 : ℂ := h.1 / (R * Complex.exp (θ * Complex.I))
        set q2 : ℂ := h.2 / (R * Complex.exp (φ * Complex.I))
        have hq1_norm : ‖q1‖ < 1 := by
          dsimp [q1]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq1_lt1
        have hq2_norm : ‖q2‖ < 1 := by
          dsimp [q2]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hq2_lt1
        have hprod_sum : HasSum (fun d : ℕ => ∑ m ∈ Finset.range (d + 1), q1 ^ m * q2 ^ (d - m))
            ((1 - q1)⁻¹ * (1 - q2)⁻¹) := by
          have hs1 : Summable (fun n : ℕ => ‖q1 ^ n‖) := by
            simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hq1_norm
          have hs2 : Summable (fun n : ℕ => ‖q2 ^ n‖) := by
            simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hq2_norm
          have hts := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
          rw [tsum_geometric_of_norm_lt_one hq1_norm, tsum_geometric_of_norm_lt_one hq2_norm] at hts
          have hs_diag : Summable (fun d : ℕ => ∑ kl ∈ Finset.antidiagonal d, q1 ^ kl.1 * q2 ^ kl.2) :=
            (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).of_norm
          have hhas := hs_diag.hasSum
          rw [← hts] at hhas
          refine hhas.congr_fun (fun d => ?_)
          exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => q1 ^ i * q2 ^ j) d).symm
        simpa [mul_assoc] using hprod_sum.mul_left (F (circleMap a₀ R θ, circleMap t₀ R φ))
    -- Now integrate over θ using dominated convergence
    have houter_rew : ∀ d : ℕ,
        ∑ m ∈ Finset.range (d + 1), c (m, d - m) * h.1 ^ m * h.2 ^ (d - m) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ m ∈ Finset.range (d + 1),
              ((2 * (Real.pi : ℂ))⁻¹ *
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  F (circleMap a₀ R θ, circleMap t₀ R φ) *
                    (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                    (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
                h.1 ^ m * h.2 ^ (d - m) := by
      intro d
      have hstep : ∀ m ∈ Finset.range (d + 1),
          c (m, d - m) * h.1 ^ m * h.2 ^ (d - m) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((2 * (Real.pi : ℂ))⁻¹ *
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  F (circleMap a₀ R θ, circleMap t₀ R φ) *
                    (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                    (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
                h.1 ^ m * h.2 ^ (d - m) := by
        intro m _
        dsimp only [c]
        rw [mul_assoc, mul_assoc, ← intervalIntegral.integral_mul_const]
        congr 1
        refine intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      congr 1
      rw [← intervalIntegral_finset_sum]
      intro m _
      have hpair : Continuous (fun p : ℝ × ℝ =>
          F (circleMap a₀ R p.1, circleMap t₀ R p.2) *
            (R * Complex.exp (p.1 * Complex.I))⁻¹ ^ m *
            (R * Complex.exp (p.2 * Complex.I))⁻¹ ^ (d - m)) := by
        have h1 : Continuous (fun p : ℝ × ℝ => F (circleMap a₀ R p.1, circleMap t₀ R p.2)) :=
          hF_cont.comp_continuous (by fun_prop) (fun p => ⟨hcircle_mem a₀ p.1, hcircle_mem t₀ p.2⟩)
        have h2 : Continuous (fun p : ℝ × ℝ => (R * Complex.exp (p.1 * Complex.I))⁻¹ ^ m) :=
          Continuous.pow (Continuous.inv₀ (by fun_prop) (fun p =>
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))) _
        have h3 : Continuous (fun p : ℝ × ℝ => (R * Complex.exp (p.2 * Complex.I))⁻¹ ^ (d - m)) :=
          Continuous.pow (Continuous.inv₀ (by fun_prop) (fun p =>
            mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))) _
        exact (h1.mul h2).mul h3
      have hc_theta : Continuous (fun θ : ℝ =>
          ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (circleMap a₀ R θ, circleMap t₀ R φ) *
                (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
            h.1 ^ m * h.2 ^ (d - m)) :=
        ((continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hpair 0 (2 * Real.pi))).mul
            continuous_const).mul continuous_const
      exact hc_theta.intervalIntegrable _ _
    simp_rw [houter_rew]
    refine HasSum.mul_left _ ?_
    have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (F := fun d θ => ∑ m ∈ Finset.range (d + 1),
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            F (circleMap a₀ R θ, circleMap t₀ R φ) *
              (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
              (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
          h.1 ^ m * h.2 ^ (d - m))
      (f := fun θ => (2 * (Real.pi : ℂ))⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          F (circleMap a₀ R θ, circleMap t₀ R φ) *
            (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
            (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹)
      (bound := fun d _ => (d + 1 : ℝ) * B * (1 / 2 : ℝ) ^ d)
    have hres : HasSum (fun d => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑ m ∈ Finset.range (d + 1),
          ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (circleMap a₀ R θ, circleMap t₀ R φ) *
                (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
            h.1 ^ m * h.2 ^ (d - m))
        (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              F (circleMap a₀ R θ, circleMap t₀ R φ) *
                (1 - h.1 / (R * Complex.exp (θ * Complex.I)))⁻¹ *
                (1 - h.2 / (R * Complex.exp (φ * Complex.I)))⁻¹) := by
      refine hdom ?_ ?_ ?_ ?_ ?_
      · intro d
        have hc : Continuous (fun θ : ℝ =>
            ∑ m ∈ Finset.range (d + 1),
              ((2 * (Real.pi : ℂ))⁻¹ *
                ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  F (circleMap a₀ R θ, circleMap t₀ R φ) *
                    (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                    (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
                h.1 ^ m * h.2 ^ (d - m)) := by
          refine continuous_finset_sum_complex _ _ (fun m _ => ?_)
          have hpair : Continuous (fun p : ℝ × ℝ =>
              F (circleMap a₀ R p.1, circleMap t₀ R p.2) *
                (R * Complex.exp (p.1 * Complex.I))⁻¹ ^ m *
                (R * Complex.exp (p.2 * Complex.I))⁻¹ ^ (d - m)) := by
            have h1 : Continuous (fun p : ℝ × ℝ => F (circleMap a₀ R p.1, circleMap t₀ R p.2)) :=
              hF_cont.comp_continuous (by fun_prop) (fun p => ⟨hcircle_mem a₀ p.1, hcircle_mem t₀ p.2⟩)
            have h2 : Continuous (fun p : ℝ × ℝ => (R * Complex.exp (p.1 * Complex.I))⁻¹ ^ m) :=
              Continuous.pow (Continuous.inv₀ (by fun_prop) (fun p =>
                mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))) _
            have h3 : Continuous (fun p : ℝ × ℝ => (R * Complex.exp (p.2 * Complex.I))⁻¹ ^ (d - m)) :=
              Continuous.pow (Continuous.inv₀ (by fun_prop) (fun p =>
                mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))) _
            exact (h1.mul h2).mul h3
          exact ((continuous_const.mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hpair 0 (2 * Real.pi))).mul
              continuous_const).mul continuous_const
        exact hc.aestronglyMeasurable
      · intro d; filter_upwards with θ
        calc ‖∑ m ∈ Finset.range (d + 1), _‖
            ≤ ∑ m ∈ Finset.range (d + 1),
                ‖((2 * (Real.pi : ℂ))⁻¹ *
                  ∫ φ in (0 : ℝ)..(2 * Real.pi),
                    F (circleMap a₀ R θ, circleMap t₀ R φ) *
                      (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                      (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)) *
                  h.1 ^ m * h.2 ^ (d - m)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.range (d + 1), B * (1 / 2 : ℝ) ^ d := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              rw [Finset.mem_range] at hm
              rw [norm_mul, norm_mul, norm_pow, norm_pow]
              have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
              have hin_le : ‖(2 * (Real.pi : ℂ))⁻¹ *
                  ∫ φ in (0 : ℝ)..(2 * Real.pi),
                    F (circleMap a₀ R θ, circleMap t₀ R φ) *
                      (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                      (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)‖ ≤
                  B * R⁻¹ ^ d := by
                rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos]
                have hint : ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
                    F (circleMap a₀ R θ, circleMap t₀ R φ) *
                      (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                      (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)‖ ≤
                    (B * R⁻¹ ^ d) * |2 * Real.pi - 0| := by
                  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun φ _ => ?_)
                  rw [norm_mul, norm_mul, norm_pow, norm_pow, hRexp_norm, hRexp_norm, mul_assoc,
                    ← pow_add, show m + (d - m) = d by omega]
                  exact mul_le_mul_of_nonneg_right
                    (hF_bd (circleMap a₀ R θ, circleMap t₀ R φ) ⟨hcircle_mem a₀ θ, hcircle_mem t₀ φ⟩)
                    (by positivity)
                rw [sub_zero, abs_of_pos hpi_pos] at hint
                calc (2 * Real.pi)⁻¹ * ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
                      F (circleMap a₀ R θ, circleMap t₀ R φ) *
                        (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                        (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)‖
                    ≤ (2 * Real.pi)⁻¹ * ((B * R⁻¹ ^ d) * (2 * Real.pi)) :=
                      mul_le_mul_of_nonneg_left hint (by positivity)
                  _ = B * R⁻¹ ^ d := by field_simp [hpi_pos.ne']
              have hpow1 : ‖h.1‖ ^ m ≤ (R / 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) hu.le m
              have hpow2 : ‖h.2‖ ^ (d - m) ≤ (R / 2) ^ (d - m) := pow_le_pow_left₀ (norm_nonneg _) hv.le (d - m)
              have h12 : ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  F (circleMap a₀ R θ, circleMap t₀ R φ) *
                    (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                    (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)‖ * ‖h.1‖ ^ m ≤
                  (B * R⁻¹ ^ d) * (R / 2) ^ m :=
                mul_le_mul hin_le hpow1 (by positivity) (by positivity)
              have h123 : ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  F (circleMap a₀ R θ, circleMap t₀ R φ) *
                    (R * Complex.exp (θ * Complex.I))⁻¹ ^ m *
                    (R * Complex.exp (φ * Complex.I))⁻¹ ^ (d - m)‖ *
                  ‖h.1‖ ^ m * ‖h.2‖ ^ (d - m) ≤
                  ((B * R⁻¹ ^ d) * (R / 2) ^ m) * (R / 2) ^ (d - m) :=
                mul_le_mul h12 hpow2 (by positivity) (by positivity)
              have hhalf : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
              have hmul_eq : ((B * R⁻¹ ^ d) * (R / 2) ^ m) * (R / 2) ^ (d - m) =
                  B * (1 / 2 : ℝ) ^ d := by
                calc ((B * R⁻¹ ^ d) * (R / 2) ^ m) * (R / 2) ^ (d - m)
                    = B * (R⁻¹ ^ d * ((R / 2) ^ m * (R / 2) ^ (d - m))) := by ring
                  _ = B * (R⁻¹ ^ d * (R / 2) ^ d) := by rw [← pow_add, show m + (d - m) = d by omega]
                  _ = B * (1 / 2 : ℝ) ^ d := by rw [← mul_pow, hhalf]
              linarith
          _ = (d + 1 : ℝ) * B * (1 / 2 : ℝ) ^ d := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      · filter_upwards with θ
        have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
        have hs2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        refine ((hs1.add hs2).mul_right B).congr (fun d => by ring)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards with θ; exact hinner_geo θ
    simpa only [← intervalIntegral.integral_of_le hle2pi] using hres
  exact hsum_d

end BivariateAnalytic

/-!
## Part 2: Regular separated-channel functions `Dreg`, `Nreg` and `QD.Channels`
-/

section RegularChannels

/-- Threshold `A = p * π`. -/
def thresholdA (p : ℕ) : ℝ := (p : ℝ) * Real.pi

/-- Paper Eq. (2): `d_j = 2 π √(j (p - j))`. -/
def d_j (p j : ℕ) : ℝ := 2 * Real.pi * Real.sqrt ((j : ℝ) * ((p - j : ℕ) : ℝ))

/-- Paper Eq. (2): `R = 1/2 + ∑_{j=1}^{p-1} d_j^{-1}`. -/
def R_val (p : ℕ) : ℝ := 1 / 2 + ∑ j ∈ Finset.Ico 1 p, (d_j p j)⁻¹

/-- Paper Eq. (2): `H_0 = -1/2 + ∑_{j=1}^{p-1} (cos(L arccos(1 - 2 j / p)) - 1) / d_j`. -/
def H_val (p L : ℕ) : ℝ :=
  -1 / 2 + ∑ j ∈ Finset.Ico 1 p,
    (Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) - 1) / d_j p j

lemma thresholdA_pos {p : ℕ} (hp : 1 ≤ p) : 0 < thresholdA p := by
  unfold thresholdA
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  exact mul_pos hp' Real.pi_pos

lemma d_j_pos {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) : 0 < d_j p j := by
  unfold d_j
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hsub' : (0 : ℝ) < (p - j : ℕ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hj' hsub'))

lemma R_val_pos (p : ℕ) : 0 < R_val p := by
  unfold R_val
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico 1 p, (d_j p j)⁻¹ := by
    refine Finset.sum_nonneg (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    exact inv_nonneg.mpr (d_j_pos hj.1 hj.2).le
  linarith

/-- Open-channel frequency `x_{-j}(t) = (p - 2 j) π + t`. -/
def openFreq (p j : ℕ) (t : ℂ) : ℂ := (((p : ℂ) - 2 * (j : ℂ)) * Real.pi) + t

/-- Analytic open-channel square root `√(a² - x_{-j}²) = (a - x_{-j})^{1/2} (a + x_{-j})^{1/2}`. -/
def openSqrt (p j : ℕ) (x : ℂ × ℂ) : ℂ :=
  (x.1 - openFreq p j x.2) ^ (2⁻¹ : ℂ) * (x.1 + openFreq p j x.2) ^ (2⁻¹ : ℂ)

/-- Open-channel denominator contribution `1 / √(a² - x_{-j}²)`. -/
def openDen (p j : ℕ) (x : ℂ × ℂ) : ℂ := (openSqrt p j x)⁻¹

/-- Open-channel phase multiplier `(x_{-j} + i √(a² - x_{-j}²)) / a`. -/
def openRho (p j : ℕ) (x : ℂ × ℂ) : ℂ :=
  (openFreq p j x.2 + Complex.I * openSqrt p j x) / x.1

/-- Open-channel numerator contribution `ρ^L / √(a² - x_{-j}²)`. -/
def openNum (p L j : ℕ) (x : ℂ × ℂ) : ℂ := openDen p j x * openRho p j x ^ L

/-- Analytic closed-channel square root `S_out(y, a) = (y - a)^{1/2} (y + a)^{1/2}`. -/
def closedS (y a : ℂ) : ℂ := (y - a) ^ (2⁻¹ : ℂ) * (y + a) ^ (2⁻¹ : ℂ)

/-- Analytic closed-channel evanescent multiplier `(y - S_out(y, a)) / a`. -/
def closedRho (y a : ℂ) : ℂ := (y - closedS y a) / a

/-- Center frequency `c_k = (p + 2 (k + 1)) π` of the `k`-th paired closed channel. -/
def closedCenter (p k : ℕ) : ℝ := ((p + 2 * (k + 1) : ℕ) : ℝ) * Real.pi

/-- Paired closed-channel denominator contribution for `m = k + 1` and `m = -p - (k + 1)`. -/
def closedDenPair (p k : ℕ) (x : ℂ × ℂ) : ℂ :=
  -Complex.I * ((closedS ((closedCenter p k : ℂ) + x.2) x.1)⁻¹ -
                (closedS ((closedCenter p k : ℂ) - x.2) x.1)⁻¹)

/-- Paired closed-channel numerator contribution for `m = k + 1` and `m = -p - (k + 1)`. -/
def closedNumPair (p L k : ℕ) (x : ℂ × ℂ) : ℂ :=
  -Complex.I * (closedRho ((closedCenter p k : ℂ) + x.2) x.1 ^ L /
                  closedS ((closedCenter p k : ℂ) + x.2) x.1 -
                (-1 : ℂ) ^ L * closedRho ((closedCenter p k : ℂ) - x.2) x.1 ^ L /
                  closedS ((closedCenter p k : ℂ) - x.2) x.1)

/-- Regular denominator `D_reg(a, t)` (all channels except `m = 0` and `m = -p`). -/
def Dreg (p : ℕ) (x : ℂ × ℂ) : ℂ :=
  1 / 2 + (∑ j ∈ Finset.Ico 1 p, openDen p j x) + ∑' k : ℕ, closedDenPair p k x

/-- Regular numerator `N_reg(a, t)` (all channels except `m = 0` and `m = -p`). -/
def Nreg (p L : ℕ) (x : ℂ × ℂ) : ℂ :=
  (∑ j ∈ Finset.Ico 1 p, openNum p L j x) + ∑' k : ℕ, closedNumPair p L k x

lemma closedS_sq (y a : ℂ) : closedS y a ^ 2 = y ^ 2 - a ^ 2 := by
  unfold closedS
  rw [mul_pow, cpow_half_sq, cpow_half_sq]
  ring

/-- Helper: `Re((z₁)^{1/2} * (z₂)^{1/2}) ≥ √(Re z₁ * Re z₂)` when `Re z₁, Re z₂ > 0`
and `|Im z₁|, |Im z₂|` are controlled? Actually for `y ± a` where `Re(y ± a) > 0`:
Let's prove a clean lower bound on `Re(closedS y a)` when `Re(y - a) > 0`, `Re(y + a) > 0`,
and `‖a‖ ≤ Re(y) / 2` or directly using `cpow_half_re_ge`! -/
lemma norm_cpow_half_eq (z : ℂ) : ‖z ^ (2⁻¹ : ℂ)‖ = Real.sqrt ‖z‖ := by
  have h1 : ‖(z ^ (2⁻¹ : ℂ)) ^ 2‖ = ‖z‖ := by rw [cpow_half_sq]
  rw [norm_pow] at h1
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

lemma re_cpow_half_ge_sqrt_re {z : ℂ} (hz : 0 ≤ z.re) :
    Real.sqrt z.re ≤ (z ^ (2⁻¹ : ℂ)).re := by
  set r := z ^ (2⁻¹ : ℂ)
  have hsq : r ^ 2 = z := cpow_half_sq z
  have hre : r.re ^ 2 - r.im ^ 2 = z.re := by
    have := congrArg Complex.re hsq
    simpa [pow_two, Complex.mul_re] using this
  have hrnn : 0 ≤ r.re := cpow_half_re_nonneg z
  have hle : z.re ≤ r.re ^ 2 := by nlinarith [sq_nonneg r.im]
  calc Real.sqrt z.re ≤ Real.sqrt (r.re ^ 2) := Real.sqrt_le_sqrt hle
    _ = r.re := Real.sqrt_sq hrnn

lemma re_closedS_ge {y a : ℂ} (h1 : 0 < (y - a).re) (h2 : 0 < (y + a).re)
    (h3 : |(y - a).im| ≤ (y - a).re) (h4 : |(y + a).im| ≤ (y + a).re) :
    Real.sqrt ((y - a).re * (y + a).re) / 2 ≤ (closedS y a).re := by
  set u := (y - a) ^ (2⁻¹ : ℂ)
  set v := (y + a) ^ (2⁻¹ : ℂ)
  have hu2 : u ^ 2 = y - a := cpow_half_sq _
  have hv2 : v ^ 2 = y + a := cpow_half_sq _
  have hure_sq : u.re ^ 2 - u.im ^ 2 = (y - a).re := by
    have := congrArg Complex.re hu2; simpa [pow_two, Complex.mul_re] using this
  have hvre_sq : v.re ^ 2 - v.im ^ 2 = (y + a).re := by
    have := congrArg Complex.re hv2; simpa [pow_two, Complex.mul_re] using this
  have huim_eq : 2 * u.re * u.im = (y - a).im := by
    have := congrArg Complex.im hu2; simp only [pow_two, Complex.mul_im] at this; linarith
  have hvim_eq : 2 * v.re * v.im = (y + a).im := by
    have := congrArg Complex.im hv2; simp only [pow_two, Complex.mul_im] at this; linarith
  have hure : 0 < u.re := lt_of_lt_of_le (Real.sqrt_pos.mpr h1) (re_cpow_half_ge_sqrt_re h1.le)
  have hvre : 0 < v.re := lt_of_lt_of_le (Real.sqrt_pos.mpr h2) (re_cpow_half_ge_sqrt_re h2.le)
  have hu_ratio : |u.im| ≤ u.re / 2 := by
    have hmul : 2 * u.re * |u.im| = |(y - a).im| := by
      rw [← huim_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hure]
    have hsq_ge : (y - a).re ≤ u.re ^ 2 := by nlinarith [sq_nonneg u.im]
    nlinarith
  have hv_ratio : |v.im| ≤ v.re / 2 := by
    have hmul : 2 * v.re * |v.im| = |(y + a).im| := by
      rw [← hvim_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hvre]
    have hsq_ge : (y + a).re ≤ v.re ^ 2 := by nlinarith [sq_nonneg v.im]
    nlinarith
  have huv_im : |u.im * v.im| ≤ u.re * v.re / 4 := by
    rw [abs_mul]
    have := mul_le_mul hu_ratio hv_ratio (abs_nonneg _) (by positivity)
    linarith
  have hSre : (closedS y a).re = u.re * v.re - u.im * v.im := by
    unfold closedS; simp [Complex.mul_re, u, v]
  have hSre_ge : u.re * v.re / 2 ≤ (closedS y a).re := by
    have huv_pos : 0 < u.re * v.re := mul_pos hure hvre
    linarith [le_abs_self (u.im * v.im)]
  have huv_ge : Real.sqrt ((y - a).re * (y + a).re) ≤ u.re * v.re := by
    rw [Real.sqrt_mul h1.le]
    exact mul_le_mul (re_cpow_half_ge_sqrt_re h1.le) (re_cpow_half_ge_sqrt_re h2.le)
      (Real.sqrt_nonneg _) hure.le
  linarith

/-- On the polydisk `closedBall (A, t₀)` of radius `π / 4` (for any real `t₀` with `|t₀| ≤ π`),
every closed channel `k ≥ 0` satisfies clean positivity and `O((k + 1)^{-2})` bounds. -/
lemma closed_polydisk_geom {p : ℕ} (hp : 1 ≤ p) {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi)
    (k : ℕ) {a t : ℂ} (ha : a ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4))
    (ht : t ∈ Metric.closedBall (t₀ : ℂ) (Real.pi / 4)) :
    let ck : ℝ := closedCenter p k
    let yp : ℂ := (ck : ℂ) + t
    let ym : ℂ := (ck : ℂ) - t
    (Real.pi / 2 ≤ (yp - a).re ∧ Real.pi / 2 ≤ (yp + a).re ∧
     |(yp - a).im| ≤ (yp - a).re ∧ |(yp + a).im| ≤ (yp + a).re) ∧
    (Real.pi / 2 ≤ (ym - a).re ∧ Real.pi / 2 ≤ (ym + a).re ∧
     |(ym - a).im| ≤ (ym - a).re ∧ |(ym + a).im| ≤ (ym + a).re) ∧
    ((k + 1 : ℝ) * Real.pi / 2 ≤ (closedS yp a).re ∧
     (k + 1 : ℝ) * Real.pi / 2 ≤ (closedS ym a).re) := by
  intro ck yp ym
  have hda : ‖a - (thresholdA p : ℂ)‖ ≤ Real.pi / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha
  have hdt : ‖t - (t₀ : ℂ)‖ ≤ Real.pi / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ht
  have ha_re : |a.re - thresholdA p| ≤ Real.pi / 4 := by
    have h1 := Complex.abs_re_le_norm (a - (thresholdA p : ℂ))
    simpa using h1.trans hda
  have ha_im : |a.im| ≤ Real.pi / 4 := by
    have h1 := Complex.abs_im_le_norm (a - (thresholdA p : ℂ))
    simpa using h1.trans hda
  have ht_re : |t.re - t₀| ≤ Real.pi / 4 := by
    have h1 := Complex.abs_re_le_norm (t - (t₀ : ℂ))
    simpa using h1.trans hdt
  have ht_im : |t.im| ≤ Real.pi / 4 := by
    have h1 := Complex.abs_im_le_norm (t - (t₀ : ℂ))
    simpa using h1.trans hdt
  have ha_re_lo : thresholdA p - Real.pi / 4 ≤ a.re := by linarith [(abs_le.mp ha_re).1]
  have ha_re_hi : a.re ≤ thresholdA p + Real.pi / 4 := by linarith [(abs_le.mp ha_re).2]
  have ht_re_abs : |t.re| ≤ 5 * Real.pi / 4 := by
    have h1 : |t.re| ≤ |t.re - t₀| + |t₀| := by
      have := abs_add_le (t.re - t₀) t₀
      simpa using this
    linarith
  have ht_re_lo : -(5 * Real.pi / 4) ≤ t.re := (abs_le.mp ht_re_abs).1
  have ht_re_hi : t.re ≤ 5 * Real.pi / 4 := (abs_le.mp ht_re_abs).2
  have hA_ge : Real.pi ≤ thresholdA p := by
    unfold thresholdA
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    nlinarith [Real.pi_pos]
  have hck_eq : ck = thresholdA p + 2 * (k + 1 : ℝ) * Real.pi := by
    dsimp [ck]; unfold closedCenter thresholdA; push_cast; ring
  have hk_ge : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hyp_sub_re : (k + 1 : ℝ) * Real.pi / 2 ≤ (yp - a).re := by
    have : (yp - a).re = ck + t.re - a.re := by simp [yp]
    rw [this, hck_eq]
    nlinarith [Real.pi_pos]
  have hyp_add_re : 2 * (k + 1 : ℝ) * Real.pi ≤ (yp + a).re := by
    have : (yp + a).re = ck + t.re + a.re := by simp [yp]
    rw [this, hck_eq]
    nlinarith [Real.pi_pos]
  have hym_sub_re : (k + 1 : ℝ) * Real.pi / 2 ≤ (ym - a).re := by
    have : (ym - a).re = ck - t.re - a.re := by simp [ym]
    rw [this, hck_eq]
    nlinarith [Real.pi_pos]
  have hym_add_re : 2 * (k + 1 : ℝ) * Real.pi ≤ (ym + a).re := by
    have : (ym + a).re = ck - t.re + a.re := by simp [ym]
    rw [this, hck_eq]
    nlinarith [Real.pi_pos]
  have hpi2_le : Real.pi / 2 ≤ (k + 1 : ℝ) * Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hyp_sub_im : |(yp - a).im| ≤ Real.pi / 2 := by
    have : (yp - a).im = t.im - a.im := by simp [yp]
    rw [this]
    have := abs_sub_le t.im 0 a.im
    simp only [sub_zero, zero_sub, abs_neg] at this
    linarith
  have hyp_add_im : |(yp + a).im| ≤ Real.pi / 2 := by
    have : (yp + a).im = t.im + a.im := by simp [yp]
    rw [this]
    linarith [abs_add_le t.im a.im]
  have hym_sub_im : |(ym - a).im| ≤ Real.pi / 2 := by
    have : (ym - a).im = -t.im - a.im := by simp [ym]
    rw [this]
    have := abs_sub_le (-t.im) 0 a.im
    simp only [sub_zero, zero_sub, abs_neg] at this
    linarith
  have hym_add_im : |(ym + a).im| ≤ Real.pi / 2 := by
    have : (ym + a).im = -t.im + a.im := by simp [ym]
    rw [this]
    have := abs_add_le (-t.im) a.im
    rw [abs_neg] at this
    linarith
  have hyp1 : Real.pi / 2 ≤ (yp - a).re := hpi2_le.trans hyp_sub_re
  have hyp2 : Real.pi / 2 ≤ (yp + a).re := by linarith [Real.pi_pos]
  have hym1 : Real.pi / 2 ≤ (ym - a).re := hpi2_le.trans hym_sub_re
  have hym2 : Real.pi / 2 ≤ (ym + a).re := by linarith [Real.pi_pos]
  have hS_p : (k + 1 : ℝ) * Real.pi / 2 ≤ (closedS yp a).re := by
    have h1 := re_closedS_ge (by linarith [Real.pi_pos] : 0 < (yp - a).re)
      (by linarith [Real.pi_pos] : 0 < (yp + a).re)
      (hyp_sub_im.trans hyp1) (hyp_add_im.trans hyp2)
    have hmul : ((k + 1 : ℝ) * Real.pi) ^ 2 ≤ (yp - a).re * (yp + a).re := by
      have hprod := mul_le_mul hyp_sub_re hyp_add_re (by positivity) (by linarith [Real.pi_pos])
      nlinarith
    have hsq : (k + 1 : ℝ) * Real.pi ≤ Real.sqrt ((yp - a).re * (yp + a).re) := by
      calc (k + 1 : ℝ) * Real.pi = Real.sqrt (((k + 1 : ℝ) * Real.pi) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((yp - a).re * (yp + a).re) := Real.sqrt_le_sqrt hmul
    linarith
  have hS_m : (k + 1 : ℝ) * Real.pi / 2 ≤ (closedS ym a).re := by
    have h1 := re_closedS_ge (by linarith [Real.pi_pos] : 0 < (ym - a).re)
      (by linarith [Real.pi_pos] : 0 < (ym + a).re)
      (hym_sub_im.trans hym1) (hym_add_im.trans hym2)
    have hmul : ((k + 1 : ℝ) * Real.pi) ^ 2 ≤ (ym - a).re * (ym + a).re := by
      have hprod := mul_le_mul hym_sub_re hym_add_re (by positivity) (by linarith [Real.pi_pos])
      nlinarith
    have hsq : (k + 1 : ℝ) * Real.pi ≤ Real.sqrt ((ym - a).re * (ym + a).re) := by
      calc (k + 1 : ℝ) * Real.pi = Real.sqrt (((k + 1 : ℝ) * Real.pi) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((ym - a).re * (ym + a).re) := Real.sqrt_le_sqrt hmul
    linarith
  exact ⟨⟨hyp1, hyp2, hyp_sub_im.trans hyp1, hyp_add_im.trans hyp2⟩,
         ⟨hym1, hym2, hym_sub_im.trans hym1, hym_add_im.trans hym2⟩,
         ⟨hS_p, hS_m⟩⟩

/-- Analyticity of the paired closed-channel denominator sum at `(A, t₀)` for all `|t₀| ≤ π`. -/
theorem analyticAt_closedDenSum {p : ℕ} (hp : 1 ≤ p) {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => ∑' k : ℕ, closedDenPair p k x) (thresholdA p, t₀) := by
  have hR : (0 : ℝ) < Real.pi / 4 := by positivity
  set C : ℝ := 48 * ((p : ℝ) + 2) / Real.pi
  let M : ℕ → ℝ := fun k => C * ((k + 1 : ℝ) ^ 2)⁻¹
  have hMs : Summable M := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [M, Nat.cast_add, Nat.cast_one] using hs.mul_left C
  have hslit_open : ∀ k x, x ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (t₀ : ℂ) (Real.pi / 4) →
      ((closedCenter p k : ℂ) + x.2 - x.1 ∈ slitPlane ∧
       (closedCenter p k : ℂ) + x.2 + x.1 ∈ slitPlane ∧
       (closedCenter p k : ℂ) - x.2 - x.1 ∈ slitPlane ∧
       (closedCenter p k : ℂ) - x.2 + x.1 ∈ slitPlane ∧
       closedS ((closedCenter p k : ℂ) + x.2) x.1 ≠ 0 ∧
       closedS ((closedCenter p k : ℂ) - x.2) x.1 ≠ 0) := by
    intro k x hx
    have hg := closed_polydisk_geom hp ht₀ k hx.1 hx.2
    refine ⟨Or.inl (by linarith [hg.1.1, Real.pi_pos]),
            Or.inl (by linarith [hg.1.2.1, Real.pi_pos]),
            Or.inl (by linarith [hg.2.1.1, Real.pi_pos]),
            Or.inl (by linarith [hg.2.1.2.1, Real.pi_pos]), ?_, ?_⟩
    · intro h0
      have := hg.2.2.1; rw [h0, Complex.zero_re] at this
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      linarith
    · intro h0
      have := hg.2.2.2; rw [h0, Complex.zero_re] at this
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      linarith
  have hana_k : ∀ k x, x ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (t₀ : ℂ) (Real.pi / 4) →
      AnalyticAt ℂ (closedDenPair p k) x := by
    intro k x hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hslit_open k x hx
    have aSp : AnalyticAt ℂ (fun z : ℂ × ℂ => closedS ((closedCenter p k : ℂ) + z.2) z.1) x := by
      unfold closedS
      exact ((analyticAt_const.add analyticAt_snd).sub analyticAt_fst |>.cpow analyticAt_const h1).mul
        ((analyticAt_const.add analyticAt_snd).add analyticAt_fst |>.cpow analyticAt_const h2)
    have aSm : AnalyticAt ℂ (fun z : ℂ × ℂ => closedS ((closedCenter p k : ℂ) - z.2) z.1) x := by
      unfold closedS
      exact ((analyticAt_const.sub analyticAt_snd).sub analyticAt_fst |>.cpow analyticAt_const h3).mul
        ((analyticAt_const.sub analyticAt_snd).add analyticAt_fst |>.cpow analyticAt_const h4)
    unfold closedDenPair
    exact analyticAt_const.mul ((aSp.inv h5).sub (aSm.inv h6))
  refine analyticAt_tsum_prod hR hMs ?_ ?_ ?_ ?_
  · intro k x hx
    exact (hana_k k x hx).continuousAt.continuousWithinAt
  · intro k t ht a ha
    have hmem : (a, t) ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
        Metric.closedBall (t₀ : ℂ) (Real.pi / 4) := ⟨Metric.ball_subset_closedBall ha, ht⟩
    have hd : DifferentiableAt ℂ (closedDenPair p k) (a, t) := (hana_k k (a, t) hmem).differentiableAt
    have hg : DifferentiableAt ℂ (fun z : ℂ => (z, t)) a := by fun_prop
    have hcomp := hd.comp a hg
    exact hcomp
  · intro k a ha t ht
    have hmem : (a, t) ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
        Metric.closedBall (t₀ : ℂ) (Real.pi / 4) := ⟨ha, Metric.ball_subset_closedBall ht⟩
    have hd : DifferentiableAt ℂ (closedDenPair p k) (a, t) := (hana_k k (a, t) hmem).differentiableAt
    have hg : DifferentiableAt ℂ (fun w : ℂ => (a, w)) t := by fun_prop
    exact hd.comp t hg
  · intro k x hx
    have hg := closed_polydisk_geom hp ht₀ k hx.1 hx.2
    set ck : ℝ := closedCenter p k
    set Sp : ℂ := closedS ((ck : ℂ) + x.2) x.1
    set Sm : ℂ := closedS ((ck : ℂ) - x.2) x.1
    have hSp_re : (k + 1 : ℝ) * Real.pi / 2 ≤ Sp.re := hg.2.2.1
    have hSm_re : (k + 1 : ℝ) * Real.pi / 2 ≤ Sm.re := hg.2.2.2
    have hSp_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖Sp‖ := hSp_re.trans (Complex.re_le_norm _)
    have hSm_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖Sm‖ := hSm_re.trans (Complex.re_le_norm _)
    have hSum_norm : (k + 1 : ℝ) * Real.pi ≤ ‖Sp + Sm‖ := by
      calc (k + 1 : ℝ) * Real.pi ≤ Sp.re + Sm.re := by linarith
        _ = (Sp + Sm).re := by simp
        _ ≤ ‖Sp + Sm‖ := Complex.re_le_norm _
    have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
    have hSp_ne : Sp ≠ 0 := by intro h0; rw [h0, norm_zero] at hSp_norm; linarith
    have hSm_ne : Sm ≠ 0 := by intro h0; rw [h0, norm_zero] at hSm_norm; linarith
    have hSum_ne : Sp + Sm ≠ 0 := by intro h0; rw [h0, norm_zero] at hSum_norm; linarith
    have hrew : closedDenPair p k x =
        -Complex.I * ((-4 * (ck : ℂ) * x.2) / (Sp * Sm * (Sp + Sm))) := by
      unfold closedDenPair
      have hdiff : Sm ^ 2 - Sp ^ 2 = -4 * (ck : ℂ) * x.2 := by
        dsimp [Sm, Sp]
        rw [closedS_sq, closedS_sq]; ring
      rw [← hdiff]
      change -Complex.I * (Sp⁻¹ - Sm⁻¹) = _
      field_simp [hSp_ne, hSm_ne, hSum_ne]
      ring
    rw [hrew, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_mul (Sp * Sm), norm_mul Sp Sm]
    have hdt : ‖x.2‖ ≤ 3 * Real.pi / 2 := by
      have h1 : ‖x.2 - (t₀ : ℂ)‖ ≤ Real.pi / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
      calc ‖x.2‖ = ‖(x.2 - (t₀ : ℂ)) + (t₀ : ℂ)‖ := by ring_nf
        _ ≤ ‖x.2 - (t₀ : ℂ)‖ + ‖(t₀ : ℂ)‖ := norm_add_le _ _
        _ ≤ Real.pi / 4 + Real.pi := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        _ ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    have hck_pos : 0 < ck := by dsimp [ck]; unfold closedCenter; positivity
    have hck_le : ck ≤ ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi := by
      dsimp [ck]; unfold closedCenter
      push_cast
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith [Real.pi_pos, mul_nonneg hp_nn hk_nn]
    have hnum_le : ‖-4 * (ck : ℂ) * x.2‖ ≤ 6 * ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hck_pos]
      have h1 : 4 * ck * ‖x.2‖ ≤ 4 * (((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi) * (3 * Real.pi / 2) := by
        have ha1 : 4 * ck ≤ 4 * (((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi) := by linarith
        exact mul_le_mul ha1 hdt (norm_nonneg _) (by positivity)
      linarith
    have hden_ge : ((k + 1 : ℝ) * Real.pi) ^ 3 / 4 ≤ ‖Sp‖ * ‖Sm‖ * ‖Sp + Sm‖ := by
      have h1 := mul_le_mul hSp_norm hSm_norm (by positivity) (norm_nonneg _)
      have h2 := mul_le_mul h1 hSum_norm (by positivity) (by positivity)
      linarith
    calc ‖-4 * (ck : ℂ) * x.2‖ / (‖Sp‖ * ‖Sm‖ * ‖Sp + Sm‖)
        ≤ (6 * ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi ^ 2) / (((k + 1 : ℝ) * Real.pi) ^ 3 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 24 * ((p : ℝ) + 2) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hk0]; ring
      _ ≤ M k := by
          dsimp [M, C]
          gcongr
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) p]

/-- Analyticity of the paired closed-channel numerator sum at `(A, t₀)` for all `|t₀| ≤ π` (`L ≥ 1`). -/
theorem analyticAt_closedNumSum {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => ∑' k : ℕ, closedNumPair p L k x) (thresholdA p, t₀) := by
  have hR : (0 : ℝ) < Real.pi / 4 := by positivity
  -- Bound: `|closedRho(y, a)| ≤ |a| / Re(y + S(y, a)) ≤ ((p + 1) π) / ((k + 1) π) = (p + 1) / (k + 1)`.
  -- For large `k`, `|closedRho| ≤ 1`, so `|closedRho|^L ≤ |closedRho|`; for small `k` we use uniform bound.
  -- Even cleaner: for ALL `k ≥ 0`, `‖closedRho y a‖ ≤ (p + 1) / (k + 1)`? Wait: if `k` is small, `(p+1)/(k+1)` could exceed `1`!
  -- Wait: on our polydisk `|a| ≤ (p + 1/4) π + π/4 < (p + 1) π`, and `Re(y) ≥ (p + 2k + 2 - 5/4) π = (p + 2k + 3/4) π`,
  -- while `Re(S(y, a)) ≥ (k + 1) π / 2`, so `Re(y + S(y, a)) ≥ (p + 2k + 3/4 + (k+1)/2) π ≥ (p + 5/4) π > |a|`!
  -- WHOA!! `|a| ≤ (p + 1/2) π < (p + 5/4) π ≤ Re(y + S(y, a))` for ALL `k ≥ 0`!!
  -- So `‖closedRho(y, a)‖ ≤ 1` holds for EVERY `k ≥ 0`, AND `‖closedRho(y, a)‖ ≤ (p + 1) / (k + 1)`!
  set C : ℝ := 4 * ((p : ℝ) + 1) / Real.pi
  let M : ℕ → ℝ := fun k => C * ((k + 1 : ℝ) ^ 2)⁻¹
  have hMs : Summable M := by
    have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa [M, Nat.cast_add, Nat.cast_one] using hs.mul_left C
  have ha_ne : ∀ x : ℂ × ℂ, x ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (t₀ : ℂ) (Real.pi / 4) → x.1 ≠ 0 := by
    intro x hx h0
    have h1 : ‖x.1 - (thresholdA p : ℂ)‖ ≤ Real.pi / 4 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
    rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (thresholdA_pos hp)] at h1
    have hp1 : Real.pi ≤ thresholdA p := by
      unfold thresholdA; have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hana_k : ∀ k x, x ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (t₀ : ℂ) (Real.pi / 4) →
      AnalyticAt ℂ (closedNumPair p L k) x := by
    intro k x hx
    have hg := closed_polydisk_geom hp ht₀ k hx.1 hx.2
    have h1 : (closedCenter p k : ℂ) + x.2 - x.1 ∈ slitPlane := Or.inl (by linarith [hg.1.1, Real.pi_pos])
    have h2 : (closedCenter p k : ℂ) + x.2 + x.1 ∈ slitPlane := Or.inl (by linarith [hg.1.2.1, Real.pi_pos])
    have h3 : (closedCenter p k : ℂ) - x.2 - x.1 ∈ slitPlane := Or.inl (by linarith [hg.2.1.1, Real.pi_pos])
    have h4 : (closedCenter p k : ℂ) - x.2 + x.1 ∈ slitPlane := Or.inl (by linarith [hg.2.1.2.1, Real.pi_pos])
    have h5 : closedS ((closedCenter p k : ℂ) + x.2) x.1 ≠ 0 := by
      intro h0; have := hg.2.2.1; rw [h0, Complex.zero_re] at this
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      linarith
    have h6 : closedS ((closedCenter p k : ℂ) - x.2) x.1 ≠ 0 := by
      intro h0; have := hg.2.2.2; rw [h0, Complex.zero_re] at this
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      linarith
    have aSp : AnalyticAt ℂ (fun z : ℂ × ℂ => closedS ((closedCenter p k : ℂ) + z.2) z.1) x := by
      unfold closedS
      exact ((analyticAt_const.add analyticAt_snd).sub analyticAt_fst |>.cpow analyticAt_const h1).mul
        ((analyticAt_const.add analyticAt_snd).add analyticAt_fst |>.cpow analyticAt_const h2)
    have aSm : AnalyticAt ℂ (fun z : ℂ × ℂ => closedS ((closedCenter p k : ℂ) - z.2) z.1) x := by
      unfold closedS
      exact ((analyticAt_const.sub analyticAt_snd).sub analyticAt_fst |>.cpow analyticAt_const h3).mul
        ((analyticAt_const.sub analyticAt_snd).add analyticAt_fst |>.cpow analyticAt_const h4)
    have aRp : AnalyticAt ℂ (fun z : ℂ × ℂ => closedRho ((closedCenter p k : ℂ) + z.2) z.1) x :=
      ((analyticAt_const.add analyticAt_snd).sub aSp).div analyticAt_fst (ha_ne x hx)
    have aRm : AnalyticAt ℂ (fun z : ℂ × ℂ => closedRho ((closedCenter p k : ℂ) - z.2) z.1) x :=
      ((analyticAt_const.sub analyticAt_snd).sub aSm).div analyticAt_fst (ha_ne x hx)
    unfold closedNumPair
    exact analyticAt_const.mul
      (((aRp.pow L).div aSp h5).sub ((analyticAt_const.mul (aRm.pow L)).div aSm h6))
  refine analyticAt_tsum_prod hR hMs ?_ ?_ ?_ ?_
  · intro k x hx; exact (hana_k k x hx).continuousAt.continuousWithinAt
  · intro k t ht a ha
    have hd : DifferentiableAt ℂ (closedNumPair p L k) (a, t) :=
      (hana_k k (a, t) ⟨Metric.ball_subset_closedBall ha, ht⟩).differentiableAt
    have hg : DifferentiableAt ℂ (fun z : ℂ => (z, t)) a := by fun_prop
    have hcomp := hd.comp a hg
    exact hcomp
  · intro k a ha t ht
    have hd : DifferentiableAt ℂ (closedNumPair p L k) (a, t) :=
      (hana_k k (a, t) ⟨ha, Metric.ball_subset_closedBall ht⟩).differentiableAt
    have hg : DifferentiableAt ℂ (fun w : ℂ => (a, w)) t := by fun_prop
    exact hd.comp t hg
  · intro k x hx
    have hg := closed_polydisk_geom hp ht₀ k hx.1 hx.2
    set ck : ℝ := closedCenter p k
    set yp : ℂ := (ck : ℂ) + x.2
    set ym : ℂ := (ck : ℂ) - x.2
    have hda : ‖x.1‖ ≤ ((p : ℝ) + 1) * Real.pi := by
      have h1 : ‖x.1 - (thresholdA p : ℂ)‖ ≤ Real.pi / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
      calc ‖x.1‖ = ‖(x.1 - (thresholdA p : ℂ)) + (thresholdA p : ℂ)‖ := by ring_nf
        _ ≤ ‖x.1 - (thresholdA p : ℂ)‖ + ‖(thresholdA p : ℂ)‖ := norm_add_le _ _
        _ ≤ Real.pi / 4 + thresholdA p := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (thresholdA_pos hp)]; linarith
        _ ≤ ((p : ℝ) + 1) * Real.pi := by unfold thresholdA; linarith [Real.pi_pos]
    have hdt : |x.2.re| ≤ 5 * Real.pi / 4 := by
      have h1 : ‖x.2 - (t₀ : ℂ)‖ ≤ Real.pi / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
      have h2 : |x.2.re - t₀| ≤ Real.pi / 4 := by
        have := Complex.abs_re_le_norm (x.2 - (t₀ : ℂ)); simpa using this.trans h1
      have h3 : |x.2.re| ≤ |x.2.re - t₀| + |t₀| := by simpa using abs_add_le (x.2.re - t₀) t₀
      linarith
    have hck_eq : ck = (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi := by
      dsimp [ck]; unfold closedCenter; push_cast; ring
    have hbound_one : ∀ (y : ℂ), (k + 1 : ℝ) * Real.pi / 2 ≤ (closedS y x.1).re →
        (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi - 5 * Real.pi / 4 ≤ y.re →
        ‖closedRho y x.1 ^ L / closedS y x.1‖ ≤
          2 * ((p : ℝ) + 1) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      intro y hSre hyre
      have hS_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖closedS y x.1‖ :=
        hSre.trans (Complex.re_le_norm _)
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      have hadd_re1 : ((p : ℝ) + 1) * Real.pi ≤ (y + closedS y x.1).re := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [Complex.add_re]; nlinarith [Real.pi_pos]
      have hadd_re2 : (k + 1 : ℝ) * Real.pi ≤ (y + closedS y x.1).re := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        rw [Complex.add_re]; nlinarith [Real.pi_pos]
      have hadd_norm1 : ((p : ℝ) + 1) * Real.pi ≤ ‖y + closedS y x.1‖ :=
        hadd_re1.trans (Complex.re_le_norm _)
      have hadd_norm2 : (k + 1 : ℝ) * Real.pi ≤ ‖y + closedS y x.1‖ :=
        hadd_re2.trans (Complex.re_le_norm _)
      have hrho_eq : closedRho y x.1 * (y + closedS y x.1) = x.1 := by
        unfold closedRho
        have hx1 : x.1 ≠ 0 := ha_ne x hx
        have hsq : (y - closedS y x.1) * (y + closedS y x.1) = x.1 ^ 2 := by
          linear_combination -closedS_sq y x.1
        field_simp [hx1]
        exact hsq
      have hrho_norm : ‖closedRho y x.1‖ * ‖y + closedS y x.1‖ = ‖x.1‖ := by
        rw [← norm_mul, hrho_eq]
      have hrho_le1 : ‖closedRho y x.1‖ ≤ 1 := by
        nlinarith [norm_nonneg (closedRho y x.1), Real.pi_pos]
      have hrho_lek : ‖closedRho y x.1‖ ≤ ((p : ℝ) + 1) / (k + 1 : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < k + 1)]
        have h1 : ‖closedRho y x.1‖ * ((k + 1 : ℝ) * Real.pi) ≤ ((p : ℝ) + 1) * Real.pi := by
          calc ‖closedRho y x.1‖ * ((k + 1 : ℝ) * Real.pi)
              ≤ ‖closedRho y x.1‖ * ‖y + closedS y x.1‖ :=
                mul_le_mul_of_nonneg_left hadd_norm2 (norm_nonneg _)
            _ = ‖x.1‖ := hrho_norm
            _ ≤ ((p : ℝ) + 1) * Real.pi := hda
        nlinarith [Real.pi_pos]
      have hpow_le : ‖closedRho y x.1‖ ^ L ≤ ‖closedRho y x.1‖ := by
        obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
        rw [pow_succ']
        calc ‖closedRho y x.1‖ * ‖closedRho y x.1‖ ^ m
            ≤ ‖closedRho y x.1‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hrho_le1) (norm_nonneg _)
          _ = ‖closedRho y x.1‖ := mul_one _
      rw [norm_div, norm_pow]
      calc ‖closedRho y x.1‖ ^ L / ‖closedS y x.1‖
          ≤ (((p : ℝ) + 1) / (k + 1 : ℝ)) / ((k + 1 : ℝ) * Real.pi / 2) :=
            div_le_div₀ (by positivity) (hpow_le.trans hrho_lek) (by positivity) hS_norm
        _ = 2 * ((p : ℝ) + 1) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hpi, hk0]
    have hyp_re : (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi - 5 * Real.pi / 4 ≤ yp.re := by
      have : yp.re = ck + x.2.re := by simp [yp]
      rw [this, hck_eq]; linarith [(abs_le.mp hdt).1]
    have hym_re : (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi - 5 * Real.pi / 4 ≤ ym.re := by
      have : ym.re = ck - x.2.re := by simp [ym]
      rw [this, hck_eq]; linarith [(abs_le.mp hdt).2]
    have hbp := hbound_one yp hg.2.2.1 hyp_re
    have hbm := hbound_one ym hg.2.2.2 hym_re
    unfold closedNumPair
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hbm' : ‖(-1 : ℂ) ^ L * closedRho ym x.1 ^ L / closedS ym x.1‖ ≤
        2 * ((p : ℝ) + 1) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      rw [mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hbm
    calc ‖closedRho yp x.1 ^ L / closedS yp x.1 -
            (-1 : ℂ) ^ L * closedRho ym x.1 ^ L / closedS ym x.1‖
        ≤ ‖closedRho yp x.1 ^ L / closedS yp x.1‖ +
          ‖(-1 : ℂ) ^ L * closedRho ym x.1 ^ L / closedS ym x.1‖ := norm_sub_le _ _
      _ ≤ 2 * ((p : ℝ) + 1) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ +
          2 * ((p : ℝ) + 1) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := add_le_add hbp hbm'
      _ = M k := by dsimp [M, C]; ring

/-- Analyticity of every open channel `1 ≤ j < p` at `(A, t₀)` for all `|t₀| ≤ π`. -/
lemma analyticAt_openDen {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi) :
    AnalyticAt ℂ (openDen p j) (thresholdA p, t₀) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
  have hsubR : (1 : ℝ) ≤ (p : ℝ) - (j : ℝ) := by
    have : j + 1 ≤ p := hjp
    have h' : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  have h1 : (thresholdA p : ℂ) - openFreq p j t₀ ∈ slitPlane := by
    refine Or.inl ?_
    have hre : ((thresholdA p : ℂ) - openFreq p j (t₀ : ℂ)).re = 2 * (j : ℝ) * Real.pi - t₀ := by
      unfold thresholdA openFreq; simp; ring
    rw [hre]; nlinarith [(abs_le.mp ht₀).2, Real.pi_pos]
  have h2 : (thresholdA p : ℂ) + openFreq p j t₀ ∈ slitPlane := by
    refine Or.inl ?_
    have hre : ((thresholdA p : ℂ) + openFreq p j (t₀ : ℂ)).re = 2 * ((p : ℝ) - j) * Real.pi + t₀ := by
      unfold thresholdA openFreq; simp; ring
    rw [hre]; nlinarith [(abs_le.mp ht₀).1, Real.pi_pos]
  have aFreq : AnalyticAt ℂ (fun x : ℂ × ℂ => openFreq p j x.2) (thresholdA p, t₀) :=
    analyticAt_const.add analyticAt_snd
  have aSqrt : AnalyticAt ℂ (openSqrt p j) (thresholdA p, t₀) :=
    ((analyticAt_fst.sub aFreq).cpow analyticAt_const h1).mul
      ((analyticAt_fst.add aFreq).cpow analyticAt_const h2)
  have hne : openSqrt p j (thresholdA p, t₀) ≠ 0 := by
    intro h0
    have hsq : openSqrt p j (thresholdA p, t₀) ^ 2 =
        ((thresholdA p : ℂ) - openFreq p j t₀) * ((thresholdA p : ℂ) + openFreq p j t₀) := by
      unfold openSqrt; rw [mul_pow, cpow_half_sq, cpow_half_sq]
    rw [h0, zero_pow (by norm_num)] at hsq
    rcases mul_eq_zero.mp hsq.symm with ha | hb
    · exact slitPlane_ne_zero h1 ha
    · exact slitPlane_ne_zero h2 hb
  exact aSqrt.inv hne

lemma analyticAt_openNum {p L j : ℕ} (hp : 1 ≤ p) (hj1 : 1 ≤ j) (hjp : j < p)
    {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi) :
    AnalyticAt ℂ (openNum p L j) (thresholdA p, t₀) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
  have hsubR : (1 : ℝ) ≤ (p : ℝ) - (j : ℝ) := by
    have : j + 1 ≤ p := hjp
    have h' : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  have h1 : (thresholdA p : ℂ) - openFreq p j t₀ ∈ slitPlane := by
    refine Or.inl ?_
    have hre : ((thresholdA p : ℂ) - openFreq p j (t₀ : ℂ)).re = 2 * (j : ℝ) * Real.pi - t₀ := by
      unfold thresholdA openFreq; simp; ring
    rw [hre]; nlinarith [(abs_le.mp ht₀).2, Real.pi_pos]
  have h2 : (thresholdA p : ℂ) + openFreq p j t₀ ∈ slitPlane := by
    refine Or.inl ?_
    have hre : ((thresholdA p : ℂ) + openFreq p j (t₀ : ℂ)).re = 2 * ((p : ℝ) - j) * Real.pi + t₀ := by
      unfold thresholdA openFreq; simp; ring
    rw [hre]; nlinarith [(abs_le.mp ht₀).1, Real.pi_pos]
  have aFreq : AnalyticAt ℂ (fun x : ℂ × ℂ => openFreq p j x.2) (thresholdA p, t₀) :=
    analyticAt_const.add analyticAt_snd
  have aSqrt : AnalyticAt ℂ (openSqrt p j) (thresholdA p, t₀) :=
    ((analyticAt_fst.sub aFreq).cpow analyticAt_const h1).mul
      ((analyticAt_fst.add aFreq).cpow analyticAt_const h2)
  have aRho : AnalyticAt ℂ (openRho p j) (thresholdA p, t₀) :=
    (aFreq.add (analyticAt_const.mul aSqrt)).div analyticAt_fst
      (Complex.ofReal_ne_zero.mpr (thresholdA_pos hp).ne')
  exact (analyticAt_openDen hj1 hjp ht₀).mul (aRho.pow L)

theorem analyticAt_Dreg {p : ℕ} (hp : 1 ≤ p) {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi) :
    AnalyticAt ℂ (Dreg p) (thresholdA p, t₀) := by
  unfold Dreg
  have aOpen : AnalyticAt ℂ (fun x : ℂ × ℂ => ∑ j ∈ Finset.Ico 1 p, openDen p j x)
      (thresholdA p, t₀) := by
    refine Finset.analyticAt_fun_sum (Finset.Ico 1 p) (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    exact analyticAt_openDen hj.1 hj.2 ht₀
  exact (analyticAt_const.add aOpen).add (analyticAt_closedDenSum hp ht₀)

theorem analyticAt_Nreg {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {t₀ : ℝ} (ht₀ : |t₀| ≤ Real.pi) :
    AnalyticAt ℂ (Nreg p L) (thresholdA p, t₀) := by
  unfold Nreg
  have aOpen : AnalyticAt ℂ (fun x : ℂ × ℂ => ∑ j ∈ Finset.Ico 1 p, openNum p L j x)
      (thresholdA p, t₀) := by
    refine Finset.analyticAt_fun_sum (Finset.Ico 1 p) (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    exact analyticAt_openNum hp hj.1 hj.2 ht₀
  exact aOpen.add (analyticAt_closedNumSum hp hL ht₀)

/-- Value of `openSqrt p j` at `(A, 0)` equals `d_j p j`. -/
lemma openSqrt_at_zero {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    openSqrt p j (thresholdA p, 0) = (d_j p j : ℂ) := by
  unfold openSqrt thresholdA openFreq d_j
  dsimp only
  have h1 : (((p : ℝ) * Real.pi : ℝ) : ℂ) - (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + 0) =
      ((2 * (j : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have h2 : (((p : ℝ) * Real.pi : ℝ) : ℂ) + (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + 0) =
      ((2 * ((p - j : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by
    have hsub : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hjp.le
    rw [hsub]; push_cast; ring
  rw [h1, h2, cpow_half_ofReal (by positivity), cpow_half_ofReal (by positivity),
    ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 1
  have hmul : 2 * (j : ℝ) * Real.pi * (2 * ((p - j : ℕ) : ℝ) * Real.pi) =
      (2 * Real.pi) ^ 2 * ((j : ℝ) * ((p - j : ℕ) : ℝ)) := by ring
  rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma Dreg_at_zero (p : ℕ) : Dreg p (thresholdA p, 0) = (R_val p : ℂ) := by
  unfold Dreg R_val
  have hclosed : ∀ k : ℕ, closedDenPair p k (thresholdA p, 0) = 0 := by
    intro k; unfold closedDenPair; simp
  simp_rw [hclosed, tsum_zero, add_zero]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  unfold openDen
  rw [openSqrt_at_zero hj.1 hj.2]

lemma Nreg_at_zero_even {p L : ℕ} (hp : 1 ≤ p) (hL : Even L) :
    Nreg p L (thresholdA p, 0) - (R_val p : ℂ) = (H_val p L : ℂ) := by
  unfold Nreg R_val H_val
  have hclosed : ∀ k : ℕ, closedNumPair p L k (thresholdA p, 0) = 0 := by
    intro k; unfold closedNumPair
    rw [hL.neg_one_pow]; simp
  simp_rw [hclosed, tsum_zero, add_zero]
  have hterm : ∀ j ∈ Finset.Ico 1 p,
      openNum p L j (thresholdA p, 0) =
        Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    unfold openNum openDen openRho
    rw [openSqrt_at_zero hj.1 hj.2]
    have hA : 0 < thresholdA p := thresholdA_pos hp
    have hfreq : openFreq p j 0 = (((p : ℝ) - 2 * (j : ℝ)) * Real.pi : ℝ) := by
      unfold openFreq; push_cast; ring
    have hin : |((p : ℝ) - 2 * (j : ℝ)) * Real.pi| < thresholdA p := by
      unfold thresholdA
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
      have hjp : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hj.2
      exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) Real.pi_pos
    have hd_eq : bandD (thresholdA p) (((p : ℝ) - 2 * (j : ℝ)) * Real.pi) = d_j p j := by
      unfold bandD thresholdA d_j
      have hsub : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
      have hid : ((p : ℝ) * Real.pi) ^ 2 - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi) ^ 2 =
          (2 * Real.pi) ^ 2 * ((j : ℝ) * ((p - j : ℕ) : ℝ)) := by
        rw [hsub]; ring
      rw [hid, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hrho_eq : (openFreq p j 0 + Complex.I * (d_j p j : ℂ)) / (thresholdA p : ℂ) =
        Complex.exp (Complex.I * Real.arccos (1 - 2 * (j : ℝ) / p)) := by
      have h1 := chanRho_in_band_eq_exp hA hin
      unfold chanRho at h1
      rw [if_pos hin, hd_eq] at h1
      rw [hfreq, h1]
      congr 2
      unfold thresholdA
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hp0, hpi]
    rw [hrho_eq, ← Complex.exp_natCast_mul]
    have harg : (L : ℂ) * (Complex.I * (Real.arccos (1 - 2 * (j : ℝ) / p) : ℂ)) =
        Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p) := by ring
    rw [harg, ← div_eq_inv_mul]
  rw [Finset.sum_congr rfl hterm]
  have hsum_real : ∑ j ∈ Finset.Ico 1 p,
      Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ) =
      ∑ j ∈ Finset.Ico 1 p,
        ((Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) / (d_j p j : ℂ)) := by
    have hpair : ∑ j ∈ Finset.Ico 1 p,
        Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ) =
        ∑ j ∈ Finset.Ico 1 p,
          Complex.exp (-Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ) := by
      refine Finset.sum_nbij (fun j : ℕ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb h
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        dsimp only at h; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨p - j, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hd_symm : d_j p (p - j) = d_j p j := by
          unfold d_j
          have hsub : p - (p - j) = j := by omega
          rw [hsub, mul_comm ((p - j : ℕ) : ℝ)]
        have harg_symm : 1 - 2 * ((p - j : ℕ) : ℝ) / p = -(1 - 2 * (j : ℝ) / p) := by
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
          rw [hsub]; field_simp [hp0]; ring
        rw [hd_symm, harg_symm, Real.arccos_neg]
        congr 1
        have hpiL : Complex.exp (-Complex.I * (L : ℂ) * Real.pi) = 1 := by
          obtain ⟨m, rfl⟩ := hL
          have : -Complex.I * ((m + m : ℕ) : ℂ) * (Real.pi : ℂ) =
              -((m : ℂ) * (2 * Real.pi * Complex.I)) := by push_cast; ring
          rw [this, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
        have hexp_split : -Complex.I * (L : ℂ) * ((Real.pi - Real.arccos (1 - 2 * (j : ℝ) / p) : ℝ) : ℂ) =
            -Complex.I * (L : ℂ) * Real.pi + Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p) := by
          push_cast; ring
        rw [hexp_split, Complex.exp_add, hpiL, one_mul]
    have havg : (2 : ℂ) * ∑ j ∈ Finset.Ico 1 p,
        Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ) =
        (2 : ℂ) * ∑ j ∈ Finset.Ico 1 p,
          ((Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) / (d_j p j : ℂ)) := by
      have h1 : (2 : ℂ) * ∑ j ∈ Finset.Ico 1 p,
          Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ) =
          (∑ j ∈ Finset.Ico 1 p,
            Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ)) +
          (∑ j ∈ Finset.Ico 1 p,
            Complex.exp (-Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) / (d_j p j : ℂ)) := by
        rw [← hpair]; ring
      rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hcos : 2 * (Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) =
          Complex.exp (Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) +
          Complex.exp (-Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p)) := by
        rw [Complex.ofReal_cos, Complex.cos]
        have he1 : (((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p) : ℝ) : ℂ) * Complex.I =
            Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p) := by push_cast; ring
        have he2 : -((((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p) : ℝ) : ℂ)) * Complex.I =
            -Complex.I * (L : ℂ) * Real.arccos (1 - 2 * (j : ℝ) / p) := by push_cast; ring
        rw [he1, he2]; ring
      rw [← add_div, ← mul_div_assoc, hcos]
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) havg
  rw [hsum_real]
  have hsub : (∑ j ∈ Finset.Ico 1 p,
      (Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) / (d_j p j : ℂ)) -
      (1 / 2 + ∑ j ∈ Finset.Ico 1 p, ((d_j p j : ℂ))⁻¹) =
      -1 / 2 + ∑ j ∈ Finset.Ico 1 p,
        ((Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) - 1) / (d_j p j : ℂ) := by
    have hsum_sub : (∑ j ∈ Finset.Ico 1 p,
        (Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) / (d_j p j : ℂ)) -
        (∑ j ∈ Finset.Ico 1 p, ((d_j p j : ℂ))⁻¹) =
        ∑ j ∈ Finset.Ico 1 p,
          ((Real.cos ((L : ℝ) * Real.arccos (1 - 2 * (j : ℝ) / p)) : ℂ) - 1) / (d_j p j : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [sub_div, one_div]
    linear_combination hsum_sub
  simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_inv] using hsub

/-- Reflection symmetry `Dreg (conj a, -conj t) = conj (Dreg (a, t))` near `(A, 0)`. -/
theorem Dreg_reflection {p : ℕ} (hp : 1 ≤ p) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 ((thresholdA p : ℂ), 0),
      Dreg p (conj x.1, -conj x.2) = conj (Dreg p x) := by
  have hmem : Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (0 : ℂ) (Real.pi / 4) ∈ 𝓝 ((thresholdA p : ℂ), (0 : ℂ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds _ (by positivity))
      (Metric.closedBall_mem_nhds _ (by positivity))
  filter_upwards [hmem] with x hx
  have hda : ‖x.1 - (thresholdA p : ℂ)‖ ≤ Real.pi / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
  have hdt : ‖x.2‖ ≤ Real.pi / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
  have ha_re : thresholdA p - Real.pi / 4 ≤ x.1.re := by
    have h1 := Complex.abs_re_le_norm (x.1 - (thresholdA p : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp (h1.trans hda)).1]
  have ht_re : |x.2.re| ≤ Real.pi / 4 := (Complex.abs_re_le_norm x.2).trans hdt
  have hconj_cpow : ∀ {z : ℂ}, z ∈ slitPlane → (conj z) ^ (2⁻¹ : ℂ) = conj (z ^ (2⁻¹ : ℂ)) := by
    intro z hz
    simp [map_ofNat, Complex.conj_cpow z _ (Complex.slitPlane_arg_ne_pi hz)]
  -- 1. Open channels satisfy reflection via `j ↦ p - j`
  have hopen : ∑ j ∈ Finset.Ico 1 p, openDen p j (conj x.1, -conj x.2) =
      conj (∑ j ∈ Finset.Ico 1 p, openDen p j x) := by
    rw [map_sum]
    refine Finset.sum_nbij (fun j : ℕ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨p - j, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
      have hsubR : (1 : ℝ) ≤ (p : ℝ) - (j : ℝ) := by
        have h' : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hj.2
        linarith
      have hfreq_rel : openFreq p j (-conj x.2) = -conj (openFreq p (p - j) x.2) := by
        unfold openFreq
        have hcast : ((p - j : ℕ) : ℂ) = (p : ℂ) - (j : ℂ) := Nat.cast_sub hj.2.le
        rw [hcast]
        simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, Complex.conj_ofReal]
        ring
      have h1_slit : x.1 + openFreq p (p - j) x.2 ∈ slitPlane := by
        refine Or.inl ?_
        have hcast : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
        have hre : (x.1 + openFreq p (p - j) x.2).re =
            x.1.re + (2 * (j : ℝ) - (p : ℝ)) * Real.pi + x.2.re := by
          unfold openFreq; simp [hcast]; ring
        rw [hre]; unfold thresholdA at ha_re
        nlinarith [(abs_le.mp ht_re).1, Real.pi_pos]
      have h2_slit : x.1 - openFreq p (p - j) x.2 ∈ slitPlane := by
        refine Or.inl ?_
        have hcast : ((p - j : ℕ) : ℝ) = (p : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
        have hre : (x.1 - openFreq p (p - j) x.2).re =
            x.1.re + ((p : ℝ) - 2 * (j : ℝ)) * Real.pi - x.2.re := by
          unfold openFreq; simp [hcast]; ring
        rw [hre]; unfold thresholdA at ha_re
        nlinarith [(abs_le.mp ht_re).2, Real.pi_pos]
      unfold openDen openSqrt
      rw [hfreq_rel, sub_neg_eq_add, ← sub_eq_add_neg]
      have ha1 : conj x.1 + conj (openFreq p (p - j) x.2) = conj (x.1 + openFreq p (p - j) x.2) := by
        simp
      have ha2 : conj x.1 - conj (openFreq p (p - j) x.2) = conj (x.1 - openFreq p (p - j) x.2) := by
        simp
      rw [ha1, ha2, hconj_cpow h1_slit, hconj_cpow h2_slit, map_inv₀, map_mul, mul_comm]
  -- 2. Closed channel pairs satisfy reflection termwise
  have hclosed_term : ∀ k : ℕ, closedDenPair p k (conj x.1, -conj x.2) =
      conj (closedDenPair p k x) := by
    intro k
    have hg := closed_polydisk_geom hp (by simp; positivity : |(0 : ℝ)| ≤ Real.pi) k hx.1
      (by simpa using hx.2)
    have h1 : (closedCenter p k : ℂ) + x.2 - x.1 ∈ slitPlane := Or.inl (by linarith [hg.1.1, Real.pi_pos])
    have h2 : (closedCenter p k : ℂ) + x.2 + x.1 ∈ slitPlane := Or.inl (by linarith [hg.1.2.1, Real.pi_pos])
    have h3 : (closedCenter p k : ℂ) - x.2 - x.1 ∈ slitPlane := Or.inl (by linarith [hg.2.1.1, Real.pi_pos])
    have h4 : (closedCenter p k : ℂ) - x.2 + x.1 ∈ slitPlane := Or.inl (by linarith [hg.2.1.2.1, Real.pi_pos])
    have hSp : closedS ((closedCenter p k : ℂ) + (-conj x.2)) (conj x.1) =
        conj (closedS ((closedCenter p k : ℂ) - x.2) x.1) := by
      unfold closedS
      have e1 : (closedCenter p k : ℂ) + -conj x.2 - conj x.1 =
          conj ((closedCenter p k : ℂ) - x.2 - x.1) := by simp; ring
      have e2 : (closedCenter p k : ℂ) + -conj x.2 + conj x.1 =
          conj ((closedCenter p k : ℂ) - x.2 + x.1) := by simp; ring
      rw [e1, e2, hconj_cpow h3, hconj_cpow h4, map_mul]
    have hSm : closedS ((closedCenter p k : ℂ) - (-conj x.2)) (conj x.1) =
        conj (closedS ((closedCenter p k : ℂ) + x.2) x.1) := by
      unfold closedS
      have e1 : (closedCenter p k : ℂ) - -conj x.2 - conj x.1 =
          conj ((closedCenter p k : ℂ) + x.2 - x.1) := by simp
      have e2 : (closedCenter p k : ℂ) - -conj x.2 + conj x.1 =
          conj ((closedCenter p k : ℂ) + x.2 + x.1) := by simp
      rw [e1, e2, hconj_cpow h1, hconj_cpow h2, map_mul]
    unfold closedDenPair
    rw [hSp, hSm]
    simp only [map_mul, map_neg, Complex.conj_I, map_sub, map_inv₀]
    ring
  have hclosed : ∑' k : ℕ, closedDenPair p k (conj x.1, -conj x.2) =
      conj (∑' k : ℕ, closedDenPair p k x) := by
    simp_rw [hclosed_term]
    exact (Complex.conjCLE.map_tsum (f := fun k => closedDenPair p k x)).symm
  unfold Dreg
  rw [hopen, hclosed]
  simp [map_ofNat]

/-- Explicit instantiation of `QD.Channels` for any threshold `A = p π` (`p ≥ 1`) and `L ≥ 1`. -/
def mkChannels (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) : QD.Channels where
  A := thresholdA p
  pos := thresholdA_pos hp
  L := L
  R := R_val p
  rpos := R_val_pos p
  H := H_val p L
  Dreg := Dreg p
  Nreg := Nreg p L
  ad := analyticAt_Dreg hp (by simp; positivity)
  an := analyticAt_Nreg hp hL (by simp; positivity)
  d0 := Dreg_at_zero p
  n0 := Nreg_at_zero_even hp
  reflection := Dreg_reflection hp

end RegularChannels

/-!
## Part 3: Full boundary decomposition and instantiation of `QD.Separated`
-/

section SeparatedInstantiation

/-- Real-point decomposition of `D_a(a, A + t)` into `Dreg(a, t)` plus the two edge channels
`m = 0` (`A + t`) and `m = -p` (`-A + t`), for `|a - A| ≤ π / 4` and `|t| ≤ 5 π / 4`. -/
theorem D_a_eq_Dreg_add_edges {p : ℕ} (hp : 1 ≤ p) {a t : ℝ}
    (ha : |a - thresholdA p| ≤ Real.pi / 4) (ht : |t| ≤ 5 * Real.pi / 4) :
    D_a a (thresholdA p + t) =
      Dreg p (a, t) + chanDen a (thresholdA p + t) + chanDen a (-thresholdA p + t) := by
  have ha_pos : 0 < a := by
    have hA : Real.pi ≤ thresholdA p := by
      unfold thresholdA; have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith [Real.pi_pos]
    linarith [(abs_le.mp ha).1, Real.pi_pos]
  let f : ℤ → ℂ := fun m => chanDen a (thresholdA p + t + 2 * Real.pi * m)
  have hneg : Tendsto (fun m : ℕ => f (-(m : ℤ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := thresholdA p + |t| + a + 2
    refine ⟨Nat.ceil ((B + ε⁻¹) / Real.pi) + 1, fun m hm => ?_⟩
    have hm_ge : (B + ε⁻¹) / Real.pi ≤ (m : ℝ) := by
      have : Nat.ceil ((B + ε⁻¹) / Real.pi) ≤ m := by omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr this)
    have hmpi : B + ε⁻¹ ≤ (m : ℝ) * Real.pi := by
      have := (div_le_iff₀ Real.pi_pos).mp hm_ge
      linarith
    set x : ℝ := thresholdA p + t + 2 * Real.pi * ((-(m : ℤ) : ℤ) : ℝ)
    have hx_lt : x < -a - ε⁻¹ := by
      have hx_eq : x = thresholdA p + t - 2 * ((m : ℝ) * Real.pi) := by
        dsimp [x]; push_cast; ring
      rw [hx_eq]
      dsimp [B] at hmpi
      linarith [(abs_le.mp ht).2, thresholdA_pos hp, inv_pos.mpr hε, le_abs_self t, abs_nonneg t]
    have hx_out : a < |x| := by
      rw [abs_of_neg (by linarith [inv_pos.mpr hε])]
      linarith [inv_pos.mpr hε]
    have hf_eq : f (-(m : ℤ)) = -Complex.I * ((-1 : ℝ) / Real.sqrt (x ^ 2 - a ^ 2) : ℝ) := by
      change chanDen a x = _
      unfold chanDen outH
      rw [if_neg (not_lt.mpr hx_out.le), if_pos hx_out,
        if_neg (not_le.mpr (by linarith [inv_pos.mpr hε] : x < 0))]
    rw [dist_zero_right, hf_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos (Real.sqrt_pos.mpr (by nlinarith [sq_abs x]))]
    have hsq_gt : ε⁻¹ < Real.sqrt (x ^ 2 - a ^ 2) := by
      have h1 : (ε⁻¹) ^ 2 < x ^ 2 - a ^ 2 := by nlinarith [inv_pos.mpr hε]
      calc ε⁻¹ = Real.sqrt ((ε⁻¹) ^ 2) := (Real.sqrt_sq (inv_pos.mpr hε).le).symm
        _ < Real.sqrt (x ^ 2 - a ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
    have hinv_lt : 1 / Real.sqrt (x ^ 2 - a ^ 2) < ε := by
      rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by nlinarith [sq_abs x])) hε]
      exact hsq_gt
    exact hinv_lt
  have hclosed_eq : ∀ k : ℕ, f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)) =
      closedDenPair p k (a, t) := by
    intro k
    set ck : ℝ := closedCenter p k
    have hxp : thresholdA p + t + 2 * Real.pi * ((k + 1 : ℕ) : ℤ) = ck + t := by
      dsimp [ck]; unfold thresholdA closedCenter; push_cast; ring
    have hxm : thresholdA p + t + 2 * Real.pi * ((-(p : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -(ck - t) := by
      dsimp [ck]; unfold thresholdA closedCenter; push_cast; ring
    have hck_ge : thresholdA p + 2 * Real.pi ≤ ck := by
      dsimp [ck]; unfold closedCenter thresholdA; push_cast
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
    have hxp_gt : a < ck + t := by linarith [(abs_le.mp ha).2, (abs_le.mp ht).1, Real.pi_pos]
    have hxm_gt : a < ck - t := by linarith [(abs_le.mp ha).2, (abs_le.mp ht).2, Real.pi_pos]
    have hSp : closedS ((ck : ℂ) + (t : ℂ)) (a : ℂ) = (Real.sqrt ((ck + t) ^ 2 - a ^ 2) : ℂ) := by
      unfold closedS
      have e1 : (ck : ℂ) + (t : ℂ) - (a : ℂ) = ((ck + t - a : ℝ) : ℂ) := by push_cast; rfl
      have e2 : (ck : ℂ) + (t : ℂ) + (a : ℂ) = ((ck + t + a : ℝ) : ℂ) := by push_cast; rfl
      rw [e1, e2, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
        ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
      congr 2; ring
    have hSm : closedS ((ck : ℂ) - (t : ℂ)) (a : ℂ) = (Real.sqrt ((ck - t) ^ 2 - a ^ 2) : ℂ) := by
      unfold closedS
      have e1 : (ck : ℂ) - (t : ℂ) - (a : ℂ) = ((ck - t - a : ℝ) : ℂ) := by push_cast; rfl
      have e2 : (ck : ℂ) - (t : ℂ) + (a : ℂ) = ((ck - t + a : ℝ) : ℂ) := by push_cast; rfl
      rw [e1, e2, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
        ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
      congr 2; ring
    have hfp : f ((k + 1 : ℕ) : ℤ) = -Complex.I * (closedS ((ck : ℂ) + (t : ℂ)) (a : ℂ))⁻¹ := by
      change chanDen a (thresholdA p + t + 2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ)) = _
      rw [hxp, hSp]; unfold chanDen outH
      have habs : a < |ck + t| := by rw [abs_of_pos (by linarith)]; exact hxp_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos habs, if_pos (by linarith : 0 ≤ ck + t)]
      push_cast; ring
    have hfm : f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)) =
        Complex.I * (closedS ((ck : ℂ) - (t : ℂ)) (a : ℂ))⁻¹ := by
      change chanDen a (thresholdA p + t + 2 * Real.pi * ((-(p : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = _
      rw [hxm, hSm]; unfold chanDen outH
      have habs : a < |-(ck - t)| := by rw [abs_neg, abs_of_pos (by linarith)]; exact hxm_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos habs, if_neg (not_le.mpr (by linarith : -(ck - t) < 0))]
      have hsq : (-(ck - t)) ^ 2 = (ck - t) ^ 2 := neg_sq _
      rw [hsq]; push_cast; ring
    rw [hfp, hfm]; unfold closedDenPair; ring
  have hsp : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ))) := by
    simp_rw [hclosed_eq]
    set t₀ : ℝ := max (-Real.pi) (min Real.pi t)
    have ht₀ : |t₀| ≤ Real.pi := by
      rw [abs_le]
      refine ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
    have ht_dist : |t - t₀| ≤ Real.pi / 4 := by
      dsimp [t₀]
      rw [abs_le] at ht ⊢
      constructor
      · by_cases h1 : t ≤ Real.pi
        · rw [min_eq_right h1]
          by_cases h2 : -Real.pi ≤ t
          · rw [max_eq_right h2]; linarith [Real.pi_pos]
          · rw [max_eq_left (le_of_not_ge h2)]; linarith
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by linarith [Real.pi_pos])]; linarith
      · by_cases h1 : t ≤ Real.pi
        · rw [min_eq_right h1]
          by_cases h2 : -Real.pi ≤ t
          · rw [max_eq_right h2]; linarith [Real.pi_pos]
          · rw [max_eq_left (le_of_not_ge h2)]; linarith
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by linarith [Real.pi_pos])]; linarith
    have hmem : ((a : ℂ), (t : ℂ)) ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
        Metric.closedBall (t₀ : ℂ) (Real.pi / 4) := by
      constructor
      · rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ha
      · rw [Metric.mem_closedBall, dist_eq_norm]
        simpa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ht_dist
    set C : ℝ := 48 * ((p : ℝ) + 2) / Real.pi
    have hsM : Summable (fun k : ℕ => C * ((k + 1 : ℝ) ^ 2)⁻¹) := by
      have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      simpa [Nat.cast_add, Nat.cast_one] using hs.mul_left C
    refine Summable.of_norm_bounded hsM (fun k => ?_)
    have hg := closed_polydisk_geom hp ht₀ k hmem.1 hmem.2
    set ck : ℝ := closedCenter p k
    set Sp : ℂ := closedS ((ck : ℂ) + t) a
    set Sm : ℂ := closedS ((ck : ℂ) - t) a
    have hSp_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖Sp‖ := hg.2.2.1.trans (Complex.re_le_norm _)
    have hSm_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖Sm‖ := hg.2.2.2.trans (Complex.re_le_norm _)
    have hSum_norm : (k + 1 : ℝ) * Real.pi ≤ ‖Sp + Sm‖ := by
      calc (k + 1 : ℝ) * Real.pi ≤ Sp.re + Sm.re := by linarith [hg.2.2.1, hg.2.2.2]
        _ = (Sp + Sm).re := by simp
        _ ≤ ‖Sp + Sm‖ := Complex.re_le_norm _
    have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
    have hSp_ne : Sp ≠ 0 := by intro h0; rw [h0, norm_zero] at hSp_norm; linarith
    have hSm_ne : Sm ≠ 0 := by intro h0; rw [h0, norm_zero] at hSm_norm; linarith
    have hSum_ne : Sp + Sm ≠ 0 := by intro h0; rw [h0, norm_zero] at hSum_norm; linarith
    have hrew : closedDenPair p k (a, t) =
        -Complex.I * ((-4 * (ck : ℂ) * (t : ℂ)) / (Sp * Sm * (Sp + Sm))) := by
      unfold closedDenPair
      have hdiff : Sm ^ 2 - Sp ^ 2 = -4 * (ck : ℂ) * (t : ℂ) := by
        dsimp [Sm, Sp]; rw [closedS_sq, closedS_sq]; ring
      rw [← hdiff]
      change -Complex.I * (Sp⁻¹ - Sm⁻¹) = _
      field_simp [hSp_ne, hSm_ne, hSum_ne]; ring
    rw [hrew, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_mul (Sp * Sm), norm_mul Sp Sm]
    have hck_pos : 0 < ck := by dsimp [ck]; unfold closedCenter; positivity
    have hck_le : ck ≤ ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi := by
      dsimp [ck]; unfold closedCenter; push_cast
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith [Real.pi_pos, mul_nonneg hp_nn hk_nn]
    have hnum_le : ‖-4 * (ck : ℂ) * (t : ℂ)‖ ≤ 6 * ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hck_pos]
      have h1 : 4 * ck * |t| ≤ 4 * (((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi) * (5 * Real.pi / 4) :=
        mul_le_mul (by linarith) ht (abs_nonneg _) (by positivity)
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) k]
    have hden_ge : ((k + 1 : ℝ) * Real.pi) ^ 3 / 4 ≤ ‖Sp‖ * ‖Sm‖ * ‖Sp + Sm‖ := by
      have h1 := mul_le_mul hSp_norm hSm_norm (by positivity) (norm_nonneg _)
      have h2 := mul_le_mul h1 hSum_norm (by positivity) (by positivity)
      linarith
    calc ‖-4 * (ck : ℂ) * (t : ℂ)‖ / (‖Sp‖ * ‖Sm‖ * ‖Sp + Sm‖)
        ≤ (6 * ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi ^ 2) / (((k + 1 : ℝ) * Real.pi) ^ 3 / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 24 * ((p : ℝ) + 2) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hk0]; ring
      _ ≤ C * ((k + 1 : ℝ) ^ 2)⁻¹ := by
          dsimp [C]; gcongr; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) p]
  have hs : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) := by
    set C0 : ℝ := 16 * (thresholdA p + 2 * Real.pi + 1) / Real.pi
    have hsM : Summable (fun n : ℕ => C0 * ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      simpa [Nat.cast_add, Nat.cast_one] using h1.mul_left C0
    refine (summable_nat_add_iff (2 * p + 4)).mp (Summable.of_norm_bounded
      ((summable_nat_add_iff (2 * p + 4)).mpr hsM) (fun n => ?_))
    set m : ℕ := n + (2 * p + 4)
    set ω : ℝ := thresholdA p + t
    have hω_le : |ω| ≤ thresholdA p + 2 * Real.pi := by
      dsimp [ω]
      calc |thresholdA p + t| ≤ |thresholdA p| + |t| := abs_add_le _ _
        _ = thresholdA p + |t| := by rw [abs_of_pos (thresholdA_pos hp)]
        _ ≤ thresholdA p + 2 * Real.pi := by linarith [Real.pi_pos]
    set cR : ℝ := 2 * Real.pi * (m + 1 : ℝ)
    have hcR_ge : 2 * (thresholdA p + 2 * Real.pi + a) ≤ cR := by
      dsimp [cR, m]; unfold thresholdA at ha ⊢
      push_cast
      have h1 : a ≤ (p : ℝ) * Real.pi + Real.pi / 4 := by linarith [(abs_le.mp ha).2]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [Real.pi_pos]
    have hxp_gt : a < ω + cR := by linarith [(abs_le.mp hω_le).1, thresholdA_pos hp, Real.pi_pos]
    have hxm_gt : a < cR - ω := by linarith [(abs_le.mp hω_le).2, thresholdA_pos hp, Real.pi_pos]
    have hfp : f ((m + 1 : ℕ) : ℤ) = -Complex.I * (Real.sqrt ((ω + cR) ^ 2 - a ^ 2) : ℂ)⁻¹ := by
      change chanDen a (thresholdA p + t + 2 * Real.pi * (((m + 1 : ℕ) : ℤ) : ℝ)) = _
      have hrew : thresholdA p + t + 2 * Real.pi * (((m + 1 : ℕ) : ℤ) : ℝ) = ω + cR := by
        dsimp [ω, cR]; push_cast; ring
      rw [hrew]; unfold chanDen outH
      have habs : a < |ω + cR| := by rw [abs_of_pos (by linarith)]; exact hxp_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos habs, if_pos (by linarith : 0 ≤ ω + cR)]
      push_cast; ring
    have hfm : f (-((m + 1 : ℕ) : ℤ)) = Complex.I * (Real.sqrt ((cR - ω) ^ 2 - a ^ 2) : ℂ)⁻¹ := by
      change chanDen a (thresholdA p + t + 2 * Real.pi * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = _
      have hrew : thresholdA p + t + 2 * Real.pi * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -(cR - ω) := by
        dsimp [ω, cR]; push_cast; ring
      rw [hrew]; unfold chanDen outH
      have habs : a < |-(cR - ω)| := by rw [abs_neg, abs_of_pos (by linarith)]; exact hxm_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos habs, if_neg (not_le.mpr (by linarith : -(cR - ω) < 0))]
      have hsq : (-(cR - ω)) ^ 2 = (cR - ω) ^ 2 := neg_sq _
      rw [hsq]; push_cast; ring
    rw [hfp, hfm]
    set sp : ℝ := Real.sqrt ((ω + cR) ^ 2 - a ^ 2)
    set sm : ℝ := Real.sqrt ((cR - ω) ^ 2 - a ^ 2)
    have hsp_ge : cR / 4 ≤ sp := by
      have h1 : (cR / 4) ^ 2 ≤ (ω + cR) ^ 2 - a ^ 2 := by nlinarith [(abs_le.mp hω_le).1, Real.pi_pos]
      calc cR / 4 = Real.sqrt ((cR / 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((ω + cR) ^ 2 - a ^ 2) := Real.sqrt_le_sqrt h1
    have hsm_ge : cR / 4 ≤ sm := by
      have h1 : (cR / 4) ^ 2 ≤ (cR - ω) ^ 2 - a ^ 2 := by nlinarith [(abs_le.mp hω_le).2, Real.pi_pos]
      calc cR / 4 = Real.sqrt ((cR / 4) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((cR - ω) ^ 2 - a ^ 2) := Real.sqrt_le_sqrt h1
    have hsp_pos : 0 < sp := by linarith [Real.pi_pos]
    have hsm_pos : 0 < sm := by linarith [Real.pi_pos]
    have hrew : -Complex.I * (sp : ℂ)⁻¹ + Complex.I * (sm : ℂ)⁻¹ =
        -Complex.I * (((-4 * cR * ω) / (sp * sm * (sp + sm)) : ℝ) : ℂ) := by
      have hdiff : sm ^ 2 - sp ^ 2 = -4 * cR * ω := by
        dsimp [sp, sm]
        rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]; ring
      have hreal : sp⁻¹ - sm⁻¹ = (-4 * cR * ω) / (sp * sm * (sp + sm)) := by
        rw [← hdiff]
        field_simp [hsp_pos.ne', hsm_pos.ne', (add_pos hsp_pos hsm_pos).ne']
        ring
      rw [← hreal]; push_cast; ring
    rw [hrew, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by positivity : 0 < cR), abs_of_pos (by positivity : 0 < sp * sm * (sp + sm))]
    have hden_ge : cR ^ 3 / 32 ≤ sp * sm * (sp + sm) := by
      have h1 := mul_le_mul hsp_ge hsm_ge (by positivity) hsp_pos.le
      have h2 := mul_le_mul h1 (by linarith : cR / 2 ≤ sp + sm) (by positivity) (by positivity)
      linarith
    have hcR_sq : cR ^ 2 = 4 * Real.pi ^ 2 * (m + 1 : ℝ) ^ 2 := by dsimp [cR]; ring
    have hpos0 : 0 ≤ thresholdA p + 2 * Real.pi + 1 := by linarith [thresholdA_pos hp, Real.pi_pos]
    calc 4 * cR * |ω| / (sp * sm * (sp + sm))
        ≤ (4 * cR * (thresholdA p + 2 * Real.pi + 1)) / (cR ^ 3 / 32) :=
          div_le_div₀ (by positivity) (by nlinarith [Real.pi_pos]) (by positivity) hden_ge
      _ = 32 * (thresholdA p + 2 * Real.pi + 1) / Real.pi ^ 2 * ((m + 1 : ℝ) ^ 2)⁻¹ := by
          rw [show (4 * cR * (thresholdA p + 2 * Real.pi + 1)) / (cR ^ 3 / 32) =
            128 * (thresholdA p + 2 * Real.pi + 1) / cR ^ 2 by field_simp [(by positivity : 0 < cR).ne']; ring]
          rw [hcR_sq]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hm0]; ring
      _ ≤ C0 * ((m + 1 : ℝ) ^ 2)⁻¹ := by
          dsimp [C0]
          have hpi_gt : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
          have hcoef : 32 * (thresholdA p + 2 * Real.pi + 1) / Real.pi ^ 2 ≤
              16 * (thresholdA p + 2 * Real.pi + 1) / Real.pi := by
            rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
            have hpi2 : 32 * Real.pi ≤ 16 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi, Real.pi_pos]
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hshift := symm_pair_shift f p hneg hs hsp
  have hDa_eq : D_a a (thresholdA p + t) =
      1 / 2 + (f 0 + ∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)))) := by
    unfold D_a
    dsimp only [f]
    simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_natCast, Int.cast_neg, mul_neg,
      ← sub_eq_add_neg]
    ring
  rw [hDa_eq, hshift]
  simp_rw [hclosed_eq]
  have hIcc_split : ∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m =
      f 0 + f (-(p : ℤ)) + ∑ j ∈ Finset.Ico 1 p, openDen p j (a, t) := by
    have hset : Finset.Icc (-(p : ℤ)) 0 =
        insert (0 : ℤ) (insert (-(p : ℤ)) (Finset.Ioo (-(p : ℤ)) 0)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ioo]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega)]
    rw [← add_assoc]
    congr 1
    refine Finset.sum_nbij (fun m : ℤ => (-m).toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ioo] at hm; simp only [Finset.mem_Ico]; omega
    · intro x hx y hy h
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hx hy
      dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨-(j : ℤ), by simp only [Finset.mem_coe, Finset.mem_Ioo]; omega, by dsimp only; omega⟩
    · intro m hm
      simp only [Finset.mem_Ioo] at hm
      set j : ℕ := (-m).toNat
      have hj1 : 1 ≤ j := by omega
      have hjp : j < p := by omega
      have hfreq : thresholdA p + t + 2 * Real.pi * m = ((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t := by
        unfold thresholdA
        have hm_eq : (m : ℝ) = -(j : ℝ) := by exact_mod_cast (show m = -(j : ℤ) by omega)
        rw [hm_eq]; ring
      have hlo : 0 < a - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) := by
        have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
        unfold thresholdA at ha
        nlinarith [(abs_le.mp ha).1, (abs_le.mp ht).2, Real.pi_pos]
      have hhi : 0 < a + (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) := by
        have hjpR : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hjp
        unfold thresholdA at ha
        nlinarith [(abs_le.mp ha).1, (abs_le.mp ht).1, Real.pi_pos]
      have hin : |((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t| < a := abs_lt.mpr ⟨by linarith, by linarith⟩
      dsimp [f]
      rw [hfreq]
      unfold chanDen openDen openSqrt openFreq bandD
      rw [if_pos hin]
      have e1 : (a : ℂ) - (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + (t : ℂ)) =
          ((a - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) : ℝ) : ℂ) := by push_cast; ring
      have e2 : (a : ℂ) + (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + (t : ℂ)) =
          ((a + (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, cpow_half_ofReal hlo.le, cpow_half_ofReal hhi.le,
        ← Complex.ofReal_mul, ← Real.sqrt_mul hlo.le]
      congr 3; ring
  rw [hIcc_split]
  have hf0 : f 0 = chanDen a (thresholdA p + t) := by dsimp [f]; simp
  have hfp : f (-(p : ℤ)) = chanDen a (-thresholdA p + t) := by
    dsimp [f]; unfold thresholdA; congr 1; push_cast; ring
  rw [hf0, hfp]
  unfold Dreg
  ring

/-- Real-point decomposition of `N_L(a, L, A + t)` into `Nreg(a, t)` plus the two edge channels
`m = 0` and `m = -p`, for `|a - A| ≤ π / 4`, `|t| ≤ 5 π / 4`, `L ≥ 1`. -/
theorem N_L_eq_Nreg_add_edges {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {a t : ℝ}
    (ha : |a - thresholdA p| ≤ Real.pi / 4) (ht : |t| ≤ 5 * Real.pi / 4) :
    N_L a L (thresholdA p + t) =
      Nreg p L (a, t) + chanNum a L (thresholdA p + t) + chanNum a L (-thresholdA p + t) := by
  have ha_pos : 0 < a := by
    have hA : Real.pi ≤ thresholdA p := by
      unfold thresholdA; have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith [Real.pi_pos]
    linarith [(abs_le.mp ha).1, Real.pi_pos]
  let f : ℤ → ℂ := fun m => chanNum a L (thresholdA p + t + 2 * Real.pi * m)
  have hchanRho_le_one : ∀ x : ℝ, a < |x| → ‖chanRho a x‖ ≤ 1 := by
    intro x hx
    rw [chanRho_out_band_eq_exp_arcosh ha_pos hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖(if 0 ≤ x then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
    rw [h1, one_mul, Real.exp_le_one_iff]
    have hge : 1 ≤ |x| / a := (one_le_div ha_pos).mpr hx.le
    have hnn : 0 ≤ Real.arcosh (|x| / a) := Real.arcosh_nonneg hge
    linarith
  have hneg : Tendsto (fun m : ℕ => f (-(m : ℤ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B : ℝ := thresholdA p + |t| + a + 2
    refine ⟨Nat.ceil ((B + ε⁻¹) / Real.pi) + 1, fun m hm => ?_⟩
    have hm_ge : (B + ε⁻¹) / Real.pi ≤ (m : ℝ) := by
      have : Nat.ceil ((B + ε⁻¹) / Real.pi) ≤ m := by omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr this)
    have hmpi : B + ε⁻¹ ≤ (m : ℝ) * Real.pi := by
      have := (div_le_iff₀ Real.pi_pos).mp hm_ge; linarith
    set x : ℝ := thresholdA p + t + 2 * Real.pi * ((-(m : ℤ) : ℤ) : ℝ)
    have hx_lt : x < -a - ε⁻¹ := by
      have hx_eq : x = thresholdA p + t - 2 * ((m : ℝ) * Real.pi) := by dsimp [x]; push_cast; ring
      rw [hx_eq]; dsimp [B] at hmpi
      linarith [(abs_le.mp ht).2, thresholdA_pos hp, inv_pos.mpr hε, le_abs_self t, abs_nonneg t]
    have hx_out : a < |x| := by
      rw [abs_of_neg (by linarith [inv_pos.mpr hε])]; linarith [inv_pos.mpr hε]
    rw [dist_zero_right]
    change ‖chanNum a L x‖ < ε
    unfold chanNum
    rw [norm_mul, norm_pow]
    have hrho_le : ‖chanRho a x‖ ^ L ≤ 1 := pow_le_one₀ (norm_nonneg _) (hchanRho_le_one x hx_out)
    have hden_eq : chanDen a x = -Complex.I * ((-1 : ℝ) / Real.sqrt (x ^ 2 - a ^ 2) : ℝ) := by
      unfold chanDen outH
      rw [if_neg (not_lt.mpr hx_out.le), if_pos hx_out,
        if_neg (not_le.mpr (by linarith [inv_pos.mpr hε] : x < 0))]
    rw [hden_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr (by nlinarith [sq_abs x]))]
    have hsq_gt : ε⁻¹ < Real.sqrt (x ^ 2 - a ^ 2) := by
      have h1 : (ε⁻¹) ^ 2 < x ^ 2 - a ^ 2 := by nlinarith [inv_pos.mpr hε]
      calc ε⁻¹ = Real.sqrt ((ε⁻¹) ^ 2) := (Real.sqrt_sq (inv_pos.mpr hε).le).symm
        _ < Real.sqrt (x ^ 2 - a ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
    have hinv_lt : 1 / Real.sqrt (x ^ 2 - a ^ 2) < ε := by
      rw [one_div, inv_lt_comm₀ (Real.sqrt_pos.mpr (by nlinarith [sq_abs x])) hε]
      exact hsq_gt
    calc (1 / Real.sqrt (x ^ 2 - a ^ 2)) * ‖chanRho a x‖ ^ L
        ≤ (1 / Real.sqrt (x ^ 2 - a ^ 2)) * 1 := mul_le_mul_of_nonneg_left hrho_le (by positivity)
      _ = 1 / Real.sqrt (x ^ 2 - a ^ 2) := mul_one _
      _ < ε := hinv_lt
  have hclosed_eq : ∀ k : ℕ, f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)) =
      closedNumPair p L k (a, t) := by
    intro k
    set ck : ℝ := closedCenter p k
    have hxp : thresholdA p + t + 2 * Real.pi * ((k + 1 : ℕ) : ℤ) = ck + t := by
      dsimp [ck]; unfold thresholdA closedCenter; push_cast; ring
    have hxm : thresholdA p + t + 2 * Real.pi * ((-(p : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -(ck - t) := by
      dsimp [ck]; unfold thresholdA closedCenter; push_cast; ring
    have hck_ge : thresholdA p + 2 * Real.pi ≤ ck := by
      dsimp [ck]; unfold closedCenter thresholdA; push_cast
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
    have hxp_gt : a < ck + t := by linarith [(abs_le.mp ha).2, (abs_le.mp ht).1, Real.pi_pos]
    have hxm_gt : a < ck - t := by linarith [(abs_le.mp ha).2, (abs_le.mp ht).2, Real.pi_pos]
    have hSp : closedS ((ck : ℂ) + (t : ℂ)) (a : ℂ) = (Real.sqrt ((ck + t) ^ 2 - a ^ 2) : ℂ) := by
      unfold closedS
      have e1 : (ck : ℂ) + (t : ℂ) - (a : ℂ) = ((ck + t - a : ℝ) : ℂ) := by push_cast; rfl
      have e2 : (ck : ℂ) + (t : ℂ) + (a : ℂ) = ((ck + t + a : ℝ) : ℂ) := by push_cast; rfl
      rw [e1, e2, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
        ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
      congr 2; ring
    have hSm : closedS ((ck : ℂ) - (t : ℂ)) (a : ℂ) = (Real.sqrt ((ck - t) ^ 2 - a ^ 2) : ℂ) := by
      unfold closedS
      have e1 : (ck : ℂ) - (t : ℂ) - (a : ℂ) = ((ck - t - a : ℝ) : ℂ) := by push_cast; rfl
      have e2 : (ck : ℂ) - (t : ℂ) + (a : ℂ) = ((ck - t + a : ℝ) : ℂ) := by push_cast; rfl
      rw [e1, e2, cpow_half_ofReal (by linarith), cpow_half_ofReal (by linarith),
        ← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith)]
      congr 2; ring
    have hRp : chanRho a (ck + t) = closedRho ((ck : ℂ) + (t : ℂ)) (a : ℂ) := by
      unfold chanRho closedRho
      have habs : a < |ck + t| := by rw [abs_of_pos (by linarith)]; exact hxp_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos (by linarith : 0 ≤ ck + t), hSp]
      push_cast; ring
    have hRm : chanRho a (-(ck - t)) = -closedRho ((ck : ℂ) - (t : ℂ)) (a : ℂ) := by
      unfold chanRho closedRho
      have habs : a < |-(ck - t)| := by rw [abs_neg, abs_of_pos (by linarith)]; exact hxm_gt
      rw [if_neg (not_lt.mpr habs.le), if_neg (not_le.mpr (by linarith : -(ck - t) < 0)), hSm]
      have hsq : (-(ck - t)) ^ 2 = (ck - t) ^ 2 := neg_sq _
      rw [hsq]; push_cast; ring
    have hfp : f ((k + 1 : ℕ) : ℤ) =
        -Complex.I * (closedRho ((ck : ℂ) + (t : ℂ)) (a : ℂ) ^ L /
          closedS ((ck : ℂ) + (t : ℂ)) (a : ℂ)) := by
      change chanNum a L (thresholdA p + t + 2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ)) = _
      rw [hxp]; unfold chanNum
      rw [hRp, hSp]; unfold chanDen outH
      have habs : a < |ck + t| := by rw [abs_of_pos (by linarith)]; exact hxp_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos habs, if_pos (by linarith : 0 ≤ ck + t)]
      push_cast; ring
    have hfm : f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ)) =
        Complex.I * ((-1 : ℂ) ^ L * closedRho ((ck : ℂ) - (t : ℂ)) (a : ℂ) ^ L /
          closedS ((ck : ℂ) - (t : ℂ)) (a : ℂ)) := by
      change chanNum a L (thresholdA p + t + 2 * Real.pi * ((-(p : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = _
      rw [hxm]; unfold chanNum
      rw [hRm, hSm]; unfold chanDen outH
      have habs : a < |-(ck - t)| := by rw [abs_neg, abs_of_pos (by linarith)]; exact hxm_gt
      rw [if_neg (not_lt.mpr habs.le), if_pos habs, if_neg (not_le.mpr (by linarith : -(ck - t) < 0))]
      have hsq : (-(ck - t)) ^ 2 = (ck - t) ^ 2 := neg_sq _
      rw [hsq, neg_pow]; push_cast; ring
    rw [hfp, hfm]; unfold closedNumPair; ring
  have hout_single_bd : ∀ x : ℝ, 2 * a ≤ |x| → ‖chanNum a L x‖ ≤ 4 * a / x ^ 2 := by
    intro x hx
    have hx_gt : a < |x| := by linarith
    have hpos : 0 < |x| := by linarith
    have hsq_ge : |x| / 2 ≤ Real.sqrt (x ^ 2 - a ^ 2) := by
      have h1 : (|x| / 2) ^ 2 ≤ x ^ 2 - a ^ 2 := by rw [div_pow, sq_abs]; nlinarith [sq_abs x]
      calc |x| / 2 = Real.sqrt ((|x| / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (x ^ 2 - a ^ 2) := Real.sqrt_le_sqrt h1
    have hrho_le : ‖chanRho a x‖ ≤ a / |x| := by
      rw [chanRho_out_band_eq_exp_arcosh ha_pos hx_gt, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h1 : ‖(if 0 ≤ x then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
      rw [h1, one_mul, Real.exp_neg, Real.arcosh, Real.exp_log (by
        have : 0 ≤ Real.sqrt ((|x| / a) ^ 2 - 1) := Real.sqrt_nonneg _
        have : 1 ≤ |x| / a := (one_le_div ha_pos).mpr hx_gt.le
        linarith)]
      rw [← one_div, div_le_iff₀ (by
        have : 0 ≤ Real.sqrt ((|x| / a) ^ 2 - 1) := Real.sqrt_nonneg _
        have : 1 ≤ |x| / a := (one_le_div ha_pos).mpr hx_gt.le
        linarith)]
      have hnn : 0 ≤ Real.sqrt ((|x| / a) ^ 2 - 1) := Real.sqrt_nonneg _
      have hmul : a / |x| * (|x| / a) = 1 := by field_simp [ha_pos.ne', hpos.ne']
      nlinarith [div_pos ha_pos hpos]
    have hrho_pow : ‖chanRho a x‖ ^ L ≤ a / |x| := by
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      rw [pow_succ']
      calc ‖chanRho a x‖ * ‖chanRho a x‖ ^ m
          ≤ ‖chanRho a x‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hchanRho_le_one x hx_gt)) (norm_nonneg _)
        _ = ‖chanRho a x‖ := mul_one _
        _ ≤ a / |x| := hrho_le
    unfold chanNum chanDen outH
    rw [if_neg (not_lt.mpr hx_gt.le), if_pos hx_gt, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, norm_pow,
      abs_of_pos (Real.sqrt_pos.mpr (by nlinarith [sq_abs x]))]
    have h1 : |(if 0 ≤ x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [h1]
    calc 1 / Real.sqrt (x ^ 2 - a ^ 2) * ‖chanRho a x‖ ^ L
        ≤ (1 / (|x| / 2)) * (a / |x|) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_ge)
            hrho_pow (by positivity) (by positivity)
      _ = 2 * a / x ^ 2 := by rw [← sq_abs x]; field_simp [hpos.ne']
      _ ≤ 4 * a / x ^ 2 := by gcongr; linarith
  have hs_nat : Summable (fun m : ℕ => f (m : ℤ)) := by
    have hsM : Summable (fun m : ℕ => (4 * a / Real.pi ^ 2) * ((m + 1 : ℝ) ^ 2)⁻¹) := by
      have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      simpa [Nat.cast_add, Nat.cast_one] using h1.mul_left (4 * a / Real.pi ^ 2)
    refine (summable_nat_add_iff (p + 2)).mp (Summable.of_norm_bounded
      ((summable_nat_add_iff (p + 2)).mpr hsM) (fun n => ?_))
    set m : ℕ := n + (p + 2)
    set x : ℝ := thresholdA p + t + 2 * Real.pi * (m : ℤ)
    have hx_ge : (m + 1 : ℝ) * Real.pi ≤ x := by
      dsimp [x, m]; unfold thresholdA; push_cast
      have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      nlinarith [(abs_le.mp ht).1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
    have hmp : (0 : ℝ) < (m + 1 : ℝ) * Real.pi := by positivity
    have h2a_le : 2 * a ≤ |x| := by
      rw [abs_of_pos (by linarith)]
      dsimp [x, m]; unfold thresholdA at ha ⊢; push_cast
      have h1 : a ≤ (p : ℝ) * Real.pi + Real.pi / 4 := by linarith [(abs_le.mp ha).2]
      nlinarith [(abs_le.mp ht).1, Real.pi_pos, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
    have hb := hout_single_bd x h2a_le
    calc ‖f (m : ℤ)‖ ≤ 4 * a / x ^ 2 := hb
      _ ≤ 4 * a / ((m + 1 : ℝ) * Real.pi) ^ 2 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith
      _ = (4 * a / Real.pi ^ 2) * ((m + 1 : ℝ) ^ 2)⁻¹ := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hm0]
  have hs_neg : Summable (fun m : ℕ => f (-(m : ℤ))) := by
    have hsM : Summable (fun m : ℕ => (4 * a / Real.pi ^ 2) * ((m + 1 : ℝ) ^ 2)⁻¹) := by
      have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
      simpa [Nat.cast_add, Nat.cast_one] using h1.mul_left (4 * a / Real.pi ^ 2)
    refine (summable_nat_add_iff (2 * p + 4)).mp (Summable.of_norm_bounded
      ((summable_nat_add_iff (2 * p + 4)).mpr hsM) (fun n => ?_))
    set m : ℕ := n + (2 * p + 4)
    set x : ℝ := thresholdA p + t + 2 * Real.pi * ((-(m : ℤ) : ℤ) : ℝ)
    have hmp : (0 : ℝ) < (m + 1 : ℝ) * Real.pi := by positivity
    have hx_le : x ≤ -((m + 1 : ℝ) * Real.pi) := by
      dsimp [x, m]; unfold thresholdA; push_cast
      nlinarith [(abs_le.mp ht).2, Real.pi_pos, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
    have h2a_le : 2 * a ≤ |x| := by
      rw [abs_of_neg (by linarith)]
      dsimp [x, m]; unfold thresholdA at ha ⊢; push_cast
      have h1 : a ≤ (p : ℝ) * Real.pi + Real.pi / 4 := by linarith [(abs_le.mp ha).2]
      nlinarith [(abs_le.mp ht).2, Real.pi_pos, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
    have hb : ‖f (-(m : ℤ))‖ ≤ 4 * a / x ^ 2 := hout_single_bd x h2a_le
    calc ‖f (-(m : ℤ))‖ ≤ 4 * a / x ^ 2 := hb
      _ ≤ 4 * a / ((m + 1 : ℝ) * Real.pi) ^ 2 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          nlinarith
      _ = (4 * a / Real.pi ^ 2) * ((m + 1 : ℝ) ^ 2)⁻¹ := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpi, hm0]
  have hs : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) :=
    ((summable_nat_add_iff 1).mpr hs_nat).add ((summable_nat_add_iff 1).mpr hs_neg)
  have hsp : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ) + f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ))) := by
    have h1 : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hs_nat
    have h2 : Summable (fun k : ℕ => f (-(p : ℤ) - ((k + 1 : ℕ) : ℤ))) := by
      have hshift := (summable_nat_add_iff (p + 1)).mpr hs_neg
      refine hshift.congr (fun k => ?_)
      congr 1; omega
    exact h1.add h2
  have hshift := symm_pair_shift f p hneg hs hsp
  have hNL_eq : N_L a L (thresholdA p + t) =
      f 0 + ∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) := by
    unfold N_L
    dsimp only [f]
    simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_natCast, Int.cast_neg, mul_neg,
      ← sub_eq_add_neg]
  rw [hNL_eq, hshift]
  simp_rw [hclosed_eq]
  have hIcc_split : ∑ m ∈ Finset.Icc (-(p : ℤ)) 0, f m =
      f 0 + f (-(p : ℤ)) + ∑ j ∈ Finset.Ico 1 p, openNum p L j (a, t) := by
    have hset : Finset.Icc (-(p : ℤ)) 0 =
        insert (0 : ℤ) (insert (-(p : ℤ)) (Finset.Ioo (-(p : ℤ)) 0)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ioo]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioo]; omega)]
    rw [← add_assoc]
    congr 1
    refine Finset.sum_nbij (fun m : ℤ => (-m).toNat) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ioo] at hm; simp only [Finset.mem_Ico]; omega
    · intro x hx y hy h
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hx hy
      dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨-(j : ℤ), by simp only [Finset.mem_coe, Finset.mem_Ioo]; omega, by dsimp only; omega⟩
    · intro m hm
      simp only [Finset.mem_Ioo] at hm
      set j : ℕ := (-m).toNat
      have hj1 : 1 ≤ j := by omega
      have hjp : j < p := by omega
      have hfreq : thresholdA p + t + 2 * Real.pi * m = ((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t := by
        unfold thresholdA
        have hm_eq : (m : ℝ) = -(j : ℝ) := by exact_mod_cast (show m = -(j : ℤ) by omega)
        rw [hm_eq]; ring
      have hlo : 0 < a - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) := by
        have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
        unfold thresholdA at ha
        nlinarith [(abs_le.mp ha).1, (abs_le.mp ht).2, Real.pi_pos]
      have hhi : 0 < a + (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) := by
        have hjpR : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hjp
        unfold thresholdA at ha
        nlinarith [(abs_le.mp ha).1, (abs_le.mp ht).1, Real.pi_pos]
      have hin : |((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t| < a := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsqrt_eq : openSqrt p j (a, t) = (bandD a (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) : ℂ) := by
        unfold openSqrt openFreq bandD
        have e1 : (a : ℂ) - (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + (t : ℂ)) =
            ((a - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) : ℝ) : ℂ) := by push_cast; ring
        have e2 : (a : ℂ) + (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + (t : ℂ)) =
            ((a + (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo.le, cpow_half_ofReal hhi.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo.le]
        congr 2; ring
      dsimp [f]; rw [hfreq]
      unfold chanNum chanDen chanRho openNum openDen openRho
      rw [if_pos hin, if_pos hin, hsqrt_eq]
      congr 2
      unfold openFreq; push_cast; ring
  rw [hIcc_split]
  have hf0 : f 0 = chanNum a L (thresholdA p + t) := by dsimp [f]; simp
  have hfp : f (-(p : ℤ)) = chanNum a L (-thresholdA p + t) := by
    dsimp [f]; unfold thresholdA; congr 1; push_cast; ring
  rw [hf0, hfp]
  unfold Nreg
  ring

/-- Helper: lift `AnalyticAt ℂ g (x₀, y₀)` to `AnalyticAt ℝ (fun p : ℝ × ℝ => g (p.1, p.2)) (x₀, y₀)`. -/
lemma analyticAt_real_of_complex {g : ℂ × ℂ → ℂ} {a₀ t₀ : ℝ}
    (hg : AnalyticAt ℂ g (a₀, t₀)) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => g (q.1, q.2)) (a₀, t₀) := by
  have h1 : AnalyticAt ℝ g ((a₀ : ℂ), (t₀ : ℂ)) := hg.restrictScalars
  have h2 : AnalyticAt ℝ (fun q : ℝ × ℝ => ((q.1 : ℂ), (q.2 : ℂ))) (a₀, t₀) :=
    (Complex.ofRealCLM.analyticAt _ |>.comp analyticAt_fst).prod
      (Complex.ofRealCLM.analyticAt _ |>.comp analyticAt_snd)
  exact h1.comp_of_eq h2 rfl

/-- Explicit instantiation of `QD.Separated` using the true boundary denominator `D_a` and
numerator `N_L` (Eqs. (7)–(8)) in coordinates `(e, t) = (a - A, ω - A)`. -/
def mkSeparated (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) : QD.Separated where
  den := fun q => D_a (thresholdA p + q.1) (thresholdA p + q.2)
  num := fun q => N_L (thresholdA p + q.1) L (thresholdA p + q.2)
  denAnalytic := by
    intro t₀ ht0 htpi
    have hA_pos : 0 < thresholdA p := thresholdA_pos hp
    have hA_ge : Real.pi ≤ thresholdA p := by
      unfold thresholdA; have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith [Real.pi_pos]
    rcases lt_or_gt_of_ne (abs_pos.mp ht0) with htneg | htpos
    · -- Case `-π ≤ t₀ < 0`: `m = 0` (`A + t`) is in-band, `m = -p` (`-A + t`) is out-of-band (< -a)
      have ht_lo : -Real.pi ≤ t₀ := (abs_le.mp htpi).1
      let g : ℂ × ℂ → ℂ := fun z =>
        Dreg p (thresholdA p + z.1, z.2) +
          (((thresholdA p + z.1) - (thresholdA p + z.2)) ^ (2⁻¹ : ℂ) *
           ((thresholdA p + z.1) + (thresholdA p + z.2)) ^ (2⁻¹ : ℂ))⁻¹ +
          Complex.I * ((closedS (thresholdA p - z.2) (thresholdA p + z.1))⁻¹)
      have hg_ana : AnalyticAt ℂ g (0, t₀) := by
        have hshift : AnalyticAt ℂ (fun z : ℂ × ℂ => ((thresholdA p : ℂ) + z.1, z.2)) (0, t₀) :=
          (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
        have aReg : AnalyticAt ℂ (fun z : ℂ × ℂ => Dreg p (thresholdA p + z.1, z.2)) (0, t₀) :=
          (analyticAt_Dreg hp htpi).comp_of_eq hshift (by simp)
        have hs1 : ((thresholdA p : ℂ) + 0) - ((thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs2 : ((thresholdA p : ℂ) + 0) + ((thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aInSqrt : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            ((thresholdA p + z.1) - (thresholdA p + z.2)) ^ (2⁻¹ : ℂ) *
            ((thresholdA p + z.1) + (thresholdA p + z.2)) ^ (2⁻¹ : ℂ)) (0, t₀) :=
          (((analyticAt_const.add analyticAt_fst).sub (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs1).mul
          (((analyticAt_const.add analyticAt_fst).add (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs2)
        have hIn_ne : (((thresholdA p : ℂ) + 0) - ((thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ) *
            (((thresholdA p : ℂ) + 0) + ((thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ) ≠ 0 := by
          intro h0
          have hsq : ((((thresholdA p : ℂ) + 0) - ((thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ) *
              (((thresholdA p : ℂ) + 0) + ((thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ)) ^ 2 =
              (((thresholdA p : ℂ) + 0) - ((thresholdA p : ℂ) + t₀)) *
              (((thresholdA p : ℂ) + 0) + ((thresholdA p : ℂ) + t₀)) := by
            rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs1 h
          · exact slitPlane_ne_zero hs2 h
        have hs3 : ((thresholdA p : ℂ) - t₀) - ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs4 : ((thresholdA p : ℂ) - t₀) + ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aOutSqrt : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            closedS ((thresholdA p : ℂ) - z.2) ((thresholdA p : ℂ) + z.1)) (0, t₀) := by
          unfold closedS
          exact (((analyticAt_const.sub analyticAt_snd).sub (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs3).mul
            (((analyticAt_const.sub analyticAt_snd).add (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs4)
        have hOut_ne : closedS ((thresholdA p : ℂ) - t₀) ((thresholdA p : ℂ) + 0) ≠ 0 := by
          intro h0
          have hsq : closedS ((thresholdA p : ℂ) - t₀) ((thresholdA p : ℂ) + 0) ^ 2 =
              (((thresholdA p : ℂ) - t₀) - ((thresholdA p : ℂ) + 0)) *
              (((thresholdA p : ℂ) - t₀) + ((thresholdA p : ℂ) + 0)) := by
            unfold closedS; rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs3 h
          · exact slitPlane_ne_zero hs4 h
        exact (aReg.add (aInSqrt.inv hIn_ne)).add (analyticAt_const.mul (aOutSqrt.inv hOut_ne))
      have hg_real := analyticAt_real_of_complex hg_ana
      refine hg_real.congr ?_
      set δ : ℝ := min (Real.pi / 4) (min (-t₀ / 3) (Real.pi / 4))
      have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by positivity))
      have hnb : Metric.ball (0 : ℝ) δ ×ˢ Metric.ball t₀ δ ∈ 𝓝 ((0 : ℝ), t₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ) (Metric.ball_mem_nhds _ hδ)
      filter_upwards [hnb] with q hq
      have hq1 : |q.1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
      have hq2 : |q.2 - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
      have hδ1 : δ ≤ Real.pi / 4 := min_le_left _ _
      have hδ2 : δ ≤ -t₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      have ha_bd : |(thresholdA p + q.1) - thresholdA p| ≤ Real.pi / 4 := by
        rw [add_sub_cancel_left]; linarith
      have ht_bd : |q.2| ≤ 5 * Real.pi / 4 := by
        have h1 : |q.2| ≤ |q.2 - t₀| + |t₀| := by simpa using abs_add_le (q.2 - t₀) t₀
        linarith
      rw [D_a_eq_Dreg_add_edges hp ha_bd ht_bd]
      have hq2_neg : q.2 < 0 := by linarith [(abs_lt.mp hq2).2]
      have hq2_lt : q.2 < 2 * t₀ / 3 := by linarith [(abs_lt.mp hq2).2]
      have hq1_lo : -(-t₀ / 3) < q.1 := by linarith [(abs_lt.mp hq1).1]
      have hq1_hi : q.1 < -t₀ / 3 := by linarith [(abs_lt.mp hq1).2]
      have ha_eq : ((thresholdA p + q.1 : ℝ) : ℂ) = (thresholdA p : ℂ) + (q.1 : ℂ) := by push_cast; rfl
      -- Edge `m = 0`: `A + q.2` is in-band (`|A + q.2| < A + q.1`)
      have hin0 : |thresholdA p + q.2| < thresholdA p + q.1 := by
        rw [abs_lt]
        constructor
        · linarith [(abs_le.mp ht_bd).1, (abs_lt.mp hq1).1, Real.pi_pos]
        · linarith
      have hlo0 : 0 < (thresholdA p + q.1) - (thresholdA p + q.2) := by linarith
      have hhi0 : 0 < (thresholdA p + q.1) + (thresholdA p + q.2) := by
        linarith [(abs_le.mp ht_bd).1, (abs_lt.mp hq1).1, Real.pi_pos]
      have hedge0 : chanDen (thresholdA p + q.1) (thresholdA p + q.2) =
          ((((thresholdA p : ℂ) + q.1) - ((thresholdA p : ℂ) + q.2)) ^ (2⁻¹ : ℂ) *
           (((thresholdA p : ℂ) + q.1) + ((thresholdA p : ℂ) + q.2)) ^ (2⁻¹ : ℂ))⁻¹ := by
        unfold chanDen bandD
        rw [if_pos hin0]
        have e1 : (((thresholdA p : ℂ) + q.1) - ((thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) - (thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        have e2 : (((thresholdA p : ℂ) + q.1) + ((thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) + (thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo0.le, cpow_half_ofReal hhi0.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo0.le]
        congr 3; ring
      -- Edge `m = -p`: `-A + q.2` is out-of-band (`< -(A + q.1)`)
      have houtp : thresholdA p + q.1 < |-thresholdA p + q.2| := by
        rw [abs_of_neg (by linarith)]
        linarith
      have hlo_p : 0 < (thresholdA p - q.2) - (thresholdA p + q.1) := by linarith
      have hhi_p : 0 < (thresholdA p - q.2) + (thresholdA p + q.1) := by
        linarith [(abs_lt.mp hq1).1, Real.pi_pos]
      have hedgep : chanDen (thresholdA p + q.1) (-thresholdA p + q.2) =
          Complex.I * (closedS ((thresholdA p : ℂ) - q.2) ((thresholdA p : ℂ) + q.1))⁻¹ := by
        unfold chanDen outH closedS
        rw [if_neg (not_lt.mpr houtp.le), if_pos houtp, if_neg (not_le.mpr (by linarith : -thresholdA p + q.2 < 0))]
        have e1 : ((thresholdA p : ℂ) - q.2) - ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p - q.2) - (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        have e2 : ((thresholdA p : ℂ) - q.2) + ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p - q.2) + (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo_p.le, cpow_half_ofReal hhi_p.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo_p.le]
        have hsq : (-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2 =
            ((thresholdA p - q.2) - (thresholdA p + q.1)) * ((thresholdA p - q.2) + (thresholdA p + q.1)) := by
          ring
        rw [hsq]; push_cast; ring
      dsimp only [g]
      rw [ha_eq, hedge0, hedgep]
    · -- Case `0 < t₀ ≤ π`: `m = 0` (`A + t`) is out-of-band (> a), `m = -p` (`-A + t`) is in-band
      have ht_hi : t₀ ≤ Real.pi := (abs_le.mp htpi).2
      let g : ℂ × ℂ → ℂ := fun z =>
        Dreg p (thresholdA p + z.1, z.2) +
          (-Complex.I * ((closedS (thresholdA p + z.2) (thresholdA p + z.1))⁻¹)) +
          (((thresholdA p + z.1) - (-thresholdA p + z.2)) ^ (2⁻¹ : ℂ) *
           ((thresholdA p + z.1) + (-thresholdA p + z.2)) ^ (2⁻¹ : ℂ))⁻¹
      have hg_ana : AnalyticAt ℂ g (0, t₀) := by
        have hshift : AnalyticAt ℂ (fun z : ℂ × ℂ => ((thresholdA p : ℂ) + z.1, z.2)) (0, t₀) :=
          (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
        have aReg : AnalyticAt ℂ (fun z : ℂ × ℂ => Dreg p (thresholdA p + z.1, z.2)) (0, t₀) :=
          (analyticAt_Dreg hp htpi).comp_of_eq hshift (by simp)
        have hs1 : ((thresholdA p : ℂ) + t₀) - ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs2 : ((thresholdA p : ℂ) + t₀) + ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aOutSqrt : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            closedS ((thresholdA p : ℂ) + z.2) ((thresholdA p : ℂ) + z.1)) (0, t₀) := by
          unfold closedS
          exact (((analyticAt_const.add analyticAt_snd).sub (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs1).mul
            (((analyticAt_const.add analyticAt_snd).add (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs2)
        have hOut_ne : closedS ((thresholdA p : ℂ) + t₀) ((thresholdA p : ℂ) + 0) ≠ 0 := by
          intro h0
          have hsq : closedS ((thresholdA p : ℂ) + t₀) ((thresholdA p : ℂ) + 0) ^ 2 =
              (((thresholdA p : ℂ) + t₀) - ((thresholdA p : ℂ) + 0)) *
              (((thresholdA p : ℂ) + t₀) + ((thresholdA p : ℂ) + 0)) := by
            unfold closedS; rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs1 h
          · exact slitPlane_ne_zero hs2 h
        have hs3 : ((thresholdA p : ℂ) + 0) - (-(thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs4 : ((thresholdA p : ℂ) + 0) + (-(thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aInSqrt : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            ((thresholdA p + z.1) - (-thresholdA p + z.2)) ^ (2⁻¹ : ℂ) *
            ((thresholdA p + z.1) + (-thresholdA p + z.2)) ^ (2⁻¹ : ℂ)) (0, t₀) :=
          (((analyticAt_const.add analyticAt_fst).sub (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs3).mul
          (((analyticAt_const.add analyticAt_fst).add (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs4)
        have hIn_ne : (((thresholdA p : ℂ) + 0) - (-(thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ) *
            (((thresholdA p : ℂ) + 0) + (-(thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ) ≠ 0 := by
          intro h0
          have hsq : ((((thresholdA p : ℂ) + 0) - (-(thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ) *
              (((thresholdA p : ℂ) + 0) + (-(thresholdA p : ℂ) + t₀)) ^ (2⁻¹ : ℂ)) ^ 2 =
              (((thresholdA p : ℂ) + 0) - (-(thresholdA p : ℂ) + t₀)) *
              (((thresholdA p : ℂ) + 0) + (-(thresholdA p : ℂ) + t₀)) := by
            rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs3 h
          · exact slitPlane_ne_zero hs4 h
        exact (aReg.add (analyticAt_const.mul (aOutSqrt.inv hOut_ne))).add (aInSqrt.inv hIn_ne)
      have hg_real := analyticAt_real_of_complex hg_ana
      refine hg_real.congr ?_
      set δ : ℝ := min (Real.pi / 4) (t₀ / 3)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      have hnb : Metric.ball (0 : ℝ) δ ×ˢ Metric.ball t₀ δ ∈ 𝓝 ((0 : ℝ), t₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ) (Metric.ball_mem_nhds _ hδ)
      filter_upwards [hnb] with q hq
      have hq1 : |q.1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
      have hq2 : |q.2 - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
      have hδ1 : δ ≤ Real.pi / 4 := min_le_left _ _
      have hδ2 : δ ≤ t₀ / 3 := min_le_right _ _
      have ha_bd : |(thresholdA p + q.1) - thresholdA p| ≤ Real.pi / 4 := by
        rw [add_sub_cancel_left]; linarith
      have ht_bd : |q.2| ≤ 5 * Real.pi / 4 := by
        have h1 : |q.2| ≤ |q.2 - t₀| + |t₀| := by simpa using abs_add_le (q.2 - t₀) t₀
        linarith
      rw [D_a_eq_Dreg_add_edges hp ha_bd ht_bd]
      have hq2_gt : 2 * t₀ / 3 < q.2 := by linarith [(abs_lt.mp hq2).1]
      have hq1_lo : -(t₀ / 3) < q.1 := by linarith [(abs_lt.mp hq1).1]
      have hq1_hi : q.1 < t₀ / 3 := by linarith [(abs_lt.mp hq1).2]
      have ha_eq : ((thresholdA p + q.1 : ℝ) : ℂ) = (thresholdA p : ℂ) + (q.1 : ℂ) := by push_cast; rfl
      -- Edge `m = 0`: `A + q.2` is out-of-band (`> A + q.1`)
      have hout0 : thresholdA p + q.1 < |thresholdA p + q.2| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hlo0 : 0 < (thresholdA p + q.2) - (thresholdA p + q.1) := by linarith
      have hhi0 : 0 < (thresholdA p + q.2) + (thresholdA p + q.1) := by
        linarith [(abs_lt.mp hq1).1, Real.pi_pos]
      have hedge0 : chanDen (thresholdA p + q.1) (thresholdA p + q.2) =
          -Complex.I * (closedS ((thresholdA p : ℂ) + q.2) ((thresholdA p : ℂ) + q.1))⁻¹ := by
        unfold chanDen outH closedS
        rw [if_neg (not_lt.mpr hout0.le), if_pos hout0, if_pos (by linarith : 0 ≤ thresholdA p + q.2)]
        have e1 : ((thresholdA p : ℂ) + q.2) - ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p + q.2) - (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        have e2 : ((thresholdA p : ℂ) + q.2) + ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p + q.2) + (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo0.le, cpow_half_ofReal hhi0.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo0.le]
        have hsq : (thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2 =
            ((thresholdA p + q.2) - (thresholdA p + q.1)) * ((thresholdA p + q.2) + (thresholdA p + q.1)) := by
          ring
        rw [hsq]; push_cast; ring
      -- Edge `m = -p`: `-A + q.2` is in-band
      have hinp : |-thresholdA p + q.2| < thresholdA p + q.1 := by
        rw [abs_lt]
        constructor
        · linarith
        · linarith [(abs_le.mp ht_bd).2, (abs_lt.mp hq1).1, Real.pi_pos]
      have hlo_p : 0 < (thresholdA p + q.1) - (-thresholdA p + q.2) := by
        linarith [(abs_le.mp ht_bd).2, (abs_lt.mp hq1).1, Real.pi_pos]
      have hhi_p : 0 < (thresholdA p + q.1) + (-thresholdA p + q.2) := by linarith
      have hedgep : chanDen (thresholdA p + q.1) (-thresholdA p + q.2) =
          ((((thresholdA p : ℂ) + q.1) - (-(thresholdA p : ℂ) + q.2)) ^ (2⁻¹ : ℂ) *
           (((thresholdA p : ℂ) + q.1) + (-(thresholdA p : ℂ) + q.2)) ^ (2⁻¹ : ℂ))⁻¹ := by
        unfold chanDen bandD
        rw [if_pos hinp]
        have e1 : (((thresholdA p : ℂ) + q.1) - (-(thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) - (-thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        have e2 : (((thresholdA p : ℂ) + q.1) + (-(thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) + (-thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo_p.le, cpow_half_ofReal hhi_p.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo_p.le]
        congr 3; ring
      dsimp only [g]
      rw [ha_eq, hedge0, hedgep]
  numAnalytic := by
    intro t₀ ht0 htpi
    have hA_pos : 0 < thresholdA p := thresholdA_pos hp
    have hA_ge : Real.pi ≤ thresholdA p := by
      unfold thresholdA; have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith [Real.pi_pos]
    have hA_ne : (thresholdA p : ℂ) + 0 ≠ 0 := by simp [hA_pos.ne']
    rcases lt_or_gt_of_ne (abs_pos.mp ht0) with htneg | htpos
    · -- Case `-π ≤ t₀ < 0`: `m = 0` in-band, `m = -p` out-of-band (< -a)
      have ht_lo : -Real.pi ≤ t₀ := (abs_le.mp htpi).1
      let inSqrt : ℂ × ℂ → ℂ := fun z =>
        ((thresholdA p + z.1) - (thresholdA p + z.2)) ^ (2⁻¹ : ℂ) *
        ((thresholdA p + z.1) + (thresholdA p + z.2)) ^ (2⁻¹ : ℂ)
      let outSqrt : ℂ × ℂ → ℂ := fun z =>
        closedS ((thresholdA p : ℂ) - z.2) ((thresholdA p : ℂ) + z.1)
      let g : ℂ × ℂ → ℂ := fun z =>
        Nreg p L (thresholdA p + z.1, z.2) +
          (inSqrt z)⁻¹ * (((thresholdA p + z.2) + Complex.I * inSqrt z) / (thresholdA p + z.1)) ^ L +
          Complex.I * (outSqrt z)⁻¹ *
            (-closedRho ((thresholdA p : ℂ) - z.2) ((thresholdA p : ℂ) + z.1)) ^ L
      have hg_ana : AnalyticAt ℂ g (0, t₀) := by
        have hshift : AnalyticAt ℂ (fun z : ℂ × ℂ => ((thresholdA p : ℂ) + z.1, z.2)) (0, t₀) :=
          (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
        have aReg : AnalyticAt ℂ (fun z : ℂ × ℂ => Nreg p L (thresholdA p + z.1, z.2)) (0, t₀) :=
          (analyticAt_Nreg hp hL htpi).comp_of_eq hshift (by simp)
        have hs1 : ((thresholdA p : ℂ) + 0) - ((thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs2 : ((thresholdA p : ℂ) + 0) + ((thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aInSqrt : AnalyticAt ℂ inSqrt (0, t₀) :=
          (((analyticAt_const.add analyticAt_fst).sub (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs1).mul
          (((analyticAt_const.add analyticAt_fst).add (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs2)
        have hIn_ne : inSqrt (0, t₀) ≠ 0 := by
          intro h0
          have hsq : inSqrt (0, t₀) ^ 2 =
              (((thresholdA p : ℂ) + 0) - ((thresholdA p : ℂ) + t₀)) *
              (((thresholdA p : ℂ) + 0) + ((thresholdA p : ℂ) + t₀)) := by
            dsimp [inSqrt]; rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs1 h
          · exact slitPlane_ne_zero hs2 h
        have hs3 : ((thresholdA p : ℂ) - t₀) - ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs4 : ((thresholdA p : ℂ) - t₀) + ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aOutSqrt : AnalyticAt ℂ outSqrt (0, t₀) := by
          dsimp [outSqrt]; unfold closedS
          exact (((analyticAt_const.sub analyticAt_snd).sub (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs3).mul
            (((analyticAt_const.sub analyticAt_snd).add (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs4)
        have hOut_ne : outSqrt (0, t₀) ≠ 0 := by
          intro h0
          have hsq : outSqrt (0, t₀) ^ 2 =
              (((thresholdA p : ℂ) - t₀) - ((thresholdA p : ℂ) + 0)) *
              (((thresholdA p : ℂ) - t₀) + ((thresholdA p : ℂ) + 0)) := by
            dsimp [outSqrt]; unfold closedS; rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs3 h
          · exact slitPlane_ne_zero hs4 h
        have aInRho : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            ((thresholdA p + z.2) + Complex.I * inSqrt z) / (thresholdA p + z.1)) (0, t₀) :=
          ((analyticAt_const.add analyticAt_snd).add (analyticAt_const.mul aInSqrt)).div
            (analyticAt_const.add analyticAt_fst) hA_ne
        have aOutRho : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            -closedRho ((thresholdA p : ℂ) - z.2) ((thresholdA p : ℂ) + z.1)) (0, t₀) :=
          (((analyticAt_const.sub analyticAt_snd).sub aOutSqrt).div
            (analyticAt_const.add analyticAt_fst) hA_ne).neg
        exact (aReg.add ((aInSqrt.inv hIn_ne).mul (aInRho.pow L))).add
          ((analyticAt_const.mul (aOutSqrt.inv hOut_ne)).mul (aOutRho.pow L))
      have hg_real := analyticAt_real_of_complex hg_ana
      refine hg_real.congr ?_
      set δ : ℝ := min (Real.pi / 4) (-t₀ / 3)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      have hnb : Metric.ball (0 : ℝ) δ ×ˢ Metric.ball t₀ δ ∈ 𝓝 ((0 : ℝ), t₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ) (Metric.ball_mem_nhds _ hδ)
      filter_upwards [hnb] with q hq
      have hq1 : |q.1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
      have hq2 : |q.2 - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
      have hδ1 : δ ≤ Real.pi / 4 := min_le_left _ _
      have hδ2 : δ ≤ -t₀ / 3 := min_le_right _ _
      have ha_bd : |(thresholdA p + q.1) - thresholdA p| ≤ Real.pi / 4 := by
        rw [add_sub_cancel_left]; linarith
      have ht_bd : |q.2| ≤ 5 * Real.pi / 4 := by
        have h1 : |q.2| ≤ |q.2 - t₀| + |t₀| := by simpa using abs_add_le (q.2 - t₀) t₀
        linarith
      rw [N_L_eq_Nreg_add_edges hp hL ha_bd ht_bd]
      have hq2_lt : q.2 < 2 * t₀ / 3 := by linarith [(abs_lt.mp hq2).2]
      have hq1_lo : -(-t₀ / 3) < q.1 := by linarith [(abs_lt.mp hq1).1]
      have hq1_hi : q.1 < -t₀ / 3 := by linarith [(abs_lt.mp hq1).2]
      have ha_eq : ((thresholdA p + q.1 : ℝ) : ℂ) = (thresholdA p : ℂ) + (q.1 : ℂ) := by push_cast; rfl
      have hin0 : |thresholdA p + q.2| < thresholdA p + q.1 := by
        rw [abs_lt]; constructor <;> linarith [(abs_le.mp ht_bd).1, (abs_lt.mp hq1).1, Real.pi_pos]
      have hlo0 : 0 < (thresholdA p + q.1) - (thresholdA p + q.2) := by linarith
      have hhi0 : 0 < (thresholdA p + q.1) + (thresholdA p + q.2) := by
        linarith [(abs_le.mp ht_bd).1, (abs_lt.mp hq1).1, Real.pi_pos]
      have hinSqrt_eq : inSqrt (q.1, q.2) = (bandD (thresholdA p + q.1) (thresholdA p + q.2) : ℂ) := by
        dsimp [inSqrt]; unfold bandD
        have e1 : (((thresholdA p : ℂ) + q.1) - ((thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) - (thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        have e2 : (((thresholdA p : ℂ) + q.1) + ((thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) + (thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo0.le, cpow_half_ofReal hhi0.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo0.le]
        congr 2; ring
      have hedge0 : chanNum (thresholdA p + q.1) L (thresholdA p + q.2) =
          (inSqrt (q.1, q.2))⁻¹ *
            ((((thresholdA p : ℂ) + q.2) + Complex.I * inSqrt (q.1, q.2)) / ((thresholdA p : ℂ) + q.1)) ^ L := by
        unfold chanNum chanDen chanRho
        rw [if_pos hin0, if_pos hin0, hinSqrt_eq]
        push_cast; rfl
      have houtp : thresholdA p + q.1 < |-thresholdA p + q.2| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hlo_p : 0 < (thresholdA p - q.2) - (thresholdA p + q.1) := by linarith
      have hhi_p : 0 < (thresholdA p - q.2) + (thresholdA p + q.1) := by
        linarith [(abs_lt.mp hq1).1, Real.pi_pos]
      have houtSqrt_eq : outSqrt (q.1, q.2) =
          (Real.sqrt ((-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ) := by
        dsimp [outSqrt]; unfold closedS
        have e1 : ((thresholdA p : ℂ) - q.2) - ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p - q.2) - (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        have e2 : ((thresholdA p : ℂ) - q.2) + ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p - q.2) + (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo_p.le, cpow_half_ofReal hhi_p.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo_p.le]
        congr 2; ring
      have hedgep : chanNum (thresholdA p + q.1) L (-thresholdA p + q.2) =
          Complex.I * (outSqrt (q.1, q.2))⁻¹ *
            (-closedRho ((thresholdA p : ℂ) - q.2) ((thresholdA p : ℂ) + q.1)) ^ L := by
        unfold chanNum chanDen outH chanRho closedRho
        rw [if_neg (not_lt.mpr houtp.le), if_pos houtp,
          if_neg (not_le.mpr (by linarith : -thresholdA p + q.2 < 0)),
          if_neg (not_lt.mpr houtp.le),
          if_neg (not_le.mpr (by linarith : -thresholdA p + q.2 < 0))]
        have hS : closedS ((thresholdA p : ℂ) - q.2) ((thresholdA p : ℂ) + q.1) =
            (Real.sqrt ((-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ) := houtSqrt_eq
        rw [houtSqrt_eq, hS]
        push_cast
        have h1 : -Complex.I * ((-1 : ℂ) / (Real.sqrt ((-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ)) =
            Complex.I * ((Real.sqrt ((-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ))⁻¹ := by ring
        have h2 : ((-(thresholdA p : ℂ) + q.2) - (-1 : ℂ) * (Real.sqrt ((-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ)) /
            ((thresholdA p : ℂ) + q.1) =
            -(((thresholdA p : ℂ) - q.2 - (Real.sqrt ((-thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ)) /
              ((thresholdA p : ℂ) + q.1)) := by ring
        rw [h1, h2]
      dsimp only [g]
      rw [ha_eq, hedge0, hedgep]
    · -- Case `0 < t₀ ≤ π`: `m = 0` out-of-band (> a), `m = -p` in-band
      have ht_hi : t₀ ≤ Real.pi := (abs_le.mp htpi).2
      let outSqrt : ℂ × ℂ → ℂ := fun z =>
        closedS ((thresholdA p : ℂ) + z.2) ((thresholdA p : ℂ) + z.1)
      let inSqrt : ℂ × ℂ → ℂ := fun z =>
        ((thresholdA p + z.1) - (-thresholdA p + z.2)) ^ (2⁻¹ : ℂ) *
        ((thresholdA p + z.1) + (-thresholdA p + z.2)) ^ (2⁻¹ : ℂ)
      let g : ℂ × ℂ → ℂ := fun z =>
        Nreg p L (thresholdA p + z.1, z.2) +
          (-Complex.I * (outSqrt z)⁻¹) *
            (closedRho ((thresholdA p : ℂ) + z.2) ((thresholdA p : ℂ) + z.1)) ^ L +
          (inSqrt z)⁻¹ * (((-thresholdA p + z.2) + Complex.I * inSqrt z) / (thresholdA p + z.1)) ^ L
      have hg_ana : AnalyticAt ℂ g (0, t₀) := by
        have hshift : AnalyticAt ℂ (fun z : ℂ × ℂ => ((thresholdA p : ℂ) + z.1, z.2)) (0, t₀) :=
          (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
        have aReg : AnalyticAt ℂ (fun z : ℂ × ℂ => Nreg p L (thresholdA p + z.1, z.2)) (0, t₀) :=
          (analyticAt_Nreg hp hL htpi).comp_of_eq hshift (by simp)
        have hs1 : ((thresholdA p : ℂ) + t₀) - ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs2 : ((thresholdA p : ℂ) + t₀) + ((thresholdA p : ℂ) + 0) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aOutSqrt : AnalyticAt ℂ outSqrt (0, t₀) := by
          dsimp [outSqrt]; unfold closedS
          exact (((analyticAt_const.add analyticAt_snd).sub (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs1).mul
            (((analyticAt_const.add analyticAt_snd).add (analyticAt_const.add analyticAt_fst)).cpow
            analyticAt_const hs2)
        have hOut_ne : outSqrt (0, t₀) ≠ 0 := by
          intro h0
          have hsq : outSqrt (0, t₀) ^ 2 =
              (((thresholdA p : ℂ) + t₀) - ((thresholdA p : ℂ) + 0)) *
              (((thresholdA p : ℂ) + t₀) + ((thresholdA p : ℂ) + 0)) := by
            dsimp [outSqrt]; unfold closedS; rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs1 h
          · exact slitPlane_ne_zero hs2 h
        have hs3 : ((thresholdA p : ℂ) + 0) - (-(thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have hs4 : ((thresholdA p : ℂ) + 0) + (-(thresholdA p : ℂ) + t₀) ∈ slitPlane :=
          Or.inl (by simp; linarith)
        have aInSqrt : AnalyticAt ℂ inSqrt (0, t₀) :=
          (((analyticAt_const.add analyticAt_fst).sub (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs3).mul
          (((analyticAt_const.add analyticAt_fst).add (analyticAt_const.add analyticAt_snd)).cpow
            analyticAt_const hs4)
        have hIn_ne : inSqrt (0, t₀) ≠ 0 := by
          intro h0
          have hsq : inSqrt (0, t₀) ^ 2 =
              (((thresholdA p : ℂ) + 0) - (-(thresholdA p : ℂ) + t₀)) *
              (((thresholdA p : ℂ) + 0) + (-(thresholdA p : ℂ) + t₀)) := by
            dsimp [inSqrt]; rw [mul_pow, cpow_half_sq, cpow_half_sq]
          rw [h0, zero_pow (by norm_num)] at hsq
          rcases mul_eq_zero.mp hsq.symm with h | h
          · exact slitPlane_ne_zero hs3 h
          · exact slitPlane_ne_zero hs4 h
        have aOutRho : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            closedRho ((thresholdA p : ℂ) + z.2) ((thresholdA p : ℂ) + z.1)) (0, t₀) :=
          ((analyticAt_const.add analyticAt_snd).sub aOutSqrt).div
            (analyticAt_const.add analyticAt_fst) hA_ne
        have aInRho : AnalyticAt ℂ (fun z : ℂ × ℂ =>
            ((-thresholdA p + z.2) + Complex.I * inSqrt z) / (thresholdA p + z.1)) (0, t₀) :=
          ((analyticAt_const.add analyticAt_snd).add (analyticAt_const.mul aInSqrt)).div
            (analyticAt_const.add analyticAt_fst) hA_ne
        exact (aReg.add ((analyticAt_const.mul (aOutSqrt.inv hOut_ne)).mul (aOutRho.pow L))).add
          ((aInSqrt.inv hIn_ne).mul (aInRho.pow L))
      have hg_real := analyticAt_real_of_complex hg_ana
      refine hg_real.congr ?_
      set δ : ℝ := min (Real.pi / 4) (t₀ / 3)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      have hnb : Metric.ball (0 : ℝ) δ ×ˢ Metric.ball t₀ δ ∈ 𝓝 ((0 : ℝ), t₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds _ hδ) (Metric.ball_mem_nhds _ hδ)
      filter_upwards [hnb] with q hq
      have hq1 : |q.1| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
      have hq2 : |q.2 - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hq.2
      have hδ1 : δ ≤ Real.pi / 4 := min_le_left _ _
      have hδ2 : δ ≤ t₀ / 3 := min_le_right _ _
      have ha_bd : |(thresholdA p + q.1) - thresholdA p| ≤ Real.pi / 4 := by
        rw [add_sub_cancel_left]; linarith
      have ht_bd : |q.2| ≤ 5 * Real.pi / 4 := by
        have h1 : |q.2| ≤ |q.2 - t₀| + |t₀| := by simpa using abs_add_le (q.2 - t₀) t₀
        linarith
      rw [N_L_eq_Nreg_add_edges hp hL ha_bd ht_bd]
      have hq2_gt : 2 * t₀ / 3 < q.2 := by linarith [(abs_lt.mp hq2).1]
      have hq1_lo : -(t₀ / 3) < q.1 := by linarith [(abs_lt.mp hq1).1]
      have hq1_hi : q.1 < t₀ / 3 := by linarith [(abs_lt.mp hq1).2]
      have ha_eq : ((thresholdA p + q.1 : ℝ) : ℂ) = (thresholdA p : ℂ) + (q.1 : ℂ) := by push_cast; rfl
      have hout0 : thresholdA p + q.1 < |thresholdA p + q.2| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hlo0 : 0 < (thresholdA p + q.2) - (thresholdA p + q.1) := by linarith
      have hhi0 : 0 < (thresholdA p + q.2) + (thresholdA p + q.1) := by
        linarith [(abs_lt.mp hq1).1, Real.pi_pos]
      have houtSqrt_eq : outSqrt (q.1, q.2) =
          (Real.sqrt ((thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ) := by
        dsimp [outSqrt]; unfold closedS
        have e1 : ((thresholdA p : ℂ) + q.2) - ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p + q.2) - (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        have e2 : ((thresholdA p : ℂ) + q.2) + ((thresholdA p : ℂ) + q.1) =
            (((thresholdA p + q.2) + (thresholdA p + q.1) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo0.le, cpow_half_ofReal hhi0.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo0.le]
        congr 2; ring
      have hedge0 : chanNum (thresholdA p + q.1) L (thresholdA p + q.2) =
          (-Complex.I * (outSqrt (q.1, q.2))⁻¹) *
            (closedRho ((thresholdA p : ℂ) + q.2) ((thresholdA p : ℂ) + q.1)) ^ L := by
        unfold chanNum chanDen outH chanRho closedRho
        rw [if_neg (not_lt.mpr hout0.le), if_pos hout0,
          if_pos (by linarith : 0 ≤ thresholdA p + q.2),
          if_neg (not_lt.mpr hout0.le),
          if_pos (by linarith : 0 ≤ thresholdA p + q.2)]
        have hS : closedS ((thresholdA p : ℂ) + q.2) ((thresholdA p : ℂ) + q.1) =
            (Real.sqrt ((thresholdA p + q.2) ^ 2 - (thresholdA p + q.1) ^ 2) : ℂ) := houtSqrt_eq
        rw [houtSqrt_eq, hS]
        push_cast; ring
      have hinp : |-thresholdA p + q.2| < thresholdA p + q.1 := by
        rw [abs_lt]; constructor <;> linarith [(abs_le.mp ht_bd).2, (abs_lt.mp hq1).1, Real.pi_pos]
      have hlo_p : 0 < (thresholdA p + q.1) - (-thresholdA p + q.2) := by
        linarith [(abs_le.mp ht_bd).2, (abs_lt.mp hq1).1, Real.pi_pos]
      have hhi_p : 0 < (thresholdA p + q.1) + (-thresholdA p + q.2) := by linarith
      have hinSqrt_eq : inSqrt (q.1, q.2) = (bandD (thresholdA p + q.1) (-thresholdA p + q.2) : ℂ) := by
        dsimp [inSqrt]; unfold bandD
        have e1 : (((thresholdA p : ℂ) + q.1) - (-(thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) - (-thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        have e2 : (((thresholdA p : ℂ) + q.1) + (-(thresholdA p : ℂ) + q.2)) =
            (((thresholdA p + q.1) + (-thresholdA p + q.2) : ℝ) : ℂ) := by push_cast; ring
        rw [e1, e2, cpow_half_ofReal hlo_p.le, cpow_half_ofReal hhi_p.le,
          ← Complex.ofReal_mul, ← Real.sqrt_mul hlo_p.le]
        congr 2; ring
      have hedgep : chanNum (thresholdA p + q.1) L (-thresholdA p + q.2) =
          (inSqrt (q.1, q.2))⁻¹ *
            (((-(thresholdA p : ℂ) + q.2) + Complex.I * inSqrt (q.1, q.2)) / ((thresholdA p : ℂ) + q.1)) ^ L := by
        unfold chanNum chanDen chanRho
        rw [if_pos hinp, if_pos hinp, hinSqrt_eq]
        push_cast; rfl
      dsimp only [g]
      rw [ha_eq, hedge0, hedgep]
  lower := by
    intro t₀ _ht0 htpi
    have hha : |(thresholdA p + 0) - thresholdA p| ≤ Real.pi / 4 := by simp; positivity
    have hht : |t₀| ≤ 5 * Real.pi / 4 := by linarith [Real.pi_pos]
    dsimp only
    rw [D_a_eq_Dreg_add_edges hp hha hht, add_zero]
    unfold Dreg
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    have hchan_nn : ∀ x : ℝ, 0 ≤ (chanDen (thresholdA p) x).re := by
      intro x
      unfold chanDen bandD outH
      by_cases h1 : |x| < thresholdA p
      · rw [if_pos h1, Complex.inv_re]
        exact div_nonneg (by simp [Real.sqrt_nonneg]) (Complex.normSq_nonneg _)
      · rw [if_neg h1]
        by_cases h2 : thresholdA p < |x|
        · rw [if_pos h2]; simp
        · rw [if_neg h2]; simp
    have hopen_nn : 0 ≤ (∑ j ∈ Finset.Ico 1 p, openDen p j (thresholdA p, t₀)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg (fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
      have hjpR : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hj.2
      have hlo : 0 < thresholdA p - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t₀) := by
        unfold thresholdA; nlinarith [(abs_le.mp htpi).2, Real.pi_pos]
      have hhi : 0 < thresholdA p + (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t₀) := by
        unfold thresholdA; nlinarith [(abs_le.mp htpi).1, Real.pi_pos]
      unfold openDen openSqrt openFreq
      have e1 : (thresholdA p : ℂ) - (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + (t₀ : ℂ)) =
          ((thresholdA p - (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t₀) : ℝ) : ℂ) := by
        unfold thresholdA; push_cast; ring
      have e2 : (thresholdA p : ℂ) + (((p : ℂ) - 2 * (j : ℂ)) * Real.pi + (t₀ : ℂ)) =
          ((thresholdA p + (((p : ℝ) - 2 * (j : ℝ)) * Real.pi + t₀) : ℝ) : ℂ) := by
        unfold thresholdA; push_cast; ring
      rw [e1, e2, cpow_half_ofReal hlo.le, cpow_half_ofReal hhi.le, ← Complex.ofReal_mul,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      positivity
    have hclosed_zero : (∑' k : ℕ, closedDenPair p k (thresholdA p, t₀)).re = 0 := by
      have hterm : ∀ k : ℕ, (closedDenPair p k (thresholdA p, t₀)).re = 0 := by
        intro k
        set ck : ℝ := closedCenter p k
        have hck_ge : thresholdA p + 2 * Real.pi ≤ ck := by
          dsimp [ck]; unfold closedCenter thresholdA; push_cast
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
        have h1 : 0 < ck + t₀ - thresholdA p := by linarith [(abs_le.mp htpi).1, Real.pi_pos]
        have h2 : 0 < ck + t₀ + thresholdA p := by linarith [(abs_le.mp htpi).1, thresholdA_pos hp, Real.pi_pos]
        have h3 : 0 < ck - t₀ - thresholdA p := by linarith [(abs_le.mp htpi).2, Real.pi_pos]
        have h4 : 0 < ck - t₀ + thresholdA p := by linarith [(abs_le.mp htpi).2, thresholdA_pos hp, Real.pi_pos]
        have hSp : closedS ((ck : ℂ) + t₀) (thresholdA p : ℂ) =
            ((Real.sqrt (ck + t₀ - thresholdA p) * Real.sqrt (ck + t₀ + thresholdA p) : ℝ) : ℂ) := by
          unfold closedS
          have e1 : (ck : ℂ) + t₀ - thresholdA p = ((ck + t₀ - thresholdA p : ℝ) : ℂ) := by push_cast; ring
          have e2 : (ck : ℂ) + t₀ + thresholdA p = ((ck + t₀ + thresholdA p : ℝ) : ℂ) := by push_cast; ring
          rw [e1, e2, cpow_half_ofReal h1.le, cpow_half_ofReal h2.le, ← Complex.ofReal_mul]
        have hSm : closedS ((ck : ℂ) - t₀) (thresholdA p : ℂ) =
            ((Real.sqrt (ck - t₀ - thresholdA p) * Real.sqrt (ck - t₀ + thresholdA p) : ℝ) : ℂ) := by
          unfold closedS
          have e1 : (ck : ℂ) - t₀ - thresholdA p = ((ck - t₀ - thresholdA p : ℝ) : ℂ) := by push_cast; ring
          have e2 : (ck : ℂ) - t₀ + thresholdA p = ((ck - t₀ + thresholdA p : ℝ) : ℂ) := by push_cast; ring
          rw [e1, e2, cpow_half_ofReal h3.le, cpow_half_ofReal h4.le, ← Complex.ofReal_mul]
        unfold closedDenPair
        change (-Complex.I * ((closedS ((ck : ℂ) + t₀) (thresholdA p : ℂ))⁻¹ -
          (closedS ((ck : ℂ) - t₀) (thresholdA p : ℂ))⁻¹)).re = 0
        rw [hSp, hSm, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
        simp
      have hs : Summable (fun k : ℕ => closedDenPair p k (thresholdA p, t₀)) := by
        have hmem : ((thresholdA p : ℂ), (t₀ : ℂ)) ∈
            Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
            Metric.closedBall (t₀ : ℂ) (Real.pi / 4) :=
          ⟨Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩
        set C : ℝ := 48 * ((p : ℝ) + 2) / Real.pi
        have hsM : Summable (fun k : ℕ => C * ((k + 1 : ℝ) ^ 2)⁻¹) := by
          have hs0 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
            (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
          simpa [Nat.cast_add, Nat.cast_one] using hs0.mul_left C
        refine Summable.of_norm_bounded hsM (fun k => ?_)
        have hg := closed_polydisk_geom hp htpi k hmem.1 hmem.2
        set ck : ℝ := closedCenter p k
        set Sp : ℂ := closedS ((ck : ℂ) + t₀) (thresholdA p)
        set Sm : ℂ := closedS ((ck : ℂ) - t₀) (thresholdA p)
        have hSp_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖Sp‖ := hg.2.2.1.trans (Complex.re_le_norm _)
        have hSm_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖Sm‖ := hg.2.2.2.trans (Complex.re_le_norm _)
        have hSum_norm : (k + 1 : ℝ) * Real.pi ≤ ‖Sp + Sm‖ := by
          calc (k + 1 : ℝ) * Real.pi ≤ Sp.re + Sm.re := by linarith [hg.2.2.1, hg.2.2.2]
            _ = (Sp + Sm).re := by simp
            _ ≤ ‖Sp + Sm‖ := Complex.re_le_norm _
        have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
        have hSp_ne : Sp ≠ 0 := by intro h0; rw [h0, norm_zero] at hSp_norm; linarith
        have hSm_ne : Sm ≠ 0 := by intro h0; rw [h0, norm_zero] at hSm_norm; linarith
        have hSum_ne : Sp + Sm ≠ 0 := by intro h0; rw [h0, norm_zero] at hSum_norm; linarith
        have hrew : closedDenPair p k (thresholdA p, t₀) =
            -Complex.I * ((-4 * (ck : ℂ) * (t₀ : ℂ)) / (Sp * Sm * (Sp + Sm))) := by
          unfold closedDenPair
          have hdiff : Sm ^ 2 - Sp ^ 2 = -4 * (ck : ℂ) * (t₀ : ℂ) := by
            dsimp [Sm, Sp]; rw [closedS_sq, closedS_sq]; ring
          rw [← hdiff]
          change -Complex.I * (Sp⁻¹ - Sm⁻¹) = _
          field_simp [hSp_ne, hSm_ne, hSum_ne]; ring
        rw [hrew, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_mul (Sp * Sm), norm_mul Sp Sm]
        have hck_pos : 0 < ck := by dsimp [ck]; unfold closedCenter; positivity
        have hck_le : ck ≤ ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi := by
          dsimp [ck]; unfold closedCenter; push_cast
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          nlinarith [Real.pi_pos, mul_nonneg hp_nn hk_nn]
        have hnum_le : ‖-4 * (ck : ℂ) * (t₀ : ℂ)‖ ≤ 4 * ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi ^ 2 := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hck_pos]
          have h1 : 4 * ck * |t₀| ≤ 4 * (((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi) * Real.pi :=
            mul_le_mul (by linarith) htpi (abs_nonneg _) (by positivity)
          linarith
        have hden_ge : ((k + 1 : ℝ) * Real.pi) ^ 3 / 4 ≤ ‖Sp‖ * ‖Sm‖ * ‖Sp + Sm‖ := by
          have h1 := mul_le_mul hSp_norm hSm_norm (by positivity) (norm_nonneg _)
          have h2 := mul_le_mul h1 hSum_norm (by positivity) (by positivity)
          linarith
        calc ‖-4 * (ck : ℂ) * (t₀ : ℂ)‖ / (‖Sp‖ * ‖Sm‖ * ‖Sp + Sm‖)
            ≤ (4 * ((p : ℝ) + 2) * (k + 1 : ℝ) * Real.pi ^ 2) / (((k + 1 : ℝ) * Real.pi) ^ 3 / 4) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 16 * ((p : ℝ) + 2) / Real.pi * ((k + 1 : ℝ) ^ 2)⁻¹ := by
              have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
              have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hpi, hk0]; ring
          _ ≤ C * ((k + 1 : ℝ) ^ 2)⁻¹ := by
              dsimp [C]; gcongr; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) p]
      have hre_tsum := Complex.reCLM.map_tsum hs
      change (Complex.reCLM (∑' k : ℕ, closedDenPair p k (thresholdA p, t₀))) = 0
      rw [hre_tsum]
      simp_rw [Complex.reCLM_apply, hterm, tsum_zero]
    linarith [hchan_nn (thresholdA p + t₀), hchan_nn (-thresholdA p + t₀)]

end SeparatedInstantiation

end QD.Model
