module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000


variable {a b : ℝ} {w g : ℝ → ℝ}

lemma int_weight (hab : a ≤ b) (hw : MonotoneOn w (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => w x * g x) volume a b := by
  rw [intervalIntegrable_iff] at hg ⊢
  exact hg.smul_of_top_right ((hw.memLp_isCompact isCompact_Icc).mono_measure
    (Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)))

/-- Jordan decomposition and the second mean value theorem. -/
theorem bv_bound (hab : a ≤ b) (hw : BoundedVariationOn w (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → ℝ) (M : ℝ), IntervalIntegrable g volume a b →
      (∀ y ∈ Icc a b, |∫ x in y..b, g x| ≤ M) →
      IntervalIntegrable (fun x => w x * g x) volume a b ∧
      |∫ x in a..b, w x * g x| ≤ C * M := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hw.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  let c := min (p a) (q a)
  let P := fun t => p t - c
  let Q := fun t => q t - c
  have pm : MonotoneOn P (Icc a b) := fun _ h _ k e => sub_le_sub (hp h k e) le_rfl
  have qm : MonotoneOn Q (Icc a b) := fun _ h _ k e => sub_le_sub (hq h k e) le_rfl
  have pa : 0 ≤ P a := sub_nonneg.mpr (min_le_left _ _)
  have qa : 0 ≤ Q a := sub_nonneg.mpr (min_le_right _ _)
  have pb := pa.trans (pm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  have qb := qa.trans (qm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  refine ⟨P b + Q b, add_nonneg pb qb, ?_⟩
  intro g M hg hM
  have e : (fun x => (p-q) x * g x) = fun x => P x * g x - Q x * g x := by
    funext x
    simp only [P,Q,Pi.sub_apply]
    ring
  rw [e]
  have hi := int_weight hab pm hg
  have hj := int_weight hab qm hg
  refine ⟨hi.sub hj, ?_⟩
  obtain ⟨x,hx,ex⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab pa pm hg
  obtain ⟨y,hy,ey⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab qa qm hg
  rw [intervalIntegral.integral_sub hi hj, ex, ey, add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg pb, abs_of_nonneg qb]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM x hx) pb) (mul_le_mul_of_nonneg_left (hM y hy) qb)

theorem nonstationary {ψ v : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn ψ (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt ψ (v t) t)
    (hi : IntervalIntegrable v volume a b) (hw : BoundedVariationOn w (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      IntervalIntegrable (fun t => w t * (v t * cos (L*ψ t))) volume a b ∧
      |∫ t in a..b, w t * (v t * cos (L*ψ t))| ≤ C / L := by
  obtain ⟨C,hC,h⟩ := bv_bound hab hw
  refine ⟨C*2, by positivity, ?_⟩
  intro L hL
  rw [mul_div_assoc]
  apply h
  · exact hi.mul_continuousOn (by rw [uIcc_of_le hab]; fun_prop)
  intro y hy
  have cy : ContinuousOn ψ (uIcc y b) := by
    rw [uIcc_of_le hy.2]
    exact hc.mono (Icc_subset_Icc_left hy.1)
  have il := (hi.mono_set (show uIcc y b ⊆ uIcc a b by
    rw [uIcc_of_le hab, uIcc_of_le hy.2]; exact Icc_subset_Icc_left hy.1)).mul_continuousOn
    (show ContinuousOn (fun t => cos (L*ψ t)) (uIcc y b) by fun_prop)
  have eq : (∫ t in y..b, v t * cos (L*ψ t)) = sin (L*ψ b)/L - sin (L*ψ y)/L := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => sin (L*ψ t)/L) hy.2
      (by rw [uIcc_of_le hy.2] at cy; fun_prop) ?_ il
    intro t ht
    convert (((hd t ⟨hy.1.trans_lt ht.1,ht.2⟩).const_mul L).sin.div_const L) using 1
    field_simp
  rw [eq, ← sub_div, abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  exact (abs_sub _ _).trans (by linarith [abs_sin_le_one (L*ψ b),abs_sin_le_one (L*ψ y)])


#print axioms bv_bound
#print axioms nonstationary

