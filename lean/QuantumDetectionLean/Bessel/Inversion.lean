module
public import QuantumDetectionLean.Bessel.Period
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

def diffMap (a d : ℝ) : C(ℝ,ℂ) :=
  ⟨fun x => scaled a x - scaled a (x+d), by
    unfold scaled
    exact (cg.comp (continuous_id.div_const _)).sub
      (cg.comp ((continuous_id.add continuous_const).div_const _))⟩

lemma sum_diff {a : ℝ} (ha : 0 < a) (d : ℝ) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖((diffMap a d).comp (ContinuousMap.addRight n)).restrict K‖ := by
  let L : Compacts ℝ := ⟨(fun t => t+d) '' (K:Set ℝ), K.isCompact.image (by fun_prop)⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((sum_term ha K).add (sum_term ha L))
  intro n
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  rintro ⟨x,hx⟩
  have he : diffMap a d (x+n) = term a n x - term a n (x+d) := by
    simp [diffMap, term, add_right_comm x (n:ℝ) d]
  change ‖diffMap a d (x+n)‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add
    (ContinuousMap.norm_coe_le_norm ((term a n).restrict (K:Set ℝ)) ⟨x,hx⟩)
    (ContinuousMap.norm_coe_le_norm ((term a n).restrict (L:Set ℝ)) ⟨x+d, mem_image_of_mem _ hx⟩))

lemma diff_sum {a : ℝ} (ha : 0 < a) (d x : ℝ) :
    (∑' n : ℤ, diffMap a d (x+n)) = P a x - P a (x+d) := by
  simpa [diffMap, term, add_right_comm x _ d] using
    ((sum_P ha x).sub (sum_P ha (x+d))).tsum_eq

def E (t x : ℝ) := Complex.exp (↑(-2 * π * x * t) * I)
def H (ε : ℝ) := (Ioi (0:ℝ)).indicator (fun x => I * ε * (h₁ (ε*x):ℂ))
def kernel (ε d : ℝ) := fun x => H ε x - E d x * H ε x

lemma intH {ε : ℝ} (hε : 0 < ε) : Integrable (H ε) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  have h := (integrableOn_Ioi_comp_mul_left_iff h₁ 0 hε).mpr (by simpa using inth₁ 0)
  exact h.ofReal.const_mul _

lemma intE {F : ℝ → ℂ} (hF : Integrable F) (t : ℝ) : Integrable (fun x => E t x * F x) := by
  refine hF.bdd_mul (c := 1) (by unfold E; fun_prop) (Eventually.of_forall fun x => ?_)
  simp [E, Complex.norm_exp]

lemma intKernel {ε : ℝ} (hε : 0 < ε) (d : ℝ) : Integrable (kernel ε d) :=
  (intH hε).sub (intE (intH hε) d)

lemma ftH {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (∫ x, E t x * H ε x) = scaled (ε/(2*π)) t := by
  let u := t / (ε / (2*π))
  let F (x : ℝ) := (h₁ x : ℂ) * Complex.exp (-I * u * x)
  have he : (fun x => E t x * H ε x) = (Ioi (0:ℝ)).indicator
      (fun x => I * ((ε:ℂ) * F (ε*x))) := by
    funext x
    unfold H
    rw [← Set.indicator_mul_right]
    apply congrArg (fun f : ℝ → ℂ => (Ioi (0:ℝ)).indicator f x)
    funext y
    have hu : ↑(-2*π*y*t) * I = -I * u * ↑(ε*y) := by
      unfold u
      push_cast
      field_simp
    simp only [F, E, hu]
    ring
  rw [he, integral_indicator measurableSet_Ioi, integral_const_mul, integral_const_mul,
    ← Complex.real_smul, integral_comp_mul_left_Ioi' F 0 hε, mul_zero]
  exact (fourier u).symm

lemma ftKernel {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    𝓕 (kernel ε d) = ⇑(diffMap (ε/(2*π)) d) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, E t x * (H ε x - E d x * H ε x)) = scaled _ t - scaled _ (t+d)
  rw [← ftH hε, ← ftH hε, ← integral_sub (intE (intH hε) t) (intE (intH hε) (t+d))]
  apply integral_congr_ae
  filter_upwards with x
  have e : E (t+d) x = E t x * E d x := by
    unfold E
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [e, mul_sub, mul_assoc]

lemma kernel_cont (ε d : ℝ) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (kernel ε d) x := by
  have h : ContinuousAt (H ε) x := by
    rcases hx.lt_or_gt with h|h
    · refine continuousAt_const.congr (f := fun _ => (0:ℂ)) ?_
      filter_upwards [gt_mem_nhds h] with y hy
      exact (indicator_of_notMem (not_lt.mpr (le_of_lt hy)) _).symm
    · refine (show ContinuousAt (fun y => I * ε * (h₁ (ε*y):ℂ)) x by fun_prop).congr ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact (indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy) (fun y => I * ε * (h₁ (ε*y):ℂ))).symm
  exact h.sub ((show ContinuousAt (E d) x by unfold E; fun_prop).mul h)

theorem invert_diff {ε : ℝ} (hε : 0 < ε) (d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    𝓕 (⇑(diffMap (ε/(2*π)) d)) (-x) = kernel ε d x := by
  have h : Integrable (𝓕 (kernel ε d)) := by
    rw [ftKernel hε]
    exact Real.integrable_of_summable_norm_Icc (sum_diff (by positivity) d ⟨_, isCompact_Icc⟩)
  rw [← ftKernel hε, ← Real.fourierInv_eq_fourier_neg]
  exact (intKernel hε d).fourierInv_fourier_eq h (kernel_cont _ _ hx)

#print axioms invert_diff

