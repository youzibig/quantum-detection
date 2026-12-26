module
public import Mathlib.Analysis.PSeries
public import Mathlib.Order.Filter.AtTopBot.Interval
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.Inversion
public import QuantumDetectionLean.Bessel.Fourier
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

lemma cg : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro u
  simp_rw [show g = fun u : ℝ => I * lap h₁ (u*I) from funext g_lap]
  have ht : Tendsto (fun u : ℝ => (u:ℂ)*I) (𝓝 u) (𝓝[{w : ℂ | 0 ≤ w.re}] (u*I)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by fun_prop : Continuous (fun u : ℝ => (u:ℂ)*I)).continuousAt,
      Eventually.of_forall fun x => by simp⟩
  exact tendsto_const_nhds.mul ((lap_cont ch₁ (inth₁ 0) _).tendsto.comp ht)

lemma far {u : ℝ} (hu : 1 < |u|) : ‖g u - ↑(1/u)‖ ≤ (u^2)⁻¹ := by
  have up : 1 < u^2 := by nlinarith [sq_abs u]
  have h := sub_nonneg.mpr (inv_le_one_of_one_le₀ up.le)
  have he : g u - ↑(1/u) = I * ↑(1 - √(1 - (u^2)⁻¹)) := by
    rw [g, f, ite_eq_right hu.not_ge, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hs := Real.sq_sqrt h
  have ha := Real.sqrt_nonneg (1 - (u^2)⁻¹)
  have hi : 0 ≤ (u^2)⁻¹ := by positivity
  apply abs_le.mpr
  constructor <;> nlinarith

def scaled (a t : ℝ) := g (t/a)
def term (a : ℝ) (n : ℤ) : C(ℝ, ℂ) :=
  ⟨fun x => scaled a (x+n) - ↑(a/n), by unfold scaled; exact (cg.comp
    ((continuous_id.add continuous_const).div_const _)).sub continuous_const⟩

lemma bound_term {a r : ℝ} (ha : 0 < a) {x y : ℝ} (hx : |x| ≤ r)
    (hy : 2*(a+r) < |y|) :
    ‖scaled a (x+y) - ↑(a/y)‖ ≤ (4*a^2 + 2*a*r) * |y| ^ (-(2:ℝ)) := by
  have hr := (abs_nonneg x).trans hx
  have yp : 0 < |y| := by linarith
  have hp : |y|/2 < |x+y| := by
    have := abs_sub (x+y) x
    rw [add_sub_cancel_left] at this
    linarith
  have xp : 0 < |x+y| := by linarith
  have hn := abs_pos.mp xp
  have yn := abs_pos.mp yp
  have h : 1 < |(x+y)/a| := by
    rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha]; linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(1/((x+y)/a)) : ℂ) _).trans ?_
  rw [Real.rpow_neg yp.le, Real.rpow_two, add_mul]
  apply add_le_add ((far h).trans _) _
  · rw [div_pow, inv_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity : 0 < (x+y)^2) (by positivity : 0 < |y|^2)).mpr
    have e : |y|^2 ≤ 4*(x+y)^2 := by nlinarith [sq_abs (x+y)]
    nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg a)]
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 1 / ((x+y)/a) - a/y = -(a*x)/((x+y)*y) by field_simp; ring,
      abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos ha, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ a*r * |y|^2 := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (show |y| ≤ 2*|x+y| by linarith) (show 0 ≤ a*r*|y| by positivity)]

lemma sum_term {a : ℝ} (ha : 0 < a) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖(term a n).restrict K‖ := by
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  have hr' := le_max_left r 0
  apply summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 2))
  refine isBigO_iff.mpr ⟨4*a^2 + 2*a*max r 0, ?_⟩
  have ht := Int.tendsto_coe_cofinite.eventually
    (tendsto_dist_right_cocompact_atTop (0:ℝ) (eventually_gt_atTop (2*(a+max r 0))))
  filter_upwards [ht] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |(n:ℝ)| ^ (-(2:ℝ)))]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  rintro ⟨x,hx⟩
  exact bound_term ha ((show |x| ≤ r by simpa [Real.dist_eq] using hr hx).trans hr') hn


def P (a : ℝ) : C(ℝ,ℂ) := ∑' n : ℤ, term a n

lemma sum_P {a : ℝ} (ha : 0 < a) (t : ℝ) : HasSum (fun n => term a n t) (P a t) :=
  hasSum_apply (summable_of_locally_summable_norm (sum_term ha)).hasSum _

lemma sym_P {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc (-(m:ℤ)) m, scaled a (t+n)) atTop (𝓝 (P a t)) := by
  refine (Tendsto.comp (sum_P ha t) (Finset.tendsto_Icc_neg (R := ℤ))).congr ?_
  intro m
  have he : (∑ n ∈ Finset.Icc (-(m:ℤ)) m, (↑(a/n):ℂ)) =
      -(∑ n ∈ Finset.Icc (-(m:ℤ)) m, (↑(a/n):ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij' (fun n _ => -n) (fun n _ => -n) <;> simp [div_neg] <;> intros <;> omega
  have hz : (∑ n ∈ Finset.Icc (-(m:ℤ)) m, (↑(a/n):ℂ)) = 0 := by linear_combination he / 2
  simp only [Function.comp_apply, term, coe_mk, Finset.sum_sub_distrib, hz, sub_zero]


lemma periodic_P {a : ℝ} (ha : 0 < a) : Function.Periodic (P a) 1 := by
  intro t
  let S := fun (x : ℝ) (m : ℕ) => ∑ n ∈ Finset.Icc (-(m:ℤ)) m, scaled a (x+n)
  have he (m : ℕ) : S (t+1) m + scaled a (t + (-(m:ℤ) : ℤ)) =
      S t m + scaled a (t+1+(m:ℕ)) := by
    let F (i : ℤ) := scaled a (t+i)
    have h : S (t+1) m = ∑ n ∈ Finset.Icc (-(m:ℤ)+1) (m+1), F n := by
      apply Finset.sum_bij' (fun n _ => n+1) (fun n _ => n-1)
      all_goals simp only [Finset.mem_Icc]; intros
      all_goals first | omega | (unfold F; push_cast; ring_nf)
    rw [h, show scaled a (t+1+(m:ℕ)) = F (m+1) by unfold F; push_cast; ring_nf]
    change _ + F (-(m:ℤ)) = (∑ n ∈ Finset.Icc (-(m:ℤ)) m, F n) + _
    rw [add_comm, ← Finset.sum_insert (by simp), add_comm (∑ _ ∈ _, _),
      ← Finset.sum_insert (by simp)]
    congr 1
    ext i
    simp
    omega
  have ht (x : ℝ) : Tendsto (fun n : ℤ => scaled a (x+n)) cofinite (𝓝 0) := by
    have hc : Tendsto (fun n : ℤ => (↑(a/n):ℂ)) cofinite (𝓝 0) := by
      have hh : Tendsto (fun n : ℤ => a / (n:ℝ)) cofinite (𝓝 0) := by
        simpa [div_eq_mul_inv, Function.comp_def] using
          (tendsto_inv₀_cobounded.comp (show Tendsto (fun n : ℤ => (n:ℝ)) cofinite
            (Bornology.cobounded ℝ) by rw [Metric.cobounded_eq_cocompact]; exact Int.tendsto_coe_cofinite)).const_mul a
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hh
    simpa [term] using (sum_P ha x).summable.tendsto_cofinite_zero.add hc
  have hp := (ht (t+1)).comp ((tendsto_natCast_atTop_atTop (R := ℤ)).mono_right atTop_le_cofinite)
  have hm := (ht t).comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℤ))).mono_right atBot_le_cofinite)
  simpa using tendsto_nhds_unique_of_eventuallyEq ((sym_P ha (t+1)).add hm)
    ((sym_P ha t).add hp) (Eventually.of_forall fun m => by simp only [Function.comp_apply]; simpa [S] using he m)


#print axioms sym_P
#print axioms periodic_P

