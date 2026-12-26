module
public import QuantumDetectionLean.Bessel.Angular
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

/-- The extra square term cancels the last mixed term in the derivative. -/
def energy (x : ℝ) := x * (J₀ x ^ 2 + J₁ x ^ 2) - J₀ x * J₁ x + J₀ x ^ 2 / (2*x)

theorem dEnergy {x : ℝ} (hx : 0 < x) :
    HasDerivAt energy (-(J₀ x ^ 2 / (2*x^2))) x := by
  have a := dJ₀ x
  have b := dJ₁ hx
  unfold energy
  convert (((hasDerivAt_id' x).mul ((a.pow 2).add (b.pow 2))).sub (a.mul b)).add
    ((a.pow 2).div ((hasDerivAt_id' x).const_mul 2) (by positivity)) using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

theorem energy_anti : AntitoneOn energy (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun x hx => (dEnergy hx).continuousAt.continuousWithinAt
  · exact fun x hx => (dEnergy (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(dEnergy (interior_subset hx)).deriv]
    exact neg_nonpos.mpr (by positivity)

theorem bound_J : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |J₀ x| ≤ C * x ^ (-(1:ℝ)/2) ∧ |J₁ x| ≤ C * x ^ (-(1:ℝ)/2) := by
  refine ⟨√(2 * energy 1), by positivity, ?_⟩
  intro x hx
  have xp : 0 < x := by linarith
  have h := energy_anti (show 1 ∈ Ioi (0:ℝ) from zero_lt_one) xp hx
  change x * (J₀ x ^ 2 + J₁ x ^ 2) - J₀ x * J₁ x + J₀ x ^ 2 / (2*x) ≤ energy 1 at h
  have hh : x * (J₀ x ^ 2 + J₁ x ^ 2) ≤ 2 * energy 1 := by
    nlinarith [sq_nonneg (J₀ x - J₁ x), mul_nonneg (sub_nonneg.mpr hx)
      (add_nonneg (sq_nonneg (J₀ x)) (sq_nonneg (J₁ x))),
      show 0 ≤ J₀ x ^ 2 / (2*x) by positivity]
  rw [neg_div, Real.rpow_neg xp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  have aux (z : ℝ) (hz : z^2 ≤ J₀ x ^ 2 + J₁ x ^ 2) :
      |z| ≤ √(2 * energy 1) / √x := by
    rw [le_div_iff₀ (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs, Real.sq_sqrt xp.le, mul_comm]
    exact (mul_le_mul_of_nonneg_left hz xp.le).trans hh
  exact ⟨aux _ (le_add_of_nonneg_right (sq_nonneg _)), aux _ (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem decay_J₀ : J₀ =O[atTop] (fun x : ℝ => x ^ (-(1:ℝ)/2)) := by
  obtain ⟨C,hC,h⟩ := bound_J
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) (-(1:ℝ)/2))] using (h x hx).1

theorem decay_J₁ : J₁ =O[atTop] (fun x : ℝ => x ^ (-(1:ℝ)/2)) := by
  obtain ⟨C,hC,h⟩ := bound_J
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) (-(1:ℝ)/2))] using (h x hx).2

theorem zero_J₀ : Tendsto J₀ atTop (𝓝 0) :=
  decay_J₀.trans_tendsto (by simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2))

theorem zero_J₁ : Tendsto J₁ atTop (𝓝 0) :=
  decay_J₁.trans_tendsto (by simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2))

#print axioms decay_J₀
#print axioms decay_J₁

