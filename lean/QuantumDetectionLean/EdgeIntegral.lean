module
public import QuantumDetectionLean.Integrals

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open MeasureTheory Variation
open scoped NNReal
/-- The parameter r is the unsigned distance from either edge.
The endpoint r = 0 need not be a point of differentiability. -/
theorem sqrt_integral {f : ℝ → ℂ} {b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ v ∈ Icc 0 b, DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ C) :
    IntervalIntegrable (fun r => ‖deriv (fun u => f (√u)) r‖) volume 0 (b^2) ∧
    (∫ r in (0:ℝ)..b^2, ‖deriv (fun u => f (√u)) r‖) ≤ C*b := by
  let g (r : ℝ) := ‖deriv (fun u => f (√u)) r‖
  let q (v : ℝ) := v^2
  have hc : ContinuousOn q (uIcc 0 b) := by unfold q; fun_prop
  have hd (v : ℝ) (_ : v ∈ Ioo (min 0 b) (max 0 b)) : HasDerivAt q (2*v) v := by
    simpa [q,Pi.pow_def] using (hasDerivAt_id' v).pow 2
  have hp (v : ℝ) (hv : v ∈ Ioo (min 0 b) (max 0 b)) : 0 ≤ 2*v := by
    rw [min_eq_left hb,max_eq_right hb] at hv; linarith [hv.1]
  have he (v : ℝ) (hv : v ∈ Ioc 0 b) : ‖(g ∘ q) v * (2*v)‖ ≤ C := by
    have hv' : 0 < v := hv.1
    have hf := (h v ⟨hv'.le,hv.2⟩).1.hasDerivAt
    have e := hf.scomp_of_eq (v^2) (Real.hasDerivAt_sqrt (sq_pos_of_pos hv').ne')
      (Real.sqrt_sq hv'.le).symm
    change ‖‖deriv (f ∘ Real.sqrt) (v^2)‖ * (2*v)‖ ≤ C
    rw [e.deriv,norm_smul,Real.sqrt_sq hv'.le,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp
    exact (h v ⟨hv'.le,hv.2⟩).2
  have hi : IntervalIntegrable (fun v => (g ∘ q) v * (2*v)) volume 0 b := by
    refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
    · exact (((measurable_deriv _).norm.comp (measurable_id.pow_const 2)).mul
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv using he v hv
  have ht := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hc hd hp).mp hi
  have eq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hc hd hp
  have h0 : q 0 = 0 := by simp [q]
  rw [h0] at eq ht
  refine ⟨ht,?_⟩
  change (∫ r in (0:ℝ)..q b, g r) ≤ C*b
  rw [← eq]
  apply le_trans (le_abs_self _)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hb] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
      (f := fun v => (g ∘ q) v * (2*v)) (C := C) (by rwa [uIoc_of_le hb]))

namespace Channels
theorem edge_L1 (P : Channels) {κ τ d b : ℝ} (hk : |κ| = 1) (ht : |τ| = 1)
    (hb : 0 ≤ b) (hd : ∀ v ∈ Icc 0 b, v^2 < 2+d*v^2) :
    ∃ r : ℝ, ∃ C : ℝ≥0, 0 < r ∧ ∀ s : ℝ, |s| ≤ r →
    let F := fun u => diff (P.edge κ τ d) s (√u)
    IntervalIntegrable (fun u => ‖deriv F u‖) volume 0 (b^2) ∧
    (∫ u in (0:ℝ)..b^2, ‖deriv F u‖) ≤ C * |s| * b := by
  obtain ⟨r,C,hr,h⟩ := compact_C1 (J := P.edge κ τ d) (a := 0) (b := b)
    (fun v hv => P.edge_smooth hk ht hv.1 (hd v hv))
  exact ⟨r,C,hr,fun s hs => sqrt_integral (f := diff (P.edge κ τ d) s) hb
    (fun v hv => ⟨(h s hs v hv).1,(h s hs v hv).2.2⟩)⟩
