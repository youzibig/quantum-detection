module
public import QuantumDetectionLean.StationaryPhase.Cutoff
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

variable {ψ v F : ℝ → ℝ} {T κ : ℝ}

/-- Standard regular case. Analyticity is local at zero. Away from the minimum
only bounded variation of the ordinary quotient is needed. -/
theorem regular_amplitude (p : Phase T ψ v κ) (hF : AnalyticAt ℝ F 0)
    (away : ∀ δ, 0 < δ → δ ≤ T →
      BoundedVariationOn (fun t => F t / deriv ψ t) (Icc δ T)) :
    Amplitude T κ v F (fun t => F t / dslope (deriv ψ) 0 t) := by
  let D := dslope (deriv ψ) 0
  have he (t : ℝ) : t * D t = deriv ψ t := by rw [dslope_mul, p.stationary, sub_zero]
  have h0 : D 0 = κ := by unfold D; rw [dslope_same, p.second]
  have hn : D 0 ≠ 0 := h0.symm ▸ p.curvature.ne'
  constructor
  · apply expansion_regular p.length (hF.div (p.analytic.deriv.dslope 0) hn)
    intro δ hδ hd
    refine bv_congr ((BoundedVariationOn.id_Icc _ _).mul (away δ hδ hd)) ?_
    intro t ht
    have hp := hδ.trans_le ht.1
    change t * (F t / deriv ψ t) = F t / D t
    rw [← he t, ← mul_div_assoc, mul_div_mul_left _ _ hp.ne']
  · change F 0 = κ * (F 0 / D 0)
    rw [h0,mul_div_cancel₀ _ p.curvature.ne']
  · intro t ht
    have e := (he t).trans (p.diff t ht).deriv
    have hD : D t ≠ 0 := right_ne_zero_of_mul (e.symm ▸ (p.pos t ht).ne')
    change t * F t = v t * (F t / D t)
    rw [← e, mul_assoc, mul_div_cancel₀ _ hD]

theorem stationary_regular {v' : ℝ → ℝ}
    (p : Phase T ψ v κ) (q : Phase T (fun x => ψ (-x)) v' κ)
    (hF : AnalyticAt ℝ F 0)
    (right : ∀ δ, 0 < δ → δ ≤ T → BoundedVariationOn (fun t => F t / deriv ψ t) (Icc δ T))
    (left : ∀ δ, 0 < δ → δ ≤ T →
      BoundedVariationOn (fun t => F (-t) / deriv (fun x => ψ (-x)) t) (Icc δ T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      |(∫ t in -T..T, F t * cos (L*ψ t)) -
        √(2*π/(L*κ)) * F 0 * cos (L*ψ 0 + π/4)| ≤ C/L := by
  have ha : AnalyticAt ℝ (fun t => F (-t)) 0 :=
    hF.comp_of_eq analyticAt_id.neg (by simp)
  exact stationary p q (regular_amplitude p hF right) (regular_amplitude q ha left)

#print axioms regular_amplitude
#print axioms stationary_regular

