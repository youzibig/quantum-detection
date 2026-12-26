module
public import QuantumDetectionLean.StationaryPhase.Expansion
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

/-- One-sided square-root expansion. The sign of the ray is absorbed into A. -/
def EdgeRegular (W : ℝ → ℝ) : Prop :=
  ∀ x σ : ℝ, ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧
    ∀ᶠ t in 𝓝[≥] (0:ℝ), W (x+σ*t) = W x + t * A (√t)

/-- Only data of the channel weight, with no phase or frequency parameter. -/
structure Weight (a : ℝ) (W : ℝ → ℝ) : Prop where
  period : Function.Periodic W (2*π)
  left : W (-a) = 0
  right : W a = 0
  regular : EdgeRegular W


