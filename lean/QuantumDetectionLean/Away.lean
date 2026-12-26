module
public import QuantumDetectionLean.EdgeIntegral

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open Variation
open scoped Real NNReal
namespace Separated
variable (S : Separated)
def quotientAt (τ : ℝ) (p : Plane) := S.num (p.1,τ*p.2) / S.den (p.1,τ*p.2)
theorem away {t₀ τ : ℝ} (h : 0 < t₀) (hτ : |τ| = 1) :
    ∃ r : ℝ, ∃ C : ℝ≥0, 0 < r ∧ ∀ e : ℝ, |e| ≤ r →
      ∀ t ∈ Icc t₀ π, DifferentiableAt ℝ (diff (S.quotientAt τ) e) t ∧
        ‖diff (S.quotientAt τ) e t‖ ≤ C*|e| ∧ ‖deriv (diff (S.quotientAt τ) e) t‖ ≤ C*|e| := by
  apply compact_C1
  intro t ht
  have ht' := h.trans_le ht.1
  have he : |τ*t| = t := by rw [abs_mul,hτ,one_mul,abs_of_pos ht']
  have hu : 0 < |τ*t| := by rw [he]; exact ht'
  have hv : |τ*t| ≤ π := he.le.trans ht.2
  have hn : S.den (0,τ*t) ≠ 0 := by
    intro e
    have := S.lower _ hu hv
    rw [e,zero_re] at this
    norm_num at this
  have hc : ContDiffAt ℝ 2 (fun p : Plane => (p.1,τ*p.2)) (0,t) := by fun_prop
  exact divN ((S.numAnalytic _ hu hv).contDiffAt.comp (f := fun p : Plane => (p.1,τ*p.2)) _ hc)
    ((S.denAnalytic _ hu hv).contDiffAt.comp (f := fun p : Plane => (p.1,τ*p.2)) _ hc) hn
end Separated
