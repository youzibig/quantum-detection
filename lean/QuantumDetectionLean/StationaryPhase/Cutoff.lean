module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import QuantumDetectionLean.StationaryPhase.Stationary
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

open scoped ContDiff
variable {T κ : ℝ} {ψ v v' F B B' : ℝ → ℝ}

lemma cutoff_expansion (hT : 0 < T) (χ : ContDiffBump (0:ℝ)) : Expansion T χ := by
  apply expansion_regular hT
  · exact (analyticAt_const (v := (1:ℝ))).congr χ.eventuallyEq_one.symm
  intro δ _ _
  obtain ⟨C,hC⟩ := (χ.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc δ T) isCompact_Icc
  exact hC.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc _ _)

lemma Amplitude.cut (h : Amplitude T κ v F B) (hT : 0 < T) (χ : ContDiffBump (0:ℝ)) :
    Amplitude T κ v (fun t => χ t * F t) (fun t => χ t * B t) := by
  refine ⟨(cutoff_expansion hT χ).mul h.regular, by rw [h.center]; ring, ?_⟩
  intro t ht
  linear_combination χ t * (h.identity t ht)

theorem stationary_cutoff (p : Phase T ψ v κ) (q : Phase T (fun x => ψ (-x)) v' κ)
    (h : Amplitude T κ v F B) (k : Amplitude T κ v' (fun x => F (-x)) B')
    (χ : ContDiffBump (0:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      |(∫ t in -T..T, χ t * F t * cos (L*ψ t)) - mainTerm κ (F 0) (ψ 0) L| ≤ C/L := by
  have hc : χ 0 = 1 := χ.eventuallyEq_one.eq_of_nhds
  have h' : Amplitude T κ v' (fun t => χ (-t) * F (-t)) (fun t => χ t * B' t) := by
    simpa only [χ.neg] using k.cut p.length χ
  simpa only [hc, one_mul] using stationary p q (h.cut p.length χ) h'

theorem cutoff_exists (hT : 0 < T) :
    ∃ χ : ContDiffBump (0:ℝ), ContDiff ℝ ∞ χ ∧ (∀ᶠ t in 𝓝 0, χ t = 1) ∧
      ∀ t : ℝ, T/2 ≤ |t| → χ t = 0 := by
  let χ : ContDiffBump (0:ℝ) := ⟨T/4,T/2, by positivity, by linarith⟩
  exact ⟨χ, χ.contDiff, χ.eventuallyEq_one, fun t ht => χ.zero_of_le_dist
    (by simpa [Real.dist_eq,χ])⟩

#print axioms stationary_cutoff
#print axioms cutoff_exists

