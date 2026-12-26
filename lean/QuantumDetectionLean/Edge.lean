module
public import QuantumDetectionLean.Charts

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

namespace Variation
open scoped NNReal ENNReal

def diff (J : Plane → ℂ) (s v : ℝ) := J (s,v)-J (0,v)

theorem compact_C1 {J : Plane → ℂ} {a b : ℝ}
    (h : ∀ v ∈ Icc a b, ContDiffAt ℝ 2 J (0,v)) :
    ∃ r : ℝ, ∃ C : ℝ≥0, 0 < r ∧ ∀ s : ℝ, |s| ≤ r →
      ∀ v ∈ Icc a b, DifferentiableAt ℝ (diff J s) v ∧
        ‖diff J s v‖ ≤ C*|s| ∧ ‖deriv (diff J s) v‖ ≤ C*|s| := by
  obtain ⟨r,hr,hU⟩ := tube isCompact_Icc h
  let U := Icc (-r) r ×ˢ Icc a b
  have hc : Convex ℝ U := (convex_Icc ..).prod (convex_Icc ..)
  have hk : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have h1 : ContDiffOn ℝ 1 J U := fun p hp => ((hU p hp).of_le (by decide)).contDiffWithinAt
  have h2 : ContDiffOn ℝ 1 (fderiv ℝ J) U := fun p hp =>
    ((hU p hp).fderiv_right (by decide)).contDiffWithinAt
  obtain ⟨B,hB⟩ := h1.exists_lipschitzOnWith one_ne_zero hc hk
  obtain ⟨C,hC⟩ := h2.exists_lipschitzOnWith one_ne_zero hc hk
  refine ⟨r,B+C,hr,?_⟩
  intro s hs v hv
  have p : (s,v) ∈ U := ⟨abs_le.mp hs,hv⟩
  have q : (0,v) ∈ U := ⟨by simp [hr.le],hv⟩
  have d (w) (hw : (w,v) ∈ U) := ((hU _ hw).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq v
    ((hasDerivAt_const _ w).prodMk (hasDerivAt_id' v)) rfl
  have hd := (d s p).sub (d 0 q)
  have db := hB.dist_le_mul _ p _ q
  have dc := hC.dist_le_mul _ p _ q
  rw [dist_eq_norm] at db dc
  simp [Prod.dist_eq] at db dc
  refine ⟨hd.differentiableAt,db.trans (by simp [add_mul]; positivity),?_⟩
  simp only [Pi.sub_def,Function.comp_def] at hd
  unfold diff
  rw [hd.deriv]
  refine ((fderiv ℝ J (s,v)-fderiv ℝ J (0,v)).le_opNorm (0,1)).trans ?_
  simp [Prod.norm_def,add_mul]
  exact dc.trans (le_add_of_nonneg_left (by positivity))

def edgeMap (c d v : ℝ) := c+d*v^2
lemma edge_variation (c d b : ℝ) (F : ℝ → ℂ) :
    eVariationOn F (edgeMap c d '' Icc 0 b) =
    eVariationOn (F ∘ edgeMap c d) (Icc 0 b) := by
  symm
  rcases le_total 0 d with hd|hd
  · apply eVariationOn.comp_eq_of_monotoneOn
    intro x hx y _ hxy
    exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy _) hd) _
  · apply eVariationOn.comp_eq_of_antitoneOn
    intro x hx y _ hxy
    exact add_le_add_right (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 hxy _) hd) _

lemma edge_inverse {c d : ℝ} (hd : |d| = 1) {v : ℝ} (hv : 0 ≤ v) :
    √|edgeMap c d v - c| = v := by
  simp [edgeMap,abs_mul,hd,Real.sqrt_sq hv]

theorem edge_TV {J : Plane → ℂ} {b : ℝ}
    (h : ∀ v ∈ Icc 0 b, ContDiffAt ℝ 2 J (0,v)) :
    ∃ r : ℝ, ∃ C : ℝ≥0, 0 < r ∧ ∀ s : ℝ, |s| ≤ r →
    ∀ c d : ℝ, |d| = 1 →
    eVariationOn (fun u => diff J s (√|u-c|)) (edgeMap c d '' Icc 0 b) ≤
      ENNReal.ofReal (C * |s|) * ENNReal.ofReal b := by
  obtain ⟨r,C,hr,hC⟩ := compact_C1 h
  refine ⟨r,C,hr,?_⟩
  intro s hs c d hd
  have hl : LipschitzOnWith (C * ‖s‖₊) (diff J s) (Icc 0 b) :=
    (convex_Icc ..).lipschitzOnWith_of_nnNorm_deriv_le (fun v hv => (hC s hs v hv).1)
      (fun v hv => by rw [← NNReal.coe_le_coe]; exact (hC s hs v hv).2.2)
  rw [edge_variation]
  have he : EqOn ((fun u => diff J s (√|u-c|)) ∘ edgeMap c d) (diff J s ∘ id) (Icc 0 b) :=
    fun v hv => congrArg (diff J s) (edge_inverse hd hv.1)
  rw [eVariationOn.congr he]
  have he' : ENNReal.ofReal |s| = (‖s‖₊ : ℝ≥0∞) := by rw [← Real.norm_eq_abs, ← coe_nnNorm,ENNReal.ofReal_coe_nnreal]
  simpa [eVariationOn_id_Icc,ENNReal.ofReal_mul,he'] using hl.comp_eVariationOn_le (mapsTo_id (Icc 0 b))
