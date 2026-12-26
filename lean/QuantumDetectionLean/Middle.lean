module
public import QuantumDetectionLean.Mirror

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.EMetricSpace.BoundedVariation
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

namespace Variation
abbrev Plane := ℝ × ℝ
def rect (a b : ℝ) := Icc (0:ℝ) a ×ˢ Icc (-b) b
def mix (J : Plane → ℂ) (p : Plane) := J p - J (0,p.2) - (J (p.1,0) - J (0,0))
def mid (J : Plane → ℂ) (e t : ℝ) := mix J (Real.sqrt t,e/t)

variable {a b : ℝ} {J : Plane → ℂ}

lemma tube {k : Set ℝ} (hk : IsCompact k)
    (h : ∀ z ∈ k, ContDiffAt ℝ 2 J (0,z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc (-r) r ×ˢ k, ContDiffAt ℝ 2 J x := by
  let S := {p | ContDiffAt ℝ 2 J p}
  have sub : ({0} : Set ℝ) ×ˢ k ⊆ interior S := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change x = 0 at hx; subst x
    exact mem_interior_iff_mem_nhds.mpr ((h z hz).eventually (by decide))
  obtain ⟨U,V,hU,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton 0)))
  refine ⟨r/2, by positivity, fun p hp => interior_subset (hs ⟨hr' ?_,hv hp.2⟩)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [hp.1.1,hp.1.2]

open scoped NNReal
lemma grad_lip (h : ∀ p ∈ rect a b, ContDiffAt ℝ 2 J p) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ J) (rect a b) := by
  have hc : ContDiffOn ℝ 1 (fderiv ℝ J) (rect a b) :=
    fun p hp => ((h p hp).fderiv_right (by decide)).contDiffWithinAt
  exact hc.exists_lipschitzOnWith one_ne_zero ((convex_Icc ..).prod (convex_Icc ..))
    (isCompact_Icc.prod isCompact_Icc)

lemma dx_bound {C : ℝ≥0} (hl : LipschitzOnWith C (fderiv ℝ J) (rect a b))
    {x y : Plane} (hx : x ∈ rect a b) (hy : y ∈ rect a b) (v : Plane) :
    ‖fderiv ℝ J x v - fderiv ℝ J y v‖ ≤ C * dist x y * ‖v‖ := by
  refine ((fderiv ℝ J x - fderiv ℝ J y).le_opNorm v).trans ?_
  gcongr
  rw [← dist_eq_norm]
  exact hl.dist_le_mul x hx y hy

lemma mixed_bound {C : ℝ≥0} (h : ∀ p ∈ rect a b, ContDiffAt ℝ 2 J p)
    (hl : LipschitzOnWith C (fderiv ℝ J) (rect a b)) {x z : ℝ} (hp : (x,z) ∈ rect a b) :
    ‖mix J (x,z)‖ ≤ C*|z| * x := by
  have hz : (0:ℝ) ∈ Icc (-b) b := by constructor <;> linarith [hp.2.1,hp.2.2]
  have hy (t) (ht : t ∈ Icc 0 x) : t ∈ Icc 0 a := ⟨ht.1,ht.2.trans hp.1.2⟩
  let f (t : ℝ) := J (t,z)-J (t,0)
  let d (t : ℝ) := fderiv ℝ J (t,z) (1,0) - fderiv ℝ J (t,0) (1,0)
  have hd (t) (ht : t ∈ Icc 0 x) : HasDerivAt f (d t) t := by
    have e (w) (hw : w ∈ Icc (-b) b) :=
      ((h (t,w) ⟨hy t ht,hw⟩).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w)) rfl
    exact (e z hp.2).sub (e 0 hz)
  have hb (t) (ht : t ∈ Ico 0 x) : ‖d t‖ ≤ C*|z| := by
    have ht' := hy t (Ico_subset_Icc_self ht)
    simpa [d,Prod.norm_def,Prod.dist_eq] using dx_bound hl
      (x := (t,z)) (y := (t,0)) ⟨ht',hp.2⟩ ⟨ht',hz⟩ (1,0)
  have e := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hd t ht).hasDerivWithinAt)
    hb x (right_mem_Icc.mpr hp.1.1)
  rw [sub_zero] at e
  rwa [show mix J (x,z) = f x - f 0 by unfold mix f; dsimp; abel]

lemma along {C : ℝ≥0} (h : ∀ p ∈ rect a b, ContDiffAt ℝ 2 J p)
    (hl : LipschitzOnWith C (fderiv ℝ J) (rect a b)) {x z : ℝ → ℝ} {u v t : ℝ}
    (hx : HasDerivAt x u t) (hz : HasDerivAt z v t) (hp : (x t,z t) ∈ rect a b) :
    ‖deriv (fun w => mix J (x w,z w)) t‖ ≤ C*|z t| * |u| + C*|x t| * |v| := by
  have h0 : (0:ℝ) ∈ Icc (-b) b := by constructor <;> linarith [hp.2.1,hp.2.2]
  have h1 : (0:ℝ) ∈ Icc 0 a := left_mem_Icc.mpr (hp.1.1.trans hp.1.2)
  have p : (x t,0) ∈ rect a b := ⟨hp.1,h0⟩
  have q : (0,z t) ∈ rect a b := ⟨h1,hp.2⟩
  have df (w) (hw : w ∈ rect a b) := ((h w hw).differentiableAt (by decide)).hasFDerivAt
  have h2 := hasDerivAt_const t (0:ℝ)
  have hd := (((df _ hp).comp_hasDerivAt_of_eq t (hx.prodMk hz) rfl).sub
    ((df _ q).comp_hasDerivAt_of_eq t (h2.prodMk hz) rfl)).sub
    (((df _ p).comp_hasDerivAt_of_eq t (hx.prodMk h2) rfl).sub (hasDerivAt_const t (J (0,0))))
  have e := (norm_add_le _ _).trans (add_le_add (dx_bound hl hp p (u,0)) (dx_bound hl hp q (0,v)))
  rw [show (u, v) = ((u,0):Plane) + (0,v) by simp, map_add,sub_zero] at hd
  simp only [Pi.sub_def, Function.comp_def] at hd
  simp only [mix,hd.deriv]
  simp only [Prod.dist_eq,dist_self,dist_zero_right,Prod.norm_def,norm_zero,Real.norm_eq_abs,
    max_eq_left (abs_nonneg (_:ℝ)),max_eq_right (abs_nonneg (_:ℝ))] at e
  convert e using 2
  abel

theorem middle_rates (h : ∀ p ∈ rect a (1/2), ContDiffAt ℝ 2 J p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e t : ℝ, 0 < t → 2*|e| ≤ t → √t ≤ a →
      ‖mid J e t‖ ≤ C*|e| / √t ∧ ‖deriv (mid J e) t‖ ≤ C*|e| / (√t)^3 := by
  obtain ⟨C,hC⟩ := grad_lip h
  refine ⟨2*C,by positivity,?_⟩
  intro e t ht he ha
  have ht' := Real.sqrt_pos.mpr ht
  have hz : |e/t| ≤ 1/2 := by rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; linarith
  have hp : (√t,e/t) ∈ rect a (1/2) := ⟨⟨ht'.le,ha⟩,abs_le.mp hz⟩
  have dz : HasDerivAt (fun x => e/x) (-e/t^2) t := by
    simpa [Pi.div_def] using (hasDerivAt_const t e).div (hasDerivAt_id' t) ht.ne'
  constructor
  · refine (mixed_bound h hC hp).trans ?_
    rw [abs_div,abs_of_pos ht]
    field_simp
    rw [Real.sq_sqrt ht.le]
    nlinarith [show 0 ≤ (C:ℝ)*|e| * t by positivity]
  · refine (along h hC (Real.hasDerivAt_sqrt ht.ne') dz hp).trans ?_
    simp only [abs_div,abs_neg,abs_one,abs_of_pos ht,abs_of_pos ht',abs_of_pos (sq_pos_of_pos ht),
      abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) ht')]
    field_simp
    rw [Real.sq_sqrt ht.le]
    nlinarith [show 0 ≤ (C:ℝ)*|e| * t^2 by positivity]
