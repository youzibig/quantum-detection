module
public import QuantumDetectionLean.Pole

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open MeasureTheory
abbrev Pair := ℂ × ℂ
def part (F : Pair → ℂ) (x : Pair) : ℂ := fderiv ℂ F x (1,0)
lemma part_deriv {F : Pair → ℂ} {x : Pair} (h : DifferentiableAt ℂ F x) :
    HasDerivAt (fun u => F (u,x.2)) (part F x) x.1 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq _ ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const _ x.2)) rfl

def quotient (F : Pair → ℂ) (z : ℂ → ℂ) (x : Pair) :=
  dslope (fun u => F (u,x.2)) (z x.2) x.1

theorem smooth_quotient {F : Pair → ℂ} {z : ℂ → ℂ} {n : ℕ}
    (hf : ContDiffAt ℂ (n+1) F 0) (hz : AnalyticAt ℂ z 0) (h0 : z 0 = 0) :
    ContDiffAt ℂ n (quotient F z) 0 := by
  let L : Pair → ℂ → Pair := fun x a => (z x.2 + a*(x.1-z x.2), x.2)
  let G : Pair → ℂ → ℂ := fun x a => part F (L x a)
  let k := (fun t : ℝ => (t : ℂ)) '' Icc 0 1
  have hk : IsCompact k := isCompact_Icc.image continuous_ofReal
  have he := isUniformEmbedding_ofReal.isClosedEmbedding
  let μ := Measure.map (fun t : ℝ => (t:ℂ)) volume
  have hpre : (fun t : ℝ => (t:ℂ)) ⁻¹' k = Icc 0 1 :=
    Set.preimage_image_eq _ ofReal_injective
  have hm : μ k ≠ ⊤ := by
    rw [show μ = _ from rfl, Measure.map_apply he.continuous.measurable hk.measurableSet,hpre]
    exact measure_Icc_lt_top.ne
  let S := {p : Pair × ℂ | ContDiffAt ℂ n G.uncurry p ∧ DifferentiableAt ℂ F (L p.1 p.2)}
  have sub : ({0} : Set Pair) ×ˢ k ⊆ interior S := by
    rintro ⟨x,a⟩ ⟨hx,_⟩
    change x = 0 at hx; subst x
    have hl : ContDiffAt ℂ n L.uncurry (0,a) := by
      have hza : ContDiffAt ℂ n (fun p : Pair × ℂ => z p.1.2) (0,a) :=
        ContDiffAt.comp (0,a) (g := z) (f := fun p : Pair × ℂ => p.1.2) hz.contDiffAt (by fun_prop)
      exact (hza.add (contDiffAt_snd.mul ((contDiffAt_fst.comp _ contDiffAt_fst).sub hza))).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)
    have hl0 : L 0 a = 0 := by simp [L,h0]
    have hg : ContDiffAt ℂ n G.uncurry (0,a) := by
      have hp : ContDiffAt ℂ n (part F) 0 :=
        (hf.fderiv_right (by exact le_rfl)).clm_apply contDiffAt_const
      have hp' : ContDiffAt ℂ n (part F) (L.uncurry (0,a)) := by rwa [Function.uncurry_apply_pair,hl0]
      exact hp'.comp _ hl
    rw [mem_interior_iff_mem_nhds]
    have ht : Tendsto L.uncurry (𝓝 (0,a)) (𝓝 0) := by
      simpa only [Function.uncurry_apply_pair,hl0] using hl.continuousAt.tendsto
    filter_upwards [hg.eventually (by simp),ht.eventually (hf.eventually (by simp))] with p h₁ h₂
    exact ⟨h₁,h₂.differentiableAt (by simp)⟩
  obtain ⟨U,V,hU,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  have hU0 := hU.mem_nhds (hu (mem_singleton 0))
  have hG (x) (hx : x ∈ U) (a) (ha : a ∈ k) : (x,a) ∈ S :=
    interior_subset (hs ⟨hx,hv ha⟩)
  have hc : ContDiffOn ℂ (↑(n : ℕ∞)) G.uncurry (U ×ˢ k) :=
    fun p hp => (hG _ hp.1 _ hp.2).1.contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (f := G) hU hk (Subset.refl k) hc hm
  refine (hi.contDiffAt hU0).congr_of_eventuallyEq ?_
  filter_upwards [hU0] with x hx
  unfold μ
  rw [Measure.restrict_map he.continuous.measurable hk.measurableSet,hpre,he.integral_map,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have ht (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) := hG x hx t
    (mem_image_of_mem _ (show t ∈ Icc (0:ℝ) 1 by simpa using ht))
  have hcont : ContinuousOn (fun t : ℝ => G x t) (uIcc 0 1) := fun t h =>
    ((ht t h).1.continuousAt.comp (f := fun b : ℝ => (x,(b:ℂ))) (by fun_prop)).continuousWithinAt
  unfold quotient
  by_cases e : x.1 = z x.2
  · have hh := part_deriv (ht 0 (by simp)).2
    simp [L,e] at hh
    simp [e,dslope_same,hh.deriv,G,L]
  let d := x.1-z x.2
  have hd : d ≠ 0 := sub_ne_zero.mpr e
  have hD (t : ℝ) (ht' : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun b : ℝ => F (L x b)) (G x t * d) t := by
    have hd' : HasDerivAt (fun a : ℂ => z x.2 + a*d) d (t:ℂ) := by
      simpa using ((hasDerivAt_id' (t:ℂ)).mul_const d).const_add (z x.2)
    exact ((part_deriv (ht t ht').2).comp (t:ℂ) hd').comp_ofReal
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((hcont.mul continuousOn_const).intervalIntegrable)
  rw [intervalIntegral.integral_mul_const] at eq
  simp [L] at eq
  rw [dslope_of_ne _ e,slope_def_field,div_eq_iff hd]
  exact eq.symm
