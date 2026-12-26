module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.DSlope
public import QuantumDetectionLean.StationaryPhase.Variation
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

open scoped ENNReal ContDiff
variable {f g : ℝ → ℝ} {a b T : ℝ} {s : Set ℝ}

lemma bv_add (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x => f x + g x) s := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) ?_
  apply iSup_le
  rintro ⟨n, ⟨u, hm, hu⟩⟩
  have bound (p : ℝ → ℝ) :
      ∑ i ∈ Finset.range n, edist (p (u (i+1))) (p (u i)) ≤ eVariationOn p s :=
    eVariationOn.sum_le_of_monotoneOn_Iic (hm.monotoneOn _) (fun i _ => hu i)
  apply le_trans _ (add_le_add (bound f) (bound g))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => edist_add_add_le _ _ _ _

lemma bv_mono (h : a ≤ b) (hf : MonotoneOn f (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  simpa using hf.locallyBoundedVariationOn a b (left_mem_Icc.mpr h) (right_mem_Icc.mpr h)

lemma bv_const (c : ℝ) : BoundedVariationOn (fun _ => c) s :=
  (show MonotoneOn (fun _ : ℝ => c) s from fun _ _ _ _ _ => le_rfl).boundedVariationOn
    (C := |c|) (fun _ _ => le_rfl)

lemma bv_sub (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x => f x - g x) s := by
  simpa [sub_eq_add_neg, Pi.mul_def] using bv_add hf ((bv_const (-1)).mul hg)

lemma bv_anti (h : a ≤ b) (hf : AntitoneOn f (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  have hm : MonotoneOn (fun t => -f t) (Icc a b) :=
    fun _ hx _ hy e => neg_le_neg (hf hx hy e)
  simpa using bv_sub (bv_const 0) (bv_mono h hm)

lemma bv_congr (hf : BoundedVariationOn f s) (e : EqOn f g s) : BoundedVariationOn g s := by
  unfold BoundedVariationOn
  rw [← eVariationOn.congr e]
  exact hf

lemma bv_join {c : ℝ} (h : a ≤ b) (k : b ≤ c)
    (hf : BoundedVariationOn f (Icc a b)) (hg : BoundedVariationOn f (Icc b c)) :
    BoundedVariationOn f (Icc a c) := by
  unfold BoundedVariationOn
  rw [← Icc_union_Icc_eq_Icc h k, eVariationOn.union f (isGreatest_Icc h) (isLeast_Icc k)]
  exact ENNReal.add_ne_top.mpr ⟨hf,hg⟩

lemma bv_near (hT : 0 < T) (hf : ContDiffAt ℝ 1 f 0)
    (ht : ∀ δ, 0 < δ → δ ≤ T → BoundedVariationOn f (Icc δ T)) :
    BoundedVariationOn f (Icc 0 T) := by
  obtain ⟨C,U,hU,hC⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hU
  let δ := min (r/2) T
  have hδ : 0 < δ := by unfold δ; positivity
  have hδT : δ ≤ T := min_le_right _ _
  refine bv_join hδ.le hδT ?_ (ht δ hδ hδT)
  have he : MapsTo id (Icc 0 δ) U := by
    intro x hx
    apply hu
    rw [Metric.mem_ball, Real.dist_eq, id_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact hC.comp_boundedVariationOn he (BoundedVariationOn.id_Icc _ _)

/-- First order one-sided expansion with a bounded variation coefficient. -/
def Expansion (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, BoundedVariationOn w (Icc 0 T) ∧ ∀ x ∈ Ioo 0 T, f x = f 0 + x * w x

lemma dslope_mul (f : ℝ → ℝ) (x : ℝ) : x * dslope f 0 x = f x - f 0 := by
  simpa using sub_smul_dslope f 0 x

lemma expansion_regular (hT : 0 < T) (ha : AnalyticAt ℝ f 0)
    (ht : ∀ δ, 0 < δ → δ ≤ T → BoundedVariationOn f (Icc δ T)) : Expansion T f := by
  refine ⟨dslope f 0, bv_near hT (ha.dslope 0).contDiffAt ?_, fun x _ => by rw [dslope_mul]; ring⟩
  intro δ hδ hd
  have hm : AntitoneOn (fun x => x⁻¹) (Icc δ T) :=
    fun _ hx _ _ h => by simpa using one_div_le_one_div_of_le (hδ.trans_le hx.1) h
  apply bv_congr ((bv_anti hd hm).mul (bv_sub (ht δ hδ hd) (bv_const (f 0))))
  intro x hx
  have hp := hδ.trans_le hx.1
  simp only [Pi.mul_apply, ← dslope_mul f x, inv_mul_cancel_left₀ hp.ne']

lemma Expansion.mul (hf : Expansion T f) (hg : Expansion T g) :
    Expansion T (fun x => f x * g x) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨_, bv_add ((bv_const (f 0)).mul hv) (bv_add ((bv_const (g 0)).mul hu)
    ((BoundedVariationOn.id_Icc _ _).mul (hu.mul hv))), ?_⟩
  intro x hx
  simp only [Pi.mul_apply, id_eq, he x hx, he' x hx]
  ring

lemma Expansion.sub (hf : Expansion T f) (hg : Expansion T g) :
    Expansion T (fun x => f x - g x) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  refine ⟨_, bv_sub hu hv, ?_⟩
  intro x hx
  dsimp only
  rw [he x hx, he' x hx]
  ring

lemma expansion_const (T c : ℝ) : Expansion T (fun _ => c) :=
  ⟨_, bv_const 0, by simp⟩


lemma ae_inside (hT : 0 < T) {p : ℝ → Prop} (hp : ∀ t ∈ Ioo 0 T, p t) :
    ∀ᵐ t ∂volume.restrict (uIoc 0 T), p t := by
  rw [uIoc_of_le hT.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) T)] with t ht hn using
      hp t ⟨ht.1, lt_of_le_of_ne ht.2 hn⟩

#print axioms expansion_regular

