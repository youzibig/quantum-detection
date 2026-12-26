module
public import QuantumDetectionLean.StationaryPhase.Fresnel
public import QuantumDetectionLean.StationaryPhase.Expansion
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

open scoped ContDiff

/-- Hypotheses on one side of a nondegenerate minimum. No smoothness at the far endpoint. -/
structure Phase (T : ℝ) (ψ v : ℝ → ℝ) (κ : ℝ) : Prop where
  length : 0 < T
  curvature : 0 < κ
  cont : ContinuousOn ψ (Icc 0 T)
  analytic : AnalyticAt ℝ ψ 0
  stationary : deriv ψ 0 = 0
  second : deriv (deriv ψ) 0 = κ
  diff : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (v t) t
  pos : ∀ t ∈ Ioo 0 T, 0 < v t

def quad (ψ : ℝ → ℝ) := dslope (dslope ψ 0) 0
def coord (ψ : ℝ → ℝ) (t : ℝ) := √(ψ t - ψ 0)
def scale (ψ : ℝ → ℝ) (t : ℝ) := (√(quad ψ t))⁻¹
def speed (ψ v : ℝ → ℝ) (t : ℝ) := v t / (2 * coord ψ t)

namespace Phase
variable {T κ : ℝ} {ψ v : ℝ → ℝ} (p : Phase T ψ v κ)
include p

theorem mono : StrictMonoOn ψ (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.cont
  rw [interior_Icc]
  intro t ht
  rw [(p.diff t ht).deriv]
  exact p.pos t ht

lemma gap {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < ψ t - ψ 0 :=
  sub_pos.mpr (p.mono (left_mem_Icc.mpr p.length.le) (Ioc_subset_Icc_self ht) ht.1)

lemma coord_pos {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < coord ψ t := sqrt_pos.2 (p.gap ht)

lemma quad_zero : quad ψ 0 = κ/2 := by
  let d := dslope ψ 0
  have ha : AnalyticAt ℝ d 0 := p.analytic.dslope 0
  have he : deriv ψ =ᶠ[𝓝 0] fun t => d t + t * deriv d t := by
    filter_upwards [ha.eventually_analyticAt] with t ht
    have e : ψ = fun x => x * d x + ψ 0 := by
      funext x
      simp [d, dslope_mul]
    have h := (((hasDerivAt_id' t).mul ht.differentiableAt.hasDerivAt).add_const (ψ 0))
    calc
      _ = deriv (fun x => x * d x + ψ 0) t := congrArg (fun f => deriv f t) e
      _ = _ := by simpa using h.deriv
  have h := ha.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℝ)).mul ha.deriv.differentiableAt.hasDerivAt)
  have he' := (h.congr_of_eventuallyEq he).deriv
  rw [p.second] at he'
  change dslope d 0 0 = _
  rw [dslope_same]
  linarith

lemma scale_eq {t : ℝ} (ht : t ∈ Ioc 0 T) : scale ψ t = t / coord ψ t := by
  have e : ψ t - ψ 0 = t^2 * quad ψ t := by
    rw [sq, mul_assoc, quad, dslope_mul, dslope_same, p.stationary, sub_zero, dslope_mul]
  have hp := ht.1
  unfold scale coord
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, div_mul_eq_div_div, div_self hp.ne', one_div]

lemma scale_exp : Expansion T (scale ψ) := by
  have hq : 0 < quad ψ 0 := by rw [p.quad_zero]; exact half_pos p.curvature
  have ha : AnalyticAt ℝ (scale ψ) 0 :=
    ((show ContDiffAt ℝ ω (quad ψ) 0 from ((p.analytic.dslope 0).dslope 0).contDiffAt).sqrt
      hq.ne').analyticAt.inv (sqrt_pos.mpr hq).ne'
  apply expansion_regular p.length ha
  intro δ hδ hd
  have hmem {x : ℝ} (hx : x ∈ Icc δ T) : x ∈ Ioc 0 T := ⟨hδ.trans_le hx.1,hx.2⟩
  have hm : AntitoneOn (fun t => (coord ψ t)⁻¹) (Icc δ T) := by
    intro x hx y hy hxy
    have he : coord ψ x ≤ coord ψ y := Real.sqrt_le_sqrt (sub_le_sub
      (p.mono.monotoneOn (Ioc_subset_Icc_self (hmem hx)) (Ioc_subset_Icc_self (hmem hy)) hxy) le_rfl)
    simpa using one_div_le_one_div_of_le (p.coord_pos (hmem hx)) he
  refine bv_congr ((BoundedVariationOn.id_Icc _ _).mul (bv_anti hd hm)) ?_
  intro x hx
  simpa [div_eq_mul_inv] using (p.scale_eq (hmem hx)).symm

lemma iv : IntervalIntegrable v volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.length.le).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg p.cont p.diff (fun t ht => (p.pos t ht).le))

lemma coord_cont : ContinuousOn (coord ψ) (Icc 0 T) := (p.cont.sub continuousOn_const).sqrt
lemma coord_diff (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (coord ψ) (speed ψ v t) t :=
  ((p.diff t ht).sub_const _).sqrt (p.gap (Ioo_subset_Ioc_self ht)).ne'

lemma speed_pos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < speed ψ v t :=
  div_pos (p.pos t ht) (mul_pos (by norm_num) (p.coord_pos (Ioo_subset_Ioc_self ht)))

lemma coord_integral (L : ℝ) :
    IntervalIntegrable (fun t => speed ψ v t * cos (L*ψ t)) volume 0 T ∧
    (∫ t in (0:ℝ)..T, speed ψ v t * cos (L*ψ t)) =
      ∫ x in (0:ℝ)..coord ψ T, cos (L*ψ 0 + L*x^2) := by
  have hT := p.length
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg p.coord_cont p.coord_diff
      (fun t ht => (p.speed_pos t ht).le))
  refine ⟨hi.mul_continuousOn (by rw [uIcc_of_le hT.le]; have := p.cont; fun_prop), ?_⟩
  let g (x : ℝ) := cos (L*ψ 0 + L*x^2)
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := T) (f := coord ψ) (f' := speed ψ v) (g := g)
    (by rw [uIcc_of_le hT.le]; exact p.coord_cont)
    (by rw [min_eq_left hT.le, max_eq_right hT.le]; exact p.coord_diff)
    (by rw [min_eq_left hT.le, max_eq_right hT.le]; exact fun t ht => (p.speed_pos t ht).le)
  rw [show coord ψ 0 = 0 by simp [coord]] at h
  refine Eq.trans ?_ h
  apply intervalIntegral.integral_congr_ae_restrict
  apply ae_inside hT
  intro t ht
  have he : coord ψ t ^ 2 = ψ t - ψ 0 := Real.sq_sqrt (p.gap (Ioo_subset_Ioc_self ht)).le
  simp only [Function.comp_apply, g, he]
  ring_nf

#print axioms scale_exp
#print axioms coord_integral

