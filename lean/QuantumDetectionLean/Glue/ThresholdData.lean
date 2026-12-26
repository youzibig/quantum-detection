module
public import QuantumDetectionLean.Glue.PeakInput
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

def base (a : ℝ) := P_inf a (D_a a)

lemma eventually_valid {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ 0 < peakEps v L ∧ peakEps v L ≤ r := by
  have ht : Tendsto (peakEps v) atTop (𝓝 0) := by
    unfold peakEps
    exact tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0:ℝ) < 8))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (Iic_mem_nhds hr)] with L hL he
  exact ⟨hL,by unfold peakEps; positivity,he⟩

theorem data {v r₀ : ℝ} (hv : 0 < v) (hr₀ : 0 < r₀) :
    ∃ (r : ℝ) (d : FirstThresholdData v), 0 < r ∧ r ≤ π/8 ∧ r ≤ r₀ ∧
      d.peak.F_minus = family r ∧
      ∀ᶠ L in atTop, d.P_L L = probability (thresholdParam v L) L ∧
        d.P_inf_seq L = base (thresholdParam v L) := by
  obtain ⟨r,p,hr,hr',hr'',ha,hR,hM,hf⟩ := input hr₀ (by positivity : 0 < v/2*√(π/2))
  let E := peakEps v
  let op (L : ℕ) : ℝ → ℂ := if 1 ≤ L ∧ 0 < E L ∧ E L ≤ r then O L (E L) else 0
  let cl (L : ℕ) := family r L (E L) - op L
  have ho (L : ℕ) : Measurable (op L) := by
    unfold op
    split
    · rename_i h; exact measO h.2.1 (by linarith [h.2.2,Real.pi_pos]) _
    exact measurable_const
  have hb (L : ℕ) (hL : 1 ≤ L) (t : ℝ) (ht : t ∈ Icc (-π) π) (ht' : E L ≤ |t|) :
      ‖op L t‖ ≤ 1 ∧ ‖cl L t‖ ≤ err L t := by
    unfold cl op family E
    split
    · rename_i h; exact outer h.2.1 (by linarith [h.2.2,Real.pi_pos]) (abs_le.mpr ht) ht' hL
    simp [ (error_bounds L t).1 ]
  have hs := size_nonneg
  refine ⟨r,{
    hv := hv
    peak := p
    hA := ha
    hR := hR
    hM := hM.ge
    P_L := fun L => if 1 ≤ L ∧ 0 < E L ∧ E L ≤ r then probability (π-E L) L else 0
    P_inf_seq := fun L => if 1 ≤ L ∧ 0 < E L ∧ E L ≤ r then base (π-E L) else 0
    openTerm := op
    closedTerm := cl
    open_measurable := ho
    closed_measurable := fun L => (show Measurable (family r L (E L)) by
      rw [← hf]; exact p.F_measurable ..).sub (ho L)
    P_L_eq := ?_
    outer_split := ?_
    P_inf_eq := ?_
    open_bound := fun L hL t ht he => (hb L hL t ht he).1
    M_cl := 2*size+1
    C_sep := 2*size
    c_sep := Real.log 2
    C_edge := 1
    c_edge := β
    hM_cl := by positivity
    hC_sep := by positivity
    hc_sep := Real.log_pos (by norm_num)
    hC_edge := by norm_num
    hc_edge := βpos
    closed_unif := fun L hL t ht he => (hb L hL t ht he).2.trans (error_bounds ..).2
    closed_decay := fun L hL t ht he => (hb L hL t ht he).2
    },hr,hr',hr'',hf,?_⟩
  · intro L hL he
    rw [hf]
    unfold family E
    split
    · have hh := boundary_parseval 1 hL (e := -peakEps v L) (by rw [threshold_one]; linarith)
      rw [threshold_one,← sub_eq_add_neg] at hh
      exact hh
    simp
  · intro L _ _ t _ _
    rw [hf]
    simp [cl,E]
  · intro L _ he
    unfold op E
    split
    · rename_i h; exact pinf h.2.1 (by linarith) _
    simp
  filter_upwards [eventually_valid hv hr] with L hl
  simp only [E,ite_eq_left hl,thresholdParam,and_self]

theorem scaling {v : ℝ} (hv : 0 < v) :
    Tendsto (fun L : ℕ => (L:ℝ)*(probability (thresholdParam v L) L - base (thresholdParam v L))
      - oddInd L * v * Real.exp (-v)) atTop (𝓝 0) := by
  obtain ⟨_,d,_,_,_,_,hd⟩ := data hv Real.pi_pos
  apply (proposition9_scaling d).congr'
  filter_upwards [hd] with L h
  rw [h.1,h.2]
