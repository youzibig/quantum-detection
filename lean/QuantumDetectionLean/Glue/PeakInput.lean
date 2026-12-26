module
public import QuantumDetectionLean.Glue.PeakIntegral
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

/-- The extension is used only to totalize the local family outside its range.
The threshold sequence enters this range eventually. -/
def family (r : ℝ) (L : ℕ) (e : ℝ) : ℝ → ℂ :=
  if 1 ≤ L ∧ 0 < e ∧ e ≤ r then F L e else 0

lemma scaled {e t : ℝ} (he : 0 < e) (ht : |t| ≤ e/2) :
    let y := t/(e*√e)
    |√e*y| ≤ 1/2 ∧ e*(√e*y) = t := by
  dsimp only
  rw [show √e*(t/(e*√e)) = t/e by field_simp,abs_div,abs_of_pos he]
  exact ⟨(div_le_iff₀ he).mpr (by linarith),by field_simp⟩

lemma lead_bound (L : ℕ) (e : ℝ) : ‖lead L e‖ ≤ 2*c₀ := by
  have hc := cpos
  have hr : -(L:ℝ)*√(2*e/π) ≤ 0 := by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  have ho : |oddInd L| ≤ 1 := by unfold oddInd; split <;> norm_num
  rw [lead, norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,norm_ofNat,
    norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hc,mul_one,
    Complex.norm_exp,neg_re,ofReal_re]
  apply le_trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by rwa [← neg_mul])))
  exact mul_le_of_le_one_right (by positivity) ho

lemma input {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) :
    ∃ (r : ℝ) (d : PeakPointwiseInput), 0 < r ∧ r ≤ π/8 ∧ r ≤ r₀ ∧ d.A = π ∧ d.R = 1/2 ∧
      d.M = M ∧ d.F_minus = family r := by
  obtain ⟨r₁,k,B,hr₁,hk,hB,hd⟩ := den_bounds
  obtain ⟨C,hC,hn⟩ := num_bound hM
  obtain ⟨r₂,A,hr₂,hA,ht⟩ := transition
  let r := min (min (π/8) r₀) (min r₁ r₂)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ π/8 := (min_le_left ..).trans (min_le_left ..)
  have hc := cpos
  let g (L : ℕ) (e y : ℝ) : ℂ := if 1 ≤ L ∧ 0 < e ∧ e ≤ r then den (√e) y else 1/2+I*c₀*y
  let f (L : ℕ) (e y : ℝ) : ℂ := if 1 ≤ L ∧ 0 < e ∧ e ≤ r then num L (√e) y else 0
  have hsmall {e : ℝ} (he : e ≤ r) : e < π/4 := by linarith [Real.pi_pos]
  have hb {e t : ℝ} (he : 0 < e) (hh : e ≤ r) (hu : |t| ≤ e/2) :=
    hd (√e) (t/(e*√e)) (by positivity) (by rw [Real.sq_sqrt he.le]; exact hh.trans ((min_le_right ..).trans (min_le_left ..))) (scaled he hu).1
  refine ⟨r,{
    A := π
    R := 1/2
    M := M
    hA := Real.pi_pos
    hR := by norm_num
    hM := hM
    c1 := min k (min (1/2) c₀ / √2)
    C2 := B
    C3 := C+2*c₀/√r
    CF := A
    hc1 := by positivity
    hC2 := hB
    hC3 := by positivity
    hCF := hA
    F_minus := family r
    D_scaled := g
    P_scaled := f
    F_measurable := ?_
    quotient_eq := ?_
    D_lower := ?_
    D_diff := ?_
    P_diff := ?_
    F_transition_bound := ?_
    },hr,hr',(min_le_left ..).trans (min_le_right ..),rfl,rfl,rfl,rfl⟩
  · intro L e
    unfold family
    split
    · rename_i h; exact measF h.2.1 (by linarith [h.2.2,Real.pi_pos]) _
    exact measurable_const
  · intro L e he _ t hu
    dsimp only
    unfold family f g
    split
    · rename_i h
      have hh := quotient h.1 (Real.sqrt_pos.mpr he) (by rw [Real.sq_sqrt he.le]; exact hsmall h.2.2)
        (scaled he hu).1
      rw [Real.sq_sqrt he.le,(scaled he hu).2] at hh
      exact hh
    simp
  · intro L e he _ t hu
    dsimp only
    unfold g
    split
    · rename_i h
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (hb he h.2.2 hu).1
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
    simpa only [ofReal_div,ofReal_one,ofReal_ofNat] using norm_D0_lower
      (by norm_num : (0:ℝ)<1/2) hc (t/(e*√e))
  · intro L e he _ t hu
    dsimp only
    unfold g
    split
    · rename_i h; rw [ofReal_div (1:ℝ) 2,ofReal_one,ofReal_ofNat]; exact (hb he h.2.2 hu).2
    rw [ofReal_div (1:ℝ) 2,ofReal_one,ofReal_ofNat,c₀,sub_self,norm_zero]; positivity
  · intro L e he hl t hu
    dsimp only
    change ‖f L e _ - lead L e‖ ≤ _
    unfold f
    split
    · rename_i h
      have hh := hn L (√e) _ h.1 (by positivity)
        (by rw [Real.sq_sqrt he.le]; exact (hsmall h.2.2).le) (scaled he hu).1 hl
      rw [Real.sq_sqrt he.le] at hh
      apply hh.trans; gcongr; exact le_add_of_nonneg_right (by positivity)
    rename_i h
    rw [zero_sub,norm_neg]
    by_cases hL : 1 ≤ L
    · have hlt : r < e := lt_of_not_ge fun h' => h ⟨hL,he,h'⟩
      apply (lead_bound L e).trans
      calc
        _ = 2*c₀/√r * √r * 1 := by field_simp
        _ ≤ _ := by gcongr <;> linarith [abs_nonneg (t/(e*√e))]
    have h0 : L = 0 := by omega
    rw [h0,show lead 0 e = 0 by simp [lead,oddInd],norm_zero]
    positivity
  intro L e he _ t h1 h2
  unfold family
  split
  · rename_i h
    exact ht _ _ _ h.1 he (h.2.2.trans ((min_le_right ..).trans (min_le_right ..))) h1 h2
  simpa
