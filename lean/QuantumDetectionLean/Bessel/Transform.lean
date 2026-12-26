module
public import Mathlib.Analysis.Complex.SqrtDeriv
public import QuantumDetectionLean.Bessel.Tail
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

open Complex (I)

def wave (z : ℂ) (t : ℝ) := Complex.exp (-z * t)
def lap (f : ℝ → ℝ) (z : ℂ) := ∫ t in Ioi (0:ℝ), wave z t * f t

lemma norm_wave (z : ℂ) (t : ℝ) : ‖wave z t‖ = exp (-z.re*t) := by
  simp [wave, Complex.norm_exp]

lemma intWave {f : ℝ → ℝ} (hf : Continuous f) (ht : Tendsto f atTop (𝓝 0))
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t => wave z t * f t) (Ioi 0) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one |>.and
    (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := b)).bddAbove_image hf.abs.continuousOn
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mul_const (max C 1)).mono'
    (by unfold wave; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  rw [norm_mul, norm_wave, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total t b with h|h
  · exact (hC (mem_image_of_mem _ ⟨le_of_lt ht',h⟩)).trans (le_max_left _ _)
  · exact (abs_le.mpr ⟨(hb t h).2.le, (hb t h).1.le⟩).trans (le_max_right _ _)

lemma zero_K : Tendsto K atTop (𝓝 0) :=
  decay_K.trans_tendsto (by simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2))

lemma zero_h₁ : Tendsto h₁ atTop (𝓝 0) :=
  decay_h₁.trans_tendsto (by simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2))

lemma lap_parts {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (ht : Tendsto f atTop (𝓝 0)) {z : ℂ} (hz : 0 < z.re)
    (hg : IntegrableOn (fun t => wave z t * g t) (Ioi 0)) :
    lap g z = z * lap f z - f 0 := by
  have cf := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi := (intWave cf ht hz).const_mul z
  have h (t : ℝ) (_ : t ∈ Ici (0:ℝ)) :
      HasDerivAt (fun x => wave z x * f x)
        (wave z t * g t - z * (wave z t * f t)) t := by
    unfold wave
    convert (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)).cexp.mul
      (hd t).ofReal_comp) using 1
    · rfl
    · simp [Complex.ofRealCLM_apply]
      ring
  have hw : Tendsto (wave z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_wave]
    exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hz))
  have hl := hw.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' h (hg.sub hi) hl
  rw [integral_sub hg hi, integral_const_mul] at he
  change lap g z - z * lap f z = _ at he
  simp [wave] at he
  linear_combination he

theorem lap_J₁_aux {z : ℂ} (hz : 0 < z.re) : lap J₁ z = 1 - z * lap J₀ z := by
  have h := lap_parts (g := fun x => -J₁ x) dJ₀ zero_J₀ hz
    (by simpa using (intWave cJ₁ zero_J₁ hz).neg)
  simp [lap] at h ⊢
  rw [integral_neg] at h
  linear_combination -h

theorem lap_K_aux {z : ℂ} (hz : 0 < z.re) : lap K z + z = (1 + z^2) * lap J₀ z := by
  have h := lap_parts (g := fun x => J₀ x - K x) dJ₁_aux zero_J₁ hz
    (by simpa only [Complex.ofReal_sub, mul_sub, Pi.sub_def] using (intWave cJ₀ zero_J₀ hz).sub (intWave cK zero_K hz))
  unfold lap at h
  simp only [Complex.ofReal_sub, mul_sub, integral_sub (intWave cJ₀ zero_J₀ hz) (intWave cK zero_K hz),
    J₁_zero, Complex.ofReal_zero, sub_zero] at h
  change lap J₀ z - lap K z = z * lap J₁ z at h
  rw [lap_J₁_aux hz] at h
  linear_combination -h

theorem dLap_K {z : ℂ} (hz : 0 < z.re) : HasDerivAt (lap K) (-lap J₁ z) z := by
  let F (w : ℂ) (t : ℝ) := wave w t * K t
  let D (w : ℂ) (t : ℝ) := -(wave w t * J₁ t)
  have hi := (intWave cJ₁ zero_J₁ (z := z/2) (by simp; positivity)).norm
  unfold lap
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (s := {w : ℂ | z.re/2 < w.re}) (Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (by linarith : z.re/2 < z.re)))
    (Eventually.of_forall fun w => by unfold F wave; fun_prop) (intWave cK zero_K hz)
    (by unfold D wave; fun_prop) ?_ hi ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    simp only [D, norm_neg, norm_mul, norm_wave, Complex.div_ofNat_re]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hw)) (le_of_lt ht))
  · filter_upwards with t w _
    unfold F D wave
    convert (((hasDerivAt_id' w).neg.mul_const (t:ℂ)).cexp.mul_const (K t : ℂ)) using 1
    simp only [J₁_eq, Complex.ofReal_mul, Pi.neg_apply]
    ring

lemma wave_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    ‖wave z t * v‖ ≤ ‖v‖ := by
  rw [norm_mul, norm_wave, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hz) ht))

lemma lap_cont {f : ℝ → ℝ} (hf : Continuous f) (hi : IntegrableOn f (Ioi 0)) (z : ℂ) :
    ContinuousWithinAt (lap f) {w : ℂ | 0 ≤ w.re} z := by
  apply continuousWithinAt_of_dominated (F := fun w t => wave w t * f t)
    (Eventually.of_forall fun w => by unfold wave; fun_prop) _ hi.norm
  · exact Eventually.of_forall fun t => by unfold wave; fun_prop
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using wave_le hw (le_of_lt ht) _

lemma lap_real (f : ℝ → ℝ) (s : ℝ) :
    lap f s = ↑(∫ t in Ioi (0:ℝ), exp (-s*t) * f t) := by
  simpa [lap, wave, Complex.ofReal_exp] using
    (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi 0)) (f := fun t => exp (-s*t) * f t))

#print axioms lap_K_aux
#print axioms dLap_K

