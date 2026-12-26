module
public import QuantumDetectionLean.Glue.ChannelDerivative
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL


lemma XZ_deriv {t : ℝ} (ht : 0 < |t|) : HasDerivAt X 1 t ∧ HasDerivAt Z 1 t := by
  rcases (abs_pos.mp ht).lt_or_gt with h|h
  · have he : ∀ᶠ u in 𝓝 t, u ≤ 0 := ge_mem_nhds h
    exact ⟨((hasDerivAt_id' t).const_add π).congr_of_eventuallyEq
      (he.mono fun _ hu => ite_eq_left hu),
      ((hasDerivAt_id' t).const_add (-π)).congr_of_eventuallyEq (he.mono fun _ hu => ite_eq_left hu)⟩
  have he : ∀ᶠ u in 𝓝 t, 0 < u := lt_mem_nhds h
  exact ⟨((hasDerivAt_id' t).const_add (-π)).congr_of_eventuallyEq
    (he.mono fun _ hu => ite_eq_right hu.not_ge),
    ((hasDerivAt_id' t).const_add π).congr_of_eventuallyEq (he.mono fun _ hu => ite_eq_right hu.not_ge)⟩

lemma tri_bound {A d s : ℝ} {a b c w : ℂ} (ha : ‖a‖ ≤ A)
    (hb : ‖b‖ ≤ d*s) (hc : ‖c‖ ≤ d*s) (hw : 1/2 ≤ ‖w‖) (hd : d ≤ ‖w‖) (hs : 0 ≤ s) :
    ‖a+b+c‖ ≤ (2*A+2)*(1+s)*‖w‖ := by
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) hc).trans
  have hA := (norm_nonneg _).trans ha
  nlinarith only [ha,hb,mul_le_mul_of_nonneg_right hd hs,mul_le_mul_of_nonneg_left hw hA,
    norm_nonneg w,show 0 ≤ A*s*‖w‖ by positivity]

lemma div_bound {a b p q : ℂ} {E B : ℝ} (hb : 0 < ‖b‖) (ha : ‖a/b‖ ≤ E)
    (hp : ‖p‖ ≤ B*‖b‖) (hq : ‖q‖ ≤ B*‖b‖) :
    ‖(p*b-a*q)/b^2‖ ≤ (1+E)*B := by
  have hn := norm_pos_iff.mp hb
  rw [show (p*b-a*q)/b^2 = p/b - a/b*(q/b) by field_simp]
  apply (norm_sub_le ..).trans
  rw [norm_mul,add_mul,one_mul]
  have hx : ‖q/b‖ ≤ B := by rw [norm_div]; exact (div_le_iff₀ hb).mpr hq
  exact add_le_add (by rw [norm_div]; exact (div_le_iff₀ hb).mpr hp)
    (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem derivative :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (L : ℕ) (e t : ℝ), 1 ≤ L → 0 < e → e ≤ r →
    |t| ≤ π → e < |t| → DifferentiableAt ℝ (F L e) t ∧
    (2*e ≤ |t| → ‖deriv (F L e) t‖ ≤ C*(|t|⁻¹ + (L:ℝ)/√|t|)) := by
  obtain ⟨r,A,hr,hA,h⟩ := RD_control
  let B := A+size/(π/8)
  have hs := size_nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨min r (π/4),(1+(2*size+2))*(2*B+2)*(3*π),by positivity,by positivity,
    fun L e t hL he he' ht ho => ?_⟩
  obtain ⟨he1,he2⟩ := le_min_iff.mp he'
  let a := π-e
  let d := (dBand a (X t))⁻¹
  have hd : 0 ≤ d := by unfold d dBand; positivity
  have ha : 0 < a := by unfold a; linarith [Real.pi_pos]
  have hx : |X t| < a := by rw [abs_x ht]; unfold a; linarith
  have hz : a < |Z t| := by rw [abs_z]; unfold a; linarith
  obtain ⟨hx',hz'⟩ := XZ_deriv (he.trans ho)
  obtain ⟨hz0,hd0⟩ := dominant he he2 ht ho
  obtain ⟨hxD,hxN,hxD',hxN'⟩ := channel_derivatives ha hx.ne (by linarith [Real.pi_pos,
    show a = π-e from rfl]) (interior ha hx L).2.le L
  obtain ⟨hzD,hzN,hzD',hzN'⟩ := channel_derivatives ha hz.ne' (by rw [abs_z]; linarith) hz0 L
  obtain ⟨_,hD,hD'⟩ := h e (by rwa [abs_of_pos he]) t ht
  obtain ⟨_,hN,hN'⟩ := RN_control (a := a) hL (by unfold a; simpa [abs_of_pos he])
    (by unfold a; linarith) ht
  have hh : ∀ᶠ u in 𝓝 t, |u| ≤ 5*π/4 ∧ e < |u| :=
    (continuous_abs.continuousAt.eventually (Ioc_mem_nhds ho (by linarith [Real.pi_pos] : |t| < 5*π/4))).mono fun _ h => h.symm
  have hdn := (hD.hasDerivAt.add (hxD.hasDerivAt.scomp t hx')).add (hzD.hasDerivAt.scomp t hz')
  have hnn := (hN.hasDerivAt.add (hxN.hasDerivAt.scomp t hx')).add (hzN.hasDerivAt.scomp t hz')
  simp only [one_smul] at hdn hnn
  have hd1 := hdn.congr_of_eventuallyEq
    (show (fun u => D_a a (π+u)) =ᶠ[𝓝 t] _ from
      hh.mono fun u hu => (decomp he he2 hu.1 hL).1)
  have hn1 := hnn.congr_of_eventuallyEq
    (show (fun u => N_L a L (π+u)) =ᶠ[𝓝 t] _ from
      hh.mono fun u hu => (decomp he he2 hu.1 hL).2)
  have hw := half ha ht
  have hw' : 0 < ‖D_a a (π+t)‖ := by linarith
  have hf := (hn1.div hd1 (norm_pos_iff.mp hw')).congr_of_eventuallyEq
    (show F L e =ᶠ[𝓝 t] _ from hh.mono fun u hu => F_eq he hu.2.ne' L)
  refine ⟨hf.differentiableAt,fun hu => ?_⟩
  have hsc : 0 ≤ scale L d := by unfold scale; positivity
  have hD1 := hD'.trans (show A ≤ B by unfold B; exact le_add_of_nonneg_right (by positivity))
  have hN1 : ‖deriv (RN a L) t‖ ≤ B := by
    apply hN'.trans
    unfold B
    apply le_add_of_nonneg_of_le hA
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hs
      (pow_le_one₀ (by norm_num) (by norm_num))) (by positivity)
  have hf0 := outer_bound he he2 ht ho.le hL
  rw [F_eq he ho.ne'] at hf0
  rw [hf.deriv]
  apply (div_bound hw' hf0 (tri_bound hN1 hxN' hzN' hw hd0 hsc)
    (tri_bound hD1 hxD' hzD' hw hd0 hsc)).trans
  rw [← mul_assoc, mul_assoc _ (3*π)]
  exact mul_le_mul_of_nonneg_left (scale_bound he he2 ht hu L) (by positivity)
