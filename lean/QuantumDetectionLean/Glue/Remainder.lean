module
public import QuantumDetectionLean.Glue.Series
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory

lemma signal_diff {s t : ℝ} (hs : 0 < s) (hs' : s^2 ≤ 1) (ht : |t| ≤ π)
    (hne : |t| ≠ s^2) : DifferentiableAt ℝ (signal s) t := by
  obtain ⟨_,_,hd⟩ := Periodization.tail_C1
  refine DifferentiableAt.add ?_ (hd _ _ (by rwa [abs_of_nonneg (sq_nonneg _)]) ht).1
  have hh : |t/s^2| ≠ 1 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hs),ne_eq,div_eq_iff (by positivity),one_mul]
    exact hne
  refine DifferentiableAt.comp (f := fun t => t/s^2) (g := Bessel.g) t ?_ (by fun_prop)
  generalize t/s^2 = u at *
  apply DifferentiableAt.add_const
  rcases lt_or_gt_of_ne hh with h|h
  · have hn : 0 < 1-u^2 := by nlinarith [sq_abs u,abs_nonneg u]
    apply DifferentiableAt.congr_of_eventuallyEq
      (f := fun v : ℝ => (↑(v/(1+√(1-v^2))) : ℂ)) (by fun_prop (disch := positivity))
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with v hv
    exact ite_eq_left hv.le
  · have hn : u ≠ 0 := abs_pos.mp (by linarith)
    have hu : 0 < 1-(u^2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith [sq_abs u]))
    apply DifferentiableAt.congr_of_eventuallyEq
      (f := fun v : ℝ => (↑(1/v) : ℂ) - I * ↑√(1-(v^2)⁻¹)) (by fun_prop (disch := positivity))
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with v hv
    exact ite_eq_right hv.not_ge

lemma coeff_sub {F G : ℝ → ℂ} (hf : ContinuousOn F (Icc (-π) π)) (hg : ContinuousOn G (Icc (-π) π))
    (k : ℤ) : fourierCoeffNeg (fun t => F t - G t) k = fourierCoeffNeg F k - fourierCoeffNeg G k := by
  have hi {H : ℝ → ℂ} (h : ContinuousOn H (Icc (-π) π)) :
      IntervalIntegrable (fun t : ℝ => H t * exp (I*k*t)) volume (-π) π :=
    (h.mul (by fun_prop : ContinuousOn (fun t : ℝ => exp (I*k*t)) (Icc (-π) π))).intervalIntegrable_of_Icc neg_pi_lt_pi.le
  simp only [fourierCoeffNeg,sub_mul,intervalIntegral.integral_sub (hi hf) (hi hg),mul_sub]

lemma coeff_mul (F : ℝ → ℂ) (z : ℂ) (k : ℤ) :
    fourierCoeffNeg (fun t => z * F t) k = z * fourierCoeffNeg F k := by
  simp only [fourierCoeffNeg,mul_assoc,intervalIntegral.integral_const_mul]
  ring

lemma pole_modes {P : Channels} (Z : P.Root) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∀ t : ℝ, DifferentiableAt ℝ (fun x : ℝ => Z.B s x) t) ∧
    ∀ k : ℤ, fourierCoeffNeg (fun x : ℝ => Z.B s x) k =
      modes (fun n => if n = 0 then 0 else Z.Bn s n) k := by
  filter_upwards [Z.height,Z.fourier_B] with s h hf
  constructor
  · intro t
    have hu : exp (-I*(s:ℂ)^2*Z.z s + I*t) - 1 ≠ 0 := by
      rw [← h.2.2]
      apply sub_ne_zero.mpr
      intro he
      have hh := congrArg norm he
      simp [norm_exp] at hh
      linarith [h.2.1]
    unfold Root.B
    fun_prop (disch := assumption)
  let c := fun n : ℕ => if n = 0 then (0:ℂ) else Z.Bn s n
  have hh (t : ℝ) : HasSum (fun n : ℕ => c n * exp (-I*n*t)) (Z.B s t) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [c,← exp_natCast_mul,mul_assoc,mul_left_comm,mul_comm] using hf t (by simp)
  have hc : Summable (fun n => ‖c n‖) := by
    simpa using (hh 0).summable.norm
  exact coeff_of_series hc hh

def weight (c : ℕ → ℂ) (n : ℕ) := ((n:ℝ)+1)*‖c n‖^2

lemma remainder_bound {F : ℝ → ℂ} {s C : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (he : F (-π) = F π) (hc : ContinuousOn F (Icc (-π) π))
    (S : Finset ℝ) (hd : ∀ t ∈ Ioo (-π) π, t ∉ S → DifferentiableAt ℝ F t)
    (hi : IntervalIntegrable (fun t => ‖deriv F t‖) volume (-π) π)
    (hsup : ∀ t ∈ Icc (-π) π, ‖F t‖ ≤ C*s)
    (hv : (∫ t in (-π)..π, ‖deriv F t‖) ≤ C*s)
    (ho : ∀ k : ℤ, k < 0 → fourierCoeffNeg F k = 0)
    {c : ℕ → ℂ} (ha : ∀ n : ℕ, fourierCoeffNeg F (n+1) = c n) :
    Summable (weight c) ∧ energy c ≤ C^2/(2*π)*s^2 := by
  have hw := wrap_cont he hc
  have hh : IntervalIntegrable (deriv (wrap F)) volume (-π) π := by
    apply wrap_deriv_int
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_lt_pi.le] at hi ⊢
    exact hi.mono' (measurable_deriv _).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have hf := ftc_prefix_of_piecewise_deriv neg_pi_lt_pi.le S hw.continuousOn
    (fun t ht hn => (hd t ht hn).congr_of_eventuallyEq (wrap_germ F ht)) hh
  have ho' : ∀ k : ℤ, k < 0 → fourierCoeffNeg (wrap F) k = 0 :=
    fun k hk => (coeff_wrap F k).trans (ho k hk)
  have heq : c = fun n : ℕ => fourierCoeffNeg (wrap F) (n+1) :=
    funext fun n => ((coeff_wrap F _).trans (ha n)).symm
  rw [heq]
  refine ⟨(area_identity (wrap_periodic _) hw hh hf ho').summable,
    energy_le_sq_of_variation (E := fun _ => wrap F) hC hs (wrap_periodic _) hw hh hf ho' ?_ ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      have hh' := wrap_periodic F (-π)
      rw [show -π+2*π = π by ring] at hh'
      rw [← hh',wrap_eq (show π ∈ Ioc (-π) π from ⟨neg_pi_lt_pi,le_rfl⟩)]
      exact hsup _ ⟨neg_pi_lt_pi.le,le_rfl⟩
    rw [wrap_eq (show t ∈ Ioc (-π) π from ⟨h,ht.2⟩)]
    exact hsup t ht
  · refine le_trans (le_of_eq ?_) hv
    rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le,intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    apply integral_congr_ae
    have hu := ae_Ioo_of_uIoc neg_pi_lt_pi.le
    rw [uIoc_of_le neg_pi_lt_pi.le] at hu
    filter_upwards [hu] with t ht
    rw [(wrap_germ F ht).deriv_eq]

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
local notation "Ch" => mkChannels p L hp hL

def base (p L n : ℕ) := amp p L 0 (n+1)
def wave (s : ℝ) (n : ℕ) := I * ↑(s^2:ℝ) * (Bessel.h₁ (((n:ℝ)+1)*s^2):ℂ)
def pulse (L : ℕ) (s : ℝ) (n : ℕ) := if Even L then 0 else wave s n
def err (p L : ℕ) (s : ℝ) (a : ℕ → ℂ) (n : ℕ) := a n - base p L n - pulse L s n

include hp hL in
lemma regular_est {s C : ℝ} (hs : 0 < s) (hs' : s^2 < π/8) (hC : 0 ≤ C)
    (F : ℝ → ℂ) (he : F (-π) = F π) (hc : ContinuousOn F (Icc (-π) π))
    (hd : ∀ t : ℝ, |t| ≤ π → |t| ≠ s^2 → DifferentiableAt ℝ F t)
    (ho : ∀ k : ℤ, k < 0 → fourierCoeffNeg F k = 0)
    (a : ℕ → ℂ) (ha : ∀ n : ℕ, fourierCoeffNeg F (n+1) = a n)
    (E : ℝ → ℂ) (heq : E = fun t => F t - boundary p L 0 t - (Ch).o * signal s t)
    (hi : IntervalIntegrable (fun t => ‖deriv E t‖) volume (-π) π)
    (hsup : ∀ t ∈ Icc (-π) π, ‖E t‖ ≤ C*s)
    (hv : (∫ t in (-π)..π, ‖deriv E t‖) ≤ C*s) :
    Summable (weight (err p L s a)) ∧ energy (err p L s a) ≤ C^2/(2*π)*s^2 := by
  subst E
  have hh : s^2 < π := by linarith [Real.pi_pos]
  have hc' := (critical_reg hp hL).1
  have hq : ContinuousOn (signal s) (Icc (-π) π) :=
    (((Bessel.P _).continuous.comp (continuous_id.div_const (2*π))).continuousOn
      (s := Icc (-π) π)).congr (fun _ ht => signal_eq_Q hs hh (abs_le.mpr ht))
  have hs0 : signal s (-π) = signal s π := by
    rw [signal_eq_Q hs hh (by simp),signal_eq_Q hs hh (by simp)]
    simpa [show -π + 2*π = π by ring] using (Bessel.Q_periodic (sq_pos_of_pos hs) (-π)).symm
  have h0 : 0 < thresholdA p+0 := by simpa using thresholdA_pos hp
  have hc1 : ContinuousOn (fun t => F t - boundary p L 0 t) (Icc (-π) π) := hc.sub hc'
  have hc2 : ContinuousOn (fun t => (Ch).o * signal s t) (Icc (-π) π) := continuousOn_const.mul hq
  have hcoef (k : ℤ) := coeff_sub hc1 hc2 k
  simp only [coeff_sub hc hc',boundary_coeff p hL h0,coeff_mul] at hcoef
  refine remainder_bound (F := fun t => F t - boundary p L 0 t - (Ch).o * signal s t) hC hs.le ?_ (hc1.sub (continuousOn_const.mul hq))
    {0,s^2,-(s^2)} ?_ hi hsup hv ?_ ?_
  · rw [he,ends p hL h0 (by simpa using Real.pi_pos),hs0]
  · intro t ht hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have hu := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    have hn' : |t| ≠ s^2 := by
      rw [← abs_of_nonneg (sq_nonneg s),ne_eq,abs_eq_abs]
      exact not_or.mpr hn.2
    exact ((hd t hu hn').sub ((critical_smooth hp hL (abs_pos.mpr hn.1) hu).differentiableAt
      (by decide))).sub ((signal_diff hs (by linarith [Real.pi_lt_four]) hu hn').const_mul _)
  · intro k hk
    rw [hcoef,ho k hk,signal_coeff hs hh,Bessel.coeff_neg (sq_pos_of_pos hs) hk]
    simp [modes,hk.not_ge]
  · intro n
    rw [hcoef,ha,coefficient16 hs hh (by omega)]
    by_cases h : Even L <;> simp [show (0:ℤ) ≤ n+1 by omega,modes,err,base,pulse,wave,o,mkChannels,h]

def rightSeq (p L : ℕ) (s : ℝ) (n : ℕ) := amp p L (s^2) (n+1)
def regSeq (s : ℝ) (n : ℕ) := amp p L (-(s^2)) (n+1) - (pole p L hp hL).Bn s (n+1)

theorem errors :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ a ∈ ({rightSeq p L s,regSeq hp hL s} : Set (ℕ → ℂ)),
      Summable (weight (err p L s a)) ∧ energy (err p L s a) ≤ C*s^2 := by
  let Z := pole p L hp hL
  obtain ⟨C,hC,h⟩ := physical_variation p L hp hL
  refine ⟨C^2/(2*π),by positivity,?_⟩
  have ht : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => x^2) by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hu : Tendsto (fun s : ℝ => -(s^2)) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  filter_upwards [h,small,pole_modes Z,ht.eventually (boundary_diff hp hL),
    hu.eventually (boundary_diff hp hL),boundary_cont hp hL (by simp : |(1:ℝ)|=1),
    boundary_cont hp hL (by norm_num : |(-1:ℝ)|=1)] with s h hs hz hd hd' hc hc'
  simp only [one_mul,neg_one_mul,abs_neg,abs_of_nonneg (sq_nonneg s)] at hc hc' hd hd'
  obtain ⟨hr,hl,hir,hil,hvr,hvl⟩ := h
  have ha : 0 < thresholdA p+s^2 := by linarith [thresholdA_pos hp,sq_nonneg s]
  have ha' : 0 < thresholdA p+ -(s^2) := by linarith [pi_le hp,hs.2,Real.pi_pos]
  have hb : ContinuousOn (fun t : ℝ => Z.B s t) (Icc (-π) π) :=
    fun t _ => (hz.1 t).continuousAt.continuousWithinAt
  rintro a (rfl|hae)
  · refine regular_est hp hL hs.1 hs.2 hC _ (ends p hL ha (by rw [abs_of_nonneg (sq_nonneg _)]; linarith [hs.2,Real.pi_pos]))
      hc hd ?_ _ ?_ _ rfl hir hr hvr
    · intro k hk
      simp [boundary_coeff p hL ha,modes,hk.not_ge]
    · intro n
      simp [boundary_coeff p hL ha,show (0:ℤ) ≤ n+1 by omega,modes,rightSeq]
  · rw [Set.mem_singleton_iff.mp hae]
    refine regular_est hp hL hs.1 hs.2 hC (fun t => boundary p L (-(s^2)) t - Z.B s t)
      ?_ (hc'.sub hb) (fun t ht hn => (hd' t ht hn).sub (hz.1 t)) ?_ _ ?_ _ rfl hil hl hvl
    · have he : Z.B s (↑(-π:ℝ)) = Z.B s π := by
        simpa [show (-π:ℂ)+2*π = π by ring] using (Z.periodic s (-π)).symm
      rw [he,ends p hL ha' (by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; linarith [hs.2,Real.pi_pos])]
    · intro k hk
      rw [coeff_sub hc' hb,boundary_coeff p hL ha',hz.2]
      simp [modes,hk.not_ge]
    · intro n
      rw [coeff_sub hc' hb,boundary_coeff p hL ha',hz.2]
      simp [show (0:ℤ) ≤ n+1 by omega,modes,regSeq,Z]
