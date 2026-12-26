module
public import QuantumDetectionLean.Glue.Mesh
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

lemma coarse {P : Channels} (Z : P.Root) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
    ‖Z.r s - -2*P.o‖ ≤ C*s ∧ 0 < Z.alpha s ∧ |Z.alpha s - P.lam*s^3| ≤ C*s^4 := by
  obtain ⟨A,hA⟩ := isBigO_iff.mp Z.residue_estimate
  obtain ⟨B,hB⟩ := isBigO_iff.mp Z.expansion
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ⟨max |A| |B|,by positivity,?_⟩
  filter_upwards [ht.eventually hA,ht.eventually hB,Z.height,small] with s ha hb hh hs
  rw [Complex.norm_real,Real.norm_of_nonneg hs.1.le] at ha
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hs.1.le] at hb
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hs.1.le),hh.2.1,?_⟩
  have hu := (abs_im_le_norm _).trans hb
  simp at hu
  rw [Root.alpha,show s^2*(Z.z s).im-P.lam*s^3 = s^2*((Z.z s).im-P.lam*s) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg s)]
  calc
    _ ≤ s^2*(max |A| |B| *s^2) := mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by ring

lemma exp_power (a : ℝ) (n : ℕ) :
    (Real.exp (-a) : ℂ)^(n+1) = ↑(Real.exp (-(((n:ℝ)+1)*a))) := by
  rw [← ofReal_pow,← Real.exp_natCast_mul]
  push_cast
  ring_nf

lemma approx_B {P : Channels} (Z : P.Root) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n : ℕ, ((n:ℝ)+1)*s^2 ≤ S →
    ‖Z.Bn s (n+1) - I*(s:ℂ)^2*(-2*P.o)‖ ≤ s^2*(C*s) := by
  obtain ⟨A,hA,h⟩ := coarse Z
  have hl := P.lp
  refine ⟨A+2*(P.lam+A)*S,by positivity,?_⟩
  filter_upwards [h,small] with s h hs n hn
  have hs0 := hs.1
  have hs1 : s ≤ 1 := by nlinarith [hs.2,Real.pi_lt_four]
  have ha : Z.alpha s ≤ (P.lam+A)*s^3 := by
    nlinarith [(abs_le.mp h.2.2).2,mul_nonneg (mul_nonneg hA (pow_nonneg hs0.le 3)) (sub_nonneg.mpr hs1)]
  let t := ((n:ℝ)+1)*Z.alpha s
  have ht : 0 ≤ t := mul_nonneg (by positivity) h.2.1.le
  have hu : t ≤ (P.lam+A)*S*s := by
    calc
      _ ≤ ((n:ℝ)+1)*((P.lam+A)*s^3) := by unfold t; gcongr
      _ = (P.lam+A)*(((n:ℝ)+1)*s^2)*s := by ring
      _ ≤ _ := by gcongr
  let v : ℂ := Real.exp (-t)
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hw : ‖v-1‖ ≤ (P.lam+A)*S*s := by
    apply le_trans _ hu
    unfold v
    rw [← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hn' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-t)],by linarith⟩
  have ho : ‖-2*P.o‖ ≤ 2 := by unfold o; split <;> norm_num
  rw [Root.Bn,exp_power,mul_assoc (I*(s:ℂ)^2),← mul_sub,norm_mul,norm_mul,norm_I,
    one_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hs0.le]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change ‖Z.r s*v - -2*P.o‖ ≤ _
  rw [show Z.r s*v - -2*P.o = (Z.r s - -2*P.o)*v + (-2*P.o)*(v-1) by ring]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ A*s*1 + 2*((P.lam+A)*S*s) := by gcongr; exact h.1
    _ = _ := by ring

lemma early_uniform (L : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s n, ‖earlyWave L s n‖ ≤ s^2*B := by
  obtain ⟨B,hB,h⟩ := tail_bound
  refine ⟨B+2,by positivity,fun s n => ?_⟩
  have hh : ‖pulse L s n‖ ≤ s^2*B := by
    unfold pulse
    split
    · rw [norm_zero]; positivity
    rw [wave_norm]
    have hu := h (((n:ℝ)+1)*s^2) (by positivity)
    exact mul_le_mul_of_nonneg_left (hu.trans (div_le_self hB (by simp; positivity))) (sq_nonneg _)
  have ho : ‖-2*(odd L:ℂ)‖ ≤ 2 := by unfold odd; split <;> norm_num
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul,norm_mul,norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_add]
  exact add_le_add hh (mul_le_mul_of_nonneg_left ho (sq_nonneg _))

lemma early (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N : ℕ, N*s^2 ≤ S →
      |momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N -
        odd L*earlyG (N*s^2)| ≤ C*s := by
  let Z := pole p L hp hL
  obtain ⟨B,hB,hb⟩ := early_uniform L
  obtain ⟨A,hA,ha⟩ := approx_B Z S hS
  obtain ⟨E,hE,he⟩ := errors hp hL
  obtain ⟨D,hD,hd⟩ := early_mesh L S
  obtain ⟨C,hC,hc⟩ := compare hp hL (B*(1+S)) ((S*B)^2) (2*(E+(S*A)^2)) (by positivity)
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [ha,he,small] with s h h' hs N hn
  have h0 := hs.1
  have h1 : s ≤ 1 := by nlinarith [hs.2,Real.pi_lt_four]
  have hN (n : ℕ) (hn' : n < N) : ((n:ℝ)+1)*s^2 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') (sq_nonneg _)) hn
  have hv : part (earlyWave L s) N ≤ (S*B)^2 := by
    refine le_trans (flat_bound fun n _ => hb s n) ?_
    rw [← mul_assoc]; gcongr
  have hu (n : ℕ) (hn' : n < N) :
      ‖earlyWave L s n‖ ≤ s^2*(B*(1+S)/(1+((n:ℝ)+1)*s^2)) := by
    refine le_trans (hb s n) (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [le_div_iff₀ (by positivity)]
    gcongr
    exact hN n hn'
  let d := fun n : ℕ => Z.Bn s (n+1)-I*(s:ℂ)^2*(-2*(odd L:ℂ))
  have ho : (odd L:ℂ) = (mkChannels p L hp hL).o := by
    by_cases h : Even L <;> simp [odd,o,mkChannels,h]
  have ht : part d N ≤ (S*A)^2*s^2 := by
    have hu' (n : ℕ) (hh : n < N) : ‖d n‖ ≤ s^2*(A*s) := by
      unfold d; rw [ho]; exact h n (hN n hh)
    refine le_trans (flat_bound hu') ?_
    rw [← mul_pow,← mul_assoc (N:ℝ),← mul_assoc]
    gcongr
  have hz : part (fun n => (↑(1:ℝ):ℂ)*leftSeq p L s n-↑(1:ℝ)*base p L n-earlyWave L s n) N ≤
      2*(E+(S*A)^2)*s^2 := by
    have hy := h' (regSeq hp hL s) (by simp)
    have hw := (part_le hy.1 N).trans hy.2
    have hfun : (fun n => (↑(1:ℝ):ℂ)*leftSeq p L s n-↑(1:ℝ)*base p L n-earlyWave L s n) =
        fun n => err p L s (regSeq hp hL s) n + d n := by
      funext n
      simp only [leftSeq,regSeq,err,earlyWave,d,Z,ofReal_one,one_mul]
      ring
    rw [hfun]
    exact (part_add _ _ N).trans (by linarith)
  have hh := hc s 1 N _ h0 h1 (by simp) hu hv hz
  rw [one_pow,one_mul] at hh
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  obtain ⟨hl',hr'⟩ := abs_le.mp (hd N s h0 hn)
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hD (show 0 ≤ s-s^2 by nlinarith)]
