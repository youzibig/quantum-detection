module
public import QuantumDetectionLean.Glue.Harmonic
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory
def rise (x : ℝ) := 1-Real.exp (-(2*x))
lemma mass_mesh :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℝ), 0 < a →
    |(∑ k ∈ Finset.range N, 2*a*(attenuation a k)^2) - rise (N*a)| ≤ C*a := by
  let f := fun t => Real.exp (-t)
  have hc : Continuous (-f) := by unfold f; fun_prop
  have hd (x : ℝ) : HasDerivAt f ((-f) x) x := by
    simpa [f] using (hasDerivAt_id' x).neg.exp
  have hi : IntegrableOn (-f) (Ioi 0) := by
    have hu := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0)
      (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    simpa [f] using hu.neg
  obtain ⟨C,hC,h⟩ := mesh hc hd (Ioi 0) hi
  refine ⟨C*2,by positivity,fun N a ha => ?_⟩
  have hh (t : ℝ) : HasDerivAt (fun x => 1-f x) (f t) t := by
    simpa using (hd t).const_sub 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := N*(2*a))
    (fun t _ => hh t) ((show Continuous f by unfold f; fun_prop).intervalIntegrable _ _)
  rw [show f 0 = 1 by simp [f],sub_self,sub_zero] at he
  have hu := h N (2*a) (by positivity) fun _ hx => hx.1
  rw [he,show 1-f (N*(2*a)) = rise (N*a) by unfold f rise; rw [mul_left_comm]] at hu
  have heq (k : ℕ) : attenuation a k ^ 2 = f (((k:ℝ)+1)*(2*a)) := by
    unfold attenuation f
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  simp only [heq,mul_assoc C]
  exact hu

lemma rise_gap {a b k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (ha : k ≤ a) (hb : k ≤ b) (he : |a-b| ≤ d*k) (N : ℕ) :
    |rise (N*a)-rise (N*b)| ≤ 2*d := by
  by_cases hn : N = 0
  · simp [hn]; positivity
  have hm : 0 < (N:ℝ) := by positivity
  have hh := exp_gap_rate (mul_pos hm hk) (by positivity : 0 ≤ 2*d)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hm.le) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hm.le) (by norm_num : (0:ℝ) ≤ 2))
    (by rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos hm,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [mul_le_mul_of_nonneg_left he hm.le])
  rw [rise,rise,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hh.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith)))

lemma pole_mass_aux {P : Channels} (Z : P.Root) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < Z.alpha s → ∀ N,
      |mass (fun n => Z.Bn s (n+1)) N -
        s^4*‖Z.r s‖^2 * rise (N*Z.alpha s)/(2*Z.alpha s)| ≤ C*s^4*‖Z.r s‖^2 := by
  obtain ⟨C,hC,h⟩ := mass_mesh
  refine ⟨C/2,by positivity,fun s hs N => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*Z.alpha s by positivity)
  conv_lhs => rw [← abs_of_pos (show 0 < 2*Z.alpha s by positivity)]
  rw [← abs_mul,abs_of_pos (show 0 < 2*Z.alpha s by positivity),mul_sub,mul_div_cancel₀ _ (by positivity)]
  have he : 2*Z.alpha s*mass (fun n => Z.Bn s (n+1)) N =
      s^4*‖Z.r s‖^2*∑ n ∈ Finset.range N, 2*Z.alpha s*attenuation (Z.alpha s) n ^ 2 := by
    rw [mass,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [B_norm]; ring
  rw [he,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^4*‖Z.r s‖^2)]
  exact (mul_le_mul_of_nonneg_left (h N _ hs) (by positivity)).trans (le_of_eq (by ring))

lemma rise_le {x : ℝ} (hx : 0 ≤ x) : |rise x| ≤ 1 := by
  unfold rise
  have hh := Real.exp_le_one_iff.mpr (by linarith : -(2*x) ≤ 0)
  exact abs_le.mpr ⟨by linarith,by linarith [Real.exp_pos (-(2*x))]⟩

lemma pole_mass {P : Channels} (Z : P.Root) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N,
      |mass (fun n => Z.Bn s (n+1)) N -
        ‖Z.r 0‖^2/(2*P.lam)*s*rise (P.lam*(N*s^3))| ≤ C*s^2 := by
  obtain ⟨A,hA,h⟩ := coarse Z
  obtain ⟨B,hB,hb⟩ := residue_bound Z
  obtain ⟨D,hD,hd⟩ := pole_mass_aux Z
  have hl := P.lp
  let k := P.lam/2
  have hk : 0 < k := by unfold k; positivity
  let r := ‖Z.r 0‖
  let R := r^2/(2*P.lam)
  have hr : 0 ≤ r := norm_nonneg _
  have hR : 0 ≤ R := by unfold R; positivity
  let C := (A*(B+r)+2*R*A)/(2*k)
  have hc : 0 ≤ C := by unfold C; positivity
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), A*s < k :=
    nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show A*id (0:ℝ)<k by simpa)))
  refine ⟨D*B^2+C+R*2*(A/k),by positivity,?_⟩
  filter_upwards [h,hb,tiny,ht] with s h hb hs ht N
  have hs0 := hs.1
  have ha := h.2.1
  have hk' : k*s^3 ≤ Z.alpha s := by
    have hh := mul_le_mul_of_nonneg_right ht.le (pow_nonneg hs0.le 3)
    unfold k at hh ⊢
    nlinarith [(abs_le.mp h.2.2).1]
  have hw : |‖Z.r s‖^2-r^2| ≤ A*s*(B+r) := by
    have hv : |‖Z.r s‖-r| ≤ A*s := (abs_norm_sub_norm_le _ (Z.r 0)).trans
      (by rw [Z.rzero]; exact h.1)
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖Z.r s‖+r),mul_comm]
    gcongr
  have hp : |s^4*‖Z.r s‖^2/(2*Z.alpha s)-R*s| ≤ C*s^2 := by
    rw [div_sub' (by positivity : 2*Z.alpha s ≠ 0),abs_div,abs_of_pos (show 0 < 2*Z.alpha s by positivity),
      div_le_iff₀ (by positivity)]
    calc
      _ = |s^4*(‖Z.r s‖^2-r^2)-2*R*s*(Z.alpha s-P.lam*s^3)| := by
        congr 1; unfold R; field_simp; ring
      _ ≤ |s^4*(‖Z.r s‖^2-r^2)|+|2*R*s*(Z.alpha s-P.lam*s^3)| := abs_sub _ _
      _ ≤ s^4*(A*s*(B+r))+2*R*s*(A*s^4) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^4),
          abs_of_nonneg (by positivity : 0 ≤ 2*R*s)]
        gcongr; exact h.2.2
      _ = C*s^2*(2*(k*s^3)) := by unfold C; field_simp
      _ ≤ _ := by gcongr

  have he := rise_gap (show 0 < k*s^3 by positivity) (show 0 ≤ A/k*s by positivity) hk'
    (show k*s^3 ≤ P.lam*s^3 by gcongr; unfold k; linarith)
    (h.2.2.trans (le_of_eq (by field_simp))) N
  rw [mul_left_comm (N:ℝ) P.lam] at he
  have hd' := hd s ha N
  rw [mul_div_right_comm] at hd'
  have hu := mul_le_mul hp (rise_le (show 0 ≤ (N:ℝ)*Z.alpha s by positivity))
    (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one,sub_mul] at hu
  have hu' := mul_le_mul_of_nonneg_left he (show 0 ≤ R*s by positivity)
  rw [← abs_of_nonneg (show 0 ≤ R*s by positivity),← abs_mul,mul_sub] at hu'
  rw [abs_of_nonneg (show 0 ≤ R*s by positivity)] at hu'
  have h4 : s^4 ≤ s^2 := pow_le_pow_of_le_one hs0.le hs.2.1 (by decide)
  have hy : D*s^4*‖Z.r s‖^2 ≤ D*s^2*B^2 := by gcongr
  change |mass _ N - R*s*rise _| ≤ _
  obtain ⟨hl1,hr1⟩ := abs_le.mp (hd'.trans hy)
  obtain ⟨hl2,hr2⟩ := abs_le.mp hu
  obtain ⟨hl3,hr3⟩ := abs_le.mp hu'
  apply abs_le.mpr
  constructor <;> linarith
