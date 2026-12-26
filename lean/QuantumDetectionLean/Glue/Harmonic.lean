module
public import QuantumDetectionLean.Glue.Mass
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

def attenuation (a : ℝ) (n : ℕ) := Real.exp (-(((n:ℝ)+1)*a))
lemma atten_le {a : ℝ} (ha : 0 < a) (n : ℕ) : attenuation a n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma harm {P : Channels} (Z : P.Root) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N,
      (∑ n ∈ Finset.range N, attenuation (Z.alpha s) n / ((n:ℝ)+1)) ≤ C*|Real.log s| := by
  obtain ⟨A,hA,h⟩ := coarse Z
  have hl := P.lp
  let k := P.lam/2
  have hk : 0 < k := by unfold k; positivity
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), A*s < k :=
    nhdsWithin_le_nhds ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show A*id (0:ℝ)<k by simpa)))
  have ht' : ∀ᶠ s in 𝓝[>] (0:ℝ), k*s^3 < 1 :=
    nhdsWithin_le_nhds ((continuous_const.mul (continuous_id.pow 3)).continuousAt.eventually
      (gt_mem_nhds (show k*id (0:ℝ)^3 < 1 by simp)))
  refine ⟨|Real.log (k/2)|+3,by positivity,?_⟩
  filter_upwards [h,ht,ht',tiny] with s h hu hv hs N
  have h0 := hs.1
  have ha := h.2.1
  have hb : k*s^3 ≤ Z.alpha s := by
    have hh := mul_le_mul_of_nonneg_right hu.le (pow_nonneg h0.le 3)
    unfold k at hh ⊢
    nlinarith [(abs_le.mp h.2.2).1]
  have hw : Real.exp (-(Z.alpha s)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_pos (Real.exp_pos _)).trans_lt hw)
  have hx : k/2*s^3 ≤ 1-Real.exp (-(Z.alpha s)) := by
    rw [Real.exp_neg]
    have hm : (1+k*s^3)⁻¹ ≤ 1-k/2*s^3 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ k*s^3 by positivity) (sub_nonneg.mpr hv.le)]
    have hn : (Real.exp (Z.alpha s))⁻¹ ≤ (1+k*s^3)⁻¹ :=
      by gcongr; linarith [Real.add_one_le_exp (Z.alpha s)]
    linarith
  calc
    _ = ∑ n ∈ Finset.range N, Real.exp (-Z.alpha s)^(n+1)/((n:ℝ)+1) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [attenuation,← Real.exp_natCast_mul]; push_cast; ring_nf
    _ ≤ -Real.log (1-Real.exp (-(Z.alpha s))) :=
      (he.summable.sum_le_tsum _ (by intros; positivity)).trans_eq he.tsum_eq
    _ ≤ -Real.log (k/2*s^3) := neg_le_neg (Real.log_le_log (by positivity) hx)
    _ ≤ _ := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      push_cast
      nlinarith [neg_le_abs (Real.log (k/2)),neg_le_abs (Real.log s),
        mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg (Real.log (k/2)))]

lemma B_norm {P : Channels} (Z : P.Root) (s : ℝ) (n : ℕ) :
    ‖Z.Bn s (n+1)‖ = s^2*‖Z.r s‖*attenuation (Z.alpha s) n := by
  rw [Root.Bn,exp_power,norm_mul,norm_mul,norm_mul,norm_I,one_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

lemma residue_bound {P : Channels} (Z : P.Root) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ‖Z.r s‖ ≤ M := by
  obtain ⟨C,hC,h⟩ := coarse Z
  refine ⟨C+‖-2*P.o‖,by positivity,?_⟩
  filter_upwards [h,tiny] with s h hs
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.1.trans
    (mul_le_of_le_one_right hC hs.2.1)) le_rfl)

lemma mixed_mass {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N,
      |mass (leftSeq p L s) N - mass (regSeq hp hL s) N -
        mass (fun n => (pole p L hp hL).Bn s (n+1)) N| ≤ C*s^2*|Real.log s| := by
  let Z := pole p L hp hL
  obtain ⟨A,hA,h⟩ := errors hp hL
  obtain ⟨B,hB,hb⟩ := tail_bound
  obtain ⟨D,hD,hd⟩ := harm Z
  obtain ⟨M,hM,hm⟩ := residue_bound Z
  let R := ∑' n, ‖base p L n‖
  have hr : 0 ≤ R := tsum_nonneg fun _ => norm_nonneg _
  let K := 2*M*B+M^2
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*M*R+K*D+A,by positivity,?_⟩
  filter_upwards [h,hd,hm,Z.height,tiny] with s h hd hm hz hs N
  let a := regSeq hp hL s
  let e := err p L s a
  let b := fun n : ℕ => Z.Bn s (n+1)
  let v := attenuation (Z.alpha s)
  have he := h a (by simp [a])
  have he' : (∑ n ∈ Finset.range N, weight e n) ≤ A*s^2 := (part_le he.1 N).trans he.2
  have hs0 := hs.1
  have h1 : s^2 ≤ 1 := by nlinarith [hs.2.1]
  have hv (n : ℕ) : 0 ≤ v n := (Real.exp_pos _).le
  have hu (n : ℕ) : v n ≤ 1 := atten_le hz.2.1 _
  have aux (n : ℕ) :
      |‖leftSeq p L s n‖^2-‖a n‖^2-‖b n‖^2| ≤
      2*M*s^2*‖base p L n‖ + K*s^2*(v n/((n:ℝ)+1)) + weight e n := by
    let x := (n:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have hh : x*‖pulse L s n‖ ≤ B := by
      unfold pulse
      split
      · simpa using hB
      rw [wave_norm,← mul_assoc]
      have ht := hb (x*s^2) (by positivity)
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ x*s^2)).trans (by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith)
    have h2 : ‖b n‖ ≤ M*s^2*v n := by
      unfold b
      rw [B_norm,mul_comm (s^2)]
      exact mul_le_mul_of_nonneg_right (by gcongr) (hv _)
    have h3 := h2.trans (mul_le_of_le_one_right (by positivity) (hu n))
    have h4 : 2*‖pulse L s n‖*‖b n‖ ≤ 2*M*B*s^2*(v n/x) := by
      rw [← mul_div_assoc,le_div_iff₀ hx]
      nlinarith [mul_le_mul hh h2 (norm_nonneg _) hB]
    have h5 : 2*‖e n‖*‖b n‖ ≤ weight e n + M^2*s^2*(v n/x) := by
      refine (young hx _ _).trans (add_le_add le_rfl ?_)
      rw [one_div,inv_mul_eq_div,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hx.le
      have hh' : ‖b n‖ ≤ M := h3.trans (mul_le_of_le_one_right hM h1)
      nlinarith [mul_le_mul hh' h2 (norm_nonneg _) hM]
    rw [show leftSeq p L s n = a n+b n by simp [a,b,Z,leftSeq,regSeq]]
    refine (cross_sq (a n) (b n)).trans ?_
    have ht : ‖a n‖ ≤ ‖base p L n‖ + ‖pulse L s n‖ + ‖e n‖ := by
      have hw : a n = base p L n+pulse L s n+e n := by unfold e err; abel
      exact hw.symm ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    change _ ≤ _ + K*s^2*(v n/x) + _
    unfold K
    rw [add_mul (2*M*B),add_mul (2*M*B*s^2)]
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (b n)),
      mul_le_mul_of_nonneg_right h3 (norm_nonneg (base p L n))]
  rw [mass,mass,mass,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ((Finset.sum_le_sum (fun n _ => aux n)).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hr' : (∑ n ∈ Finset.range N, ‖base p L n‖) ≤ R :=
    (base_sum hp hL).sum_le_tsum _ (by intros; positivity)
  calc
    _ ≤ 2*M*s^2*R + K*s^2*(D*|Real.log s|) + A*s^2 := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr' (by positivity))
        (mul_le_mul_of_nonneg_left (hd N) (by positivity))) he'
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hs.2.2 (show 0 ≤ 2*M*s^2*R + A*s^2 by positivity)]
