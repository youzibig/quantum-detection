module
public import QuantumDetectionLean.Glue.Long
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
local notation "Ch" => mkChannels p L hp hL
include hp hL in
lemma outer_side {τ : ℝ} (ht : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ e r : ℝ, |e| = s^2 → 2*s^2 ≤ r → r ≤ π →
    ‖boundary p L e (τ*r)-boundary p L 0 (τ*r)‖ * r ≤ C*s^2 := by
  obtain ⟨b,hb,h⟩ := tube isCompact_Icc ((Ch).J_smooth τ)
  have hc : ContDiffOn ℝ 2 ((Ch).J τ) (Icc (-b) b ×ˢ Icc (-(1/2)) (1/2)) :=
    fun x hx => (h x hx).contDiffWithinAt
  obtain ⟨A,hA⟩ := hc.exists_lipschitzOnWith (by decide)
    ((convex_Icc ..).prod (convex_Icc ..)) (isCompact_Icc.prod isCompact_Icc)
  let t := min (π/8) (b^2)
  have ht0 : 0 < t := by unfold t; positivity
  obtain ⟨d,B,hd,hB⟩ := (mkSeparated p L hp hL).away ht0 ht
  refine ⟨max (A:ℝ) (B*π),by positivity,?_⟩
  filter_upwards [small,nhdsWithin_le_nhds ((continuousAt_id.pow 2).eventually
    (gt_mem_nhds (show id (0:ℝ)^2 < d by simpa)))] with s hs hu e r he hr hr'
  have hs0 := hs.1
  have hr0 : 0 < r := by nlinarith
  rcases le_total r t with hrt|hrt
  · have hsmall : (√r)^2 < π/4 := by
      rw [Real.sq_sqrt hr0.le]
      linarith [hrt.trans (min_le_left (π/8) (b^2)),Real.pi_pos]
    have hz : |e/r| ≤ 1/2 := by rw [abs_div,abs_of_pos hr0,he,div_le_div_iff₀ hr0 (by norm_num)]; linarith
    have hu' : √r ∈ Icc (-b) b := ⟨by linarith [Real.sqrt_nonneg r],
      (Real.sqrt_le_iff.mpr ⟨hb.le,hrt.trans (min_le_right ..)⟩)⟩
    have h1 := middle_value hp hL (Real.sqrt_pos.mpr hr0) hsmall hz ht
    have h2 := critical hp hL ht hr0.le (by rwa [Real.sq_sqrt hr0.le] at hsmall)
    rw [Real.sq_sqrt hr0.le,mul_div_cancel₀ _ hr0.ne'] at h1
    rw [h1,h2]
    have hy := hA.dist_le_mul _ (show (√r,e/r) ∈ Icc (-b) b ×ˢ Icc (-(1/2)) (1/2) from ⟨hu',abs_le.mp hz⟩)
      _ (show (√r,(0:ℝ)) ∈ Icc (-b) b ×ˢ Icc (-(1/2)) (1/2) from ⟨hu',by constructor <;> norm_num⟩)
    rw [dist_eq_norm,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg _),
      abs_div,abs_of_pos hr0,he] at hy
    refine le_trans (mul_le_mul_of_nonneg_right hy hr0.le) ?_
    rw [mul_assoc,div_mul_cancel₀ _ hr0.ne']
    gcongr; exact le_max_left _ _
  · have hm := (hB e (he.trans_le (show s^2 ≤ d from hu.le)) r ⟨hrt,hr'⟩).2.1
    have hu' : |τ*r| = r := by rw [abs_mul,ht,one_mul,abs_of_pos hr0]
    rw [off (by rw [hu',he]; nlinarith : |τ*r| ≠ |e|),off (by rw [hu',abs_zero]; linarith : |τ*r| ≠ |(0:ℝ)|)]
    rw [he] at hm
    simp only [diff,Separated.quotientAt,mkSeparated] at hm
    exact (mul_le_mul hm hr' hr0.le (by positivity)).trans (by rw [mul_right_comm]; gcongr; exact le_max_right _ _)

def contrast (s : ℝ) (left : Bool) (t : ℝ) :=
  if left then boundary p L (-(s^2)) t - (pole p L hp hL).B s t - boundary p L 0 t
  else boundary p L (s^2) t - boundary p L 0 t

lemma inner_sup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j t, |t| ≤ 2*s^2 → ‖contrast hp hL s j t‖ ≤ C := by
  obtain ⟨A,hA,h⟩ := physical_variation p L hp hL
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Bessel.cg.continuousOn (s := Icc (-2) 2))
  obtain ⟨D,hD,hd⟩ := Periodization.tail_C1
  refine ⟨A + ‖(Ch).o‖*(|B|+D),by positivity,?_⟩
  filter_upwards [h,small] with s h hs j t ht
  have hs0 := hs.1
  have h1 : s^2 ≤ 1 := by linarith [hs.2,Real.pi_lt_four]
  have hπ : |t| ≤ π := by linarith [hs.2,Real.pi_pos]
  have hx : ‖contrast hp hL s j t - (Ch).o*signal s t‖ ≤ A*s := by
    cases j
    · exact h.1 t (abs_le.mp hπ)
    · exact h.2.1 t (abs_le.mp hπ)
  have hy : ‖signal s t‖ ≤ |B|+D := by
    have hu := (hd (s^2) t (by rwa [abs_of_nonneg (sq_nonneg _)]) hπ).2.1
    rw [abs_of_nonneg (sq_nonneg _)] at hu
    refine le_trans (norm_add_le _ _) (add_le_add ((hB _ ?_).trans (le_abs_self B)) (by nlinarith))
    exact abs_le.mp (by rw [abs_div,abs_of_pos (sq_pos_of_pos hs0),div_le_iff₀ (by positivity)]; exact ht)
  refine le_trans (norm_le_norm_sub_add _ ((Ch).o*signal s t)) (add_le_add (hx.trans ?_) ?_)
  · exact mul_le_of_le_one_right hA (by nlinarith)
  rw [norm_mul]; gcongr

lemma outer_sup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j t, 2*s^2 ≤ |t| → |t| ≤ π →
      ‖contrast hp hL s j t‖ * |t| ≤ C*s^2 := by
  let Z := pole p L hp hL
  obtain ⟨A,hA,h⟩ := outer_side hp hL (by simp : |(1:ℝ)| = 1)
  obtain ⟨B,hB,h'⟩ := outer_side hp hL (by norm_num : |(-1:ℝ)| = 1)
  obtain ⟨D,hD,hd⟩ := Z.pole_rates
  let M := D*(1+π)+‖Z.r 0‖
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨A+B+M,by positivity,?_⟩
  filter_upwards [h,h',hd,small] with s h h' hd hs j t ht ht'
  have hu : 0 < |t| := by nlinarith [hs.1]
  have hw (e : ℝ) (he : |e| = s^2) :
      ‖boundary p L e t-boundary p L 0 t‖ * |t| ≤ (A+B)*s^2 := by
    rcases le_total 0 t with hx|hx
    · have h1 := h e _ he ht ht'
      rw [one_mul,abs_of_nonneg hx] at h1
      rw [abs_of_nonneg hx]; exact h1.trans (by gcongr; linarith)
    · have h1 := h' e _ he ht ht'
      rw [neg_one_mul,abs_of_nonpos hx,neg_neg] at h1
      rw [abs_of_nonpos hx]; exact h1.trans (by gcongr; linarith)
  cases j
  · exact (hw (s^2) (abs_of_nonneg (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hz : ‖Z.B s t‖ * |t| ≤ M*s^2 := by
    have hh := (hd _ ht ht').2.1
    unfold Root.errB at hh
    have hh' := mul_le_mul_of_nonneg_right hh hu.le
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ hu.ne'] at hh'
    have h1 := norm_le_norm_sub_add (Z.B s t) (Z.r 0 * (s:ℂ)^2 / t)
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Complex.norm_real,Real.norm_eq_abs] at h1
    refine le_trans (mul_le_mul_of_nonneg_right h1 hu.le) ?_
    rw [add_mul,div_mul_cancel₀ _ hu.ne']
    have hv : s*s^2+s^2*|t| ≤ (1+π)*s^2 := by
      nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg s),
        mul_le_mul_of_nonneg_right (show s ≤ 1 by nlinarith [hs.2,Real.pi_lt_four]) (sq_nonneg s)]
    unfold M; linarith [mul_le_mul_of_nonneg_left hv hD]
  change ‖boundary p L (-(s^2)) t-Z.B s t-boundary p L 0 t‖ * |t| ≤ _
  rw [sub_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hu.le) ?_
  rw [add_mul,add_mul (A+B)]
  exact add_le_add (hw _ (by rw [abs_neg,abs_of_nonneg (sq_nonneg _)])) hz

lemma contrast_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j t, |t| ≤ π →
      ‖contrast hp hL s j t‖ ≤ C*s^2*(s^2+|t|)⁻¹ := by
  obtain ⟨A,hA,h⟩ := inner_sup hp hL
  obtain ⟨B,hB,h'⟩ := outer_sup hp hL
  refine ⟨max (3*A) (2*B),by positivity,?_⟩
  filter_upwards [h,h',small] with s h h' hs j t ht
  have hh := hs.1
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total |t| (2*s^2) with hx|hx
  · have hu := mul_le_mul (h j t hx) (show s^2+|t| ≤ 3*s^2 by linarith) (by positivity) hA
    rw [show A*(3*s^2) = 3*A*s^2 by ring] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    nlinarith [h' j t hx ht,mul_nonneg (norm_nonneg (contrast hp hL s j t))
      (show 0 ≤ |t|-s^2 by nlinarith)]
