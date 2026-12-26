module
public import QuantumDetectionLean.Glue.Left
public import QuantumDetectionLean.Glue.Limits
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
local notation "P" => mkChannels p L hp hL
variable (Z : (mkChannels p L hp hL).Root)

def signal (s t : ℝ) := Bessel.g (t/s^2) + Periodization.tail (s^2) t
def plus (s t : ℝ) := boundary p L (s^2) t - boundary p L 0 t - (P).o * signal s t
def minus (s t : ℝ) := boundary p L (-(s^2)) t - Z.B s t - boundary p L 0 t - (P).o * signal s t

lemma critical {τ r : ℝ} (ht : |τ| = 1) (hr : 0 ≤ r) (hr' : r < π/4) :
    boundary p L 0 (τ*r) = (P).J τ (√r,0) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [Real.sqrt_zero, J_zero _ ht (by norm_num)]
    by_cases h : Even L <;> simp [boundary,mkChannels,o,h]
  · simpa [Real.sq_sqrt hr] using
      middle_value hp hL (Real.sqrt_pos.mpr h) (by rwa [Real.sq_sqrt hr]) (z := 0) (by norm_num) ht

lemma small : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s^2 < π/8 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((continuousAt_id.pow 2).eventually (gt_mem_nhds (show id (0:ℝ)^2 < π/8 by
      simp; positivity)))] with s h h'
  exact ⟨h,h'⟩

lemma edge_at {s τ d v r : ℝ} (hs : 0 < s) (hsmall : s^2 < π/8)
    (ht : |τ| = 1) (hd : |d| = 1) (hv : 0 ≤ v) (hr : 0 < r) (hr' : r ≤ 2*s^2)
    (he : 1+d*v^2 = r/s^2) :
    plus hp hL s (τ*r) = diff ((P).edge 1 τ d) s v -
      ((P).J τ (√r,0) - (P).J τ (0,0)) - (P).o * Periodization.tail (s^2) (τ*r) ∧
    minus hp hL Z s (τ*r) = diff ((P).edge (-1) τ d) s v - Z.errB s (τ*r) -
      ((P).J τ (√r,0) - (P).J τ (0,0)) - (P).o * Periodization.tail (s^2) (τ*r) := by
  have hu : 0 < 1+d*v^2 := by rw [he]; positivity
  have hu' : 1+d*v^2 ≤ 2 := by rw [he,div_le_iff₀ (by positivity)]; exact hr'
  have et : ET τ d (s,v) = τ*r := by
    simp only [ET,he]
    field_simp
  have hτ : τ ≠ 0 := by intro h; simp [h] at ht
  have hh : s^2 < π/4 := by linarith [Real.pi_pos]
  have h1 := edge_value hp hL hs hh hv hu hu' (κ := 1) (by simp) ht hd
  have h2 := edge_value hp hL hs hh hv hu hu' (κ := -1) (by norm_num) ht hd
  rw [et,one_mul] at h1
  rw [et,neg_one_mul] at h2
  have hJ := J_zero (P) ht (z := 0) (by norm_num)
  simp only [ofReal_zero,mul_zero,zero_pow two_ne_zero,sub_zero,Real.sqrt_one,
    ofReal_one,mul_one,zero_sub] at hJ
  unfold plus minus signal Bessel.g diff Root.errB
  rw [h1,h2,critical hp hL ht hr.le (by linarith),hJ,Z.rzero,
    edge_profile (P) (by norm_num : |(1:ℝ)|=1) ht hd hv hu,
    edge_profile (P) (by norm_num : |(-1:ℝ)|=1) ht hd hv hu]
  rw [he,← mul_div_assoc τ r]
  push_cast
  constructor
  · ring
  · field_simp
    ring

lemma g_far {s t : ℝ} (hs : 0 < s) (ht : s^2 < |t|) :
    Bessel.g (t/s^2) = Periodization.tailShape (s^2/t) := by
  have h : 1 < |t/s^2| := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hs),lt_div_iff₀ (by positivity),one_mul]
    exact ht
  rw [Bessel.g,Bessel.f,ite_eq_right h.not_ge,Periodization.tailShape,
    one_div,inv_div,← inv_pow,inv_div]
  push_cast
  ring

lemma mid_at {s τ r : ℝ} (hs : 0 < s) (ht : |τ| = 1) (hr : 2*s^2 ≤ r) (hr' : r < π/4) :
    plus hp hL s (τ*r) = mid ((P).J τ) (s^2) r - (P).o*Periodization.tail (s^2) (τ*r) ∧
    minus hp hL Z s (τ*r) = mid ((P).J τ) (-(s^2)) r - Z.errB s (τ*r) -
      (P).o*Periodization.tail (s^2) (τ*r) := by
  have h : 0 < r := by nlinarith
  have hz : |s^2/r| ≤ 1/2 := by rw [abs_of_pos (by positivity),div_le_iff₀ h]; linarith
  have hzn : |-(s^2)/r| ≤ 1/2 := by rwa [neg_div,abs_neg]
  have hv := middle_value hp hL (Real.sqrt_pos.mpr h) (by rwa [Real.sq_sqrt h.le]) hz ht
  have hw := middle_value hp hL (Real.sqrt_pos.mpr h) (by rwa [Real.sq_sqrt h.le]) hzn ht
  rw [Real.sq_sqrt h.le,mul_div_cancel₀ _ h.ne'] at hv hw
  have ht' : s^2 < |τ*r| := by rw [abs_mul,ht,one_mul,abs_of_pos h]; nlinarith
  have hτ : τ ≠ 0 := by intro hx; simp [hx] at ht
  unfold plus minus signal mid mix Root.errB
  dsimp only
  rw [hv,hw,critical hp hL ht h.le hr',Z.rzero,g_far hs ht',J_zero (P) ht hz,
    J_zero (P) ht hzn,J_zero (P) ht (z := 0) (by norm_num)]
  have he : s^2/(τ*r) = τ*(s^2/r) := by
    rcases unit_cases ht with rfl|rfl <;> simp [div_neg]
  rw [Periodization.tailShape,he,mul_pow,unit_sq ht,one_mul,neg_div,neg_sq]
  simp only [ofReal_zero,zero_pow two_ne_zero,sub_zero,Real.sqrt_one]
  push_cast
  rcases unit_cases ht with rfl|rfl <;> push_cast <;> constructor <;> ring

lemma inner :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ τ : ℝ, |τ| = 1 →
      ∀ r ∈ Icc 0 (ρ*s^2),
      plus hp hL s (τ*r) = diff (P).rightCore s (τ*r/s^2) -
        ((P).J τ (√r,0) - (P).J τ (0,0)) - (P).o * Periodization.tail (s^2) (τ*r) ∧
      minus hp hL Z s (τ*r) = (Z.filled s (τ*r:ℝ) -
        (1-(P).o+(P).o*shape ((τ*r/s^2:ℝ):ℂ))) -
        ((P).J τ (√r,0) - (P).J τ (0,0)) - (P).o * Periodization.tail (s^2) (τ*r) := by
  obtain ⟨δ,hδ,hfill⟩ := Metric.eventually_nhds_iff.mp Z.filled_eq
  let ρ := min (δ/2) (1/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ < 1 := by unfold ρ; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hρδ : ρ < δ := by unfold ρ; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [small,Z.height,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with s h hh hsδ
  intro τ ht r hr
  have hs := h.1
  have hr' : r < s^2 := hr.2.trans_lt (mul_lt_of_lt_one_left (by positivity) hρ1)
  have hsmall : s^2 < π/4 := by linarith [h.2,Real.pi_pos]
  let u := τ*r/s^2
  have hu : |u| ≤ ρ := by
    rw [show u = _ from rfl,abs_div,abs_mul,ht,abs_of_nonneg hr.1,one_mul,
      abs_of_pos (sq_pos_of_pos hs),div_le_iff₀ (by positivity)]
    exact hr.2
  have hu1 := hu.trans_lt hρ1
  have hx : dist ((u:ℂ),(s:ℂ)) (0:Pair) < δ := by
    rw [dist_zero_right,Prod.norm_def,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hs]
    exact max_lt (hu.trans_lt hρδ) hsδ
  have hne : (u:ℂ) ≠ Z.z s := by
    intro he
    have him := congrArg Complex.im he
    simp only [ofReal_im] at him
    have ha := hh.2.1
    rw [Root.alpha,← him,mul_zero] at ha
    exact lt_irrefl _ ha
  have hf := hfill hx (ofReal_ne_zero.mpr hs.ne') hne
  have hs' : s^2*u = τ*r := by unfold u; field_simp
  have hc : (s:ℂ)^2*u = ↑(τ*r:ℝ) := by exact_mod_cast hs'
  have hl := left_value hp hL hs hsmall hu1
  have hp' := right_value hp hL hs hsmall hu1
  rw [hs'] at hl hp'
  change Z.T s ((s:ℂ)^2*u) = Z.filled s ((s:ℂ)^2*u) at hf
  unfold Root.T Root.Fminus at hf
  rw [mul_div_cancel_left₀ _ (show (s:ℂ)^2 ≠ 0 by positivity),hc,← hl] at hf
  unfold plus minus signal diff Bessel.g Bessel.f
  rw [hp',hf,critical hp hL ht hr.1 (by linarith),J_zero (P) ht (z := 0) (by norm_num),
    rightCore_zero (P) hu1,ite_eq_left hu1.le,← realShape_eq_shape hu1]
  simp only [realShape,zero_pow two_ne_zero,sub_zero,Real.sqrt_one,ofReal_zero,ofReal_one]
  constructor <;> ring

/-- The actual two remainders for the physical threshold. -/
def atlas : CircleAtlas (P) Z (mkSeparated p L hp hL) where
  Eplus := plus hp hL
  Eminus := minus hp hL Z
  ρ_chart := (inner hp hL Z).choose
  t_chart := π/8
  hρ_pos := (inner hp hL Z).choose_spec.1
  ht_pos := by positivity
  inner_zero := (inner hp hL Z).choose_spec.2
  inner_edge_in := by
    intro ρ hρ _
    filter_upwards [small] with s h
    intro τ ht r hr
    have hs := h.1
    apply edge_at hp hL Z hs h.2 ht (by norm_num) (Real.sqrt_nonneg _)
      (lt_of_lt_of_le (by positivity) hr.1) (by linarith [hr.2,sq_nonneg s])
    rw [Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hr.2))]
    ring
  inner_edge_out := by
    filter_upwards [small] with s h
    intro τ ht r hr
    have hs := h.1
    apply edge_at hp hL Z hs h.2 ht (by norm_num) (Real.sqrt_nonneg _)
      (lt_of_lt_of_le (by positivity) hr.1) hr.2
    rw [Real.sq_sqrt (sub_nonneg.mpr ((one_le_div (by positivity)).mpr hr.1))]
    ring
  middle_chart := by
    filter_upwards [small] with s h
    intro τ ht r hr
    exact mid_at hp hL Z h.1 ht hr.1 (by linarith [hr.2,Real.pi_pos])
  away_chart := by
    intro t₀ ht₀ _
    filter_upwards [small,nhdsWithin_le_nhds ((continuousAt_id.pow 2).eventually
      (gt_mem_nhds (show id (0:ℝ)^2 < t₀ by simpa)))] with s h hs
    change s^2 < t₀ at hs
    intro τ ht r hr
    have ht' : s^2 < |τ*r| := by
      rw [abs_mul,ht,one_mul,abs_of_pos (ht₀.trans_le hr.1)]
      exact hs.trans_le hr.1
    unfold plus minus signal diff Separated.quotientAt Root.errB
    rw [g_far h.1 ht',off (by rw [abs_of_nonneg (sq_nonneg s)]; exact ht'.ne' : |τ*r| ≠ |s^2|),
      off (by rw [abs_zero]; exact ((sq_nonneg _).trans_lt ht').ne' : |τ*r| ≠ |(0:ℝ)|),
      off (by rw [abs_neg,abs_of_nonneg (sq_nonneg s)]; exact ht'.ne' : |τ*r| ≠ |-(s^2)|)]
    simp only [mkSeparated]
    constructor
    · trivial
    · ring
