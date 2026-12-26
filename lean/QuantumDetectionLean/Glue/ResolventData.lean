module
public import QuantumDetectionLean.Glue.Pairs
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open LargeL MeasureTheory

def evanescent (a : ℝ) (L : ℕ) (t : ℝ) := N_L a L t - O_L a L t

def resolventData {a : ℝ} (ha : 0 < a) : ResolventBoundaryData a where
  ha := ha
  D_a := D_a a
  E_L := evanescent a
  P_L := probability a
  D_a_periodic := den_periodic ha
  D_a_measurable := meas_D ha
  E_L_measurable L := (meas_N ha L).sub (measurable_O_L a L)
  D_a_re := fun _ h _ => re_den ha h
  D_a_re_ge := fun _ h => (re_den ha h).ge
  P_L_eq := by
    intro L hL
    simpa [evanescent] using raw_parseval ha hL

lemma half_den {a ω : ℝ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π) :
    1/2 ≤ ‖D_a a ω‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [re_den ha hw]
  exact le_add_of_nonneg_right (openReSum_nonneg _ _)

lemma paired_real {f : ℤ → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun n : ℕ => f ((n:ℤ)+1)+f (-((n:ℤ)+1))) (a-f 0) := by
  have hp : Summable (fun n : ℕ => f n) := h.summable.comp_injective Nat.cast_injective
  have hm : Summable (fun n : ℕ => f (-((n:ℤ)+1))) :=
    h.summable.comp_injective (by intro i j he; dsimp at he; omega)
  have he := h.nat_add_neg_add_one.tsum_eq
  rw [hp.tsum_add hm,hp.tsum_eq_zero_add] at he
  have ht := ((summable_nat_add_iff 1).mpr hp).hasSum.add hm.hasSum
  rw [← he]
  simpa [add_assoc,add_comm,add_left_comm] using ht

def cut (a b t : ℝ) := if b ≤ t then (√(t^2-a^2))⁻¹ else 0
def cap (a b : ℝ) := (√(b^2-a^2))⁻¹
def majorant (a b t : ℝ) := if b ≤ t then cut a b t else 2*cap a b

lemma cut_pair {a b x y : ℝ} (ha : 0 < a) (hb : a < b) (h : x ≤ y) :
    |cut a b x-cut a b y| ≤ majorant a b x-majorant a b y := by
  have hm : 0 ≤ cap a b := by unfold cap; positivity
  have hpos : 0 < b^2-a^2 := by nlinarith
  unfold majorant cut cap
  split_ifs with hx hy
  · have hh : (√(y^2-a^2))⁻¹ ≤ (√(x^2-a^2))⁻¹ := by
      have hh : 0 < x^2-a^2 := by nlinarith
      gcongr; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  · linarith
  · have hh : (√(y^2-a^2))⁻¹ ≤ (√(b^2-a^2))⁻¹ := by gcongr; linarith
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    linarith
  · simp

lemma majorant_bounds {a b : ℝ} (ha : 0 < a) (hb : a < b) (t : ℝ) :
    0 ≤ majorant a b t ∧ majorant a b t ≤ 2*cap a b := by
  have hm : 0 ≤ cap a b := by unfold cap; positivity
  by_cases h : b ≤ t
  · have hpos : 0 < b^2-a^2 := by nlinarith
    rw [majorant,ite_eq_left h,cut,ite_eq_left h]
    exact ⟨by positivity,le_trans (show _ ≤ cap a b by unfold cap; gcongr; linarith) (by linarith)⟩
  · rw [majorant,ite_eq_right h]
    exact ⟨by positivity,le_rfl⟩

def residual (a b x : ℝ) :=
  if a < |x| ∧ |x| < b then (chanDen a x).im else 0

lemma residual_id {a b : ℝ} (ha : 0 < a) (hb : a < b) (x : ℝ) :
    (chanDen a x).im - residual a b x = cut a b (-x) - cut a b x := by
  by_cases hx : 0 ≤ x
  · have hh : ¬b ≤ -x := by linarith
    simp only [residual,chanDen,cut,outH,abs_of_nonneg hx,ite_eq_right hh,ite_eq_left hx]
    split_ifs <;> first | linarith | simp
    grind
  have hn := lt_of_not_ge hx
  have hh : ¬b ≤ x := by linarith
  simp only [residual,chanDen,cut,outH,abs_of_neg hn,ite_eq_right hh,ite_eq_right hx,neg_sq]
  split_ifs <;> first | linarith | simp [neg_div]
  grind

lemma cut_block {a b ω : ℝ} (ha : 0 < a) (hb : a < b) (hw : |ω| ≤ π) (N : ℕ) :
    |∑ n ∈ Finset.range N, (cut a b (2*π*(n+1:ℕ)-ω)-cut a b (2*π*(n+1:ℕ)+ω))| ≤
      2*cap a b := by
  let f := fun n : ℕ => majorant a b (2*π*(n+1:ℕ)-|ω|)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ n ∈ Finset.range N, (f n - f (n+1)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      let y := 2*π*(n+1:ℕ)
      have ht : y+|ω| ≤ 2*π*(n+1+1:ℕ)-|ω| := by
        unfold y; push_cast; linarith
      have hh := cut_pair ha hb ht
      have hu := cut_pair ha hb (show y-|ω| ≤ y+|ω| by linarith [abs_nonneg ω])
      have hv : |cut a b (y-|ω|)-cut a b (y+|ω|)| ≤ f n - f (n+1) :=
        hu.trans (sub_le_sub_left (sub_nonneg.mp ((abs_nonneg _).trans hh)) _)
      rcases le_total 0 ω with h|h
      · rwa [abs_of_nonneg h] at hv
      · rw [abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg,abs_sub_comm] at hv
        exact hv
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      exact (sub_le_self _ (majorant_bounds ha hb _).1).trans (majorant_bounds ha hb _).2

lemma residual_bound {a b ω : ℝ} (ha : 0 < a) (hb : a < b) (hw : ω ∈ Icc (-π) π)
    {r : ℝ} (hs : HasSum (fun m => residual a b (xCoord ω m)) r) :
    |(D_a a ω).im-r| ≤ 4*cap a b := by
  let f := fun n : ℕ => cut a b (2*π*(n+1:ℕ)-ω)-cut a b (2*π*(n+1:ℕ)+ω)
  have he (n : ℕ) :
      (paired a 0 ω n).im - (residual a b (xCoord ω ((n:ℤ)+1)) +
        residual a b (xCoord ω (-((n:ℤ)+1)))) = f n := by
    have hu : 0 ≤ ω+2*π*(n+1:ℕ) := by push_cast; nlinarith [hw.1,Real.pi_pos]
    have hv : ω-2*π*(n+1:ℕ) ≤ 0 := by push_cast; nlinarith [hw.2,Real.pi_pos]
    have h1 := residual_id ha hb (ω+2*π*(n+1:ℕ))
    have h2 := residual_id ha hb (ω-2*π*(n+1:ℕ))
    rw [show cut a b (-(ω+2*π*(n+1:ℕ))) = 0 from ite_eq_right (by linarith)] at h1
    rw [show cut a b (ω-2*π*(n+1:ℕ)) = 0 from ite_eq_right (by linarith),
      neg_sub] at h2
    unfold paired chanNum xCoord f
    simp only [pow_zero,mul_one,add_im]
    push_cast at h1 h2 ⊢
    rw [mul_neg,← sub_eq_add_neg,add_comm ω]
    rw [add_comm ω] at h1
    linarith
  have ht := ((pair_sum ha 0 ω).hasSum.map Complex.imCLM Complex.imCLM.continuous).sub (paired_real hs)
  have hu : HasSum f ((∑' n, paired a 0 ω n).im - (r-residual a b ω)) := by
    simpa only [Function.comp_def,imCLM_apply,he,show xCoord ω 0 = ω by simp [xCoord]] using ht
  have hv := le_of_tendsto hu.tendsto_sum_nat.abs
    (Eventually.of_forall (cut_block ha hb (abs_le.mpr hw)))
  have hh := residual_id ha hb ω
  have hm (x : ℝ) : 0 ≤ cut a b x ∧ cut a b x ≤ 2*cap a b := by
    have hx := majorant_bounds ha hb x
    unfold majorant at hx
    by_cases h : b ≤ x
    · rw [ite_eq_left h] at hx; exact hx
    · rw [ite_eq_right h] at hx
      rw [cut,ite_eq_right h]; exact ⟨le_rfl,hx.1⟩
  rw [den_zero,N_L,add_im,add_im,show (1/2:ℂ).im = 0 by norm_num,chanNum,pow_zero,mul_one]
  unfold paired at hv
  obtain ⟨h1,h2⟩ := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> linarith [(hm ω).1,(hm ω).2,(hm (-ω)).1,(hm (-ω)).2]

lemma gap {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, a < b ∧ ∀ ω : ℝ, ∀ m n : ℤ,
      (a < |xCoord ω m| ∧ |xCoord ω m| < b) →
      (a < |xCoord ω n| ∧ |xCoord ω n| < b) → m = n := by
  let k := Nat.floor (a/π)
  let b := ((k:ℝ)+1)*π
  have h : a < b := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (a/π))
  have hb : (k:ℝ)*π ≤ a := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (by positivity))
  refine ⟨b,h,fun ω m n hm hn => ?_⟩
  have hu := abs_lt.mp hm.2
  have hv := abs_lt.mp hn.2
  have aux {i j : ℤ} (hi : a < xCoord ω i) (hj : a < -xCoord ω j)
      (hi' : xCoord ω i < b) (hj' : -b < xCoord ω j) : False := by
    have hh : (k:ℤ) < i-j := by
      have hh : (k:ℝ)*π < ((i:ℝ)-j)*π := by unfold xCoord at hi hj; linarith
      exact_mod_cast lt_of_mul_lt_mul_right hh Real.pi_pos.le
    have hh' : (k:ℝ)+1 ≤ (i:ℝ)-j := by exact_mod_cast (show (k:ℤ)+1 ≤ i-j by omega)
    unfold xCoord b at hi' hj'
    linarith [mul_le_mul_of_nonneg_right hh' Real.pi_pos.le]
  have hs {i j : ℤ} (hi : xCoord ω i-xCoord ω j < 2*π) : i ≤ j := by
    by_contra! hgt
    have hx : (j:ℝ)+1 ≤ i := by exact_mod_cast hgt
    unfold xCoord at hi
    linarith [mul_le_mul_of_nonneg_right hx Real.pi_pos.le]
  have he : b ≤ a+π := by unfold b; linarith
  rcases lt_abs.mp hm.1 with h1|h1 <;> rcases lt_abs.mp hn.1 with h2|h2
  · exact le_antisymm (hs (by linarith)) (hs (by linarith))
  · exact (aux h1 h2 hu.2 hv.1).elim
  · exact (aux h2 h1 hv.2 hu.1).elim
  · exact le_antisymm (hs (by linarith)) (hs (by linarith))

theorem closed_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ Icc (-π) π, ∀ m : ℤ, a < |xCoord ω m| →
      ‖chanDen a (xCoord ω m)‖ ≤ C*‖D_a a ω‖ := by
  obtain ⟨b,hb,h⟩ := gap ha
  have hc : 0 ≤ cap a b := by unfold cap; positivity
  refine ⟨1+8*cap a b,by positivity,fun ω hw m hm => ?_⟩
  have hl := half_den ha hw
  have hh : ‖chanDen a (xCoord ω m)‖ = |(chanDen a (xCoord ω m)).im| := by
    rw [chanDen,ite_eq_right hm.not_gt,ite_eq_left hm]
    simp
  rw [hh]
  rcases lt_or_ge |xCoord ω m| b with ht|ht
  · have hs : HasSum (fun i => residual a b (xCoord ω i)) (chanDen a (xCoord ω m)).im := by
      have hh' : residual a b (xCoord ω m) = (chanDen a (xCoord ω m)).im := ite_eq_left ⟨hm,ht⟩
      rw [← hh']
      apply hasSum_single m
      intro i hi
      exact ite_eq_right (fun hx => hi (h ω i m hx ⟨hm,ht⟩))
    have hu := residual_bound ha hb hw hs
    have hv := abs_im_le_norm (D_a a ω)
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp hv).1,(abs_le.mp hv).2]
  · have hx : 0 < b^2-a^2 := by nlinarith
    rw [chanDen,ite_eq_right hm.not_gt,ite_eq_left hm]
    have hu : (√((xCoord ω m)^2-a^2))⁻¹ ≤ cap a b := by
      unfold cap
      rw [← sq_abs (xCoord ω m)]
      gcongr; linarith
    simp [outH,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    split <;> simp <;> nlinarith
