module
public import QuantumDetectionLean.Glue.PeakOuter
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL

open MeasureTheory intervalIntegral

lemma measF {e : ℝ} (he : 0 < e) (ha : 0 < π-e) (L : ℕ) : Measurable (F L e) := by
  have hn := (meas_N ha L).comp (show Measurable (fun x : ℝ => π+x) by fun_prop)
  have hd := (meas_D ha).comp (show Measurable (fun x : ℝ => π+x) by fun_prop)
  unfold F boundary
  simp only [threshold_one,← sub_eq_add_neg,neg_eq_zero,he.ne',false_and,
    ite_false,neg_neg]
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact Measurable.ite (measurableSet_singleton _) measurable_const (hn.div hd)

lemma measO {e : ℝ} (he : 0 < e) (ha : 0 < π-e) (L : ℕ) : Measurable (O L e) := by
  have hm : Measurable X := Measurable.ite measurableSet_Iic
    (measurable_const.add measurable_id) (measurable_const.add measurable_id)
  exact Measurable.ite (measurableSet_eq_fun (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable) measurable_const) (measF he ha L)
    (((num_meas _ _).comp hm).div ((meas_D ha).comp (measurable_const.add measurable_id)))

lemma diag {a w : ℝ} (ha : a ≤ π) (hw : |w| ≤ π) :
    diagSum a w = if |w| < a then (dBand a w)⁻¹ ^ 2 else 0 := by
  unfold diagSum
  rw [Finset.sum_eq_single_of_mem 0 (by unfold channelFinset; simp)]
  · simp [xCoord]
  intro m _ hm
  apply ite_eq_right
  intro h
  have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| from Int.one_le_abs hm)
  have h2 := abs_sub (xCoord w m) w
  rw [xCoord,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h2
  unfold xCoord at h
  nlinarith [Real.pi_pos]

lemma open_sq {e t : ℝ} (he : 0 < e) (ha : 0 < π-e) (ht : |t| ≤ π) (ho : e < |t|) (L : ℕ) :
    ‖O L e t‖^2 = diagSum (π-e) (X t) / ‖D_a (π-e) (X t)‖^2 := by
  have hx : |X t| < π-e := by rw [abs_x ht]; linarith
  rw [O,ite_eq_right ho.ne',den_shift ha,norm_div,div_pow,(interior ha hx L).1,
    diag (by linarith) (by linarith),ite_eq_left hx]

lemma pinf {e : ℝ} (he : 0 < e) (ha : 0 < π-e) (L : ℕ) :
    P_inf (π-e) (D_a (π-e)) = (2*π)⁻¹ *
      ((∫ t in (-π)..(-e), ‖O L e t‖^2) + (∫ t in e..π, ‖O L e t‖^2)) := by
  let a := π-e
  let g := fun w => diagSum a w / ‖D_a a w‖^2
  have hl : (∫ t in (-π)..(-e), ‖O L e t‖^2) = ∫ w in (0:ℝ)..a, g w := by
    have hh := integral_comp_add_left (a := -π) (b := -e) g π
    rw [add_neg_cancel,← sub_eq_add_neg] at hh
    rw [← hh]
    apply integral_congr_Ioo_of_le (by linarith)
    intro t ht
    dsimp only
    rw [open_sq he ha (abs_le.mpr ⟨ht.1.le,by linarith [ht.2]⟩) (by linarith [ht.2,neg_le_abs t]),
      X,ite_eq_left (by linarith [ht.2] : t ≤ 0)]
  have hr : (∫ t in e..π, ‖O L e t‖^2) = ∫ w in (-a)..0, g w := by
    have hh := integral_comp_add_left (a := e) (b := π) g (-π)
    rw [neg_add_cancel,show -π+e = -a by unfold a; ring] at hh
    rw [← hh]
    apply integral_congr_Ioo_of_le (by linarith)
    intro t ht
    dsimp only
    rw [open_sq he ha (abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩) (by linarith [ht.1,le_abs_self t]),
      X,ite_eq_right (by linarith [ht.1] : ¬t ≤ 0)]
  have hint : IntervalIntegrable g volume (-π) π := intervalIntegrable_diagSum_div (resolventData ha)
  have hi {x y : ℝ} (hx : -π ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
      IntervalIntegrable g volume x y :=
    hint.mono_set (by rw [uIcc_of_le hxy,uIcc_of_le (by linarith : -π ≤ π)]; exact Icc_subset_Icc hx hy)
  have hs : a ≤ π := by unfold a; linarith
  have hp : 0 < a := ha
  have hz (x : ℝ) (hx : |x| ≤ π) (ho : a ≤ |x|) : g x = 0 := by
    simp [g,diag hs hx,ho.not_gt]
  have h1 : (∫ x in (-π)..(-a), g x) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with x hx
    rw [uIoc_of_le (by linarith : -π ≤ -a)] at hx
    exact hz x (abs_le.mpr ⟨hx.1.le,by linarith [hx.2]⟩) (by linarith [hx.2,neg_le_abs x])
  have h2 : (∫ x in a..π, g x) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with x hx
    rw [uIoc_of_le hs] at hx
    exact hz x (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩) (hx.1.le.trans (le_abs_self _))
  rw [hl,hr,add_comm,integral_add_adjacent_intervals
    (hi (by linarith) (by linarith) (by linarith)) (hi (by linarith) hp.le hs)]
  have h3 := integral_add_adjacent_intervals (hi le_rfl (by linarith : -π ≤ -a) (by linarith))
    (hi (by linarith) (by linarith) hs)
  have h4 := integral_add_adjacent_intervals (hi le_rfl (by linarith) hs) (hi (by linarith) hs le_rfl)
  rw [h1,zero_add] at h3
  rw [h2,add_zero,← h3] at h4
  exact congrArg ((2*π)⁻¹ * ·) h4.symm
