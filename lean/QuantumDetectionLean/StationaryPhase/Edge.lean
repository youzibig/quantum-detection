module
public import Mathlib.Topology.UnitInterval
public import QuantumDetectionLean.StationaryPhase.Interface
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

variable {W : ℝ → ℝ}

lemma EdgeRegular.affine (h : EdgeRegular W) (u v : ℝ) :
    EdgeRegular (fun t => W (u+v*t)) := by
  intro x σ
  obtain ⟨A,hA,hE⟩ := h (u+v*x) (v*σ)
  refine ⟨A,hA,?_⟩
  filter_upwards [hE] with t ht
  rw [← ht]
  ring_nf

lemma EdgeRegular.ray (h : EdgeRegular W) (x σ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : ℝ → ℝ, BoundedVariationOn q (Icc 0 r) ∧
      ∀ t ∈ Icc 0 r, W (x+σ*t) = W x + t * q t := by
  obtain ⟨A,ha,he⟩ := h x σ
  obtain ⟨C,U,hU,hC⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto Real.sqrt (𝓝[≥] (0:ℝ)) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ici 0) |>.tendsto
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (he.and (ht.eventually hU))
  change 0 < r at hr
  have hs : Icc (0:ℝ) (r/2) ⊆ Ico 0 r := Icc_subset_Ico_right (by linarith)
  refine ⟨r/2, by positivity, A ∘ Real.sqrt, hC.comp_boundedVariationOn
    (fun t ht => (hsub (hs ht)).2) (bv_mono (by positivity)
    (fun _ _ _ _ h => Real.sqrt_le_sqrt h)), fun t ht => (hsub (hs ht)).1⟩

lemma EdgeRegular.around (h : EdgeRegular W) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ BoundedVariationOn W (Icc (x-r) (x+r)) := by
  obtain ⟨r,hr,q,hq,eq⟩ := h.ray x 1
  obtain ⟨l,hl,p,hp,ep⟩ := h.ray x (-1)
  let d := min l r
  have hd : 0 < d := lt_min hl hr
  refine ⟨d,hd,bv_join (b := x) (by linarith) (by linarith) ?_ ?_⟩
  · let f := fun t => x-t
    have hm : AntitoneOn f (Icc (x-d) x) := fun _ _ _ _ e => sub_le_sub_left e _
    have hm' : MapsTo f (Icc (x-d) x) (Icc 0 l) := by
      intro t ht
      dsimp [f]
      exact ⟨by linarith [ht.2], by linarith [ht.1, show d ≤ l from min_le_left _ _]⟩
    have hb : BoundedVariationOn (p ∘ f) (Icc (x-d) x) :=
      ne_top_of_le_ne_top hp (eVariationOn.comp_le_of_antitoneOn p f hm hm')
    refine bv_congr (bv_add (bv_const (W x)) ((bv_anti (by linarith) hm).mul hb)) ?_
    intro t ht
    simpa [f, show x + -1 * (x-t) = t by ring] using (ep _ (hm' ht)).symm
  · let f := fun t => t-x
    have hm : MonotoneOn f (Icc x (x+d)) := fun _ _ _ _ e => sub_le_sub e le_rfl
    have hm' : MapsTo f (Icc x (x+d)) (Icc 0 r) := by
      intro t ht
      dsimp [f]
      exact ⟨by linarith [ht.1], by linarith [ht.2, show d ≤ r from min_le_right _ _]⟩
    have hb : BoundedVariationOn (q ∘ f) (Icc x (x+d)) :=
      ne_top_of_le_ne_top hq (eVariationOn.comp_le_of_monotoneOn q f hm hm')
    refine bv_congr (bv_add (bv_const (W x)) ((bv_mono (by linarith) hm).mul hb)) ?_
    intro t ht
    simpa [f] using (eq _ (hm' ht)).symm

lemma EdgeRegular.bv (h : EdgeRegular W) {a b : ℝ} (hab : a ≤ b) :
    BoundedVariationOn W (Icc a b) := by
  choose r hr hv using h.around
  let c (x : ℝ) := {y : Icc a b | (y:ℝ) ∈ Ioo (x-r x) (x+r x)}
  have ho : ∀ i, IsOpen (c i) := fun i => isOpen_Ioo.preimage continuous_subtypeVal
  have hc : univ ⊆ ⋃ i, c i := fun y _ => mem_iUnion.mpr
    ⟨y, show (y:ℝ) ∈ Ioo _ _ from ⟨by linarith [hr y],by linarith [hr y]⟩⟩
  obtain ⟨t,t0,hm,⟨m,he⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab ho hc
  suffices ∀ n : ℕ, BoundedVariationOn W (Icc a (t n:ℝ)) by simpa [he m le_rfl] using this m
  intro n
  induction n with
  | zero => rw [t0]; exact BoundedVariationOn.of_subsingleton (by simp)
  | succ n ih =>
    have hn : (t n:ℝ) ≤ t (n+1) := hm (Nat.le_succ n)
    obtain ⟨i,hi⟩ := ht n
    refine bv_join (t n).property.1 hn ih ((hv i).mono ?_)
    exact Icc_subset_Icc (hi (left_mem_Icc.mpr (hm (Nat.le_succ n)))).1.le
      (hi (right_mem_Icc.mpr (hm (Nat.le_succ n)))).2.le

lemma EdgeRegular.expansion (h : EdgeRegular W) {T : ℝ} (hT : 0 < T) : Expansion T W := by
  obtain ⟨r,hr,q,hq,he⟩ := h.ray 0 1
  let w := fun t => if t = 0 then q 0 else (W t - W 0) / t
  have e (x : ℝ) (hx : 0 < x) : w x = (W x - W 0) / x := ite_eq_right hx.ne'
  refine ⟨w,?_,?_⟩
  · let d := min r T
    have hd : 0 < d := lt_min hr hT
    have hdt : d ≤ T := min_le_right _ _
    apply bv_join hd.le hdt
    · refine bv_congr (hq.mono (Icc_subset_Icc_right (min_le_left _ _))) ?_
      intro t ht
      rcases ht.1.eq_or_lt with h0|h0
      · simp [← h0,w]
      rw [e t h0, eq_div_iff h0.ne']
      have := he t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
      simp at this
      linarith
    · have hm : AntitoneOn (fun t => t⁻¹) (Icc d T) :=
        fun _ hx _ _ le => by simpa using one_div_le_one_div_of_le (hd.trans_le hx.1) le
      refine bv_congr ((bv_sub (h.bv hdt) (bv_const (W 0))).mul (bv_anti hdt hm)) ?_
      intro t ht
      rw [e t (hd.trans_le ht.1), div_eq_mul_inv]
      rfl
  · intro t ht
    rw [e t ht.1, mul_div_cancel₀ _ ht.1.ne']
    ring

#print axioms EdgeRegular.bv
#print axioms EdgeRegular.expansion

