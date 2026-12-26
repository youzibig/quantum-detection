module
public import QuantumDetectionLean.Glue.Circle
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000


lemma channel_diff {a x : ℝ} (ha : 0 < a) (hx : |x| ≠ a) :
    DifferentiableAt ℝ (chanDen a) x ∧ DifferentiableAt ℝ (chanRho a) x := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hf : 0 < a^2-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have hd : DifferentiableAt ℝ (bandD a) x := by
      unfold bandD
      exact DifferentiableAt.sqrt (by fun_prop) hf.ne'
    have hdn : (bandD a x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hf).ne'
    have h1 : chanDen a =ᶠ[𝓝 x] fun y => (bandD a y : ℂ)⁻¹ := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      rw [chanDen,ite_eq_left hy]
    have h2 : chanRho a =ᶠ[𝓝 x] fun y : ℝ => ((y:ℂ)+I*bandD a y)/a := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      rw [chanRho,ite_eq_left hy]
    exact ⟨DifferentiableAt.congr_of_eventuallyEq (by fun_prop) h1,
      DifferentiableAt.congr_of_eventuallyEq (by fun_prop) h2⟩
  · have hf : 0 < x^2-a^2 := by nlinarith [sq_abs x]
    have hx0 := abs_pos.mp (ha.trans h)
    let w : ℝ := if 0 ≤ x then 1 else -1
    have hw : ∀ᶠ y in 𝓝 x, (if 0 ≤ y then (1:ℝ) else -1) = w := by
      rcases lt_or_gt_of_ne hx0 with h|h
      · filter_upwards [gt_mem_nhds h] with y hy
        simp [w,h.not_ge,hy.not_ge]
      · filter_upwards [lt_mem_nhds h] with y hy
        simp [w,h.le,hy.le]
    let r := fun y : ℝ => √(y^2-a^2)
    have hd : DifferentiableAt ℝ r x := DifferentiableAt.sqrt (by fun_prop) hf.ne'
    have hn : r x ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
    have h1 : chanDen a =ᶠ[𝓝 x] fun y => -I*↑(w/r y) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h),hw] with y hy he
      simp only [chanDen,ite_eq_right hy.not_gt,ite_eq_left hy,outH,he,r]
    have h2 : chanRho a =ᶠ[𝓝 x] fun y : ℝ => ((y:ℂ)-w*r y)/a := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h),hw] with y hy he
      rw [chanRho,ite_eq_right hy.not_gt,← he]
      split <;> simp [r]
    exact ⟨DifferentiableAt.congr_of_eventuallyEq (by fun_prop) h1,
      DifferentiableAt.congr_of_eventuallyEq (by fun_prop) h2⟩

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
include hp hL in
lemma boundary_diff : ∀ᶠ e in 𝓝 (0:ℝ), ∀ t : ℝ, |t| ≤ π → |t| ≠ |e| →
    DifferentiableAt ℝ (boundary p L e) t := by
  let R (F : Pair → ℂ) := fun x : Plane => F (↑(thresholdA p+x.1:ℝ),x.2)
  have aux (F : Pair → ℂ) (h : ∀ t : ℝ, |t| ≤ π → AnalyticAt ℂ F (thresholdA p,t)) :
      ∀ᶠ e in 𝓝 (0:ℝ), ∀ t : ℝ, |t| ≤ π → DifferentiableAt ℝ (fun x : ℝ =>
        F (↑(thresholdA p+e:ℝ),x)) t := by
    have hc (z : ℝ) (hz : z ∈ Icc (-π) π) : ContDiffAt ℝ 2 (R F) (0,z) := by
      have hh := (h z (abs_le.mpr hz)).contDiffAt (n := 2) |>.restrict_scalars ℝ
      unfold R
      rw [← add_zero (thresholdA p)] at hh
      exact hh.comp (f := fun x : Plane => ((↑(thresholdA p+x.1:ℝ):ℂ),(x.2:ℂ))) (0,z) (by fun_prop)
    obtain ⟨r,hr,hf⟩ := tube isCompact_Icc hc
    filter_upwards [Icc_mem_nhds (neg_neg_of_pos hr) hr] with e he
    intro t ht
    exact ((hf (e,t) ⟨he,abs_le.mp ht⟩).differentiableAt (by decide)).comp
      (f := fun x : ℝ => (e,x)) t (by fun_prop)
  filter_upwards [aux (Model.Dreg p) (fun _ => analyticAt_Dreg hp),
    aux (Model.Nreg p L) (fun _ => analyticAt_Nreg hp hL),
    continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)| < π/4 by simp; positivity))]
    with e hD hN he
  intro t ht hne
  let a := thresholdA p+e
  have ha : 0 < a := by unfold a; linarith [pi_le hp,(abs_lt.mp he).1,Real.pi_pos]
  have hoff := no_collision p ht (by linarith [Real.pi_pos] : |e| < π) hne
  have hd : D_a a (thresholdA p+t) ≠ 0 := by
    intro hh
    have := den_lower ha hoff
    rw [hh,zero_re] at this
    norm_num at this
  have h1 : |thresholdA p+t| ≠ a := by simpa [a] using hoff 0
  have h2 : |-thresholdA p+t| ≠ a := by
    have hh := hoff (-(p:ℤ))
    rw [show thresholdA p+t+2*π*↑(-(p:ℤ)) = -thresholdA p+t by unfold thresholdA; push_cast; ring] at hh
    exact hh
  have h3 (x : ℝ) (hx : |x| ≠ a) : DifferentiableAt ℝ (chanDen a) x ∧
      DifferentiableAt ℝ (chanNum a L) x := by
    obtain ⟨h,h'⟩ := channel_diff ha hx
    exact ⟨h,h.mul (h'.pow L)⟩
  obtain ⟨hd1,hn1⟩ := h3 _ h1
  obtain ⟨hd2,hn2⟩ := h3 _ h2
  have ha' : |a-thresholdA p| ≤ π/4 := by simpa [a] using he.le
  have hden : DifferentiableAt ℝ (fun x : ℝ => D_a a (thresholdA p+x)) t := by
    have hreg : DifferentiableAt ℝ (fun x : ℝ => Model.Dreg p (a,x)) t :=
      hD t ht
    apply ((hreg.add (hd1.comp (f := fun x => thresholdA p+x) t (by fun_prop))).add
      (hd2.comp (f := fun x => -thresholdA p+x) t (by fun_prop))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (show |t| < 5*π/4 by linarith [Real.pi_pos]))] with x hx
    exact D_a_eq_Dreg_add_edges hp ha' (by linarith [Real.pi_pos])
  have hnum : DifferentiableAt ℝ (fun x : ℝ => N_L a L (thresholdA p+x)) t := by
    have hreg : DifferentiableAt ℝ (fun x : ℝ => Model.Nreg p L (a,x)) t :=
      hN t ht
    apply ((hreg.add (hn1.comp (f := fun x => thresholdA p+x) t (by fun_prop))).add
      (hn2.comp (f := fun x => -thresholdA p+x) t (by fun_prop))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (show |t| < 5*π/4 by linarith [Real.pi_pos]))] with x hx
    exact N_L_eq_Nreg_add_edges hp hL ha' (by linarith [Real.pi_pos])
  apply (hnum.div hden hd).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_ne hne] with x hx using off hx

include hp hL in
lemma boundary_edge {κ τ : ℝ} (hk : |κ| = 1) (ht : |τ| = 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ContinuousAt (boundary p L (κ*s^2)) (τ*s^2) := by
  let Q := mkChannels p L hp hL
  have aux (d : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), ContinuousAt (Q.edge κ τ d) (s,0) := by
    have hh := Q.edge_smooth hk ht (v := 0) le_rfl (d := d) (by simp)
    have h : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [h.eventually (hh.eventually (by decide))] with s hs using hs.continuousAt
  filter_upwards [small,aux 1,aux (-1)] with s h hp' hm'
  have hs := h.1
  let u := fun t : ℝ => τ*t/s^2
  have hc : Continuous u := by unfold u; fun_prop
  have hu : u (τ*s^2) = 1 := by unfold u; rw [← mul_assoc,← sq,unit_sq ht,one_mul,div_self (by positivity)]
  let v := fun t => √|u t - 1|
  have hvc : Continuous v := by unfold v; fun_prop
  have hv : v (τ*s^2) = 0 := by simp [v,hu]
  let F := boundary p L (κ*s^2)
  have he (d t : ℝ) (hd : |d| = 1) (hx : u t ∈ Ioo 0 2) (hd' : 1+d*v t^2 = u t) :
      F t = Q.edge κ τ d (s,v t) := by
    have het : ET τ d (s,v t) = t := by
      simp only [ET,hd',u]
      field_simp
      linear_combination t * unit_sq ht
    have hh := edge_value hp hL hs (by linarith [h.2,Real.pi_pos]) (Real.sqrt_nonneg _)
      (by rw [hd']; exact hx.1) (by rw [hd']; exact hx.2.le) hk ht hd
    rw [het] at hh
    exact hh
  rw [ContinuousAt,tendsto_def]
  intro U hU
  have hv' : Tendsto (fun t => (s,v t)) (𝓝 (τ*s^2)) (𝓝 (s,0)) :=
    tendsto_const_nhds.prodMk_nhds (by rw [← hv]; exact hvc.tendsto _)
  have aux' (d : ℝ) (hd : |d| = 1) (hcd : ContinuousAt (Q.edge κ τ d) (s,0)) :
      ∀ᶠ t in 𝓝 (τ*s^2), Q.edge κ τ d (s,v t) ∈ U := by
    apply (hcd.tendsto.comp hv').eventually
    have he' := he d (τ*s^2) hd (by rw [hu]; constructor <;> norm_num) (by simp [hu,hv])
    rw [hv] at he'
    rw [← he']
    exact hU
  filter_upwards [aux' 1 (by simp) hp',aux' (-1) (by norm_num) hm',
    hc.continuousAt.eventually (Ioo_mem_nhds (show 0 < u (τ*s^2) by rw [hu]; norm_num)
      (show u (τ*s^2) < 2 by rw [hu]; norm_num))] with t hpv hmv hx
  change F t ∈ U
  rcases le_total 1 (u t) with htu|htu
  · rw [he 1 t (by simp) hx (by unfold v; rw [Real.sq_sqrt (abs_nonneg _),abs_of_nonneg (by linarith)]; ring)]
    exact hpv
  · rw [he (-1) t (by norm_num) hx (by unfold v; rw [Real.sq_sqrt (abs_nonneg _),abs_of_nonpos (by linarith)]; ring)]
    exact hmv

include hp hL in
lemma boundary_cont {κ : ℝ} (hk : |κ| = 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ContinuousOn (boundary p L (κ*s^2)) (Icc (-π) π) := by
  have ht : Tendsto (fun s : ℝ => κ*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => κ*s^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [ht.eventually (boundary_diff hp hL),boundary_edge hp hL hk (by simp : |(1:ℝ)|=1),
    boundary_edge hp hL hk (by norm_num : |(-1:ℝ)|=1)] with s h hm hn
  intro t hmem
  apply ContinuousAt.continuousWithinAt
  by_cases he : |t| = |κ*s^2|
  · rw [abs_mul,hk,one_mul] at he
    rcases abs_eq_abs.mp he with rfl|rfl
    · simpa only [one_mul] using hm
    · simpa only [neg_one_mul] using hn
  · exact (h t (abs_le.mpr hmem) he).continuousAt
