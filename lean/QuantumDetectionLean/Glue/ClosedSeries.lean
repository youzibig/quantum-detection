module
public import QuantumDetectionLean.Glue.EdgeDecay
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open Metric
lemma analytic_pair {p L : ℕ} (hp : 1 ≤ p) {t₀ : ℝ} (ht₀ : |t₀| ≤ π) (k : ℕ)
    (x : ℂ × ℂ) (hx : x ∈ closedBall (thresholdA p : ℂ) (π/4) ×ˢ closedBall (t₀:ℂ) (π/4)) :
    AnalyticAt ℂ (closedNumPair p L k) x := by
  have ha_ne : ∀ x : ℂ × ℂ, x ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (t₀ : ℂ) (Real.pi / 4) → x.1 ≠ 0 := by
    intro x hx h0
    have h1 : ‖x.1 - (thresholdA p : ℂ)‖ ≤ Real.pi / 4 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
    rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (thresholdA_pos hp)] at h1
    have hp1 : Real.pi ≤ thresholdA p := by
      unfold thresholdA; have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hana_k : ∀ k x, x ∈ Metric.closedBall (thresholdA p : ℂ) (Real.pi / 4) ×ˢ
      Metric.closedBall (t₀ : ℂ) (Real.pi / 4) →
      AnalyticAt ℂ (closedNumPair p L k) x := by
    intro k x hx
    have hg := closed_polydisk_geom hp ht₀ k hx.1 hx.2
    have h1 : (closedCenter p k : ℂ) + x.2 - x.1 ∈ slitPlane := Or.inl (by linarith [hg.1.1, Real.pi_pos])
    have h2 : (closedCenter p k : ℂ) + x.2 + x.1 ∈ slitPlane := Or.inl (by linarith [hg.1.2.1, Real.pi_pos])
    have h3 : (closedCenter p k : ℂ) - x.2 - x.1 ∈ slitPlane := Or.inl (by linarith [hg.2.1.1, Real.pi_pos])
    have h4 : (closedCenter p k : ℂ) - x.2 + x.1 ∈ slitPlane := Or.inl (by linarith [hg.2.1.2.1, Real.pi_pos])
    have h5 : closedS ((closedCenter p k : ℂ) + x.2) x.1 ≠ 0 := by
      intro h0; have := hg.2.2.1; rw [h0, Complex.zero_re] at this
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      linarith
    have h6 : closedS ((closedCenter p k : ℂ) - x.2) x.1 ≠ 0 := by
      intro h0; have := hg.2.2.2; rw [h0, Complex.zero_re] at this
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      linarith
    have aSp : AnalyticAt ℂ (fun z : ℂ × ℂ => closedS ((closedCenter p k : ℂ) + z.2) z.1) x := by
      unfold closedS
      exact ((analyticAt_const.add analyticAt_snd).sub analyticAt_fst |>.cpow analyticAt_const h1).mul
        ((analyticAt_const.add analyticAt_snd).add analyticAt_fst |>.cpow analyticAt_const h2)
    have aSm : AnalyticAt ℂ (fun z : ℂ × ℂ => closedS ((closedCenter p k : ℂ) - z.2) z.1) x := by
      unfold closedS
      exact ((analyticAt_const.sub analyticAt_snd).sub analyticAt_fst |>.cpow analyticAt_const h3).mul
        ((analyticAt_const.sub analyticAt_snd).add analyticAt_fst |>.cpow analyticAt_const h4)
    have aRp : AnalyticAt ℂ (fun z : ℂ × ℂ => closedRho ((closedCenter p k : ℂ) + z.2) z.1) x :=
      ((analyticAt_const.add analyticAt_snd).sub aSp).div analyticAt_fst (ha_ne x hx)
    have aRm : AnalyticAt ℂ (fun z : ℂ × ℂ => closedRho ((closedCenter p k : ℂ) - z.2) z.1) x :=
      ((analyticAt_const.sub analyticAt_snd).sub aSm).div analyticAt_fst (ha_ne x hx)
    unfold closedNumPair
    exact analyticAt_const.mul
      (((aRp.pow L).div aSp h5).sub ((analyticAt_const.mul (aRm.pow L)).div aSm h6))
  exact hana_k k x hx

def major (k : ℕ) := 8 / π * (((k:ℝ)+1) ^ 2)⁻¹
lemma summable_major : Summable major := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  simpa [major] using! hs.mul_left (8/π)

lemma pair_bound {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) {t₀ a : ℝ} (ht₀ : |t₀| ≤ π) (k : ℕ)
    (ha : (a:ℂ) ∈ closedBall (thresholdA p : ℂ) (π/4)) (ha0 : 0 < a) (ha1 : a ≤ π)
    {t : ℂ} (ht : t ∈ closedBall (t₀:ℂ) (π/4)) :
    ‖closedNumPair p L k (a,t)‖ ≤ (1/2:ℝ)^L * major k := by
    have hg := closed_polydisk_geom hp ht₀ k ha ht
    set ck := closedCenter p k
    set yp : ℂ := ck+t
    set ym : ℂ := ck-t
    have hdt : |t.re| ≤ 5 * Real.pi / 4 := by
      have h1 : ‖t - (t₀ : ℂ)‖ ≤ Real.pi / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using ht
      have h2 : |t.re - t₀| ≤ Real.pi / 4 := by
        have := Complex.abs_re_le_norm (t - (t₀ : ℂ)); simpa using this.trans h1
      have h3 : |t.re| ≤ |t.re - t₀| + |t₀| := by simpa using abs_add_le (t.re - t₀) t₀
      linarith
    have hck_eq : ck = (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi := by
      dsimp [ck]; unfold closedCenter; push_cast; ring
    have hbound_one : ∀ (y : ℂ), (k + 1 : ℝ) * Real.pi / 2 ≤ (closedS y (a:ℂ)).re →
        (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi - 5 * Real.pi / 4 ≤ y.re →
        ‖closedRho y (a:ℂ) ^ L / closedS y (a:ℂ)‖ ≤
          (1/2:ℝ)^L * (4 / π * (((k:ℝ)+1) ^ 2)⁻¹) := by
      intro y hSre hyre
      have hS_norm : (k + 1 : ℝ) * Real.pi / 2 ≤ ‖closedS y (a:ℂ)‖ :=
        hSre.trans (Complex.re_le_norm _)
      have hkp : 0 < (k + 1 : ℝ) * Real.pi := by positivity
      have hadd_re1 : ((p : ℝ) + 1) * Real.pi ≤ (y + closedS y (a:ℂ)).re := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [Complex.add_re]; nlinarith [Real.pi_pos]
      have hadd_re2 : (k + 1 : ℝ) * Real.pi ≤ (y + closedS y (a:ℂ)).re := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        rw [Complex.add_re]; nlinarith [Real.pi_pos]
      have hadd_norm1 : ((p : ℝ) + 1) * Real.pi ≤ ‖y + closedS y (a:ℂ)‖ :=
        hadd_re1.trans (Complex.re_le_norm _)
      have hadd_norm2 : (k + 1 : ℝ) * Real.pi ≤ ‖y + closedS y (a:ℂ)‖ :=
        hadd_re2.trans (Complex.re_le_norm _)
      have hrho_eq : closedRho y (a:ℂ) * (y + closedS y (a:ℂ)) = (a:ℂ) := by
        unfold closedRho
        have hx1 : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
        have hsq : (y - closedS y (a:ℂ)) * (y + closedS y (a:ℂ)) = (a:ℂ) ^ 2 := by
          linear_combination -closedS_sq y (a:ℂ)
        field_simp [hx1]
        exact hsq
      have hrho_norm : ‖closedRho y (a:ℂ)‖ * ‖y + closedS y (a:ℂ)‖ = ‖(a:ℂ)‖ := by
        rw [← norm_mul, hrho_eq]
      rw [Complex.norm_real,Real.norm_of_nonneg ha0.le] at hrho_norm
      have hh : ‖closedRho y a‖ ≤ 1/2 := by
        have h1 : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
        nlinarith [mul_le_mul_of_nonneg_left hadd_norm1 (norm_nonneg (closedRho y a)),Real.pi_pos,
          mul_le_mul_of_nonneg_right (show 2*π ≤ ((p:ℝ)+1)*π by nlinarith [Real.pi_pos]) (norm_nonneg (closedRho y a))]
      have hs : ‖closedRho y a‖ ≤ 1/(k+1:ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        apply le_of_mul_le_mul_right _ Real.pi_pos
        nlinarith [mul_le_mul_of_nonneg_left hadd_norm2 (norm_nonneg (closedRho y a))]
      have hv : ‖closedRho y a‖^L ≤ (1/2:ℝ)^L * 2/(k+1:ℝ) := by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hL
        rw [pow_add,pow_add,pow_one,pow_one]
        calc
          _ ≤ 1/(k+1:ℝ)*(1/2:ℝ)^n := by gcongr
          _ = _ := by ring
      rw [norm_div,norm_pow]
      exact (div_le_div₀ (by positivity) hv (by positivity) hS_norm).trans_eq (by field_simp; ring)
    have hyp_re : (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi - 5 * Real.pi / 4 ≤ yp.re := by
      have : yp.re = ck + t.re := by simp [yp]
      rw [this, hck_eq]; linarith [(abs_le.mp hdt).1]
    have hym_re : (p : ℝ) * Real.pi + 2 * (k + 1 : ℝ) * Real.pi - 5 * Real.pi / 4 ≤ ym.re := by
      have : ym.re = ck - t.re := by simp [ym]
      rw [this, hck_eq]; linarith [(abs_le.mp hdt).2]
    have hbp := hbound_one yp hg.2.2.1 hyp_re
    have hbm := hbound_one ym hg.2.2.2 hym_re
    unfold closedNumPair
    rw [norm_mul,norm_neg,norm_I,one_mul,mul_div_assoc,norm_sub_rev]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (add_le_add hbm hbp).trans_eq (by unfold major; ring)

def RN (a : ℝ) (L : ℕ) (t : ℝ) := Model.Nreg 1 L (a,t)
def RD (a t : ℝ) := Model.Dreg 1 (a,t)
lemma threshold_one : thresholdA 1 = π := by simp [thresholdA]
def size := ∑' k, major k
lemma size_nonneg : 0 ≤ size := tsum_nonneg fun _ => by unfold major; positivity

theorem RN_control {L : ℕ} (hL : 1 ≤ L) {a t : ℝ}
    (ha : |a-π| ≤ π/4) (ha1 : a ≤ π) (ht : |t| ≤ π) :
    ‖RN a L t‖ ≤ (1/2:ℝ)^L*size ∧ DifferentiableAt ℝ (RN a L) t ∧
      ‖deriv (RN a L) t‖ ≤ (1/2:ℝ)^L*size/(π/8) := by
  let f := fun k (z : ℂ) => closedNumPair 1 L k (a,z)
  let g := fun z => ∑' k, f k z
  have he : RN a L = fun t : ℝ => g t := by
    funext x; simp [RN,Model.Nreg,g,f]
  have hx : (a:ℂ) ∈ closedBall (thresholdA 1:ℂ) (π/4) := by
    simpa [threshold_one,mem_closedBall,dist_eq_norm,← ofReal_sub] using ha
  have ha0 : 0 < a := by linarith [(abs_le.mp ha).1,Real.pi_pos]
  have hr : 0 < π/8 := by positivity
  have hr' : π/8 < π/4 := by linarith [Real.pi_pos]
  have hb (k : ℕ) (w : ℂ) (hw : w ∈ ball (t:ℂ) (π/4)) :
      ‖f k w‖ ≤ (1/2:ℝ)^L*major k :=
    pair_bound le_rfl hL ht k hx ha0 ha1 (ball_subset_closedBall hw)
  have hs := summable_major.mul_left ((1/2:ℝ)^L)
  have hf (k : ℕ) : DifferentiableOn ℂ (f k) (ball (t:ℂ) (π/4)) := by
    intro w hw
    exact ((analytic_pair (L := L) le_rfl ht k _ ⟨hx,ball_subset_closedBall hw⟩).differentiableAt.comp
      (f := fun z : ℂ => ((a:ℂ),z)) w (by fun_prop)).differentiableWithinAt
  have hg : DifferentiableOn ℂ g (ball (t:ℂ) (π/4)) :=
    Complex.differentiableOn_tsum_of_summable_norm hs hf isOpen_ball hb
  have hu (w : ℂ) (hw : w ∈ ball (t:ℂ) (π/4)) : ‖g w‖ ≤ (1/2:ℝ)^L*size :=
    ((Summable.of_norm_bounded hs (fun k => hb k w hw)).hasSum.norm_le_of_bounded
      (summable_major.hasSum.mul_left _) (fun k => hb k w hw))
  have h0 := mem_ball_self (x := (t:ℂ)) (hr.trans hr')
  have hd := (hg.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.comp_ofReal
  rw [he,hd.deriv]
  refine ⟨hu _ h0,hd.differentiableAt,?_⟩
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · exact ⟨hg.mono (ball_subset_ball hr'.le),hg.continuousOn.mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'))⟩
  exact fun z hz => hu z (closedBall_subset_ball hr' (sphere_subset_closedBall hz))

lemma RD0 (a : ℝ) : RD a 0 = 1/2 := by simp [RD,Model.Dreg,closedDenPair]

lemma RD_control :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ e : ℝ, |e| ≤ r → ∀ t : ℝ, |t| ≤ π →
    ‖RD (π-e) t - 1/2‖ ≤ C*|t| ∧ DifferentiableAt ℝ (RD (π-e)) t ∧
      ‖deriv (RD (π-e)) t‖ ≤ C := by
  let f := fun p : Plane => RD (π-p.1) p.2
  have hc : ∀ t ∈ Icc (-π) π, ContDiffAt ℝ 2 f (0,t) := by
    intro t ht
    have hh := analyticAt_real_of_complex (analyticAt_Dreg (p := 1) le_rfl (abs_le.mpr ht))
    rw [threshold_one] at hh
    have hu := hh.contDiffAt (n := 2)
    apply ContDiffAt.comp (f := fun p : Plane => (π-p.1,p.2)) (g := fun q : Plane =>
      Model.Dreg 1 (q.1,q.2)) (0,t)
    · simpa using hu
    · fun_prop
  obtain ⟨r,hr,h⟩ := tube isCompact_Icc hc
  let S := Icc (-r) r ×ˢ Icc (-π) π
  have hd : ContinuousOn (fderiv ℝ f) S :=
    fun p hp => ((h p hp).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  refine ⟨r,|C|,hr,abs_nonneg _,fun e he t ht => ?_⟩
  have hm : (e,t) ∈ S := ⟨abs_le.mp he,abs_le.mp ht⟩
  have hu : (e,(0:ℝ)) ∈ S := ⟨hm.1,by constructor <;> linarith [Real.pi_pos]⟩
  have hx := (h _ hm).differentiableAt (by decide)
  have he' := hx.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t e).prodMk (hasDerivAt_id' t))
  have hy : HasDerivAt (RD (π-e)) (fderiv ℝ f (e,t) (0,1)) t := he'
  refine ⟨?_,hy.differentiableAt,?_⟩
  · have hh := ((convex_Icc ..).prod (convex_Icc ..)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (h p hp).differentiableAt (by decide)) hC hu hm
    simpa [f,RD0,Prod.norm_def] using hh.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  rw [hy.deriv]
  exact ((fderiv ℝ f (e,t)).le_opNorm (0,1)).trans
    (by simpa [Prod.norm_def] using (hC _ hm).trans (le_abs_self C))
