module
public import QuantumDetectionLean.Glue.Circle
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
include hp hL

lemma arc_rates {τ : ℝ} (ht : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x^2 ≤ π →
    x * ‖deriv (boundary p L 0) (τ*x^2)‖ ≤ C ∧
    x^3 * ‖deriv (deriv (boundary p L 0)) (τ*x^2)‖ ≤ C := by
  let f := arc p L hp hL τ
  let F := boundary p L 0
  have hd : ContinuousOn (deriv f) (Icc 0 (√π)) := fun x hx =>
    ((arc_smooth hp hL ht hx).derivWithin (m := 1) (by decide)).continuousAt.continuousWithinAt
  have he : ContinuousOn (deriv (deriv f)) (Icc 0 (√π)) := fun x hx =>
    (((arc_smooth hp hL ht hx).derivWithin (m := 1) (by decide)).derivWithin
      (m := 0) (by decide)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine ⟨|B| + √π * |D|,by positivity,?_⟩
  intro x hx hx'
  have hm : x ∈ Icc 0 (√π) := ⟨hx.le,(Real.le_sqrt hx.le Real.pi_pos.le).mpr hx'⟩
  let g := fun y : ℝ => τ*y^2
  have hg (y : ℝ) : HasDerivAt g (2*τ*y) y := by
    simpa [g,mul_assoc,mul_left_comm,mul_comm] using ((hasDerivAt_id' y).pow 2).const_mul τ
  have hfx : ContDiffAt ℝ 2 F (g x) := by
    have eq : |g x| = x^2 := by simp [g,abs_mul,ht]
    exact critical_smooth hp hL (by rw [eq]; positivity) (by rwa [eq])
  have hdg : deriv f =ᶠ[𝓝 x] fun y => (2*τ*y) • deriv F (g y) := by
    filter_upwards [lt_mem_nhds hx,(hg x).continuousAt.eventually
      (hfx.eventually (by decide))] with y hy hh
    have eq : f =ᶠ[𝓝 y] F ∘ g := by
      filter_upwards [lt_mem_nhds hy] with z hz using ite_eq_right (not_lt.mpr hz.le)
    exact eq.deriv_eq.trans (((hh.differentiableAt (by decide)).hasDerivAt.scomp y (hg y)).deriv)
  have h2 := ((hfx.derivWithin (m := 1) (by decide)).differentiableAt
    (by decide)).hasDerivAt.scomp x (hg x)
  have hmul := (((hasDerivAt_id' x).const_mul (2*τ)).smul h2).deriv
  have hb := hB x hm
  rw [hdg.eq_of_nhds,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,ht,abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  have hdn := hD x hm
  rw [hdg.deriv_eq] at hdn
  change ‖deriv ((fun y => 2 * τ * y) • deriv F ∘ g) x‖ ≤ D at hdn
  rw [hmul] at hdn
  have hh : ‖(2*τ*x) • ((2*τ*x) • deriv (deriv F) (g x))‖ ≤ D + ‖(2*τ*1) • deriv F (g x)‖ := by
    refine le_trans ?_ (add_le_add hdn le_rfl)
    exact le_trans (le_of_eq (congrArg norm (add_sub_cancel_right _ ((2*τ*1) • deriv F (g x))).symm)) (norm_sub_le _ _)
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,ht,abs_of_pos hx,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have hxd := mul_le_mul hm.2 (le_abs_self D) (by linarith [norm_nonneg (deriv (deriv f) x),hD x hm]) (Real.sqrt_nonneg _)
  change x * ‖deriv F (g x)‖ ≤ _ ∧ x^3 * ‖deriv (deriv F) (g x)‖ ≤ _
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh hx.le,le_abs_self B,abs_nonneg B,
    mul_nonneg (Real.sqrt_nonneg π) (abs_nonneg D)]

theorem critical_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖amp p L 0 n‖ ≤ C / (↑n * √(n:ℝ)) := by
  let F := boundary p L 0
  let S : Finset ℝ := {0}
  have hS : S.Nonempty := ⟨0,by simp [S]⟩
  have ha : 0 < thresholdA p + 0 := by simpa using thresholdA_pos hp
  have hc : Continuous (wrap F) := wrap_cont (ends p hL ha (by simpa using Real.pi_pos))
    (critical_reg hp hL).1
  obtain ⟨A,hA,hp'⟩ := arc_rates hp hL (by simp : |(1:ℝ)|=1)
  obtain ⟨B,hB,hm'⟩ := arc_rates hp hL (by norm_num : |(-1:ℝ)|=1)
  have hd (t : ℝ) (ht : t ∈ Ioo (-π) π) (hn : t ∉ S) : ContDiffAt ℝ 2 (wrap F) t :=
    (critical_smooth hp hL (abs_pos.mpr (by simpa [S] using hn))
      (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)).congr_of_eventuallyEq (wrap_germ F ht)
  have hpow (r : ℝ) (hr : 0 < r) : r ^ (3/2:ℝ) = r * √r := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one,Real.sqrt_eq_rpow]

  have bd (t : ℝ) (ht : t ∈ Ioo (-π) π) (hn : t ∉ S) :
      ‖deriv (wrap F) t‖ ≤ (A+B) * (edgeDist S hS t) ^ (-(1/2:ℝ)) ∧
      ‖deriv (deriv (wrap F)) t‖ ≤ (A+B) * (edgeDist S hS t) ^ (-(3/2:ℝ)) := by
    have hu : 0 < |t| := abs_pos.mpr (by simpa [S] using hn)
    have ht' := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    have hy := Real.sqrt_pos.mpr hu
    have hv := Real.sq_sqrt hu.le
    have he : edgeDist S hS t = |t| := by simp [S,edgeDist]
    rw [(wrap_germ F ht).deriv_eq,(wrap_germ F ht).deriv.deriv_eq,he,
      Real.rpow_neg hu.le,Real.rpow_neg hu.le,← Real.sqrt_eq_rpow,hpow _ hu,
      ← div_eq_mul_inv,← div_eq_mul_inv,le_div_iff₀ hy,le_div_iff₀ (mul_pos hu hy)]
    have hp1 := hp' _ hy (hv.trans_le ht')
    have hm1 := hm' _ hy (hv.trans_le ht')
    simp only [pow_succ _ 2,hv,one_mul,neg_one_mul] at hp1 hm1
    change ‖deriv (boundary p L 0) t‖ * _ ≤ _ ∧ ‖deriv (deriv (boundary p L 0)) t‖ * _ ≤ _
    rcases le_total 0 t with hh|hh
    · rw [abs_of_nonneg hh] at hp1 ⊢
      constructor <;> nlinarith [hp1.1,hp1.2]
    · rw [abs_of_nonpos hh,neg_neg] at hm1
      rw [abs_of_nonpos hh]
      constructor <;> nlinarith [hm1.1,hm1.2]
  obtain ⟨C,hC⟩ := critical_fourierCoeff_decay (add_nonneg hA hB) S hS (wrap_periodic F)
    hc.continuousOn (fun t ht hn => (hd t ht hn).differentiableAt (by decide))
    (fun t ht hn => ((hd t ht hn).derivWithin (m := 1) (by decide)).differentiableAt (by decide))
    (fun t ht hn => (bd t ht hn).1) (fun t ht hn => (bd t ht hn).2)
  refine ⟨|C|,abs_nonneg _,fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := hC n hn
  unfold F at he
  rw [coeff_wrap,boundary_coeff p hL ha,modes,ite_eq_left (by omega),Int.toNat_natCast,
    Real.rpow_neg hn'.le,hpow _ hn',← div_eq_mul_inv] at he
  exact he.trans (by gcongr; exact le_abs_self _)
