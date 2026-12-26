module
public import QuantumDetectionLean.EdgeChannels

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

open Variation
open scoped Real NNReal

lemma strip_ex {w : ℂ} (hw : |w.im| < 2*π) : ex w ≠ 0 := by
  by_cases h : w = 0
  · simp [h]
  intro e
  have he : exp w = 1 := by
    have := sub_smul_dslope exp 0 w
    change dslope exp 0 w = 0 at e
    simpa [e,sub_eq_zero] using this.symm
  obtain ⟨n,rfl⟩ := exp_eq_one_iff.mp he
  have hn : n ≠ 0 := by intro hh; subst n; simp at h
  have hn' : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  simp [abs_mul,abs_of_pos Real.pi_pos] at hw
  nlinarith [Real.pi_pos]

lemma strip_corr {w : ℂ} (hw : |w.im| < 2*π) : AnalyticAt ℂ corr w :=
  (((analyticAt_id.cexp).dslope 0).inv (strip_ex hw)).dslope 0

namespace Channels.Root
variable {P : Channels} (Z : P.Root)
def H (p : Plane) := (p.2:ℂ)*Z.r p.1 / (1-(p.2:ℂ)*Z.z p.1)
def argT (p : Plane) := -I*(p.1:ℂ)^2*Z.z p.1+I*p.2
def G (p : Plane) := I*Z.r p.1*corr (Z.argT p)
def errB (s t : ℝ) := Z.B s t - Z.r 0 * (s:ℂ)^2 / t

lemma rSmoothR (t : ℝ) : ContDiffAt ℝ 2 (fun p : Plane => Z.r p.1) (0,t) := by
  apply ContDiffAt.comp (f := fun p : Plane => (p.1:ℂ)) (g := Z.r)
  · simp; exact (Z.rsmooth.of_le (by decide : (2:WithTop ℕ∞) ≤ 3)).restrict_scalars ℝ
  exact liftR contDiffAt_fst

lemma zSmoothR (t : ℝ) : ContDiffAt ℝ 2 (fun p : Plane => Z.z p.1) (0,t) := by
  apply ContDiffAt.comp (f := fun p : Plane => (p.1:ℂ)) (g := Z.z)
  · simp; exact Z.az.contDiffAt.restrict_scalars ℝ
  exact liftR contDiffAt_fst

lemma smoothH (t : ℝ) : ContDiffAt ℝ 2 Z.H (0,t) := by
  unfold H
  exact divN ((liftR contDiffAt_snd).mul (Z.rSmoothR t))
    (contDiffAt_const.sub ((liftR contDiffAt_snd).mul (Z.zSmoothR t))) (by simp [Z.z0])

lemma smoothG (t : ℝ) (ht : t ∈ Icc (-π) π) : ContDiffAt ℝ 2 Z.G (0,t) := by
  have h : ContDiffAt ℝ 2 Z.argT (0,t) :=
    ((contDiffAt_const.mul ((liftR contDiffAt_fst).pow 2)).mul (Z.zSmoothR t)).add
      (contDiffAt_const.mul (liftR contDiffAt_snd))
  have hs : |(Z.argT (0,t)).im| < 2*π := by
    simpa [argT] using (abs_le.mpr ht).trans_lt (by linarith [Real.pi_pos] : π < 2*π)
  exact (contDiffAt_const.mul (Z.rSmoothR t)).mul
    (((strip_corr hs).contDiffAt.restrict_scalars ℝ).comp _ h)

lemma pole_split {s t : ℝ} (ht : t ≠ 0) (hn : Z.argT (s,t) ≠ 0)
    (_he : ex (Z.argT (s,t)) ≠ 0) :
    Z.errB s t = diff Z.H s (s^2/t) + (s:ℂ)^2*Z.G (s,t) := by
  let a := Z.argT (s,t)
  have e : a * ex a = exp a - 1 := by simpa [ex] using sub_smul_dslope exp 0 a
  have ec : a * corr a = (ex a)⁻¹ - 1 := by
    simpa [corr] using sub_smul_dslope (fun x => (ex x)⁻¹) 0 a
  have h1 : Z.B s t = I*(s:ℂ)^2*Z.r s / a + (s:ℂ)^2*Z.G (s,t) := by
    change I*(s:ℂ)^2*Z.r s / (exp a - 1) = _ + (s:ℂ)^2*(I*Z.r s*corr a)
    change a ≠ 0 at hn
    rw [← e,div_mul_eq_div_div,div_eq_mul_inv _ (ex a),← eq_sub_iff_add_eq.mp ec]
    field_simp
    ring
  have ht' := ofReal_ne_zero.mpr ht
  have hx : 1-↑(s^2/t : ℝ)*Z.z s ≠ 0 := by
    intro hx
    apply hn
    unfold argT
    push_cast at hx
    field_simp at hx
    dsimp
    linear_combination I*hx
  rw [errB,h1,diff,H,H]
  simp only [ofReal_zero,Z.z0,mul_zero,sub_zero,div_one]
  rw [add_sub_right_comm]
  congr 1
  unfold a argT
  dsimp
  push_cast at hx ⊢
  field_simp
  ring

lemma err_local {s : ℝ} (hs : (Z.alpha s : ℂ) = -I*(s:ℂ)^2*Z.z s)
    (hp : 0 < Z.alpha s) {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ π) :
    Z.errB s =ᶠ[𝓝 t] (fun u => diff Z.H s (s^2/u)+(s:ℂ)^2*Z.G (s,u)) := by
  filter_upwards [eventually_ne_nhds ht,continuous_abs.continuousAt.eventually
    (Iio_mem_nhds (ht'.trans_lt (by linarith [Real.pi_pos] : π < 2*π)))] with u hu hb
  have ha : Z.argT (s,u) = (Z.alpha s:ℂ)+I*u := by rw [argT,hs]
  apply Z.pole_split hu
  · intro e; have he := congrArg Complex.re e; simp [ha] at he; exact hp.ne' he
  · apply strip_ex; simpa [ha] using hb

lemma boundedG : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ t : ℝ, |t| ≤ π →
    DifferentiableAt ℝ (fun u => Z.G (s,u)) t ∧ ‖Z.G (s,t)‖ ≤ C ∧
    ‖deriv (fun u => Z.G (s,u)) t‖ ≤ C := by
  obtain ⟨r,hr,h⟩ := tube isCompact_Icc Z.smoothG
  let U := Icc (-r) r ×ˢ Icc (-π) π
  have hk : IsCompact U := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := Z.G)
    (fun p hp => (h p hp).continuousAt.continuousWithinAt)
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ Z.G)
    (fun p hp => ((h p hp).continuousAt_fderiv (by decide)).continuousWithinAt)
  refine ⟨max 0 (max B A),le_max_left ..,?_⟩
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos hr) hr] with s hs t ht
  have hv : (s,t) ∈ U := ⟨hs,abs_le.mp ht⟩
  have hd := ((h _ hv).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const _ s).prodMk (hasDerivAt_id' t)) rfl
  refine ⟨hd.differentiableAt,(hB _ hv).trans (by simp),?_⟩
  simp only [Function.comp_def] at hd
  rw [hd.deriv]
  refine ((fderiv ℝ Z.G (s,t)).le_opNorm (0,1)).trans ?_
  simpa [Prod.norm_def] using (hA _ hv).trans (show A ≤ max 0 (max B A) by simp)

theorem pole_rates : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ t : ℝ, 2*s^2 ≤ |t| → |t| ≤ π →
    DifferentiableAt ℝ (Z.errB s) t ∧
    ‖Z.errB s t‖ ≤ C*(s*s^2/|t| + s^2) ∧
    ‖deriv (Z.errB s) t‖ ≤ C*(s*s^2/t^2 + s^2) := by
  obtain ⟨r,B,hr,hB⟩ := compact_C1 (a := -(1/2)) (b := 1/2) (fun v _ => Z.smoothH v)
  obtain ⟨A,hA,hg⟩ := Z.boundedG
  refine ⟨B+A,by positivity,?_⟩
  filter_upwards [Z.height,nhdsWithin_le_nhds hg,nhdsWithin_le_nhds
    (Iio_mem_nhds hr),self_mem_nhdsWithin] with s h g hs hp t ht ht'
  change 0 < s at hp
  have hn : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) ht)
  let k := s^2/t
  have hk : k ∈ Icc (-(1/2)) (1/2) := by
    apply abs_le.mp
    rw [abs_div,abs_of_nonneg (sq_nonneg _),div_le_iff₀ (abs_pos.mpr hn)]; linarith
  have hb := hB s (by rw [abs_of_pos hp]; exact le_of_lt hs)
  have hl : LipschitzOnWith (B*‖s‖₊) (diff Z.H s) (Icc (-(1/2)) (1/2)) :=
    (convex_Icc ..).lipschitzOnWith_of_nnNorm_deriv_le (fun v hv => (hb v hv).1)
      (fun v hv => by rw [← NNReal.coe_le_coe]; exact (hb v hv).2.2)
  have hsup := hl.dist_le_mul _ hk 0 (by norm_num)
  have h0 : diff Z.H s 0 = 0 := by simp [diff,H]
  simp only [h0,dist_zero_right,NNReal.coe_mul,coe_nnNorm,Real.norm_eq_abs,abs_of_pos hp,k,
    abs_div,abs_of_nonneg (sq_nonneg s)] at hsup
  obtain ⟨hg',gv,gd⟩ := g t ht'
  have e := Z.err_local h.2.2 h.2.1 hn ht'
  have dk : HasDerivAt (fun u => s^2/u) (-s^2/t^2) t := by
    simpa [Pi.div_def] using (hasDerivAt_const t (s^2)).div (hasDerivAt_id' t) hn
  have ed := (((hb k hk).1.hasDerivAt.scomp_of_eq t dk rfl).add (hg'.hasDerivAt.const_mul ((s:ℂ)^2))).congr_of_eventuallyEq e
  refine ⟨ed.differentiableAt,?_,?_⟩
  · rw [e.eq_of_nhds]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (add_le_add hsup (mul_le_mul_of_nonneg_left gv (sq_nonneg _))).trans ?_
    rw [add_mul]
    have h1 : 0 ≤ A*(s*s^2/|t|) := by positivity
    have h2 : 0 ≤ (B:ℝ)*s^2 := by positivity
    linear_combination h1+h2
  · rw [ed.deriv]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
      abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    have hb' := (hb k hk).2.2
    rw [abs_of_pos hp] at hb'
    refine (add_le_add (mul_le_mul_of_nonneg_left hb' (by positivity))
      (mul_le_mul_of_nonneg_left gd (sq_nonneg _))).trans ?_
    have h1 : 0 ≤ A*(s*s^2/t^2) := by positivity
    have h2 : 0 ≤ (B:ℝ)*s^2 := by positivity
    linear_combination h1+h2
