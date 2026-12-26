module
public import QuantumDetectionLean.Away
public import QuantumDetectionLean.Tail

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology ComplexConjugate ContDiff Real NNReal
namespace QD
set_option maxHeartbeats 1000000

open Variation

/-- Real-variable shape function on `[-1, 1]`. -/
def realShape (u : ℝ) : ℂ := ((u / (1 + √(1 - u^2)) : ℝ) : ℂ)

lemma realShape_eq_shape {u : ℝ} (hu : |u| < 1) :
    realShape u = shape (u : ℂ) := by
  have h1 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h2 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hsq : ∀ x : ℝ, 0 ≤ x → rt (x : ℂ) = (√x : ℂ) := by
    intro x hx
    unfold rt
    rw [show (2⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hx, ← Real.sqrt_eq_rpow]
  have hp1 : rt (1 + (u : ℂ)) = (√(1 + u) : ℂ) := by
    simpa [ofReal_add, ofReal_one] using hsq (1 + u) h1.le
  have hp2 : rt (1 - (u : ℂ)) = (√(1 - u) : ℂ) := by
    simpa [ofReal_sub, ofReal_one] using hsq (1 - u) h2.le
  unfold realShape shape
  rw [hp1, hp2, ← ofReal_mul, ← Real.sqrt_mul h1.le]
  have hprod : (1 + u) * (1 - u) = 1 - u^2 := by ring
  rw [hprod]
  push_cast
  rfl

namespace Channels
variable (P : Channels)

/-- Right-side scaled quotient in `(s, u)` near `u = 0`, where both colliding channels are open. -/
def rightXPos (p : Plane) := √((1 - p.2) * (2 * P.A + p.1^2 * (1 + p.2)))
def rightXNeg (p : Plane) := √((1 + p.2) * (2 * P.A + p.1^2 * (1 - p.2)))
def rightReg (p : Plane) : Pair := ((P.A + p.1^2 : ℝ), (p.1^2 * p.2 : ℝ))
def rightPhasePos (p : Plane) : ℂ :=
  ((P.A + p.1^2 * p.2 : ℝ) + I * p.1 * P.rightXPos p) / (P.A + p.1^2 : ℝ)
def rightPhaseNeg (p : Plane) : ℂ :=
  ((-P.A + p.1^2 * p.2 : ℝ) + I * p.1 * P.rightXNeg p) / (P.A + p.1^2 : ℝ)

def rightCore (p : Plane) : ℂ :=
  let m := (p.1 * P.rightXPos p * P.rightXNeg p : ℝ)
  (m * P.Nreg (P.rightReg p) +
    (P.rightXNeg p : ℂ) * P.rightPhasePos p ^ P.L +
    (P.rightXPos p : ℂ) * P.rightPhaseNeg p ^ P.L) /
  (m * P.Dreg (P.rightReg p) + (P.rightXNeg p : ℂ) + (P.rightXPos p : ℂ))

lemma rightCore_zero {u : ℝ} (hu : |u| < 1) :
    P.rightCore (0, u) = 1 - P.o + P.o * realShape u := by
  have ha := P.pos
  have h1 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h2 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hxp : P.rightXPos (0, u) = √(1 - u) * √(2 * P.A) := by
    simp [rightXPos, Real.sqrt_mul h2.le]
  have hxn : P.rightXNeg (0, u) = √(1 + u) * √(2 * P.A) := by
    simp [rightXNeg, Real.sqrt_mul h1.le]
  have hp1 : P.rightPhasePos (0, u) = 1 := by
    simp [rightPhasePos, ha.ne']
  have hp2 : P.rightPhaseNeg (0, u) = -1 := by
    simp [rightPhaseNeg, ha.ne']
  have hden : √(1 + u) + √(1 - u) ≠ 0 := by positivity
  have hA : √(2 * P.A) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrat : (√(1 + u) - √(1 - u)) / (√(1 + u) + √(1 - u)) = u / (1 + √(1 - u^2)) := by
    have hden2 : 1 + √(1 - u^2) ≠ 0 := by positivity
    rw [div_eq_div_iff hden hden2]
    have hmul : √(1 + u) * √(1 - u) = √(1 - u^2) := by
      rw [← Real.sqrt_mul h1.le]; ring_nf
    have hsq1 : √(1 + u) ^ 2 = 1 + u := Real.sq_sqrt h1.le
    have hsq2 : √(1 - u) ^ 2 = 1 - u := Real.sq_sqrt h2.le
    rw [← hmul]
    linear_combination √(1 - u) * hsq1 - √(1 + u) * hsq2
  unfold rightCore
  simp only [hp1, hp2, one_pow, mul_one, zero_mul, ofReal_zero, zero_add, hxp, hxn]
  change ((√(1 + u) * √(2 * P.A) : ℝ) + (√(1 - u) * √(2 * P.A) : ℝ) * P.σ) /
    ((√(1 + u) * √(2 * P.A) : ℝ) + (√(1 - u) * √(2 * P.A) : ℝ)) = _
  rw [P.sign, realShape, ← hrat]
  have hdenC : (√(1 + u) : ℂ) + (√(1 - u) : ℂ) ≠ 0 := by
    rw [← ofReal_add]; exact ofReal_ne_zero.mpr hden
  have hAC : (√(2 * P.A) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA
  push_cast
  field_simp [hdenC, hAC]
  ring

lemma rightCore_smooth {u : ℝ} (hu : |u| < 1) :
    ContDiffAt ℝ 2 P.rightCore (0, u) := by
  have ha := P.pos
  have h1 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h2 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hxp : ContDiffAt ℝ 2 P.rightXPos (0, u) := by
    unfold rightXPos
    apply ContDiffAt.sqrt (by fun_prop)
    simp only [pow_two, zero_mul, add_zero]
    positivity
  have hxn : ContDiffAt ℝ 2 P.rightXNeg (0, u) := by
    unfold rightXNeg
    apply ContDiffAt.sqrt (by fun_prop)
    simp only [pow_two, zero_mul, add_zero]
    positivity
  have hreg : ContDiffAt ℝ 2 P.rightReg (0, u) := by
    unfold rightReg
    exact (liftR (by fun_prop)).prodMk (liftR (by fun_prop))
  have hd : ContDiffAt ℝ 2 (P.Dreg ∘ P.rightReg) (0, u) := by
    apply ContDiffAt.comp _ _ hreg
    simp [rightReg]
    exact P.ad.contDiffAt.restrict_scalars ℝ
  have hn : ContDiffAt ℝ 2 (P.Nreg ∘ P.rightReg) (0, u) := by
    apply ContDiffAt.comp _ _ hreg
    simp [rightReg]
    exact P.an.contDiffAt.restrict_scalars ℝ
  have hba : ContDiffAt ℝ 2 (fun p : Plane => ((P.A + p.1^2 : ℝ) : ℂ)) (0, u) :=
    liftR (by fun_prop)
  have hba0 : ((P.A + (0 : ℝ)^2 : ℝ) : ℂ) ≠ 0 := by simp [ha.ne']
  have hpp : ContDiffAt ℝ 2 P.rightPhasePos (0, u) := by
    unfold rightPhasePos
    exact divN ((liftR (by fun_prop)).add ((contDiffAt_const.mul (liftR contDiffAt_fst)).mul (liftR hxp)))
      hba hba0
  have hpn : ContDiffAt ℝ 2 P.rightPhaseNeg (0, u) := by
    unfold rightPhaseNeg
    exact divN ((liftR (by fun_prop)).add ((contDiffAt_const.mul (liftR contDiffAt_fst)).mul (liftR hxn)))
      hba hba0
  simp only [Function.comp_def] at hd hn
  unfold rightCore
  dsimp only
  apply divN
  · fun_prop
  · fun_prop
  · simp only [zero_mul, ofReal_zero, zero_add]
    have hpos : 0 < P.rightXNeg (0, u) + P.rightXPos (0, u) := by
      unfold rightXNeg rightXPos
      simp only [pow_two, zero_mul, add_zero]
      positivity
    rw [← ofReal_add]
    exact ofReal_ne_zero.mpr hpos.ne'

theorem rightCore_C1 {ρ₀ : ℝ} (hρ : ρ₀ < 1) :
    ∃ r : ℝ, ∃ C : ℝ≥0, 0 < r ∧ ∀ s : ℝ, |s| ≤ r →
      ∀ u ∈ Icc (-ρ₀) ρ₀,
        DifferentiableAt ℝ (diff P.rightCore s) u ∧
        ‖diff P.rightCore s u‖ ≤ C * |s| ∧
        ‖deriv (diff P.rightCore s) u‖ ≤ C * |s| := by
  apply compact_C1
  intro u hu
  exact P.rightCore_smooth (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- Inner critical-function difference `F₀(τ r) - F₀(0)` for `r ∈ [0, 2 s²]`. -/
theorem critical_inner (τ : ℝ) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ s : ℝ, 0 < s → √2 * s ≤ r₀ →
      (∀ r ∈ Icc 0 (2 * s^2), ‖P.J τ (√r, 0) - P.J τ (0, 0)‖ ≤ C * s) ∧
      (∀ r ∈ Ioo 0 (2 * s^2), DifferentiableAt ℝ (fun u => P.J τ (√u, 0)) r) ∧
      IntervalIntegrable (fun r => ‖deriv (fun u => P.J τ (√u, 0)) r‖) volume 0 (2 * s^2) ∧
      (∫ r in (0 : ℝ)..(2 * s^2), ‖deriv (fun u => P.J τ (√u, 0)) r‖) ≤ C * s := by
  obtain ⟨r, hr, hU⟩ := tube isCompact_Icc (P.J_smooth τ)
  let f : ℝ → ℂ := fun v => P.J τ (v, 0)
  have hf : ∀ v ∈ Icc (0 : ℝ) r, ContDiffAt ℝ 2 f v := by
    intro v hv
    have hv' : (v, (0 : ℝ)) ∈ Icc (-r) r ×ˢ Icc (-(1/2) : ℝ) (1/2) :=
      ⟨⟨by linarith [hv.1], hv.2⟩, by norm_num⟩
    exact (hU _ hv').comp v (contDiffAt_id.prodMk contDiffAt_const)
  have hlip : ∃ B : ℝ≥0, ∀ v ∈ Icc (0 : ℝ) r, DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ B := by
    have hcont : ContinuousOn (fun v => fderiv ℝ f v) (Icc 0 r) :=
      fun v hv => ((hf v hv).continuousAt_fderiv (by decide)).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨⟨max 0 M, le_max_left ..⟩, fun v hv => ⟨(hf v hv).differentiableAt (by decide), ?_⟩⟩
    have hnorm : ‖deriv f v‖ ≤ ‖fderiv ℝ f v‖ := by
      rw [((hf v hv).differentiableAt (by decide)).hasFDerivAt.hasDerivAt.deriv]
      simpa using (fderiv ℝ f v).le_opNorm (1 : ℝ)
    exact hnorm.trans ((hM v hv).trans (le_max_right ..))
  obtain ⟨B, hB⟩ := hlip
  refine ⟨r, √2 * B, hr, by positivity, ?_⟩
  intro s hs hsr
  have hb0 : 0 ≤ √2 * s := by positivity
  have hsq : (√2 * s)^2 = 2 * s^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hB' : ∀ v ∈ Icc 0 (√2 * s), DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ (B : ℝ) :=
    fun v hv => hB v ⟨hv.1, hv.2.trans hsr⟩
  obtain ⟨hi, hint⟩ := sqrt_integral hb0 hB'
  rw [hsq] at hi hint
  refine ⟨?_, ?_, hi, ?_⟩
  · intro u hu
    have hvu : √u ∈ Icc 0 (√2 * s) := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [← Real.sqrt_sq hb0, hsq]
      exact Real.sqrt_le_sqrt hu.2
    have hlipf : LipschitzOnWith B f (Icc 0 (√2 * s)) :=
      (convex_Icc ..).lipschitzOnWith_of_nnNorm_deriv_le (fun v hv => (hB' v hv).1)
        (fun v hv => by rw [← NNReal.coe_le_coe]; exact (hB' v hv).2)
    have hdist := hlipf.dist_le_mul (√u) hvu 0 (left_mem_Icc.mpr hb0)
    rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hdist
    calc ‖f (√u) - f 0‖ ≤ (B : ℝ) * √u := hdist
      _ ≤ (B : ℝ) * (√2 * s) := by gcongr; exact hvu.2
      _ = √2 * B * s := by ring
  · intro u hu
    have hvu : √u ∈ Icc 0 (√2 * s) := by
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [← Real.sqrt_sq hb0, hsq]
      exact Real.sqrt_le_sqrt hu.2.le
    exact ((hB' (√u) hvu).1.hasDerivAt.scomp_of_eq u (Real.hasDerivAt_sqrt hu.1.ne') rfl).differentiableAt
  · linarith

namespace Root
variable {P : Channels} (Z : P.Root)

/-- On the inner annulus `ρ₀ ≤ |u| ≤ 2`, `B(s² u) - r₀/u` and its `u`-derivative are `O(s)`. -/
theorem pole_inner_C1 {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u : ℝ, ρ₀ ≤ |u| → |u| ≤ 2 →
      DifferentiableAt ℝ (fun v : ℝ => Z.errB s (s^2 * v)) u ∧
      ‖Z.errB s (s^2 * u)‖ ≤ C * s ∧
      ‖deriv (fun v : ℝ => Z.errB s (s^2 * v)) u‖ ≤ C * s := by
  obtain ⟨r, B, hr, hB⟩ := compact_C1 (a := -(1/ρ₀)) (b := 1/ρ₀) (fun v _ => Z.smoothH v)
  obtain ⟨A, hA, hg⟩ := Z.boundedG
  let C : ℝ := (B : ℝ) * (1 + 1 / ρ₀^2) + A
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [Z.height, nhdsWithin_le_nhds hg, nhdsWithin_le_nhds (Iio_mem_nhds hr),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with s h g hs hs1 hp u hu1 hu2
  change 0 < s at hp
  change s < r at hs
  change s < 1 at hs1
  have hu0 : u ≠ 0 := abs_pos.mp (hρ.trans_le hu1)
  have ht0 : s^2 * u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne') hu0
  have htpi : |s^2 * u| ≤ π := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    have hpi := Real.pi_gt_three
    have hs2 : s^2 ≤ 1 := by nlinarith
    nlinarith
  have hinv : 1 / u ∈ Icc (-(1 / ρ₀)) (1 / ρ₀) := by
    apply abs_le.mp
    rw [abs_div, abs_one]
    exact one_div_le_one_div_of_le hρ hu1
  have hb := hB s (by rw [abs_of_pos hp]; exact hs.le)
  have hb_pt := hb (1 / u) hinv
  rw [abs_of_pos hp] at hb_pt
  obtain ⟨hg', gv, gd⟩ := g (s^2 * u) htpi
  have eloc := Z.err_local h.2.2 h.2.1 ht0 htpi
  have hcont : ContinuousAt (fun v : ℝ => s^2 * v) u := by fun_prop
  have e_u : (fun v : ℝ => Z.errB s (s^2 * v)) =ᶠ[𝓝 u]
      (fun v : ℝ => diff Z.H s (1 / v) + (s : ℂ)^2 * Z.G (s, s^2 * v)) := by
    filter_upwards [hcont.tendsto.eventually eloc, eventually_ne_nhds hu0] with v hv hv0
    have hsimp : s^2 / (s^2 * v) = 1 / v := by field_simp [hp.ne', hv0]
    simpa [hsimp] using hv
  have dinv : HasDerivAt (fun v : ℝ => 1 / v) (-1 / u^2) u := by
    simpa [Pi.div_def] using (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id' u) hu0
  have dmul : HasDerivAt (fun v : ℝ => s^2 * v) (s^2) u := by
    simpa using (hasDerivAt_id' u).const_mul (s^2)
  have hd_u := ((hb_pt.1.hasDerivAt.scomp_of_eq u dinv rfl).add
    ((hg'.hasDerivAt.scomp_of_eq u dmul rfl).const_mul ((s : ℂ)^2))).congr_of_eventuallyEq e_u
  have hs2le : s^2 ≤ s := by nlinarith
  have hs4le : s^4 ≤ s := by nlinarith [sq_nonneg s]
  refine ⟨hd_u.differentiableAt, ?_, ?_⟩
  · rw [e_u.eq_of_nhds]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    have h1 : ‖diff Z.H s (1 / u)‖ ≤ (B : ℝ) * s := hb_pt.2.1
    have h2 : s^2 * ‖Z.G (s, s^2 * u)‖ ≤ A * s := by nlinarith [norm_nonneg (Z.G (s, s^2 * u))]
    have h3 : 0 ≤ (B : ℝ) * (1 / ρ₀^2) * s := by positivity
    unfold C
    linarith
  · rw [hd_u.deriv]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, norm_mul, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
      abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg s)]
    have hu_sq : ρ₀^2 ≤ u^2 := by
      have := mul_self_le_mul_self hρ.le hu1
      simpa [sq, abs_mul_abs_self] using this
    have hinv2 : 1 / u^2 ≤ 1 / ρ₀^2 := one_div_le_one_div_of_le (sq_pos_of_pos hρ) hu_sq
    have h1 : (1 / u^2) * ‖deriv (diff Z.H s) (1 / u)‖ ≤ (B : ℝ) * (1 / ρ₀^2) * s := by
      calc (1 / u^2) * ‖deriv (diff Z.H s) (1 / u)‖
          ≤ (1 / ρ₀^2) * ((B : ℝ) * s) := by gcongr; exact hb_pt.2.2
        _ = (B : ℝ) * (1 / ρ₀^2) * s := by ring
    have h2 : s^2 * (s^2 * ‖deriv (fun y => Z.G (s, y)) (s^2 * u)‖) ≤ A * s := by
      have : s^2 * (s^2 * ‖deriv (fun y => Z.G (s, y)) (s^2 * u)‖) =
          s^4 * ‖deriv (fun y => Z.G (s, y)) (s^2 * u)‖ := by ring
      rw [this]
      nlinarith [norm_nonneg (deriv (fun y => Z.G (s, y)) (s^2 * u))]
    have h3 : 0 ≤ (B : ℝ) * s := by positivity
    unfold C
    linarith

end Root
end Channels

namespace Periodization

/-- On the separated region `t ∈ [t₀, π]`, the central term `g(τ t / e) = tailShape (e / (τ t))`
has `C¹` norm `O(|e|)`. -/
theorem center_away {t₀ τ : ℝ} (ht₀ : 0 < t₀) (hτ : |τ| = 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ e : ℝ, |e| ≤ r → ∀ t ∈ Icc t₀ π,
      DifferentiableAt ℝ (fun y => tailShape (e / (τ * y))) t ∧
      ‖tailShape (e / (τ * t))‖ ≤ C * |e| ∧
      ‖deriv (fun y => tailShape (e / (τ * y))) t‖ ≤ C * |e| := by
  have hts : ∀ z ∈ Icc (-(1/2) : ℝ) (1/2), ContDiffAt ℝ 1 tailShape z := by
    intro z hz
    have h1 : 1 - z^2 ≠ 0 := by nlinarith [hz.1, hz.2]
    unfold tailShape
    exact (ofRealCLM.contDiff.contDiffAt).add
      (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp _
        (contDiffAt_const.sub ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1))))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun z => fderiv ℝ tailShape z)
    (fun z hz => ((hts z hz).continuousAt_fderiv (by decide)).continuousWithinAt)
  let B : ℝ := max 0 M
  have hB : 0 ≤ B := le_max_left ..
  refine ⟨t₀ / 2, B * (1 / t₀ + 1 / t₀^2), by positivity, by positivity, ?_⟩
  intro e he t ht
  have htpos : 0 < t := ht₀.trans_le ht.1
  have hτ0 : τ ≠ 0 := abs_pos.mp (by linarith)
  have htz : |e / (τ * t)| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, hτ, one_mul, abs_of_pos htpos, div_le_iff₀ htpos]
    linarith [ht.1]
  have hts_lip : LipschitzOnWith (Real.toNNReal B) tailShape (Icc (-(1/2)) (1/2)) := by
    refine (convex_Icc ..).lipschitzOnWith_of_nnNorm_deriv_le
      (fun z hz => (hts z hz).differentiableAt (by decide)) ?_
    intro z hz
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB]
    have hnorm : ‖deriv tailShape z‖ ≤ ‖fderiv ℝ tailShape z‖ := by
      rw [((hts z hz).differentiableAt (by decide)).hasFDerivAt.hasDerivAt.deriv]
      simpa using (fderiv ℝ tailShape z).le_opNorm (1 : ℝ)
    exact hnorm.trans ((hM z hz).trans (le_max_right ..))
  have hd_arg : HasDerivAt (fun y : ℝ => e / (τ * y)) (-e / (τ * t^2)) t := by
    have h1 : HasDerivAt (fun y : ℝ => τ * y) τ t := by simpa using (hasDerivAt_id' t).const_mul τ
    convert (hasDerivAt_const t e).div h1 (mul_ne_zero hτ0 htpos.ne') using 1
    field_simp [hτ0, htpos.ne']
    ring
  have hd_ts := ((hts _ (abs_le.mp htz)).differentiableAt (by decide)).hasDerivAt
  have hd_comp := hd_ts.scomp_of_eq t hd_arg rfl
  refine ⟨hd_comp.differentiableAt, ?_, ?_⟩
  · have hdist := hts_lip.dist_le_mul _ (abs_le.mp htz) 0 (by norm_num)
    have h0 : tailShape 0 = 0 := by simp [tailShape]
    rw [h0, dist_zero_right, Real.dist_eq, sub_zero, Real.coe_toNNReal B hB] at hdist
    rw [abs_div, abs_mul, hτ, one_mul, abs_of_pos htpos] at hdist
    have hinv : |e| / t ≤ (1 / t₀) * |e| := by
      rw [div_eq_mul_inv, one_div, mul_comm]
      gcongr
      exact ht.1
    have hpos2 : 0 ≤ B * (1 / t₀^2) * |e| := by positivity
    calc ‖tailShape (e / (τ * t))‖ ≤ B * (|e| / t) := hdist
      _ ≤ B * ((1 / t₀) * |e|) := by gcongr
      _ ≤ B * (1 / t₀ + 1 / t₀^2) * |e| := by linarith
  · change ‖deriv (tailShape ∘ fun y => e / (τ * y)) t‖ ≤ _
    rw [hd_comp.deriv, norm_smul, Real.norm_eq_abs,
      abs_div, abs_neg, abs_mul, hτ, one_mul, abs_of_nonneg (sq_nonneg t)]
    have hnorm : ‖deriv tailShape (e / (τ * t))‖ ≤ B := by
      rw [((hts _ (abs_le.mp htz)).differentiableAt (by decide)).hasFDerivAt.hasDerivAt.deriv]
      have hle : ‖fderiv ℝ tailShape (e / (τ * t)) 1‖ ≤ ‖fderiv ℝ tailShape (e / (τ * t))‖ := by
        simpa only [norm_one, mul_one] using (fderiv ℝ tailShape (e / (τ * t))).le_opNorm (1 : ℝ)
      exact hle.trans ((hM _ (abs_le.mp htz)).trans (le_max_right 0 M))
    have hinv2 : |e| / t^2 ≤ (1 / t₀^2) * |e| := by
      rw [div_eq_mul_inv, one_div, mul_comm]
      gcongr
      exact ht.1
    have hpos1 : 0 ≤ B * (1 / t₀) * |e| := by positivity
    calc (|e| / t^2) * ‖deriv tailShape (e / (τ * t))‖
        ≤ ((1 / t₀^2) * |e|) * B := by
          exact mul_le_mul hinv2 hnorm (norm_nonneg _) (by positivity)
      _ ≤ B * (1 / t₀ + 1 / t₀^2) * |e| := by linarith

end Periodization
end QD
