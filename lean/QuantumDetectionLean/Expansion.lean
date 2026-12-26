module
public import QuantumDetectionLean.Mirror

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

section Helpers

/-- Integrating a derivative big-O bound near `0` raises the order by one. -/
private lemma isBigO_of_deriv {𝕜 : Type*} [RCLike 𝕜] {f f' : 𝕜 → 𝕜} {n : ℕ}
    (h0 : f 0 = 0)
    (hd : ∀ᶠ x in 𝓝 (0 : 𝕜), HasDerivAt f (f' x) x)
    (ho : f' =O[𝓝 (0 : 𝕜)] (fun x => x ^ n)) :
    f =O[𝓝 (0 : 𝕜)] (fun x => x ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp ho
  let C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hbound : ∀ᶠ x in 𝓝 (0 : 𝕜), HasDerivAt f (f' x) x ∧ ‖f' x‖ ≤ C' * ‖x‖ ^ n := by
    filter_upwards [hd, hC] with x hx hle
    refine ⟨hx, hle.trans ?_⟩
    rw [norm_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg x) n)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  refine isBigO_iff.mpr ⟨C', Metric.eventually_nhds_iff.mpr ⟨r, hr, fun x hx => ?_⟩⟩
  rw [dist_zero_right] at hx
  have hsub : Metric.closedBall (0 : 𝕜) ‖x‖ ⊆ Metric.ball (0 : 𝕜) r := fun y hy => by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hy).trans_lt (by simpa [dist_zero_right] using hx)
  have hderiv : ∀ y ∈ Metric.closedBall (0 : 𝕜) ‖x‖, ‖deriv f y‖ ≤ C' * ‖x‖ ^ n := fun y hy => by
    obtain ⟨hdy, hny⟩ := hball (hsub hy)
    rw [hdy.deriv]
    refine hny.trans (mul_le_mul_of_nonneg_left ?_ hC'0)
    exact pow_le_pow_left₀ (norm_nonneg y) (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hy) n
  have h0_mem : (0 : 𝕜) ∈ Metric.closedBall (0 : 𝕜) ‖x‖ :=
    Metric.mem_closedBall_self (norm_nonneg x)
  have hx_mem : x ∈ Metric.closedBall (0 : 𝕜) ‖x‖ := by
    simp [Metric.mem_closedBall]
  have hmv := (convex_closedBall (0 : 𝕜) ‖x‖).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hball (hsub hy)).1.differentiableAt) hderiv h0_mem hx_mem
  simpa [h0, norm_pow, pow_succ, mul_assoc] using hmv

private lemma isBigO_comp_pow {𝕜 : Type*} [NormedField 𝕜] {f g : 𝕜 → 𝕜} {k m : ℕ}
    (hm : 0 < m)
    (hf : f =O[𝓝 (0 : 𝕜)] (fun x => x ^ k))
    (hg : g =O[𝓝 (0 : 𝕜)] (fun s => s ^ m)) :
    (fun s => f (g s)) =O[𝓝 (0 : 𝕜)] (fun s => s ^ (k * m)) := by
  have ht : Tendsto g (𝓝 (0 : 𝕜)) (𝓝 0) := by
    have hp : Tendsto (fun s : 𝕜 => s ^ m) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow hm.ne'] using (continuous_pow m).tendsto (0 : 𝕜)
    exact hg.trans_tendsto hp
  have h1 : (fun s => f (g s)) =O[𝓝 (0 : 𝕜)] (fun s => (g s) ^ k) := hf.comp_tendsto ht
  have h2 : (fun s => (g s) ^ k) =O[𝓝 (0 : 𝕜)] (fun s => (s ^ m) ^ k) := hg.pow k
  refine (h1.trans h2).congr' EventuallyEq.rfl (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← pow_mul, mul_comm]

private lemma isBigO_pow_le {𝕜 : Type*} [NormedField 𝕜] {l : Filter 𝕜}
    (h : Tendsto id l (𝓝 (0 : 𝕜))) {m n : ℕ} (hmn : m ≤ n) :
    (fun s : 𝕜 => s ^ n) =O[l] (fun s => s ^ m) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one)] with s hs
  rw [id_eq, dist_zero_right] at hs
  rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg s) hs.le hmn

private lemma isBigO_pow_id {𝕜 : Type*} [NormedField 𝕜] {l : Filter 𝕜}
    (h : Tendsto id l (𝓝 (0 : 𝕜))) {n : ℕ} (hn : 1 ≤ n) :
    (fun s : 𝕜 => s ^ n) =O[l] (fun s => s) :=
  (isBigO_pow_le h hn).congr' EventuallyEq.rfl (Eventually.of_forall fun s => pow_one s)

private lemma isBigO_const_of_tendsto {𝕜 : Type*} [NormedField 𝕜] {l : Filter 𝕜}
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : Tendsto f l (𝓝 a)) :
    f =O[l] (fun _ => (1 : 𝕜)) := by
  refine isBigO_iff.mpr ⟨‖a‖ + 1, ?_⟩
  filter_upwards [hf.eventually (Metric.ball_mem_nhds a zero_lt_one)] with s hs
  rw [dist_eq_norm] at hs
  have : ‖f s‖ ≤ ‖a‖ + 1 := by
    calc ‖f s‖ = ‖(f s - a) + a‖ := by ring_nf
      _ ≤ ‖f s - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ‖a‖ := by linarith
      _ = ‖a‖ + 1 := by ring
  simpa using this

private lemma inv_isBigO_one {𝕜 : Type*} [NormedField 𝕜] {l : Filter 𝕜}
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    (fun s => (f s)⁻¹) =O[l] (fun _ => (1 : 𝕜)) :=
  isBigO_const_of_tendsto (hf.inv₀ ha)

private lemma taylor3_mul {𝕜 : Type*} [NormedField 𝕜] {l : Filter 𝕜}
    (hl : Tendsto id l (𝓝 (0 : 𝕜)))
    {f g : 𝕜 → 𝕜} {f₀ f₁ f₂ g₀ g₁ g₂ : 𝕜}
    (hf : (fun s => f s - (f₀ + f₁ * s + f₂ * s ^ 2)) =O[l] (fun s => s ^ 3))
    (hg : (fun s => g s - (g₀ + g₁ * s + g₂ * s ^ 2)) =O[l] (fun s => s ^ 3)) :
    (fun s => f s * g s -
      (f₀ * g₀ + (f₀ * g₁ + f₁ * g₀) * s + (f₀ * g₂ + f₁ * g₁ + f₂ * g₀) * s ^ 2))
      =O[l] (fun s => s ^ 3) := by
  let P (s : 𝕜) := f₀ + f₁ * s + f₂ * s ^ 2
  let Q (s : 𝕜) := g₀ + g₁ * s + g₂ * s ^ 2
  have hP_tend : Tendsto P l (𝓝 f₀) := by
    have hc : Continuous P := by unfold P; fun_prop
    simpa [P] using (hc.tendsto 0).comp hl
  have hQ_tend : Tendsto Q l (𝓝 g₀) := by
    have hc : Continuous Q := by unfold Q; fun_prop
    simpa [Q] using (hc.tendsto 0).comp hl
  have hg_tend : Tendsto g l (𝓝 g₀) := by
    have h0 : Tendsto (fun s : 𝕜 => s ^ 3) l (𝓝 0) := by
      simpa using ((continuous_pow 3).tendsto (0 : 𝕜)).comp hl
    simpa [Q] using (hg.trans_tendsto h0).add hQ_tend
  have hP_bdd : P =O[l] (fun _ => (1 : 𝕜)) := isBigO_const_of_tendsto hP_tend
  have hg_bdd : g =O[l] (fun _ => (1 : 𝕜)) := isBigO_const_of_tendsto hg_tend
  have h1 : (fun s => (f s - P s) * g s) =O[l] (fun s => s ^ 3) := by
    simpa using hf.mul hg_bdd
  have h2 : (fun s => P s * (g s - Q s)) =O[l] (fun s => s ^ 3) := by
    simpa using hP_bdd.mul hg
  have h3 : (fun s => P s * Q s -
      (f₀ * g₀ + (f₀ * g₁ + f₁ * g₀) * s + (f₀ * g₂ + f₁ * g₁ + f₂ * g₀) * s ^ 2))
      =O[l] (fun s => s ^ 3) := by
    have hrem : (fun s : 𝕜 => f₁ * g₂ + f₂ * g₁ + f₂ * g₂ * s) =O[l] (fun _ => (1 : 𝕜)) := by
      have hc : Continuous (fun s : 𝕜 => f₁ * g₂ + f₂ * g₁ + f₂ * g₂ * s) := by fun_prop
      exact isBigO_const_of_tendsto ((hc.tendsto 0).comp hl)
    have := (isBigO_refl (fun s : 𝕜 => s ^ 3) l).mul hrem
    refine this.congr' (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => by simp)
    dsimp only [P, Q]; ring
  refine ((h1.add h2).add h3).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only; ring

private lemma taylor3_div {𝕜 : Type*} [NormedField 𝕜] {l : Filter 𝕜}
    (hl : Tendsto id l (𝓝 (0 : 𝕜)))
    {f g : 𝕜 → 𝕜} {f₁ f₂ g₁ g₂ : 𝕜}
    (hf : (fun s => f s - (1 + f₁ * s + f₂ * s ^ 2)) =O[l] (fun s => s ^ 3))
    (hg : (fun s => g s - (1 + g₁ * s + g₂ * s ^ 2)) =O[l] (fun s => s ^ 3)) :
    (fun s => f s / g s -
      (1 + (f₁ - g₁) * s + (f₂ - g₂ - g₁ * (f₁ - g₁)) * s ^ 2))
      =O[l] (fun s => s ^ 3) := by
  let q₁ := f₁ - g₁
  let q₂ := f₂ - g₂ - g₁ * q₁
  let Q (s : 𝕜) := 1 + q₁ * s + q₂ * s ^ 2
  have hQ_exp : (fun s => Q s - (1 + q₁ * s + q₂ * s ^ 2)) =O[l] (fun s => s ^ 3) := by
    simpa [Q] using (isBigO_zero (fun s : 𝕜 => s ^ 3) l)
  have hQg := taylor3_mul hl hQ_exp hg
  have hnum : (fun s => f s - Q s * g s) =O[l] (fun s => s ^ 3) := by
    refine (hf.sub hQg).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [q₁, q₂]; ring
  have hg_tend : Tendsto g l (𝓝 1) := by
    have h0 : Tendsto (fun s : 𝕜 => s ^ 3) l (𝓝 0) := by
      simpa using ((continuous_pow 3).tendsto (0 : 𝕜)).comp hl
    have hpoly : Tendsto (fun s : 𝕜 => 1 + g₁ * s + g₂ * s ^ 2) l (𝓝 1) := by
      have hc : Continuous (fun s : 𝕜 => 1 + g₁ * s + g₂ * s ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).comp hl
    simpa using (hg.trans_tendsto h0).add hpoly
  have hinv : (fun s => (g s)⁻¹) =O[l] (fun _ => (1 : 𝕜)) := inv_isBigO_one hg_tend one_ne_zero
  have hprod : (fun s => (f s - Q s * g s) * (g s)⁻¹) =O[l] (fun s => s ^ 3) := by
    simpa using hnum.mul hinv
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg_tend.eventually_ne one_ne_zero] with s hs
  dsimp only [Q, q₁, q₂]
  field_simp [hs]

private lemma rt_taylor2 :
    (fun x : ℂ => rt (1 + x) - (1 + x / 2)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 2) := by
  have h1x : Continuous (fun x : ℂ => 1 + x) := by fun_prop
  have hrt : Tendsto (fun x : ℂ => rt (1 + x)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (art.continuousAt.comp_of_eq (h1x.continuousAt (x := 0)) (by simp)).tendsto
  have h2 : Tendsto (fun x : ℂ => 1 + x / 2) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℂ => 1 + x / 2) := by fun_prop
    simpa using hc.tendsto 0
  have hsum : Tendsto (fun x : ℂ => rt (1 + x) + (1 + x / 2)) (𝓝 0) (𝓝 2) := by
    simpa [one_add_one_eq_two] using hrt.add h2
  have hinv := inv_isBigO_one hsum two_ne_zero
  have hnum : (fun x : ℂ => -(x ^ 2 / 4)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 2) := by
    refine ((isBigO_refl (fun x : ℂ => x ^ 2) (𝓝 0)).const_mul_left (-(4 : ℂ)⁻¹)).congr'
      (Eventually.of_forall fun x => by dsimp only; ring) EventuallyEq.rfl
  refine (hnum.mul hinv).congr' ?_ (Eventually.of_forall fun x => by simp)
  filter_upwards [hsum.eventually_ne two_ne_zero] with x hx
  have heq : (rt (1 + x) - (1 + x / 2)) * (rt (1 + x) + (1 + x / 2)) = -(x ^ 2 / 4) := by
    calc (rt (1 + x) - (1 + x / 2)) * (rt (1 + x) + (1 + x / 2))
        = rt (1 + x) ^ 2 - (1 + x / 2) ^ 2 := by ring
      _ = (1 + x) - (1 + x / 2) ^ 2 := by rw [rt_sq]
      _ = -(x ^ 2 / 4) := by ring
  rw [← heq, mul_inv_cancel_right₀ hx]

private lemma rt_inv_taylor4 :
    (fun x : ℂ => (rt (1 + x))⁻¹ - (1 - x / 2 + 3 * x ^ 2 / 8 - 5 * x ^ 3 / 16))
      =O[𝓝 (0 : ℂ)] (fun x => x ^ 4) := by
  let p (x : ℂ) := 1 - x / 2 + 3 * x ^ 2 / 8 - 5 * x ^ 3 / 16
  have h1xc : Continuous (fun x : ℂ => 1 + x) := by fun_prop
  have hrt : Tendsto (fun x : ℂ => rt (1 + x)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (art.continuousAt.comp_of_eq (h1xc.continuousAt (x := 0)) (by simp)).tendsto
  have hp : Tendsto p (𝓝 0) (𝓝 1) := by
    have : Continuous p := by unfold p; fun_prop
    simpa [p] using this.tendsto 0
  have hsum : Tendsto (fun x : ℂ => (rt (1 + x))⁻¹ + p x) (𝓝 0) (𝓝 2) := by
    simpa [one_add_one_eq_two] using (hrt.inv₀ one_ne_zero).add hp
  have h1x : Tendsto (fun x : ℂ => 1 + x) (𝓝 0) (𝓝 1) := by
    simpa using h1xc.tendsto 0
  have hden : Tendsto (fun x : ℂ => (1 + x) * ((rt (1 + x))⁻¹ + p x)) (𝓝 0) (𝓝 2) := by
    simpa using h1x.mul hsum
  have hpoly : (fun x : ℂ => 35 / 64 - 7 / 32 * x + 35 / 256 * x ^ 2 - 25 / 256 * x ^ 3)
      =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hc : Continuous (fun x : ℂ => 35 / 64 - 7 / 32 * x + 35 / 256 * x ^ 2 - 25 / 256 * x ^ 3) := by
      fun_prop
    exact isBigO_const_of_tendsto (hc.tendsto 0)
  have hinv := inv_isBigO_one hden two_ne_zero
  have hmain : (fun x : ℂ => x ^ 4 * (35 / 64 - 7 / 32 * x + 35 / 256 * x ^ 2 - 25 / 256 * x ^ 3) *
      ((1 + x) * ((rt (1 + x))⁻¹ + p x))⁻¹) =O[𝓝 (0 : ℂ)] (fun x => x ^ 4) := by
    simpa using ((isBigO_refl (fun x : ℂ => x ^ 4) (𝓝 0)).mul hpoly).mul hinv
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [h1x.eventually_ne one_ne_zero, hsum.eventually_ne two_ne_zero] with x hx1 hx2
  have hrt2 : (rt (1 + x))⁻¹ ^ 2 = (1 + x)⁻¹ := by rw [inv_pow, rt_sq]
  have hnum : 1 - (1 + x) * p x ^ 2 =
      x ^ 4 * (35 / 64 - 7 / 32 * x + 35 / 256 * x ^ 2 - 25 / 256 * x ^ 3) := by
    simp only [p]; ring
  have hprod : ((rt (1 + x))⁻¹ - p x) * ((1 + x) * ((rt (1 + x))⁻¹ + p x)) =
      1 - (1 + x) * p x ^ 2 := by
    calc ((rt (1 + x))⁻¹ - p x) * ((1 + x) * ((rt (1 + x))⁻¹ + p x))
        = (1 + x) * ((rt (1 + x))⁻¹ ^ 2 - p x ^ 2) := by ring
      _ = (1 + x) * ((1 + x)⁻¹ - p x ^ 2) := by rw [hrt2]
      _ = 1 - (1 + x) * p x ^ 2 := by field_simp [hx1]
  have hdn : (1 + x) * ((rt (1 + x))⁻¹ + p x) ≠ 0 := mul_ne_zero hx1 hx2
  rw [← hnum, ← hprod, mul_inv_cancel_right₀ hdn]

private lemma inv_one_add_taylor3 :
    (fun x : ℂ => (1 + x)⁻¹ - (1 - x + x ^ 2)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 3) := by
  have h1xc : Continuous (fun x : ℂ => 1 + x) := by fun_prop
  have h1x : Tendsto (fun x : ℂ => 1 + x) (𝓝 0) (𝓝 1) := by simpa using h1xc.tendsto 0
  have hinv := inv_isBigO_one h1x one_ne_zero
  have hmain : (fun x : ℂ => -(x ^ 3) * (1 + x)⁻¹) =O[𝓝 (0 : ℂ)] (fun x => x ^ 3) := by
    simpa using (isBigO_refl (fun x : ℂ => x ^ 3) (𝓝 0)).neg_left.mul hinv
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [h1x.eventually_ne one_ne_zero] with x hx
  field_simp [hx]; ring

private lemma clog_taylor3 :
    (fun x : ℂ => log (1 + x) - (x - x ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 3) := by
  have h1xc : Continuous (fun x : ℂ => 1 + x) := by fun_prop
  have h1x : Tendsto (fun x : ℂ => 1 + x) (𝓝 0) (𝓝 1) := by simpa using h1xc.tendsto 0
  have hd : ∀ᶠ x in 𝓝 (0 : ℂ),
      HasDerivAt (fun z => log (1 + z) - (z - z ^ 2 / 2)) ((1 + x)⁻¹ - (1 - x)) x := by
    filter_upwards [h1x.eventually (isOpen_slitPlane.eventually_mem (by simp))] with x hx
    have hlog : HasDerivAt (fun z => log (1 + z)) ((1 + x)⁻¹) x := by
      simpa [one_div] using ((hasDerivAt_id' x).const_add 1).clog hx
    have hpoly : HasDerivAt (fun z => z - z ^ 2 / 2) (1 - x) x := by
      have hp := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
      convert hp using 1; ring
    exact hlog.sub hpoly
  have ho : (fun x : ℂ => (1 + x)⁻¹ - (1 - x)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 2) := by
    have hinv := inv_isBigO_one h1x one_ne_zero
    refine ((isBigO_refl (fun x : ℂ => x ^ 2) (𝓝 0)).mul hinv).congr' ?_
      (Eventually.of_forall fun _ => by simp)
    filter_upwards [h1x.eventually_ne one_ne_zero] with x hx
    field_simp [hx]; ring
  exact isBigO_of_deriv (by simp) hd ho

private lemma cexp_taylor3 :
    (fun x : ℂ => exp x - (1 + x + x ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 3) := by
  have h0 : (fun x : ℂ => exp x) =O[𝓝 (0 : ℂ)] (fun x => x ^ 0) := by
    simpa using isBigO_const_of_tendsto (continuous_exp.tendsto (0 : ℂ))
  have h1 : (fun x : ℂ => exp x - 1) =O[𝓝 (0 : ℂ)] (fun x => x ^ 1) :=
    isBigO_of_deriv (by simp) (Eventually.of_forall fun x => by
      simpa using (hasDerivAt_exp x).sub_const 1) h0
  have h2 : (fun x : ℂ => exp x - (1 + x)) =O[𝓝 (0 : ℂ)] (fun x => x ^ 2) :=
    isBigO_of_deriv (by simp) (Eventually.of_forall fun x => by
      convert (hasDerivAt_exp x).sub ((hasDerivAt_id' x).const_add 1) using 1) h1
  exact isBigO_of_deriv (by simp) (Eventually.of_forall fun x => by
    have hp : HasDerivAt (fun z : ℂ => 1 + z + z ^ 2 / 2) (1 + x) x := by
      convert (((hasDerivAt_id' x).const_add 1).add ((hasDerivAt_pow 2 x).div_const 2)) using 1
      ring
    exact (hasDerivAt_exp x).sub hp) h2

private lemma sinh_taylor3 :
    (fun x : ℝ => Real.sinh x - x) =O[𝓝 (0 : ℝ)] (fun x => x ^ 3) := by
  have h0 : (fun x : ℝ => Real.cosh x) =O[𝓝 (0 : ℝ)] (fun x => x ^ 0) := by
    simpa using isBigO_const_of_tendsto (Real.continuous_cosh.tendsto (0 : ℝ))
  have h1 : (fun x : ℝ => Real.sinh x) =O[𝓝 (0 : ℝ)] (fun x => x ^ 1) :=
    isBigO_of_deriv (by simp) (Eventually.of_forall fun x => Real.hasDerivAt_sinh x) h0
  have h2 : (fun x : ℝ => Real.cosh x - 1) =O[𝓝 (0 : ℝ)] (fun x => x ^ 2) :=
    isBigO_of_deriv (by simp) (Eventually.of_forall fun x => by
      simpa using (Real.hasDerivAt_cosh x).sub_const 1) h1
  exact isBigO_of_deriv (by simp) (Eventually.of_forall fun x => by
    convert (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x) using 1) h2

private lemma hasDerivAt_rt {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt rt ((2 * rt z)⁻¹) z := by
  have ha : AnalyticAt ℂ rt z := analyticAt_id.cpow analyticAt_const hz
  have hd := ha.differentiableAt.hasDerivAt
  have h2 := (hd.pow 2).unique (show HasDerivAt (fun w => rt w ^ 2) 1 z by
    simp_rw [rt_sq]; exact hasDerivAt_id' z)
  have hnz : rt z ≠ 0 := by
    intro he
    have hsq := rt_sq z
    rw [he, zero_pow two_ne_zero] at hsq
    exact slitPlane_ne_zero hz hsq.symm
  convert hd using 1
  have hmul : 2 * rt z * deriv rt z = 1 := by
    simpa [hd.deriv, pow_one, mul_comm, mul_left_comm, mul_assoc] using h2
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hnz)
  rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hnz), ← hmul]

end Helpers

namespace Channels

/-- Pure separated-channel conditions at the collision for odd source distance (pp. 3, 9):
- `oddL`: source distance `L` is odd.
- `dDreg`: derivative of the regular denominator `Dreg(a, 0)` with respect to `a` at `A` is `-S₃`
  (the open channels contribute `-A ∑ d_j⁻³ = -S₃`, while opposite closed channels cancel at `t = 0`).
- `nreg_im`: `Nreg(A, 0)` is purely imaginary by pairing symmetry for odd `L`. -/
structure OddData (P : Channels) where
  oddL : Odd P.L
  S3 : ℝ
  dDreg : HasDerivAt (fun a : ℂ => P.Dreg (a, 0)) (-(S3 : ℂ)) P.A
  nreg_im : (P.Nreg (P.A, 0)).re = 0

namespace OddData
variable {P : Channels}

def b0 (_ : P.OddData) : ℝ := (P.L : ℝ) * Real.sqrt (2 / P.A)
def mu (O : P.OddData) : ℝ := O.b0 + (P.Nreg (P.A, 0)).im / (2 * P.c)

lemma not_even (O : P.OddData) : ¬ Even P.L := Nat.not_even_iff_odd.mpr O.oddL
lemma o_eq (O : P.OddData) : P.o = 1 := by simp [Channels.o, O.not_even]
lemma o_re_eq (O : P.OddData) : P.o.re = 1 := by simp [O.o_eq]
lemma sigma_eq (O : P.OddData) : P.σ = -1 := by rw [P.sign, O.o_eq]; ring

lemma sqrt_two_div_A : Real.sqrt (2 / P.A) = 2 * P.c := by
  have hA := P.pos
  have hc := P.cp
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  rw [mul_pow, Channels.c, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma b0_eq (O : P.OddData) : (O.b0 : ℂ) = 2 * (P.L : ℂ) * P.c := by
  rw [b0, sqrt_two_div_A]; push_cast; ring

lemma nreg_eq (O : P.OddData) : P.Nreg (P.A, 0) = ((P.Nreg (P.A, 0)).im : ℂ) * I := by
  have h := re_add_im (P.Nreg (P.A, 0))
  rw [O.nreg_im, ofReal_zero, zero_add] at h
  exact h.symm

end OddData

variable (P : Channels)

private lemma c_sq : (P.c : ℂ) ^ 2 = (2 * (P.A : ℂ))⁻¹ := by
  have hA := P.pos
  rw [← ofReal_pow, Channels.c, inv_pow, Real.sq_sqrt (by positivity)]
  push_cast; rfl

private lemma inv_cA : ((P.c : ℂ) * P.A)⁻¹ = 2 * P.c := by
  have hAn : (P.A : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.pos.ne'
  have hcn := P.cn
  apply mul_left_cancel₀ (mul_ne_zero hcn hAn)
  rw [mul_inv_cancel₀ (mul_ne_zero hcn hAn)]
  symm
  calc (P.c : ℂ) * P.A * (2 * P.c) = 2 * P.A * (P.c : ℂ) ^ 2 := by ring
    _ = 2 * P.A * (2 * (P.A : ℂ))⁻¹ := by rw [P.c_sq]
    _ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hAn)

private lemma h_expansion4 {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => P.h (u s) s / P.c -
      (1 + s ^ 2 / (4 * P.A) - (1 / 2 + 3 * s ^ 2 / (8 * P.A)) * u s +
        3 / 8 * (u s) ^ 2 - 5 / 16 * (u s) ^ 3)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
  have hu_t : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  have h1 : (fun s => (rt (1 + u s))⁻¹ -
      (1 - u s / 2 + 3 * (u s) ^ 2 / 8 - 5 * (u s) ^ 3 / 16)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    simpa using isBigO_comp_pow (m := 1) one_pos rt_inv_taylor4 (by simpa using hu)
  let v (s : ℂ) := s ^ 2 * (u s - 1) / (2 * P.A)
  have hv : v =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have ht_fac : Tendsto (fun s => (u s - 1) / (2 * P.A)) (𝓝 0) (𝓝 (-1 / (2 * P.A))) := by
      simpa using (hu_t.sub tendsto_const_nhds).div_const (2 * (P.A : ℂ))
    have hfac := isBigO_const_of_tendsto ht_fac
    refine ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul hfac).congr'
      (Eventually.of_forall fun s => by dsimp only [v]; ring)
      (Eventually.of_forall fun s => by simp)
  have h2_raw : (fun s => (rt (1 + v s))⁻¹ -
      (1 - v s / 2 + 3 * (v s) ^ 2 / 8 - 5 * (v s) ^ 3 / 16)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 8) := by
    simpa using isBigO_comp_pow (m := 2) two_pos rt_inv_taylor4 hv
  have h2_4 : (fun s => (rt (1 + v s))⁻¹ - (1 - v s / 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have hv2 : (fun s => 3 * (v s) ^ 2 / 8) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
      have := (hv.pow 2).const_mul_left (3 / 8 : ℂ)
      refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring)
        (Eventually.of_forall fun s => by dsimp only; ring)
    have hv3 : (fun s => 5 * (v s) ^ 3 / 16) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
      have h6 : (fun s => 5 * (v s) ^ 3 / 16) =O[𝓝 (0 : ℂ)] (fun s => s ^ 6) :=
        ((hv.pow 3).const_mul_left (5 / 16 : ℂ)).congr'
          (Eventually.of_forall fun s => by dsimp only; ring)
          (Eventually.of_forall fun s => by dsimp only; ring)
      exact h6.trans (isBigO_pow_le tendsto_id (by decide : 4 ≤ 6))
    have hr4 := h2_raw.trans (isBigO_pow_le tendsto_id (by decide : 4 ≤ 8))
    refine ((hr4.add hv2).sub hv3).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  let A (s : ℂ) := 1 - u s / 2 + 3 * (u s) ^ 2 / 8 - 5 * (u s) ^ 3 / 16
  let B (s : ℂ) := 1 - v s / 2
  have hA_bdd : A =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hc : Continuous (fun z : ℂ => 1 - z / 2 + 3 * z ^ 2 / 8 - 5 * z ^ 3 / 16) := by fun_prop
    have ht : Tendsto A (𝓝 0) (𝓝 1) := by simpa [A, Function.comp_def] using (hc.tendsto 0).comp hu_t
    exact isBigO_const_of_tendsto ht
  have hrtv_bdd : (fun s => (rt (1 + v s))⁻¹) =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hvt : Tendsto v (𝓝 0) (𝓝 0) :=
      hv.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℂ))
    have h1c : Continuous (fun z : ℂ => 1 + z) := by fun_prop
    have hrt : Tendsto (fun s => rt (1 + v s)) (𝓝 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        (art.continuousAt.comp_of_eq h1c.continuousAt (by simp)).tendsto.comp hvt
    exact inv_isBigO_one hrt one_ne_zero
  have hmul1 : (fun s => ((rt (1 + u s))⁻¹ - A s) * (rt (1 + v s))⁻¹) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    simpa using h1.mul hrtv_bdd
  have hmul2 : (fun s => A s * ((rt (1 + v s))⁻¹ - B s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    simpa using hA_bdd.mul h2_4
  have hAB : (fun s => A s * B s -
      (1 + s ^ 2 / (4 * P.A) - (1 / 2 + 3 * s ^ 2 / (8 * P.A)) * u s +
        3 / 8 * (u s) ^ 2 - 5 / 16 * (u s) ^ 3)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have hAn : (P.A : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.pos.ne'
    have hu2 : (fun s => (u s) ^ 2 * s ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
      have := (hu.pow 2).mul (isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0))
      refine this.congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
    have hrem : (fun s => (7 / 8 - 11 / 16 * u s + 5 / 16 * (u s) ^ 2) / (4 * P.A))
        =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
      have hc : Continuous (fun z : ℂ => (7 / 8 - 11 / 16 * z + 5 / 16 * z ^ 2) / (4 * P.A)) := by
        fun_prop
      exact isBigO_const_of_tendsto ((hc.tendsto 0).comp hu_t)
    refine (hu2.mul hrem).congr' (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => by simp)
    dsimp only [A, B, v]
    field_simp [hAn]; ring
  refine ((hmul1.add hmul2).add hAB).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only
  have hdiv : P.h (u s) s / P.c = (rt (1 + u s))⁻¹ * (rt (1 + v s))⁻¹ := by
    rw [Channels.h, Channels.w, Channels.y]
    have hcn := P.cn
    simp only [v]
    field_simp [hcn]
  rw [hdiv]; ring

private lemma h_expansion3 {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => P.h (u s) s / P.c -
      (1 - u s / 2 + 3 / 8 * (u s) ^ 2 + s ^ 2 / (4 * P.A))) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have h4 := (P.h_expansion4 hu).trans (isBigO_pow_le tendsto_id (by decide : 3 ≤ 4))
  have ht1 : (fun s => 3 * s ^ 2 / (8 * P.A) * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have := ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).const_mul_left (3 / (8 * (P.A : ℂ)))).mul hu
    refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring)
      (Eventually.of_forall fun s => by dsimp only; ring)
  have ht2 : (fun s => 5 / 16 * (u s) ^ 3) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
    (hu.pow 3).const_mul_left (5 / 16 : ℂ)
  refine ((h4.sub ht1).sub ht2).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl

private lemma h_odd_expansion4 {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => (P.h (u s) s - P.h (-u s) s) / P.c -
      (-(1 + 3 * s ^ 2 / (4 * P.A)) * u s - 5 / 8 * (u s) ^ 3)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
  have hp := P.h_expansion4 hu
  have hm := P.h_expansion4 hu.neg_left
  refine (hp.sub hm).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only; ring

private lemma dreg_expansion3 (O : P.OddData) {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => P.Dreg (P.coords (u s, s)) - (P.R + O.S3 * s ^ 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  -- Step 1: Dreg(A - s^2, s^2 * u s) - Dreg(A - s^2, 0) = O(s^3) by local Lipschitz
  obtain ⟨K, U, hU, hK⟩ := (P.ad.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hu_t : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  have hc1 : Tendsto (fun s => P.coords (u s, s)) (𝓝 0) (𝓝 ((P.A : ℂ), 0)) := by
    have : Tendsto (fun s => (u s, s)) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) := hu_t.prodMk_nhds tendsto_id
    simpa [Function.comp_def, P.co_zero] using P.coordinates.continuousAt.tendsto.comp this
  have hc2 : Tendsto (fun s : ℂ => ((P.A : ℂ) - s ^ 2, (0 : ℂ))) (𝓝 0) (𝓝 ((P.A : ℂ), 0)) := by
    have hsubc : Continuous (fun s : ℂ => (P.A : ℂ) - s ^ 2) := by fun_prop
    have hsub : Tendsto (fun s : ℂ => (P.A : ℂ) - s ^ 2) (𝓝 0) (𝓝 (P.A : ℂ)) := by
      simpa using hsubc.tendsto 0
    exact hsub.prodMk_nhds tendsto_const_nhds
  have hstep1 : (fun s => P.Dreg (P.coords (u s, s)) - P.Dreg (P.A - s ^ 2, 0))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hsu : (fun s => s ^ 2 * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have := (isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul hu
      refine this.congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
    have hlip : (fun s => P.Dreg (P.coords (u s, s)) - P.Dreg (P.A - s ^ 2, 0))
        =O[𝓝 (0 : ℂ)] (fun s => s ^ 2 * u s) := by
      refine isBigO_iff.mpr ⟨(K : ℝ), ?_⟩
      filter_upwards [hc1.eventually hU, hc2.eventually hU] with s h1 h2
      have hd := hK.dist_le_mul _ h1 _ h2
      simpa [Channels.coords, dist_eq_norm, Prod.norm_def, max_eq_right (by positivity : 0 ≤ ‖s‖ ^ 2 * ‖u s‖)] using hd
    exact hlip.trans hsu
  -- Step 2: Dreg(A - s^2, 0) - (R + S3 * s^2) = O(s^4)
  let g (a : ℂ) := P.Dreg (P.A + a, 0)
  have hg_an : AnalyticAt ℂ g 0 :=
    P.ad.comp_of_eq ((analyticAt_const.add analyticAt_id).prod analyticAt_const) (by simp)
  have hg0 : g 0 = P.R := by simp [g, P.d0]
  have hgd : HasDerivAt g (-(O.S3 : ℂ)) 0 := by
    simpa [g, Function.comp_def] using
      O.dDreg.comp_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).const_add (P.A : ℂ)) (by simp)
  have hg_exp : (fun a => g a - (P.R - O.S3 * a)) =O[𝓝 (0 : ℂ)] (fun a => a ^ 2) := by
    have hd := (hg_an.dslope 0).differentiableAt.isBigO_sub
    simp only [dslope_same, hgd.deriv, sub_zero] at hd
    refine ((isBigO_refl (fun a : ℂ => a) (𝓝 0)).mul hd).congr ?_ ?_
    · intro a
      have e := sub_smul_dslope g 0 a
      simp only [hg0, sub_zero, smul_eq_mul] at e
      rw [mul_sub, e]; ring
    · intro a; exact (sq a).symm
  have hstep2_4 : (fun s : ℂ => P.Dreg (P.A - s ^ 2, 0) - (P.R + O.S3 * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have hcomp := isBigO_comp_pow (m := 2) two_pos hg_exp
      ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).neg_left)
    refine hcomp.congr' (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => rfl)
    dsimp only [g]; rw [sub_eq_add_neg]; ring_nf
  have hstep2 := hstep2_4.trans (isBigO_pow_le tendsto_id (by decide : 3 ≤ 4))
  refine (hstep1.add hstep2).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl

private lemma D_expansion4 (O : P.OddData) {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => P.D (u s, s) -
      (P.R * s + O.S3 * s ^ 3 +
        I * P.c * u s * (1 + 3 * s ^ 2 / (4 * P.A) + 5 / 8 * (u s) ^ 2)))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
  have h1 : (fun s => s * P.Dreg (P.coords (u s, s)) - (P.R * s + O.S3 * s ^ 3))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have := (isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul (P.dreg_expansion3 O hu)
    refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring)
      (Eventually.of_forall fun s => by dsimp only; ring)
  have h2 : (fun s => -I * (P.h (u s) s - P.h (-u s) s) -
      I * P.c * u s * (1 + 3 * s ^ 2 / (4 * P.A) + 5 / 8 * (u s) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have := (P.h_odd_expansion4 hu).const_mul_left (-I * P.c)
    have hcn := P.cn
    refine this.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only; field_simp [hcn]; ring
  refine (h1.add h2).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only [Channels.D]; ring

private lemma hasDerivAt_h {u s : ℂ} (h1 : 1 + u ∈ slitPlane) (h2 : P.y u s ∈ slitPlane) :
    HasDerivAt (fun v => P.h v s)
      (-P.h u s / 2 * ((1 + u)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y u s)⁻¹)) u := by
  have hd1 : HasDerivAt (fun v => rt (1 + v)) ((2 * rt (1 + u))⁻¹) u := by
    simpa [Function.comp_def] using
      (hasDerivAt_rt h1).comp u ((hasDerivAt_id' u).const_add 1)
  have hdy : HasDerivAt (fun v => P.y v s) (s ^ 2 / (2 * P.A)) u := by
    have hlin : HasDerivAt (fun v => 1 + s ^ 2 * (v - 1) / (2 * P.A))
        (s ^ 2 * 1 / (2 * P.A)) u :=
      ((((hasDerivAt_id' u).sub_const 1).const_mul (s ^ 2)).div_const (2 * (P.A : ℂ))).const_add 1
    simpa [Channels.y] using hlin
  have hd2 : HasDerivAt (fun v => rt (P.y v s))
      ((2 * rt (P.y u s))⁻¹ * (s ^ 2 / (2 * P.A))) u := by
    simpa [Function.comp_def] using (hasDerivAt_rt h2).comp u hdy
  have hdw := hd1.mul hd2
  have hrt1 : rt (1 + u) ≠ 0 := fun e => by
    have hsq := rt_sq (1 + u); rw [e, zero_pow two_ne_zero] at hsq
    exact slitPlane_ne_zero h1 hsq.symm
  have hrt2 : rt (P.y u s) ≠ 0 := fun e => by
    have hsq := rt_sq (P.y u s); rw [e, zero_pow two_ne_zero] at hsq
    exact slitPlane_ne_zero h2 hsq.symm
  have hw0 : P.w u s ≠ 0 := mul_ne_zero hrt1 hrt2
  have hdh := (hasDerivAt_const u (P.c : ℂ)).div hdw hw0
  convert hdh using 1
  · ext v; simp [Channels.h, Channels.w]
  · have hsq1 : rt (1 + u) ^ 2 = 1 + u := rt_sq (1 + u)
    have hsq2 : rt (P.y u s) ^ 2 = P.y u s := rt_sq (P.y u s)
    simp only [Channels.h, Channels.w, Pi.mul_apply, zero_mul, zero_sub]
    generalize rt (1 + u) = a at hrt1 hsq1 ⊢
    generalize rt (P.y u s) = b at hrt2 hsq2 ⊢
    rw [← hsq1, ← hsq2]
    field_simp [hrt1, hrt2]

private lemma h_deriv_expansion3 {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => (-P.h (u s) s / 2 * ((1 + u s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹)) / P.c -
      (-1 / 2 + 3 / 4 * u s - 15 / 16 * (u s) ^ 2 - 3 * s ^ 2 / (8 * P.A)))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hu_t : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  have hh3 := P.h_expansion3 hu
  have hinv_u : (fun s => (1 + u s)⁻¹ - (1 - u s + (u s) ^ 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using isBigO_comp_pow (m := 1) one_pos inv_one_add_taylor3 (by simpa using hu)
  let v (s : ℂ) := s ^ 2 * (u s - 1) / (2 * P.A)
  have hv : v =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have ht_fac : Tendsto (fun s => (u s - 1) / (2 * P.A)) (𝓝 0) (𝓝 (-1 / (2 * P.A))) := by
      simpa using (hu_t.sub tendsto_const_nhds).div_const (2 * (P.A : ℂ))
    have hfac := isBigO_const_of_tendsto ht_fac
    refine ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul hfac).congr'
      (Eventually.of_forall fun s => by dsimp only [v]; ring)
      (Eventually.of_forall fun s => by simp)
  have hinv_y : (fun s => (P.y (u s) s)⁻¹ - 1) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have hvt : Tendsto v (𝓝 0) (𝓝 0) :=
      hv.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℂ))
    have hy1 : Tendsto (fun s => 1 + v s) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hvt
    have hinv := inv_isBigO_one hy1 one_ne_zero
    refine (hv.neg_left.mul hinv).congr' ?_ (Eventually.of_forall fun s => by simp)
    filter_upwards [hy1.eventually_ne one_ne_zero] with s hs
    have : P.y (u s) s = 1 + v s := rfl
    rw [this]; field_simp [hs]; ring
  have hs2_y : (fun s => (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹ - s ^ 2 / (2 * P.A))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have h4 : (fun s => (s ^ 2 / (2 * P.A)) * ((P.y (u s) s)⁻¹ - 1))
        =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
      have := ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).const_mul_left ((2 * (P.A : ℂ))⁻¹)).mul hinv_y
      refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring)
        (Eventually.of_forall fun s => by dsimp only; ring)
    exact (h4.trans (isBigO_pow_le tendsto_id (by decide : 3 ≤ 4))).congr'
      (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hfac2 : (fun s => ((1 + u s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹) -
      (1 - u s + (u s) ^ 2 + s ^ 2 / (2 * P.A))) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    refine (hinv_u.add hs2_y).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  let A (s : ℂ) := 1 - u s / 2 + 3 / 8 * (u s) ^ 2 + s ^ 2 / (4 * P.A)
  let B (s : ℂ) := 1 - u s + (u s) ^ 2 + s ^ 2 / (2 * P.A)
  have hA_bdd : A =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hc : Continuous (fun p : ℂ × ℂ => 1 - p.1 / 2 + 3 / 8 * p.1 ^ 2 + p.2 ^ 2 / (4 * P.A)) := by
      fun_prop
    have ht : Tendsto A (𝓝 0) (𝓝 1) := by
      simpa [A, Function.comp_def] using (hc.tendsto 0).comp (hu_t.prodMk_nhds tendsto_id)
    exact isBigO_const_of_tendsto ht
  have hG_bdd : (fun s => (1 + u s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹)
      =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have h1u : Tendsto (fun s => 1 + u s) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hu_t
    have h1 : Tendsto (fun s => (1 + u s)⁻¹) (𝓝 0) (𝓝 1) := by
      simpa using h1u.inv₀ one_ne_zero
    have hvt : Tendsto v (𝓝 0) (𝓝 0) :=
      hv.trans_tendsto (by simpa using (continuous_pow 2).tendsto (0 : ℂ))
    have h2 : Tendsto (fun s => (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹) (𝓝 0) (𝓝 0) := by
      have hy0 : Tendsto (fun s => P.y (u s) s) (𝓝 0) (𝓝 1) := by
        simpa [Channels.y, v] using tendsto_const_nhds.add hvt
      have hy : Tendsto (fun s => (P.y (u s) s)⁻¹) (𝓝 0) (𝓝 1) := by
        simpa using hy0.inv₀ one_ne_zero
      have hs2c : Continuous (fun s : ℂ => s ^ 2 / (2 * P.A)) := by fun_prop
      have hs2 : Tendsto (fun s : ℂ => s ^ 2 / (2 * P.A)) (𝓝 0) (𝓝 0) := by simpa using hs2c.tendsto 0
      simpa using hs2.mul hy
    exact isBigO_const_of_tendsto (by simpa using h1.add h2)
  have hm1 : (fun s => (P.h (u s) s / P.c - A s) *
      ((1 + u s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using hh3.mul hG_bdd
  have hm2 : (fun s => A s * (((1 + u s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹) - B s))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using hA_bdd.mul hfac2
  have hAB : (fun s => A s * B s -
      (1 - 3 / 2 * u s + 15 / 8 * (u s) ^ 2 + 3 * s ^ 2 / (4 * P.A))) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hAn : (P.A : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.pos.ne'
    have ht1 : (fun s => -7 / 8 * (u s) ^ 3) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      (hu.pow 3).const_mul_left (-7 / 8 : ℂ)
    have ht2 : (fun s => 3 / 8 * (u s) ^ 4) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      ((hu.pow 4).const_mul_left (3 / 8 : ℂ)).trans (isBigO_pow_le tendsto_id (by decide : 3 ≤ 4))
    have ht3 : (fun s => -(s ^ 2 * u s) / (2 * P.A)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have := ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul hu).const_mul_left (-(2 * (P.A : ℂ))⁻¹)
      refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring)
        (Eventually.of_forall fun s => by dsimp only; ring)
    have ht4 : (fun s => 7 * (u s) ^ 2 * s ^ 2 / (16 * P.A)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have h4 : (fun s => 7 * (u s) ^ 2 * s ^ 2 / (16 * P.A)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) :=
        (((hu.pow 2).mul (isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0))).const_mul_left (7 / (16 * (P.A : ℂ)))).congr'
          (Eventually.of_forall fun s => by dsimp only; ring)
          (Eventually.of_forall fun s => by dsimp only; ring)
      exact h4.trans (isBigO_pow_le tendsto_id (by decide : 3 ≤ 4))
    have ht5 : (fun s => s ^ 4 / (8 * P.A ^ 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have := ((isBigO_refl (fun s : ℂ => s ^ 4) (𝓝 0)).const_mul_left ((8 * (P.A : ℂ) ^ 2)⁻¹)).trans
        (isBigO_pow_le tendsto_id (by decide : 3 ≤ 4))
      refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
    refine ((((ht1.add ht2).add ht3).add ht4).add ht5).congr' (Eventually.of_forall fun s => ?_)
      EventuallyEq.rfl
    dsimp only [A, B]; field_simp [hAn]; ring
  have hprod : (fun s => P.h (u s) s / P.c * ((1 + u s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (u s) s)⁻¹) -
      (1 - 3 / 2 * u s + 15 / 8 * (u s) ^ 2 + 3 * s ^ 2 / (4 * P.A))) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    refine ((hm1.add hm2).add hAB).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  refine (hprod.const_mul_left (-1 / 2 : ℂ)).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only; ring

private lemma sq_expansion3 {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => s * P.q (u s) s - (2 * P.c * s + P.c * s * u s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hAn : (P.A : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.pos.ne'
  have hcn := P.cn
  have hu_t : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  -- Expand w(u s, s) = 1 + u s / 2 + O(s^2)
  have hw1 : (fun s => rt (1 + u s) - (1 + u s / 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    simpa using isBigO_comp_pow (m := 1) one_pos rt_taylor2 (by simpa using hu)
  let v (s : ℂ) := s ^ 2 * (u s - 1) / (2 * P.A)
  have hv : v =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have ht_fac : Tendsto (fun s => (u s - 1) / (2 * P.A)) (𝓝 0) (𝓝 (-1 / (2 * P.A))) := by
      simpa using (hu_t.sub tendsto_const_nhds).div_const (2 * (P.A : ℂ))
    have hfac := isBigO_const_of_tendsto ht_fac
    refine ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul hfac).congr'
      (Eventually.of_forall fun s => by dsimp only [v]; ring)
      (Eventually.of_forall fun s => by simp)
  have hw2 : (fun s => rt (P.y (u s) s) - 1) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have h4 : (fun s => rt (1 + v s) - (1 + v s / 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
      simpa using isBigO_comp_pow (m := 2) two_pos rt_taylor2 hv
    have h2 := h4.trans (isBigO_pow_le tendsto_id (by decide : 2 ≤ 4))
    have hv2 : (fun s => v s / 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      refine (hv.const_mul_left (2⁻¹ : ℂ)).congr' (Eventually.of_forall fun s => by dsimp only; ring)
        EventuallyEq.rfl
    refine (h2.add hv2).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [Channels.y, v]; ring
  have hw : (fun s => P.w (u s) s - (1 + u s / 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have h1c : Continuous (fun z : ℂ => 1 + z) := by fun_prop
    have hrt1_t : Tendsto (fun s => rt (1 + u s)) (𝓝 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        (art.continuousAt.comp_of_eq h1c.continuousAt (by simp)).tendsto.comp hu_t
    have hrt1_bdd := isBigO_const_of_tendsto hrt1_t
    have h1 : (fun s => rt (1 + u s) * (rt (P.y (u s) s) - 1)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      simpa using hrt1_bdd.mul hw2
    refine (h1.add hw1).congr' (Eventually.of_forall fun s => by dsimp only [Channels.w]; ring) EventuallyEq.rfl
  -- Expand s * j(u s, s) = 2*c*s + c*s*(u s) + s^2/A + O(s^3)
  have hnum : (fun s => s * (1 + u s) + P.w (u s) s / P.c - (s + (1 + u s / 2) / P.c))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have hsu : (fun s => s * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      have := (isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hu
      refine this.congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
    have hwc : (fun s => (P.w (u s) s - (1 + u s / 2)) / P.c) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
      (hw.const_mul_left (P.c : ℂ)⁻¹).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
    refine (hsu.add hwc).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hinvA : (fun s : ℂ => (P.A - s ^ 2)⁻¹ - (P.A : ℂ)⁻¹) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have hAsc : Continuous (fun s : ℂ => (P.A : ℂ) - s ^ 2) := by fun_prop
    have hAs : Tendsto (fun s : ℂ => (P.A : ℂ) - s ^ 2) (𝓝 0) (𝓝 P.A) := by simpa using hAsc.tendsto 0
    have hinv := inv_isBigO_one hAs hAn
    refine (((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).const_mul_left (P.A : ℂ)⁻¹).mul hinv).congr'
      ?_ (Eventually.of_forall fun s => by simp)
    filter_upwards [hAs.eventually_ne hAn] with s hs
    field_simp [hs, hAn]; ring
  have hj : (fun s => P.j (u s) s - (2 * P.c + P.c * u s + s / P.A))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have hnum_bdd : (fun s => s * (1 + u s) + P.w (u s) s / P.c) =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
      have hwt : Tendsto (fun s => P.w (u s) s) (𝓝 0) (𝓝 1) := by
        simpa [Function.comp_def, Channels.w, Channels.y] using
          P.aw.continuousAt.tendsto.comp (hu_t.prodMk_nhds tendsto_id)
      have h1 : Tendsto (fun s => s * (1 + u s)) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_id.mul (tendsto_const_nhds.add hu_t)
      exact isBigO_const_of_tendsto (by simpa using h1.add (hwt.div_const (P.c : ℂ)))
    have h1 : (fun s => (s * (1 + u s) + P.w (u s) s / P.c) * ((P.A - s ^ 2)⁻¹ - (P.A : ℂ)⁻¹))
        =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      simpa using hnum_bdd.mul hinvA
    have h2 : (fun s => (s * (1 + u s) + P.w (u s) s / P.c - (s + (1 + u s / 2) / P.c)) * (P.A : ℂ)⁻¹)
        =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
      (hnum.const_mul_left (P.A : ℂ)⁻¹).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
    refine (h1.add h2).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only
    have heq : (s + (1 + u s / 2) / P.c) * (P.A : ℂ)⁻¹ = 2 * P.c + P.c * u s + s / P.A := by
      have h1 := P.inv_cA
      calc (s + (1 + u s / 2) / P.c) * (P.A : ℂ)⁻¹
          = ((P.c : ℂ) * P.A)⁻¹ * (1 + u s / 2) + s / P.A := by field_simp [hcn, hAn]; ring
        _ = (2 * P.c) * (1 + u s / 2) + s / P.A := by rw [h1]
        _ = 2 * P.c + P.c * u s + s / P.A := by ring
    rw [Channels.j, div_eq_mul_inv, ← heq]; ring
  have hsj : (fun s => s * P.j (u s) s - (2 * P.c * s + P.c * s * u s + s ^ 2 / P.A))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have := (isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hj
    refine this.congr' (Eventually.of_forall fun s => by dsimp only; ring)
      (Eventually.of_forall fun s => by dsimp only; ring)
  have hsj1 : (fun s => s * P.j (u s) s) =O[𝓝 (0 : ℂ)] (fun s => s) := by
    have hlead : (fun s => 2 * P.c * s + P.c * s * u s + s ^ 2 / P.A) =O[𝓝 (0 : ℂ)] (fun s => s) := by
      have ha : (fun s : ℂ => 2 * P.c * s) =O[𝓝 (0 : ℂ)] (fun s => s) :=
        (isBigO_refl _ _).const_mul_left _
      have hb : (fun s => P.c * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s) := by
        have h2 : (fun s => P.c * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
          (((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hu).const_mul_left (P.c : ℂ)).congr'
            (Eventually.of_forall fun s => by dsimp only; ring)
            (Eventually.of_forall fun s => by dsimp only; ring)
        exact h2.trans (isBigO_pow_id tendsto_id (by decide : 1 ≤ 2))
      have hc : (fun s : ℂ => s ^ 2 / P.A) =O[𝓝 (0 : ℂ)] (fun s => s) := by
        have h2 : (fun s : ℂ => s ^ 2 / P.A) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
          ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).const_mul_left (P.A : ℂ)⁻¹).congr'
            (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
        exact h2.trans (isBigO_pow_id tendsto_id (by decide : 1 ≤ 2))
      exact (ha.add hb).add hc
    exact ((hsj.trans (isBigO_pow_id tendsto_id (by decide : 1 ≤ 3))).add hlead).congr'
      (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hlog : (fun s => log (1 + s * P.j (u s) s) -
      (s * P.j (u s) s - (s * P.j (u s) s) ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using isBigO_comp_pow (m := 1) one_pos clog_taylor3 (by simpa using hsj1)
  have hsq : (fun s => (s * P.j (u s) s) ^ 2 / 2 - s ^ 2 / P.A) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hdiff : (fun s => s * P.j (u s) s - 2 * P.c * s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      have hsj2 := hsj.trans (isBigO_pow_le tendsto_id (by decide : 2 ≤ 3))
      have hb : (fun s => P.c * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
        (((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hu).const_mul_left (P.c : ℂ)).congr'
          (Eventually.of_forall fun s => by dsimp only; ring)
          (Eventually.of_forall fun s => by dsimp only; ring)
      have hc : (fun s : ℂ => s ^ 2 / P.A) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
        ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).const_mul_left (P.A : ℂ)⁻¹).congr'
          (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
      exact ((hsj2.add hb).add hc).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
    have hsum : (fun s => s * P.j (u s) s + 2 * P.c * s) =O[𝓝 (0 : ℂ)] (fun s => s) :=
      hsj1.add ((isBigO_refl _ _).const_mul_left _)
    have hmul := (hdiff.mul hsum).const_mul_left (2⁻¹ : ℂ)
    refine hmul.congr' (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => by dsimp only; ring)
    dsimp only
    have hc2 : 2 * (P.c : ℂ) ^ 2 = (P.A : ℂ)⁻¹ := by rw [P.c_sq]; field_simp [hAn]
    calc 2⁻¹ * ((s * P.j (u s) s - 2 * P.c * s) * (s * P.j (u s) s + 2 * P.c * s))
        = (s * P.j (u s) s) ^ 2 / 2 - 2 * (P.c : ℂ) ^ 2 * s ^ 2 := by ring
      _ = (s * P.j (u s) s) ^ 2 / 2 - s ^ 2 / P.A := by rw [hc2]; ring
  refine ((hlog.add hsj).sub hsq).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only; rw [P.q_log]; ring

private lemma b_expansion3 (O : P.OddData) {u : ℂ → ℂ} (hu : u =O[𝓝 (0 : ℂ)] (fun s => s)) :
    (fun s => P.b (u s) s / P.c -
      (1 - (O.b0 : ℂ) * s - u s / 2 +
        ((O.b0 : ℂ) ^ 2 / 2 + 1 / (4 * P.A)) * s ^ 2 + 3 / 8 * (u s) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hu_t : Tendsto u (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  let X (s : ℂ) := -(P.L : ℂ) * s * P.q (u s) s
  have hX : (fun s => X s - (-(O.b0 : ℂ) * s - (O.b0 : ℂ) / 2 * s * u s))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have := (P.sq_expansion3 hu).const_mul_left (-(P.L : ℂ))
    refine this.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [X]; rw [O.b0_eq]; ring
  have hX1 : X =O[𝓝 (0 : ℂ)] (fun s => s) := by
    have hlead : (fun s => -(O.b0 : ℂ) * s - (O.b0 : ℂ) / 2 * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s) := by
      have ha : (fun s : ℂ => -(O.b0 : ℂ) * s) =O[𝓝 (0 : ℂ)] (fun s => s) :=
        (isBigO_refl _ _).const_mul_left _
      have hb : (fun s => (O.b0 : ℂ) / 2 * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s) := by
        have h2 : (fun s => (O.b0 : ℂ) / 2 * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
          (((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hu).const_mul_left ((O.b0 : ℂ) / 2)).congr'
            (Eventually.of_forall fun s => by dsimp only; ring)
            (Eventually.of_forall fun s => by dsimp only; ring)
        exact h2.trans (isBigO_pow_id tendsto_id (by decide : 1 ≤ 2))
      exact ha.sub hb
    exact ((hX.trans (isBigO_pow_id tendsto_id (by decide : 1 ≤ 3))).add hlead).congr'
      (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hexp_raw : (fun s => exp (X s) - (1 + X s + (X s) ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using isBigO_comp_pow (m := 1) one_pos cexp_taylor3 (by simpa using hX1)
  have hXsq : (fun s => (X s) ^ 2 / 2 - (O.b0 : ℂ) ^ 2 / 2 * s ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hd : (fun s => X s - (-(O.b0 : ℂ) * s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      have hX2 := hX.trans (isBigO_pow_le tendsto_id (by decide : 2 ≤ 3))
      have hsu : (fun s => (O.b0 : ℂ) / 2 * s * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) :=
        (((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hu).const_mul_left ((O.b0 : ℂ) / 2)).congr'
          (Eventually.of_forall fun s => by dsimp only; ring)
          (Eventually.of_forall fun s => by dsimp only; ring)
      exact (hX2.sub hsu).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
    have hsum : (fun s => X s + (-(O.b0 : ℂ) * s)) =O[𝓝 (0 : ℂ)] (fun s => s) :=
      hX1.add ((isBigO_refl _ _).const_mul_left _)
    refine ((hd.mul hsum).const_mul_left (2⁻¹ : ℂ)).congr'
      (Eventually.of_forall fun s => by dsimp only; ring)
      (Eventually.of_forall fun s => by dsimp only; ring)
  have hexp : (fun s => exp (X s) -
      (1 - (O.b0 : ℂ) * s - (O.b0 : ℂ) / 2 * s * u s + (O.b0 : ℂ) ^ 2 / 2 * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
    ((hexp_raw.add hX).add hXsq).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hh3 := P.h_expansion3 hu
  let A (s : ℂ) := 1 - u s / 2 + 3 / 8 * (u s) ^ 2 + s ^ 2 / (4 * P.A)
  let B (s : ℂ) := 1 - (O.b0 : ℂ) * s - (O.b0 : ℂ) / 2 * s * u s + (O.b0 : ℂ) ^ 2 / 2 * s ^ 2
  have hA_bdd : A =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hc : Continuous (fun p : ℂ × ℂ => 1 - p.1 / 2 + 3 / 8 * p.1 ^ 2 + p.2 ^ 2 / (4 * P.A)) := by
      fun_prop
    have ht : Tendsto A (𝓝 0) (𝓝 1) := by
      simpa [A, Function.comp_def] using (hc.tendsto 0).comp (hu_t.prodMk_nhds tendsto_id)
    exact isBigO_const_of_tendsto ht
  have hexp_bdd : (fun s => exp (X s)) =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hXt : Tendsto X (𝓝 0) (𝓝 0) :=
      hX1.trans_tendsto (continuous_id.tendsto (0 : ℂ))
    have ht : Tendsto (fun s => exp (X s)) (𝓝 0) (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_exp.tendsto (0 : ℂ)).comp hXt
    exact isBigO_const_of_tendsto ht
  have hm1 : (fun s => (P.h (u s) s / P.c - A s) * exp (X s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using hh3.mul hexp_bdd
  have hm2 : (fun s => A s * (exp (X s) - B s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    simpa using hA_bdd.mul hexp
  have hAB : (fun s => A s * B s -
      (1 - (O.b0 : ℂ) * s - u s / 2 +
        ((O.b0 : ℂ) ^ 2 / 2 + 1 / (4 * P.A)) * s ^ 2 + 3 / 8 * (u s) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hs1 : (fun s => s * (u s) ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      ((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul (hu.pow 2)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
    have hs2 : (fun s => s ^ 2 * u s) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      ((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul hu).congr'
        EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
    have hs3 : (fun s => s ^ 3) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := isBigO_refl _ _
    have hs4 : (fun s => s ^ 4) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      isBigO_pow_le tendsto_id (by decide : 3 ≤ 4)
    have ht1 : (fun s => -(O.b0 : ℂ) / 8 * (s * (u s) ^ 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      hs1.const_mul_left _
    have ht2 : (fun s => -(O.b0 : ℂ) ^ 2 / 4 * (s ^ 2 * u s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      hs2.const_mul_left _
    have ht3 : (fun s => -(O.b0 : ℂ) / (4 * P.A) * s ^ 3) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      hs3.const_mul_left _
    have ht4 : (fun s => -3 * (O.b0 : ℂ) / 16 * (s * (u s) ^ 3)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have h4 : (fun s => -3 * (O.b0 : ℂ) / 16 * (s * (u s) ^ 3)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) :=
        (((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul (hu.pow 3)).const_mul_left (-3 * (O.b0 : ℂ) / 16)).congr'
          EventuallyEq.rfl
          (Eventually.of_forall fun s => by dsimp only; ring)
      exact h4.trans hs4
    have ht5 : (fun s => 3 * (O.b0 : ℂ) ^ 2 / 16 * (s ^ 2 * (u s) ^ 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have h4 : (fun s => 3 * (O.b0 : ℂ) ^ 2 / 16 * (s ^ 2 * (u s) ^ 2)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) :=
        (((isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).mul (hu.pow 2)).const_mul_left (3 * (O.b0 : ℂ) ^ 2 / 16)).congr'
          EventuallyEq.rfl
          (Eventually.of_forall fun s => by dsimp only; ring)
      exact h4.trans hs4
    have ht6 : (fun s => -(O.b0 : ℂ) / (8 * P.A) * (s ^ 3 * u s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
      have h4 : (fun s => -(O.b0 : ℂ) / (8 * P.A) * (s ^ 3 * u s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) :=
        (((isBigO_refl (fun s : ℂ => s ^ 3) (𝓝 0)).mul hu).const_mul_left (-(O.b0 : ℂ) / (8 * (P.A : ℂ)))).congr'
          EventuallyEq.rfl
          (Eventually.of_forall fun s => by dsimp only; ring)
      exact h4.trans hs4
    have ht7 : (fun s => (O.b0 : ℂ) ^ 2 / (8 * P.A) * s ^ 4) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
      hs4.const_mul_left _
    refine ((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).congr'
      (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [A, B]; ring
  refine ((hm1.add hm2).add hAB).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only [Channels.b, X]; ring

namespace Root
variable {P} (Z : P.Root)

private lemma z_bigO : Z.z =O[𝓝 (0 : ℂ)] (fun s => s) := by
  have h1 := Z.expansion.trans (isBigO_pow_id tendsto_id (by decide : 1 ≤ 2))
  have h2 : (fun s : ℂ => I * P.lam * s) =O[𝓝 (0 : ℂ)] (fun s => s) :=
    (isBigO_refl _ _).const_mul_left _
  exact (h1.add h2).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl

private lemma z_sq_expansion3 :
    (fun s : ℂ => (Z.z s) ^ 2 + (P.lam : ℂ) ^ 2 * s ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hsum : (fun s : ℂ => Z.z s + I * P.lam * s) =O[𝓝 (0 : ℂ)] (fun s => s) :=
    Z.z_bigO.add ((isBigO_refl _ _).const_mul_left _)
  refine (Z.expansion.mul hsum).congr' (Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => by dsimp only; ring)
  dsimp only
  linear_combination -(P.lam : ℂ) ^ 2 * s ^ 2 * I_sq

/-- Complex third-order pole position expansion:
`z(s) = i λ s + i λ (S₃/R - 3/(4A) + 5 λ²/8) s³ + O(s⁴)`. -/
theorem z_expansion (O : P.OddData) :
    (fun s : ℂ => Z.z s -
      (I * P.lam * s + I * P.lam *
        ((O.S3 : ℂ) / P.R - 3 / (4 * P.A) + 5 * (P.lam : ℂ) ^ 2 / 8) * s ^ 3))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
  have hD := P.D_expansion4 O Z.z_bigO
  have h0 : (fun s : ℂ => P.R * s + O.S3 * s ^ 3 +
      I * P.c * Z.z s * (1 + 3 * s ^ 2 / (4 * P.A) + 5 / 8 * (Z.z s) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    refine hD.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [Z.zero] with s hs
    simp [hs]
  have hz_s2 : (fun s : ℂ => (Z.z s - I * P.lam * s) * s ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have := Z.expansion.mul (isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0))
    refine this.congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
  have hz_cube : (fun s : ℂ => (Z.z s) ^ 3 - (I * P.lam * s) ^ 3) =O[𝓝 (0 : ℂ)] (fun s => s ^ 4) := by
    have hfac : (fun s : ℂ => (Z.z s) ^ 2 + Z.z s * (I * P.lam * s) + (I * P.lam * s) ^ 2)
        =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      have ha : (fun s => (Z.z s) ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := Z.z_bigO.pow 2
      have hb : (fun s => Z.z s * (I * P.lam * s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
        have := Z.z_bigO.mul ((isBigO_refl (fun s : ℂ => s) (𝓝 0)).const_mul_left (I * P.lam))
        exact this.congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
      have hc : (fun s : ℂ => (I * P.lam * s) ^ 2) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
        have := (isBigO_refl (fun s : ℂ => s ^ 2) (𝓝 0)).const_mul_left ((I * P.lam) ^ 2)
        exact this.congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
      exact (ha.add hb).add hc
    refine (Z.expansion.mul hfac).congr' (Eventually.of_forall fun s => by dsimp only; ring)
      (Eventually.of_forall fun s => by dsimp only; ring)
  have hcomb := (h0.sub (hz_s2.const_mul_left (I * P.c * (3 / (4 * (P.A : ℂ)))))).sub
    (hz_cube.const_mul_left (I * P.c * (5 / 8 : ℂ)))
  have hic : I * (P.c : ℂ) ≠ 0 := mul_ne_zero I_ne_zero P.cn
  have hRn : (P.R : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.rpos.ne'
  have hcn := P.cn
  refine (hcomb.const_mul_left (I * (P.c : ℂ))⁻¹).congr' (Eventually.of_forall fun s => ?_)
    EventuallyEq.rfl
  dsimp only
  have hclam : (P.c : ℂ) * P.lam = P.R := by
    rw [Channels.lam, ofReal_div]; field_simp [hcn]
  apply mul_left_cancel₀ hic
  rw [← mul_assoc, mul_inv_cancel₀ hic, one_mul]
  have h1 : I * (P.c : ℂ) * (I * P.lam) = -(P.R : ℂ) := by
    calc I * (P.c : ℂ) * (I * P.lam) = I ^ 2 * ((P.c : ℂ) * P.lam) := by ring
      _ = -(P.R : ℂ) := by rw [I_sq, hclam]; ring
  have h2 : I * (P.c : ℂ) * (I * P.lam * s) ^ 3 = (P.R : ℂ) * (P.lam : ℂ) ^ 2 * s ^ 3 := by
    calc I * (P.c : ℂ) * (I * P.lam * s) ^ 3
        = (I ^ 2) ^ 2 * ((P.c : ℂ) * P.lam) * (P.lam : ℂ) ^ 2 * s ^ 3 := by ring
      _ = (P.R : ℂ) * (P.lam : ℂ) ^ 2 * s ^ 3 := by rw [I_sq, hclam]; ring
  have h3 : (P.R : ℂ) * ((O.S3 : ℂ) / P.R - 3 / (4 * P.A) + 5 * (P.lam : ℂ) ^ 2 / 8) =
      (O.S3 : ℂ) - 3 * P.R / (4 * P.A) + 5 * P.R * (P.lam : ℂ) ^ 2 / 8 := by
    field_simp [hRn]
  calc P.R * s + O.S3 * s ^ 3 +
        I * P.c * Z.z s * (1 + 3 * s ^ 2 / (4 * P.A) + 5 / 8 * (Z.z s) ^ 2) -
        I * P.c * (3 / (4 * P.A)) * ((Z.z s - I * P.lam * s) * s ^ 2) -
        I * P.c * (5 / 8) * ((Z.z s) ^ 3 - (I * P.lam * s) ^ 3)
      = I * P.c * Z.z s + P.R * s + O.S3 * s ^ 3 +
          3 / (4 * P.A) * (I * P.c * (I * P.lam)) * s ^ 3 +
          5 / 8 * (I * P.c * (I * P.lam * s) ^ 3) := by ring
    _ = I * P.c * Z.z s + P.R * s +
          (O.S3 - 3 * P.R / (4 * P.A) + 5 * P.R * (P.lam : ℂ) ^ 2 / 8) * s ^ 3 := by
        rw [h1, h2]; ring
    _ = I * P.c * Z.z s - (I * P.c * (I * P.lam)) * s -
          (I * P.c * (I * P.lam)) *
            ((O.S3 : ℂ) / P.R - 3 / (4 * P.A) + 5 * (P.lam : ℂ) ^ 2 / 8) * s ^ 3 := by
        rw [h1, ← h3]; ring
    _ = I * P.c * (Z.z s - (I * P.lam * s + I * P.lam *
          ((O.S3 : ℂ) / P.R - 3 / (4 * P.A) + 5 * (P.lam : ℂ) ^ 2 / 8) * s ^ 3)) := by ring

/-- First expansion of p. 9 (Corollary 6):
`α / (λ s³) = 1 + (S₃/R - 3/(4A) + 5 λ²/8) s² + O(s³)`. -/
theorem alpha_expansion (O : P.OddData) :
    (fun s : ℝ => Z.alpha s / (P.lam * s ^ 3) -
      (1 + (O.S3 / P.R - 3 / (4 * P.A) + 5 * P.lam ^ 2 / 8) * s ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
  let a2 : ℝ := O.S3 / P.R - 3 / (4 * P.A) + 5 * P.lam ^ 2 / 8
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hz : (fun s : ℝ => Z.z s - (I * P.lam * s + I * P.lam * (a2 : ℂ) * (s : ℂ) ^ 3))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ => (s : ℂ) ^ 4) := by
    have := (Z.z_expansion O).comp_tendsto ht
    refine this.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [Function.comp_def, a2]; push_cast; ring
  have hln : (P.lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.lp.ne'
  obtain ⟨C, hC⟩ := isBigO_iff.mp hz
  refine isBigO_iff.mpr ⟨C / P.lam, ?_⟩
  filter_upwards [hC, Z.height, self_mem_nhdsWithin] with s hs hh hp
  change 0 < s at hp
  have hsn : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hreal : ((Z.alpha s / (P.lam * s ^ 3) - (1 + a2 * s ^ 2) : ℝ) : ℂ) =
      (-I) * (Z.z s - (I * P.lam * s + I * P.lam * (a2 : ℂ) * (s : ℂ) ^ 3)) / (P.lam * s) := by
    push_cast
    rw [hh.2.2]
    field_simp [hln, hsn]
    ring_nf
    simp [I_sq]; ring
  have hnorm : ‖Z.alpha s / (P.lam * s ^ 3) - (1 + a2 * s ^ 2)‖ =
      ‖Z.z s - (I * P.lam * s + I * P.lam * (a2 : ℂ) * (s : ℂ) ^ 3)‖ / (P.lam * s) := by
    rw [← Complex.norm_real, hreal, norm_div, norm_mul, norm_neg, norm_I, one_mul,
      norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg P.lp.le,
      Real.norm_of_nonneg hp.le]
  rw [hnorm, div_le_iff₀ (mul_pos P.lp hp)]
  calc ‖Z.z s - (I * P.lam * s + I * P.lam * (a2 : ℂ) * (s : ℂ) ^ 3)‖
      ≤ C * ‖(s : ℂ) ^ 4‖ := hs
    _ = C * s ^ 4 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le]
    _ = C / P.lam * ‖s ^ 3‖ * (P.lam * s) := by
        rw [Real.norm_of_nonneg (pow_nonneg hp.le 3)]
        field_simp [P.lp.ne']

/-- Second expansion of p. 9 (Corollary 6, odd `L`):
`N(u_*, s) / (-2 i c) = 1 - μ s + (b₀²/2 + 1/(4A) - 3 λ²/8) s² + O(s³)`. -/
theorem N_expansion (O : P.OddData) :
    (fun s : ℂ => P.N (Z.z s, s) / (-2 * I * P.c) -
      (1 - (O.mu : ℂ) * s + ((O.b0 : ℂ) ^ 2 / 2 + 1 / (4 * P.A) - 3 * (P.lam : ℂ) ^ 2 / 8) * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hu := Z.z_bigO
  have hu_t : Tendsto Z.z (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  -- Regular numerator: s * Nreg(A - s^2, s^2 * z s) - s * Nreg(A, 0) = O(s^3)
  have hnreg : (fun s : ℂ => P.Nreg (P.coords (Z.z s, s)) - P.Nreg (P.A, 0))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
    have hdiff := P.an.differentiableAt.isBigO_sub
    have hc : Tendsto (fun s : ℂ => P.coords (Z.z s, s)) (𝓝 0) (𝓝 ((P.A : ℂ), 0)) := by
      simpa [Function.comp_def, P.co_zero] using
        P.coordinates.continuousAt.tendsto.comp (hu_t.prodMk_nhds tendsto_id)
    have h1 := hdiff.comp_tendsto hc
    have h2 : (fun s : ℂ => P.coords (Z.z s, s) - ((P.A : ℂ), 0)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 2) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [hu_t.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with s hs
      rw [dist_zero_right] at hs
      have hsub : P.coords (Z.z s, s) - ((P.A : ℂ), 0) = (-s ^ 2, s ^ 2 * Z.z s) := by
        ext <;> simp [Channels.coords]
      rw [hsub, Prod.norm_def, one_mul, norm_neg, norm_mul]
      exact max_le le_rfl (by
        calc ‖s ^ 2‖ * ‖Z.z s‖ ≤ ‖s ^ 2‖ * 1 := mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
          _ = ‖s ^ 2‖ := mul_one _)
    exact h1.trans h2
  have hnreg_term : (fun s : ℂ => s * P.Nreg (P.coords (Z.z s, s)) / (-2 * I * P.c) -
      (-((P.Nreg (P.A, 0)).im : ℂ) / (2 * P.c) * s)) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have h1 := ((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul hnreg).const_mul_left ((-2 * I * P.c)⁻¹)
    have hcn := P.cn
    let v : ℝ := (P.Nreg (P.A, 0)).im
    have hnr : P.Nreg (P.A, 0) = (v : ℂ) * I := O.nreg_eq
    refine h1.congr' (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => by dsimp only; ring)
    dsimp only; change (-2 * I * P.c)⁻¹ * (s * (P.Nreg (P.coords (Z.z s, s)) - P.Nreg (P.A, 0))) =
      s * P.Nreg (P.coords (Z.z s, s)) / (-2 * I * P.c) - (-(v : ℂ) / (2 * P.c) * s)
    rw [hnr]
    field_simp [hcn, I_ne_zero]; ring
  -- Special channel terms: (b(z, s) + b(-z, s)) / (2 c)
  have hbp := P.b_expansion3 O hu
  have hbm := P.b_expansion3 O hu.neg_left
  have hb_even : (fun s : ℂ => (P.b (Z.z s) s + P.b (-Z.z s) s) / (2 * P.c) -
      (1 - (O.b0 : ℂ) * s + ((O.b0 : ℂ) ^ 2 / 2 + 1 / (4 * P.A)) * s ^ 2 + 3 / 8 * (Z.z s) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    refine ((hbp.add hbm).const_mul_left (2⁻¹ : ℂ)).congr' (Eventually.of_forall fun s => ?_)
      EventuallyEq.rfl
    dsimp only; ring
  have hz2 := Z.z_sq_expansion3.const_mul_left (3 / 8 : ℂ)
  refine ((hnreg_term.add hb_even).add hz2).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only
  have hcn := P.cn
  have hmu : (O.mu : ℂ) = (O.b0 : ℂ) + ((P.Nreg (P.A, 0)).im : ℂ) / (2 * P.c) := by
    simp [OddData.mu]
  rw [Channels.N, O.sigma_eq, hmu]
  field_simp [hcn, I_ne_zero]
  ring

/-- Third expansion of p. 9 (Corollary 6):
`∂_u D(u_*, s) / (i c) = 1 + (3/(4A) - 15 λ²/8) s² + O(s³)`. -/
theorem dD_expansion :
    (fun s : ℂ => deriv (fun u => P.D (u, s)) (Z.z s) / (I * P.c) -
      (1 + (3 / (4 * P.A) - 15 * (P.lam : ℂ) ^ 2 / 8) * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hu := Z.z_bigO
  have hu_t : Tendsto Z.z (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using hu.trans_tendsto (continuous_id.tendsto (0 : ℂ))
  -- Exact derivative formula near s = 0
  have hderiv_eq : ∀ᶠ s : ℂ in 𝓝 0,
      deriv (fun u => P.D (u, s)) (Z.z s) =
        s ^ 3 * fderiv ℂ P.Dreg (P.coords (Z.z s, s)) (0, 1) -
        I * ((-P.h (Z.z s) s / 2 * ((1 + Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (Z.z s) s)⁻¹)) +
             (-P.h (-Z.z s) s / 2 * ((1 + -Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (-Z.z s) s)⁻¹))) := by
    have hs2 : Tendsto (fun s : ℂ => s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℂ)
    have hc : Tendsto (fun s : ℂ => P.coords (Z.z s, s)) (𝓝 0) (𝓝 ((P.A : ℂ), 0)) := by
      have h1 : Tendsto (fun s : ℂ => (P.A : ℂ) - s ^ 2) (𝓝 0) (𝓝 (P.A : ℂ)) := by
        simpa using tendsto_const_nhds.sub hs2
      have h2 : Tendsto (fun s : ℂ => s ^ 2 * Z.z s) (𝓝 0) (𝓝 0) := by
        simpa using hs2.mul hu_t
      exact h1.prodMk_nhds h2
    have h1p : Tendsto (fun s : ℂ => 1 + Z.z s) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hu_t
    have h1m : Tendsto (fun s : ℂ => 1 + -Z.z s) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hu_t.neg
    have hyp : Tendsto (fun s : ℂ => P.y (Z.z s) s) (𝓝 0) (𝓝 1) := by
      have ht1 : Tendsto (fun s : ℂ => s ^ 2 * (Z.z s - 1) / (2 * P.A)) (𝓝 0) (𝓝 0) := by
        simpa using (hs2.mul (hu_t.sub tendsto_const_nhds)).div_const (2 * (P.A : ℂ))
      simpa [Channels.y] using tendsto_const_nhds.add ht1
    have hym : Tendsto (fun s : ℂ => P.y (-Z.z s) s) (𝓝 0) (𝓝 1) := by
      have ht1 : Tendsto (fun s : ℂ => s ^ 2 * (-Z.z s - 1) / (2 * P.A)) (𝓝 0) (𝓝 0) := by
        simpa using (hs2.mul (hu_t.neg.sub tendsto_const_nhds)).div_const (2 * (P.A : ℂ))
      simpa [Channels.y] using tendsto_const_nhds.add ht1
    filter_upwards [hc.eventually (P.ad.eventually_analyticAt),
      h1p.eventually (isOpen_slitPlane.eventually_mem (by simp)),
      h1m.eventually (isOpen_slitPlane.eventually_mem (by simp)),
      hyp.eventually (isOpen_slitPlane.eventually_mem (by simp)),
      hym.eventually (isOpen_slitPlane.eventually_mem (by simp))] with s had h1 h2 h3 h4
    have hd_reg : HasDerivAt (fun u => s * P.Dreg (P.coords (u, s)))
        (s ^ 3 * fderiv ℂ P.Dreg (P.coords (Z.z s, s)) (0, 1)) (Z.z s) := by
      have hco : HasDerivAt (fun u => P.coords (u, s)) (0, s ^ 2) (Z.z s) := by
        have := (hasDerivAt_const (Z.z s) ((P.A : ℂ) - s ^ 2)).prodMk
          ((hasDerivAt_id' (Z.z s)).const_mul (s ^ 2))
        simpa [Channels.coords] using this
      have hc1 : HasDerivAt (fun u => P.Dreg (P.coords (u, s)))
          (fderiv ℂ P.Dreg (P.coords (Z.z s, s)) (0, s ^ 2)) (Z.z s) :=
        had.differentiableAt.hasFDerivAt.comp_hasDerivAt (Z.z s) hco
      have hc2 := hc1.const_mul s
      refine hc2.congr_deriv ?_
      have hsmul : ((0 : ℂ), s ^ 2) = s ^ 2 • ((0 : ℂ), 1) := by ext <;> simp
      rw [hsmul, map_smul, smul_eq_mul]; ring
    have hdp := P.hasDerivAt_h h1 h3
    have hdm : HasDerivAt (fun u => P.h (-u) s)
        (-(-P.h (-Z.z s) s / 2 * ((1 + -Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (-Z.z s) s)⁻¹))) (Z.z s) := by
      simpa [Function.comp_def] using (P.hasDerivAt_h h2 h4).comp (Z.z s) (hasDerivAt_id' (Z.z s)).neg
    have hfull : HasDerivAt (fun u => P.D (u, s))
        (s ^ 3 * fderiv ℂ P.Dreg (P.coords (Z.z s, s)) (0, 1) -
          I * ((-P.h (Z.z s) s / 2 * ((1 + Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (Z.z s) s)⁻¹)) +
               (-P.h (-Z.z s) s / 2 * ((1 + -Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (-Z.z s) s)⁻¹))))
        (Z.z s) := by
      have hd := hd_reg.sub ((hdp.sub hdm).const_mul I)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => rfl)).congr_deriv ?_
      ring
    exact hfull.deriv
  -- Regular derivative term is O(s^3)
  have hreg_term : (fun s : ℂ => s ^ 3 * fderiv ℂ P.Dreg (P.coords (Z.z s, s)) (0, 1) / (I * P.c))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hfd_cont : ContinuousAt (fun p : ℂ × ℂ => fderiv ℂ P.Dreg p (0, 1)) ((P.A : ℂ), 0) :=
      ((P.ad.contDiffAt (n := 1)).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
    have hc : Tendsto (fun s : ℂ => P.coords (Z.z s, s)) (𝓝 0) (𝓝 ((P.A : ℂ), 0)) := by
      simpa [Function.comp_def, P.co_zero] using
        P.coordinates.continuousAt.tendsto.comp (hu_t.prodMk_nhds tendsto_id)
    have hbdd : (fun s : ℂ => fderiv ℂ P.Dreg (P.coords (Z.z s, s)) (0, 1) / (I * P.c))
        =O[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) :=
      isBigO_const_of_tendsto ((hfd_cont.tendsto.comp hc).div_const (I * P.c))
    refine ((isBigO_refl (fun s : ℂ => s ^ 3) (𝓝 0)).mul hbdd).congr'
      (Eventually.of_forall fun s => by dsimp only; ring) (Eventually.of_forall fun s => by simp)
  -- Special channel derivative terms
  have hp := P.h_deriv_expansion3 hu
  have hm := P.h_deriv_expansion3 hu.neg_left
  have hspec : (fun s : ℂ =>
      (-I * ((-P.h (Z.z s) s / 2 * ((1 + Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (Z.z s) s)⁻¹)) +
             (-P.h (-Z.z s) s / 2 * ((1 + -Z.z s)⁻¹ + (s ^ 2 / (2 * P.A)) * (P.y (-Z.z s) s)⁻¹)))) / (I * P.c) -
      (1 + 15 / 8 * (Z.z s) ^ 2 + 3 * s ^ 2 / (4 * P.A))) =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
    have hcn := P.cn
    refine (hp.add hm).neg_left.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only; field_simp [hcn, I_ne_zero]; ring
  have hz2 := Z.z_sq_expansion3.const_mul_left (15 / 8 : ℂ)
  refine ((hreg_term.add hspec).add hz2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hderiv_eq] with s hs
  rw [hs]; ring

/-- Residue expansion for odd `L`:
`r(s) / (-2) = 1 - μ s + (b₀²/2 - 1/(2A) + 3 λ²/2) s² + O(s³)`. -/
theorem r_expansion (O : P.OddData) :
    (fun s : ℂ => Z.r s / (-2) -
      (1 - (O.mu : ℂ) * s + ((O.b0 : ℂ) ^ 2 / 2 - 1 / (2 * P.A) + 3 * (P.lam : ℂ) ^ 2 / 2) * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) := by
  have hN := Z.N_expansion O
  have hD := Z.dD_expansion
  have hN' : (fun s : ℂ => P.N (Z.z s, s) / (-2 * I * P.c) -
      (1 + (-(O.mu : ℂ)) * s + ((O.b0 : ℂ) ^ 2 / 2 + 1 / (4 * P.A) - 3 * (P.lam : ℂ) ^ 2 / 8) * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
    hN.congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hD' : (fun s : ℂ => deriv (fun u => P.D (u, s)) (Z.z s) / (I * P.c) -
      (1 + 0 * s + (3 / (4 * P.A) - 15 * (P.lam : ℂ) ^ 2 / 8) * s ^ 2))
      =O[𝓝 (0 : ℂ)] (fun s => s ^ 3) :=
    hD.congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hq := taylor3_div tendsto_id hN' hD'
  have hcn := P.cn
  refine hq.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only; rw [Z.residue]
  have hdiv : P.N (Z.z s, s) / (-2 * I * P.c) / (deriv (fun u => P.D (u, s)) (Z.z s) / (I * P.c)) =
      P.N (Z.z s, s) / deriv (fun u => P.D (u, s)) (Z.z s) / (-2) := by
    by_cases hd : deriv (fun u => P.D (u, s)) (Z.z s) = 0
    · simp [hd]
    · field_simp [hd, hcn, I_ne_zero]
  rw [hdiv]; ring

/-- Explicit three-term expansion of the exact pole energy `Z.poleEnergy s` for odd `L`:
`Z.poleEnergy s = (s⁻² - 2 μ s⁻¹)/λ² + 7/4 + (μ² + b₀² + 1/(2A) - 2 S₃/R)/λ² + O(s)`. -/
theorem poleEnergy_expansion (O : P.OddData) :
    (fun s : ℝ => Z.poleEnergy s -
      ((s ^ (-2 : ℤ) - 2 * O.mu * s ^ (-1 : ℤ)) / P.lam ^ 2 +
        (7 / 4 + (O.mu ^ 2 + O.b0 ^ 2 + 1 / (2 * P.A) - 2 * O.S3 / P.R) / P.lam ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun s => s) := by
  let a2 : ℝ := O.S3 / P.R - 3 / (4 * P.A) + 5 * P.lam ^ 2 / 8
  let r2 : ℝ := O.b0 ^ 2 / 2 - 1 / (2 * P.A) + 3 * P.lam ^ 2 / 2
  have hl : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  -- Step 1: ‖r(s)/(-2)‖^2 = 1 - 2 μ s + (μ² + 2 r2) s² + O(s³)
  have hnorm_sq : (fun s : ℝ => ‖Z.r s / (-2)‖ ^ 2 -
      (1 + (-2 * O.mu) * s + (O.mu ^ 2 + 2 * r2) * s ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
    let p (s : ℝ) := 1 - O.mu * s + r2 * s ^ 2
    let e (s : ℝ) : ℂ := Z.r s / (-2) - (p s : ℂ)
    have he : e =O[𝓝[>] (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
      have hc := (Z.r_expansion O).comp_tendsto ht
      obtain ⟨C, hC⟩ := isBigO_iff.mp hc
      refine isBigO_iff.mpr ⟨C, hC.mono fun s hs => ?_⟩
      have heq : e s = Z.r s / (-2) -
          (1 - (O.mu : ℂ) * s + ((O.b0 : ℂ) ^ 2 / 2 - 1 / (2 * P.A) + 3 * (P.lam : ℂ) ^ 2 / 2) * (s : ℂ) ^ 2) := by
        simp only [e, p, r2]; push_cast; ring
      rw [heq]
      simpa [Function.comp_def, norm_pow, Complex.norm_real] using hs
    have hp_bdd : p =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
      have hc : Continuous p := by unfold p; fun_prop
      exact isBigO_const_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hre : (fun s => (e s).re) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
      obtain ⟨C, hC⟩ := isBigO_iff.mp he
      exact isBigO_iff.mpr ⟨C, hC.mono fun s hs => by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans hs⟩
    have he2 : (fun s => ‖e s‖ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
      have h6 : (fun s => ‖e s‖ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 6) :=
        (he.norm_left.pow 2).congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
      exact h6.trans (isBigO_pow_le hl (by decide : 3 ≤ 6))
    have hdiff : (fun s : ℝ => ‖Z.r s / (-2)‖ ^ 2 - (p s) ^ 2) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
      have ht1 : (fun s => 2 * p s * (e s).re) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
        simpa [mul_assoc] using (hp_bdd.mul hre).const_mul_left 2
      refine (ht1.add he2).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
      dsimp only
      have hsplit : Z.r s / (-2) = (p s : ℂ) + e s := by simp [e]
      rw [hsplit, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have hpoly : (fun s : ℝ => (p s) ^ 2 - (1 + (-2 * O.mu) * s + (O.mu ^ 2 + 2 * r2) * s ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
      have hfac : (fun s : ℝ => -2 * O.mu * r2 + r2 ^ 2 * s) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
        have hc : Continuous (fun s : ℝ => -2 * O.mu * r2 + r2 ^ 2 * s) := by fun_prop
        exact isBigO_const_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      refine ((isBigO_refl (fun s : ℝ => s ^ 3) (𝓝[>] (0 : ℝ))).mul hfac).congr'
        (Eventually.of_forall fun s => by dsimp only [p]; ring)
        (Eventually.of_forall fun s => by simp)
    exact (hdiff.add hpoly).congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  -- Step 2: sinh(α(s)) / (λ s³) = 1 + a2 s² + O(s³)
  have hsinh : (fun s : ℝ => Real.sinh (Z.alpha s) / (P.lam * s ^ 3) - (1 + 0 * s + a2 * s ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
    have ha_exp := Z.alpha_expansion O
    have ha_bigO : Z.alpha =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
      have hbdd : (fun s : ℝ => Z.alpha s / (P.lam * s ^ 3)) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
        have h0 : Tendsto (fun s : ℝ => s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun s : ℝ => 1 + a2 * s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hc : Continuous (fun s : ℝ => 1 + a2 * s ^ 2) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact isBigO_const_of_tendsto (by simpa [a2] using (ha_exp.trans_tendsto h0).add h1)
      have hmul := hbdd.mul ((isBigO_refl (fun s : ℝ => s ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left P.lam)
      refine hmul.congr' ?_ (Eventually.of_forall fun s => by simp)
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      have hne : P.lam * s ^ 3 ≠ 0 := mul_ne_zero P.lp.ne' (pow_ne_zero 3 hs.ne')
      exact div_mul_cancel₀ (Z.alpha s) hne
    have ha_t : Tendsto Z.alpha (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => s ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact ha_bigO.trans_tendsto h0
    have hs_diff : (fun s : ℝ => Real.sinh (Z.alpha s) - Z.alpha s) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 9) := by
      have h1 := sinh_taylor3.comp_tendsto ha_t
      have h2 := ha_bigO.pow 3
      refine (h1.trans h2).congr' EventuallyEq.rfl (Eventually.of_forall fun s => by dsimp only; ring)
    have hs_div : (fun s : ℝ => (Real.sinh (Z.alpha s) - Z.alpha s) / (P.lam * s ^ 3))
        =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) := by
      obtain ⟨C, hC⟩ := isBigO_iff.mp hs_diff
      have h6 : (fun s : ℝ => (Real.sinh (Z.alpha s) - Z.alpha s) / (P.lam * s ^ 3))
          =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 6) := by
        refine isBigO_iff.mpr ⟨C / P.lam, ?_⟩
        filter_upwards [hC, self_mem_nhdsWithin] with s hs hp
        change 0 < s at hp
        rw [norm_div, Real.norm_of_nonneg (mul_pos P.lp (pow_pos hp 3)).le,
          div_le_iff₀ (mul_pos P.lp (pow_pos hp 3))]
        calc ‖Real.sinh (Z.alpha s) - Z.alpha s‖ ≤ C * ‖s ^ 9‖ := hs
          _ = C * s ^ 9 := by rw [Real.norm_of_nonneg (pow_nonneg hp.le 9)]
          _ = C / P.lam * ‖s ^ 6‖ * (P.lam * s ^ 3) := by
              rw [Real.norm_of_nonneg (pow_nonneg hp.le 6)]
              field_simp [P.lp.ne']
      exact h6.trans (isBigO_pow_le hl (by decide : 3 ≤ 6))
    refine (hs_div.add ha_exp).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [a2]; ring
  -- Step 3: square denominator and take quotient
  have hden_sq := taylor3_mul hl hsinh hsinh
  have hden_sq' : (fun s : ℝ => (Real.sinh (Z.alpha s) / (P.lam * s ^ 3)) ^ 2 -
      (1 + 0 * s + (2 * a2) * s ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ 3) :=
    hden_sq.congr' (Eventually.of_forall fun s => by dsimp only; ring) EventuallyEq.rfl
  have hquot := taylor3_div hl hnorm_sq hden_sq'
  -- Step 4: divide by λ² s²
  obtain ⟨C, hC⟩ := isBigO_iff.mp hquot
  refine isBigO_iff.mpr ⟨C / P.lam ^ 2, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  have hsn : s ≠ 0 := hp.ne'
  have hln : P.lam ≠ 0 := P.lp.ne'
  have hpe : Z.poleEnergy s =
      ‖Z.r s / (-2)‖ ^ 2 / (Real.sinh (Z.alpha s) / (P.lam * s ^ 3)) ^ 2 / (P.lam ^ 2 * s ^ 2) := by
    rw [poleEnergy, norm_div]
    have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    by_cases hsh : Real.sinh (Z.alpha s) = 0
    · simp [hsh]
    · field_simp [hsh, hln, hsn]; ring
  have hcoeff : O.mu ^ 2 + 2 * r2 - 2 * a2 =
      7 / 4 * P.lam ^ 2 + (O.mu ^ 2 + O.b0 ^ 2 + 1 / (2 * P.A) - 2 * O.S3 / P.R) := by
    simp only [r2, a2]; ring
  have hmain_eq : Z.poleEnergy s -
      ((s ^ (-2 : ℤ) - 2 * O.mu * s ^ (-1 : ℤ)) / P.lam ^ 2 +
        (7 / 4 + (O.mu ^ 2 + O.b0 ^ 2 + 1 / (2 * P.A) - 2 * O.S3 / P.R) / P.lam ^ 2)) =
      (‖Z.r s / (-2)‖ ^ 2 / (Real.sinh (Z.alpha s) / (P.lam * s ^ 3)) ^ 2 -
        (1 + (-2 * O.mu - 0) * s + (O.mu ^ 2 + 2 * r2 - 2 * a2 - 0 * (-2 * O.mu - 0)) * s ^ 2)) /
        (P.lam ^ 2 * s ^ 2) := by
    rw [hpe, show s ^ (-2 : ℤ) = (s ^ 2)⁻¹ by norm_num [zpow_neg],
      show s ^ (-1 : ℤ) = s⁻¹ by simp]
    rw [show O.mu ^ 2 + 2 * r2 - 2 * a2 - 0 * (-2 * O.mu - 0) =
        7 / 4 * P.lam ^ 2 + (O.mu ^ 2 + O.b0 ^ 2 + 1 / (2 * P.A) - 2 * O.S3 / P.R) by
      linarith [hcoeff]]
    field_simp [hln, hsn]; ring
  rw [hmain_eq, norm_div, Real.norm_of_nonneg (mul_pos (sq_pos_of_pos P.lp) (sq_pos_of_pos hp)).le,
    div_le_iff₀ (mul_pos (sq_pos_of_pos P.lp) (sq_pos_of_pos hp))]
  calc ‖‖Z.r s / (-2)‖ ^ 2 / (Real.sinh (Z.alpha s) / (P.lam * s ^ 3)) ^ 2 -
          (1 + (-2 * O.mu - 0) * s + (O.mu ^ 2 + 2 * r2 - 2 * a2 - 0 * (-2 * O.mu - 0)) * s ^ 2)‖
      ≤ C * ‖s ^ 3‖ := hs
    _ = C * s ^ 3 := by rw [Real.norm_of_nonneg (pow_nonneg hp.le 3)]
    _ = C / P.lam ^ 2 * ‖s‖ * (P.lam ^ 2 * s ^ 2) := by
        rw [Real.norm_of_nonneg hp.le]
        field_simp [hln]

/-- Corollary 6, Eq. (22) (p. 9):
Explicit three-term expansion of the one-sided first-moment excess `Δ_∞⁻` for odd distance `L`,
combining `poleEnergy_expansion` (`7/4`) with `finite_part` (`-3/2`) to yield `1/4`. -/
theorem corollary6 (O : P.OddData) (X : Z.Data) :
    (fun s : ℝ => Z.delta X s -
      (s ^ (-2 : ℤ) - 2 * O.mu * s ^ (-1 : ℤ)) / P.lam ^ 2 -
      (1 / 4 + (O.mu ^ 2 + O.b0 ^ 2 + 1 / (2 * P.A) - 2 * O.S3 / P.R) / P.lam ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun s => s) := by
  have hfp := Z.finite_part X
  have hpe := Z.poleEnergy_expansion O
  refine (hfp.add hpe).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
  dsimp only; rw [O.o_re_eq]; ring

end Root
end Channels
end QD
