module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate Real InnerProductSpace BigOperators

namespace QD.Model

/-!
# Tight-binding renewal equation and norm-loss recursion (Paper pp. 1, 3)

We work in the momentum-space representation `L²(𝕋)` (`Lp ℂ 2 haarAddCircle` on
`AddCircle (2 * π)`), where the site basis `|j⟩` is the orthonormal Fourier basis
`fourierLp 2 j` (`k ↦ e^{i j k}`), and the unitary step operator `U = e^{-i H τ / ħ}`
acts by multiplication with `e^{i a cos k}` (`a = 2 γ τ / ħ`).
-/

section AbstractRenewal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Survival projection `Q = 1 - |e₀⟩⟨e₀|` onto the orthogonal complement of `e₀`. -/
def survProj (e₀ : H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H -
    (innerSL ℂ e₀).smulRight e₀

@[simp] lemma survProj_apply (e₀ x : H) :
    survProj e₀ x = x - ⟪e₀, x⟫_ℂ • e₀ := rfl

lemma inner_survProj_self (e₀ : H) (he₀ : ‖e₀‖ = 1) (x : H) :
    ⟪e₀, survProj e₀ x⟫_ℂ = 0 := by
  simp [survProj_apply, inner_sub_right, inner_smul_right, he₀]

lemma norm_sq_decompose (e₀ : H) (he₀ : ‖e₀‖ = 1) (x : H) :
    ‖x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖survProj e₀ x‖ ^ 2 := by
  have hdecomp : x = ⟪e₀, x⟫_ℂ • e₀ + survProj e₀ x := by
    simp [survProj_apply]
  have horth : ⟪⟪e₀, x⟫_ℂ • e₀, survProj e₀ x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_survProj_self e₀ he₀ x, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hdecomp] at hpyth
  rw [norm_smul, he₀, mul_one] at hpyth
  simpa [pow_two] using hpyth

/-- First-detection amplitude `φ_n = ⟨e₀ | U (Q U)^{n-1} | ψ⟩` for `n ≥ 1`, and `0` for `n = 0`. -/
def firstAmp (e₀ : H) (U : H →L[ℂ] H) (ψ : H) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ⟪e₀, U ((((survProj e₀).comp U) ^ n) ψ)⟫_ℂ

/-- Telescoping norm loss: `∑_{n=1}^N |φ_n|^2 = ‖ψ‖^2 - ‖(Q U)^N ψ‖^2`. -/
theorem norm_recursion (e₀ : H) (he₀ : ‖e₀‖ = 1)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (ψ : H) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖firstAmp e₀ U ψ n‖ ^ 2 =
      ‖ψ‖ ^ 2 - ‖(((survProj e₀).comp U) ^ N) ψ‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    set v := (((survProj e₀).comp U) ^ N) ψ
    have hstep : (((survProj e₀).comp U) ^ (N + 1)) ψ = survProj e₀ (U v) := by
      rw [pow_succ']
      rfl
    have hnorm : ‖v‖ ^ 2 = ‖firstAmp e₀ U ψ (N + 1)‖ ^ 2 + ‖survProj e₀ (U v)‖ ^ 2 := by
      rw [← hU v]
      exact norm_sq_decompose e₀ he₀ (U v)
    rw [hstep]
    linarith

theorem sum_firstAmp_sq_le (e₀ : H) (he₀ : ‖e₀‖ = 1)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (ψ : H) (hψ : ‖ψ‖ = 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖firstAmp e₀ U ψ n‖ ^ 2 ≤ 1 := by
  rw [norm_recursion e₀ he₀ U hU ψ N, hψ]
  nlinarith [sq_nonneg ‖(((survProj e₀).comp U) ^ N) ψ‖]

theorem summable_firstAmp_sq (e₀ : H) (he₀ : ‖e₀‖ = 1)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (ψ : H) (hψ : ‖ψ‖ = 1) :
    Summable (fun n : ℕ => ‖firstAmp e₀ U ψ n‖ ^ 2) := by
  refine summable_of_sum_range_le (c := 1) (fun n => sq_nonneg _) (fun N => ?_)
  cases N with
  | zero => simp
  | succ N =>
    have h0 : firstAmp e₀ U ψ 0 = 0 := rfl
    have hsub : ∑ n ∈ Finset.range (N + 1), ‖firstAmp e₀ U ψ n‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ‖firstAmp e₀ U ψ n‖ ^ 2 := by
      rw [Finset.sum_range_succ', h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      refine Finset.sum_nbij (fun a : ℕ => a + 1) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨b - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro a _; rfl
    rw [hsub]
    exact sum_firstAmp_sq_le e₀ he₀ U hU ψ hψ N

theorem tsum_firstAmp_sq_le_one (e₀ : H) (he₀ : ‖e₀‖ = 1)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (ψ : H) (hψ : ‖ψ‖ = 1) :
    ∑' n : ℕ, ‖firstAmp e₀ U ψ n‖ ^ 2 ≤ 1 := by
  refine (summable_firstAmp_sq e₀ he₀ U hU ψ hψ).tsum_le_of_sum_range_le (fun N => ?_)
  cases N with
  | zero => simp
  | succ N =>
    have h0 : firstAmp e₀ U ψ 0 = 0 := rfl
    rw [Finset.sum_range_succ', h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hsub : ∑ x ∈ Finset.range N, ‖firstAmp e₀ U ψ (x + 1)‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ‖firstAmp e₀ U ψ n‖ ^ 2 := by
      refine Finset.sum_nbij (fun a : ℕ => a + 1) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨b - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro a _; rfl
    rw [hsub]
    exact sum_firstAmp_sq_le e₀ he₀ U hU ψ hψ N

lemma norm_firstAmp_le_one (e₀ : H) (he₀ : ‖e₀‖ = 1)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (ψ : H) (hψ : ‖ψ‖ = 1) (n : ℕ) :
    ‖firstAmp e₀ U ψ n‖ ≤ 1 := by
  have hle : ‖firstAmp e₀ U ψ n‖ ^ 2 ≤ 1 := by
    calc ‖firstAmp e₀ U ψ n‖ ^ 2
        ≤ ∑' k : ℕ, ‖firstAmp e₀ U ψ k‖ ^ 2 :=
          (summable_firstAmp_sq e₀ he₀ U hU ψ hψ).le_tsum n (fun k _ => sq_nonneg _)
      _ ≤ 1 := tsum_firstAmp_sq_le_one e₀ he₀ U hU ψ hψ
  nlinarith [norm_nonneg (firstAmp e₀ U ψ n)]

/-- Operator decomposition at the first visit to `e₀`:
`U^n ψ = (Q U)^n ψ + ∑_{j=1}^n φ_j • U^{n-j} e₀`. -/
lemma pow_apply_decompose (e₀ : H) (U : H →L[ℂ] H) (ψ : H) (n : ℕ) :
    (U ^ n) ψ = (((survProj e₀).comp U) ^ n) ψ +
      ∑ j ∈ Finset.Icc 1 n, firstAmp e₀ U ψ j • (U ^ (n - j)) e₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (U ^ (n + 1)) ψ = U ((U ^ n) ψ) := by rw [pow_succ']; rfl
    rw [hpow, ih, map_add, map_sum]
    have h1 : U ((((survProj e₀).comp U) ^ n) ψ) =
        (((survProj e₀).comp U) ^ (n + 1)) ψ + firstAmp e₀ U ψ (n + 1) • e₀ := by
      have hdecomp : U ((((survProj e₀).comp U) ^ n) ψ) =
          survProj e₀ (U ((((survProj e₀).comp U) ^ n) ψ)) +
            ⟪e₀, U ((((survProj e₀).comp U) ^ n) ψ)⟫_ℂ • e₀ := by
        simp [survProj_apply]
      simp [pow_succ', firstAmp]
    rw [h1]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : n + 1 ∉ Finset.Icc 1 n)]
    have hsum : ∑ x ∈ Finset.Icc 1 n, U (firstAmp e₀ U ψ x • (U ^ (n - x)) e₀) =
        ∑ x ∈ Finset.Icc 1 n, firstAmp e₀ U ψ x • (U ^ (n + 1 - x)) e₀ := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [Finset.mem_Icc] at hj
      rw [map_smul]
      congr 1
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ']
      rfl
    rw [hsum]
    simp only [Nat.sub_self, pow_zero]
    change (((survProj e₀).comp U) ^ (n + 1)) ψ + firstAmp e₀ U ψ (n + 1) • e₀ +
      ∑ x ∈ Finset.Icc 1 n, firstAmp e₀ U ψ x • (U ^ (n + 1 - x)) e₀ =
      (((survProj e₀).comp U) ^ (n + 1)) ψ +
        (firstAmp e₀ U ψ (n + 1) • e₀ +
          ∑ x ∈ Finset.Icc 1 n, firstAmp e₀ U ψ x • (U ^ (n + 1 - x)) e₀)
    abel

/-- Discrete renewal identity (Paper p. 3):
`⟨e₀ | U^n | ψ⟩ = ∑_{j=1}^n ⟨e₀ | U^{n-j} | e₀⟩ φ_j` for all `n ≥ 1`. -/
theorem discrete_renewal (e₀ : H) (he₀ : ‖e₀‖ = 1) (U : H →L[ℂ] H) (ψ : H)
    {n : ℕ} (hn : 1 ≤ n) :
    ⟪e₀, (U ^ n) ψ⟫_ℂ =
      ∑ j ∈ Finset.Icc 1 n, ⟪e₀, (U ^ (n - j)) e₀⟫_ℂ * firstAmp e₀ U ψ j := by
  rw [pow_apply_decompose e₀ U ψ n, inner_add_right, inner_sum]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hzero : ⟪e₀, (((survProj e₀).comp U) ^ (m + 1)) ψ⟫_ℂ = 0 := by
    rw [pow_succ']
    exact inner_survProj_self e₀ he₀ (U ((((survProj e₀).comp U) ^ m) ψ))
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_smul_right, mul_comm]

end AbstractRenewal

/-!
## Momentum-space realization of the 1D tight-binding chain
-/

section TightBinding

abbrev Circle := AddCircle (2 * Real.pi)

instance instFactTwoPiPos : Fact (0 < (2 * Real.pi : ℝ)) :=
  ⟨by positivity⟩

abbrev CircleMeasure : Measure Circle := AddCircle.haarAddCircle

abbrev StateSpace := Lp ℂ 2 CircleMeasure

/-- Site state `|j⟩` represented as the momentum-space Fourier mode `k ↦ e^{i j k}`. -/
def ket (j : ℤ) : StateSpace := AddCircle.fourierLp 2 j

lemma ket_orthonormal : Orthonormal ℂ ket := AddCircle.orthonormal_fourier

lemma norm_ket (j : ℤ) : ‖ket j‖ = 1 := ket_orthonormal.1 j

lemma inner_ket (i j : ℤ) : ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 := by
  simpa using (orthonormal_iff_ite.mp ket_orthonormal) i j

/-- Periodic phase function `k ↦ e^{i a cos k}` lifted to `AddCircle (2π)`. -/
def phaseFun (a : ℝ) : C(Circle, ℂ) where
  toFun := Function.Periodic.lift (f := fun k : ℝ => Complex.exp (Complex.I * a * Real.cos k))
    (by
      intro k
      simp [Real.cos_add_two_pi])
  continuous_toFun := by
    rw [continuous_coinduced_dom]
    change Continuous (fun k : ℝ => Complex.exp (Complex.I * a * Real.cos k))
    fun_prop

@[simp] lemma phaseFun_coe (a k : ℝ) :
    phaseFun a (k : Circle) = Complex.exp (Complex.I * a * Real.cos k) := rfl

lemma norm_phaseFun (a : ℝ) (x : Circle) : ‖phaseFun a x‖ = 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H k =>
    rw [phaseFun_coe]
    have : Complex.I * (a : ℂ) * (Real.cos k : ℂ) = ((a * Real.cos k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Unitary evolution operator `U = e^{-i H τ / ħ}` acting by multiplication with `e^{i a cos k}`. -/
def Uop_fun (a : ℝ) (f : StateSpace) : StateSpace :=
  MemLp.toLp (fun x => phaseFun a x * f x) (by
    have hf : MemLp f 2 CircleMeasure := Lp.memLp f
    refine hf.mono ((phaseFun a).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, norm_phaseFun, one_mul])

lemma coeFn_Uop_fun (a : ℝ) (f : StateSpace) :
    (Uop_fun a f : Circle → ℂ) =ᵐ[CircleMeasure] fun x => phaseFun a x * f x :=
  MemLp.coeFn_toLp _

lemma norm_Uop_fun (a : ℝ) (f : StateSpace) : ‖Uop_fun a f‖ = ‖f‖ := by
  have hinner : ⟪Uop_fun a f, Uop_fun a f⟫_ℂ = ⟪f, f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_Uop_fun a f] with x hx
    rw [hx]
    simp [inner_self_eq_norm_sq_to_K, norm_phaseFun]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsqR : ‖Uop_fun a f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast hinner
  nlinarith [norm_nonneg (Uop_fun a f), norm_nonneg f]

/-- `Uop a` as a continuous linear operator on `L²(𝕋)`. -/
def Uop (a : ℝ) : StateSpace →L[ℂ] StateSpace :=
  LinearMap.mkContinuous
    { toFun := Uop_fun a
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [coeFn_Uop_fun a (f + g), coeFn_Uop_fun a f, coeFn_Uop_fun a g,
          Lp.coeFn_add f g, Lp.coeFn_add (Uop_fun a f) (Uop_fun a g)] with x hfg hf hg h1 h2
        rw [hfg, h2, Pi.add_apply, hf, hg, h1, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [coeFn_Uop_fun a (c • f), coeFn_Uop_fun a f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (Uop_fun a f)] with x hcf hf h1 h2
        simp only [RingHom.id_apply]
        rw [hcf, h2, Pi.smul_apply, hf, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1 (fun f => by simpa [one_mul] using (norm_Uop_fun a f).le)

lemma norm_Uop (a : ℝ) (f : StateSpace) : ‖Uop a f‖ = ‖f‖ := norm_Uop_fun a f

lemma coeFn_Uop_pow (a : ℝ) (n : ℕ) (f : StateSpace) :
    (((Uop a ^ n) f : StateSpace) : Circle → ℂ) =ᵐ[CircleMeasure]
      fun x => (phaseFun a x) ^ n * f x := by
  induction n with
  | zero =>
    filter_upwards with x
    simp
  | succ n ih =>
    have hstep : (Uop a ^ (n + 1)) f = Uop_fun a ((Uop a ^ n) f) := by
      rw [pow_succ']; rfl
    rw [hstep]
    filter_upwards [coeFn_Uop_fun a ((Uop a ^ n) f), ih] with x hx1 hx2
    rw [hx1, hx2, pow_succ', mul_assoc]

/-- First-detection amplitude `φ_n = ⟨0 | U (Q U)^{n-1} | L⟩` in the tight-binding chain. -/
def phi (a : ℝ) (L : ℤ) (n : ℕ) : ℂ :=
  firstAmp (ket 0) (Uop a) (ket L) n

/-- Survival projection `Q = 1 - |0⟩⟨0|`. -/
def Qop : StateSpace →L[ℂ] StateSpace := survProj (ket 0)

theorem phi_norm_recursion (a : ℝ) (L : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖phi a L n‖ ^ 2 =
      1 - ‖((Qop.comp (Uop a)) ^ N) (ket L)‖ ^ 2 := by
  have h := norm_recursion (ket 0) (norm_ket 0) (Uop a) (norm_Uop a) (ket L) N
  simpa [phi, Qop, norm_ket] using h

theorem sum_phi_sq_le_one (a : ℝ) (L : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖phi a L n‖ ^ 2 ≤ 1 :=
  sum_firstAmp_sq_le (ket 0) (norm_ket 0) (Uop a) (norm_Uop a) (ket L) (norm_ket L) N

theorem summable_phi_sq (a : ℝ) (L : ℤ) :
    Summable (fun n : ℕ => ‖phi a L n‖ ^ 2) :=
  summable_firstAmp_sq (ket 0) (norm_ket 0) (Uop a) (norm_Uop a) (ket L) (norm_ket L)

theorem tsum_phi_sq_le_one (a : ℝ) (L : ℤ) :
    ∑' n : ℕ, ‖phi a L n‖ ^ 2 ≤ 1 :=
  tsum_firstAmp_sq_le_one (ket 0) (norm_ket 0) (Uop a) (norm_Uop a) (ket L) (norm_ket L)

theorem norm_phi_le_one (a : ℝ) (L : ℤ) (n : ℕ) : ‖phi a L n‖ ≤ 1 :=
  norm_firstAmp_le_one (ket 0) (norm_ket 0) (Uop a) (norm_Uop a) (ket L) (norm_ket L) n

theorem discrete_renewal_chain (a : ℝ) (L : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ⟪ket 0, (Uop a ^ n) (ket L)⟫_ℂ =
      ∑ j ∈ Finset.Icc 1 n, ⟪ket 0, (Uop a ^ (n - j)) (ket 0)⟫_ℂ * phi a L j :=
  discrete_renewal (ket 0) (norm_ket 0) (Uop a) (ket L) hn

/-- Matrix element `⟨0 | U^n | j⟩` expressed as a momentum-space integral over `[-π, π]`. -/
theorem matrix_elem_eq_integral (a : ℝ) (j : ℤ) (n : ℕ) :
    ⟪ket 0, (Uop a ^ n) (ket j)⟫_ℂ =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * j * k) * Complex.exp (Complex.I * a * Real.cos k) ^ n := by
  rw [L2.inner_def]
  have hae : (fun x : Circle => ⟪(ket 0 : Circle → ℂ) x, (((Uop a ^ n) (ket j) : StateSpace) : Circle → ℂ) x⟫_ℂ)
      =ᵐ[CircleMeasure] fun x : Circle => (phaseFun a x) ^ n * AddCircle.fourier j x := by
    filter_upwards [AddCircle.coeFn_fourierLp (T := 2 * Real.pi) 2 0,
      coeFn_Uop_pow a n (ket j),
      AddCircle.coeFn_fourierLp (T := 2 * Real.pi) 2 j] with x h0 hu hj
    simp only [ket] at hu ⊢
    rw [h0, hu, hj, AddCircle.fourier_zero]
    simp
  rw [integral_congr_ae hae]
  rw [AddCircle.integral_haarAddCircle]
  have hint := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun x : Circle => (phaseFun a x) ^ n * AddCircle.fourier j x)
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [htop] at hint
  rw [← hint, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr (fun k _ => ?_)
  rw [phaseFun_coe, AddCircle.fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (j : ℂ) * (k : ℂ) := by
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hpi]
  rw [harg, Complex.ofReal_cos, mul_comm]

lemma norm_matrix_elem_le_one (a : ℝ) (j : ℤ) (n : ℕ) :
    ‖⟪ket 0, (Uop a ^ n) (ket j)⟫_ℂ‖ ≤ 1 := by
  have h1 := @norm_inner_le_norm ℂ StateSpace _ _ _ (ket 0) ((Uop a ^ n) (ket j))
  have hpow : ∀ m : ℕ, ‖(Uop a ^ m) (ket j)‖ = 1 := by
    intro m
    induction m with
    | zero => simpa using norm_ket j
    | succ m ih =>
      have : (Uop a ^ (m + 1)) (ket j) = Uop a ((Uop a ^ m) (ket j)) := by rw [pow_succ']; rfl
      rw [this, norm_Uop, ih]
  rw [norm_ket, hpow n, mul_one] at h1
  exact h1

/-- Resolvent matrix element `G_j(z) = (2π)⁻¹ ∫_{-π}^{π} e^{i j k} / (1 - z e^{i a cos k}) dk`. -/
def G (a : ℝ) (j : ℤ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ k in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * j * k) / (1 - z * Complex.exp (Complex.I * a * Real.cos k))

/-- First-detection generating function `Φ_L(z) = ∑_{n ≥ 1} φ_n z^n` (with `φ_0 = 0`). -/
def Phi (a : ℝ) (L : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, phi a L n * z ^ n

lemma norm_exp_I_cos (a k : ℝ) : ‖Complex.exp (Complex.I * a * Real.cos k)‖ = 1 := by
  have : Complex.I * (a : ℂ) * (Real.cos k : ℂ) = ((a * Real.cos k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_I_int (j : ℤ) (k : ℝ) : ‖Complex.exp (Complex.I * j * k)‖ = 1 := by
  have : Complex.I * (j : ℂ) * (k : ℂ) = (((j : ℝ) * k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Power-series expansion `G_j(z) = ∑_{n ≥ 0} ⟨0 | U^n | j⟩ z^n` for `|z| < 1`. -/
theorem hasSum_G (a : ℝ) (j : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => ⟪ket 0, (Uop a ^ n) (ket j)⟫_ℂ * z ^ n) (G a j z) := by
  have hterm : ∀ n : ℕ, ⟪ket 0, (Uop a ^ n) (ket j)⟫_ℂ * z ^ n =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * j * k) * (z * Complex.exp (Complex.I * a * Real.cos k)) ^ n := by
    intro n
    rw [matrix_elem_eq_integral a j n, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr (fun k _ => ?_)
    rw [mul_pow]; ring
  simp_rw [hterm]
  unfold G
  refine HasSum.mul_left ((2 * (Real.pi : ℂ))⁻¹) ?_
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  simp_rw [intervalIntegral.integral_of_le hle]
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi))
    (F := fun n k => Complex.exp (Complex.I * j * k) * (z * Complex.exp (Complex.I * a * Real.cos k)) ^ n)
    (f := fun k => Complex.exp (Complex.I * j * k) / (1 - z * Complex.exp (Complex.I * a * Real.cos k)))
    (bound := fun n => fun _ : ℝ => ‖z‖ ^ n)
  apply hdom
  · intro n
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro n
    filter_upwards with k
    rw [norm_mul, norm_exp_I_int, one_mul, norm_pow, norm_mul, norm_exp_I_cos, mul_one]
  · filter_upwards with k
    exact summable_geometric_of_lt_one (norm_nonneg z) hz
  · exact integrableOn_const (by simp)
  · filter_upwards with k
    have hw : ‖z * Complex.exp (Complex.I * a * Real.cos k)‖ < 1 := by
      rw [norm_mul, norm_exp_I_cos, mul_one]; exact hz
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hw).mul_left
      (Complex.exp (Complex.I * j * k))

/-- Real part bound: `Re G_0(z) > 1/2` for all `|z| < 1`. -/
theorem re_G_zero_gt_half (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 / 2 : ℝ) < (G a 0 z).re := by
  have hle : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre : (G a 0 z).re = (2 * Real.pi)⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, (1 / (1 - z * Complex.exp (Complex.I * a * Real.cos k))).re := by
    unfold G
    have hcoeff : ((2 * (Real.pi : ℂ))⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul]
    congr 1
    have hcont : Continuous (fun k : ℝ =>
        Complex.exp (Complex.I * (0 : ℤ) * k) / (1 - z * Complex.exp (Complex.I * a * Real.cos k))) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun k => ?_)
      intro h0
      have h1 : z * Complex.exp (Complex.I * a * Real.cos k) = 1 := by
        linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_mul, norm_exp_I_cos, mul_one, norm_one] at h2
      linarith
    have hint : IntervalIntegrable (fun k : ℝ =>
        Complex.exp (Complex.I * (0 : ℤ) * k) / (1 - z * Complex.exp (Complex.I * a * Real.cos k)))
        volume (-Real.pi) Real.pi := hcont.intervalIntegrable _ _
    have hcomp := Complex.reCLM.intervalIntegral_comp_comm hint
    simpa using hcomp.symm
  rw [hre]
  have hpoint : ∀ k : ℝ, (1 + ‖z‖)⁻¹ ≤ (1 / (1 - z * Complex.exp (Complex.I * a * Real.cos k))).re := by
    intro k
    set w := z * Complex.exp (Complex.I * a * Real.cos k)
    have hw : ‖w‖ = ‖z‖ := by rw [norm_mul, norm_exp_I_cos, mul_one]
    have hne : 1 - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      have := congrArg norm this
      rw [hw, norm_one] at this; linarith
    have hre_inv : (1 / (1 - w)).re = (1 - w.re) / ‖1 - w‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]; simp
    have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      have hnw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      linarith
    have hup : ‖1 - w‖ ≤ 1 + ‖z‖ := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
        _ = 1 + ‖z‖ := by rw [norm_one, hw]
    have hden_pos : 0 < ‖1 - w‖ ^ 2 := by positivity
    have h1z_pos : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hstep : 1 - w.re = (‖1 - w‖ ^ 2 + (1 - ‖z‖ ^ 2)) / 2 := by
      rw [hsq, hw]; ring
    rw [hre_inv, hstep]
    have hup_sq : ‖1 - w‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg (1 - w)]
    have hdiff : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hdiv : (1 - ‖z‖ ^ 2) / (1 + ‖z‖) ^ 2 ≤ (1 - ‖z‖ ^ 2) / ‖1 - w‖ ^ 2 := by
      exact div_le_div_of_nonneg_left hdiff.le hden_pos hup_sq
    have hid : (1 + ‖z‖)⁻¹ = (1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖) ^ 2) / 2 := by
      field_simp [h1z_pos.ne']
      ring
    rw [hid]
    have h1 : (‖1 - w‖ ^ 2 + (1 - ‖z‖ ^ 2)) / 2 / ‖1 - w‖ ^ 2 =
        1 / 2 + (1 - ‖z‖ ^ 2) / (2 * ‖1 - w‖ ^ 2) := by
      field_simp [hden_pos.ne']
    have h2 : (1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖) ^ 2) / 2 =
        1 / 2 + (1 - ‖z‖ ^ 2) / (2 * (1 + ‖z‖) ^ 2) := by
      field_simp [h1z_pos.ne']
    rw [h1, h2]
    have hdiv2 : (1 - ‖z‖ ^ 2) / (2 * (1 + ‖z‖) ^ 2) ≤ (1 - ‖z‖ ^ 2) / (2 * ‖1 - w‖ ^ 2) := by
      rw [mul_comm 2 ((1 + ‖z‖) ^ 2), mul_comm 2 (‖1 - w‖ ^ 2), ← div_div, ← div_div]
      linarith
    linarith
  have hcont_re : Continuous (fun k : ℝ =>
      (1 / (1 - z * Complex.exp (Complex.I * a * Real.cos k))).re) := by
    refine Complex.continuous_re.comp (Continuous.div continuous_const (by fun_prop) (fun k => ?_))
    intro h0
    have h1 : z * Complex.exp (Complex.I * a * Real.cos k) = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_exp_I_cos, mul_one, norm_one] at h2
    linarith
  have hmono : ∫ _ in (-Real.pi)..Real.pi, (1 + ‖z‖)⁻¹ ≤
      ∫ k in (-Real.pi)..Real.pi, (1 / (1 - z * Complex.exp (Complex.I * a * Real.cos k))).re :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hcont_re.intervalIntegrable _ _) (fun k _ => hpoint k)
  have hconst : ∫ _ in (-Real.pi)..Real.pi, (1 + ‖z‖)⁻¹ = (2 * Real.pi) * (1 + ‖z‖)⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst] at hmono
  have hlower : (1 + ‖z‖)⁻¹ ≤ (2 * Real.pi)⁻¹ *
      ∫ k in (-Real.pi)..Real.pi, (1 / (1 - z * Complex.exp (Complex.I * a * Real.cos k))).re := by
    calc (1 + ‖z‖)⁻¹ = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (1 + ‖z‖)⁻¹) := by
          field_simp [hpi.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi.le)
  have hstrict : (1 / 2 : ℝ) < (1 + ‖z‖)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (by linarith [norm_nonneg z])]
    linarith
  linarith

lemma G_zero_ne_zero (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : G a 0 z ≠ 0 := by
  intro h
  have := re_G_zero_gt_half a hz
  rw [h, Complex.zero_re] at this
  linarith

/-- Generating-function renewal equation: `G_0(z) * Φ_L(z) = G_L(z)` for `L ≠ 0`, `|z| < 1`. -/
theorem G_zero_mul_Phi (a : ℝ) {L : ℤ} (hL : L ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    G a 0 z * Phi a L z = G a L z := by
  have hG0 := hasSum_G a 0 hz
  have hGL := hasSum_G a L hz
  have hs0 : Summable (fun n : ℕ => ‖⟪ket 0, (Uop a ^ n) (ket 0)⟫_ℂ * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [norm_mul, norm_pow]
    calc ‖⟪ket 0, (Uop a ^ n) (ket 0)⟫_ℂ‖ * ‖z‖ ^ n
        ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (norm_matrix_elem_le_one a 0 n) (by positivity)
      _ = ‖z‖ ^ n := one_mul _
  have hsPhi : Summable (fun n : ℕ => ‖phi a L n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [norm_mul, norm_pow]
    calc ‖phi a L n‖ * ‖z‖ ^ n
        ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (norm_phi_le_one a L n) (by positivity)
      _ = ‖z‖ ^ n := one_mul _
  rw [← hG0.tsum_eq, ← hGL.tsum_eq, Phi]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs0 hsPhi]
  congr 1
  ext n
  cases n with
  | zero =>
    simp [phi, firstAmp, inner_ket, hL.symm]
  | succ n =>
    rw [discrete_renewal_chain a L (by omega : 1 ≤ n + 1)]
    rw [Finset.sum_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      ⟪ket 0, (Uop a ^ i) (ket 0)⟫_ℂ * z ^ i * (phi a L j * z ^ j))]
    rw [Finset.sum_range_succ]
    have hphi0 : phi a L 0 = 0 := rfl
    rw [Nat.sub_self, hphi0, zero_mul, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect (fun k =>
      ⟪ket 0, (Uop a ^ k) (ket 0)⟫_ℂ * z ^ k * (phi a L (n + 1 - k) * z ^ (n + 1 - k))) (n + 1)]
    refine Finset.sum_nbij (fun k : ℕ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hsub1 : n + 1 - 1 - k = n - k := by omega
      have hsub2 : n + 1 - (n - k) = k + 1 := by omega
      have hsub3 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub1, hsub2, hsub3]
      have hpow : z ^ (n - k) * z ^ (k + 1) = z ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      calc ⟪ket 0, (Uop a ^ (n - k)) (ket 0)⟫_ℂ * z ^ (n - k) *
              (phi a L (k + 1) * z ^ (k + 1))
          = ⟪ket 0, (Uop a ^ (n - k)) (ket 0)⟫_ℂ * phi a L (k + 1) *
              (z ^ (n - k) * z ^ (k + 1)) := by ring
        _ = ⟪ket 0, (Uop a ^ (n - k)) (ket 0)⟫_ℂ * phi a L (k + 1) * z ^ (n + 1) := by rw [hpow]

/-- Main renewal quotient formula (Paper p. 3): `Φ_L(z) = G_L(z) / G_0(z)` for `L ≠ 0`, `|z| < 1`. -/
theorem Phi_eq_G_div_G_zero (a : ℝ) {L : ℤ} (hL : L ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    Phi a L z = G a L z / G a 0 z := by
  have hne := G_zero_ne_zero a hz
  rw [eq_div_iff hne, mul_comm]
  exact G_zero_mul_Phi a hL hz

end TightBinding

end QD.Model
