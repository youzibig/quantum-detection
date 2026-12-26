module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology Real

namespace QD.LargeL

/-! ### Page 3 resolvent boundary definitions and explicit channel sums -/

/-- Folded frequency coordinate `x_m(ω) = ω + 2 π m`. -/
def xCoord (ω : ℝ) (m : ℤ) : ℝ := ω + 2 * π * (m : ℝ)

/-- Finite index radius containing all open channels for `ω ∈ [-π, π]`. -/
def openBound (a : ℝ) : ℕ := Nat.floor (a / (2 * π)) + 2

/-- Finite channel index window `[-openBound a, openBound a]`. -/
def channelFinset (a : ℝ) : Finset ℤ :=
  Finset.Icc (-(openBound a : ℤ)) (openBound a : ℤ)

/-- Every open channel `|ω + 2πm| < a` with `ω ∈ [-π, π]` lies in `channelFinset a`. -/
lemma mem_channelFinset_of_abs_lt {a ω : ℝ} (ha : 0 < a) (hω : ω ∈ Icc (-π) π)
    {m : ℤ} (hm : |xCoord ω m| < a) : m ∈ channelFinset a := by
  have hpi : 0 < 2 * π := by positivity
  have h1 : |2 * π * (m : ℝ)| < a + π := by
    have hωabs : |ω| ≤ π := abs_le.mpr hω
    calc
      |2 * π * (m : ℝ)| = |xCoord ω m - ω| := by simp [xCoord]
      _ ≤ |xCoord ω m| + |ω| := abs_sub _ _
      _ < a + π := by linarith
  have h2 : |(m : ℝ)| < a / (2 * π) + 1 / 2 := by
    rw [abs_mul, abs_of_pos hpi] at h1
    rw [lt_iff_not_ge]
    intro hge
    have : (a / (2 * π) + 1 / 2) * (2 * π) ≤ |(m : ℝ)| * (2 * π) :=
      mul_le_mul_of_nonneg_right hge hpi.le
    have hcalc : (a / (2 * π) + 1 / 2) * (2 * π) = a + π := by field_simp
    linarith
  have hfl : a / (2 * π) < (Nat.floor (a / (2 * π)) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_lt : |(m : ℝ)| < (openBound a : ℝ) := by
    unfold openBound
    push_cast
    linarith
  have hm_le : |m| ≤ (openBound a : ℤ) := by
    have : (|m| : ℝ) < (openBound a : ℝ) := by simpa [Int.cast_abs] using hm_lt
    exact_mod_cast this.le
  exact Finset.mem_Icc.mpr (abs_le.mp hm_le)

/-- In-band square root `d(x) = √(a^2 - x^2)`. -/
def dBand (a x : ℝ) : ℝ := Real.sqrt (a ^ 2 - x ^ 2)

/-- In-band Bloch momentum `k(x) = arccos(x / a)`. -/
def kBand (a x : ℝ) : ℝ := Real.arccos (x / a)

/-- Propagating (open-channel) numerator sum `O_L(ω)` from Eq. (8). -/
def O_L (a : ℝ) (L : ℕ) (ω : ℝ) : ℂ :=
  ∑ m ∈ channelFinset a,
    if |xCoord ω m| < a then
      Complex.exp (I * (L : ℂ) * (kBand a (xCoord ω m) : ℂ)) / (dBand a (xCoord ω m) : ℂ)
    else 0

/-- Sum of `1 / d(x_m)` over open channels. -/
def openReSum (a ω : ℝ) : ℝ :=
  ∑ m ∈ channelFinset a,
    if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ else 0

/-- Diagonal open-channel sum `∑_{m ∈ I} d(x_m)^{-2}` appearing in `P_∞(a)`. -/
def diagSum (a ω : ℝ) : ℝ :=
  ∑ m ∈ channelFinset a,
    if |xCoord ω m| < a then (dBand a (xCoord ω m))⁻¹ ^ 2 else 0

/-- Closed-channel prefactor `h(x) = sgn(x) / √(x^2 - a^2)` from p. 3. -/
def hClosed (a x : ℝ) : ℝ :=
  (if 0 ≤ x then (1 : ℝ) else -1) / Real.sqrt (x ^ 2 - a ^ 2)

/-- Closed-channel decay base `ρ(x) = sgn(x) exp(-arcosh(|x|/a))` from p. 3,
written explicitly via `arcosh y = log (y + √(y^2 - 1))`. -/
def rhoClosed (a x : ℝ) : ℝ :=
  (if 0 ≤ x then (1 : ℝ) else -1) *
    Real.exp (-Real.log (|x| / a + Real.sqrt ((|x| / a) ^ 2 - 1)))

/-- Limiting large-distance detection probability `P_∞(a)` from Theorem 7, Eq. (22'). -/
def P_inf (a : ℝ) (D_a : ℝ → ℂ) : ℝ :=
  (2 * π)⁻¹ * ∫ ω in (-π)..π, diagSum a ω / ‖D_a ω‖ ^ 2

/-- Parity indicator `o = 1_{L odd}` taking values in `{0, 1}`. -/
def oddInd (L : ℕ) : ℝ := if Odd L then 1 else 0

/-- Scaled offset `ε_L = π v^2 / (8 L^2)` near the first threshold `A = π`. -/
def peakEps (v : ℝ) (L : ℕ) : ℝ := π * v ^ 2 / (8 * (L : ℝ) ^ 2)

/-- Threshold approach `a_L = π - π v^2 / (8 L^2)` from Proposition 9 and Theorem 10. -/
def thresholdParam (v : ℝ) (L : ℕ) : ℝ := π - peakEps v L

/-- Periodic simple-pole peak template `ℬ(t) = -2 i o ε e^{-b} / (e^{α + i t} - 1)` from p. 12,
with `α = λ δ` (`δ = ε √ε`). -/
def peakTemplate (o eps alpha b : ℝ) (t : ℝ) : ℂ :=
  (-2 * I * (o : ℂ) * (eps : ℂ) * Complex.exp (-(b : ℂ))) /
    (Complex.exp ((alpha : ℂ) + I * (t : ℂ)) - 1)

/-- `2π`-periodic Fourier coefficient convention on `(-π, π]`. -/
def circFourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (by linarith [Real.pi_pos] : -π < π) f k

/-! ### Upstream boundary interface structures (p. 3 resolvent formulas only) -/

/-- Upstream boundary data from p. 3 Eqs. (7)–(9) for fixed `a > 0`.
Contains ONLY the resolvent boundary representation of `D_a`, `E_L`, and `P_L`;
no decay, dephasing, or `O(L^{-2})` estimates are assumed here. -/
structure ResolventBoundaryData (a : ℝ) where
  ha : 0 < a
  D_a : ℝ → ℂ
  E_L : ℕ → ℝ → ℂ
  P_L : ℕ → ℝ
  D_a_periodic : Function.Periodic D_a (2 * π)
  D_a_measurable : Measurable D_a
  E_L_measurable : ∀ L, Measurable (E_L L)
  /-- Real part identity from Eq. (7) away from folded edges `|x_m| = a`. -/
  D_a_re : ∀ ω ∈ Icc (-π) π, (∀ m : ℤ, |xCoord ω m| ≠ a) →
    (D_a ω).re = 1 / 2 + openReSum a ω
  /-- Real part lower bound everywhere on `[-π, π]` (including folded edges where `dBand = 0`). -/
  D_a_re_ge : ∀ ω ∈ Icc (-π) π, 1 / 2 + openReSum a ω ≤ (D_a ω).re
  /-- Exact boundary integral formula for `P_L(a)` from Eq. (9). -/
  P_L_eq : ∀ L : ℕ, 1 ≤ L →
    P_L L = (2 * π)⁻¹ * ∫ ω in (-π)..π, ‖(O_L a L ω + E_L L ω) / D_a ω‖ ^ 2

/-- Pointwise hypotheses for the edge-control estimate on p. 10:
uniform boundedness of `E_L / D_a` plus near-edge `C e^{-c L √r}` and separated exponential decay.
The resulting `L^1` decay `O_a(L^{-2})` and dropping error `O_a(L^{-2})` are proved in
`Theorem7.lean`. -/
structure EdgePointwiseHyp (a : ℝ) (D_a : ℝ → ℂ) (E_L : ℕ → ℝ → ℂ) where
  edges : Finset ℝ
  M_E : ℝ
  hM_E : 0 ≤ M_E
  C_sep : ℝ
  c_sep : ℝ
  hC_sep : 0 ≤ C_sep
  hc_sep : 0 < c_sep
  C_edge : ℝ
  c_edge : ℝ
  hC_edge : 0 ≤ C_edge
  hc_edge : 0 < c_edge
  unif_bound : ∀ L : ℕ, 1 ≤ L → ∀ ω ∈ Icc (-π) π, ‖E_L L ω / D_a ω‖ ≤ M_E
  pointwise_decay : ∀ L : ℕ, 1 ≤ L → ∀ ω ∈ Icc (-π) π,
    ‖E_L L ω / D_a ω‖ ≤
      C_sep * Real.exp (-c_sep * (L : ℝ)) +
        ∑ e ∈ edges, C_edge * Real.exp (-c_edge * (L : ℝ) * Real.sqrt |ω - e|)

/-- Smooth cutoff `0 ≤ χ ≤ 1` vanishing on `|t| ≤ 2ε` and equal to `1` on `|t| ≥ 3ε`,
with `|χ'| ≤ C_χ / ε` (p. 12). -/
structure SmoothCutoff (eps C_chi : ℝ) where
  χ : ℝ → ℝ
  χ' : ℝ → ℝ
  hC_chi : 0 ≤ C_chi
  range_bound : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1
  zero_on_inner : ∀ t, |t| ≤ 2 * eps → χ t = 0
  one_on_outer : ∀ t, 3 * eps ≤ |t| → χ t = 1
  hasDeriv : ∀ t ∈ Icc (-π) π, HasDerivAt χ (χ' t) t
  deriv_bound : ∀ t ∈ Icc (-π) π, |χ' t| ≤ C_chi / eps
  deriv_zero_inner : ∀ t, |t| < 2 * eps → χ' t = 0
  deriv_zero_outer : ∀ t, 3 * eps < |t| → χ' t = 0
  measurable_χ : Measurable χ
  measurable_χ' : Measurable χ'

/-- Pointwise inputs on p. 12 for the uniform peak `L^2` estimate Eq. (26).
Only the three pointwise bounds on `|u| ≤ 1/2` (i.e. `|t| ≤ ε/2`) and the uniform bound
on the transition region `ε/2 ≤ |t| ≤ 3ε` are assumed; the `L^2` bound `O_{A,M}(ε)` and
the subsequent asymptotics are proved in `PeakEstimate.lean` and `Theorem10.lean`. -/
structure PeakPointwiseInput where
  A : ℝ
  R : ℝ
  hA : 0 < A
  hR : 0 < R
  M : ℝ
  hM : 0 < M
  c1 : ℝ
  C2 : ℝ
  C3 : ℝ
  CF : ℝ
  hc1 : 0 < c1
  hC2 : 0 ≤ C2
  hC3 : 0 ≤ C3
  hCF : 0 ≤ CF
  /-- `F_-(L, eps, t)` is the boundary quotient `Φ_L(e^{-i(A+t)})` at `a = A - eps`. -/
  F_minus : ℕ → ℝ → ℝ → ℂ
  /-- Scaled denominator `D(L, eps, y) = 𝒟(η y, η) / η` and numerator `P(L, eps, y) = 𝒩(η y, η)`. -/
  D_scaled : ℕ → ℝ → ℝ → ℂ
  P_scaled : ℕ → ℝ → ℝ → ℂ
  F_measurable : ∀ L eps, Measurable (F_minus L eps)
  /-- Algebraic quotient identity `η F_-(δ y) = P(y) / D(y)` on `|t| ≤ ε/2`. -/
  quotient_eq : ∀ (L : ℕ) (eps : ℝ), 0 < eps → (L : ℝ) * Real.sqrt eps ≤ M →
    ∀ t : ℝ, |t| ≤ eps / 2 →
      let eta := Real.sqrt eps
      let delta := eps * eta
      let y := t / delta
      (eta : ℂ) * F_minus L eps t = P_scaled L eps y / D_scaled L eps y
  /-- Pointwise bound 1: `|D(y)| ≥ c1 (1 + |y|)` on `|t| ≤ ε/2`. -/
  D_lower : ∀ (L : ℕ) (eps : ℝ), 0 < eps → (L : ℝ) * Real.sqrt eps ≤ M →
    ∀ t : ℝ, |t| ≤ eps / 2 →
      let y := t / (eps * Real.sqrt eps)
      c1 * (1 + |y|) ≤ ‖D_scaled L eps y‖
  /-- Pointwise bound 2: `|D(y) - (R + i c y)| ≤ C2 η^2 (1 + |y|)^3` on `|t| ≤ ε/2`. -/
  D_diff : ∀ (L : ℕ) (eps : ℝ), 0 < eps → (L : ℝ) * Real.sqrt eps ≤ M →
    ∀ t : ℝ, |t| ≤ eps / 2 →
      let eta := Real.sqrt eps
      let y := t / (eps * eta)
      let c := (Real.sqrt (2 * A))⁻¹
      ‖D_scaled L eps y - ((R : ℂ) + I * (c : ℂ) * (y : ℂ))‖ ≤ C2 * eta ^ 2 * (1 + |y|) ^ 3
  /-- Pointwise bound 3: `|P(y) - (-2 i c o e^{-b})| ≤ C3 η (1 + |y|)` on `|t| ≤ ε/2`. -/
  P_diff : ∀ (L : ℕ) (eps : ℝ), 0 < eps → (L : ℝ) * Real.sqrt eps ≤ M →
    ∀ t : ℝ, |t| ≤ eps / 2 →
      let eta := Real.sqrt eps
      let y := t / (eps * eta)
      let c := (Real.sqrt (2 * A))⁻¹
      let b := (L : ℝ) * Real.sqrt (2 * eps / A)
      ‖P_scaled L eps y - (-2 * I * (c : ℂ) * (oddInd L : ℂ) * Complex.exp (-(b : ℂ)))‖ ≤
        C3 * eta * (1 + |y|)
  /-- Boundedness of `F_-` on the transition region `ε/2 ≤ |t| ≤ 3ε` (p. 12). -/
  F_transition_bound : ∀ (L : ℕ) (eps : ℝ), 0 < eps → (L : ℝ) * Real.sqrt eps ≤ M →
    ∀ t : ℝ, eps / 2 ≤ |t| → |t| ≤ 3 * eps → ‖F_minus L eps t‖ ≤ CF

end QD.LargeL
