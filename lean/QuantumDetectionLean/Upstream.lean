module
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic

public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD

/-- Separated-channel data at the collision (pp. 2–3).
The coordinates of the regular parts are (a,t). -/
structure Channels where
  A : ℝ
  pos : 0 < A
  L : ℕ
  R : ℝ
  rpos : 0 < R
  H : ℝ
  Dreg : ℂ × ℂ → ℂ
  Nreg : ℂ × ℂ → ℂ
  ad : AnalyticAt ℂ Dreg (A,0)
  an : AnalyticAt ℂ Nreg (A,0)
  d0 : Dreg (A,0) = R
  n0 : Even L → Nreg (A,0) - R = H
  reflection : ∀ᶠ x : ℂ × ℂ in 𝓝 ((A : ℂ),0), Dreg (conj x.1, -conj x.2) = conj (Dreg x)
/-- n indexes the mode n+1 throughout the time-domain interface. -/
@[expose] def energy (f : ℕ → ℂ) : ℝ := ∑' n : ℕ, ((n:ℝ)+1)*‖f n‖^2

/-- Boundary series from pp. 3–4 and the regular energy estimate on p. 8.
F is evaluated only in the local lower half-plane. -/
structure Physical (F : ℂ → ℂ → ℂ) (pole : ℝ → ℕ → ℂ) (odd : ℝ) where
  coeff : ℝ → ℕ → ℂ
  critical : ℕ → ℂ
  finite : Summable (fun n : ℕ => ((n:ℝ)+1)*‖critical n‖^2)
  series : ∀ᶠ x : ℂ × ℝ in 𝓝 0, 0 < x.2 → x.1.im < 0 →
    HasSum (fun n : ℕ => coeff x.2 n * exp (-I*((x.2:ℂ)^2*x.1))^(n+1))
      (F x.2 ((x.2:ℂ)^2*x.1))
  regularFinite : ∀ᶠ s in 𝓝[>] (0:ℝ), Summable (fun n : ℕ =>
    ((n:ℝ)+1)*‖coeff s n - pole s (n+1)‖^2)
  regularEnergy : (fun s => energy (fun n => coeff s n - pole s (n+1)) -
    energy critical - odd/2) =O[𝓝[>] (0:ℝ)] (fun s => s)

/-- The full numerator and denominator from (7)–(8) in coordinates (a-A,t).
Only their ordinary, separated-channel germs at the threshold are assumed. -/
structure Separated where
  den : ℝ × ℝ → ℂ
  num : ℝ × ℝ → ℂ
  denAnalytic : ∀ t : ℝ, 0 < |t| → |t| ≤ Real.pi → AnalyticAt ℝ den (0,t)
  numAnalytic : ∀ t : ℝ, 0 < |t| → |t| ≤ Real.pi → AnalyticAt ℝ num (0,t)
  lower : ∀ t : ℝ, 0 < |t| → |t| ≤ Real.pi → 1/2 ≤ (den (0,t)).re

end QD
