module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Implicit

namespace QuantumDetectionLean

public theorem smoke_test (z : ℂ) : starRingEnd ℂ (starRingEnd ℂ z) = z :=
  Complex.conj_conj z

end QuantumDetectionLean
