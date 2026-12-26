module
public import QuantumDetectionLean.Bessel.Coefficients
public import QuantumDetectionLean.Bessel.Area

@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

theorem K_zero : K 0 = 1/2 := by
  have h : ContDiff ℝ 1 (fun p : ℝ × ℝ => cos (p.1 * sin p.2) * cos p.2 ^ 2) := by fun_prop
  have hd : Differentiable ℝ K :=
    ((h.parametric_intervalIntegral (μ := volume) (a := 0) (b := π)).differentiable one_ne_zero).div_const _
  have e : HasDerivAt J₁ (K 0) 0 := by
    rw [show J₁ = fun x => x * K x from funext J₁_eq]
    simpa [Pi.mul_def] using (hasDerivAt_id' (0:ℝ)).mul (hd 0).hasDerivAt
  have he := e.unique (dJ₁_aux 0)
  rw [J₀_zero] at he
  linarith

theorem dh₁_zero : HasDerivAt h₁ (-(1/2)) 0 := by
  simpa only [K_zero] using dh₁_aux 0

theorem total_mass : (∫ x in Ioi (0:ℝ), x * h₁ x ^ 2) = 1/2 := by
  have hi : (fun x : ℝ => x) =O[atTop] fun x => x ^ (1:ℝ) :=
    by simpa using isBigO_refl (fun x : ℝ => x) atTop
  have hs := decay_h₁.mul_atTop_rpow_of_isBigO_rpow _ _ decay_h₁ (c := -3) (by norm_num)
  have he : density =O[atTop] fun t : ℝ => t ^ (-(2:ℝ)) := by
    unfold density
    simpa only [sq, Pi.mul_def] using hi.mul_atTop_rpow_of_isBigO_rpow _ _ hs (c := -2) (by norm_num)
  have ha := integrable_tail cdensity (by norm_num) he 0
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 ha tendsto_id) G_infty

theorem Q_periodic {ε : ℝ} (hε : 0 < ε) : Function.Periodic (Q ε) (2*π) := by
  intro t
  unfold Q
  rw [add_div, div_self (by positivity : 2*π ≠ 0), periodic_P (by positivity)]

#print axioms QD.Bessel.K_zero
#print axioms QD.Bessel.dh₁_zero
#print axioms QD.Bessel.total_mass
#print axioms QD.Bessel.Q_periodic

#print axioms QD.Bessel.dJ₀
#print axioms QD.Bessel.dJ₁
#print axioms QD.Bessel.laplace_J₀
#print axioms QD.Bessel.laplace_J₁_div
#print axioms QD.Bessel.decay_J₀
#print axioms QD.Bessel.decay_J₁
#print axioms QD.Bessel.h₁_def
#print axioms QD.Bessel.h₁_zero
#print axioms QD.Bessel.dh₁
#print axioms QD.Bessel.decay_h₁
#print axioms QD.Bessel.fourier
#print axioms QD.Bessel.Q_symmetric
#print axioms QD.Bessel.coeff_pos
#print axioms QD.Bessel.coeff_neg
#print axioms QD.Bessel.antiderivative
#print axioms QD.Bessel.G_infty
#print axioms QD.Bessel.quadrature

/-
Output of the checks above from lake build QuantumDetectionLean.Bessel.Lemma4
'QD.Bessel.K_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.dh₁_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.total_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.Q_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.dJ₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.dJ₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.laplace_J₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.laplace_J₁_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.decay_J₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.decay_J₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.h₁_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.h₁_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.dh₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.decay_h₁' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.Q_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.coeff_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.coeff_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.antiderivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.G_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.Bessel.quadrature' depends on axioms: [propext, Classical.choice, Quot.sound]
-/

