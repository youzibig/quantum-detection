module
public import QuantumDetectionLean.StationaryPhase.Regular
public import QuantumDetectionLean.StationaryPhase.Envelope
public import QuantumDetectionLean.StationaryPhase.Fold
public import QuantumDetectionLean.StationaryPhase.Oscillation
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

/-- Equation (24) using the exact open-channel decomposition (23).
O and E are the open and closed amplitudes after division by the denominator.
The only estimate on the closed amplitude is the pointwise envelope of page 10.
No asymptotic or oscillatory estimate is assumed. -/
theorem equation24 {a : ℝ} {W : ℝ → ℝ} (hw : Weight a W) (Pinf : ℝ)
    (O E : ℕ → ℝ → ℂ) (S : Finset ℝ) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hi : ∀ L : ℕ, 1 ≤ L →
      IntervalIntegrable (fun x => ‖O L x + E L x‖^2) volume 0 (2*π))
    (hj : ∀ L : ℕ, 1 ≤ L → IntervalIntegrable (fun x => ‖O L x‖^2) volume 0 (2*π))
    (ho : ∀ L : ℕ, 1 ≤ L → ∀ x ∈ Icc 0 (2*π), ‖O L x‖ ≤ 1)
    (he : ∀ L : ℕ, 1 ≤ L → ∀ x ∈ Icc 0 (2*π),
      ‖E L x‖ ≤ K * ∑ z ∈ S, exp (-(c*L)*√|x-z|))
    (pairs : ∀ L : ℕ, 1 ≤ L →
      mass (O L) = Pinf + ∑ q ∈ indices a, Cq a (bq q) W L) :
    (fun L : ℕ => mass (fun x => O L x + E L x) -
      (Pinf + ∑ q ∈ indices a,
        W (bq q) * cos (2*L*arcsin (bq q/a) + π/4) /
          √(π * bq q * d a (bq q) * L))) =O[atTop] (fun L => (L:ℝ)⁻¹) := by
  refine equation24_of_closed hw Pinf (fun L => mass (fun x => O L x + E L x)) ?_
  refine isBigO_iff.mpr ⟨(2+K*S.card)*K * (S.card * (4/c^2)) / (2*π), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [openPart, ← pairs L hL, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((L:ℝ)^2)⁻¹)]
  refine (mass_error hK (mul_pos hc hp) (O := O L) (E := E L) S (hi L hL) (hj L hL)
    (ho L hL) (he L hL)).trans_eq ?_
  rw [mul_pow]
  ring

/-- At a collision with any translate of either edge the main coefficient vanishes. -/
theorem folded_index {a : ℝ} {W : ℝ → ℝ} (hw : Weight a W) {q : ℕ}
    (hq : q ∈ indices a) (m : ℤ)
    (hm : bq q = a + m*(2*π) ∨ bq q = -a + m*(2*π)) :
    W (bq q) = 0 ∧ (F a (bq q) W =O[𝓝 0] (fun t : ℝ => |t|)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → |Cq a (bq q) W L| ≤ C/L := by
  have hz : W (bq q) = 0 := by
    rcases hm with h|h
    · rw [h,hw.period.int_mul m,hw.right]
    · rw [h,hw.period.int_mul m,hw.left]
  obtain ⟨hb,ha⟩ := index_bounds hq
  exact ⟨hz,folded_linear hb ha hw.regular ((hw.center q).trans hz),folded_channel hw hq hz⟩

#print axioms QD.StationaryPhase.bv_bound
#print axioms QD.StationaryPhase.nonstationary
#print axioms QD.StationaryPhase.fresnel_bound
#print axioms QD.StationaryPhase.fresnel
#print axioms QD.StationaryPhase.stationary_half
#print axioms QD.StationaryPhase.stationary
#print axioms QD.StationaryPhase.regular_amplitude
#print axioms QD.StationaryPhase.stationary_regular
#print axioms QD.StationaryPhase.cutoff_exists
#print axioms QD.StationaryPhase.stationary_cutoff
#print axioms QD.StationaryPhase.EdgeRegular.bv
#print axioms QD.StationaryPhase.EdgeRegular.expansion
#print axioms QD.StationaryPhase.channel_phase
#print axioms QD.StationaryPhase.curvature_eq
#print axioms QD.StationaryPhase.channel_side
#print axioms QD.StationaryPhase.channel_stationary
#print axioms QD.StationaryPhase.folded_quotient
#print axioms QD.StationaryPhase.folded_derivative
#print axioms QD.StationaryPhase.folded_linear
#print axioms QD.StationaryPhase.folded_half
#print axioms QD.StationaryPhase.single_channel
#print axioms QD.StationaryPhase.folded_channel
#print axioms QD.StationaryPhase.folded_index
#print axioms QD.StationaryPhase.sum_channels
#print axioms QD.StationaryPhase.equation24_open
#print axioms QD.StationaryPhase.mass_error
#print axioms QD.StationaryPhase.equation24

/-
Output of the checks above from lake build QuantumDetectionLean.StationaryPhase.Proposition8
'QD.StationaryPhase.bv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.fresnel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.fresnel' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.stationary_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.regular_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.stationary_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.cutoff_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.stationary_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.EdgeRegular.bv' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.EdgeRegular.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.channel_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.curvature_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.channel_side' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.channel_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.folded_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.folded_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.folded_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.folded_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.single_channel' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.folded_channel' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.folded_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.sum_channels' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.equation24_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.mass_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'QD.StationaryPhase.equation24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/

