module
public import QuantumDetectionLean.Glue.WeightRegular

@[expose] public section
noncomputable section
open Filter Asymptotics
open scoped Topology Real
namespace QD
open Model Glue

/-- The right-hand window in Theorem 1, uniform in every finite cutoff
and including its infinite-horizon limit. The scale is ε = s². -/
theorem theorem1_right (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    (∀ N : ℕ, |momentAt (thresholdA p+s^2) L N - momentAt (thresholdA p) L N -
      odd L * Bessel.G ((N:ℝ)*s^2)| ≤ C*s) ∧
    |moment (thresholdA p+s^2) L - moment (thresholdA p) L - odd L/2| ≤ C*s := by
  obtain ⟨C,hC,h⟩ := windows hp hL
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨hf,_,hi⟩ := hs (rightSeq p L s) (by simp)
  exact ⟨by simpa only [Glue.part,weight,rightSeq,base,amp_norm,add_zero,momentAt] using hf,
    by simpa only [energy,rightSeq,base,amp_norm,add_zero,moment] using hi⟩

/-- The physical first moment converges on both sides and at the threshold. -/
theorem moment_finite (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a ∈ ({thresholdA p-s^2,thresholdA p,thresholdA p+s^2} : Set ℝ),
      Summable (fun n : ℕ => ((n:ℝ)+1)*‖phi a L (n+1)‖^2) := by
  obtain ⟨_,_,h⟩ := windows hp hL
  filter_upwards [h,finite_left hp hL] with s hs hl
  rintro a (rfl|rfl|ha)
  · exact hl
  · exact critical_finite hp hL
  · rw [Set.mem_singleton_iff.mp ha]
    refine (hs (rightSeq p L s) (by simp)).2.1.congr fun n => ?_
    simp [weight,rightSeq,amp_norm]

/-- Theorem 2. Finite part after subtraction of the exact pole energy. -/
theorem theorem2 (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    (fun s : ℝ => moment (thresholdA p-s^2) L - moment (thresholdA p) L -
      poleMoment p L s - (-3/2)*odd L) =O[𝓝[>] (0:ℝ)] (fun s => s) := by
  have he : (mkChannels p L hp hL).o.re = odd L := by
    by_cases h : Even L <;> simp [Channels.o,odd,mkChannels,h]
  simpa only [delta_eq,he,poleMoment,dite_eq_left (And.intro hp hL)] using
    (pole p L hp hL).finite_part (physical hp hL)

/-- Corollary 6. The three-term expansion in the odd case. -/
theorem corollary6 (p L : ℕ) (hp : 1 ≤ p) (ho : Odd L) :
    (fun s : ℝ => moment (thresholdA p-s^2) L - moment (thresholdA p) L -
      (s ^ (-2 : ℤ) - 2*μ p L*s ^ (-1 : ℤ)) / rate p ^ 2 -
      (1/4 + (μ p L ^ 2 + b₀ p L ^ 2 + 1/(2*thresholdA p) - 2*S3 p/R_val p) / rate p ^ 2))
      =O[𝓝[>] (0:ℝ)] (fun s => s) := by
  have hL : 1 ≤ L := by obtain ⟨k,hk⟩ := ho; omega
  have h := (pole p L hp hL).corollary6 (oddData hp hL ho) (physical hp hL)
  simp only [delta_eq] at h
  exact h

/-- The left early-time window of Theorem 1 (equation (5)). -/
theorem theorem1_early (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) (S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N : ℕ, N*s^2 ≤ S →
      |momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N -
        odd L*earlyG (N*s^2)| ≤ C*s :=
  early p L hp hL S hS

/-- Left-hand window in equation (4), for both parities. The scale factor is
one for even L and s for odd L, giving the required squared multiplier ε. -/
theorem theorem1_left (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    (∀ N : ℕ, |factor L s ^ 2*(momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N) -
      amplitude p L * V (rate p*(N*s^3))| ≤ C*s) ∧
    |factor L s ^ 2*(moment (thresholdA p-s^2) L - moment (thresholdA p) L) -
      amplitude p L| ≤ C*s :=
  long_infinite hp hL

/-- Proposition 5, uniformly in the cutoff including time zero. -/
theorem proposition5 (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N : ℕ,
    |probabilityAt (thresholdA p-s^2) L N - probabilityAt (thresholdA p) L N -
      odd L*(2/rate p)*s*rise (rate p*(N*s^3))| ≤ C*s^2*|Real.log s| ∧
    |probabilityAt (thresholdA p+s^2) L N - probabilityAt (thresholdA p) L N| ≤ C*s^2*|Real.log s| :=
  cusp p L hp hL

/-- Theorem 1, equations (3)–(5), with ε = s² and δ = s³.
The whole-horizon estimates are obtained by taking the cutoff to infinity. -/
theorem theorem1 (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    Tendsto Bessel.G atTop (𝓝 (1/2)) ∧ Tendsto V atTop (𝓝 1) ∧
    ∀ S : ℝ, 0 ≤ S → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    |probability (thresholdA p-s^2) L - probability (thresholdA p) L -
      odd L*(2/rate p)*s| ≤ C*s^2*|Real.log s| ∧
    |probability (thresholdA p+s^2) L - probability (thresholdA p) L| ≤ C*s^2*|Real.log s| ∧
    |moment (thresholdA p+s^2) L - moment (thresholdA p) L - odd L/2| ≤ C*s ∧
    |factor L s ^ 2*(moment (thresholdA p-s^2) L - moment (thresholdA p) L) -
      amplitude p L| ≤ C*s ∧
    ∀ N : ℕ,
    |momentAt (thresholdA p+s^2) L N - momentAt (thresholdA p) L N -
      odd L * Bessel.G (N*s^2)| ≤ C*s ∧
    |factor L s ^ 2*(momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N) -
      amplitude p L * V (rate p*(N*s^3))| ≤ C*s ∧
    (N*s^2 ≤ S → |momentAt (thresholdA p-s^2) L N - momentAt (thresholdA p) L N -
      odd L*earlyG (N*s^2)| ≤ C*s) := by
  refine ⟨Bessel.G_infty,limit_V,fun S hS => ?_⟩
  obtain ⟨A,hA,h⟩ := proposition5 p L hp hL
  obtain ⟨B,hB,hb⟩ := theorem1_right p L hp hL
  obtain ⟨D,hD,hd⟩ := theorem1_left p L hp hL
  obtain ⟨E,hE,he⟩ := theorem1_early p L hp hL S hS
  let C := A+B+D+E
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [h,hb,hd,he,tiny] with s h hb hd he hs
  have ha : A*s^2*|Real.log s| ≤ C*s^2*|Real.log s| := by gcongr; unfold C; linarith
  have h1 : B*s ≤ C*s := mul_le_mul_of_nonneg_right (by unfold C; linarith) hs.1.le
  have h2 : D*s ≤ C*s := mul_le_mul_of_nonneg_right (by unfold C; linarith) hs.1.le
  have h3 : E*s ≤ C*s := mul_le_mul_of_nonneg_right (by unfold C; linarith) hs.1.le
  have hr : 0 < rate p := (mkChannels p L hp hL).lp
  have hu := tendsto_prob (thresholdA p) L
  refine ⟨?_,?_,hb.2.trans h1,hd.2.trans h2,fun N =>
    ⟨(hb.1 N).trans h1,(hd.1 N).trans h2,fun hn => (he N hn).trans h3⟩⟩
  · have hh := ((tendsto_prob (thresholdA p-s^2) L).sub hu).sub
      ((limit_rise hr hs.1).const_mul (odd L*(2/rate p)*s))
    simpa only [mul_one] using (le_of_tendsto hh.abs (Eventually.of_forall fun N => (h N).1)).trans ha
  exact (le_of_tendsto ((tendsto_prob (thresholdA p+s^2) L).sub hu).abs
    (Eventually.of_forall fun N => (h N).2)).trans ha

/-- Theorem 7. The fixed-band limit and the quantitative bound below
the first threshold use the actual boundary denominator. -/
theorem theorem7 (a : ℝ) (ha : 0 < a) :
    Tendsto (probability a) atTop (𝓝 (LargeL.P_inf a (D_a a))) ∧
    (a ≤ π → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      |probability a L - LargeL.P_inf a (D_a a)| ≤ C/(L:ℝ)^2) :=
  ⟨LargeL.theorem7_large_distance_limit (resolventData ha) (edgeData ha),
    fun h => LargeL.theorem7_below_threshold_rate h (resolventData ha) (edgeData ha)⟩

/-- The v=0 case of Proposition 9. -/
theorem proposition9_zero :
    Tendsto (fun L : ℕ => (L:ℝ)*(probability π L - LargeL.P_inf π (D_a π))) atTop (𝓝 0) :=
  LargeL.proposition9_v_zero (resolventData Real.pi_pos) (edgeData Real.pi_pos)

/-- Proposition 9 at the first threshold for the full nonnegative scaling range. -/
theorem proposition9 (v : ℝ) (hv : 0 ≤ v) :
    Tendsto (fun L : ℕ => (L:ℝ) * (probability (LargeL.thresholdParam v L) L -
      LargeL.P_inf (LargeL.thresholdParam v L) (D_a (LargeL.thresholdParam v L))) -
      LargeL.oddInd L * v * Real.exp (-v)) atTop (𝓝 0) :=
  by
    rcases hv.eq_or_lt with h|h
    · subst v; simpa [LargeL.thresholdParam,LargeL.peakEps] using proposition9_zero
    exact Peak.scaling h

/-- Theorem 10 for positive finite cubic horizons. -/
theorem theorem10 (v s : ℝ) (hv : 0 < v) (hs : 0 < s) (N : ℕ → ℕ)
    (hN : Tendsto (fun L : ℕ => (N L:ℝ)/(L:ℝ)^3) atTop (𝓝 s)) :
    Tendsto (fun L : ℕ => (L:ℝ) * (probabilityAt (LargeL.thresholdParam v L) L (N L) -
      LargeL.P_inf (LargeL.thresholdParam v L) (D_a (LargeL.thresholdParam v L))) -
      LargeL.oddInd L * v * Real.exp (-v) * (1-Real.exp (-π^2*v^3*s/16))) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := Peak.cubic hv
  apply (LargeL.theorem10_cubic_horizon_finite hs d hN).congr'
  filter_upwards [hd] with L h
  rw [h.2,h.1]; rfl

/-- Theorem 10 when N/L³ diverges. -/
theorem theorem10_infty (v : ℝ) (hv : 0 < v) (N : ℕ → ℕ)
    (hN : Tendsto (fun L : ℕ => (N L:ℝ)/(L:ℝ)^3) atTop atTop) :
    Tendsto (fun L : ℕ => (L:ℝ) * (probabilityAt (LargeL.thresholdParam v L) L (N L) -
      LargeL.P_inf (LargeL.thresholdParam v L) (D_a (LargeL.thresholdParam v L))) -
      LargeL.oddInd L * v * Real.exp (-v)) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := Peak.cubic hv
  apply (LargeL.theorem10_cubic_horizon_infty d hN).congr'
  filter_upwards [hd] with L h
  rw [h.2,h.1]; rfl

/-- The vanishing ratio extension of Theorem 10 with its lower growth condition. -/
theorem theorem10_zero (v : ℝ) (hv : 0 < v) (N : ℕ → ℕ)
    (hpos : ∀ᶠ L : ℕ in atTop, 1 ≤ N L)
    (hrate : Tendsto (fun L : ℕ => (L:ℝ)^3 * Real.log (L:ℝ) / (N L:ℝ)^2) atTop (𝓝 0))
    (hN : Tendsto (fun L : ℕ => (N L:ℝ)/(L:ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => (L:ℝ) * (probabilityAt (LargeL.thresholdParam v L) L (N L) -
      LargeL.P_inf (LargeL.thresholdParam v L) (D_a (LargeL.thresholdParam v L)))) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := Peak.cubic hv
  apply (LargeL.theorem10_cubic_horizon_zero d hpos hrate hN).congr'
  filter_upwards [hd] with L h
  rw [h.2,h.1]; rfl

/-- Proposition 8, including the case of an empty index set below the first
threshold. W takes its continuous value zero at a folded band edge. -/
theorem proposition8 (a : ℝ) (ha : 0 < a) :
    (fun L : ℕ => probability a L -
      (LargeL.P_inf a (D_a a) + ∑ q ∈ StationaryPhase.indices a,
        W a (StationaryPhase.bq q) *
          Real.cos (2*(L:ℝ)*Real.arcsin (StationaryPhase.bq q/a)+π/4) /
          √(π*StationaryPhase.bq q*StationaryPhase.d a (StationaryPhase.bq q)*L)))
      =O[atTop] (fun L => (L:ℝ)⁻¹) :=
  StationaryPhase.equation24_of_closed (WeightProof.weight ha) _ _ (WeightProof.closed_error ha)
