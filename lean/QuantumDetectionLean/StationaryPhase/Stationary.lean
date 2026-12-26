module
public import QuantumDetectionLean.StationaryPhase.Phase
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

variable {T κ : ℝ} {ψ v F B : ℝ → ℝ}

/-- The quotient t F(t)/ψ'(t) is regularized before estimating variation. -/
structure Amplitude (T κ : ℝ) (v F B : ℝ → ℝ) : Prop where
  regular : Expansion T B
  center : F 0 = κ * B 0
  identity : ∀ t ∈ Ioo 0 T, t * F t = v t * B t

def mainTerm (κ f α L : ℝ) := √(2*π/(L*κ)) * f * cos (L*α + π/4)

lemma normalize {L : ℝ} (hL : 0 < L) (hk : 0 < κ) (c α : ℝ) :
    (2*c*√(κ/2)) * (√(π/L)/2 * cos (L*α+π/4)) =
    mainTerm κ (κ*c) α L / 2 := by
  have he : √(2*π/(L*κ)) * κ = 2 * √(κ/2) * √(π/L) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
  unfold mainTerm
  linear_combination -(c*cos (L*α+π/4)/2)*he

theorem stationary_half (p : Phase T ψ v κ) (h : Amplitude T κ v F B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      IntervalIntegrable (fun t => F t * cos (L*ψ t)) volume 0 T ∧
      |(∫ t in (0:ℝ)..T, F t * cos (L*ψ t)) - mainTerm κ (F 0) (ψ 0) L / 2| ≤ C/L := by
  let c := B 0 * √(κ/2)
  have hc : B 0 - c * scale ψ 0 = 0 := by
    unfold c scale
    rw [p.quad_zero, mul_assoc, mul_inv_cancel₀ (by have := p.curvature; positivity)]
    ring
  obtain ⟨w,hw,he⟩ := h.regular.sub ((expansion_const T c).mul p.scale_exp)
  obtain ⟨M,hM,hm⟩ := nonstationary p.length.le p.cont p.diff p.iv hw
  have hr := p.coord_pos (right_mem_Ioc.mpr p.length)
  refine ⟨M + |2*c| * (1 / coord ψ T), by positivity, ?_⟩
  intro L hL
  obtain ⟨hi,hb⟩ := hm L hL
  obtain ⟨hj,hj'⟩ := p.coord_integral L
  have e : (fun t => F t * cos (L*ψ t)) =ᵐ[volume.restrict (uIoc 0 T)]
      fun t => w t * (v t * cos (L*ψ t)) + 2*c * (speed ψ v t * cos (L*ψ t)) := by
    apply ae_inside p.length
    intro t ht
    have ew := he t ht
    dsimp only at ew ⊢
    rw [hc, zero_add, p.scale_eq (Ioo_subset_Ioc_self ht)] at ew
    have hp := p.coord_pos (Ioo_subset_Ioc_self ht)
    have ht' := ht.1
    unfold speed
    apply mul_left_cancel₀ ht'.ne'
    linear_combination cos (L*ψ t) * (h.identity t ht) + v t * cos (L*ψ t) * ew
  refine ⟨(hi.add (hj.const_mul (2*c))).congr_ae e.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict e, intervalIntegral.integral_add hi (hj.const_mul _),
    intervalIntegral.integral_const_mul, hj', h.center, ← normalize hL p.curvature]
  have hc' : 2*B 0*√(κ/2) = 2*c := by unfold c; ring
  rw [hc', add_sub_assoc, ← mul_sub, add_div, mul_div_assoc]
  refine (abs_add_le _ _).trans (add_le_add hb ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (fresnel_bound hL hr _) (abs_nonneg _)

/-- Both one-sided normal forms may have different BV remainders. -/
theorem stationary {v' B' : ℝ → ℝ} (p : Phase T ψ v κ)
    (q : Phase T (fun x => ψ (-x)) v' κ)
    (h : Amplitude T κ v F B) (k : Amplitude T κ v' (fun x => F (-x)) B') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      |(∫ t in -T..T, F t * cos (L*ψ t)) - mainTerm κ (F 0) (ψ 0) L| ≤ C/L := by
  obtain ⟨C,hC,hc⟩ := stationary_half p h
  obtain ⟨D,hD,hd⟩ := stationary_half q k
  refine ⟨D+C, add_nonneg hD hC, ?_⟩
  intro L hL
  obtain ⟨hi,hb⟩ := hc L hL
  obtain ⟨hj,he⟩ := hd L hL
  let f := fun t => F t * cos (L*ψ t)
  have hj' : IntervalIntegrable f volume (-T) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa [f] using hj.symm
  have e : (∫ t in (0:ℝ)..T, f (-t)) = ∫ t in -T..0, f t := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  change |(∫ t in (0:ℝ)..T, f (-t)) - mainTerm κ (F (-0)) (ψ (-0)) L / 2| ≤ _ at he
  rw [e, neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals hj' hi, add_div]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add he hb))
  congr 1
  ring

#print axioms stationary_half
#print axioms stationary

