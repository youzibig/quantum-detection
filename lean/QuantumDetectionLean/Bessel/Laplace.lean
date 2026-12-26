module
public import QuantumDetectionLean.Bessel.Root
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.Bessel
set_option maxHeartbeats 800000

open Complex (I)
open scoped ComplexConjugate

lemma boundary {F G : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.re)
    (hf : ContinuousWithinAt F {w : ℂ | 0 ≤ w.re} z)
    (hg : ContinuousWithinAt G {w : ℂ | 0 ≤ w.re} z)
    (he : ∀ w : ℂ, 0 < w.re → F w = G w) : F z = G z := by
  let p := fun s : ℝ => z + s
  have hp : Tendsto p (𝓝[>] 0) (𝓝 z) := by
    simpa [p] using (show Continuous (fun s : ℝ => z + s) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (p s).re := by
    filter_upwards [self_mem_nhdsWithin] with s h using
      (by simpa [p] using add_pos_of_nonneg_of_pos hz (mem_Ioi.mp h))
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hp, show ∀ᶠ s in 𝓝[>] (0:ℝ), p s ∈ {w : ℂ | 0 ≤ w.re}
    from hs.mono fun _ h => h.le⟩
  exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht)
    (hs.mono fun _ h => he _ h)

theorem laplace_J₀ {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), exp (-s*t) * J₀ t) = 1 / √(1+s^2) := by
  have h := lap_K_aux (z := s) hs
  rw [lap_K (z := s) hs, sub_add_cancel, ← R_sq, R_real, lap_real] at h
  have e : √(1+s^2) = √(1+s^2)^2 * (∫ t in Ioi (0:ℝ), exp (-s*t) * J₀ t) := by exact_mod_cast h
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show √(1+s^2) ≠ 0 by positivity)
  linear_combination -e

theorem laplace_J₁_div {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), exp (-s*t) * (J₁ t / t)) = √(1+s^2) - s := by
  have h := lap_K (z := s) hs
  rw [R_real, lap_real] at h
  calc
    _ = ∫ t in Ioi (0:ℝ), exp (-s*t) * K t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [K_eq (mem_Ioi.mp ht).ne']
    _ = _ := by exact_mod_cast h

theorem h₁_zero : h₁ 0 = 1 := by
  have h := boundary (F := lap K) (G := fun w => R w - w) (z := 0) le_rfl
    (lap_cont cK (intK 0) _) ((R_cont le_rfl).sub continuousAt_id).continuousWithinAt
    (fun _ hw => lap_K hw)
  have e : R 0 = 1 := by simpa using R_real 0
  rw [e, sub_zero, ← Complex.ofReal_zero, lap_real] at h
  simpa [h₁] using h

theorem lap_h₁ {z : ℂ} (hz : 0 ≤ z.re) :
    lap h₁ z * (1 + R z) = 1 + R z - z := by
  refine boundary (F := fun w => lap h₁ w * (1 + R w)) (G := fun w => 1 + R w - w) hz
    ((lap_cont ch₁ (inth₁ 0) _).mul (continuousWithinAt_const.add (R_cont hz).continuousWithinAt))
    ((continuousWithinAt_const.add (R_cont hz).continuousWithinAt).sub continuousWithinAt_id) ?_
  intro w hw
  have h := lap_parts (g := fun x => -K x) dh₁_aux zero_h₁ hw
    (by simpa using (intWave cK zero_K hw).neg)
  have e : lap (fun x => -K x) w = -lap K w := by simp [lap, integral_neg]
  rw [e, lap_K hw, h₁_zero, Complex.ofReal_one] at h
  apply mul_left_cancel₀ (show w ≠ 0 from fun e => by simp [e] at hw)
  linear_combination -(1+R w)*h - R_sq w

#print axioms laplace_J₀
#print axioms laplace_J₁_div
#print axioms h₁_zero
#print axioms lap_h₁

