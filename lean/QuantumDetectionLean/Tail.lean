module
public import QuantumDetectionLean.Series

public import QuantumDetectionLean.Core
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

namespace Periodization
open scoped Real
abbrev Box := ℝ × ℝ × ℝ
def K : Set Box := Icc (-4) 4 ×ˢ Icc (-1) 1 ×ˢ Icc (-(1/6)) (1/6)
def tailShape (z : ℝ) : ℂ := z + I*(1-√(1-z^2) : ℝ)
def den (p : Box) := 1+p.1*p.2.2
def invArg (p : Box) := p.2.1*p.2.2/den p
def A (p : Box) : ℂ := (-(p.1)/den p : ℝ) +
    I*(p.2.1/(den p^2*(1+√(1-invArg p^2))) : ℝ)

lemma safe {p : Box} (hp : p ∈ K) : 1/3 ≤ den p ∧ |invArg p| ≤ 1/2 := by
  have ht := abs_le.mpr hp.1
  have he := abs_le.mpr hp.2.1
  have hx := abs_le.mpr hp.2.2
  have h : |p.1 * p.2.2| ≤ 4*(1/6) := by rw [abs_mul]; gcongr
  have hd : 1/3 ≤ den p := by unfold den; linarith [(abs_le.mp h).1]
  refine ⟨hd,?_⟩
  have h0 : 0 < den p := by linarith
  rw [invArg,abs_div,abs_of_pos h0,div_le_iff₀ h0,abs_mul]
  exact (mul_le_mul he hx (abs_nonneg _) zero_le_one).trans (by linarith)

@[fun_prop] lemma lift {p : Box} {f : Box → ℝ} (hf : ContDiffAt ℝ 1 f p) :
    ContDiffAt ℝ 1 (fun x => (f x : ℂ)) p :=
  ofRealCLM.contDiff.contDiffAt.comp _ hf
lemma smooth {p : Box} (hp : p ∈ K) : ContDiffAt ℝ 1 A p := by
  obtain ⟨hd,hu⟩ := safe hp
  have h0 : den p ≠ 0 := by linarith
  have hz : 1-invArg p^2 ≠ 0 := by nlinarith [sq_abs (invArg p),abs_nonneg (invArg p)]
  have hw : 1+√(1-invArg p^2) ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ 1 den p := by unfold den; fun_prop
  have h2 : ContDiffAt ℝ 1 invArg p := by unfold invArg; fun_prop (disch := assumption)
  unfold A
  fun_prop (disch := first | assumption | exact mul_ne_zero (pow_ne_zero _ h0) hw)

lemma expansion {p : Box} (hp : p ∈ K) :
    tailShape (invArg p) = ↑(p.2.1*p.2.2 : ℝ) + (p.2.1*p.2.2^2 : ℝ) * A p := by
  obtain ⟨hd,hu⟩ := safe hp
  have h0 : den p ≠ 0 := by linarith
  have he : 1-√(1-invArg p^2) = invArg p^2/(1+√(1-invArg p^2)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-invArg p^2 by
      nlinarith [sq_abs (invArg p), abs_nonneg (invArg p)])]
  have h1 : invArg p = p.2.1*p.2.2 + p.2.1*p.2.2^2*(-p.1/den p) := by
    unfold invArg; field_simp; unfold den; ring
  have h2 : 1-√(1-invArg p^2) = p.2.1*p.2.2^2*(p.2.1/(den p^2*(1+√(1-invArg p^2)))) := by
    rw [he,div_mul_eq_div_div]; unfold invArg; ring
  unfold tailShape A
  rw [h2]
  conv_lhs => lhs; rw [h1]
  push_cast
  ring

lemma boundA : ∃ C : ℝ, 0 ≤ C ∧ ∀ t e x : ℝ, (t,e,x) ∈ K →
    DifferentiableAt ℝ (fun y => A (y,e,x)) t ∧ ‖A (t,e,x)‖ ≤ C ∧
    ‖deriv (fun y => A (y,e,x)) t‖ ≤ C := by
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := A)
    (fun p hp => (smooth hp).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ A)
    (fun p hp => ((smooth hp).continuousAt_fderiv (by decide)).continuousWithinAt)
  refine ⟨max 0 (max B D),le_max_left ..,?_⟩
  intro t e x h
  have hd := ((smooth h).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ (e,x))) rfl
  refine ⟨hd.differentiableAt,(hB _ h).trans (by simp),?_⟩
  simp only [Function.comp_def] at hd
  rw [hd.deriv]
  refine ((fderiv ℝ A (t,e,x)).le_opNorm (1,0)).trans ?_
  simpa [Prod.norm_def] using (hD _ h).trans (show D ≤ max 0 (max B D) by simp)

def x (n : ℕ) := 1/(2*π*((n:ℝ)+1))
def pair (n : ℕ) (e t : ℝ) :=
  tailShape (e/(t+2*π*((n:ℝ)+1))) + tailShape (e/(t-2*π*((n:ℝ)+1)))
def tail (e t : ℝ) := ∑' n, pair n e t
lemma small (n : ℕ) : |x n| ≤ 1/6 := by
  have hp := Real.pi_gt_three
  rw [x,abs_of_pos (by positivity)]
  gcongr; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le]

lemma weight : Summable (fun n => (x n)^2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  convert h.mul_left (1/(2*π)^2) using 1
  ext n
  push_cast
  unfold x
  field_simp

lemma pair_eq (n : ℕ) {e t : ℝ} (he : |e| ≤ 1) (ht : |t| ≤ 4) :
    pair n e t = ↑(e*x n^2 : ℝ) * (A (t,e,x n)+A (t,e,-x n)) := by
  have h1 : (t,e,x n) ∈ K := ⟨abs_le.mp ht,abs_le.mp he,abs_le.mp (small n)⟩
  have h2 : (t,e,-x n) ∈ K := ⟨abs_le.mp ht,abs_le.mp he,abs_le.mp (by simpa using small n)⟩
  have hp_pi := Real.pi_gt_three
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy : 2*π*((n:ℝ)+1) ≠ 0 := by positivity
  have hden_p : t + 2*π*((n:ℝ)+1) ≠ 0 := by nlinarith [(abs_le.mp ht).1]
  have hden_m : t - 2*π*((n:ℝ)+1) ≠ 0 := by nlinarith [(abs_le.mp ht).2]
  have hden_1 : 1 + t * x n ≠ 0 := (safe h1).1.trans_lt' (by norm_num) |>.ne'
  have hden_2 : 1 + t * (-x n) ≠ 0 := (safe h2).1.trans_lt' (by norm_num) |>.ne'
  have hp : e/(t+2*π*((n:ℝ)+1)) = invArg (t,e,x n) := by
    unfold invArg den
    dsimp
    rw [div_eq_div_iff hden_p hden_1, x]
    field_simp
    ring
  have hm : e/(t-2*π*((n:ℝ)+1)) = invArg (t,e,-x n) := by
    unfold invArg den
    dsimp
    rw [div_eq_div_iff hden_m hden_2, x]
    field_simp
    ring
  rw [pair,hp,hm,expansion h1,expansion h2]
  push_cast; ring

theorem tail_C1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ e t : ℝ, |e| ≤ 1 → |t| ≤ π →
    DifferentiableAt ℝ (tail e) t ∧
    ‖tail e t‖ ≤ C * |e| ∧
    ‖deriv (tail e) t‖ ≤ C * |e| := by
  obtain ⟨B, hB, hA⟩ := boundA
  let S := ∑' n, (x n)^2
  have hS : 0 ≤ S := tsum_nonneg fun n => sq_nonneg _
  refine ⟨2 * B * S, by positivity, ?_⟩
  intro e t he ht
  have ht4 : t ∈ Ioo (-4 : ℝ) 4 := by
    have := Real.pi_lt_four
    constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  have hpair_d : ∀ n : ℕ, ∀ y ∈ Ioo (-4 : ℝ) 4,
      HasDerivAt (pair n e)
        (↑(e * (x n)^2 : ℝ) * (deriv (fun z => A (z, e, x n)) y +
          deriv (fun z => A (z, e, -x n)) y)) y := by
    intro n y hy
    have hK1 : (y, e, x n) ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, abs_le.mp he, abs_le.mp (small n)⟩
    have hK2 : (y, e, -x n) ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, abs_le.mp he, abs_le.mp (by simpa using small n)⟩
    have hd1 := (hA y e (x n) hK1).1.hasDerivAt
    have hd2 := (hA y e (-x n) hK2).1.hasDerivAt
    have heq : pair n e =ᶠ[𝓝 y] fun z => ↑(e * (x n)^2 : ℝ) * (A (z, e, x n) + A (z, e, -x n)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact pair_eq n he (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
    exact ((hd1.add hd2).const_mul _).congr_of_eventuallyEq heq
  let u : ℕ → ℝ := fun n => 2 * B * |e| * (x n)^2
  have hu : Summable u := by
    simpa [u, mul_assoc] using weight.mul_left (2 * B * |e|)
  have hnorm_pair : ∀ n : ℕ, ∀ y ∈ Ioo (-4 : ℝ) 4, ‖pair n e y‖ ≤ u n := by
    intro n y hy
    have hK1 : (y, e, x n) ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, abs_le.mp he, abs_le.mp (small n)⟩
    have hK2 : (y, e, -x n) ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, abs_le.mp he, abs_le.mp (by simpa using small n)⟩
    rw [pair_eq n he (abs_le.mpr ⟨hy.1.le, hy.2.le⟩), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (x n))]
    have hsum : ‖A (y, e, x n) + A (y, e, -x n)‖ ≤ 2 * B :=
      (norm_add_le _ _).trans (by linarith [(hA y e (x n) hK1).2.1, (hA y e (-x n) hK2).2.1])
    calc |e| * (x n)^2 * ‖A (y, e, x n) + A (y, e, -x n)‖
        ≤ |e| * (x n)^2 * (2 * B) := by gcongr
      _ = u n := by unfold u; ring
  have hnorm_deriv : ∀ n : ℕ, ∀ y ∈ Ioo (-4 : ℝ) 4,
      ‖↑(e * (x n)^2 : ℝ) * (deriv (fun z => A (z, e, x n)) y +
        deriv (fun z => A (z, e, -x n)) y)‖ ≤ u n := by
    intro n y hy
    have hK1 : (y, e, x n) ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, abs_le.mp he, abs_le.mp (small n)⟩
    have hK2 : (y, e, -x n) ∈ K := ⟨⟨hy.1.le, hy.2.le⟩, abs_le.mp he, abs_le.mp (by simpa using small n)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (x n))]
    have hsum : ‖deriv (fun z => A (z, e, x n)) y + deriv (fun z => A (z, e, -x n)) y‖ ≤ 2 * B :=
      (norm_add_le _ _).trans (by linarith [(hA y e (x n) hK1).2.2, (hA y e (-x n) hK2).2.2])
    calc |e| * (x n)^2 * ‖deriv (fun z => A (z, e, x n)) y + deriv (fun z => A (z, e, -x n)) y‖
        ≤ |e| * (x n)^2 * (2 * B) := by gcongr
      _ = u n := by unfold u; ring
  have hsum_t : Summable (fun n => pair n e t) :=
    Summable.of_norm_bounded hu fun n => hnorm_pair n t ht4
  have hd_tail : HasDerivAt (tail e)
      (∑' n, ↑(e * (x n)^2 : ℝ) * (deriv (fun z => A (z, e, x n)) t +
        deriv (fun z => A (z, e, -x n)) t)) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => pair n e y)
      (g' := fun n y => ↑(e * (x n)^2 : ℝ) * (deriv (fun z => A (z, e, x n)) y +
        deriv (fun z => A (z, e, -x n)) y))
      (u := u) (t := Ioo (-4 : ℝ) 4) hu isOpen_Ioo isPreconnected_Ioo hpair_d hnorm_deriv ht4 hsum_t ht4
  have hu_tsum : ∑' n, u n = 2 * B * S * |e| := by
    simp only [u, S]
    rw [tsum_mul_left]
    ring
  refine ⟨hd_tail.differentiableAt, ?_, ?_⟩
  · unfold tail
    exact (norm_tsum_le_tsum_norm hsum_t.norm).trans
      ((Summable.tsum_le_tsum (fun n => hnorm_pair n t ht4) hsum_t.norm hu).trans_eq hu_tsum)
  · rw [hd_tail.deriv]
    have hsum_d : Summable (fun n => ↑(e * (x n)^2 : ℝ) *
        (deriv (fun z => A (z, e, x n)) t + deriv (fun z => A (z, e, -x n)) t)) :=
      Summable.of_norm_bounded hu fun n => hnorm_deriv n t ht4
    exact (norm_tsum_le_tsum_norm hsum_d.norm).trans
      ((Summable.tsum_le_tsum (fun n => hnorm_deriv n t ht4) hsum_d.norm hu).trans_eq hu_tsum)

end Periodization
end QD
