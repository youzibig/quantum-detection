module
public import QuantumDetectionLean.Upstream

public import Mathlib.Analysis.Calculus.SmoothSeries
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

lemma derivative_series {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ => ((n:ℝ)+1)*‖c n‖^2))
    (hf : ∀ᶠ t in 𝓝 (-I*a), HasSum (fun n : ℕ => c n * exp (-I*t)^(n+1)) (f t)) :
    HasSum (fun n : ℕ => ((n:ℂ)+1) * c n * (Real.exp (-a) : ℂ)^(n+1))
      (I * deriv f (-I*a)) := by
  let r := Real.exp (-a/2)
  have hr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]; linarith
  obtain ⟨C,hC⟩ := hc.tendsto_atTop_zero.bddAbove_range
  have hb (n : ℕ) : ‖c n‖ ≤ C + 1 := by
    have h : ((n:ℝ)+1)*‖c n‖^2 ≤ C := hC (mem_range_self n)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖c n‖)]
  let g (n : ℕ) (t : ℂ) := c n * exp (-I*t)^(n+1)
  let d (n : ℕ) (t : ℂ) := -I * ((n:ℂ)+1) * g n t
  let U := Metric.ball (-I*a) (a/2)
  have h0 : -I*a ∈ U := Metric.mem_ball_self (half_pos ha)
  have hg (n : ℕ) (t : ℂ) (_ : t ∈ U) : HasDerivAt (g n) (d n t) t := by
    convert ((((hasDerivAt_id' t).const_mul (-I)).cexp.pow (n+1)).const_mul (c n)) using 1
    simp [d,g,pow_succ]; ring
  let M (n : ℕ) := ((n:ℝ)+1)*r^(n+1)*(C+1)
  have hm : Summable M := by
    have h := (summable_nat_add_iff 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
    simpa [M] using h.mul_right (C+1)
  have hd (n : ℕ) (t : ℂ) (ht : t ∈ U) : ‖d n t‖ ≤ M n := by
    have he : ‖exp (-I*t)‖ ≤ r := by
      have hh := im_le_norm (t- -I*a)
      rw [← dist_eq_norm] at hh
      have h := hh.trans_lt (Metric.mem_ball.mp ht)
      simp at h
      simp [norm_exp,r]; linarith
    have hnn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
    simp only [d,g,norm_mul,norm_neg,norm_I,one_mul,hnn,norm_pow,M]
    rw [mul_comm ‖c n‖,← mul_assoc]
    gcongr
    exact hb n
  have h := hasDerivAt_tsum_of_isPreconnected hm Metric.isOpen_ball
    (convex_ball (-I*a) (a/2)).isPreconnected hg hd h0 hf.self_of_nhds.summable h0
  have he : f =ᶠ[𝓝 (-I*a)] (fun t => ∑' n, g n t) := hf.mono fun _ ht => ht.tsum_eq.symm
  rw [(h.congr_of_eventuallyEq he).deriv]
  convert ((Summable.of_norm_bounded hm (fun n => hd n _ h0)).hasSum.mul_left I) using 1
  ext n
  have e : exp (-I*(-I*a)) = (Real.exp (-a) : ℂ) := by
    rw [← mul_assoc,neg_mul_neg,I_mul_I,neg_one_mul,ofReal_exp,ofReal_neg]
  simp only [d,g,e]
  linear_combination ((n:ℂ)+1)*c n*(Real.exp (-a) : ℂ)^(n+1)*I_sq

lemma energy_sum {b t : ℕ → ℂ} {B : ℝ} {M : ℂ}
    (hb : HasSum (fun n : ℕ => ((n:ℝ)+1)*‖b n‖^2) B)
    (ht : Summable (fun n : ℕ => ((n:ℝ)+1)*‖t n‖^2))
    (hm : HasSum (fun n : ℕ => ((n:ℂ)+1)*conj (b n)*t n) M) :
    energy (fun n => b n + t n) = B + energy t + 2*M.re := by
  have hr := hm.map Complex.reCLM (Complex.reCLM.continuous)
  unfold energy
  refine HasSum.tsum_eq ?_
  convert (hb.add ht.hasSum).add (hr.mul_left 2) using 1
  ext n
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring
  rfl

lemma geometric_energy {a : ℝ} (ha : 0 < a) (s : ℝ) (r : ℂ) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*‖I*(s:ℂ)^2*r*(Real.exp (-a) : ℂ)^(n+1)‖^2)
      ((s^2)^2*‖r‖^2/(4*Real.sinh a ^ 2)) := by
  let v := Real.exp (-a)
  have hn := Real.exp_pos (-a)
  have hv : ‖v^2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _),← Real.exp_natCast_mul,Real.exp_lt_one_iff]
    norm_num; linarith
  have h : HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*(v^2)^(n+1)) (v^2/(1-v^2)^2) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => (n:ℝ)*(v^2)^n) 1).mpr
    simpa using hasSum_coe_mul_geometric_of_norm_lt_one hv
  convert h.mul_right ((s^2)^2*‖r‖^2) using 1
  · ext n
    simp [v,norm_pow,← pow_mul,Real.norm_eq_abs,norm_exp]
    ring
  · have hs : Real.sinh a = (1-v^2)/(2*v) := by
      rw [Real.sinh_eq,show Real.exp a = v⁻¹ by simp [v,Real.exp_neg]]
      change (v⁻¹-v)/2 = _
      have : v ≠ 0 := hn.ne'
      field_simp
    rw [hs]
    rw [div_pow,← mul_div_assoc,div_div_eq_mul_div,div_eq_mul_inv, mul_inv]
    ring
