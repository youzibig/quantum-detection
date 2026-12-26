module
public import QuantumDetectionLean.Glue.Parseval
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory LargeL
def paired (a : ℝ) (L : ℕ) (ω : ℝ) (n : ℕ) :=
  chanNum a L (ω+2*π*(n+1:ℕ)) + chanNum a L (ω-2*π*(n+1:ℕ))

lemma shifted_T (ω : ℝ) :
    Tendsto (fun n : ℕ => ω+2*π*n) atTop atTop ∧
    Tendsto (fun n : ℕ => -(ω-2*π*n)) atTop atTop := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop two_pi_pos
  exact ⟨tendsto_atTop_add_const_left _ _ ht,by
    simpa [sub_eq_add_neg,add_comm] using tendsto_atTop_add_const_left _ (-ω) ht⟩

lemma pair_sum {a : ℝ} (ha : 0 < a) (L : ℕ) (ω : ℝ) : Summable (paired a L ω) := by
  obtain ⟨N,C,_,h⟩ := norm_chanPair_uniform_bound (ω := ω) ha L
  have hs := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ)^2)⁻¹) 1).mpr
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  refine Summable.of_norm_bounded_eventually (hs.mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  have hu := (shifted_T ω).1.comp (tendsto_add_atTop_nat 1)
  have hv := (shifted_T ω).2.comp (tendsto_add_atTop_nat 1)
  filter_upwards [eventually_ge_atTop N,hu.eventually (eventually_gt_atTop a),
    hv.eventually (eventually_gt_atTop a)] with n hn hp hm
  have he : |ω+2*π*(n+1:ℕ)| ≠ a := (lt_abs.mpr (.inl hp)).ne'
  have he' : |ω-2*π*(n+1:ℕ)| ≠ a := (lt_abs.mpr (.inr hm)).ne'
  have ht : Tendsto (fun ξ => chanPair a L ω ξ n) (𝓝[>] 0) (𝓝 (paired a L ω n)) :=
    (tendsto_chanTerm_boundary ha he L).add (tendsto_chanTerm_boundary ha he' L)
  apply le_of_tendsto ht.norm
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ξ hξ
  simpa using h n hn ξ hξ.1 hξ.2.le

lemma num_meas (a : ℝ) (L : ℕ) : Measurable (chanNum a L) := by
  unfold chanNum chanDen chanRho outH bandD
  have hi : MeasurableSet {x : ℝ | |x| < a} := measurableSet_lt continuous_abs.measurable measurable_const
  have ho : MeasurableSet {x : ℝ | a < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hs : MeasurableSet {x : ℝ | 0 ≤ x} := measurableSet_Ici
  apply Measurable.mul
  · apply Measurable.ite hi (by fun_prop)
    apply Measurable.ite ho _ measurable_const
    exact measurable_const.mul (continuous_ofReal.measurable.comp
      ((Measurable.ite hs measurable_const measurable_const).div (by fun_prop)))
  · apply Measurable.pow_const
    apply Measurable.ite hi (by fun_prop)
    have ht : Measurable (fun x : ℝ => if 0 ≤ x then (1:ℂ) else -1) :=
      Measurable.ite hs measurable_const measurable_const
    fun_prop

lemma meas_N {a : ℝ} (ha : 0 < a) (L : ℕ) : Measurable (N_L a L) := by
  apply (num_meas a L).add
  apply measurable_of_tendsto_metrizable' (f := fun n : ℕ => fun ω =>
    ∑ i ∈ Finset.range n, paired a L ω i) atTop
  · intro n
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((num_meas a L).comp (by fun_prop : Measurable (fun ω : ℝ => ω+2*π*(i+1:ℕ)))).add
        ((num_meas a L).comp (by fun_prop : Measurable (fun ω : ℝ => ω-2*π*(i+1:ℕ))))
  · apply tendsto_pi_nhds.mpr
    intro ω
    exact (pair_sum ha L ω).hasSum.tendsto_sum_nat

lemma den_zero (a ω : ℝ) : D_a a ω = 1/2+N_L a 0 ω := by
  simp [D_a,N_L,chanNum,add_assoc]

lemma meas_D {a : ℝ} (ha : 0 < a) : Measurable (D_a a) := by
  rw [show D_a a = fun t => 1/2+N_L a 0 t from funext (den_zero a)]
  exact measurable_const.add (meas_N ha 0)


lemma chan_small {a : ℝ} {x : ℕ → ℝ} (ht : Tendsto (fun n => |x n|) atTop atTop) :
    Tendsto (fun n => chanDen a (x n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => (x n)^2-a^2) atTop atTop := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (tendsto_atTop_add_const_right _ (-(a^2)) ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))
  have hs := (Real.tendsto_sqrt_atTop.comp hh).inv_tendsto_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hs.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop a)] with n hn
  change a < |x n| at hn
  simp only [Function.comp_def,chanDen,ite_eq_right hn.not_gt,ite_eq_left hn,
    outH,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  split <;> simp

lemma den_periodic {a : ℝ} (ha : 0 < a) : Function.Periodic (D_a a) (2*π) := by
  intro ω
  let f := fun n : ℕ => chanDen a (ω+2*π*(n+1:ℕ))-chanDen a (ω-2*π*n)
  have ht : Tendsto f atTop (𝓝 0) := by
    have hu := (shifted_T ω).1.comp (tendsto_add_atTop_nat 1)
    have hv := (shifted_T ω).2
    have hp := chan_small (a := a) (x := fun n => ω+2*π*(n+1:ℕ))
      (tendsto_atTop_mono (fun _ => le_abs_self _) hu)
    have hm := chan_small (a := a) (x := fun n => ω-2*π*n)
      (tendsto_atTop_mono (fun _ => neg_le_abs _) hv)
    simpa [f] using hp.sub hm
  have hs := ((pair_sum ha 0 (ω+2*π)).hasSum.sub (pair_sum ha 0 ω).hasSum).tendsto_sum_nat
  have he (n : ℕ) : paired a 0 (ω+2*π) n - paired a 0 ω n = f (n+1)-f n := by
    simp only [paired,f,chanNum,pow_zero,mul_one]
    push_cast
    rw [show ω+2*π+2*π*((n:ℝ)+1) = ω+2*π*(n+1+1) by ring,
      show ω+2*π-2*π*((n:ℝ)+1) = ω-2*π*n by ring]
    abel
  simp only [he,Finset.sum_range_sub] at hs
  have hh := tendsto_nhds_unique hs (ht.sub_const (f 0))
  simp [paired,chanNum,f] at hh
  unfold D_a
  push_cast
  linear_combination hh

lemma open_part {a ω : ℝ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π) (f : ℝ → ℂ) :
    HasSum (fun m : ℤ => if |xCoord ω m| < a then f (xCoord ω m) else 0)
      (∑ m ∈ channelFinset a, if |xCoord ω m| < a then f (xCoord ω m) else 0) := by
  apply hasSum_sum_of_ne_finset_zero
  intro m hm
  exact ite_eq_right (fun h => hm (mem_channelFinset_of_abs_lt ha hw h))

lemma re_den {a ω : ℝ} (ha : 0 < a) (hw : ω ∈ Icc (-π) π) :
    (D_a a ω).re = 1/2+openReSum a ω := by
  let f := fun x => ((chanDen a x).re:ℂ)
  have he (m : ℤ) : f (xCoord ω m) =
      if |xCoord ω m| < a then (↑((dBand a (xCoord ω m))⁻¹):ℂ) else 0 := by
    unfold f chanDen
    split_ifs <;> simp [bandD,dBand]
  have hh : HasSum (fun m => f (xCoord ω m)) (openReSum a ω:ℂ) := by
    simp only [he]
    simpa [openReSum,apply_ite] using open_part ha hw (fun t => (↑((dBand a t)⁻¹):ℂ))
  have hs := paired_sum hh
  have hi := ((pair_sum ha 0 ω).hasSum.map Complex.reCLM Complex.reCLM.continuous).map
    Complex.ofRealCLM Complex.ofRealCLM.continuous
  have hu := hi.tsum_eq
  simp only [Complex.ofRealCLM_apply,Complex.reCLM_apply,paired,chanNum,pow_zero,mul_one,
    add_re,ofReal_add,Function.comp_def] at hu
  simp only [xCoord,f,Int.cast_zero,mul_zero,add_zero,Int.cast_neg,Int.cast_add,Int.cast_natCast,
    Int.cast_one,mul_neg,← sub_eq_add_neg] at hs
  push_cast at hu
  rw [← ofReal_inj,D_a,add_re,add_re,ofReal_add,ofReal_add]
  push_cast
  rw [hs]
  rw [show (1/2:ℂ).re = 1/2 by norm_num]
  push_cast
  linear_combination -hu
