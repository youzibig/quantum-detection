module
public import QuantumDetectionLean.Branch

public import QuantumDetectionLean.Series
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

namespace Channels.Root
variable {P : Channels} (Z : P.Root)
abbrev Data := Physical (Fminus (P := P)) Z.Bn P.o.re
def remCoeff (X : Z.Data) (s : ℝ) (n : ℕ) := X.coeff s n - Z.Bn s (n+1)
def cross (s : ℝ) := (s:ℂ)^2 * conj (Z.r s) * deriv (Z.T s) (-I*Z.alpha s)

lemma refl_tendsto : Tendsto (fun s : ℝ => (-Z.z s,s)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun s : ℝ => (-Z.z s,s)) 0 := by
    have hz : ContinuousAt (fun s : ℝ => Z.z s) 0 :=
      Z.az.continuousAt.comp_of_eq continuous_ofReal.continuousAt (by simp)
    exact hz.neg.prodMk continuousAt_id
  simpa [Z.z0,show ((0:ℂ),(0:ℝ)) = 0 from rfl] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

lemma mirror_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, (s:ℂ)^2 * (-Z.z s) = -I*Z.alpha s ∧
    (-Z.z s).im < 0 ∧ -Z.z s ≠ Z.z s := by
  filter_upwards [Z.height,self_mem_nhdsWithin] with s h hs
  have hi : 0 < (Z.z s).im := pos_of_mul_pos_right h.2.1 (sq_nonneg _)
  refine ⟨?_,by simpa using hi,?_⟩
  · rw [h.2.2,← mul_assoc,← mul_assoc,neg_mul_neg,I_mul_I]; ring
  · intro e; have he := congrArg Complex.im e; simp at he; linarith

theorem mirror (X : Z.Data) : ∀ᶠ s : ℝ in 𝓝[>] 0, HasSum
    (fun n : ℕ => ((n:ℂ)+1)*conj (Z.Bn s (n+1))*Z.remCoeff X s n) (Z.cross s) := by
  filter_upwards [Z.refl_tendsto.eventually X.series.eventually_nhds, Z.mirror_pos, Z.height,
    Z.fourier_B,X.regularFinite,self_mem_nhdsWithin] with s h e hp hb ht hs
  change 0 < s at hs
  have hn := pow_ne_zero 2 (ofReal_ne_zero.mpr hs.ne')
  have ts : Tendsto (fun t : ℂ => (t/(s:ℂ)^2,s)) (𝓝 (-I*Z.alpha s)) (𝓝 (-Z.z s,s)) := by
    rw [← e.1]
    simpa only [mul_div_cancel_left₀ _ hn] using
      (show ContinuousAt (fun t : ℂ => (t/(s:ℂ)^2,s)) ((s:ℂ)^2 * (-Z.z s)) by fun_prop).tendsto
  have hf : ∀ᶠ t in 𝓝 (-I*Z.alpha s),
      HasSum (fun n => Z.remCoeff X s n * exp (-I*t)^(n+1)) (Z.T s t) := by
    filter_upwards [ts.eventually h, ts.eventually ((continuous_im.comp continuous_fst).continuousAt
      (x := (-Z.z s,s)).eventually (Iio_mem_nhds e.2.1)),
      continuous_im.continuousAt.eventually (Iio_mem_nhds
        (show (-I*Z.alpha s).im < 0 by simpa using hp.2.1))] with t hf hi ht'
    have hF := hf hs hi
    simp only [mul_div_cancel₀ _ hn] at hF
    simpa [remCoeff,T,sub_mul] using hF.sub (hb t (le_of_lt ht'))
  have d := derivative_series hp.2.1 (c := Z.remCoeff X s) ht hf
  convert d.mul_left (-I*(s:ℂ)^2*conj (Z.r s)) using 1
  · ext n; simp only [Bn,map_mul,map_pow,conj_ofReal,conj_I]; ring
  · rw [cross]; linear_combination ((s:ℂ)^2 * conj (Z.r s) * deriv (Z.T s) (-I*Z.alpha s))*I_sq

lemma cross_eq : ∀ᶠ s : ℝ in 𝓝[>] 0,
    Z.cross s = conj (Z.r s) * part Z.regular (-Z.z s,s) := by
  have ht : Tendsto (fun s : ℝ => (-Z.z s,(s:ℂ))) (𝓝[>] 0) (𝓝 0) :=
    by
      have t : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact Z.refl_tendsto.fst_nhds.prodMk_nhds t
  filter_upwards [ht.eventually Z.filled_eq.eventually_nhds, ht.eventually Z.scaled_deriv,
    Z.mirror_pos,self_mem_nhdsWithin] with s h hd e hs
  have hn := ofReal_ne_zero.mpr (show 0 < s from hs).ne'
  have hn' := pow_ne_zero 2 hn
  have ts : Tendsto (fun t : ℂ => (t/(s:ℂ)^2,(s:ℂ))) (𝓝 (-I*Z.alpha s)) (𝓝 (-Z.z s,(s:ℂ))) := by
    rw [← e.1]
    simpa only [mul_div_cancel_left₀ _ hn'] using
      (show ContinuousAt (fun t : ℂ => (t/(s:ℂ)^2,(s:ℂ))) ((s:ℂ)^2 * (-Z.z s)) by fun_prop).tendsto
  have he : Z.T s =ᶠ[𝓝 (-I*Z.alpha s)] Z.filled s := by
    filter_upwards [ts.eventually h, ts.fst_nhds.eventually_ne e.2.2] with t ht' hne
    simpa [mul_div_cancel₀ _ hn'] using ht' hn hne
  rw [cross,he.deriv_eq,← e.1,mul_comm ((s:ℂ)^2),mul_assoc]
  exact congrArg (conj (Z.r s) * ·) (hd hn)

lemma part_zero : part Z.regular 0 = P.o * (1/2) := by
  have h := (part_deriv (Z.smooth.differentiableAt (by decide))).deriv
  have h1 := (art.comp_of_eq (analyticAt_const.add analyticAt_id)
    (show (1:ℂ)+id 0 = 1 by simp))
  have h2 := (art.comp_of_eq (analyticAt_const.sub analyticAt_id)
    (show (1:ℂ)-id 0 = 1 by simp))
  have h3 := (analyticAt_const (v := (1:ℂ))).add (h1.mul h2)
  have d : HasDerivAt shape (1/2) 0 := by
    convert! (hasDerivAt_id' (0:ℂ)).div h3.differentiableAt.hasDerivAt (by simp) using 1
    norm_num [shape]
  rw [← h]
  exact Z.limit_shape.deriv_eq.trans ((d.const_mul P.o).const_add _).deriv

lemma interference : (fun s : ℝ => Z.cross s + P.o) =O[𝓝[>] 0] (fun s => s) := by
  let f (s : ℂ) := conj (Z.r s) * part Z.regular (-Z.z s,s)
  have hp : ContDiffAt ℂ 1 (part Z.regular) 0 :=
    (Z.smooth.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hz : DifferentiableAt ℂ (fun s => (-Z.z s,s)) 0 := Z.az.differentiableAt.neg.prodMk differentiableAt_id
  have hg : DifferentiableAt ℂ (part Z.regular) (-Z.z 0,0) := by
    rw [Z.z0,neg_zero]; exact hp.differentiableAt (by decide)
  have hf : DifferentiableAt ℝ f 0 :=
    (conjCLE.differentiableAt.comp _ ((Z.rsmooth.differentiableAt (by decide)).restrictScalars ℝ)).mul
      ((hg.comp (f := fun s => (-Z.z s,s)) _ hz).restrictScalars ℝ)
  have h0 : f 0 = -P.o := by
    unfold f
    rw [Z.z0,neg_zero,show ((0:ℂ),(0:ℂ)) = 0 from rfl,Z.part_zero,Z.rzero]
    unfold Channels.o
    split <;> simp [map_ofNat]
  have hd : DifferentiableAt ℝ (fun s : ℝ => f s) 0 :=
    DifferentiableAt.comp (f := fun s : ℝ => (s:ℂ)) (g := f) 0 (by simpa using hf) ofRealCLM.differentiableAt
  have ho := hd.isBigO_sub
  simp only [ofReal_zero,h0,sub_neg_eq_add,sub_zero] at ho
  exact (ho.mono nhdsWithin_le_nhds).congr'
    (Z.cross_eq.mono fun s hs => by simp only [hs,f]) EventuallyEq.rfl

def poleEnergy (s : ℝ) := (s^2)^2*‖Z.r s‖^2/(4*Real.sinh (Z.alpha s)^2)
def delta (X : Z.Data) (s : ℝ) := energy (X.coeff s) - energy X.critical

theorem finite_part (X : Z.Data) :
    (fun s => Z.delta X s - Z.poleEnergy s - (-3/2)*P.o.re) =O[𝓝[>] (0:ℝ)] (fun s => s) := by
  have hr : (fun s => (Z.cross s + P.o).re) =O[𝓝[>] (0:ℝ)] (fun s => s) := by
    obtain ⟨C,h⟩ := isBigO_iff.mp Z.interference
    refine isBigO_iff.mpr ⟨C,h.mono fun s hs => ?_⟩
    rw [Real.norm_eq_abs]
    exact (abs_re_le_norm _).trans hs
  refine (X.regularEnergy.add (hr.const_mul_left 2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Z.height,Z.mirror X,X.regularFinite] with s h hm ht
  have e : energy (X.coeff s) = Z.poleEnergy s + energy (Z.remCoeff X s) + 2*(Z.cross s).re := by
    have hh := energy_sum (b := fun n => Z.Bn s (n+1)) (t := Z.remCoeff X s)
      (geometric_energy h.2.1 s (Z.r s)) ht hm
    simpa only [remCoeff,add_sub_cancel,poleEnergy] using hh
  rw [delta,e,add_re]
  unfold remCoeff
  ring
