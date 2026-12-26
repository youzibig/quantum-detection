module
public import QuantumDetectionLean.Glue.Energy
public import QuantumDetectionLean.Expansion
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

def S3 (p : ℕ) := thresholdA p * ∑ j ∈ Finset.Ico 1 p, (d_j p j ^ 3)⁻¹

lemma open_deriv {p j : ℕ} (hj : 1 ≤ j) (hj' : j < p) :
    HasDerivAt (fun a : ℂ => openDen p j (a,0))
      (-(thresholdA p:ℂ)*((d_j p j:ℂ)^3)⁻¹) (thresholdA p) := by
  let f := fun a : ℂ => openSqrt p j (a,0)
  have he : f (thresholdA p) = (d_j p j:ℂ) := openSqrt_at_zero hj hj'
  have hn : (d_j p j:ℂ) ≠ 0 := ofReal_ne_zero.mpr (d_j_pos hj hj').ne'
  have ho : AnalyticAt ℂ (openDen p j) (thresholdA p,0) := by
    simpa using analyticAt_openDen hj hj' (t₀ := 0) (by simp; positivity)
  have hh : DifferentiableAt ℂ (fun a : ℂ => (f a)⁻¹) (thresholdA p:ℂ) :=
    ho.differentiableAt.comp (f := fun a : ℂ => (a,0)) _ (by fun_prop)
  have hf : DifferentiableAt ℂ f (thresholdA p:ℂ) := by
    change DifferentiableAt ℂ f⁻¹ (thresholdA p:ℂ) at hh
    simpa using hh.inv (by rw [Pi.inv_apply,he]; exact inv_ne_zero hn)
  have hf2 (a : ℂ) : f a ^ 2 = a^2 - (openFreq p j 0)^2 := by
    change (rt _ * rt _)^2 = _
    rw [mul_pow,rt_sq,rt_sq]
    ring
  have hd := (hf.hasDerivAt.pow 2).unique (show HasDerivAt (fun a => f a ^ 2)
      (2*(thresholdA p:ℂ)) (thresholdA p:ℂ) by
    simp_rw [hf2]
    simpa using (((hasDerivAt_id' (thresholdA p:ℂ)).pow 2).sub_const (openFreq p j 0 ^ 2)))
  simp [he] at hd
  change HasDerivAt f⁻¹ _ _
  convert hf.hasDerivAt.inv (he.trans_ne hn) using 1
  rw [he]
  field_simp
  linear_combination hd/2

lemma D_deriv (p : ℕ) : HasDerivAt (fun a : ℂ => Dreg p (a,0)) (-(S3 p:ℂ)) (thresholdA p) := by
  have h := HasDerivAt.fun_sum (u := Finset.Ico 1 p) (A := fun j (a : ℂ) => openDen p j (a,0))
    (A' := fun j => -(thresholdA p:ℂ)*((d_j p j:ℂ)^3)⁻¹)
    (fun j hj => open_deriv (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
  simpa [Model.Dreg,closedDenPair,S3,Finset.mul_sum] using h.const_add (1/2)

lemma open_im {p L : ℕ} (hL : Odd L) :
    (∑ j ∈ Finset.Ico 1 p, openNum p L j (thresholdA p,0)).re = 0 := by
  let f := fun j => openNum p L j (thresholdA p,0)
  have hh : (∑ j ∈ Finset.Ico 1 p, f j) = ∑ j ∈ Finset.Ico 1 p, -conj (f j) := by
    refine Finset.sum_nbij (fun j : ℕ => p-j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨p-j,by simp only [Finset.mem_coe,Finset.mem_Ico]; omega,by dsimp only; omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hd : d_j p (p-j) = d_j p j := by
        unfold d_j
        rw [show p-(p-j) = j by omega,mul_comm ((p-j:ℕ):ℝ)]
      have hr : -conj (openRho p (p-j) (thresholdA p,0)) = openRho p j (thresholdA p,0) := by
        unfold openRho
        rw [openSqrt_at_zero hj.1 hj.2,openSqrt_at_zero (by omega : 1 ≤ p-j) (by omega),hd]
        simp [openFreq,map_ofNat,Nat.cast_sub hj.2.le]
        ring
      unfold f openNum openDen
      rw [openSqrt_at_zero hj.1 hj.2,openSqrt_at_zero (by omega : 1 ≤ p-j) (by omega),hd,
        ← hr,hL.neg_pow]
      simp
  rw [Finset.sum_neg_distrib,← map_sum] at hh
  have hu := congrArg Complex.re hh
  simp only [neg_re,conj_re] at hu
  change (∑ j ∈ Finset.Ico 1 p, f j).re = 0
  linarith

lemma closed_im (p L : ℕ) :
    (∑' k : ℕ, closedNumPair p L k (thresholdA p,0)).re = 0 := by
  let f := fun k => closedNumPair p L k (thresholdA p,0)
  have hc : conj (∑' k, f k) = -(∑' k, f k) := by
    rw [← tsum_neg,← show Complex.conjCLE (∑' k, f k) = conj (∑' k, f k) from rfl,Complex.conjCLE.map_tsum]
    apply tsum_congr
    intro k
    have hu : thresholdA p ≤ closedCenter p k := by
      unfold thresholdA closedCenter
      gcongr; omega
    have hv : 0 ≤ thresholdA p := by unfold thresholdA; positivity
    have he : closedS (closedCenter p k) (thresholdA p) =
        ↑(√(closedCenter p k-thresholdA p)*√(closedCenter p k+thresholdA p)) := by
      rw [ofReal_mul,← rt_real (by linarith),← rt_real (by linarith),ofReal_sub,ofReal_add]
      rfl
    change conj (f k) = -f k
    simp [f,closedNumPair,closedRho,he]
  have hh := congrArg Complex.re hc
  simp only [neg_re,conj_re] at hh
  change (∑' k, f k).re = 0
  linarith

def oddData {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (ho : Odd L) :
    (mkChannels p L hp hL).OddData where
  oddL := ho
  S3 := S3 p
  dDreg := D_deriv p
  nreg_im := by
    change (Model.Nreg p L (thresholdA p,0)).re = 0
    rw [Model.Nreg,add_re,open_im ho,closed_im,zero_add]
