module
public import QuantumDetectionLean.Glue.WeightTail
public import QuantumDetectionLean.StationaryPhase.Proposition8
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace WeightProof
open LargeL


open scoped Classical ContDiff

def folded (a x : ℝ) := ∃ k : ℤ, |xCoord x k| = a

end WeightProof

/-- Continuous representative of the inverse squared modulus. At a folded
edge the model stores a placeholder for a singular summand. -/
def W (a x : ℝ) : ℝ := by
  classical
  exact if WeightProof.folded a x then 0 else LargeL.weightW (D_a a) x

namespace WeightProof
open LargeL
open scoped Classical ContDiff

lemma periodic {a : ℝ} (ha : 0 < a) : Function.Periodic (W a) (2*π) := by
  intro x
  have he : folded a (x+2*π) ↔ folded a x := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k+1,by rw [show xCoord x (k+1) = xCoord (x+2*π) k by unfold xCoord; push_cast; ring,hk]⟩
    rintro ⟨k,hk⟩
    exact ⟨k-1,by rw [show xCoord (x+2*π) (k-1) = xCoord x k by unfold xCoord; push_cast; ring,hk]⟩
  simp only [W,he,weightW,den_periodic ha x]

lemma interval {a x : ℝ} {N : ℕ} (hN : ∀ n ≥ N, a+|x| < center n)
    {k : ℤ} (hk : |xCoord x k| = a) : k ∈ Finset.Icc (-(N:ℤ)) N := by
  have hm : |2*π*(k:ℝ)| ≤ a+|x| := by
    simpa [hk,xCoord] using (abs_sub (xCoord x k) x).trans (by rw [hk] : _ ≤ a+|x|)
  rw [abs_mul,abs_of_pos two_pi_pos] at hm
  have hh := hN N le_rfl
  unfold center at hh
  have h : |(k:ℝ)| < ((N+1:ℕ):ℝ) := lt_of_mul_lt_mul_left (hm.trans_lt hh) two_pi_pos.le
  have hh' : |k| < ((N+1:ℕ):ℤ) := by exact_mod_cast h
  rw [Finset.mem_Icc,← abs_le]
  omega

lemma isolated (a x : ℝ) : ∀ᶠ y in 𝓝 x, folded a y → y = x := by
  have hc : Tendsto center atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pi_pos).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (eventually_gt_atTop (a+(|x|+1))))
  have he (b : ℝ) : ∀ᶠ y in 𝓝 x, y = b → y = x := by
    by_cases h : x = b
    · subst b; exact Eventually.of_forall fun _ h => h
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact fun h => (hy h).elim
  have hh : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.Icc (-(N:ℤ)) N, |xCoord y k| = a → y = x := by
    apply (eventually_all_finset _).mpr
    intro k _
    filter_upwards [he (a-2*π*k),he (-a-2*π*k)] with y h1 h2 h
    unfold xCoord at h
    rcases le_total 0 (y+2*π*k) with hp|hp
    · rw [abs_of_nonneg hp] at h; apply h1; linarith
    rw [abs_of_nonpos hp] at h; apply h2; linarith
  filter_upwards [hh,continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |x|))]
    with y h hy hf
  obtain ⟨k,hk⟩ := hf
  exact h k (interval (N := N) (fun n hn => by linarith [hN n hn]) hk) hk

lemma split_sum (a x : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N:ℤ)) N, chanDen a (xCoord x k)) =
    chanDen a x + ∑ n ∈ Finset.range N, term a n x := by
  induction N with
  | zero => simp [xCoord]
  | succ N ih =>
    have he : Finset.Icc (-((N+1:ℕ):ℤ)) (N+1:ℕ) =
        insert (-((N+1:ℕ):ℤ)) (insert ((N+1:ℕ):ℤ) (Finset.Icc (-(N:ℤ)) N)) := by
      ext k; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
    rw [he,Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),ih,Finset.sum_range_succ]
    unfold term center xCoord; push_cast
    rw [mul_neg,← sub_eq_add_neg]
    ring

lemma decompose {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ (s : Finset ℤ) (g : ℝ → ℂ), AnalyticAt ℝ g x ∧
      (∀ y, D_a a y = g y + ∑ k ∈ s, chanDen a (xCoord y k)) ∧
      (∀ k, |xCoord x k| = a → k ∈ s) := by
  obtain ⟨N,hN,ht⟩ := tail ha x
  refine ⟨Finset.Icc (-(N:ℤ)) N,fun y => 1/2+∑' n : ℕ, term a (n+N) y,
    analyticAt_const.add ht,fun y => ?_,fun _ h => interval hN h⟩
  have hs : Summable (fun n => term a n y) := by
    exact (pair_sum ha 0 y).congr (fun n => by simp [paired,term,center,chanNum])
  rw [split_sum]
  change 1/2 + chanDen a y + (∑' n, term a n y) = _
  dsimp only
  rw [← hs.sum_add_tsum_nat_add N]
  ring

lemma nonzero {a : ℝ} (ha : 0 < a) (x : ℝ) : D_a a x ≠ 0 := by
  obtain ⟨k,w,hw,rfl⟩ := exists_fold_mem_Icc x
  rw [mul_comm (2*π), (den_periodic ha).int_mul k]
  exact norm_pos_iff.mp (by linarith [half_den ha hw])
