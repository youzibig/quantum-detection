module
public import QuantumDetectionLean.Glue.PoleMass

@[expose] public section
noncomputable section
open Filter Asymptotics
open scoped Topology Real
namespace QD
open Model Glue

def probabilityAt (a : ℝ) (L N : ℕ) := ∑ n ∈ Finset.range N, ‖phi a L (n+1)‖^2
def probability (a : ℝ) (L : ℕ) := ∑' n : ℕ, ‖phi a L (n+1)‖^2

namespace Glue
lemma tendsto_prob (a : ℝ) (L : ℕ) :
    Tendsto (probabilityAt a L) atTop (𝓝 (probability a L)) :=
  ((summable_nat_add_iff 1).mpr (summable_phi_sq a L)).hasSum.tendsto_sum_nat

lemma cusp (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N : ℕ,
    |probabilityAt (thresholdA p-s^2) L N - probabilityAt (thresholdA p) L N -
      odd L*(2/rate p)*s*rise (rate p*(N*s^3))| ≤ C*s^2*|Real.log s| ∧
    |probabilityAt (thresholdA p+s^2) L N - probabilityAt (thresholdA p) L N| ≤ C*s^2*|Real.log s| := by
  let Z := pole p L hp hL
  obtain ⟨A,hA,h⟩ := reg_mass hp hL
  obtain ⟨B,hB,hb⟩ := mixed_mass hp hL
  obtain ⟨D,hD,hd⟩ := pole_mass Z
  refine ⟨A+B+D,by positivity,?_⟩
  filter_upwards [h,hb,hd,tiny] with s h hb hd hs N
  have hc : ‖Z.r 0‖^2/(2*(mkChannels p L hp hL).lam) = odd L*(2/rate p) := by
    rw [Z.rzero,show (mkChannels p L hp hL).lam = rate p from rfl]
    by_cases ho : Even L <;> simp [Channels.o,odd,mkChannels,ho]
    ring
  have hl : mass (leftSeq p L s) N = probabilityAt (thresholdA p-s^2) L N := by
    simp [mass,probabilityAt,leftSeq,amp_norm,sub_eq_add_neg]
  have hr : mass (rightSeq p L s) N = probabilityAt (thresholdA p+s^2) L N := by
    simp [mass,probabilityAt,rightSeq,amp_norm]
  have h0 : mass (base p L) N = probabilityAt (thresholdA p) L N := by
    simp [mass,probabilityAt,base,amp_norm]
  have ht := hd N
  rw [hc,show (mkChannels p L hp hL).lam = rate p from rfl] at ht
  have hm := hb N
  rw [hl] at hm
  have hu := h true N
  have hv := h false N
  simp only [regularSeq,ite_true,Bool.false_eq_true,ite_false,h0,hr] at hu hv
  constructor
  · have hh := ht.trans (le_mul_of_one_le_right (by positivity) hs.2.2)
    unfold Z at hh
    obtain ⟨ha,ha'⟩ := abs_le.mp hu
    obtain ⟨hb1,hb2⟩ := abs_le.mp hm
    obtain ⟨hd1,hd2⟩ := abs_le.mp hh
    apply abs_le.mpr; constructor <;> linarith
  · exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (abs_nonneg _))

lemma limit_rise {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => rise (a*(n*s^3))) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 2*(a*(n*s^3))) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).const_mul_atTop ha).const_mul_atTop (by norm_num)
  unfold rise
  simpa [Function.comp_def] using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp ht).const_sub 1
