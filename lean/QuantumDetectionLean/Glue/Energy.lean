module
public import QuantumDetectionLean.Glue.Cross
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

def part (a : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Finset.range N, weight a n
def odd (L : ℕ) : ℝ := if Even L then 0 else 1

lemma nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ weight a n := by unfold weight; positivity

lemma part_le {a : ℕ → ℂ} (ha : Summable (weight a)) (N : ℕ) : part a N ≤ energy a :=
  ha.sum_le_tsum _ (fun n _ => nonneg a n)

lemma limit_part {a : ℕ → ℂ} (ha : Summable (weight a)) : Tendsto (part a) atTop (𝓝 (energy a)) :=
  ha.hasSum.tendsto_sum_nat

lemma limit_G {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => Bessel.G ((n:ℝ)*s^2)) atTop (𝓝 (1/2)) :=
  Bessel.G_infty.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))


lemma pulse_bound (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
      (∀ N : ℕ, |part (pulse L s) N - odd L * Bessel.G ((N:ℝ)*s^2)| ≤ C*s^2) ∧
      Summable (weight (pulse L s)) ∧ energy (pulse L s) ≤ 1+C*s^2 := by
  obtain ⟨C,hC,h⟩ := Bessel.quadrature
  refine ⟨C,hC,fun s hs => ?_⟩
  have he (N : ℕ) : |part (pulse L s) N - odd L * Bessel.G ((N:ℝ)*s^2)| ≤ C*s^2 := by
    by_cases hL : Even L
    · simp [part,weight,pulse,odd,hL]; positivity
    simpa [part,weight,pulse,odd,hL,wave_norm,mul_pow, mul_assoc] using h N (s^2) (sq_pos_of_pos hs)
  have ht := (limit_G hs).const_mul (odd L)
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  have hsum : Summable (weight (pulse L s)) := by
    refine summable_of_sum_range_le (c := M+C*s^2) (nonneg _) (fun N => ?_)
    change part _ N ≤ _
    have hu : odd L * Bessel.G ((N:ℝ)*s^2) ≤ M := hM (mem_range_self N)
    linarith [(abs_le.mp (he N)).2]
  refine ⟨he,hsum,?_⟩
  have ha := le_of_tendsto ((limit_part hsum).sub ht).abs (Eventually.of_forall he)
  have hb : odd L ≤ 1 := by unfold odd; split <;> norm_num
  linarith [(abs_le.mp ha).2]

lemma cross_sq (a b : ℂ) : |‖a+b‖^2 - ‖a‖^2 - ‖b‖^2| ≤ 2*‖a‖*‖b‖ := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hl := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a (-b)) 2
  rw [norm_neg,sub_neg_eq_add,sq_abs] at hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma young {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    2*a*b ≤ s*a^2 + (1/s)*b^2 := by
  apply le_of_mul_le_mul_left _ hs
  field_simp
  nlinarith [sq_nonneg (s*a-b)]

lemma deviation {s : ℝ} (hs : 0 < s) (a b c : ℂ) :
    |‖a‖^2-‖b‖^2-‖c‖^2| ≤
      2*‖b‖*‖c‖ + s*(‖b‖^2+‖c‖^2) + (1+2/s)*‖a-b-c‖^2 := by
  let d := a-b-c
  have he : b+c+d = a := by unfold d; abel
  have h := cross_sq (b+c) d
  rw [he] at h
  have hu : 2*‖b+c‖*‖d‖ ≤ s*(‖b‖^2+‖c‖^2)+2/s*‖d‖^2 := by
    have hh := mul_le_mul_of_nonneg_right (norm_add_le b c) (norm_nonneg d)
    rw [show 2/s = 1/s+1/s by ring]
    linarith [young hs ‖b‖ ‖d‖,young hs ‖c‖ ‖d‖]
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp (cross_sq b c)
  change _ ≤ _ + (1+2/s)*‖d‖^2
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg ‖d‖]

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
include hp hL in
theorem finite_base : Summable (weight (base p L)) := by
  refine (critical_finite hp hL).congr fun n => ?_
  simp [weight,base,amp_norm]

lemma part_error {s : ℝ} (hs : 0 < s) (a : ℕ → ℂ) (N : ℕ) :
    |part a N - part (base p L) N - part (pulse L s) N| ≤
      2*(∑ n ∈ Finset.range N, ((n:ℝ)+1)*‖base p L n‖*‖pulse L s n‖) +
      s*(part (base p L) N + part (pulse L s) N) + (1+2/s)*part (err p L s a) N := by
  unfold part
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
  unfold weight err
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  refine le_trans (mul_le_mul_of_nonneg_left (deviation hs _ _ _) (by positivity)) (le_of_eq ?_)
  ring

theorem windows :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ a ∈ ({rightSeq p L s,regSeq hp hL s} : Set (ℕ → ℂ)),
      (∀ N : ℕ, |part a N - part (base p L) N - odd L * Bessel.G ((N:ℝ)*s^2)| ≤ C*s) ∧
      Summable (weight a) ∧ |energy a - energy (base p L) - odd L/2| ≤ C*s := by
  obtain ⟨A,hA,h⟩ := errors hp hL
  obtain ⟨B,hB,hb⟩ := cross_bound hp hL
  obtain ⟨D,hD,hd⟩ := pulse_bound L
  let C := 2*B + energy (base p L) + 1 + D + 3*A
  have he : 0 ≤ energy (base p L) := tsum_nonneg (nonneg _)
  refine ⟨C+D,by unfold C; positivity,?_⟩
  filter_upwards [h,small] with s h hs a ha
  have h1 : 0 < s := hs.1
  have h2 : s^2 ≤ s := by nlinarith [hs.2,Real.pi_lt_four]
  obtain ⟨her,hea⟩ := h a ha
  obtain ⟨hq,hp',he'⟩ := hd s h1
  have h0 := finite_base hp hL
  have hpart (N : ℕ) :
      |part a N - part (base p L) N - part (pulse L s) N| ≤ C*s := by
    refine le_trans (part_error h1 a N) ?_
    have hp1 : part (pulse L s) N ≤ 1+D := (part_le hp' N).trans
      (he'.trans (by nlinarith [hs.2,Real.pi_lt_four]))
    calc
      _ ≤ 2*(B*s) + s*(energy (base p L) + (1+D)) + (1+2/s)*(A*s^2) := by
        gcongr
        · exact hb s h1 N
        · exact part_le h0 N
        · exact (part_le her N).trans hea
      _ ≤ C*s := by
        rw [show (1+2/s)*(A*s^2) = A*(s^2+2*s) by field_simp]
        unfold C; nlinarith
  have hasi : Summable (weight a) := by
    refine summable_of_sum_range_le (c := energy (base p L)+energy (pulse L s)+C*s)
      (nonneg _) (fun N => ?_)
    change part a N ≤ _
    linarith [(abs_le.mp (hpart N)).2,part_le h0 N,part_le hp' N]
  have hw (N : ℕ) :
      |part a N - part (base p L) N - odd L * Bessel.G ((N:ℝ)*s^2)| ≤ (C+D)*s := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hpart N)
    obtain ⟨hl',hu'⟩ := abs_le.mp (hq N)
    apply abs_le.mpr
    constructor <;> nlinarith
  refine ⟨hw,hasi,?_⟩
  rw [div_eq_mul_one_div (odd L)]
  exact le_of_tendsto (((limit_part hasi).sub (limit_part h0)).sub
    ((limit_G h1).const_mul (odd L))).abs (Eventually.of_forall hw)

def physical : (pole p L hp hL).Data where
  coeff := fun s n => amp p L (-(s^2)) (n+1)
  critical := base p L
  finite := finite_base hp hL
  series := physical_series hp hL
  regularFinite := by
    obtain ⟨C,_,h⟩ := windows hp hL
    filter_upwards [h] with s hs using (hs (regSeq hp hL s) (by simp)).2.1
  regularEnergy := by
    obtain ⟨C,_,h⟩ := windows hp hL
    apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [h,small] with s hs h'
    have ho : (mkChannels p L hp hL).o.re = odd L := by by_cases h : Even L <;> simp [o,odd,mkChannels,h]
    rw [ho,Real.norm_eq_abs,Real.norm_of_nonneg h'.1.le]
    exact (hs (regSeq hp hL s) (by simp)).2.2
