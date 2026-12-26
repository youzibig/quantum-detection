module
public import QuantumDetectionLean.Glue.Residue
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

open MeasureTheory

def train (a : ℝ) (d : ℂ) (n : ℕ) := d * ↑(Real.exp (-(((n:ℝ)+1)*a)))
lemma train_norm (a : ℝ) (d : ℂ) (n : ℕ) :
    ‖train a d n‖ = ‖d‖ * Real.exp (-(((n:ℝ)+1)*a)) := by
  rw [train,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

lemma train_bound {a : ℝ} (ha : 0 < a) (d : ℂ) (N : ℕ) :
    part (train a d) N ≤ ‖d‖^2/(4*a^2) := by
  have h := geometric_energy ha 1 d
  calc
    _ = ∑ n ∈ Finset.range N, ((n:ℝ)+1)*‖I*((1:ℝ):ℂ)^2*d*(Real.exp (-a):ℂ)^(n+1)‖^2 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [exp_power]
      simp [weight,train]
    _ ≤ _ := by
      refine le_trans (h.summable.sum_le_tsum _ (fun n _ => by positivity)) ?_
      rw [h.tsum_eq,one_pow,one_pow,one_mul]
      gcongr
      exact Real.self_le_sinh_iff.mpr ha.le

def V (x : ℝ) := 1-(1+2*x)*Real.exp (-(2*x))

lemma train_mesh : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℝ), 0 < a →
    |(∑ k ∈ Finset.range N, a*((((k:ℝ)+1)*a)*Real.exp (-(2*(((k:ℝ)+1)*a))))) -
      V (N*a)/4| ≤ C*a := by
  let f := fun t => t*Real.exp (-(2*t))
  let g := fun t => Real.exp (-(2*t)) - 2*(t*Real.exp (-(2*t)))
  have hc : Continuous g := by unfold g; fun_prop
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    unfold f g
    convert (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_mul 2).neg.exp) using 1
    simp only [Pi.neg_apply]; ring
  have hi : IntegrableOn g (Ioi 0) := by
    have hu := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0)
      (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)
    have hv := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<1)
      (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)
    simpa [g,Pi.sub_def] using hu.sub (hv.const_mul 2)
  obtain ⟨C,hC,h⟩ := mesh hc hd (Ioi 0) hi
  refine ⟨C,hC,fun N a ha => ?_⟩
  have hh (t : ℝ) : HasDerivAt (fun x => V x/4) (f t) t := by
    have ht := (hasDerivAt_id' t).const_mul 2
    unfold V f
    convert (((ht.const_add 1).mul ht.neg.exp).const_sub 1).div_const 4 using 1
    simp only [Pi.neg_apply]; ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := N*a)
    (fun t _ => hh t) ((show Continuous f by unfold f; fun_prop).intervalIntegrable _ _)
  rw [show V 0 = 0 by simp [V],zero_div,sub_zero] at he
  rw [← he]
  exact h N a ha fun _ hx => hx.1

def mainPole (P : Channels) (s : ℝ) := train (P.lam*s^3) (I*(s:ℂ)^3*leading P)
lemma pole_mesh (P : Channels) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (s : ℝ), 0 < s →
      |part (mainPole P s) N - ‖leading P‖^2/(4*P.lam^2)*V (P.lam*(N*s^3))| ≤ C*s^3 := by
  obtain ⟨C,hC,h⟩ := train_mesh
  have hl := P.lp
  let K := ‖leading P‖^2/P.lam^2
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K*C*P.lam,by positivity,fun N s hs => ?_⟩
  have he (n : ℕ) : weight (mainPole P s) n =
      K*((P.lam*s^3)*((((n:ℝ)+1)*(P.lam*s^3))*Real.exp (-(2*(((n:ℝ)+1)*(P.lam*s^3)))))) := by
    rw [weight,mainPole,train_norm,norm_mul,norm_mul,norm_I,one_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg hs.le,mul_pow,← Real.exp_natCast_mul]
    norm_num
    unfold K; field_simp
  simp only [part,he,← Finset.mul_sum]
  rw [show ‖leading P‖^2/(4*P.lam^2)*V (P.lam*(N*s^3)) =
    K*(V ((N:ℝ)*(P.lam*s^3))/4) by unfold K; rw [mul_left_comm P.lam]; ring,
    ← mul_sub,abs_mul,abs_of_nonneg hk,show K*C*P.lam*s^3 = K*(C*(P.lam*s^3)) by ring]
  have hu := h N (P.lam*s^3) (by positivity)
  rw [← Finset.mul_sum] at hu
  exact mul_le_mul_of_nonneg_left hu hk

lemma exp_gap {x y t : ℝ} (hx : 2*t ≤ x) (hy : 2*t ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| * Real.exp (-(2*t)) := by
  have aux {a b : ℝ} (ha : 2*t ≤ a) : Real.exp (-a) - Real.exp (-b) ≤
      |a-b| * Real.exp (-(2*t)) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
    rw [← Real.exp_add,show -a+(a-b) = -b by ring] at hh
    calc
      _ ≤ (-(a-b))*Real.exp (-a) := by linarith
      _ ≤ |a-b| * Real.exp (-a) := by gcongr; exact neg_le_abs _
      _ ≤ _ := by gcongr
  have h := aux (b := x) hy
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith,aux hx⟩

lemma exp_gap_rate {a b c d : ℝ} (_hc : 0 < c) (hd : 0 ≤ d)
    (ha : 2*c ≤ a) (hb : 2*c ≤ b) (he : |a-b| ≤ d*c) :
    |Real.exp (-a) - Real.exp (-b)| ≤ d*Real.exp (-c) := by
  refine le_trans (exp_gap ha hb) ?_
  calc
    _ ≤ d*Real.exp c * Real.exp (-(2*c)) := by
      gcongr
      exact he.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp c]) hd)
    _ = _ := by rw [mul_assoc,← Real.exp_add]; ring_nf
