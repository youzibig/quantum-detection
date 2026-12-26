module
public import QuantumDetectionLean.Glue.Odd

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD
open Model Glue

/-- First detection moment up to and including time N. -/
def momentAt (a : ℝ) (L N : ℕ) :=
  ∑ n ∈ Finset.range N, ((n:ℝ)+1)*‖phi a L (n+1)‖^2

def moment (a : ℝ) (L : ℕ) :=
  ∑' n : ℕ, ((n:ℝ)+1)*‖phi a L (n+1)‖^2

def rate (p : ℕ) := R_val p / (√(2*thresholdA p))⁻¹
def b₀ (p L : ℕ) := (L:ℝ) * √(2/thresholdA p)
def μ (p L : ℕ) := b₀ p L + (Nreg p L (thresholdA p,0)).im / (2*(√(2*thresholdA p))⁻¹)

/-- The exact pole contribution. Only positive p and L occur in the theorems. -/
def poleMoment (p L : ℕ) (s : ℝ) :=
  if h : 1 ≤ p ∧ 1 ≤ L then (pole p L h.1 h.2).poleEnergy s else 0

namespace Glue
lemma amp_part (p L N : ℕ) (e : ℝ) :
    part (fun n => amp p L e (n+1)) N = momentAt (thresholdA p+e) L N := by
  simp [part,weight,momentAt,amp_norm]

lemma amp_energy (p L : ℕ) (e : ℝ) :
    energy (fun n => amp p L e (n+1)) = moment (thresholdA p+e) L := by
  simp [energy,moment,amp_norm]

lemma delta_eq {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (s : ℝ) :
    (pole p L hp hL).delta (physical hp hL) s =
      moment (thresholdA p-s^2) L - moment (thresholdA p) L := by
  change energy (fun n => amp p L (-(s^2)) (n+1)) - energy (fun n => amp p L 0 (n+1)) = _
  rw [amp_energy,amp_energy,add_zero,sub_eq_add_neg (thresholdA p)]

lemma finite_left {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Summable (fun n : ℕ =>
      ((n:ℝ)+1)*‖phi (thresholdA p-s^2) L (n+1)‖^2) := by
  let Z := pole p L hp hL
  let X := physical hp hL
  filter_upwards [Z.height,X.regularFinite,Z.mirror X] with s h ht hm
  have hb := geometric_energy h.2.1 s (Z.r s)
  have hr := hm.map Complex.reCLM Complex.reCLM.continuous
  have hu := (hb.add ht.hasSum).add (hr.mul_left 2)
  refine hu.summable.congr fun n => ?_
  let a := X.coeff s n
  let b := Z.Bn s (n+1)
  change ((n:ℝ)+1)*‖b‖^2 + ((n:ℝ)+1)*‖a-b‖^2 +
    2*((((n:ℂ)+1)*conj b*(a-b)).re) = _
  rw [show ‖phi (thresholdA p-s^2) L (n+1)‖ = ‖a‖ by
    rw [sub_eq_add_neg]; exact (amp_norm p L _ _).symm]
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
