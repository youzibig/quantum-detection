module
public import QuantumDetectionLean.StationaryPhase.Channel
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

def indices (a : ℝ) : Finset ℕ := Finset.Ico 1 ⌈a/π⌉₊
def bq (q : ℕ) := π*q

lemma mem_indices {q : ℕ} {a : ℝ} : q ∈ indices a ↔ 1 ≤ q ∧ (q:ℝ) < a/π := by
  rw [indices, Finset.mem_Ico, ← Nat.add_one_le_iff, Nat.add_one_le_ceil_iff]

def oscillation (a : ℝ) (W : ℝ → ℝ) (q : ℕ) (L : ℝ) :=
  W (bq q) * cos (2*L*arcsin (bq q/a) + π/4) / √(π * bq q * d a (bq q) * L)

variable {a : ℝ} {W : ℝ → ℝ} {q : ℕ}

lemma index_bounds (hq : q ∈ indices a) : 0 < bq q ∧ bq q < a := by
  obtain ⟨hl,hu⟩ := mem_indices.mp hq
  unfold bq
  rw [mul_comm]
  exact ⟨mul_pos (by exact_mod_cast (show 0 < q by omega)) pi_pos, (lt_div_iff₀ pi_pos).mp hu⟩

lemma Weight.center (hw : Weight a W) (q : ℕ) : W (-bq q) = W (bq q) := by
  have he := hw.period.int_mul (q:ℤ) (-bq q)
  rw [show -bq q + ↑(q:ℤ)*(2*π) = bq q by unfold bq; push_cast; ring] at he
  exact he.symm

lemma prefactor {b L : ℝ} (hb : 0 < b) (ha : b < a) (hL : 0 < L) :
    √(2*π/(L*curvature a b)) / d a b ^ 2 / π = 1 / √(π*b*d a b*L) := by
  have hp := d_pos (a := a) (x := b) (by rwa [abs_of_pos hb])
  unfold curvature
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

lemma main_eq (hw : Weight a W) (hq : q ∈ indices a) {L : ℝ} (hL : 0 < L) :
    mainTerm (curvature a (bq q)) (F a (bq q) W 0) (psi a (bq q) 0) L / π =
    oscillation a W q L := by
  obtain ⟨hb,ha⟩ := index_bounds hq
  rw [mainTerm,F_zero,hw.center,psi_zero,oscillation,show L*(2*arcsin (bq q/a)) =
    2*L*arcsin (bq q/a) by ring]
  linear_combination W (bq q) * cos (2*L*arcsin (bq q/a) + π/4) * prefactor hb ha hL

theorem single_channel (hw : Weight a W) (hq : q ∈ indices a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
    |Cq a (bq q) W L - oscillation a W q L| ≤ C/L := by
  obtain ⟨hb,ha⟩ := index_bounds hq
  obtain ⟨C,hC,h⟩ := channel_stationary hb ha hw.regular
  refine ⟨C/π, by positivity, ?_⟩
  intro L hL
  rw [Cq, ← main_eq hw hq hL, ← sub_div, abs_div, abs_of_pos pi_pos, div_right_comm C]
  exact div_le_div_of_nonneg_right (h L hL) pi_pos.le

theorem folded_channel (hw : Weight a W) (hq : q ∈ indices a) (hz : W (bq q) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → |Cq a (bq q) W L| ≤ C/L := by
  simpa [oscillation,hz] using single_channel hw hq

/-- Equation (24) for the entire off-diagonal sum in (23). -/
theorem sum_channels (hw : Weight a W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      |(∑ q ∈ indices a, Cq a (bq q) W L) - ∑ q ∈ indices a, oscillation a W q L| ≤ C/L := by
  have he (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (q ∈ indices a → ∀ L : ℝ, 0 < L →
      |Cq a (bq q) W L - oscillation a W q L| ≤ C/L) := by
    by_cases h : q ∈ indices a
    · obtain ⟨C,hC,h'⟩ := single_channel hw h
      exact ⟨C,hC,fun _ => h'⟩
    exact ⟨0,le_rfl,fun hm => False.elim (h hm)⟩
  choose C hC hh using he
  refine ⟨∑ q ∈ indices a, C q, Finset.sum_nonneg fun q _ => hC q, ?_⟩
  intro L hL
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => hh q hq L hL)

/-- The diagonal contribution is independent of L. -/
def openPart (a : ℝ) (W : ℝ → ℝ) (Pinf L : ℝ) :=
  Pinf + ∑ q ∈ indices a, Cq a (bq q) W L

theorem equation24_open (hw : Weight a W) (Pinf : ℝ) :
    (fun L : ℝ => openPart a W Pinf L - (Pinf + ∑ q ∈ indices a, oscillation a W q L))
      =O[atTop] (fun L => L⁻¹) := by
  obtain ⟨C,hC,h⟩ := sum_channels hw
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simpa [openPart, Real.norm_eq_abs, div_eq_mul_inv, abs_of_pos hL] using h L hL

/-- Transfer to P_L with the closed-channel error from page 10 kept separate. -/
theorem equation24_of_closed (hw : Weight a W) (Pinf : ℝ) (P : ℕ → ℝ)
    (closed : (fun L : ℕ => P L - openPart a W Pinf L) =O[atTop] (fun L => ((L:ℝ)^2)⁻¹)) :
    (fun L : ℕ => P L - (Pinf + ∑ q ∈ indices a, oscillation a W q L))
      =O[atTop] (fun L => (L:ℝ)⁻¹) := by
  have hm : (fun L : ℕ => ((L:ℝ)^2)⁻¹) =O[atTop] (fun L => (L:ℝ)⁻¹) := by
    apply Eventually.isBigO
    filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
    have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    simp only [Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg (L:ℝ))]
    simpa using one_div_le_one_div_of_le (zero_lt_one.trans_le hl) (show (L:ℝ) ≤ (L:ℝ)^2 by nlinarith)
  have he := (equation24_open hw Pinf).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Pi.add_def] using (closed.trans hm).add he

#print axioms single_channel
#print axioms folded_channel
#print axioms sum_channels
#print axioms equation24_open
#print axioms equation24_of_closed

