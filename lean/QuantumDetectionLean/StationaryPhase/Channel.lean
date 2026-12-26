module
public import QuantumDetectionLean.StationaryPhase.Edge
public import QuantumDetectionLean.StationaryPhase.Geometry
@[expose] public section
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace QD.StationaryPhase
set_option maxHeartbeats 800000

open scoped ContDiff

variable {a b T u : ℝ} {W : ℝ → ℝ}

lemma band_bv (a u : ℝ) (hT : 0 < T) :
    BoundedVariationOn (fun t => d a (t+u)) (Icc 0 T) := by
  have left (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ -u) :
      BoundedVariationOn (fun t => d a (t+u)) (Icc 0 r) := by
    apply bv_mono hr
    intro x hx y hy hxy
    apply Real.sqrt_le_sqrt
    nlinarith [hy.2]
  have right (r : ℝ) (hr : r ≤ T) (hu : -u ≤ r) :
      BoundedVariationOn (fun t => d a (t+u)) (Icc r T) := by
    apply bv_anti hr
    intro x hx y hy hxy
    apply Real.sqrt_le_sqrt
    nlinarith [hx.1]
  rcases le_total T (-u) with h|h
  · exact left T hT.le h
  rcases le_total (-u) 0 with k|k
  · exact right 0 hT.le k
  exact bv_join k h (left _ k le_rfl) (right _ h le_rfl)

def width (a b t : ℝ) := (d a (t-b) + d a (t+b)) / (4*b)

lemma width_analytic (hb : 0 < b) (ha : b < a) : AnalyticAt ℝ (width a b) 0 := by
  have he : width a b = fun t => (d a (t+ -b) + d a (t+b)) * (4*b)⁻¹ := by
    funext t
    simp [width, div_eq_mul_inv, sub_eq_add_neg]
  rw [he]
  · have aux (u : ℝ) (hu : |u| < a) :
        ContDiffAt ℝ ω (fun t : ℝ => d a (t+u)) 0 := by
      unfold d
      apply ContDiffAt.sqrt (by fun_prop)
      simp only [zero_add]
      exact (sub_pos.mpr (by nlinarith [sq_abs u, abs_nonneg u] : u^2 < a^2)).ne'
    exact (((aux (-b) (by rwa [abs_neg,abs_of_pos hb])).add
      (aux b (by rwa [abs_of_pos hb]))).mul contDiffAt_const).analyticAt

lemma width_exp (hb : 0 < b) (ha : b < a) : Expansion (a-b) (width a b) := by
  have hT := sub_pos.mpr ha
  apply expansion_regular hT (width_analytic hb ha)
  · intro δ hδ _
    unfold width
    simpa only [sub_eq_add_neg, div_eq_mul_inv, Pi.mul_def] using ((bv_add (band_bv a (-b) hT) (band_bv a b hT)).mul (bv_const _)).mono
      (Icc_subset_Icc_left hδ.le)

def F (a b : ℝ) (W : ℝ → ℝ) (t : ℝ) := W (t-b) / (d a (t-b) * d a (t+b))

def Cq (a b : ℝ) (W : ℝ → ℝ) (L : ℝ) :=
  (∫ t in -(a-b)..(a-b), F a b W t * cos (L*psi a b t)) / π

lemma F_zero (a b : ℝ) (W : ℝ → ℝ) : F a b W 0 = W (-b) / d a b ^ 2 := by simp [F,sq]

lemma channel_side (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Amplitude (a-b) (curvature a b) (velocity a b) (fun t => F a b W (σ*t))
      (fun t => W (-b+σ*t) * width a b t) := by
  have hT := sub_pos.mpr ha
  have hp := d_pos (a := a) (x := b) (by rwa [abs_of_pos hb])
  refine ⟨((hw.affine (-b) σ).expansion hT).mul (width_exp hb ha), ?_, ?_⟩
  · simp [F_zero, curvature, width]
    field_simp
    ring
  intro t ht
  have hi : |t| < a-b := by rw [abs_of_pos ht.1]; exact ht.2
  obtain ⟨hm,hp'⟩ := band hb hi
  have h1 := d_pos hm
  have h2 := d_pos hp'
  have he : F a b W (σ*t) = W (-b+σ*t) / (d a (t-b) * d a (t+b)) := by
    unfold F
    rw [sub_eq_neg_add]
    rcases hσ with rfl|rfl
    · simp [sub_eq_neg_add]
    · rw [show -b + -1*t = -(t+b) by ring, show -1*t+b = -(t-b) by ring, d_neg, d_neg, mul_comm (d a (t+b))]
  rw [he, rationalize hb hi, width]
  field_simp

theorem channel_stationary (hb : 0 < b) (ha : b < a) (hw : EdgeRegular W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
    |(∫ t in -(a-b)..(a-b), F a b W t * cos (L*psi a b t)) -
      mainTerm (curvature a b) (F a b W 0) (psi a b 0) L| ≤ C/L := by
  have p := channel_phase hb ha
  have q : Phase (a-b) (fun t => psi a b (-t)) (velocity a b) (curvature a b) := by
    simp_rw [psi_even]
    exact p
  have h := channel_side hb ha hw 1 (Or.inl rfl)
  have k := channel_side hb ha hw (-1) (Or.inr rfl)
  simp only [one_mul] at h
  simp only [neg_one_mul] at k
  exact stationary p q h k

#print axioms channel_side
#print axioms channel_stationary

