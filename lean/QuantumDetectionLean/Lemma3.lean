module
public import QuantumDetectionLean.InnerRight

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics MeasureTheory
open scoped Topology ComplexConjugate ContDiff Real NNReal
namespace QD
set_option maxHeartbeats 1000000

open Variation

/-! ### Reusable sup + L¹-derivative bounds and seamless interval gluing -/

/-- Full-interval sup and L¹-derivative bound without requiring differentiability at gluing points. -/
structure IntBound (f : ℝ → ℂ) (a b B M : ℝ) : Prop where
  sup : ∀ t ∈ Icc a b, ‖f t‖ ≤ B
  int : IntervalIntegrable (fun t => ‖deriv f t‖) volume a b
  val : (∫ t in a..b, ‖deriv f t‖) ≤ M

/-- Same as `IntBound`, plus differentiability on the open interior `(a, b)` for algebraic closure. -/
structure BoundOn (f : ℝ → ℂ) (a b B M : ℝ) : Prop extends IntBound f a b B M where
  diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t

lemma ae_Ioo_of_uIoc {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (uIoc a b), t ∈ Ioo a b := by
  rw [uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

lemma ae_Ioo_of_uIoc_imp {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → t ∈ Ioo a b :=
  (ae_restrict_iff' measurableSet_uIoc).mp (ae_Ioo_of_uIoc hab)

lemma ae_Ioo_of_Icc {a b : ℝ} :
    ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioo

lemma BoundOn.mono_bounds {f : ℝ → ℂ} {a b B M B' M' : ℝ}
    (h : BoundOn f a b B M) (hB : B ≤ B') (hM : M ≤ M') : BoundOn f a b B' M' :=
  ⟨⟨fun t ht => (h.sup t ht).trans hB, h.int, h.val.trans hM⟩, h.diff⟩

lemma IntBound.mono_bounds {f : ℝ → ℂ} {a b B M B' M' : ℝ}
    (h : IntBound f a b B M) (hB : B ≤ B') (hM : M ≤ M') : IntBound f a b B' M' :=
  ⟨fun t ht => (h.sup t ht).trans hB, h.int, h.val.trans hM⟩

lemma BoundOn.mono_Icc {f : ℝ → ℂ} {a b c d B M : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (h : BoundOn f a b B M) :
    BoundOn f c d B M := by
  have hsub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb
  have hint : IntervalIntegrable (fun t => ‖deriv f t‖) volume c d := h.int.mono_set hsub
  have hle : (∫ t in c..d, ‖deriv f t‖) ≤ ∫ t in a..b, ‖deriv f t‖ := by
    have hnn : ∀ t, 0 ≤ ‖deriv f t‖ := fun _ => norm_nonneg _
    have h1 : 0 ≤ ∫ t in a..c, ‖deriv f t‖ :=
      intervalIntegral.integral_nonneg hac (fun t _ => hnn t)
    have h2 : 0 ≤ ∫ t in d..b, ‖deriv f t‖ :=
      intervalIntegral.integral_nonneg hdb (fun t _ => hnn t)
    have hi_ac : IntervalIntegrable (fun t => ‖deriv f t‖) volume a c :=
      h.int.mono_set (by
        rw [uIcc_of_le hac, uIcc_of_le (hac.trans (hcd.trans hdb))]
        exact Icc_subset_Icc_right (hcd.trans hdb))
    have hi_db : IntervalIntegrable (fun t => ‖deriv f t‖) volume d b :=
      h.int.mono_set (by
        rw [uIcc_of_le hdb, uIcc_of_le (hac.trans (hcd.trans hdb))]
        exact Icc_subset_Icc_left (hac.trans hcd))
    have hsum1 := intervalIntegral.integral_add_adjacent_intervals hi_ac hint
    have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hi_ac.trans hint) hi_db
    linarith
  refine ⟨⟨fun t ht => h.sup t ⟨hac.trans ht.1, ht.2.trans hdb⟩, hint, hle.trans h.val⟩,
    fun t ht => h.diff t ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩⟩

lemma BoundOn.congr_Icc {f g : ℝ → ℂ} {a b B M : ℝ} (hab : a ≤ b)
    (h : BoundOn g a b B M) (heq : ∀ t ∈ Icc a b, f t = g t) : BoundOn f a b B M := by
  have hev : ∀ t ∈ Ioo a b, f =ᶠ[𝓝 t] g := fun t ht =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo a b, isOpen_Ioo.mem_nhds ht, fun x hx => heq x (Ioo_subset_Icc_self hx)⟩
  have hderiv : ∀ t ∈ Ioo a b, deriv f t = deriv g t := fun t ht => (hev t ht).deriv_eq
  have hae : (fun t => ‖deriv f t‖) =ᵐ[volume.restrict (uIoc a b)] (fun t => ‖deriv g t‖) := by
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht
    rw [hderiv t ht]
  refine ⟨⟨fun t ht => by rw [heq t ht]; exact h.sup t ht, ?_, ?_⟩, ?_⟩
  · exact h.int.congr_ae hae.symm
  · calc (∫ t in a..b, ‖deriv f t‖) = ∫ t in a..b, ‖deriv g t‖ :=
          intervalIntegral.integral_congr_ae (by
            filter_upwards [ae_Ioo_of_uIoc_imp hab] with t ht hmem
            rw [hderiv t (ht hmem)])
      _ ≤ M := h.val
  · intro t ht
    exact (h.diff t ht).congr_of_eventuallyEq (hev t ht)

lemma BoundOn.add {f g : ℝ → ℂ} {a b B₁ M₁ B₂ M₂ : ℝ} (hab : a ≤ b)
    (hf : BoundOn f a b B₁ M₁) (hg : BoundOn g a b B₂ M₂) :
    BoundOn (fun t => f t + g t) a b (B₁ + B₂) (M₁ + M₂) := by
  have hle : ∀ t ∈ Ioo a b, ‖deriv (fun x => f x + g x) t‖ ≤ ‖deriv f t‖ + ‖deriv g t‖ := by
    intro t ht
    change ‖deriv (f + g) t‖ ≤ _
    rw [deriv_add (hf.diff t ht) (hg.diff t ht)]
    exact norm_add_le _ _
  have hint : IntervalIntegrable (fun t => ‖deriv (fun x => f x + g x) t‖) volume a b := by
    refine (hf.int.add hg.int).mono_fun' (measurable_deriv _).norm.aestronglyMeasurable ?_
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hle t ht
  refine ⟨⟨fun t ht => (norm_add_le _ _).trans (add_le_add (hf.sup t ht) (hg.sup t ht)),
    hint, ?_⟩, fun t ht => (hf.diff t ht).add (hg.diff t ht)⟩
  have hmono : (∫ t in a..b, ‖deriv (fun x => f x + g x) t‖) ≤
      ∫ t in a..b, (‖deriv f t‖ + ‖deriv g t‖) := by
    refine intervalIntegral.integral_mono_ae_restrict hab hint (hf.int.add hg.int) ?_
    filter_upwards [ae_Ioo_of_Icc] with t ht using hle t ht
  calc (∫ t in a..b, ‖deriv (fun x => f x + g x) t‖)
      ≤ ∫ t in a..b, (‖deriv f t‖ + ‖deriv g t‖) := hmono
    _ = (∫ t in a..b, ‖deriv f t‖) + ∫ t in a..b, ‖deriv g t‖ :=
        intervalIntegral.integral_add hf.int hg.int
    _ ≤ M₁ + M₂ := add_le_add hf.val hg.val

lemma BoundOn.neg {f : ℝ → ℂ} {a b B M : ℝ} (hab : a ≤ b) (hf : BoundOn f a b B M) :
    BoundOn (fun t => -f t) a b B M := by
  have hderiv : ∀ t ∈ Ioo a b, ‖deriv (fun x => -f x) t‖ = ‖deriv f t‖ := by
    intro t ht
    rw [deriv.fun_neg, norm_neg]
  have hae : (fun t => ‖deriv (fun x => -f x) t‖) =ᵐ[volume.restrict (uIoc a b)]
      (fun t => ‖deriv f t‖) := by
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht using hderiv t ht
  refine ⟨⟨fun t ht => by simpa using hf.sup t ht, hf.int.congr_ae hae.symm, ?_⟩,
    fun t ht => (hf.diff t ht).neg⟩
  calc (∫ t in a..b, ‖deriv (fun x => -f x) t‖) = ∫ t in a..b, ‖deriv f t‖ :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_Ioo_of_uIoc_imp hab] with t ht hmem using hderiv t (ht hmem))
    _ ≤ M := hf.val

lemma BoundOn.sub {f g : ℝ → ℂ} {a b B₁ M₁ B₂ M₂ : ℝ} (hab : a ≤ b)
    (hf : BoundOn f a b B₁ M₁) (hg : BoundOn g a b B₂ M₂) :
    BoundOn (fun t => f t - g t) a b (B₁ + B₂) (M₁ + M₂) := by
  simpa only [sub_eq_add_neg] using hf.add hab (hg.neg hab)

lemma BoundOn.const_mul {f : ℝ → ℂ} {a b B M : ℝ} (hab : a ≤ b) (c : ℂ)
    (hf : BoundOn f a b B M) :
    BoundOn (fun t => c * f t) a b (‖c‖ * B) (‖c‖ * M) := by
  have hderiv : ∀ t ∈ Ioo a b, ‖deriv (fun x => c * f x) t‖ = ‖c‖ * ‖deriv f t‖ := by
    intro t ht
    rw [((hf.diff t ht).hasDerivAt.const_mul c).deriv, norm_mul]
  have hae : (fun t => ‖deriv (fun x => c * f x) t‖) =ᵐ[volume.restrict (uIoc a b)]
      (fun t => ‖c‖ * ‖deriv f t‖) := by
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht using hderiv t ht
  refine ⟨⟨fun t ht => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.sup t ht) (norm_nonneg _),
    (hf.int.const_mul ‖c‖).congr_ae hae.symm, ?_⟩, fun t ht => (hf.diff t ht).const_mul c⟩
  calc (∫ t in a..b, ‖deriv (fun x => c * f x) t‖)
      = ∫ t in a..b, ‖c‖ * ‖deriv f t‖ :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_Ioo_of_uIoc_imp hab] with t ht hmem using hderiv t (ht hmem))
    _ = ‖c‖ * ∫ t in a..b, ‖deriv f t‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left hf.val (norm_nonneg _)

lemma BoundOn.of_C1 {f : ℝ → ℂ} {a b B D : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hsup : ∀ t ∈ Icc a b, ‖f t‖ ≤ B)
    (hder : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ D) :
    BoundOn f a b B (D * (b - a)) := by
  have hint : IntervalIntegrable (fun t => ‖deriv f t‖) volume a b := by
    refine (intervalIntegrable_const (c := D)).mono_fun'
      (measurable_deriv f).norm.aestronglyMeasurable ?_
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hder t ht
  refine ⟨⟨hsup, hint, ?_⟩, hdiff⟩
  have hmono : (∫ t in a..b, ‖deriv f t‖) ≤ ∫ _t in a..b, D := by
    refine intervalIntegral.integral_mono_ae_restrict hab hint intervalIntegrable_const ?_
    filter_upwards [ae_Ioo_of_Icc] with t ht using hder t ht
  simpa [mul_comm] using hmono

lemma BoundOn.comp_affine_pos {g : ℝ → ℂ} {a b α β B M : ℝ} (hab : a ≤ b) (hα : 0 < α)
    (hg : BoundOn g (α * a + β) (α * b + β) B M) :
    BoundOn (fun t => g (α * t + β)) a b B M := by
  have hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun x => g (α * x + β)) t := by
    intro t ht
    have hpt : α * t + β ∈ Ioo (α * a + β) (α * b + β) :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hd : HasDerivAt (fun x : ℝ => α * x + β) α t := by
      simpa using ((hasDerivAt_id' t).const_mul α).add_const β
    exact ((hg.diff _ hpt).hasDerivAt.scomp_of_eq t hd rfl).differentiableAt
  have hderiv : ∀ t ∈ Ioo a b,
      ‖deriv (fun x => g (α * x + β)) t‖ = α * ‖deriv g (α * t + β)‖ := by
    intro t ht
    have hpt : α * t + β ∈ Ioo (α * a + β) (α * b + β) :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hd : HasDerivAt (fun x : ℝ => α * x + β) α t := by
      simpa using ((hasDerivAt_id' t).const_mul α).add_const β
    change ‖deriv (g ∘ fun x => α * x + β) t‖ = _
    rw [((hg.diff _ hpt).hasDerivAt.scomp_of_eq t hd rfl).deriv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hα]
  have hint_comp : IntervalIntegrable (fun t => α * ‖deriv g (α * t + β)‖) volume a b := by
    have h1 : IntervalIntegrable (fun t => ‖deriv g (t + β)‖) volume (α * a) (α * b) := by
      simpa only [add_sub_cancel_right] using IntervalIntegrable.comp_add_right hg.int β
    have h2 : IntervalIntegrable (fun t => ‖deriv g (α * t + β)‖) volume a b := by
      simpa only [mul_div_cancel_left₀ _ hα.ne'] using IntervalIntegrable.comp_mul_left h1 (c := α)
    exact h2.const_mul α
  have hae : (fun t => ‖deriv (fun x => g (α * x + β)) t‖) =ᵐ[volume.restrict (uIoc a b)]
      (fun t => α * ‖deriv g (α * t + β)‖) := by
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht using hderiv t ht
  refine ⟨⟨fun t ht => hg.sup _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
    hint_comp.congr_ae hae.symm, ?_⟩, hdiff⟩
  calc (∫ t in a..b, ‖deriv (fun x => g (α * x + β)) t‖)
      = ∫ t in a..b, α * ‖deriv g (α * t + β)‖ :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_Ioo_of_uIoc_imp hab] with t ht hmem using hderiv t (ht hmem))
    _ = α * ∫ t in a..b, ‖deriv g (α * t + β)‖ := intervalIntegral.integral_const_mul _ _
    _ = α * (α⁻¹ * ∫ u in (α * a + β)..(α * b + β), ‖deriv g u‖) := by
        rw [intervalIntegral.integral_comp_mul_add (f := fun u => ‖deriv g u‖) hα.ne' β]
        simp [smul_eq_mul]
    _ = ∫ u in (α * a + β)..(α * b + β), ‖deriv g u‖ := by field_simp [hα.ne']
    _ ≤ M := hg.val

lemma BoundOn.comp_affine_neg {g : ℝ → ℂ} {a b α β B M : ℝ} (hab : a ≤ b) (hα : α < 0)
    (hg : BoundOn g (α * b + β) (α * a + β) B M) :
    BoundOn (fun t => g (α * t + β)) a b B M := by
  have hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun x => g (α * x + β)) t := by
    intro t ht
    have hpt : α * t + β ∈ Ioo (α * b + β) (α * a + β) :=
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have hd : HasDerivAt (fun x : ℝ => α * x + β) α t := by
      simpa using ((hasDerivAt_id' t).const_mul α).add_const β
    exact ((hg.diff _ hpt).hasDerivAt.scomp_of_eq t hd rfl).differentiableAt
  have hderiv : ∀ t ∈ Ioo a b,
      ‖deriv (fun x => g (α * x + β)) t‖ = (-α) * ‖deriv g (α * t + β)‖ := by
    intro t ht
    have hpt : α * t + β ∈ Ioo (α * b + β) (α * a + β) :=
      ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have hd : HasDerivAt (fun x : ℝ => α * x + β) α t := by
      simpa using ((hasDerivAt_id' t).const_mul α).add_const β
    change ‖deriv (g ∘ fun x => α * x + β) t‖ = _
    rw [((hg.diff _ hpt).hasDerivAt.scomp_of_eq t hd rfl).deriv, norm_smul,
      Real.norm_eq_abs, abs_of_neg hα]
  have hint_comp : IntervalIntegrable (fun t => (-α) * ‖deriv g (α * t + β)‖) volume a b := by
    have h1 : IntervalIntegrable (fun t => ‖deriv g (t + β)‖) volume (α * a) (α * b) := by
      simpa only [add_sub_cancel_right] using IntervalIntegrable.comp_add_right hg.int.symm β
    have h2 : IntervalIntegrable (fun t => ‖deriv g (α * t + β)‖) volume a b := by
      simpa only [mul_div_cancel_left₀ _ hα.ne] using IntervalIntegrable.comp_mul_left h1 (c := α)
    exact h2.const_mul (-α)
  have hae : (fun t => ‖deriv (fun x => g (α * x + β)) t‖) =ᵐ[volume.restrict (uIoc a b)]
      (fun t => (-α) * ‖deriv g (α * t + β)‖) := by
    filter_upwards [ae_Ioo_of_uIoc hab] with t ht using hderiv t ht
  refine ⟨⟨fun t ht => hg.sup _ ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩,
    hint_comp.congr_ae hae.symm, ?_⟩, hdiff⟩
  calc (∫ t in a..b, ‖deriv (fun x => g (α * x + β)) t‖)
      = ∫ t in a..b, (-α) * ‖deriv g (α * t + β)‖ :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_Ioo_of_uIoc_imp hab] with t ht hmem using hderiv t (ht hmem))
    _ = (-α) * ∫ t in a..b, ‖deriv g (α * t + β)‖ := intervalIntegral.integral_const_mul _ _
    _ = (-α) * (α⁻¹ * ∫ u in (α * a + β)..(α * b + β), ‖deriv g u‖) := by
        rw [intervalIntegral.integral_comp_mul_add (f := fun u => ‖deriv g u‖) hα.ne β]
        simp [smul_eq_mul]
    _ = -(∫ u in (α * a + β)..(α * b + β), ‖deriv g u‖) := by
        rw [← mul_assoc, neg_mul, mul_inv_cancel₀ hα.ne, neg_one_mul]
    _ = ∫ u in (α * b + β)..(α * a + β), ‖deriv g u‖ :=
        (intervalIntegral.integral_symm _ _).symm
    _ ≤ M := hg.val

lemma BoundOn.of_sqrt {f : ℝ → ℂ} {b B D : ℝ} (hb : 0 ≤ b)
    (hf : ∀ v ∈ Icc 0 b, DifferentiableAt ℝ f v ∧ ‖f v‖ ≤ B ∧ ‖deriv f v‖ ≤ D) :
    BoundOn (fun u => f (√u)) 0 (b^2) B (D * b) := by
  obtain ⟨hint, hval⟩ := sqrt_integral hb (fun v hv => ⟨(hf v hv).1, (hf v hv).2.2⟩)
  refine ⟨⟨?_, hint, hval⟩, ?_⟩
  · intro u hu
    have hvu : √u ∈ Icc 0 b := ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hu.2).trans_eq (Real.sqrt_sq hb)⟩
    exact (hf (√u) hvu).2.1
  · intro u hu
    have hvu : √u ∈ Icc 0 b :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hu.2.le).trans_eq (Real.sqrt_sq hb)⟩
    exact ((hf (√u) hvu).1.hasDerivAt.scomp_of_eq u (Real.hasDerivAt_sqrt hu.1.ne') rfl).differentiableAt

lemma IntBound.trans {f : ℝ → ℂ} {a b c B₁ M₁ B₂ M₂ : ℝ} (_hab : a ≤ b) (_hbc : b ≤ c)
    (h1 : IntBound f a b B₁ M₁) (h2 : IntBound f b c B₂ M₂) :
    IntBound f a c (max B₁ B₂) (M₁ + M₂) := by
  refine ⟨?_, h1.int.trans h2.int, ?_⟩
  · intro t ht
    rcases le_total t b with htb | hbt
    · exact (h1.sup t ⟨ht.1, htb⟩).trans (le_max_left ..)
    · exact (h2.sup t ⟨hbt, ht.2⟩).trans (le_max_right ..)
  · rw [← intervalIntegral.integral_add_adjacent_intervals h1.int h2.int]
    exact add_le_add h1.val h2.val

lemma IntBound.reflect {f : ℝ → ℂ} {b B M : ℝ} (_hb : 0 ≤ b)
    (h : IntBound (fun r => f (-r)) 0 b B M) : IntBound f (-b) 0 B M := by
  have hderiv : ∀ t : ℝ, ‖deriv (fun r => f (-r)) t‖ = ‖deriv f (-t)‖ := by
    intro t
    have hcomp : deriv (fun r => f (-r)) t = -deriv f (-t) := deriv_comp_neg f t
    rw [hcomp, norm_neg]
  have hint_neg : IntervalIntegrable (fun t => ‖deriv f (-t)‖) volume 0 b := by
    refine h.int.congr_ae ?_
    filter_upwards with t
    exact hderiv t
  have hint : IntervalIntegrable (fun t => ‖deriv f t‖) volume (-b) 0 := by
    have h1 := IntervalIntegrable.comp_mul_left hint_neg (c := (-1 : ℝ))
    have hdiv : b / (-1 : ℝ) = -b := by ring
    have h2 : IntervalIntegrable (fun t => ‖deriv f t‖) volume 0 (-b) := by
      simpa only [neg_one_mul, neg_neg, zero_div, hdiv] using h1
    exact h2.symm
  refine ⟨?_, hint, ?_⟩
  · intro t ht
    have hnt : -t ∈ Icc 0 b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using h.sup (-t) hnt
  · have heq : (∫ t in (-b)..0, ‖deriv f t‖) = ∫ r in (0 : ℝ)..b, ‖deriv f (-r)‖ := by
      have := intervalIntegral.integral_comp_neg (f := fun t => ‖deriv f t‖) (a := (0 : ℝ)) (b := b)
      simpa using this.symm
    rw [heq]
    have hcongr : (∫ r in (0 : ℝ)..b, ‖deriv f (-r)‖) =
        ∫ r in (0 : ℝ)..b, ‖deriv (fun x => f (-x)) r‖ :=
      intervalIntegral.integral_congr fun r _ => (hderiv r).symm
    rw [hcongr]
    exact h.val

/-! ### Global chart-compatibility interface for `E_+` and `E_-` on `[-π, π]` -/

/-- Purely algebraic chart identities matching the global remainders `E_+ = F_+ - F_0 - o Q_ε`
and `E_- = T - F_0 - o Q_ε` to the explicit local coordinate formulas from pp. 5–6.
No analytical bounds, derivatives, or integrability assumptions are placed here. -/
structure CircleAtlas (P : Channels) (Z : P.Root) (S : Separated) where
  Eplus : ℝ → ℝ → ℂ
  Eminus : ℝ → ℝ → ℂ
  ρ_chart : ℝ
  t_chart : ℝ
  hρ_pos : 0 < ρ_chart
  ht_pos : 0 < t_chart
  inner_zero : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, |τ| = 1 →
    ∀ r ∈ Icc 0 (ρ_chart * s^2),
      Eplus s (τ * r) =
        diff P.rightCore s (τ * r / s^2) - (P.J τ (√r, 0) - P.J τ (0, 0)) -
        P.o * Periodization.tail (s^2) (τ * r) ∧
      Eminus s (τ * r) =
        (Z.filled s (τ * r : ℝ) - (1 - P.o + P.o * shape ((τ * r / s^2 : ℝ) : ℂ))) -
        (P.J τ (√r, 0) - P.J τ (0, 0)) - P.o * Periodization.tail (s^2) (τ * r)
  inner_edge_in : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, |τ| = 1 →
    ∀ r ∈ Icc (ρ * s^2) (s^2),
      Eplus s (τ * r) =
        diff (P.edge 1 τ (-1)) s (√(1 - r / s^2)) - (P.J τ (√r, 0) - P.J τ (0, 0)) -
        P.o * Periodization.tail (s^2) (τ * r) ∧
      Eminus s (τ * r) =
        diff (P.edge (-1) τ (-1)) s (√(1 - r / s^2)) - Z.errB s (τ * r) -
        (P.J τ (√r, 0) - P.J τ (0, 0)) - P.o * Periodization.tail (s^2) (τ * r)
  inner_edge_out : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, |τ| = 1 →
    ∀ r ∈ Icc (s^2) (2 * s^2),
      Eplus s (τ * r) =
        diff (P.edge 1 τ 1) s (√(r / s^2 - 1)) - (P.J τ (√r, 0) - P.J τ (0, 0)) -
        P.o * Periodization.tail (s^2) (τ * r) ∧
      Eminus s (τ * r) =
        diff (P.edge (-1) τ 1) s (√(r / s^2 - 1)) - Z.errB s (τ * r) -
        (P.J τ (√r, 0) - P.J τ (0, 0)) - P.o * Periodization.tail (s^2) (τ * r)
  middle_chart : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, |τ| = 1 →
    ∀ r ∈ Icc (2 * s^2) t_chart,
      Eplus s (τ * r) =
        mid (P.J τ) (s^2) r - P.o * Periodization.tail (s^2) (τ * r) ∧
      Eminus s (τ * r) =
        mid (P.J τ) (-(s^2)) r - Z.errB s (τ * r) - P.o * Periodization.tail (s^2) (τ * r)
  away_chart : ∀ t₀ : ℝ, 0 < t₀ → t₀ < π → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ : ℝ, |τ| = 1 →
    ∀ r ∈ Icc t₀ π,
      Eplus s (τ * r) =
        diff (S.quotientAt τ) (s^2) r -
        P.o * (Periodization.tailShape (s^2 / (τ * r)) + Periodization.tail (s^2) (τ * r)) ∧
      Eminus s (τ * r) =
        diff (S.quotientAt τ) (-(s^2)) r - Z.errB s (τ * r) -
        Z.r 0 * (s : ℂ)^2 / ((τ * r : ℝ) : ℂ) -
        P.o * (Periodization.tailShape (s^2 / (τ * r)) + Periodization.tail (s^2) (τ * r))

/-! ### Modular component lemmas (kept small for fast compilation) -/

private lemma tail_bound (P : Channels) {τ : ℝ} (hτ : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π →
      BoundOn (fun r => P.o * Periodization.tail (s^2) (τ * r)) a b (C * s) (C * s) := by
  obtain ⟨C_tl, hC_tl, h_tl⟩ := Periodization.tail_C1
  refine ⟨‖P.o‖ * C_tl * (1 + π), by positivity [Real.pi_pos], ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
    s hs1 hs a b ha hab hb
  change 0 < s at hs
  change s < 1 at hs1
  have hs2_le_s : s^2 ≤ s := by nlinarith
  have hs2_le_one : |s^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg s)]; nlinarith
  have h_base : BoundOn (fun r => Periodization.tail (s^2) (τ * r)) a b
      (C_tl * s^2) (C_tl * s^2 * (b - a)) := by
    apply BoundOn.of_C1 hab
    · intro r hr
      have htr : |τ * r| ≤ π := by
        rw [abs_mul, hτ, one_mul, abs_of_nonneg (by linarith [hr.1])]
        exact hr.2.le.trans hb
      have hd := (h_tl (s^2) (τ * r) hs2_le_one htr).1.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => τ * x) τ r := by
        simpa using (hasDerivAt_id' r).const_mul τ
      exact (hd.scomp_of_eq r hlin rfl).differentiableAt
    · intro r hr
      have htr : |τ * r| ≤ π := by
        rw [abs_mul, hτ, one_mul, abs_of_nonneg (by linarith [hr.1])]
        exact hr.2.trans hb
      simpa [abs_of_nonneg (sq_nonneg s)] using (h_tl (s^2) (τ * r) hs2_le_one htr).2.1
    · intro r hr
      have htr : |τ * r| ≤ π := by
        rw [abs_mul, hτ, one_mul, abs_of_nonneg (by linarith [hr.1])]
        exact hr.2.le.trans hb
      have hd := (h_tl (s^2) (τ * r) hs2_le_one htr).1.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => τ * x) τ r := by
        simpa using (hasDerivAt_id' r).const_mul τ
      change ‖deriv (Periodization.tail (s^2) ∘ fun x => τ * x) r‖ ≤ _
      rw [(hd.scomp_of_eq r hlin rfl).deriv, norm_smul, Real.norm_eq_abs, hτ, one_mul]
      simpa [abs_of_nonneg (sq_nonneg s)] using (h_tl (s^2) (τ * r) hs2_le_one htr).2.2
  have hmul := h_base.const_mul hab P.o
  have h1pi : (1 : ℝ) ≤ 1 + π := by linarith [Real.pi_pos]
  have hba : b - a ≤ 1 + π := by linarith
  refine hmul.mono_bounds ?_ ?_
  · calc ‖P.o‖ * (C_tl * s^2) = (‖P.o‖ * C_tl) * 1 * s^2 := by ring
      _ ≤ (‖P.o‖ * C_tl) * (1 + π) * s := by
          have h1 : (‖P.o‖ * C_tl) * 1 * s^2 ≤ (‖P.o‖ * C_tl) * (1 + π) * s^2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pi (by positivity)) (sq_nonneg s)
          exact h1.trans (mul_le_mul_of_nonneg_left hs2_le_s (by positivity [Real.pi_pos]))
      _ = ‖P.o‖ * C_tl * (1 + π) * s := by ring
  · calc ‖P.o‖ * (C_tl * s^2 * (b - a)) = (‖P.o‖ * C_tl) * (b - a) * s^2 := by ring
      _ ≤ (‖P.o‖ * C_tl) * (1 + π) * s := by
          have h1 : (‖P.o‖ * C_tl) * (b - a) * s^2 ≤ (‖P.o‖ * C_tl) * (1 + π) * s^2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hba (by positivity)) (sq_nonneg s)
          exact h1.trans (mul_le_mul_of_nonneg_left hs2_le_s (by positivity [Real.pi_pos]))
      _ = ‖P.o‖ * C_tl * (1 + π) * s := by ring

private lemma crit_bound (P : Channels) (τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 2 * s^2 →
      BoundOn (fun r => P.J τ (√r, 0) - P.J τ (0, 0)) a b (C * s) (C * s) := by
  obtain ⟨r_cr, C_cr, hr_cr, hC_cr, h_cr⟩ := P.critical_inner τ
  refine ⟨C_cr, hC_cr, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hr_cr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))),
    self_mem_nhdsWithin] with s hsr hs a b ha hab hb
  change 0 < s at hs
  have hsq : √2 * s ≤ r_cr := by
    have h1 : s < r_cr / √2 := hsr
    have h2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ h2] at h1
    linarith
  obtain ⟨hsup, hdiff, hint, hval⟩ := h_cr s hs hsq
  have hder_eq : ∀ r : ℝ, deriv (fun u => P.J τ (√u, 0) - P.J τ (0, 0)) r =
      deriv (fun u => P.J τ (√u, 0)) r := fun r => deriv_sub_const _
  have hfull : BoundOn (fun r => P.J τ (√r, 0) - P.J τ (0, 0)) 0 (2 * s^2) (C_cr * s) (C_cr * s) := by
    refine ⟨⟨hsup, ?_, ?_⟩, fun r hr => (hdiff r hr).sub (differentiableAt_const _)⟩
    · simpa only [hder_eq] using hint
    · simpa only [hder_eq] using hval
  exact hfull.mono_Icc ha hab hb

private lemma pole_far_bound {P : Channels} (Z : P.Root) {τ : ℝ} (hτ : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {a b : ℝ}, 2 * s^2 ≤ a → a ≤ b → b ≤ π →
      BoundOn (fun r => Z.errB s (τ * r)) a b (C * s) (C * s) := by
  obtain ⟨C_pr, hC_pr, h_pr⟩ := Z.pole_rates
  obtain ⟨C_pint, hC_pint, h_pint⟩ := Z.pole_integral
  let C := max (C_pr * (3 / 2)) C_pint
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [h_pr, h_pint, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with s hpr hpint hs1 hs a b ha hab hb
  change 0 < s at hs
  change s < 1 at hs1
  have hs2_le_s : s^2 ≤ s := by nlinarith
  obtain ⟨hint, hval⟩ := hpint τ hτ
  have hfull : BoundOn (fun r => Z.errB s (τ * r)) (2 * s^2) π (C * s) (C * s) := by
    refine ⟨⟨?_, hint.norm, hval.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le)⟩, ?_⟩
    · intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      have htr : |τ * r| = r := by rw [abs_mul, hτ, one_mul, abs_of_pos hr0]
      have hrate := (hpr (τ * r) (by rw [htr]; exact hr.1) (by rw [htr]; exact hr.2)).2.1
      rw [htr] at hrate
      have hfrac : s * s^2 / r ≤ s / 2 := by
        rw [div_le_div_iff₀ hr0 (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hr.1]
      have hsum : s * s^2 / r + s^2 ≤ (3 / 2) * s := by linarith
      calc ‖Z.errB s (τ * r)‖ ≤ C_pr * (s * s^2 / r + s^2) := hrate
        _ ≤ C_pr * ((3 / 2) * s) := mul_le_mul_of_nonneg_left hsum hC_pr
        _ = (C_pr * (3 / 2)) * s := by ring
        _ ≤ C * s := mul_le_mul_of_nonneg_right (le_max_left ..) hs.le
    · intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1.le
      have htr : |τ * r| = r := by rw [abs_mul, hτ, one_mul, abs_of_pos hr0]
      have hd := (hpr (τ * r) (by rw [htr]; exact hr.1.le) (by rw [htr]; exact hr.2.le)).1.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => τ * x) τ r := by
        simpa using (hasDerivAt_id' r).const_mul τ
      exact (hd.scomp_of_eq r hlin rfl).differentiableAt
  exact hfull.mono_Icc ha hab hb

private lemma pole_ann_bound {P : Channels} (Z : P.Root) {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hτ : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {a b : ℝ}, ρ₀ * s^2 ≤ a → a ≤ b → b ≤ 2 * s^2 →
      BoundOn (fun r => Z.errB s (τ * r)) a b (C * s) (C * s) := by
  obtain ⟨C_pi, hC_pi, h_pi⟩ := Z.pole_inner_C1 hρ₀
  refine ⟨2 * C_pi, by positivity, ?_⟩
  filter_upwards [h_pi, self_mem_nhdsWithin] with s hpi hs a b ha hab hb
  change 0 < s at hs
  have hs2_pos : 0 < s^2 := sq_pos_of_pos hs
  have hbase : BoundOn (fun r => Z.errB s (τ * r)) a b (C_pi * s) ((C_pi * s / s^2) * (b - a)) := by
    apply BoundOn.of_C1 hab
    · intro r hr
      let u := τ * r / s^2
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (ha.trans hr.1.le)
      have hu1 : ρ₀ ≤ |u| := by
        simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr0, abs_of_pos hs2_pos]
        rw [le_div_iff₀ hs2_pos]; exact ha.trans hr.1.le
      have hu2 : |u| ≤ 2 := by
        simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr0, abs_of_pos hs2_pos]
        rw [div_le_iff₀ hs2_pos]; linarith [hr.2]
      have hd := (hpi u hu1 hu2).1.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => τ * x / s^2) (τ / s^2) r := by
        simpa using ((hasDerivAt_id' r).const_mul τ).div_const (s^2)
      refine (hd.scomp_of_eq r hlin rfl).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      change Z.errB s (τ * x) = Z.errB s (s^2 * (τ * x / s^2))
      congr 1; field_simp [hs2_pos.ne']
    · intro r hr
      let u := τ * r / s^2
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (ha.trans hr.1)
      have hu1 : ρ₀ ≤ |u| := by
        simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr0, abs_of_pos hs2_pos]
        rw [le_div_iff₀ hs2_pos]; exact ha.trans hr.1
      have hu2 : |u| ≤ 2 := by
        simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr0, abs_of_pos hs2_pos]
        rw [div_le_iff₀ hs2_pos]; linarith [hr.2]
      have harg : s^2 * u = τ * r := by unfold u; field_simp [hs2_pos.ne']
      simpa [harg] using (hpi u hu1 hu2).2.1
    · intro r hr
      let u := τ * r / s^2
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (ha.trans hr.1.le)
      have hu1 : ρ₀ ≤ |u| := by
        simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr0, abs_of_pos hs2_pos]
        rw [le_div_iff₀ hs2_pos]; exact ha.trans hr.1.le
      have hu2 : |u| ≤ 2 := by
        simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr0, abs_of_pos hs2_pos]
        rw [div_le_iff₀ hs2_pos]; linarith [hr.2]
      have hd := (hpi u hu1 hu2).1.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => τ * x / s^2) (τ / s^2) r := by
        simpa using ((hasDerivAt_id' r).const_mul τ).div_const (s^2)
      have hcomp := (hd.scomp_of_eq r hlin rfl).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by
          change Z.errB s (τ * x) = Z.errB s (s^2 * (τ * x / s^2))
          congr 1; field_simp [hs2_pos.ne'])
      rw [hcomp.deriv, norm_smul, Real.norm_eq_abs, abs_div, hτ, abs_of_pos hs2_pos]
      calc 1 / s^2 * ‖deriv (fun v => Z.errB s (s^2 * v)) u‖
          ≤ 1 / s^2 * (C_pi * s) := mul_le_mul_of_nonneg_left (hpi u hu1 hu2).2.2 (by positivity)
        _ = C_pi * s / s^2 := by ring
  have hba : b - a ≤ 2 * s^2 := by linarith [show 0 ≤ ρ₀ * s^2 by positivity]
  refine hbase.mono_bounds (by nlinarith) ?_
  calc (C_pi * s / s^2) * (b - a) ≤ (C_pi * s / s^2) * (2 * s^2) :=
        mul_le_mul_of_nonneg_left hba (by positivity)
    _ = 2 * C_pi * s := by field_simp [hs2_pos.ne']

/-! ### Segment 1: `[0, ρ₀ s²]` -/

private lemma seg1_bounds {P : Channels} {Z : P.Root} {S : Separated}
    (A : CircleAtlas P Z S) {τ : ℝ} (hτ : |τ| = 1) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      IntBound (fun r => A.Eplus s (τ * r)) 0 (ρ₀ * s^2) (C * s) (C * s) ∧
      IntBound (fun r => A.Eminus s (τ * r)) 0 (ρ₀ * s^2) (C * s) (C * s) := by
  obtain ⟨C_u, ρ_u, hρ_u, h_unif⟩ := Z.uniform_C1
  obtain ⟨ρ_reg, hρ_reg, h_reg_sm⟩ := Metric.mem_nhds_iff.mp (Z.smooth.eventually (by decide))
  obtain ⟨ρ_sh, hρ_sh, h_sh_an⟩ := Metric.mem_nhds_iff.mp ashape.eventually_analyticAt
  let ρ_eff : ℝ := min (min ρ_u ρ_reg) ρ_sh
  have hρ_eff : 0 < ρ_eff := by positivity
  let ρ₀ : ℝ := min (min (ρ_eff / 2) (A.ρ_chart / 2)) (1 / 2)
  have hρ₀_pos : 0 < ρ₀ := by positivity [hρ_eff, A.hρ_pos]
  have hρ₀_le_eff2 : ρ₀ ≤ ρ_eff / 2 := (min_le_left ..).trans (min_le_left ..)
  have hρ₀_lt_eff : ρ₀ < ρ_eff := by linarith
  have hρ₀_lt_u : ρ₀ < ρ_u := hρ₀_lt_eff.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hρ₀_lt_reg : ρ₀ < ρ_reg := hρ₀_lt_eff.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hρ₀_lt_sh : ρ₀ < ρ_sh := hρ₀_lt_eff.trans_le (min_le_right ..)
  have hρ₀_le_chart : ρ₀ ≤ A.ρ_chart :=
    (min_le_left ..).trans ((min_le_right ..).trans (by linarith [A.hρ_pos]))
  have hρ₀_lt_one : ρ₀ < 1 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨r_rc, C_rc, hr_rc, h_rc⟩ := P.rightCore_C1 hρ₀_lt_one
  obtain ⟨C_cr, hC_cr, h_cr⟩ := crit_bound P τ
  obtain ⟨C_tl, hC_tl, h_tl⟩ := tail_bound P hτ
  let Cu : ℝ := max 0 C_u
  have hCu : C_u ≤ Cu := le_max_right ..
  have hCu0 : 0 ≤ Cu := le_max_left ..
  let C : ℝ := max (C_rc : ℝ) Cu + C_cr + C_tl
  refine ⟨ρ₀, C, hρ₀_pos, hρ₀_lt_one, by positivity, ?_⟩
  let s_lim : ℝ := min (min ρ_eff r_rc) 1
  have hs_lim : 0 < s_lim := by positivity
  filter_upwards [A.inner_zero, h_cr, h_tl,
    nhdsWithin_le_nhds (Iio_mem_nhds hs_lim), self_mem_nhdsWithin] with s h_iz hcr htl hs_lt hs
  change 0 < s at hs
  change s < s_lim at hs_lt
  have hs_lt_eff : s < ρ_eff := hs_lt.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hs_lt_u : s < ρ_u := hs_lt_eff.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hs_lt_reg : s < ρ_reg := hs_lt_eff.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hs_le_rc : |s| ≤ r_rc := by
    rw [abs_of_pos hs]; exact hs_lt.le.trans ((min_le_left ..).trans (min_le_right ..))
  have hs_le_one : s ≤ 1 := hs_lt.le.trans (min_le_right ..)
  have hs2_pos : 0 < s^2 := sq_pos_of_pos hs
  have h01 : (0 : ℝ) ≤ ρ₀ * s^2 := by positivity
  have h12 : ρ₀ * s^2 ≤ 2 * s^2 := by nlinarith
  have h1pi : ρ₀ * s^2 ≤ π := by
    have := Real.pi_gt_three
    have : s^2 ≤ 1 := by nlinarith
    nlinarith
  have hcr1 := hcr le_rfl h01 h12
  have htl1 := htl le_rfl h01 h1pi
  -- Right core on `[0, ρ₀ s²]`
  have hrc_r : BoundOn (fun r => diff P.rightCore s (τ * r / s^2)) 0 (ρ₀ * s^2)
      ((C_rc : ℝ) * s) ((C_rc : ℝ) * s) := by
    have hrc_s := h_rc s hs_le_rc
    have hbase : BoundOn (fun r => diff P.rightCore s (τ * r / s^2)) 0 (ρ₀ * s^2)
        ((C_rc : ℝ) * s) (((C_rc : ℝ) * s / s^2) * (ρ₀ * s^2 - 0)) := by
      apply BoundOn.of_C1 h01
      · intro r hr
        let u := τ * r / s^2
        have hu : u ∈ Icc (-ρ₀) ρ₀ := by
          apply abs_le.mp
          simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr.1, abs_of_pos hs2_pos]
          rw [div_le_iff₀ hs2_pos]; exact hr.2.le
        have hlin : HasDerivAt (fun x : ℝ => τ * x / s^2) (τ / s^2) r := by
          simpa using ((hasDerivAt_id' r).const_mul τ).div_const (s^2)
        exact ((hrc_s u hu).1.hasDerivAt.scomp_of_eq r hlin rfl).differentiableAt
      · intro r hr
        let u := τ * r / s^2
        have hu : u ∈ Icc (-ρ₀) ρ₀ := by
          apply abs_le.mp
          simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_nonneg hr.1, abs_of_pos hs2_pos]
          rw [div_le_iff₀ hs2_pos]; exact hr.2
        simpa [abs_of_pos hs] using (hrc_s u hu).2.1
      · intro r hr
        let u := τ * r / s^2
        have hu : u ∈ Icc (-ρ₀) ρ₀ := by
          apply abs_le.mp
          simp only [u, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr.1, abs_of_pos hs2_pos]
          rw [div_le_iff₀ hs2_pos]; exact hr.2.le
        have hlin : HasDerivAt (fun x : ℝ => τ * x / s^2) (τ / s^2) r := by
          simpa using ((hasDerivAt_id' r).const_mul τ).div_const (s^2)
        change ‖deriv (diff P.rightCore s ∘ fun x => τ * x / s^2) r‖ ≤ _
        rw [((hrc_s u hu).1.hasDerivAt.scomp_of_eq r hlin rfl).deriv, norm_smul,
          Real.norm_eq_abs, abs_div, hτ, abs_of_pos hs2_pos]
        have hd := (hrc_s u hu).2.2
        rw [abs_of_pos hs] at hd
        calc 1 / s^2 * ‖deriv (diff P.rightCore s) u‖ ≤ 1 / s^2 * ((C_rc : ℝ) * s) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ = (C_rc : ℝ) * s / s^2 := by ring
    refine hbase.mono_bounds le_rfl ?_
    have heq : ((C_rc : ℝ) * s / s^2) * (ρ₀ * s^2 - 0) = (C_rc : ℝ) * ρ₀ * s := by
      rw [sub_zero]; field_simp [hs2_pos.ne']
    rw [heq]
    calc (C_rc : ℝ) * ρ₀ * s ≤ (C_rc : ℝ) * 1 * s := by gcongr
      _ = (C_rc : ℝ) * s := by ring
  -- Left core (`Z.filled`) on `[0, ρ₀ s²]`
  let g_m : ℝ → ℂ := fun r =>
    Z.filled s (τ * r : ℝ) - (1 - P.o + P.o * shape ((τ * r / s^2 : ℝ) : ℂ))
  have hgm : BoundOn g_m 0 (ρ₀ * s^2) (Cu * s) (Cu * s) := by
    have hbase : BoundOn g_m 0 (ρ₀ * s^2) (Cu * s) ((Cu * s / s^2) * (ρ₀ * s^2 - 0)) := by
      apply BoundOn.of_C1 h01
      · intro r hr
        let uR : ℝ := τ * r / s^2
        have hu_abs : |uR| ≤ ρ₀ := by
          simp only [uR, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr.1, abs_of_pos hs2_pos]
          rw [div_le_iff₀ hs2_pos]; exact hr.2.le
        have hu_reg : ‖((uR : ℂ), (s : ℂ))‖ < ρ_reg := by
          rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hs]
          exact max_lt (hu_abs.trans_lt hρ₀_lt_reg) hs_lt_reg
        have hreg_at : ContDiffAt ℂ 2 Z.regular ((uR : ℂ), (s : ℂ)) :=
          h_reg_sm (by simpa [Metric.mem_ball, dist_zero_right] using hu_reg)
        have hfil_c : DifferentiableAt ℂ (Z.filled s) ((τ * r : ℝ) : ℂ) := by
          have heq_u : ((τ * r : ℝ) : ℂ) / (s : ℂ)^2 = (uR : ℂ) := by unfold uR; push_cast; rfl
          have hd_p : HasDerivAt (fun t : ℂ => (t / (s : ℂ)^2, (s : ℂ)))
              (1 / (s : ℂ)^2, 0) ((τ * r : ℝ) : ℂ) :=
            ((hasDerivAt_id' _).div_const ((s : ℂ)^2)).prodMk (hasDerivAt_const _ _)
          exact ((hreg_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
            ((τ * r : ℝ) : ℂ) hd_p (Prod.ext heq_u.symm rfl)).differentiableAt
        have hlin1 : HasDerivAt (fun x : ℝ => τ * x) τ r := by
          simpa using (hasDerivAt_id' r).const_mul τ
        have hfil_r : DifferentiableAt ℝ (fun x : ℝ => Z.filled s ((τ * x : ℝ) : ℂ)) r :=
          (hfil_c.hasDerivAt.comp_ofReal.scomp_of_eq r hlin1 rfl).differentiableAt
        have hsh_at : AnalyticAt ℂ shape (uR : ℂ) :=
          h_sh_an (by
            simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
              using hu_abs.trans_lt hρ₀_lt_sh)
        have hlin2 : HasDerivAt (fun x : ℝ => τ * x / s^2) (τ / s^2) r := by
          simpa using ((hasDerivAt_id' r).const_mul τ).div_const (s^2)
        have hsh_r : DifferentiableAt ℝ (fun x : ℝ => shape ((τ * x / s^2 : ℝ) : ℂ)) r :=
          (hsh_at.differentiableAt.hasDerivAt.comp_ofReal.scomp_of_eq r hlin2 rfl).differentiableAt
        exact hfil_r.sub ((differentiableAt_const (1 - P.o)).add (hsh_r.const_mul P.o))
      · intro r hr
        let uR : ℝ := τ * r / s^2
        have hu_abs : |uR| ≤ ρ₀ := by
          simp only [uR, abs_div, abs_mul, hτ, one_mul, abs_of_nonneg hr.1, abs_of_pos hs2_pos]
          rw [div_le_iff₀ hs2_pos]; exact hr.2
        have hu_u : ‖(uR : ℂ)‖ < ρ_u := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hu_abs.trans_lt hρ₀_lt_u
        have hs_u : ‖(s : ℂ)‖ < ρ_u := by
          simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hs_lt_u
        have hunif := h_unif (uR : ℂ) (s : ℂ) hu_u hs_u (ofReal_ne_zero.mpr hs.ne')
        have harg : (s : ℂ)^2 * (uR : ℂ) = ((τ * r : ℝ) : ℂ) := by
          unfold uR; push_cast; field_simp [ofReal_ne_zero.mpr hs.ne']
        rw [harg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hunif
        have hle : ‖g_m r‖ ≤ C_u * s := by
          unfold g_m
          linarith [norm_nonneg ((s : ℂ)^2 * deriv (Z.filled s) ((τ * r : ℝ) : ℂ) - P.o * deriv shape (uR : ℂ))]
        exact hle.trans (mul_le_mul_of_nonneg_right hCu hs.le)
      · intro r hr
        let uR : ℝ := τ * r / s^2
        have hu_abs : |uR| ≤ ρ₀ := by
          simp only [uR, abs_div, abs_mul, hτ, one_mul, abs_of_pos hr.1, abs_of_pos hs2_pos]
          rw [div_le_iff₀ hs2_pos]; exact hr.2.le
        have hu_u : ‖(uR : ℂ)‖ < ρ_u := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hu_abs.trans_lt hρ₀_lt_u
        have hs_u : ‖(s : ℂ)‖ < ρ_u := by
          simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using hs_lt_u
        have hu_reg : ‖((uR : ℂ), (s : ℂ))‖ < ρ_reg := by
          rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hs]
          exact max_lt (hu_abs.trans_lt hρ₀_lt_reg) hs_lt_reg
        have hreg_at : ContDiffAt ℂ 2 Z.regular ((uR : ℂ), (s : ℂ)) :=
          h_reg_sm (by simpa [Metric.mem_ball, dist_zero_right] using hu_reg)
        have hfil_c : DifferentiableAt ℂ (Z.filled s) ((τ * r : ℝ) : ℂ) := by
          have heq_u : ((τ * r : ℝ) : ℂ) / (s : ℂ)^2 = (uR : ℂ) := by unfold uR; push_cast; rfl
          have hd_p : HasDerivAt (fun t : ℂ => (t / (s : ℂ)^2, (s : ℂ)))
              (1 / (s : ℂ)^2, 0) ((τ * r : ℝ) : ℂ) :=
            ((hasDerivAt_id' _).div_const ((s : ℂ)^2)).prodMk (hasDerivAt_const _ _)
          exact ((hreg_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
            ((τ * r : ℝ) : ℂ) hd_p (Prod.ext heq_u.symm rfl)).differentiableAt
        have hlin1 : HasDerivAt (fun x : ℝ => τ * x) τ r := by
          simpa using (hasDerivAt_id' r).const_mul τ
        have hfil_r : HasDerivAt (fun x : ℝ => Z.filled s ((τ * x : ℝ) : ℂ))
            (τ • deriv (Z.filled s) ((τ * r : ℝ) : ℂ)) r :=
          hfil_c.hasDerivAt.comp_ofReal.scomp_of_eq r hlin1 rfl
        have hsh_at : AnalyticAt ℂ shape (uR : ℂ) :=
          h_sh_an (by
            simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
              using hu_abs.trans_lt hρ₀_lt_sh)
        have hlin2 : HasDerivAt (fun x : ℝ => τ * x / s^2) (τ / s^2) r := by
          simpa using ((hasDerivAt_id' r).const_mul τ).div_const (s^2)
        have hsh_r : HasDerivAt (fun x : ℝ => shape ((τ * x / s^2 : ℝ) : ℂ))
            ((τ / s^2) • deriv shape (uR : ℂ)) r :=
          hsh_at.differentiableAt.hasDerivAt.comp_ofReal.scomp_of_eq r hlin2 rfl
        have htot : HasDerivAt g_m
            (τ • deriv (Z.filled s) ((τ * r : ℝ) : ℂ) -
              (0 + P.o * ((τ / s^2) • deriv shape (uR : ℂ)))) r :=
          hfil_r.sub ((hasDerivAt_const r (1 - P.o)).add (hsh_r.const_mul P.o))
        have hder : deriv g_m r =
            ((τ / s^2 : ℝ) : ℂ) * ((s : ℂ)^2 * deriv (Z.filled s) ((τ * r : ℝ) : ℂ) -
              P.o * deriv shape (uR : ℂ)) := by
          rw [htot.deriv, zero_add, Complex.real_smul, Complex.real_smul]
          push_cast
          field_simp [ofReal_ne_zero.mpr hs.ne']
        have hunif := h_unif (uR : ℂ) (s : ℂ) hu_u hs_u (ofReal_ne_zero.mpr hs.ne')
        have harg : (s : ℂ)^2 * (uR : ℂ) = ((τ * r : ℝ) : ℂ) := by
          unfold uR; push_cast; field_simp [ofReal_ne_zero.mpr hs.ne']
        rw [harg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hunif
        have hle1 : ‖(s : ℂ)^2 * deriv (Z.filled s) ((τ * r : ℝ) : ℂ) - P.o * deriv shape (uR : ℂ)‖ ≤ C_u * s := by
          linarith [norm_nonneg (Z.filled s ((τ * r : ℝ) : ℂ) - (1 - P.o + P.o * shape (uR : ℂ)))]
        have hle2 : ‖(s : ℂ)^2 * deriv (Z.filled s) ((τ * r : ℝ) : ℂ) - P.o * deriv shape (uR : ℂ)‖ ≤ Cu * s :=
          hle1.trans (mul_le_mul_of_nonneg_right hCu hs.le)
        rw [hder, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, hτ, abs_of_pos hs2_pos]
        calc 1 / s^2 * ‖(s : ℂ)^2 * deriv (Z.filled s) ((τ * r : ℝ) : ℂ) - P.o * deriv shape (uR : ℂ)‖
            ≤ 1 / s^2 * (Cu * s) := mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = Cu * s / s^2 := by ring
    refine hbase.mono_bounds le_rfl ?_
    have heq : (Cu * s / s^2) * (ρ₀ * s^2 - 0) = Cu * ρ₀ * s := by
      rw [sub_zero]; field_simp [hs2_pos.ne']
    rw [heq]
    calc Cu * ρ₀ * s ≤ Cu * 1 * s := by gcongr
      _ = Cu * s := by ring
  have hbound_p : (C_rc : ℝ) * s + C_cr * s + C_tl * s ≤ C * s := by
    have hle : (C_rc : ℝ) ≤ max (C_rc : ℝ) Cu := le_max_left ..
    unfold C; nlinarith
  have hbound_m : Cu * s + C_cr * s + C_tl * s ≤ C * s := by
    have hle : Cu ≤ max (C_rc : ℝ) Cu := le_max_right ..
    unfold C; nlinarith
  have hp := ((hrc_r.sub h01 hcr1).sub h01 htl1).congr_Icc h01 (fun r hr =>
    (h_iz τ hτ r ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right hρ₀_le_chart hs2_pos.le)⟩).1)
  have hm := ((hgm.sub h01 hcr1).sub h01 htl1).congr_Icc h01 (fun r hr =>
    (h_iz τ hτ r ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right hρ₀_le_chart hs2_pos.le)⟩).2)
  exact ⟨(hp.mono_bounds hbound_p hbound_p).toIntBound, (hm.mono_bounds hbound_m hbound_m).toIntBound⟩

/-! ### Segments 2 & 3: `[ρ₀ s², s²]` and `[s², 2 s²]` (inner edges) -/

private lemma seg23_bounds {P : Channels} {Z : P.Root} {S : Separated}
    (A : CircleAtlas P Z S) {ρ₀ τ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) (hτ : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      IntBound (fun r => A.Eplus s (τ * r)) (ρ₀ * s^2) (2 * s^2) (C * s) (C * s) ∧
      IntBound (fun r => A.Eminus s (τ * r)) (ρ₀ * s^2) (2 * s^2) (C * s) (C * s) := by
  let b_in : ℝ := √(1 - ρ₀)
  have hb_in_pos : 0 ≤ b_in := Real.sqrt_nonneg _
  have hb_in_sq : b_in^2 = 1 - ρ₀ := Real.sq_sqrt (by linarith)
  have hb_in_le1 : b_in ≤ 1 := by
    have : 1 - ρ₀ ≤ 1 := by linarith
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
  have hb_in_cond : ∀ v ∈ Icc 0 b_in, v^2 < 2 + (-1) * v^2 := by
    intro v hv
    have hv2 : v^2 ≤ b_in^2 := sq_le_sq' (by linarith [hv.1]) hv.2
    rw [hb_in_sq] at hv2; linarith
  have hb_out_cond : ∀ v ∈ Icc (0 : ℝ) 1, v^2 < 2 + (1 : ℝ) * v^2 := fun _ _ => by linarith
  obtain ⟨r_ep_in, C_ep_in, hr_ep_in, h_ep_in⟩ :=
    compact_C1 (J := P.edge 1 τ (-1)) (a := 0) (b := b_in)
      (fun v hv => P.edge_smooth (by norm_num) hτ hv.1 (hb_in_cond v hv))
  obtain ⟨r_em_in, C_em_in, hr_em_in, h_em_in⟩ :=
    compact_C1 (J := P.edge (-1) τ (-1)) (a := 0) (b := b_in)
      (fun v hv => P.edge_smooth (by norm_num) hτ hv.1 (hb_in_cond v hv))
  obtain ⟨r_ep_out, C_ep_out, hr_ep_out, h_ep_out⟩ :=
    compact_C1 (J := P.edge 1 τ 1) (a := 0) (b := 1)
      (fun v hv => P.edge_smooth (by norm_num) hτ hv.1 (hb_out_cond v hv))
  obtain ⟨r_em_out, C_em_out, hr_em_out, h_em_out⟩ :=
    compact_C1 (J := P.edge (-1) τ 1) (a := 0) (b := 1)
      (fun v hv => P.edge_smooth (by norm_num) hτ hv.1 (hb_out_cond v hv))
  obtain ⟨C_cr, hC_cr, h_cr⟩ := crit_bound P τ
  obtain ⟨C_tl, hC_tl, h_tl⟩ := tail_bound P hτ
  obtain ⟨C_pa, hC_pa, h_pa⟩ := pole_ann_bound Z hρ₀ hτ
  let K_edge : ℝ := max (max (C_ep_in : ℝ) (C_em_in : ℝ)) (max (C_ep_out : ℝ) (C_em_out : ℝ))
  let C_half : ℝ := K_edge + C_pa + C_cr + C_tl
  let C : ℝ := 2 * C_half
  have hK0 : 0 ≤ K_edge := by positivity
  refine ⟨C, by positivity, ?_⟩
  let s_lim : ℝ := min (min r_ep_in r_em_in) (min (min r_ep_out r_em_out) 1)
  have hs_lim : 0 < s_lim := by positivity
  filter_upwards [A.inner_edge_in ρ₀ hρ₀ hρ₁, A.inner_edge_out, h_cr, h_tl, h_pa,
    nhdsWithin_le_nhds (Iio_mem_nhds hs_lim), self_mem_nhdsWithin] with
    s h_iei h_ieo hcr htl hpa hs_lt hs
  change 0 < s at hs
  change s < s_lim at hs_lt
  have hs_ep_in : |s| ≤ r_ep_in := by
    rw [abs_of_pos hs]; exact hs_lt.le.trans ((min_le_left ..).trans (min_le_left ..))
  have hs_em_in : |s| ≤ r_em_in := by
    rw [abs_of_pos hs]; exact hs_lt.le.trans ((min_le_left ..).trans (min_le_right ..))
  have hs_ep_out : |s| ≤ r_ep_out := by
    rw [abs_of_pos hs]; exact hs_lt.le.trans ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hs_em_out : |s| ≤ r_em_out := by
    rw [abs_of_pos hs]; exact hs_lt.le.trans ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hs_le1 : s ≤ 1 := hs_lt.le.trans ((min_le_right ..).trans (min_le_right ..))
  have hs2_pos : 0 < s^2 := sq_pos_of_pos hs
  have h01 : (0 : ℝ) ≤ ρ₀ * s^2 := by positivity
  have h12 : ρ₀ * s^2 ≤ s^2 := by nlinarith
  have h23 : s^2 ≤ 2 * s^2 := by linarith
  have h3pi : 2 * s^2 ≤ π := by
    have := Real.pi_gt_three
    have : s^2 ≤ 1 := by nlinarith
    linarith
  -- Segment 2 (`[ρ₀ s², s²]`)
  have he2_p : BoundOn (fun r => diff (P.edge 1 τ (-1)) s (√(1 - r / s^2))) (ρ₀ * s^2) (s^2)
      (K_edge * s) (K_edge * s) := by
    have hsq := BoundOn.of_sqrt hb_in_pos (f := diff (P.edge 1 τ (-1)) s)
      (B := (C_ep_in : ℝ) * s) (D := (C_ep_in : ℝ) * s)
      (fun v hv => by simpa [abs_of_pos hs] using h_ep_in s hs_ep_in v hv)
    rw [hb_in_sq] at hsq
    have h1 : -(1 / s^2) * s^2 + 1 = 0 := by field_simp [hs2_pos.ne']; ring
    have h2 : -(1 / s^2) * (ρ₀ * s^2) + 1 = 1 - ρ₀ := by field_simp [hs2_pos.ne']; ring
    have hsq' : BoundOn (fun u => diff (P.edge 1 τ (-1)) s √u)
        (-(1 / s^2) * s^2 + 1) (-(1 / s^2) * (ρ₀ * s^2) + 1)
        ((C_ep_in : ℝ) * s) ((C_ep_in : ℝ) * s * b_in) := by
      rwa [h1, h2]
    have haff := hsq'.comp_affine_neg (a := ρ₀ * s^2) (b := s^2) (α := -(1 / s^2)) (β := 1) h12
      (neg_lt_zero.mpr (by positivity))
    have hle : (C_ep_in : ℝ) ≤ K_edge := (le_max_left ..).trans (le_max_left ..)
    refine (haff.congr_Icc h12 (fun r _ => by congr 2; ring)).mono_bounds
      (mul_le_mul_of_nonneg_right hle hs.le) ?_
    calc (C_ep_in : ℝ) * s * b_in ≤ K_edge * s * 1 := by gcongr
      _ = K_edge * s := mul_one _
  have he2_m : BoundOn (fun r => diff (P.edge (-1) τ (-1)) s (√(1 - r / s^2))) (ρ₀ * s^2) (s^2)
      (K_edge * s) (K_edge * s) := by
    have hsq := BoundOn.of_sqrt hb_in_pos (f := diff (P.edge (-1) τ (-1)) s)
      (B := (C_em_in : ℝ) * s) (D := (C_em_in : ℝ) * s)
      (fun v hv => by simpa [abs_of_pos hs] using h_em_in s hs_em_in v hv)
    rw [hb_in_sq] at hsq
    have h1 : -(1 / s^2) * s^2 + 1 = 0 := by field_simp [hs2_pos.ne']; ring
    have h2 : -(1 / s^2) * (ρ₀ * s^2) + 1 = 1 - ρ₀ := by field_simp [hs2_pos.ne']; ring
    have hsq' : BoundOn (fun u => diff (P.edge (-1) τ (-1)) s √u)
        (-(1 / s^2) * s^2 + 1) (-(1 / s^2) * (ρ₀ * s^2) + 1)
        ((C_em_in : ℝ) * s) ((C_em_in : ℝ) * s * b_in) := by
      rwa [h1, h2]
    have haff := hsq'.comp_affine_neg (a := ρ₀ * s^2) (b := s^2) (α := -(1 / s^2)) (β := 1) h12
      (neg_lt_zero.mpr (by positivity))
    have hle : (C_em_in : ℝ) ≤ K_edge := (le_max_right ..).trans (le_max_left ..)
    refine (haff.congr_Icc h12 (fun r _ => by congr 2; ring)).mono_bounds
      (mul_le_mul_of_nonneg_right hle hs.le) ?_
    calc (C_em_in : ℝ) * s * b_in ≤ K_edge * s * 1 := by gcongr
      _ = K_edge * s := mul_one _
  -- Segment 3 (`[s², 2s²]`)
  have he3_p : BoundOn (fun r => diff (P.edge 1 τ 1) s (√(r / s^2 - 1))) (s^2) (2 * s^2)
      (K_edge * s) (K_edge * s) := by
    have hsq := BoundOn.of_sqrt zero_le_one (f := diff (P.edge 1 τ 1) s)
      (B := (C_ep_out : ℝ) * s) (D := (C_ep_out : ℝ) * s)
      (fun v hv => by simpa [abs_of_pos hs] using h_ep_out s hs_ep_out v hv)
    have h1 : (1 / s^2) * s^2 + (-1) = 0 := by field_simp [hs2_pos.ne']; ring
    have h2 : (1 / s^2) * (2 * s^2) + (-1) = (1 : ℝ)^2 := by field_simp [hs2_pos.ne']; ring
    have hsq' : BoundOn (fun u => diff (P.edge 1 τ 1) s √u)
        ((1 / s^2) * s^2 + (-1)) ((1 / s^2) * (2 * s^2) + (-1))
        ((C_ep_out : ℝ) * s) ((C_ep_out : ℝ) * s * 1) := by
      rwa [h1, h2]
    have haff := hsq'.comp_affine_pos (a := s^2) (b := 2 * s^2) (α := 1 / s^2) (β := -1) h23
      (by positivity)
    have hle : (C_ep_out : ℝ) ≤ K_edge := (le_max_left ..).trans (le_max_right ..)
    refine (haff.congr_Icc h23 (fun r _ => by congr 2; ring)).mono_bounds
      (mul_le_mul_of_nonneg_right hle hs.le) ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hle hs.le
  have he3_m : BoundOn (fun r => diff (P.edge (-1) τ 1) s (√(r / s^2 - 1))) (s^2) (2 * s^2)
      (K_edge * s) (K_edge * s) := by
    have hsq := BoundOn.of_sqrt zero_le_one (f := diff (P.edge (-1) τ 1) s)
      (B := (C_em_out : ℝ) * s) (D := (C_em_out : ℝ) * s)
      (fun v hv => by simpa [abs_of_pos hs] using h_em_out s hs_em_out v hv)
    have h1 : (1 / s^2) * s^2 + (-1) = 0 := by field_simp [hs2_pos.ne']; ring
    have h2 : (1 / s^2) * (2 * s^2) + (-1) = (1 : ℝ)^2 := by field_simp [hs2_pos.ne']; ring
    have hsq' : BoundOn (fun u => diff (P.edge (-1) τ 1) s √u)
        ((1 / s^2) * s^2 + (-1)) ((1 / s^2) * (2 * s^2) + (-1))
        ((C_em_out : ℝ) * s) ((C_em_out : ℝ) * s * 1) := by
      rwa [h1, h2]
    have haff := hsq'.comp_affine_pos (a := s^2) (b := 2 * s^2) (α := 1 / s^2) (β := -1) h23
      (by positivity)
    have hle : (C_em_out : ℝ) ≤ K_edge := (le_max_right ..).trans (le_max_right ..)
    refine (haff.congr_Icc h23 (fun r _ => by congr 2; ring)).mono_bounds
      (mul_le_mul_of_nonneg_right hle hs.le) ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_right hle hs.le
  have hbp : K_edge * s + C_cr * s + C_tl * s ≤ C_half * s := by
    unfold C_half; nlinarith [show 0 ≤ C_pa * s by positivity]
  have hbm : K_edge * s + C_pa * s + C_cr * s + C_tl * s ≤ C_half * s := by
    unfold C_half; linarith
  have hs2_p := (((he2_p.sub h12 (hcr h01 h12 h23)).sub h12 (htl h01 h12 (h23.trans h3pi))).congr_Icc h12
    (fun r hr => (h_iei τ hτ r hr).1)).mono_bounds hbp hbp |>.toIntBound
  have hs2_m := ((((he2_m.sub h12 (hpa le_rfl h12 h23)).sub h12 (hcr h01 h12 h23)).sub h12
    (htl h01 h12 (h23.trans h3pi))).congr_Icc h12
    (fun r hr => (h_iei τ hτ r hr).2)).mono_bounds hbm hbm |>.toIntBound
  have hs3_p := (((he3_p.sub h23 (hcr hs2_pos.le h23 le_rfl)).sub h23 (htl hs2_pos.le h23 h3pi)).congr_Icc h23
    (fun r hr => (h_ieo τ hτ r hr).1)).mono_bounds hbp hbp |>.toIntBound
  have hs3_m := ((((he3_m.sub h23 (hpa h12 h23 le_rfl)).sub h23 (hcr hs2_pos.le h23 le_rfl)).sub h23
    (htl hs2_pos.le h23 h3pi)).congr_Icc h23
    (fun r hr => (h_ieo τ hτ r hr).2)).mono_bounds hbm hbm |>.toIntBound
  have hmax : max (C_half * s) (C_half * s) ≤ C * s := by
    rw [max_self]; unfold C; nlinarith [show 0 ≤ C_half * s by positivity]
  have hsum : C_half * s + C_half * s = C * s := by unfold C; ring
  exact ⟨(hs2_p.trans h12 h23 hs3_p).mono_bounds hmax (le_of_eq hsum),
    (hs2_m.trans h12 h23 hs3_m).mono_bounds hmax (le_of_eq hsum)⟩

/-! ### Segment 4: `[2 s², t₀]` (middle region) -/

private lemma seg4_bounds {P : Channels} {Z : P.Root} {S : Separated}
    (A : CircleAtlas P Z S) {τ : ℝ} (hτ : |τ| = 1) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ < π ∧ 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      2 * s^2 ≤ t₀ ∧
      IntBound (fun r => A.Eplus s (τ * r)) (2 * s^2) t₀ (C * s) (C * s) ∧
      IntBound (fun r => A.Eminus s (τ * r)) (2 * s^2) t₀ (C * s) (C * s) := by
  obtain ⟨r_mid, C_mid, hr_mid, hC_mid, h_mid⟩ := P.middle τ
  obtain ⟨r_mi, C_mi, hr_mi, hC_mi, h_mi⟩ := P.middle_integral τ
  obtain ⟨r_tube, hr_tube, h_tube⟩ := tube isCompact_Icc (P.J_smooth τ)
  obtain ⟨C_pf, hC_pf, h_pf⟩ := pole_far_bound Z hτ
  obtain ⟨C_tl, hC_tl, h_tl⟩ := tail_bound P hτ
  let t₀ : ℝ := min (min (A.t_chart / 2) (π / 2))
    (min (min (r_mid^2 / 2) (r_mi^2 / 2)) (r_tube^2 / 2))
  have ht₀_pos : 0 < t₀ := by positivity [A.ht_pos, Real.pi_pos, hr_mid, hr_mi, hr_tube]
  have ht₀_le_chart : t₀ ≤ A.t_chart :=
    (min_le_left ..).trans ((min_le_left ..).trans (by linarith [A.ht_pos]))
  have ht₀_le_pi2 : t₀ ≤ π / 2 := (min_le_left ..).trans (min_le_right ..)
  have ht₀_lt_pi : t₀ < π := by linarith [Real.pi_pos]
  have ht₀_sqrt_mid : √t₀ ≤ r_mid := by
    have h1 : t₀ ≤ r_mid^2 :=
      (min_le_right ..).trans ((min_le_left ..).trans ((min_le_left ..).trans (by nlinarith)))
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hr_mid.le)
  have ht₀_sqrt_mi : √t₀ ≤ r_mi := by
    have h1 : t₀ ≤ r_mi^2 :=
      (min_le_right ..).trans ((min_le_left ..).trans ((min_le_right ..).trans (by nlinarith)))
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hr_mi.le)
  have ht₀_sqrt_tube : √t₀ ≤ r_tube := by
    have h1 : t₀ ≤ r_tube^2 := (min_le_right ..).trans ((min_le_right ..).trans (by nlinarith))
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hr_tube.le)
  let C : ℝ := max (C_mid / √2) C_mi + C_pf + C_tl
  refine ⟨t₀, C, ht₀_pos, ht₀_lt_pi, by positivity, ?_⟩
  filter_upwards [A.middle_chart, h_pf, h_tl,
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr (by positivity : 0 < t₀ / 4))),
    self_mem_nhdsWithin] with s h_mc hpf htl hs_lt hs
  change 0 < s at hs
  have hs2_pos : 0 < s^2 := sq_pos_of_pos hs
  have h34 : 2 * s^2 ≤ t₀ := by
    have h1 : s < √(t₀ / 4) := hs_lt
    have h2 : s^2 < t₀ / 4 := by
      have := sq_lt_sq' (by linarith) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  have hmid_on : ∀ e : ℝ, |e| = s^2 →
      BoundOn (mid (P.J τ) e) (2 * s^2) t₀ (max (C_mid / √2) C_mi * s) (max (C_mid / √2) C_mi * s) := by
    intro e he
    have he_pos : 0 < |e| := by rw [he]; exact hs2_pos
    obtain ⟨hmi_int, hmi_val⟩ := h_mi e t₀ he_pos (by rw [he]; exact h34) ht₀_sqrt_mi
    rw [he, Real.sqrt_sq hs.le] at hmi_val
    rw [he] at hmi_int
    refine ⟨⟨?_, hmi_int.norm, hmi_val.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le)⟩, ?_⟩
    · intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
      have hrt : √r ≤ r_mid := (Real.sqrt_le_sqrt hr.2).trans ht₀_sqrt_mid
      have hval := (h_mid e r hr0 (by rw [he]; exact hr.1) hrt).1
      rw [he] at hval
      have hsqrt_ge : √2 * s ≤ √r := by
        have h1 : √(2 * s^2) ≤ √r := Real.sqrt_le_sqrt hr.1
        rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le] at h1
      calc ‖mid (P.J τ) e r‖ ≤ C_mid * s^2 / √r := hval
        _ ≤ C_mid * s^2 / (√2 * s) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
        _ = (C_mid / √2) * s := by field_simp [hs.ne']
        _ ≤ max (C_mid / √2) C_mi * s := mul_le_mul_of_nonneg_right (le_max_left ..) hs.le
    · intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1.le
      have hsr : √r ≤ r_tube := (Real.sqrt_le_sqrt hr.2.le).trans ht₀_sqrt_tube
      have hz : |e / r| ≤ 1 / 2 := by
        rw [abs_div, he, abs_of_pos hr0, div_le_iff₀ hr0]; linarith [hr.1]
      have hp1 : (√r, e / r) ∈ Icc (-r_tube) r_tube ×ˢ Icc (-(1/2) : ℝ) (1/2) :=
        ⟨⟨by linarith [Real.sqrt_nonneg r], hsr⟩, abs_le.mp hz⟩
      have hp2 : (0, e / r) ∈ Icc (-r_tube) r_tube ×ˢ Icc (-(1/2) : ℝ) (1/2) :=
        ⟨⟨by linarith [hr_tube], hr_tube.le⟩, abs_le.mp hz⟩
      have hp3 : (√r, 0) ∈ Icc (-r_tube) r_tube ×ˢ Icc (-(1/2) : ℝ) (1/2) :=
        ⟨⟨by linarith [Real.sqrt_nonneg r], hsr⟩, by norm_num⟩
      have d1 := ((h_tube _ hp1).differentiableAt (by decide)).hasFDerivAt
      have d2 := ((h_tube _ hp2).differentiableAt (by decide)).hasFDerivAt
      have d3 := ((h_tube _ hp3).differentiableAt (by decide)).hasFDerivAt
      have hsq := Real.hasDerivAt_sqrt hr0.ne'
      have hdv : HasDerivAt (fun x : ℝ => e / x) (-e / r^2) r := by
        simpa [Pi.div_def] using (hasDerivAt_const r e).div (hasDerivAt_id' r) hr0.ne'
      have hc0 := hasDerivAt_const r (0 : ℝ)
      exact (((d1.comp_hasDerivAt_of_eq r (hsq.prodMk hdv) rfl).sub
        (d2.comp_hasDerivAt_of_eq r (hc0.prodMk hdv) rfl)).sub
        ((d3.comp_hasDerivAt_of_eq r (hsq.prodMk hc0) rfl).sub
          (hasDerivAt_const r (P.J τ (0, 0))))).differentiableAt
  have hbp : max (C_mid / √2) C_mi * s + C_tl * s ≤ C * s := by
    unfold C; nlinarith [show 0 ≤ C_pf * s by positivity]
  have hbm : max (C_mid / √2) C_mi * s + C_pf * s + C_tl * s ≤ C * s := by
    unfold C; linarith
  have hp := ((hmid_on (s^2) (abs_of_nonneg (sq_nonneg s))).sub h34
    (htl (by positivity) h34 ht₀_lt_pi.le)).congr_Icc h34
    (fun r hr => (h_mc τ hτ r ⟨hr.1, hr.2.trans ht₀_le_chart⟩).1)
  have hm := (((hmid_on (-(s^2)) (by rw [abs_neg, abs_of_nonneg (sq_nonneg s)])).sub h34
    (hpf le_rfl h34 ht₀_lt_pi.le)).sub h34
    (htl (by positivity) h34 ht₀_lt_pi.le)).congr_Icc h34
    (fun r hr => (h_mc τ hτ r ⟨hr.1, hr.2.trans ht₀_le_chart⟩).2)
  exact ⟨h34, (hp.mono_bounds hbp hbp).toIntBound, (hm.mono_bounds hbm hbm).toIntBound⟩

/-! ### Segment 5: `[t₀, π]` (away region) -/

private lemma seg5_bounds {P : Channels} {Z : P.Root} {S : Separated}
    (A : CircleAtlas P Z S) {t₀ τ : ℝ} (ht₀ : 0 < t₀) (htpi : t₀ < π) (hτ : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      IntBound (fun r => A.Eplus s (τ * r)) t₀ π (C * s) (C * s) ∧
      IntBound (fun r => A.Eminus s (τ * r)) t₀ π (C * s) (C * s) := by
  obtain ⟨r_aw, C_aw, hr_aw, h_aw⟩ := S.away ht₀ hτ
  obtain ⟨r_ca, C_ca, hr_ca, hC_ca, h_ca⟩ := Periodization.center_away ht₀ hτ
  obtain ⟨C_pf, hC_pf, h_pf⟩ := pole_far_bound Z hτ
  obtain ⟨C_tl, hC_tl, h_tl⟩ := tail_bound P hτ
  have hτ_ne : τ ≠ 0 := abs_pos.mp (by linarith)
  have hpi_t0 : 0 ≤ π - t₀ := by linarith
  let K_aw : ℝ := ((C_aw : ℝ) + ‖P.o‖ * C_ca) * (1 + (π - t₀))
  let K_pm : ℝ := ‖Z.r 0‖ * (1 / t₀ + (π - t₀) / t₀^2)
  let C : ℝ := K_aw + C_pf + K_pm + C_tl
  refine ⟨C, by positivity, ?_⟩
  let s_lim : ℝ := min (min (√r_aw) (√r_ca)) (min (√(t₀ / 4)) 1)
  have hs_lim : 0 < s_lim := by positivity
  filter_upwards [A.away_chart t₀ ht₀ htpi, h_pf, h_tl,
    nhdsWithin_le_nhds (Iio_mem_nhds hs_lim), self_mem_nhdsWithin] with
    s h_ac hpf htl hs_lt hs
  change 0 < s at hs
  change s < s_lim at hs_lt
  have hs2_le_aw : |s^2| ≤ r_aw := by
    rw [abs_of_nonneg (sq_nonneg s)]
    have h1 : s ≤ √r_aw := hs_lt.le.trans ((min_le_left ..).trans (min_le_left ..))
    have := sq_le_sq' (by linarith) h1
    rwa [Real.sq_sqrt hr_aw.le] at this
  have hs2_le_ca : |s^2| ≤ r_ca := by
    rw [abs_of_nonneg (sq_nonneg s)]
    have h1 : s ≤ √r_ca := hs_lt.le.trans ((min_le_left ..).trans (min_le_right ..))
    have := sq_le_sq' (by linarith) h1
    rwa [Real.sq_sqrt hr_ca.le] at this
  have h34 : 2 * s^2 ≤ t₀ := by
    have h1 : s < √(t₀ / 4) := hs_lt.trans_le ((min_le_right ..).trans (min_le_left ..))
    have h2 : s^2 < t₀ / 4 := by
      have := sq_lt_sq' (by linarith) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  have hs_le1 : s ≤ 1 := hs_lt.le.trans ((min_le_right ..).trans (min_le_right ..))
  have hs2_le_s : s^2 ≤ s := by nlinarith
  have h45 : t₀ ≤ π := htpi.le
  have haw_on : ∀ e : ℝ, |e| = s^2 →
      BoundOn (diff (S.quotientAt τ) e) t₀ π ((C_aw : ℝ) * s) ((C_aw : ℝ) * (π - t₀) * s) := by
    intro e he
    have haw_e := h_aw e (by rw [he, ← abs_of_nonneg (sq_nonneg s)]; exact hs2_le_aw)
    have hb : BoundOn (diff (S.quotientAt τ) e) t₀ π ((C_aw : ℝ) * s^2) ((C_aw : ℝ) * s^2 * (π - t₀)) :=
      BoundOn.of_C1 h45
        (fun r hr => (haw_e r (Ioo_subset_Icc_self hr)).1)
        (fun r hr => by simpa only [he] using (haw_e r hr).2.1)
        (fun r hr => by simpa only [he] using (haw_e r (Ioo_subset_Icc_self hr)).2.2)
    refine hb.mono_bounds ?_ ?_
    · exact mul_le_mul_of_nonneg_left hs2_le_s (NNReal.coe_nonneg C_aw)
    · have : (C_aw : ℝ) * s^2 * (π - t₀) = (C_aw : ℝ) * (π - t₀) * s^2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hs2_le_s (by positivity)
  have hca_on : BoundOn (fun r => Periodization.tailShape (s^2 / (τ * r))) t₀ π
      (C_ca * s) (C_ca * (π - t₀) * s) := by
    have hca_e := h_ca (s^2) hs2_le_ca
    have hb := BoundOn.of_C1 h45
      (fun r hr => (hca_e r (Ioo_subset_Icc_self hr)).1)
      (fun r hr => by simpa [abs_of_nonneg (sq_nonneg s)] using (hca_e r hr).2.1)
      (fun r hr => by simpa [abs_of_nonneg (sq_nonneg s)] using (hca_e r (Ioo_subset_Icc_self hr)).2.2)
    refine hb.mono_bounds (mul_le_mul_of_nonneg_left hs2_le_s hC_ca) ?_
    have : C_ca * s^2 * (π - t₀) = C_ca * (π - t₀) * s^2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hs2_le_s (by positivity)
  have hpole_main : BoundOn (fun r => Z.r 0 * (s : ℂ)^2 / ((τ * r : ℝ) : ℂ)) t₀ π
      (K_pm * s) (K_pm * s) := by
    have hb : BoundOn (fun r => Z.r 0 * (s : ℂ)^2 / ((τ * r : ℝ) : ℂ)) t₀ π
        (‖Z.r 0‖ * s^2 / t₀) ((‖Z.r 0‖ * s^2 / t₀^2) * (π - t₀)) := by
      apply BoundOn.of_C1 h45
      · intro r hr
        have hr0 : 0 < r := ht₀.trans hr.1
        have hden : HasDerivAt (fun x : ℝ => ((τ * x : ℝ) : ℂ)) (τ : ℂ) r := by
          have h1 : HasDerivAt (fun x : ℝ => τ * x) τ r := by
            simpa using (hasDerivAt_id' r).const_mul τ
          simpa using h1.ofReal_comp
        exact ((hasDerivAt_const r (Z.r 0 * (s : ℂ)^2)).div hden
          (ofReal_ne_zero.mpr (mul_ne_zero hτ_ne hr0.ne'))).differentiableAt
      · intro r hr
        have hr0 : 0 < r := ht₀.trans_le hr.1
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_mul, hτ, one_mul,
          abs_of_pos hr0]
        exact div_le_div_of_nonneg_left (by positivity) ht₀ hr.1
      · intro r hr
        have hr0 : 0 < r := ht₀.trans hr.1
        have hden : HasDerivAt (fun x : ℝ => ((τ * x : ℝ) : ℂ)) (τ : ℂ) r := by
          have h1 : HasDerivAt (fun x : ℝ => τ * x) τ r := by
            simpa using (hasDerivAt_id' r).const_mul τ
          simpa using h1.ofReal_comp
        have hd := (hasDerivAt_const r (Z.r 0 * (s : ℂ)^2)).div hden
          (ofReal_ne_zero.mpr (mul_ne_zero hτ_ne hr0.ne'))
        change ‖deriv ((fun _ : ℝ => Z.r 0 * (s : ℂ)^2) / fun x : ℝ => ((τ * x : ℝ) : ℂ)) r‖ ≤ _
        rw [hd.deriv, zero_mul, zero_sub, norm_div, norm_neg, norm_mul, norm_mul, norm_pow,
          norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs,
          abs_mul, hτ, one_mul, mul_one, abs_of_pos hr0]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht₀)
          (sq_le_sq' (by linarith) hr.1.le)
    refine hb.mono_bounds ?_ ?_
    · calc ‖Z.r 0‖ * s^2 / t₀ = ‖Z.r 0‖ * (1 / t₀) * s^2 := by ring
        _ ≤ ‖Z.r 0‖ * (1 / t₀) * s := mul_le_mul_of_nonneg_left hs2_le_s (by positivity)
        _ ≤ K_pm * s := by
            unfold K_pm
            have : 0 ≤ ‖Z.r 0‖ * ((π - t₀) / t₀^2) * s := by positivity
            linarith
    · calc (‖Z.r 0‖ * s^2 / t₀^2) * (π - t₀) = ‖Z.r 0‖ * ((π - t₀) / t₀^2) * s^2 := by ring
        _ ≤ ‖Z.r 0‖ * ((π - t₀) / t₀^2) * s := mul_le_mul_of_nonneg_left hs2_le_s (by positivity)
        _ ≤ K_pm * s := by
            unfold K_pm
            have : 0 ≤ ‖Z.r 0‖ * (1 / t₀) * s := by positivity
            linarith
  have h1p := haw_on (s^2) (abs_of_nonneg (sq_nonneg s))
  have h1m := haw_on (-(s^2)) (by rw [abs_neg, abs_of_nonneg (sq_nonneg s)])
  have hca_o := hca_on.const_mul h45 P.o
  have htl5 := htl ht₀.le h45 le_rfl
  have hpf5 := hpf h34 h45 le_rfl
  have hcomb_p := ((h1p.sub h45 hca_o).sub h45 htl5).congr_Icc
    (f := fun r => A.Eplus s (τ * r)) h45 (fun r hr => by rw [(h_ac τ hτ r hr).1]; ring)
  have hcomb_m := ((((h1m.sub h45 hpf5).sub h45 hpole_main).sub h45 hca_o).sub h45 htl5).congr_Icc
    (f := fun r => A.Eminus s (τ * r)) h45 (fun r hr => by rw [(h_ac τ hτ r hr).2]; ring)
  have hka1 : ((C_aw : ℝ) * s + ‖P.o‖ * (C_ca * s)) ≤ K_aw * s := by
    unfold K_aw
    have : 0 ≤ ((C_aw : ℝ) + ‖P.o‖ * C_ca) * (π - t₀) * s := by positivity
    linarith
  have hka2 : ((C_aw : ℝ) * (π - t₀) * s + ‖P.o‖ * (C_ca * (π - t₀) * s)) ≤ K_aw * s := by
    unfold K_aw
    have : 0 ≤ ((C_aw : ℝ) + ‖P.o‖ * C_ca) * s := by positivity
    linarith
  have hC1 : K_aw * s + C_tl * s ≤ C * s := by
    unfold C
    have : 0 ≤ (C_pf + K_pm) * s := by positivity
    linarith
  have hC2 : K_aw * s + C_pf * s + K_pm * s + C_tl * s = C * s := by unfold C; ring
  exact ⟨
    (hcomb_p.mono_bounds (by linarith) (by linarith)).toIntBound,
    (hcomb_m.mono_bounds (by linarith) (by linarith)).toIntBound⟩

/-! ### Half-circle assembly on `[0, π]` and full-circle Lemma 3 on `[-π, π]` -/

private lemma half_circle_bounds {P : Channels} {Z : P.Root} {S : Separated}
    (A : CircleAtlas P Z S) {τ : ℝ} (hτ : |τ| = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      IntBound (fun r => A.Eplus s (τ * r)) 0 π (C * s) (C * s) ∧
      IntBound (fun r => A.Eminus s (τ * r)) 0 π (C * s) (C * s) := by
  obtain ⟨ρ₀, C₁, hρ₀, hρ₁, hC₁, h1⟩ := seg1_bounds A hτ
  obtain ⟨C₂, hC₂, h2⟩ := seg23_bounds A hρ₀ hρ₁ hτ
  obtain ⟨t₀, C₄, ht₀, htpi, hC₄, h4⟩ := seg4_bounds A hτ
  obtain ⟨C₅, hC₅, h5⟩ := seg5_bounds A ht₀ htpi hτ
  let C : ℝ := C₁ + C₂ + C₄ + C₅
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [h1, h2, h4, h5, self_mem_nhdsWithin] with s ⟨h1p, h1m⟩ ⟨h2p, h2m⟩ ⟨h34, h4p, h4m⟩ ⟨h5p, h5m⟩ hs
  change 0 < s at hs
  have h01 : (0 : ℝ) ≤ ρ₀ * s^2 := by positivity
  have h13 : ρ₀ * s^2 ≤ 2 * s^2 := by nlinarith [sq_nonneg s]
  have h45 : t₀ ≤ π := htpi.le
  have hp := ((h1p.trans h01 h13 h2p).trans (h01.trans h13) h34 h4p).trans
    ((h01.trans h13).trans h34) h45 h5p
  have hm := ((h1m.trans h01 h13 h2m).trans (h01.trans h13) h34 h4m).trans
    ((h01.trans h13).trans h34) h45 h5m
  have hmax : max (max (max (C₁ * s) (C₂ * s)) (C₄ * s)) (C₅ * s) ≤ C * s := by
    simp only [max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (unfold C; nlinarith)
  have hadd : C₁ * s + C₂ * s + C₄ * s + C₅ * s = C * s := by unfold C; ring
  exact ⟨hp.mono_bounds hmax (le_of_eq hadd), hm.mono_bounds hmax (le_of_eq hadd)⟩

/-- Full-circle Lemma 3 (Eq. (13)): `‖E_±‖_∞ + ‖E_±'‖_1 = O(η)` on `[-π, π]`. -/
theorem lemma3 {P : Channels} {Z : P.Root} {S : Separated} (A : CircleAtlas P Z S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Icc (-π) π, ‖A.Eplus s t‖ ≤ C * s) ∧
      (∀ t ∈ Icc (-π) π, ‖A.Eminus s t‖ ≤ C * s) ∧
      IntervalIntegrable (fun t => ‖deriv (A.Eplus s) t‖) volume (-π) π ∧
      IntervalIntegrable (fun t => ‖deriv (A.Eminus s) t‖) volume (-π) π ∧
      (∫ t in (-π)..π, ‖deriv (A.Eplus s) t‖) ≤ C * s ∧
      (∫ t in (-π)..π, ‖deriv (A.Eminus s) t‖) ≤ C * s := by
  obtain ⟨Cp, hCp, hp⟩ := half_circle_bounds A (τ := 1) (by norm_num)
  obtain ⟨Cm, hCm, hm⟩ := half_circle_bounds A (τ := -1) (by norm_num)
  refine ⟨Cp + Cm, by positivity, ?_⟩
  filter_upwards [hp, hm, self_mem_nhdsWithin] with s ⟨hpp, hpm⟩ ⟨hmp, hmm⟩ hs
  change 0 < s at hs
  have hpp' : IntBound (A.Eplus s) 0 π (Cp * s) (Cp * s) := by simpa only [one_mul] using hpp
  have hpm' : IntBound (A.Eminus s) 0 π (Cp * s) (Cp * s) := by simpa only [one_mul] using hpm
  have hmp' : IntBound (A.Eplus s) (-π) 0 (Cm * s) (Cm * s) :=
    IntBound.reflect Real.pi_pos.le (by simpa only [neg_one_mul] using hmp)
  have hmm' : IntBound (A.Eminus s) (-π) 0 (Cm * s) (Cm * s) :=
    IntBound.reflect Real.pi_pos.le (by simpa only [neg_one_mul] using hmm)
  have hfull_p := hmp'.trans (by linarith [Real.pi_pos]) Real.pi_pos.le hpp'
  have hfull_m := hmm'.trans (by linarith [Real.pi_pos]) Real.pi_pos.le hpm'
  have hmax : max (Cm * s) (Cp * s) ≤ (Cp + Cm) * s := by
    rw [max_le_iff]; constructor <;> nlinarith
  have hadd : Cm * s + Cp * s = (Cp + Cm) * s := by ring
  refine ⟨
    fun t ht => (hfull_p.sup t ht).trans hmax,
    fun t ht => (hfull_m.sup t ht).trans hmax,
    hfull_p.int,
    hfull_m.int,
    hfull_p.val.trans_eq hadd,
    hfull_m.val.trans_eq hadd⟩

end QD
