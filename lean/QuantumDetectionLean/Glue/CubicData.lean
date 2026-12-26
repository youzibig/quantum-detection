module
public import QuantumDetectionLean.Glue.OuterDerivative
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

namespace Peak
open LargeL


open MeasureTheory

lemma fourier {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (he : e < π) (k : ℤ) :
    circFourierCoeff (F L e) k = modes (amp 1 L (-e)) (-k) := by
  have hh := boundary_coeff 1 hL (e := -e) (by rw [threshold_one]; linarith) (-k)
  rw [fourierCoeffNeg_eq_fourierCoeffOn,neg_neg] at hh
  exact hh

lemma trunc {L : ℕ} (hL : 1 ≤ L) {e : ℝ} (he : e < π) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖circFourierCoeff (F L e) (-((n+1:ℕ):ℤ))‖^2) =
      probabilityAt (π-e) L N := by
  apply Finset.sum_congr rfl
  intro n _
  rw [fourier hL he,neg_neg,modes,ite_eq_left (by omega),Int.toNat_natCast,amp_norm,
    threshold_one,sub_eq_add_neg]

theorem cubic {v : ℝ} (hv : 0 < v) :
    ∃ d : CubicHorizonData v, ∀ᶠ L in atTop,
      d.P_inf_seq L = base (thresholdParam v L) ∧
      ∀ N, d.P_L_trunc L N = probabilityAt (thresholdParam v L) L N := by
  obtain ⟨r₀,C,hr₀,hC,h⟩ := derivative
  obtain ⟨r,d,hr,hr',hr'',hf,hd⟩ := data hv hr₀
  let G := fun L => d.peak.F_minus L (peakEps v L)
  refine ⟨{
    toFirstThresholdData := d
    P_L_trunc := fun L N => ∑ n ∈ Finset.range N,
      ‖circFourierCoeff (G L) (-((n+1:ℕ):ℤ))‖^2
    P_L_trunc_eq := fun _ _ _ _ => rfl
    F_minus_deriv := fun L e => deriv (d.peak.F_minus L e)
    F_deriv_measurable := fun _ _ => measurable_deriv _
    Cd := C
    hCd := hC
    F_periodic_ends := ?_
    F_memLp := ?_
    causal_fourier := ?_
    F_hasDeriv_outer := ?_
    F_deriv_bound := ?_
    },?_⟩
  · intro L hL he
    rw [hf]
    unfold family
    split
    · rename_i h1
      exact ends 1 hL (e := -peakEps v L) (by rw [threshold_one]; linarith)
        (by rwa [abs_neg,abs_of_pos h1.2.1])
    rfl
  · intro L hL he
    rw [hf]
    unfold family
    split
    · exact boundary_L2 1 hL (e := -peakEps v L) (by rw [threshold_one]; linarith)
    exact MemLp.zero
  · intro L hL he k hk
    rw [hf]
    unfold family
    split
    · rw [fourier hL he k,modes]
      split
      · have hk' : k = 0 := by omega
        simp [hk',amp,phi,firstAmp]
      rfl
    simp [circFourierCoeff,AddCircle.fourierCoeffOn_eq_integral]
  · intro L hL he t ht hu
    rw [hf]
    unfold family
    split
    · rename_i h1
      exact (h L _ _ hL h1.2.1 (h1.2.2.trans hr'') (abs_le.mpr ht)
        (by linarith [h1.2.1])).1.hasDerivAt
    simp
  · intro L hL he t ht hu
    rw [hf]
    unfold family
    split
    · rename_i h1
      exact (h L _ _ hL h1.2.1 (h1.2.2.trans hr'') (abs_le.mpr ht)
        (by linarith [h1.2.1])).2 hu
    rw [deriv_zero,Pi.zero_apply,norm_zero]; positivity
  filter_upwards [hd,eventually_valid hv hr] with L hl hh
  refine ⟨hl.2,fun N => ?_⟩
  dsimp only [G]
  rw [hf,family,ite_eq_left hh]
  exact trunc hh.1 (by linarith [hh.2.2,Real.pi_pos]) N
