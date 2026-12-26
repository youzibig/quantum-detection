module
public import QuantumDetectionLean.Glue.Early
@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

variable {P : Channels} (Z : P.Root)

lemma even_deriv (ho : Even P.L) : HasDerivAt Z.r (P.H/(I*P.c)) 0 := by
  have he : P.σ = 1 := ho.neg_one_pow
  have hu : HasDerivAt (fun u : ℂ => P.N (u,0)) (I*P.c) 0 := by
    simpa [N,D,b,he] using P.du
  have hs : HasDerivAt (fun s : ℂ => P.N (0,s)) (P.Nreg (P.A,0)) 0 := by
    have ha := ((P.an.comp_of_eq P.coordinates P.co_zero).comp_of_eq
      (analyticAt_const.prod analyticAt_id) (show ((0:ℂ),(0:ℂ)) = 0 from rfl))
    simpa [Function.comp_def,N,he,coords,Pi.mul_def] using
      (hasDerivAt_id' (0:ℂ)).mul ha.differentiableAt.hasDerivAt
  have h := P.analyticN.differentiableAt.hasFDerivAt
  have a : fderiv ℂ P.N 0 (1,0) = I*P.c :=
    (h.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))) rfl).unique hu
  have b : fderiv ℂ P.N 0 (0,1) = P.Nreg (P.A,0) :=
    (h.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' _)) rfl).unique hs
  have hn := h.comp_hasDerivAt_of_eq 0 (Z.dz.prodMk (hasDerivAt_id' _)) (by simp [Z.z0]; rfl)
  have heq : fderiv ℂ P.N 0 (I*P.lam,1) = P.H := by
    rw [show (I*P.lam,(1:ℂ)) = (I*P.lam) • ((1,0):Pair) + ((0,1):Pair) by ext <;> simp,
      map_add,map_smul,a,b,smul_eq_mul,← P.n0 ho,lam,ofReal_div]
    have := P.cn
    field_simp
    linear_combination P.R*I_sq
  rw [heq] at hn
  have hd := (Z.d1smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Z.dz.prodMk (hasDerivAt_id' _)) (by simp [Z.z0]; rfl)
  have he0 : Z.D₁ (Z.z 0,0) = I*P.c := by rw [Z.z0]; exact Z.d10
  have hn0 : P.N (Z.z 0,0) = 0 := by simp [N,Z.z0,he]
  have ha := hn.div hd (by change Z.D₁ (Z.z 0,0) ≠ 0; rw [he0]; exact mul_ne_zero I_ne_zero P.cn)
  simp only [Function.comp_def,he0,hn0,zero_mul,sub_zero] at ha
  have hc := P.cn
  convert ha using 1 <;> first | rfl | field_simp

def factor (L : ℕ) (s : ℝ) := if Even L then 1 else s
def leading (P : Channels) : ℂ := if Even P.L then P.H/(I*P.c) else -2

lemma residue_scaled :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
    ‖(factor P.L s:ℂ)*Z.r s - (s:ℂ)*leading P‖ ≤ C*s^2 := by
  by_cases ho : Even P.L
  · have ha : AnalyticAt ℂ Z.r 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((Z.rsmooth.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
    have h := (ha.dslope 0).differentiableAt.isBigO_sub
    simp only [dslope_same,(even_deriv Z ho).deriv,sub_zero] at h
    obtain ⟨C,hC⟩ := isBigO_iff.mp h
    have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    refine ⟨|C|,abs_nonneg _,?_⟩
    filter_upwards [ht.eventually hC,small] with s h' hs
    have e := sub_smul_dslope Z.r 0 (s:ℂ)
    simp only [Z.rzero,o,ite_eq_left ho,mul_zero,sub_zero,smul_eq_mul] at e
    simp only [factor,leading,ite_eq_left ho,ofReal_one,one_mul,← e,← mul_sub,norm_mul]
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1.le] at h' ⊢
    exact (mul_le_mul_of_nonneg_left h' hs.1.le).trans (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg s)])
  obtain ⟨C,hC,h⟩ := coarse Z
  refine ⟨C,hC,?_⟩
  filter_upwards [h,small] with s h' hs
  rw [factor,leading,ite_eq_right ho,ite_eq_right ho,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hs.1.le]
  have hh := h'.1
  rw [o,ite_eq_right ho,mul_one] at hh
  nlinarith [mul_le_mul_of_nonneg_left hh hs.1.le]
