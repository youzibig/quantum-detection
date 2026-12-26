module
public import QuantumDetectionLean.Core

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology ComplexConjugate ContDiff
namespace QD
set_option maxHeartbeats 1000000

namespace Channels
variable (P : Channels)
lemma du : HasDerivAt (fun u : ℂ => P.D (u,0)) (I*P.c) 0 := by
  have ha : HasDerivAt (fun u : ℂ => rt (1+u)) (1/2) 0 := by
    simpa [Function.comp_def] using drt.comp_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).const_add 1) (by simp)
  have hb := ha.comp_of_eq 0 (hasDerivAt_id' (0 : ℂ)).neg (by simp)
  have hc := (hasDerivAt_const (0 : ℂ) (P.c : ℂ)).div ha (by simp)
  have hd := (hasDerivAt_const (0 : ℂ) (P.c : ℂ)).div hb (by simp)
  convert ((hc.sub hd).const_mul I).neg using 1
  · ext u
    simp [D,h,w,y,Function.comp_def]
  · simp; ring

lemma ds : HasDerivAt (fun s : ℂ => P.D (0,s)) P.R 0 := by
  have ha := ((P.ad.comp_of_eq P.coordinates P.co_zero).comp_of_eq
    (analyticAt_const.prod analyticAt_id) (show ((0:ℂ),(0:ℂ)) = 0 from rfl))
  simpa [Function.comp_def,D,P.d0,coords,Pi.mul_def] using (hasDerivAt_id' (0:ℂ)).mul ha.differentiableAt.hasDerivAt

lemma jac (u s : ℂ) : fderiv ℂ P.D 0 (u,s) = u*(I*P.c) + s*P.R := by
  have h := P.analyticD.differentiableAt.hasFDerivAt
  have a : fderiv ℂ P.D 0 (1,0) = I*P.c :=
    (h.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))) rfl).unique P.du
  have b : fderiv ℂ P.D 0 (0,1) = P.R :=
    (h.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' _)) rfl).unique P.ds
  rw [show (u,s) = u • ((1,0) : ℂ × ℂ) + s • ((0,1) : ℂ × ℂ) by ext <;> simp,
    map_add,map_smul,map_smul,a,b]; rfl

structure Root where
  z : ℂ → ℂ
  az : AnalyticAt ℂ z 0
  z0 : z 0 = 0
  zero : ∀ᶠ s in 𝓝 0, P.D (z s,s) = 0
  unique : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), P.D x = 0 → x.1 = z x.2

theorem root_exists : Nonempty P.Root := by
  let F : ℂ × ℂ → ℂ × ℂ := fun x => (P.D x,x.2)
  have ha : AnalyticAt ℂ F 0 := P.analyticD.prod analyticAt_snd
  have hf : F 0 = 0 := by simp [F]
  let J := fderiv ℂ F 0
  have je (u s : ℂ) : J (u,s) = (u*(I*P.c)+s*P.R,s) := by
    unfold J
    rw [(P.analyticD.differentiableAt.hasFDerivAt.prodMk
      (hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))).fderiv]
    simp [jac]
  have hi : Function.Injective J := by
    rintro ⟨u,s⟩ ⟨v,t⟩ e
    simp only [je,Prod.mk.injEq] at e
    obtain ⟨he,rfl⟩ := e
    rw [add_left_inj,mul_left_inj' (mul_ne_zero I_ne_zero P.cn)] at he
    rw [he]
  have hs : Function.Surjective J := by
    rintro ⟨u,s⟩
    exact ⟨((u-s*P.R)/(I*P.c),s), by rw [je,div_mul_cancel₀ _ (mul_ne_zero I_ne_zero P.cn),sub_add_cancel]⟩
  let e := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have hj : fderiv ℂ F 0 = e.toContinuousLinearMap := by
    exact (ContinuousLinearEquiv.coe_ofBijective ..).symm
  have hd := ha.hasStrictFDerivAt
  rw [hj] at hd
  let g := hd.toOpenPartialHomeomorph F
  have h0 : 0 ∈ g.source := hd.mem_toOpenPartialHomeomorph_source
  have h1 : 0 ∈ g.target := hf ▸ (show F 0 ∈ g.target from g.map_source h0)
  have ag : AnalyticAt ℂ g.symm 0 := by
    rw [← hf]
    exact g.analyticAt_symm' h0 ha hj
  let z := fun s : ℂ => (g.symm (0,s)).1
  have az : AnalyticAt ℂ z 0 := analyticAt_fst.comp (ag.comp_of_eq (analyticAt_const.prod analyticAt_id) (show ((0:ℂ),(0:ℂ)) = 0 from rfl))
  refine ⟨⟨z,az,?_,?_,?_⟩⟩
  · have eq : g.symm (F 0) = 0 := g.left_inv h0
    rw [hf] at eq
    exact congrArg Prod.fst eq
  · have ct : Tendsto (fun s : ℂ => ((0 : ℂ),s)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ct.eventually (g.open_target.eventually_mem h1)] with s h
    have eq : (P.D (g.symm (0,s)),(g.symm (0,s)).2) = (0,s) := g.right_inv h
    obtain ⟨hD,he⟩ := Prod.mk.inj eq
    unfold z
    conv_lhs => arg 2; arg 2; rw [← he]
    exact hD
  · filter_upwards [g.open_source.eventually_mem h0] with x hx hD
    have eq : g.symm (P.D x,x.2) = x := g.left_inv hx
    rw [hD] at eq
    exact (congrArg Prod.fst eq).symm

namespace Root
variable {P} (Z : P.Root)
lemma dz : HasDerivAt Z.z (I*P.lam) 0 := by
  have hd := Z.az.differentiableAt.hasDerivAt
  have h := P.analyticD.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hd.prodMk (hasDerivAt_id' _)) (by simp [Z.z0]; rfl)
  have e := h.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq Z.zero)
  rw [jac,one_mul] at e
  convert hd using 1
  apply mul_right_cancel₀ (mul_ne_zero I_ne_zero P.cn)
  rw [lam,ofReal_div]
  have := P.cn
  field_simp
  linear_combination I*e - (deriv Z.z 0 * P.c)*I_sq

lemma expansion : (fun s => Z.z s - I*P.lam*s) =O[𝓝 (0:ℂ)] (fun s => s^2) := by
  have h := (Z.az.dslope 0).differentiableAt.isBigO_sub
  simp only [dslope_same,Z.dz.deriv,sub_zero] at h
  refine ((isBigO_refl (fun s : ℂ => s) (𝓝 0)).mul h).congr ?_ ?_
  · intro s
    have e := sub_smul_dslope Z.z 0 s
    simp only [Z.z0,sub_zero,smul_eq_mul] at e
    rw [mul_sub,e,mul_comm]
  · intro s; exact (sq s).symm

def alpha (s : ℝ) : ℝ := s^2*(Z.z s).im
lemma height : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (Z.z s).re = 0 ∧ 0 < Z.alpha s ∧
    (Z.alpha s : ℂ) = -I*(s:ℂ)^2*Z.z s := by
  have t : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have tz : Tendsto (fun s : ℝ => Z.z s) (𝓝[>] 0) (𝓝 0) := by
    simpa [Z.z0,Function.comp_def] using Z.az.continuousAt.tendsto.comp t
  have tr : Tendsto (fun s : ℝ => -conj (Z.z s)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_conj.continuousAt.tendsto.comp tz).neg
  have tp := continuous_im.continuousAt.tendsto.comp ((Z.az.dslope 0).continuousAt.tendsto.comp t)
  have he : 0 < (dslope Z.z 0 0).im := by simp [Z.dz.deriv,P.lp]
  filter_upwards [t.eventually Z.zero,(tz.prodMk_nhds t).eventually P.reflect,
    (tr.prodMk_nhds t).eventually Z.unique,tp.eventually (Ioi_mem_nhds he),self_mem_nhdsWithin]
    with s hs hr hu hm hp
  change 0 < s at hp
  change 0 < (dslope Z.z 0 s).im at hm
  simp only [hs,conj_ofReal,map_zero] at hr
  have ez : -conj (Z.z s) = Z.z s := hu hr
  have re := congrArg Complex.re ez
  simp at re
  have hz : (Z.z s).re = 0 := by linarith
  have e := sub_smul_dslope Z.z 0 (s:ℂ)
  simp only [Z.z0,sub_zero,smul_eq_mul] at e
  have hi : 0 < (Z.z s).im := by rw [← e]; simpa using mul_pos hp hm
  refine ⟨hz,mul_pos (sq_pos_of_pos hp) hi,?_⟩
  have eI : (Z.z s).im * I = Z.z s := by simpa [hz] using re_add_im (Z.z s)
  rw [alpha,ofReal_mul,ofReal_pow]
  calc
    _ = -I*(s:ℂ)^2*((Z.z s).im * I) := by
      linear_combination ((s:ℂ)^2 * (Z.z s).im)*I_sq
    _ = _ := by rw [eI]
