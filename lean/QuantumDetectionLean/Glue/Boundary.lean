module
public import QuantumDetectionLean.Model.Instantiate
public import QuantumDetectionLean.Lemma3
public import QuantumDetectionLean.Bessel.Coefficients

@[expose] public section
noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology Real ComplexConjugate
namespace QD.Glue
open Model Channels Variation
set_option maxHeartbeats 1500000

/-- Boundary quotient in coordinates (a - A,t), with the limiting values at the folded edges. -/
def boundary (p L : ℕ) (e t : ℝ) : ℂ :=
  if e = 0 ∧ t = 0 then (if Even L then 1 else -I)
  else if t = e then 1
  else if t = -e then (-1 : ℂ)^L
  else N_L (thresholdA p + e) L (thresholdA p + t) /
    D_a (thresholdA p + e) (thresholdA p + t)

lemma off {p L : ℕ} {e t : ℝ} (h : |t| ≠ |e|) :
    boundary p L e t = N_L (thresholdA p + e) L (thresholdA p + t) /
      D_a (thresholdA p + e) (thresholdA p + t) := by
  unfold boundary
  rw [ite_eq_right (fun h0 => h (by rw [h0.1,h0.2])),
    ite_eq_right (fun h1 => h (by rw [h1])),ite_eq_right (fun h2 => h (by rw [h2,abs_neg]))]

lemma unit_cases {x : ℝ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with hx|hx
  · exact .inl ((abs_of_nonneg hx).symm.trans h)
  · rw [abs_of_nonpos hx] at h
    exact .inr (by linarith)

lemma unit_sq {x : ℝ} (h : |x| = 1) : x^2 = 1 := by rw [← sq_abs,h,one_pow]

lemma raw (p L : ℕ) (hp : 1 ≤ p) (hL : 1 ≤ L) {e t w : ℝ}
    (he : |e| ≤ π/4) (ht : |t| ≤ 5*π/4) (hne : |t| ≠ |e|) (hw : |w| = 1) :
    let a := thresholdA p + e
    let x := w * thresholdA p + t
    let y := -w * thresholdA p + t
    boundary p L e t =
      (Nreg p L (a,t) + chanNum a L x + chanNum a L y) /
      (Dreg p (a,t) + chanDen a x + chanDen a y) := by
  have ha : |thresholdA p + e - thresholdA p| ≤ π/4 := by simpa
  rw [off hne, D_a_eq_Dreg_add_edges hp ha ht, N_L_eq_Nreg_add_edges hp hL ha ht]
  rcases unit_cases hw with rfl|rfl <;> simp only [one_mul,neg_mul,neg_neg]
  ring

/-- An open or closed channel in a square-root chart. -/
lemma channel {a x s X g w : ℝ} (ha : 0 < a) (hs : 0 < s) (hX : 0 < X)
    (hw : |w| = 1) (hx : 0 < w*x) (hg : |g| = 1)
    (hsq : a^2-x^2 = g*(s*X)^2) :
    chanDen a x = β g w / (s*X) ∧
    chanRho a x = ((x:ℂ) + I*s*X/β g w)/a := by
  have hn : (s:ℂ)*X ≠ 0 := by positivity
  rcases unit_cases hg with rfl|rfl
  · have hh : |x| < a := by nlinarith [sq_abs x, sq_pos_of_pos (mul_pos hs hX)]
    have hh' : bandD a x = s*X := by rw [bandD,hsq,one_mul,Real.sqrt_sq (by positivity)]
    simp [chanDen,chanRho,hh,hh',β,one_div]
    ring
  · have hh : a < |x| := by nlinarith [sq_abs x, sq_pos_of_pos (mul_pos hs hX),abs_nonneg x]
    have he : √(x^2-a^2) = s*X := by
      rw [show x^2-a^2=(s*X)^2 by linarith,Real.sqrt_sq (by positivity)]
    have hw' : (if 0 ≤ x then (1:ℝ) else -1) = w := by
      rcases unit_cases hw with rfl|rfl
      · rw [ite_eq_left (by linarith)]
      · rw [ite_eq_right (by linarith)]
    have hw'' : (if 0 ≤ x then (1:ℂ) else -1) = w := by
      rw [← hw']; split <;> simp
    simp only [chanDen,chanRho,ite_eq_right hh.not_gt,ite_eq_left hh,outH,he,hw',hw'',
      β,show ¬(-1:ℝ)>0 by norm_num,ite_false,ofReal_div,ofReal_mul]
    constructor
    · ring
    · rcases unit_cases hw with rfl|rfl <;> norm_num [div_neg,div_I] <;> ring_nf <;> simp [I_sq,sub_eq_add_neg]

lemma scaled_div (N D b c u v : ℂ) (s X Y : ℝ) (hs : 0 < s) (hx : 0 < X) (hy : 0 < Y) :
    (N + b/(s*X)*u + c/(s*Y)*v) / (D + b/(s*X) + c/(s*Y)) =
    ((s:ℂ)*X*Y*N + b*Y*u + c*X*v) / ((s:ℂ)*X*Y*D + b*Y + c*X) := by
  have h : (s:ℂ)*X*Y ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ h]
  congr 1 <;> field_simp

variable {p L : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
local notation "P" => mkChannels p L hp hL

include hp hL in
lemma chart {e t s X Y g k w : ℝ} (he : |e| ≤ π/4) (ht : |t| < thresholdA p)
    (ht' : |t| ≤ 5*π/4) (hne : |t| ≠ |e|) (hw : |w| = 1)
    (hs : 0 < s) (hx : 0 < X) (hy : 0 < Y) (hg : |g| = 1) (hk : |k| = 1)
    (h1 : (thresholdA p+e)^2-(w*thresholdA p+t)^2 = g*(s*X)^2)
    (h2 : (thresholdA p+e)^2-(-w*thresholdA p+t)^2 = k*(s*Y)^2) :
    let a := thresholdA p+e
    let x := w*thresholdA p+t
    let y := -w*thresholdA p+t
    boundary p L e t =
      ((s:ℂ)*X*Y*Nreg p L (a,t) + β g w*Y*(((x:ℂ)+I*s*X/β g w)/a)^L +
        β k (-w)*X*(((y:ℂ)+I*s*Y/β k (-w))/a)^L) /
      ((s:ℂ)*X*Y*Dreg p (a,t) + β g w*Y + β k (-w)*X) := by
  have ha : 0 < thresholdA p + e := by
    have ha : π ≤ thresholdA p := by
      unfold thresholdA
      nlinarith [(Nat.one_le_cast.mpr hp : (1:ℝ) ≤ p),Real.pi_pos]
    linarith [(abs_le.mp he).1,Real.pi_pos]
  have hw1 : 0 < w*(w*thresholdA p+t) := by
    rcases unit_cases hw with rfl|rfl <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hw2 : 0 < -w*(-w*thresholdA p+t) := by
    rcases unit_cases hw with rfl|rfl <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  obtain ⟨hd,hr⟩ := channel ha hs hx hw hw1 hg h1
  obtain ⟨hd',hr'⟩ := channel ha hs hy (by rwa [abs_neg]) hw2 hk h2
  dsimp only
  rw [raw p L hp hL he ht' hne hw]
  simp only [chanNum, hd,hd',hr,hr']
  exact scaled_div _ _ _ _ _ _ _ _ _ hs hx hy

include hp in
lemma pi_le : π ≤ thresholdA p := by
  unfold thresholdA
  nlinarith [(Nat.one_le_cast.mpr hp : (1:ℝ) ≤ p),Real.pi_pos]

lemma right_value {s u : ℝ} (hs : 0 < s) (hsmall : s^2 < π/4) (hu : |u| < 1) :
    boundary p L (s^2) (s^2*u) = (P).rightCore (s,u) := by
  have ha := pi_le hp
  have hπ := Real.pi_pos
  have ht : |s^2*u| < s^2 := by
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hs)]
    exact mul_lt_of_lt_one_right (by positivity) hu
  have hx : 0 < (P).rightXPos (s,u) := by
    simp only [rightXPos, mkChannels]
    have h1 : 0 < 1-u := by linarith [(abs_lt.mp hu).2]
    have h2 : 0 < 1+u := by linarith [(abs_lt.mp hu).1]
    have := Real.pi_pos
    exact Real.sqrt_pos.mpr (mul_pos h1 (by nlinarith [mul_pos (sq_pos_of_pos hs) h2]))
  have hy : 0 < (P).rightXNeg (s,u) := by
    simp only [rightXNeg, mkChannels]
    have h1 : 0 < 1-u := by linarith [(abs_lt.mp hu).2]
    have h2 : 0 < 1+u := by linarith [(abs_lt.mp hu).1]
    have := Real.pi_pos
    exact Real.sqrt_pos.mpr (mul_pos h2 (by nlinarith [mul_pos (sq_pos_of_pos hs) h1]))
  rw [chart hp hL (by rw [abs_of_pos (sq_pos_of_pos hs)]; exact hsmall.le)
    (by linarith) (by linarith) (by rw [abs_of_pos (sq_pos_of_pos hs)]; exact ht.ne)
    (w := 1) (by simp) hs hx hy (g := 1) (k := 1) (by simp) (by simp)]
  · simp [rightCore,rightPhasePos,rightPhaseNeg,rightReg,β,mkChannels,mul_assoc]
  · unfold rightXPos at hx ⊢
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_pos.mp hx).le]
    simp only [mkChannels]; ring
  · unfold rightXNeg at hy ⊢
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_pos.mp hy).le]
    simp only [mkChannels]; ring

lemma middle_value {s z τ : ℝ} (hs : 0 < s) (hsmall : s^2 < π/4) (hz : |z| ≤ 1/2)
    (htau : |τ| = 1) :
    boundary p L (s^2*z) (τ*s^2) = (P).J τ (s,z) := by
  have ha := pi_le hp
  have hπ := Real.pi_pos
  have ht : |τ*s^2| = s^2 := by rw [abs_mul,htau,one_mul,abs_of_pos (sq_pos_of_pos hs)]
  have he : |s^2*z| < s^2 := by
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hs)]
    exact mul_lt_of_lt_one_right (by positivity) (by linarith)
  have he' := abs_lt.mp he
  have hx : 0 < (P).cl (s,z) := by
    simp only [cl,mkChannels]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith [(abs_le.mp hz).2]) (by linarith))
  have hy : 0 < (P).op (s,z) := by
    simp only [op,mkChannels]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith [(abs_le.mp hz).1]) (by linarith))
  rw [chart hp hL (by linarith) (by linarith) (by linarith) (by linarith)
    htau hs hx hy (g := -1) (k := 1) (by norm_num) (by simp)]
  · have hc : I*s*(P).cl (s,z)/(-I*τ) = -(τ:ℂ)*s*(P).cl (s,z) := by
      rcases unit_cases htau with rfl|rfl <;> norm_num [div_neg,div_I] <;> ring_nf <;> simp [I_sq]
    simp only [J,closedPhase,openPhase,regAt,band,β,show ¬(-1:ℝ)>0 by norm_num,
      show (1:ℝ)>0 by norm_num,ite_false,ite_true,ofReal_add,ofReal_mul,ofReal_neg,ofReal_pow,hc,div_one]
    simp only [mkChannels]
    ring
  · unfold cl at hx ⊢
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_pos.mp hx).le]
    simp only [mkChannels]
    rcases unit_cases htau with rfl|rfl <;> ring
  · unfold op at hy ⊢
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_pos.mp hy).le]
    simp only [mkChannels]
    rcases unit_cases htau with rfl|rfl <;> ring

lemma edge_value {s v κ τ d : ℝ} (hs : 0 < s) (hsmall : s^2 < π/4) (hv : 0 ≤ v)
    (hu : 0 < 1+d*v^2) (hu' : 1+d*v^2 ≤ 2)
    (hk : |κ| = 1) (htau : |τ| = 1) (hd : |d| = 1) :
    boundary p L (κ*s^2) (ET τ d (s,v)) = (P).edge κ τ d (s,v) := by
  have ha := pi_le hp
  have hπ := Real.pi_pos
  have he : |κ*s^2| = s^2 := by rw [abs_mul,hk,one_mul,abs_of_pos (sq_pos_of_pos hs)]
  have ht : |ET τ d (s,v)| = s^2*(1+d*v^2) := by
    simp only [ET,abs_mul,htau,one_mul,abs_of_pos (sq_pos_of_pos hs),abs_of_pos hu]
  have ht' : |ET τ d (s,v)| ≤ 2*s^2 := by rw [ht]; nlinarith
  have h1 := abs_le.mp (le_of_eq he)
  have h2 : |κ*s^2*(d*v^2)| ≤ s^2 := by
    rw [abs_mul,he,abs_mul,hd,one_mul,abs_of_nonneg (sq_nonneg v)]
    have hv1 : v^2 ≤ 1 := by rcases unit_cases hd with rfl|rfl <;> linarith
    exact mul_le_of_le_one_right (sq_nonneg _) hv1
  have hx : 0 < (P).X κ d (s,v) := by
    simp only [X,mkChannels]
    exact Real.sqrt_pos.mpr (by linarith [(abs_le.mp h2).1])
  have hy : 0 < (P).Y κ d (s,v) := by
    simp only [Y,mkChannels]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith [(abs_le.mp h2).2]))
  have hw : |κ*τ| = 1 := by rw [abs_mul,hk,htau,one_mul]
  have hg : |-κ*d| = 1 := by rw [abs_mul,abs_neg,hk,hd,one_mul]
  rcases hv.eq_or_lt with heq|hv'
  · subst v
    have hu0 : β (-κ*d) (κ*τ) * (P).Y κ d (s,0) ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.mp (by rw [beta_norm hw]; norm_num)) (by positivity)
    have hne : (↑((P).EA κ (s,0)):ℂ) ≠ 0 := by
      apply ofReal_ne_zero.mpr
      simp only [EA,mkChannels]
      linarith
    have hphase : (P).phase κ τ d (κ*τ) (fun x => x.2*(P).X κ d x) (β (-κ*d) (κ*τ)) (s,0) =
        ((κ*τ:ℝ):ℂ) := by
      apply (div_eq_iff hne).mpr
      simp only [ET,EA,mul_zero,zero_pow two_ne_zero,zero_mul,add_zero,mul_one,
        ofReal_zero,zero_div,ofReal_add,ofReal_mul,ofReal_pow]
      rcases unit_cases hk with rfl|rfl <;> push_cast <;> ring
    simp only [edge,hphase,mul_zero,zero_mul,ofReal_zero,zero_add,add_zero,
      mul_div_cancel_left₀ _ hu0]
    have hn : s^2 ≠ 0 := by positivity
    rcases unit_cases hk with rfl|rfl <;> rcases unit_cases htau with rfl|rfl <;>
      simp [boundary,ET,mkChannels,hn,show s^2 ≠ -(s^2) by linarith [sq_pos_of_pos hs],
        show -(s^2) ≠ s^2 by linarith [sq_pos_of_pos hs]]
  have hne : |ET τ d (s,v)| ≠ |κ*s^2| := by
    rw [ht,he]
    have := mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hv')
    rcases unit_cases hd with rfl|rfl <;> linarith
  rw [chart hp hL (by linarith) (by linarith) (by linarith) hne hw hs (mul_pos hv' hx) hy hg hk]
  · simp only [edge,phase,ER,EA,mkChannels,ofReal_mul,ofReal_add,ofReal_neg,ofReal_pow]
    ring_nf
  · unfold X at hx ⊢
    rw [mul_pow s, mul_pow v,Real.sq_sqrt (Real.sqrt_pos.mp hx).le]
    simp only [mkChannels,ET]
    rcases unit_cases hk with rfl|rfl <;> rcases unit_cases htau with rfl|rfl <;>
      rcases unit_cases hd with rfl|rfl <;> ring
  · unfold Y at hy ⊢
    rw [mul_pow s,Real.sq_sqrt (Real.sqrt_pos.mp hy).le]
    simp only [mkChannels,ET]
    rcases unit_cases hk with rfl|rfl <;> rcases unit_cases htau with rfl|rfl <;>
      rcases unit_cases hd with rfl|rfl <;> ring
