import M15_V607K_SingularMatching
import M15_V607K_CoefficientIncrements

/-! A finite Volterra bridge through the overlap, in the regular free
frame. The integrated kernel bound, rather than the pointwise
Taylor radius at the moving endpoint, controls the remainder. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.CentralODE

def frameRhs (w V : ℂ) (t : ℝ) (z : State) : State :=
  let f := regularC w t*z.1+regularS w t*z.2
  (-regularS w t*V*f,regularC w t*V*f)

theorem frameRhs_sub (w V : ℂ) (t : ℝ) (z y : State) :
    frameRhs w V t (z-y)=frameRhs w V t z-frameRhs w V t y := by
  apply Prod.ext <;> simp [frameRhs] <;> ring

theorem frameRhs_bound {w V : ℂ} {t M : ℝ} (ht : 0≤t) (hwt : ‖w‖*t≤1)
    (hM : 0≤M) (hV : ‖V‖≤M/(1+t)^4) (z : State) :
    ‖frameRhs w V t z‖≤M*frameConstant^2/(1+t)^2*‖z‖ := by
  let f := regularC w t*z.1+regularS w t*z.2
  let p := w^2*regularS w t*z.1+regularC w t*z.2
  have hz : regularFrame w t f p=z := by
    have h := regularCS_identity w t
    apply Prod.ext
    · change regularC w t*f-regularS w t*p=z.1
      dsimp [f,p]
      linear_combination z.1*h
    · change -w^2*regularS w t*f+regularC w t*p=z.2
      dsimp [f,p]
      linear_combination z.2*h
  have H := regularFrame_deriv_bound ht hwt hM (f:=f) (p:=p) hV
  rwa [hz] at H

theorem regularC_continuous (w : ℂ) : Continuous (regularC w) := by
  exact continuous_iff_continuousAt.mpr fun t => (regularC_deriv w t).continuousAt

theorem regularS_continuous (w : ℂ) : Continuous (regularS w) := by
  exact continuous_iff_continuousAt.mpr fun t => (regularS_deriv w t).continuousAt

theorem frameRhs_continuous (w : ℂ) {V : ℝ→ℂ} (hV : Continuous V)
    {z : ℝ→State} (hz : Continuous z) : Continuous (fun t => frameRhs w (V t) t (z t)) := by
  unfold frameRhs
  exact (((regularS_continuous w).neg.mul hV).mul
    (((regularC_continuous w).mul hz.fst).add ((regularS_continuous w).mul hz.snd))).prodMk
    (((regularC_continuous w).mul hV).mul
    (((regularC_continuous w).mul hz.fst).add ((regularS_continuous w).mul hz.snd)))

def tailPicard (w : ℂ) (V : ℝ→ℂ) (a : ℝ) (v : State) : ℕ→ℝ→State
  | 0 => fun _ => v
  | N+1 => fun t => v+∫ s in a..t,frameRhs w (V s) s (tailPicard w V a v N s)

theorem tailPicard_continuous (w : ℂ) {V : ℝ→ℂ} (hV : Continuous V) (a : ℝ) (v : State) (N : ℕ) :
    Continuous (tailPicard w V a v N) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    unfold tailPicard
    apply continuous_const.add
    exact intervalIntegral.continuous_primitive (μ:=volume) (fun a b => (frameRhs_continuous w hV ih).intervalIntegrable a b) a

theorem integral_inverse_square {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    (∫ s in a..b,1/(1+s)^2)=1/(1+a)-1/(1+b) := by
  have hc : ContinuousOn (fun s : ℝ => 1/(1+s)^2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
    intro s hs
    exact pow_ne_zero _ (by change 1+s≠0; linarith [hs.1])
  have hd : ∀ s∈Icc a b, HasDerivAt (fun s : ℝ => -(1+s)⁻¹) (1/(1+s)^2) s := by
    intro s hs
    have hn : 1+s≠0 := by linarith [hs.1]
    have h := (((hasDerivAt_const s (1:ℝ)).add (hasDerivAt_id s)).inv hn).neg
    convert h using 1 <;> simp [div_eq_mul_inv,inv_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by rwa [uIcc_of_le hab] at hs)) (hc.intervalIntegrable)]
  ring

/-- The absolute error after N finite Volterra substitutions is bounded
by the Nth power of the integrated tail bound, plus twice the initial
matching error. -/
theorem tailPicard_error {w : ℂ} {V : ℝ→ℂ} (hV : Continuous V)
    {z : ℝ→State} (hz : ∀ t, HasDerivAt z (frameRhs w (V t) t (z t)) t)
    {a d M A e : ℝ} (ha : 0≤a) (had : a≤d) (hwd : ‖w‖*d≤1)
    (hM : 0≤M) (hMb : ∀ t∈Icc a d, ‖V t‖≤M/(1+t)^4)
    (hA : 0≤A) (hzA : ∀ t∈Icc a d, ‖z t‖≤A)
    (he : 0≤e) (v : State) (hv : ‖z a-v‖≤e)
    (hsmall : M*frameConstant^2/(1+a)≤1/2) :
    ∀ N : ℕ, ∀ t∈Icc a d,
    ‖z t-tailPicard w V a v N t‖≤2*e+2*A*(M*frameConstant^2/(1+a))^N := by
  let K := M*frameConstant^2
  let q := K/(1+a)
  have hq0 : 0≤q := by dsimp [q,K]; positivity
  have hq1 : q≤1/2 := hsmall
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hF := frameRhs_continuous w hV hzc
  intro N
  induction N with
  | zero =>
    intro t ht
    simp only [tailPicard,pow_zero,mul_one]
    have h := norm_sub_le_norm_sub_add_norm_sub (z t) (z a) v
    have hb := norm_sub_le (z t) (z a)
    linarith [hzA t ht,hzA a ⟨le_rfl,had⟩]
  | succ N ih =>
    intro t ht
    let p := tailPicard w V a v N
    let C := 2*e+2*A*q^N
    have hC : 0≤C := by dsimp [C]; positivity
    have hc := frameRhs_continuous w hV (hzc.sub (tailPicard_continuous w hV a v N))
    have hpc := frameRhs_continuous w hV (tailPicard_continuous w hV a v N)
    have hZ : z t=z a+∫ s in a..t,frameRhs w (V s) s (z s) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hz s) (hF.intervalIntegrable _ _)]
      abel
    have hsub : z t-tailPicard w V a v (N+1) t=
      z a-v+∫ s in a..t,frameRhs w (V s) s (z s-p s) := by
      rw [tailPicard,hZ]
      dsimp only [p]
      simp_rw [frameRhs_sub]
      rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hpc.intervalIntegrable _ _)]
      abel
    have hb : ∀ s∈Icc a t, ‖frameRhs w (V s) s (z s-p s)‖≤K/(1+s)^2*C := by
      intro s hs
      have hm : s∈Icc a d := ⟨hs.1,hs.2.trans ht.2⟩
      have hs0 := ha.trans hs.1
      exact (frameRhs_bound hs0 ((mul_le_mul_of_nonneg_left hm.2 (norm_nonneg _)).trans hwd) hM (hMb s hm) _).trans
        (mul_le_mul_of_nonneg_left (ih s hm) (by positivity))
    have hc' : ContinuousOn (fun s : ℝ => K/(1+s)^2*C) (Icc a t) := by
      apply (continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn _).mul continuousOn_const
      intro s hs
      exact pow_ne_zero _ (by change 1+s≠0; linarith [hs.1])
    have H := (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun s => frameRhs w (V s) s (z s-p s)) ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (hc.norm.intervalIntegrable _ _)
        (hc'.intervalIntegrable_of_Icc ht.1) hb)
    have hi : (∫ s in a..t,K/(1+s)^2*C)≤q*C := by
      simp_rw [show ∀ s : ℝ,K/(1+s)^2*C=(K*C)*(1/(1+s)^2) by intro s; ring]
      rw [intervalIntegral.integral_const_mul,integral_inverse_square ha ht.1]
      have ht0 : 0≤t := ha.trans ht.1
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by dsimp [K]; positivity)).trans_eq ?_
      dsimp [q]
      ring
    rw [hsub]
    refine (norm_add_le _ _).trans ((add_le_add hv (H.trans hi)).trans ?_)
    change e+q*C≤2*e+2*A*q^(N+1)
    rw [pow_succ]
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_right hq1 he]

end M15.Threshold
