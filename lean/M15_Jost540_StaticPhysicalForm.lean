import M15_Jost540_StaticODE

/-! Concrete ground-state representation on every compact positive
radial interval, at the first static threshold. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.Jost522.Fredholm.Eulerian
local notation "t" => staticCritical

def criticalPsiReal (x : ℝ) := (staticPsi (t:ℂ) x).re
def criticalPsiSlopeReal (x : ℝ) := (staticPsiSlope (t:ℂ) x).re
def criticalPotential (x : ℝ) := v x-t*W x

theorem criticalPotential_cont : Continuous criticalPotential := v_cont.sub (continuous_const.mul W_cont)

theorem criticalPsiReal_pos (x : ℝ) : 0 < criticalPsiReal x := staticCritical_Psi_positive x

theorem criticalPsiReal_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt criticalPsiReal (criticalPsiSlopeReal x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (staticPsi_deriv (t:ℂ) x hx)

theorem criticalPsiSlopeReal_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt criticalPsiSlopeReal (criticalPotential x*criticalPsiReal x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (staticPsiSlope_deriv (t:ℂ) x hx)
  convert h using 1
  simp [criticalPotential,criticalPsiReal,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_im,Complex.mul_im]

theorem criticalPsiReal_cont : Continuous criticalPsiReal :=
  Complex.continuous_re.comp ((Complex.continuous_ofReal.comp r_cont).mul (staticY_cont (t:ℂ)))

theorem criticalPsiSlopeReal_cont : Continuous criticalPsiSlopeReal := by
  have hA : Continuous (staticMassPrimitive (t:ℂ)) :=
    continuous_iff_continuousAt.mpr fun x => (staticMassPrimitive_deriv _ x).continuousAt
  exact Complex.continuous_re.comp
    (((Complex.continuous_ofReal.comp p_cont).mul (staticY_cont (t:ℂ))).sub
      ((continuous_const.mul hA).div (Complex.continuous_ofReal.comp r_cont)
        (fun x => Complex.ofReal_ne_zero.mpr (r_pos x).ne')))

theorem critical_compact_form_identity (g dg : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    (∫ x in a..b, dg x^2+criticalPotential x*g x^2) =
      ∫ x in a..b, criticalPsiReal x^2*
        ((dg x*criticalPsiReal x-g x*criticalPsiSlopeReal x)/criticalPsiReal x^2)^2 := by
  let u := criticalPsiReal
  let du := criticalPsiSlopeReal
  let V := criticalPotential
  let f := fun x => g x/u x
  let df := fun x => (dg x*u x-g x*du x)/u x^2
  have huC : Continuous u := criticalPsiReal_cont
  have hduC : Continuous du := criticalPsiSlopeReal_cont
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hn (x : ℝ) : u x ≠ 0 := (criticalPsiReal_pos x).ne'
  have hfC : Continuous f := hgC.div huC hn
  have hdf : Continuous df :=
    ((hdg.mul huC).sub (hgC.mul hduC)).div (huC.pow 2) (fun x => pow_ne_zero _ (hn x))
  have hV : Continuous V := criticalPotential_cont
  have hf (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f (df x) x := by
    have hx' : 0 < x := ha.trans_le (by rw [uIcc_of_le hab] at hx; exact hx.1)
    exact M15.GroundState.divide_test_function_deriv (criticalPsiReal_deriv x hx') (hg x) (hn x)
  have he (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y => u y*du y*f y^2)
        ((du x^2+u x*(V x*u x))*f x^2+2*u x*du x*f x*df x) x := by
    have hx' : 0 < x := ha.trans_le (by rw [uIcc_of_le hab] at hx; exact hx.1)
    exact M15.GroundState.boundary_deriv (criticalPsiReal_deriv x hx')
      (criticalPsiSlopeReal_deriv x hx') (hf x hx)
  have h1 : Continuous (fun x => u x^2*df x^2) := (huC.pow 2).mul (hdf.pow 2)
  have h2 : Continuous (fun x => (du x^2+u x*(V x*u x))*f x^2+2*u x*du x*f x*df x) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt he (h2.intervalIntegrable a b)
  have hf0 : f a = 0 := by simp [f,hga]
  have hf1 : f b = 0 := by simp [f,hgb]
  rw [hf0,hf1] at hi
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hi
  have hm (x : ℝ) : u x*f x = g x := by
    dsimp [f]; field_simp [hn x]
  have hd (x : ℝ) : du x*f x+u x*df x = dg x := by
    dsimp [f,df]; field_simp [hn x]; ring
  have hpoint (x : ℝ) : dg x^2+V x*g x^2 =
      u x^2*df x^2+((du x^2+u x*(V x*u x))*f x^2+2*u x*du x*f x*df x) := by
    rw [← hd x,← hm x]
    exact M15.GroundState.product_energy_identity _ _ _ _ _
  change (∫ x in a..b, dg x^2+V x*g x^2) = ∫ x in a..b, u x^2*df x^2
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),hi,add_zero]

theorem critical_compact_form_nonnegative (g dg : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    0 ≤ ∫ x in a..b, dg x^2+criticalPotential x*g x^2 := by
  rw [critical_compact_form_identity g dg a b ha hab hg hdg hga hgb]
  exact intervalIntegral.integral_nonneg hab (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end M15.Jost522.Fredholm.Eulerian
