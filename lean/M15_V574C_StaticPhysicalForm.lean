import M15_V574C_StaticODE

/-! Concrete ground-state representation on every compact positive
radial interval, at the first static threshold. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
local notation "t" => gen.staticCritical

def criticalPsiReal (x : ℝ) := (gen.staticPsi (t:ℂ) x).re
def criticalPsiSlopeReal (x : ℝ) := (gen.staticPsiSlope (t:ℂ) x).re
def criticalPotential (x : ℝ) := gen.v x-t*gen.W x

theorem criticalPotential_cont : Continuous gen.criticalPotential := gen.v_cont.sub (continuous_const.mul gen.W_cont)

theorem criticalPsiReal_pos (x : ℝ) : 0 < gen.criticalPsiReal x := gen.staticCritical_Psi_positive x

theorem criticalPsiReal_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt gen.criticalPsiReal (gen.criticalPsiSlopeReal x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (gen.staticPsi_deriv (t:ℂ) x hx)

theorem criticalPsiSlopeReal_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt gen.criticalPsiSlopeReal (gen.criticalPotential x*gen.criticalPsiReal x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (gen.staticPsiSlope_deriv (t:ℂ) x hx)
  convert h using 1
  simp [criticalPotential,criticalPsiReal,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_im,Complex.mul_im]

theorem criticalPsiReal_cont : Continuous gen.criticalPsiReal :=
  Complex.continuous_re.comp ((Complex.continuous_ofReal.comp gen.r_cont).mul (gen.staticY_cont (t:ℂ)))

theorem criticalPsiSlopeReal_cont : Continuous gen.criticalPsiSlopeReal := by
  have hA : Continuous (gen.staticMassPrimitive (t:ℂ)) :=
    continuous_iff_continuousAt.mpr fun x => (gen.staticMassPrimitive_deriv _ x).continuousAt
  exact Complex.continuous_re.comp
    (((Complex.continuous_ofReal.comp gen.p_cont).mul (gen.staticY_cont (t:ℂ))).sub
      ((continuous_const.mul hA).div (Complex.continuous_ofReal.comp gen.r_cont)
        (fun x => Complex.ofReal_ne_zero.mpr (gen.r_pos x).ne')))

theorem critical_compact_form_identity (g dg : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hga : g a = 0) (hgb : g b = 0) :
    (∫ x in a..b, dg x^2+gen.criticalPotential x*g x^2) =
      ∫ x in a..b, gen.criticalPsiReal x^2*
        ((dg x*gen.criticalPsiReal x-g x*gen.criticalPsiSlopeReal x)/gen.criticalPsiReal x^2)^2 := by
  let u := gen.criticalPsiReal
  let du := gen.criticalPsiSlopeReal
  let V := gen.criticalPotential
  let f := fun x => g x/u x
  let df := fun x => (dg x*u x-g x*du x)/u x^2
  have huC : Continuous u := gen.criticalPsiReal_cont
  have hduC : Continuous du := gen.criticalPsiSlopeReal_cont
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hn (x : ℝ) : u x ≠ 0 := (gen.criticalPsiReal_pos x).ne'
  have hfC : Continuous f := hgC.div huC hn
  have hdf : Continuous df :=
    ((hdg.mul huC).sub (hgC.mul hduC)).div (huC.pow 2) (fun x => pow_ne_zero _ (hn x))
  have hV : Continuous V := gen.criticalPotential_cont
  have hf (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f (df x) x := by
    have hx' : 0 < x := ha.trans_le (by rw [uIcc_of_le hab] at hx; exact hx.1)
    exact M15.GroundState.divide_test_function_deriv (gen.criticalPsiReal_deriv x hx') (hg x) (hn x)
  have he (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y => u y*du y*f y^2)
        ((du x^2+u x*(V x*u x))*f x^2+2*u x*du x*f x*df x) x := by
    have hx' : 0 < x := ha.trans_le (by rw [uIcc_of_le hab] at hx; exact hx.1)
    exact M15.GroundState.boundary_deriv (gen.criticalPsiReal_deriv x hx')
      (gen.criticalPsiSlopeReal_deriv x hx') (hf x hx)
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
    0 ≤ ∫ x in a..b, dg x^2+gen.criticalPotential x*g x^2 := by
  rw [gen.critical_compact_form_identity g dg a b ha hab hg hdg hga hgb]
  exact intervalIntegral.integral_nonneg hab (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end M15.Normalized.Generator
