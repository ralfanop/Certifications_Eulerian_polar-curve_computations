import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Ground-state transformation for an arbitrary real potential and a
strictly positive classical zero-energy solution. The general identity
is independent of the existence of such a positive solution in M15. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace M15.GroundState

theorem product_energy_identity (u du V f df : ℝ) :
    (du*f+u*df)^2+V*(u*f)^2 =
      u^2*df^2+((du^2+u*(V*u))*f^2+2*u*du*f*df) := by ring

theorem boundary_deriv {u du V f df : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (du x) x) (hdu : HasDerivAt du (V x*u x) x)
    (hf : HasDerivAt f (df x) x) :
    HasDerivAt (fun y => u y*du y*(f y)^2)
      ((du x^2+u x*(V x*u x))*f x^2+2*u x*du x*f x*df x) x := by
  convert (hu.mul hdu).mul (hf.pow 2) using 1
  ring

theorem transformed_deriv {u du f df : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (du x) x) (hf : HasDerivAt f (df x) x) :
    HasDerivAt (fun y => u y*f y) (du x*f x+u x*df x) x := hu.mul hf

theorem integrated_identity (u du V f df : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hV : Continuous V) (hdf : Continuous df) :
    (∫ x in a..b, (du x*f x+u x*df x)^2+V x*(u x*f x)^2) =
      (∫ x in a..b, u x^2*df x^2) +
      (u b*du b*f b^2-u a*du a*f a^2) := by
  have huC := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hduC := continuous_iff_continuousAt.mpr fun x => (hdu x).continuousAt
  have hfC := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h1 : Continuous (fun x => u x^2*df x^2) := (huC.pow 2).mul (hdf.pow 2)
  have h2 : Continuous (fun x => (du x^2+u x*(V x*u x))*f x^2+
        2*u x*du x*f x*df x) := by fun_prop
  simp_rw [product_energy_identity]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => boundary_deriv (hu x) (hdu x) (hf x))
    (h2.intervalIntegrable _ _)]

theorem zero_boundary_identity (u du V f df : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hV : Continuous V) (hdf : Continuous df) (ha : f a = 0) (hb : f b = 0) :
    (∫ x in a..b, (du x*f x+u x*df x)^2+V x*(u x*f x)^2) =
      ∫ x in a..b, u x^2*df x^2 := by
  rw [integrated_identity u du V f df a b hu hdu hf hV hdf,ha,hb]
  simp

theorem zero_boundary_nonnegative (u du V f df : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hV : Continuous V) (hdf : Continuous df) (ha : f a = 0) (hb : f b = 0) :
    0 ≤ ∫ x in a..b, (du x*f x+u x*df x)^2+V x*(u x*f x)^2 := by
  rw [zero_boundary_identity u du V f df a b hu hdu hf hV hdf ha hb]
  exact intervalIntegral.integral_nonneg hab (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem divide_test_function_deriv {u du g dg : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (du x) x) (hg : HasDerivAt g (dg x) x) (hn : u x ≠ 0) :
    HasDerivAt (fun y => g y/u y) ((dg x*u x-g x*du x)/u x^2) x :=
  hg.div hu hn

theorem energy_identity_for_test (u du V g dg : ℝ → ℝ) (a b : ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x)
    (hV : Continuous V) (hdg : Continuous dg) (hp : ∀ x, 0 < u x)
    (ha : g a = 0) (hb : g b = 0) :
    (∫ x in a..b, dg x^2+V x*(g x)^2) =
      ∫ x in a..b, u x^2*((dg x*u x-g x*du x)/u x^2)^2 := by
  let f := fun x => g x/u x
  let df := fun x => (dg x*u x-g x*du x)/u x^2
  have hf : ∀ x, HasDerivAt f (df x) x :=
    fun x => divide_test_function_deriv (hu x) (hg x) (hp x).ne'
  have huC := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hduC := continuous_iff_continuousAt.mpr fun x => (hdu x).continuousAt
  have hgC := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hdf : Continuous df :=
    ((hdg.mul huC).sub (hgC.mul hduC)).div (huC.pow 2) (fun x => pow_ne_zero _ (hp x).ne')
  have he := zero_boundary_identity u du V f df a b hu hdu hf hV hdf
    (by simp [f,ha]) (by simp [f,hb])
  have hmul (x : ℝ) : u x*f x = g x := by
    dsimp [f]; field_simp [(hp x).ne']
  have hder (x : ℝ) : du x*f x+u x*df x = dg x := by
    dsimp [f,df]; field_simp [(hp x).ne']; ring
  simp_rw [hmul,hder] at he
  exact he

theorem energy_nonnegative_for_test (u du V g dg : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x)
    (hV : Continuous V) (hdg : Continuous dg) (hp : ∀ x, 0 < u x)
    (ha : g a = 0) (hb : g b = 0) :
    0 ≤ ∫ x in a..b, dg x^2+V x*(g x)^2 := by
  rw [energy_identity_for_test u du V g dg a b hu hdu hg hV hdg hp ha hb]
  exact intervalIntegral.integral_nonneg hab (fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end M15.GroundState
