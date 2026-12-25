import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Curvature and harmonic cumulative measures on a radial slice.
The normalization of the curvature measure cancels the common angular factor
4π. The first integral proves the rigidity ODE globally without assuming
ODE uniqueness as an additional hypothesis. -/
set_option linter.unnecessarySeqFocus false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace M15.CurvatureMeasure

variable (R p q : ℝ → ℝ) (a : ℝ)

def harmonicWeight (x : ℝ) : ℝ := 1/(R x)^2
def scalarCurvature (x : ℝ) : ℝ := 2*(1-p x^2-2*R x*q x)/(R x)^2
def curvatureWeight (x : ℝ) : ℝ := -scalarCurvature R p q x * R x^2
def radialODE (x : ℝ) : ℝ := (1-p x^2)/(2*R x)+a^2/(2*R x^3)
def firstIntegral (x : ℝ) : ℝ := R x*(1-p x^2)-a^2/R x

theorem weight_pos (hR : ∀ x, 0 < R x) (x : ℝ) : 0 < harmonicWeight R x := by
  unfold harmonicWeight
  exact div_pos one_pos (pow_pos (hR x) _)
theorem harmonic_cont (hR : ∀ x, 0 < R x) (hc : Continuous R) : Continuous (harmonicWeight R) :=
  continuous_const.div (hc.pow 2) (fun x => pow_ne_zero _ (hR x).ne')
theorem curvature_weight_formula (hR : ∀ x, 0 < R x) (x : ℝ) :
    curvatureWeight R p q x = -2*(1-p x^2-2*R x*q x) := by
  unfold curvatureWeight scalarCurvature
  field_simp [(hR x).ne']
theorem curvature_cont (hR : ∀ x, 0 < R x) (hc : Continuous R) (hp : Continuous p)
    (hq : Continuous q) : Continuous (curvatureWeight R p q) := by
  have e : curvatureWeight R p q = fun x => -2*(1-p x^2-2*R x*q x) := funext (curvature_weight_formula R p q hR)
  rw [e]
  exact continuous_const.mul ((continuous_const.sub (hp.pow 2)).sub ((continuous_const.mul hc).mul hq))
theorem throat_curvature (hR : ∀ x, 0 < R x) (h0 : R 0=a) (hp0 : p 0=0)
    (hq0 : q 0=1/a) : curvatureWeight R p q 0 = 2 := by
  have ha : 0 < a := h0 ▸ hR 0
  rw [curvature_weight_formula R p q hR,h0,hp0,hq0]
  field_simp [ha.ne']
  <;> ring
theorem throat_harmonic (h0 : R 0=a) : harmonicWeight R 0 = 1/a^2 := by simp [harmonicWeight,h0]
theorem density_relation_iff_ode (hR : ∀ x, 0 < R x) (x : ℝ) :
    curvatureWeight R p q x = 2*a^2*harmonicWeight R x ↔ q x = radialODE R p a x := by
  rw [curvature_weight_formula R p q hR]
  unfold harmonicWeight radialODE
  constructor <;> intro h
  · have hh : q x * (2*R x^3) = (1-p x^2)*R x^2 + a^2 := by
      field_simp [(hR x).ne'] at h
      nlinarith
    apply (mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 3 (hR x).ne')))
    rw [hh]
    field_simp [(hR x).ne']
    <;> ring
  · rw [h]
    field_simp [(hR x).ne']
    <;> ring

theorem first_integral_deriv (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (hODE : ∀ x, q x = radialODE R p a x) (x : ℝ) :
    HasDerivAt (firstIntegral R p a) 0 x := by
  have h := ((hp x).mul ((hasDerivAt_const x (1:ℝ)).sub ((hq x).pow 2))).sub
    ((hasDerivAt_const x (a^2)).div (hp x) (hR x).ne')
  convert h using 1
  rw [hODE x]
  unfold radialODE
  field_simp [(hR x).ne']
  <;> ring
theorem first_integral_zero (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (hODE : ∀ x, q x = radialODE R p a x)
    (h0 : R 0=a) (hp0 : p 0=0) (x : ℝ) : firstIntegral R p a x = 0 := by
  have ha : 0 < a := h0 ▸ hR 0
  rw [is_const_of_deriv_eq_zero
    (fun x => (first_integral_deriv R p q a hR hp hq hODE x).differentiableAt)
    (fun x => (first_integral_deriv R p q a hR hp hq hODE x).deriv) x 0]
  unfold firstIntegral
  rw [h0,hp0]
  field_simp [ha.ne']
  <;> ring
theorem slope_first_integral (hR : ∀ x, 0 < R x) {x : ℝ}
    (h : firstIntegral R p a x = 0) : 1-p x^2 = a^2/(R x)^2 := by
  unfold firstIntegral at h
  field_simp [(hR x).ne'] at h ⊢
  nlinarith
theorem acceleration_first_integral (hR : ∀ x, 0 < R x) {x : ℝ}
    (h : 1-p x^2 = a^2/(R x)^2) (hODE : q x = radialODE R p a x) :
    q x = a^2/R x^3 := by
  rw [hODE,radialODE,h]
  field_simp [(hR x).ne']
  <;> ring
theorem radius_times_slope_deriv (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (hR : ∀ x, 0 < R x)
    (h1 : ∀ x, 1-p x^2 = a^2/(R x)^2) (h2 : ∀ x, q x = a^2/R x^3) (x : ℝ) :
    HasDerivAt (fun x => R x*p x) 1 x := by
  have h := (hp x).mul (hq x)
  convert h using 1
  rw [h2 x]
  have hh : R x*(a^2/R x^3) = a^2/R x^2 := by
    field_simp [(hR x).ne']
    <;> ring
  rw [hh,← h1 x]
  ring
theorem radius_times_slope (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (h1 : ∀ x, 1-p x^2 = a^2/(R x)^2)
    (h2 : ∀ x, q x = a^2/R x^3) (hp0 : p 0=0) (x : ℝ) : R x*p x=x := by
  let f := fun x => R x*p x-x
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    convert (radius_times_slope_deriv R p q a hp hq hR h1 h2 s).sub (hasDerivAt_id s) using 1 <;> norm_num
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) x 0
  dsimp [f] at hh
  rw [hp0] at hh
  linarith
theorem radius_sq_of_slope (hp : ∀ x, HasDerivAt R (p x) x)
    (h : ∀ x, R x*p x=x) (h0 : R 0=a) (x : ℝ) : R x^2=a^2+x^2 := by
  let f := fun x => R x^2-x^2
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    convert ((hp s).pow 2).sub ((hasDerivAt_id s).pow 2) using 1
    simp only [id_eq,Nat.cast_ofNat,pow_one]
    norm_num
    nlinarith [h s]
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) x 0
  dsimp [f] at hh
  rw [h0] at hh
  linarith
theorem radius_rigidity (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (hODE : ∀ x, q x = radialODE R p a x)
    (h0 : R 0=a) (hp0 : p 0=0) : R = fun x => Real.sqrt (a^2+x^2) := by
  have h1 (x : ℝ) := slope_first_integral R p a hR (first_integral_zero R p q a hR hp hq hODE h0 hp0 x)
  have h2 (x : ℝ) := acceleration_first_integral R p q a hR (h1 x) (hODE x)
  have h3 (x : ℝ) := radius_times_slope R p q a hR hp hq h1 h2 hp0 x
  funext x
  rw [← radius_sq_of_slope R p a hp h3 h0 x,Real.sqrt_sq (hR x).le]

def cumulative (f : ℝ → ℝ) (b : ℝ) : ℝ := ∫ x in Iic b, f x
def total (f : ℝ → ℝ) : ℝ := ∫ x, f x
def fraction (f : ℝ → ℝ) (b : ℝ) : ℝ := cumulative f b / total f

theorem cumulative_deriv (f : ℝ → ℝ) (hf : Continuous f) (hi : Integrable f) (b : ℝ) :
    HasDerivAt (cumulative f) (f b) b := by
  have hd := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 b)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add (cumulative f 0)
  have he : (fun b => cumulative f 0 + ∫ x in (0:ℝ)..b, f x) = cumulative f := by
    funext b
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn) (hi.integrableOn)]
    unfold cumulative
    ring
  rw [he] at hd
  exact hd
theorem fraction_deriv (f : ℝ → ℝ) (hf : Continuous f) (hi : Integrable f) (b : ℝ) :
    HasDerivAt (fraction f) (f b/total f) b := (cumulative_deriv f hf hi b).div_const _
theorem fractions_equal_densities (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable f) (hgi : Integrable g) (h : fraction f = fraction g) (x : ℝ) :
    f x/total f=g x/total g := by
  rw [← (fraction_deriv f hf hfi x).deriv,← (fraction_deriv g hg hgi x).deriv,h]
theorem fractions_scale (f : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) :
    fraction (fun x => c*f x) = fraction f := by
  funext x
  unfold fraction cumulative total
  rw [integral_const_mul,integral_const_mul]
  by_cases h : (∫ x, f x)=0
  · simp [h]
  · field_simp [hc,h]
    <;> ring
theorem normalized_density_constant (hR : ∀ x, 0 < R x) (hc : Continuous R)
    (hp : Continuous p) (hq : Continuous q)
    (hH : Integrable (harmonicWeight R)) (hK : Integrable (curvatureWeight R p q))
    (hHpos : 0 < total (harmonicWeight R)) (hKpos : 0 < total (curvatureWeight R p q))
    (h0 : R 0=a) (hp0 : p 0=0) (hq0 : q 0=1/a)
    (he : fraction (curvatureWeight R p q) = fraction (harmonicWeight R)) (x : ℝ) :
    curvatureWeight R p q x = 2*a^2*harmonicWeight R x := by
  have ha : 0 < a := h0 ▸ hR 0
  have h (x : ℝ) := fractions_equal_densities _ _ (curvature_cont R p q hR hc hp hq)
    (harmonic_cont R hR hc) hK hH he x
  have hh := h 0
  rw [throat_curvature R p q a hR h0 hp0 hq0,throat_harmonic R a h0] at hh
  have ht : total (curvatureWeight R p q) = 2*a^2*total (harmonicWeight R) := by
    field_simp [hHpos.ne',hKpos.ne',ha.ne'] at hh
    nlinarith
  have hx := h x
  rw [ht] at hx
  field_simp [hHpos.ne',ha.ne'] at hx
  nlinarith
theorem fractions_force_ellis (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (hqc : Continuous q)
    (hH : Integrable (harmonicWeight R)) (hK : Integrable (curvatureWeight R p q))
    (hHpos : 0 < total (harmonicWeight R)) (hKpos : 0 < total (curvatureWeight R p q))
    (h0 : R 0=a) (hp0 : p 0=0) (hq0 : q 0=1/a)
    (he : fraction (curvatureWeight R p q) = fraction (harmonicWeight R)) :
    R = fun x => Real.sqrt (a^2+x^2) := by
  apply radius_rigidity R p q a hR hp hq _ h0 hp0
  intro x
  apply (density_relation_iff_ode R p q a hR x).mp
  exact normalized_density_constant R p q a hR
    (continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hq x).continuousAt) hqc
    hH hK hHpos hKpos h0 hp0 hq0 he x

def ellisRadius (a x : ℝ) : ℝ := Real.sqrt (a^2+x^2)
def ellisSlope (a x : ℝ) : ℝ := x/ellisRadius a x
def ellisAccel (a x : ℝ) : ℝ := a^2/(ellisRadius a x)^3

theorem ellis_radius_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < ellisRadius a x := by
  unfold ellisRadius
  exact Real.sqrt_pos.mpr (by positivity)
theorem ellis_radius_sq (a x : ℝ) : ellisRadius a x^2=a^2+x^2 := Real.sq_sqrt (by positivity)
theorem ellis_radius_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (ellisRadius a) (ellisSlope a x) x := by
  have h := ((hasDerivAt_const x (a^2)).add ((hasDerivAt_id x).pow 2)).sqrt
    (by simp only [id_eq]; positivity : a^2+(id x)^2 ≠ 0)
  convert h using 1
  simp [ellisSlope,ellisRadius]
  field_simp [show Real.sqrt (a^2+x^2) ≠ 0 from (ellis_radius_pos ha x).ne']
  <;> ring
theorem ellis_slope_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (ellisSlope a) (ellisAccel a x) x := by
  have h := (hasDerivAt_id x).div (ellis_radius_deriv ha x) (ellis_radius_pos ha x).ne'
  convert h using 1
  unfold ellisAccel ellisSlope
  simp only [id_eq]
  field_simp [(ellis_radius_pos ha x).ne']
  have hh := ellis_radius_sq a x
  linear_combination -(ellisRadius a x)^3 * hh
theorem ellis_slope_identity {a : ℝ} (ha : 0 < a) (x : ℝ) :
    1-ellisSlope a x^2=a^2/(ellisRadius a x)^2 := by
  unfold ellisSlope
  field_simp [(ellis_radius_pos ha x).ne']
  nlinarith [ellis_radius_sq a x]
theorem ellis_ODE {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ellisAccel a x = radialODE (ellisRadius a) (ellisSlope a) a x := by
  unfold radialODE ellisAccel
  rw [ellis_slope_identity ha x]
  field_simp [(ellis_radius_pos ha x).ne']
  <;> ring
theorem ellis_density {a : ℝ} (ha : 0 < a) (x : ℝ) :
    curvatureWeight (ellisRadius a) (ellisSlope a) (ellisAccel a) x =
      2*a^2*harmonicWeight (ellisRadius a) x :=
  (density_relation_iff_ode _ _ _ a (ellis_radius_pos ha) x).mpr (ellis_ODE ha x)
theorem ellis_fractions_equal {a : ℝ} (ha : 0 < a) :
    fraction (curvatureWeight (ellisRadius a) (ellisSlope a) (ellisAccel a)) =
    fraction (harmonicWeight (ellisRadius a)) := by
  have h : curvatureWeight (ellisRadius a) (ellisSlope a) (ellisAccel a) =
      fun x => (2*a^2)*harmonicWeight (ellisRadius a) x := funext (ellis_density ha)
  rw [h,fractions_scale _ _ (by positivity)]
theorem curvature_harmonic_equiv (hR : ∀ x, 0 < R x) (hp : ∀ x, HasDerivAt R (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) (hqc : Continuous q)
    (hH : Integrable (harmonicWeight R)) (hK : Integrable (curvatureWeight R p q))
    (hHpos : 0 < total (harmonicWeight R)) (hKpos : 0 < total (curvatureWeight R p q))
    (h0 : R 0=a) (hp0 : p 0=0) (hq0 : q 0=1/a) :
    fraction (curvatureWeight R p q) = fraction (harmonicWeight R) ↔ R = ellisRadius a := by
  have ha : 0 < a := h0 ▸ hR 0
  constructor
  · exact fractions_force_ellis R p q a hR hp hq hqc hH hK hHpos hKpos h0 hp0 hq0
  · intro h
    subst R
    have ep : p = ellisSlope a := funext fun x => (hp x).unique (ellis_radius_deriv ha x)
    subst p
    have eq : q = ellisAccel a := funext fun x => (hq x).unique (ellis_slope_deriv ha x)
    subst q
    exact ellis_fractions_equal ha

end M15.CurvatureMeasure
