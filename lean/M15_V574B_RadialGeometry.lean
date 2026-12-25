import M15_V574_CurvatureMeasure
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
open MeasureTheory Set
open scoped BigOperators
namespace M15.CurvatureMeasure
namespace Geometry

/- Coordinates (ℓ,θ,φ); all formulas on the nonpolar chart. -/
abbrev I := Fin 3

def metric (r s : ℝ) (i j : I) : ℝ :=
  if i=j then match i.val with
  | 0 => 1
  | 1 => r^2
  | _ => r^2*s^2
  else 0

def metricInv (r s : ℝ) (i j : I) : ℝ :=
  if i=j then (metric r s i j)⁻¹ else 0

def metricD (r p s c : ℝ) (k i j : I) : ℝ :=
  if i=j then match k.val,i.val with
  | 0,1 => 2*r*p
  | 0,2 => 2*r*p*s^2
  | 1,2 => 2*r^2*s*c
  | _,_ => 0
  else 0

def connection (r p s c : ℝ) (i j k : I) : ℝ :=
  match i.val,j.val,k.val with
  | 0,1,1 => -r*p
  | 0,2,2 => -r*p*s^2
  | 1,0,1 | 1,1,0 | 2,0,2 | 2,2,0 => p/r
  | 1,2,2 => -s*c
  | 2,1,2 | 2,2,1 => c/s
  | _,_,_ => 0

def christoffel (r p s c : ℝ) (i j k : I) : ℝ :=
  (1/2:ℝ) * ∑ m : I, metricInv r s i m *
    (metricD r p s c j m k + metricD r p s c k m j - metricD r p s c m j k)

theorem inverse_metric (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (i j : I) :
    ∑ m : I, metric r s i m * metricInv r s m j = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three,metric,metricInv,hr,hs,mul_ne_zero,pow_ne_zero] <;> field_simp [hr,hs] <;> ring

theorem connection_from_metric (r p s c : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (i j k : I) :
    christoffel r p s c i j k = connection r p s c i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,christoffel,metricInv,metric,metricD,connection] <;>
    field_simp [hr,hs] <;> ring

theorem metric_radial_deriv (R : ℝ → ℝ) (x p θ : ℝ) (h : HasDerivAt R p x) (i j : I) :
    HasDerivAt (fun y => metric (R y) (Real.sin θ) i j)
      (metricD (R x) p (Real.sin θ) (Real.cos θ) 0 i j) x := by
  fin_cases i <;> fin_cases j <;> simp [metric,metricD] <;>
    first
    | exact hasDerivAt_const _ _
    | (convert h.pow 2 using 1 <;> ring; done)
    | (convert (h.pow 2).mul_const (Real.sin θ^2) using 1 <;> ring; done)

theorem metric_angular_deriv (r θ : ℝ) (i j : I) :
    HasDerivAt (fun t => metric r (Real.sin t) i j)
      (metricD r 0 (Real.sin θ) (Real.cos θ) 1 i j) θ := by
  fin_cases i <;> fin_cases j <;> simp [metric,metricD] <;>
    first
    | exact hasDerivAt_const _ _
    | (convert ((Real.hasDerivAt_sin θ).pow 2).const_mul (r^2) using 1 <;> ring; done)

def connectionD (r p q s c : ℝ) (d i j k : I) : ℝ :=
  match d.val,i.val,j.val,k.val with
  | 0,0,1,1 => -(p^2+r*q)
  | 0,0,2,2 => -(p^2+r*q)*s^2
  | 0,1,0,1 | 0,1,1,0 | 0,2,0,2 | 0,2,2,0 => (q*r-p^2)/r^2
  | 1,0,2,2 => -2*r*p*s*c
  | 1,1,2,2 => s^2-c^2
  | 1,2,1,2 | 1,2,2,1 => -(s^2+c^2)/s^2
  | _,_,_,_ => 0

theorem connection_radial_deriv (R P : ℝ → ℝ) (x q θ : ℝ)
    (hR : HasDerivAt R (P x) x) (hP : HasDerivAt P q x) (hr : R x ≠ 0) (i j k : I) :
    HasDerivAt (fun y => connection (R y) (P y) (Real.sin θ) (Real.cos θ) i j k)
      (connectionD (R x) (P x) q (Real.sin θ) (Real.cos θ) 0 i j k) x := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [connection,connectionD] <;>
    first
    | exact hasDerivAt_const _ _
    | (convert (hR.neg.mul hP) using 1 <;> ring; done)
    | (convert ((hR.mul hP).mul_const (Real.sin θ^2)).neg using 1 <;> (try funext y) <;> ring; done)
    | (convert (hP.div hR hr) using 1 <;> ring; done)

theorem connection_angular_deriv (r p θ : ℝ) (hs : Real.sin θ ≠ 0) (i j k : I) :
    HasDerivAt (fun t => connection r p (Real.sin t) (Real.cos t) i j k)
      (connectionD r p 0 (Real.sin θ) (Real.cos θ) 1 i j k) θ := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [connection,connectionD] <;>
    first
    | exact hasDerivAt_const _ _
    | (convert ((Real.hasDerivAt_sin θ).pow 2).const_mul (-r*p) using 1 <;> ring; done)
    | (convert ((Real.hasDerivAt_sin θ).neg.mul (Real.hasDerivAt_cos θ)) using 1 <;> ring; done)
    | (convert ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs) using 1 <;> (try rfl) <;> field_simp [hs] <;> nlinarith [Real.sin_sq_add_cos_sq θ]; done)

def riemann (r p q s c : ℝ) (i j k l : I) : ℝ :=
  connectionD r p q s c k i l j - connectionD r p q s c l i k j +
  ∑ m : I, (connection r p s c i k m * connection r p s c m l j -
    connection r p s c i l m * connection r p s c m k j)

def sectional (r p q s c : ℝ) (i j : I) : ℝ :=
  riemann r p q s c i j i j / metric r s j j

theorem radial_section_one (r p q s c : ℝ) (hr : r ≠ 0) :
    sectional r p q s c 0 1 = -q/r := by
  norm_num [sectional,riemann,connectionD,connection,metric,Fin.sum_univ_three]
  field_simp [hr]
  <;> ring

theorem radial_section_two (r p q s c : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    sectional r p q s c 0 2 = -q/r := by
  norm_num [sectional,riemann,connectionD,connection,metric,Fin.sum_univ_three]
  field_simp [hr,hs]
  <;> ring

theorem tangential_section (r p q s c : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hsc : s^2+c^2=1) :
    sectional r p q s c 1 2 = (1-p^2)/r^2 := by
  norm_num [sectional,riemann,connectionD,connection,metric,Fin.sum_univ_three]
  field_simp [hr,hs]
  nlinarith [congrArg (fun z : ℝ => s^2*z) hsc]

def scalar (r p q s c : ℝ) : ℝ :=
  2*(sectional r p q s c 0 1 + sectional r p q s c 0 2 + sectional r p q s c 1 2)

theorem scalar_from_metric (r p q θ : ℝ) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    scalar r p q (Real.sin θ) (Real.cos θ) = 2*(1-p^2-2*r*q)/r^2 := by
  unfold scalar
  rw [radial_section_one _ _ _ _ _ hr,radial_section_two _ _ _ _ _ hr hs,
    tangential_section _ _ _ _ _ hr hs (Real.sin_sq_add_cos_sq θ)]
  field_simp [hr]
  <;> ring

def determinant (r s : ℝ) : ℝ := metric r s 0 0 * metric r s 1 1 * metric r s 2 2

theorem volume_element (r θ : ℝ) (hθ : 0 ≤ Real.sin θ) :
    Real.sqrt (determinant r (Real.sin θ)) = r^2*Real.sin θ := by
  have he : determinant r (Real.sin θ) = (r^2*Real.sin θ)^2 := by
    norm_num [determinant,metric]
    ring
  rw [he,Real.sqrt_sq (mul_nonneg (sq_nonneg _) hθ)]

theorem angular_integral (r : ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ _φ in (0:ℝ)..(2*Real.pi),
      Real.sqrt (determinant r (Real.sin θ))) = 4*Real.pi*r^2 := by
  rw [intervalIntegral.integral_congr (g := fun θ => (2*Real.pi)*(r^2*Real.sin θ)) (fun θ hθ => by
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [volume_element r θ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
    simp [intervalIntegral.integral_const,smul_eq_mul]; ring)]
  simp only [← mul_assoc,intervalIntegral.integral_const_mul,integral_sin,Real.cos_zero,Real.cos_pi]
  ring

theorem angular_scalar_weight (R P Q : ℝ → ℝ) (x : ℝ) (hR : 0 < R x) :
    (∫ θ in (0:ℝ)..Real.pi, ∫ _φ in (0:ℝ)..(2*Real.pi),
      -scalarCurvature R P Q x * Real.sqrt (determinant (R x) (Real.sin θ))) =
        4*Real.pi*curvatureWeight R P Q x := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [angular_integral]
  unfold curvatureWeight
  ring

end Geometry
end M15.CurvatureMeasure
