import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500


/- Replayed historical module GravSectionsSixThirteen20261201.lean; source-specific matching recorded separately. -/

/-! M15 SECTION11_COMPLETE, §§11.6–11.13: new exact statements.
No claims about the full gravitational Hessian, projective isogeny degree,
period integration, infinite zeta products or hydraulic boundary geometry
are made by these local theorems. -/

noncomputable section
namespace M15.Semantic502Batch7.GravSectionsSixThirteen20261201

-- (681–682): actual affine map, not just its numerator.
def isogX (u : ℝ) := (u^3+4)/u^2
def isogY (u v : ℝ) := v*(u^3-8)/u^3

theorem isogeny_affine (u v : ℝ) (hu : u ≠ 0) (hv : v^2=u^3+1) :
    (isogY u v)^2=(isogX u)^3-27 := by
  unfold isogX isogY
  have he : v^2*(u^3-8)^2=(u^3+4)^3-27*u^6 := by
    rw [hv]
    ring
  calc
    (v*(u^3-8)/u^3)^2 = (v^2*(u^3-8)^2)/u^6 := by
      field_simp [hu] <;> ring
    _ = ((u^3+4)^3-27*u^6)/u^6 := by rw [he]
    _ = ((u^3+4)/u^2)^3-27 := by field_simp [hu] <;> ring

theorem isogeny_marked_image : isogX 2=3 ∧ isogY 2 3=0 := by
  norm_num [isogX,isogY]

-- (686, 691, 694): modular parameter and reciprocal summand.
def Q (m n : ℝ) := m^2+m*n+n^2
def U (m n : ℝ) := (2*m+n)*(m-n)*(m+2*n)
def D (m n : ℝ) := m^2*n^2*(m+n)^2
def S (m n : ℝ) := 1/2+U m n/(4*Real.sqrt ((Q m n)^3))

theorem eisenstein_norm (m n : ℝ) :
    (m+n/2)^2+(n*Real.sqrt 3/2)^2=Q m n := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold Q
  nlinarith [congrArg (fun t : ℝ => n^2*t) h]

theorem modular_parameter_product (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    (Q m n)^3*S m n*(1-S m n)=27*D m n/16 := by
  have hq : 0 < Q m n := by unfold Q; positivity
  have hq3 : 0 < (Q m n)^3 := pow_pos hq _
  have hs : Real.sqrt ((Q m n)^3) ≠ 0 := (Real.sqrt_pos.2 hq3).ne'
  have he := Real.sq_sqrt hq3.le
  have hd : 4*(Q m n)^3-(U m n)^2=27*D m n := by unfold Q U D; ring
  unfold S
  generalize ht : Real.sqrt ((Q m n)^3) = t at hs he ⊢
  change (Q m n)^3*(1/2+U m n/(4*t))*(1-(1/2+U m n/(4*t)))=27*D m n/16
  calc
    _ = (Q m n)^3*(4*t^2-(U m n)^2)/(16*t^2) := by
      field_simp [hs] <;> ring
    _ = (4*(Q m n)^3-(U m n)^2)/16 := by
      rw [he]
      field_simp [hq.ne'] <;> ring
    _ = _ := by rw [hd]

theorem modular_parameter_range (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    0 < S m n ∧ S m n < 1 := by
  have hq : 0 < Q m n := by unfold Q; positivity
  have hd : 0 < D m n := by unfold D; positivity
  have he := modular_parameter_product m n hm hn
  have hp : 0 < (Q m n)^3*S m n*(1-S m n) := by rw [he]; positivity
  constructor
  · by_contra! h
    have h' : (Q m n)^3*S m n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq.le _) h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h' (by linarith))) hp
  · by_contra! h
    have h' : 0 ≤ (Q m n)^3*S m n := mul_nonneg (pow_nonneg hq.le _) (by linarith)
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h' (by linarith))) hp

theorem modular_reciprocal (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    1/((Q m n)^3*S m n*(1-S m n))=16/(27*D m n) := by
  rw [modular_parameter_product m n hm hn]
  have hd : D m n ≠ 0 := by unfold D; positivity
  field_simp [hd]

-- (696–698, 713, 716): exact hypergeometric coefficient recurrence.
def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff k * ((k:ℝ)+1/6)*((k:ℝ)+5/6)/((k:ℝ)+1)^2

theorem coefficient_positive (k : ℕ) : 0 < coeff k := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih =>
    rw [coeff]
    positivity

theorem picard_fuchs_coefficient (k : ℕ) :
    ((k:ℝ)+1)^2*coeff (k+1)=((k:ℝ)^2+(k:ℝ)+5/36)*coeff k := by
  rw [coeff]
  have h : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp [h] <;> ring

def distanceCoeff (k : ℕ) := (6*(k:ℝ)+1)*coeff k/(2*(k:ℝ)+1)

theorem distance_coefficient (k : ℕ) :
    (2*(k:ℝ)+1)*distanceCoeff k=(6*(k:ℝ)+1)*coeff k := by
  unfold distanceCoeff
  have h : 2*(k:ℝ)+1 ≠ 0 := by positivity
  field_simp [h]

-- (709): the actual marked critical point.
def marked (l : ℝ) := (1+l+Real.sqrt (1-l+l^2))/3

theorem marked_critical (l : ℝ) :
    3*(marked l)^2-2*(1+l)*marked l+l=0 := by
  have h : 0 ≤ 1-l+l^2 := by nlinarith [sq_nonneg (l-1/2)]
  have hs := Real.sq_sqrt h
  unfold marked
  nlinarith

-- (702): Abel identity as an algebraic implication of the two ODEs.
theorem wronskian_equation (s f g fp gp fpp gpp : ℝ)
    (hf : s*(1-s)*fpp+(1-2*s)*fp-5/36*f=0)
    (hg : s*(1-s)*gpp+(1-2*s)*gp-5/36*g=0) :
    s*(1-s)*(g*fpp-f*gpp)+(1-2*s)*(g*fp-f*gp)=0 := by
  linear_combination g*hf-f*hg

-- (721): coefficient comparison of the actual positive roots.
theorem euclidean_charge (u v c : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h1 : u^2+u*v+v^2=1) (h2 : c=(u*v*(u+v))^2) :
    c=4*(1-((v-u)/(v+u))^2)^2/(3+((v-u)/(v+u))^2)^3 := by
  have hsum : v+u ≠ 0 := by positivity
  have hden : 3+((v-u)/(v+u))^2 ≠ 0 := by positivity
  have hA : 1-((v-u)/(v+u))^2=4*u*v/(v+u)^2 := by
    field_simp [hsum] <;> ring
  have hB : 3+((v-u)/(v+u))^2=4/(v+u)^2 := by
    calc
      _ = 4*(u^2+u*v+v^2)/(v+u)^2 := by field_simp [hsum] <;> ring
      _ = _ := by rw [h1]; ring
  rw [hA,hB,h2]
  field_simp [hsum] <;> ring

-- (724–727): exact acceleration derivative at the critical radius.
def acceleration (L C a : ℝ) := a/L^2-2*C/a^5

theorem acceleration_derivative (L C a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (acceleration L C) (1/L^2+10*C/a^6) a := by
  have h := ((hasDerivAt_id a).div_const (L^2)).sub
    ((hasDerivAt_const a (2*C)).div ((hasDerivAt_id a).pow 5) (pow_ne_zero 5 ha))
  convert h using 1
  simp only [Pi.pow_apply, id_eq]
  field_simp [ha] <;> ring

theorem critical_acceleration (L a C : ℝ) (hL : 0 < L) (ha : 0 < a)
    (hr : a^2=2*L^2/3) (hc : C=a^6/(2*L^2)) :
    acceleration L C a=0 := by
  unfold acceleration
  rw [hc]
  field_simp [hL.ne',ha.ne'] <;> ring

theorem critical_linear_derivative (L C a : ℝ) (hL : 0 < L) (ha : 0 < a)
    (hc : C=a^6/(2*L^2)) :
    HasDerivAt (acceleration L C) (6/L^2) a := by
  have h := acceleration_derivative L C a ha.ne'
  have he : 1/L^2+10*C/a^6=6/L^2 := by
    rw [hc]
    field_simp [hL.ne',ha.ne'] <;> ring
  rw [he] at h
  exact h

theorem conformal_growth_rate (L a : ℝ) (hL : 0 < L)
    (hr : a^2=2*L^2/3) : a^2*(6/L^2)=4 := by
  rw [hr]
  field_simp [hL.ne'] <;> ring

-- (729): spectrum at the explicitly chosen circumference 2π.
def eigenvalue (p : ℝ) (n : ℤ) := 4*Real.pi^2*(n:ℝ)^2/p^2-4

theorem spectrum_two_pi (n : ℤ) :
    eigenvalue (2*Real.pi) n=(n:ℝ)^2-4 := by
  unfold eigenvalue
  field_simp [Real.pi_ne_zero] <;> ring

theorem spectrum_negative_zero_positive :
    eigenvalue (2*Real.pi) 0<0 ∧ eigenvalue (2*Real.pi) 1<0 ∧
    eigenvalue (2*Real.pi) (-1)<0 ∧ eigenvalue (2*Real.pi) 2=0 ∧
    eigenvalue (2*Real.pi) (-2)=0 ∧
    (∀ n : ℤ, 2 < (n:ℝ) → 0<eigenvalue (2*Real.pi) n) ∧
    (∀ n : ℤ, (n:ℝ) < -2 → 0<eigenvalue (2*Real.pi) n) := by
  simp only [spectrum_two_pi]
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro n hn
    have h := mul_pos (show 0 < (n:ℝ)-2 by linarith) (show 0 < (n:ℝ)+2 by linarith)
    nlinarith [h]
  · intro n hn
    have h := mul_pos (show 0 < -(n:ℝ)-2 by linarith) (show 0 < -(n:ℝ)+2 by linarith)
    nlinarith [h]

-- (743): strict numerical factor in the Eulerian deficit bound.
theorem eulerian_deficit_strict (d : ℝ) (hd : d^2≤1+Real.pi^2/64) :
    d^2<2 := by
  have hp := Real.pi_lt_four
  have hpos := Real.pi_pos
  have h := mul_pos (sub_pos.mpr hp) (show 0 < 4+Real.pi by linarith)
  nlinarith [h]

end M15.Semantic502Batch7.GravSectionsSixThirteen20261201


#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.isogeny_affine
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.isogeny_marked_image
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.eisenstein_norm
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.modular_parameter_product
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.modular_parameter_range
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.modular_reciprocal
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.coefficient_positive
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.picard_fuchs_coefficient
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.distance_coefficient
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.marked_critical
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.wronskian_equation
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.euclidean_charge
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.acceleration_derivative
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.critical_acceleration
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.critical_linear_derivative
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.conformal_growth_rate
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.spectrum_two_pi
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.spectrum_negative_zero_positive
#print axioms M15.Semantic502Batch7.GravSectionsSixThirteen20261201.eulerian_deficit_strict
