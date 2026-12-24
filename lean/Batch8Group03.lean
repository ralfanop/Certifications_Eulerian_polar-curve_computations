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

/- Historical source: CircuitActionReduction.lean; manually checked semantic scope recorded in ledger. -/

/-!
M15, DEDEKIND_COMPLETE (2026-12-15), 15.tex SHA256
b2390f9924798802953479dedfc27513e24ac4cfe2dcccd045ee94a5d6cfa4dc.
Scalar and finite-dimensional proof obligations from the axion circuit,
action comparison, Maxwell junction and fermionic variational selection.
Geometric PDE/ODE existence, integral identities and analytic continuation
are not asserted by the algebraic reductions.
-/
noncomputable section
set_option maxHeartbeats 0
namespace M15.Semantic504Batch8.CircuitActionReduction

def dimFactor (D : ℝ) : ℝ := 2*(D-1)/(D-2)
def radialScale (D a : ℝ) (k : ℕ) : ℝ := (D-2)*a^k
def circuitXi (w m C : ℝ) : ℝ := 2*(w+2*(2*m+1))^2-4*w^2+C^2
def renAction (B Q Ω : ℝ) : ℝ := Real.pi*Ω*Q^2/B
def fixedFluxAction (Q Ω X : ℝ) : ℝ := Real.pi * Ω * |Q| * Real.sqrt X
def radialBoundary (B u Ω D : ℝ) : ℝ := 4*Ω*(D-1)*B*(1-Real.sqrt (1-u))

theorem dim_factor_excess (D : ℝ) (hD : 2 < D) :
    dimFactor D = 2 + 2/(D-2) := by
  unfold dimFactor
  field_simp [show D-2 ≠ 0 by linarith] <;> ring

theorem dim_factor_above_two (D : ℝ) (hD : 2 < D) :
    2 < dimFactor D := by
  rw [dim_factor_excess D hD]
  have h : 0 < 2/(D-2) := div_pos (by norm_num) (by linarith)
  linarith

theorem dim_factor_strict_decrease (D E : ℝ) (hD : 2 < D) (hDE : D < E) :
    dimFactor E < dimFactor D := by
  rw [dim_factor_excess D hD, dim_factor_excess E (by linarith)]
  have h : 2/(E-2) < 2/(D-2) := by
    apply (div_lt_div_iff₀ (by linarith : 0 < E-2) (by linarith : 0 < D-2)).2
    linarith
  linarith

theorem dim_factor_six : dimFactor 6 = 5/2 := by norm_num [dimFactor]

theorem radial_scale_pos (D a : ℝ) (k : ℕ) (hD : 2 < D) (ha : 0 < a) :
    0 < radialScale D a k := by
  unfold radialScale
  exact mul_pos (by linarith) (pow_pos ha _)

theorem throat_constraint_scaled (D a : ℝ) (k : ℕ) (hD : 2 < D) :
    radialScale D a k ^ 2 * dimFactor D =
    2*(D-1)*(D-2)*a^(2*k) := by
  unfold radialScale dimFactor
  rw [show 2*k=k*2 by omega, pow_mul]
  field_simp [show D-2 ≠ 0 by linarith] <;> ring

theorem admissible_radius_iff (w m : ℝ) (hw : 0 < w) :
    1 < 1/2 + (2*m+1)/w ↔ w < 4*m+2 := by
  constructor
  · intro h
    have ht : 1/2 < (2*m+1)/w := by linarith
    have h' := (lt_div_iff₀ hw).1 ht
    linarith
  · intro h
    have ht : 1/2 < (2*m+1)/w := (lt_div_iff₀ hw).2 (by linarith)
    linarith

theorem spin_phase_radius (w m x : ℝ) (hw : 0 < w)
    (h : w*Real.pi*(2*x-1)/2 = (2*m+1)*Real.pi) :
    x = 1/2 + (2*m+1)/w := by
  have hp := Real.pi_pos
  have h' : w*(2*x-1)/2 = 2*m+1 := by
    have he : (w*(2*x-1)/2)*Real.pi = (2*m+1)*Real.pi := by linear_combination h
    exact mul_right_cancel₀ (ne_of_gt hp) he
  have hh : x-1/2=(2*m+1)/w := (eq_div_iff (ne_of_gt hw)).2 (by nlinarith)
  linarith

theorem spin_phase_radius_direct (w m : ℝ) (hw : 0 < w) :
    w*Real.pi*(2*(1/2+(2*m+1)/w)-1)/2 = (2*m+1)*Real.pi := by
  field_simp [ne_of_gt hw] <;> ring

theorem radius_golden_cosh : (1/2:ℝ)+(2*0+1)/1 = 3/2 := by norm_num

theorem golden_sinh_square (u : ℝ) (h : (3/2:ℝ)^2-u^2=1) :
    u^2=5/4 := by nlinarith

theorem golden_speed_charge_squares (B v q : ℝ)
    (hv : v^2=5*B^2) (hq : q^2=144*B^2) :
    v^2+q^2/16=14*B^2 := by linarith

theorem flux_ratio_from_charges (B v q Q I C : ℝ) (hB : 0 < B)
    (hI : 0 < I) (hv : v^2=5*B^2) (hq : q^2=144*B^2)
    (hQ : Q^2=v^2+q^2/I+B^2*C^2) :
    Q^2/v^2=1+144/(5*I)+C^2/5 := by
  have hb : B^2 ≠ 0 := pow_ne_zero _ (ne_of_gt hB)
  rw [hQ,hv,hq]
  field_simp [ne_of_gt hI,hb,ne_of_gt hB] <;> ring

theorem flux_trace_ratio (C : ℝ) :
    (1:ℝ)+144/(5*16)+C^2/5=(14+C^2)/5 := by ring

theorem action_density_trace_reversal (R v q Q A : ℝ) (hA : A ≠ 0)
    (hR : R=(v^2+q^2/16-Q^2)/(2*A)) :
    -R+(v^2+q^2/16+Q^2)/(2*A)=Q^2/A := by
  rw [hR]
  field_simp [hA] <;> ring

theorem fixed_flux_eliminate_scale (B Q Ω X : ℝ) (hB : 0 < B) (hX : 0 ≤ X)
    (hQ : Q^2=B^2*X) :
    renAction B Q Ω = fixedFluxAction Q Ω X := by
  have hroot : |Q|=B*Real.sqrt X := by
    have hs := Real.sq_sqrt hX
    have ha := sq_abs Q
    have hp : 0 ≤ B*Real.sqrt X := mul_nonneg hB.le (Real.sqrt_nonneg _)
    have hab : 0 ≤ |Q| := abs_nonneg _
    have hh : (B*Real.sqrt X)^2=Q^2 := by rw [mul_pow,hs,hQ]
    have hz : (|Q|-B*Real.sqrt X)*(|Q|+B*Real.sqrt X)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz <;> linarith
  unfold renAction fixedFluxAction
  rw [hQ,hroot]
  calc
    Real.pi * Ω * (B^2*X) / B = Real.pi * Ω * B * X := by
      field_simp [ne_of_gt hB] <;> ring
    _ = Real.pi * Ω * B * (Real.sqrt X)^2 := by rw [Real.sq_sqrt hX]
    _ = _ := by ring

theorem fixed_throat_action_increase (B Ω X Y : ℝ) (hB : 0 < B) (hΩ : 0 < Ω)
    (hXY : X < Y) :
    Real.pi*Ω*B*X < Real.pi*Ω*B*Y := by
  exact mul_lt_mul_of_pos_left hXY (mul_pos (mul_pos Real.pi_pos hΩ) hB)

theorem fixed_flux_action_increase (Q Ω X Y : ℝ) (hQ : Q ≠ 0) (hΩ : 0 < Ω)
    (hX : 0 ≤ X) (hXY : X < Y) :
    fixedFluxAction Q Ω X < fixedFluxAction Q Ω Y := by
  unfold fixedFluxAction
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hX hXY)
    (mul_pos (mul_pos Real.pi_pos hΩ) (abs_pos.mpr hQ))

theorem boundary_rationalisation (u : ℝ) (hu : u ≤ 1) :
    1-Real.sqrt (1-u)=u/(1+Real.sqrt (1-u)) := by
  have h := Real.sq_sqrt (show 0 ≤ 1-u by linarith)
  have hn := Real.sqrt_nonneg (1-u)
  apply (eq_div_iff (show 1+Real.sqrt (1-u) ≠ 0 by linarith)).2
  nlinarith

theorem six_dimensional_flux (a Q : ℝ) (ha : 0 < a)
    (hQ : Q^2=(4*a^4)^2*(14+dimFactor 6)) :
    |Q|=2*Real.sqrt 66*a^4 := by
  rw [dim_factor_six] at hQ
  have hh : (2*Real.sqrt 66*a^4)^2=Q^2 := by
    rw [hQ]
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (66:ℝ))
    calc
      _ = 4*(Real.sqrt 66)^2*a^8 := by ring
      _ = _ := by rw [hs]; ring
  have hn : 0 ≤ 2*Real.sqrt 66*a^4 := by positivity
  have hab := abs_nonneg Q
  have hsq := sq_abs Q
  have hz : (|Q|-2*Real.sqrt 66*a^4)*(|Q|+2*Real.sqrt 66*a^4)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with hz | hz <;> linarith

theorem opposite_lift_length_from_speed (T v q w x u : ℝ)
    (hv : T*v=2*Real.pi*w*u) (hq : T*q=8*Real.pi*w*x)
    (hxu : x^2-u^2=1) :
    T^2*(v^2+q^2/16)=4*Real.pi^2*w^2*(2*x^2-1) := by
  calc
    _ = (T*v)^2+(T*q)^2/16 := by ring
    _ = _ := by rw [hv,hq]; linear_combination (-4*Real.pi^2*w^2)*hxu

theorem vertical_charge_length (T q : ℝ) (hT : 0 ≤ T) :
    Real.sqrt (T^2*(q^2/16))=T*|q|/4 := by
  have h : T^2*(q^2/16)=(T*|q|/4)^2 := by rw [div_pow,mul_pow,sq_abs]; ring
  rw [h,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0 ≤ T*|q|/4)]

theorem wick_speed_nonzero (v a : ℝ) (k : ℕ) (hv : 0 < v) (ha : 0 < a) :
    0 < v/a^k := div_pos hv (pow_pos ha _)

end M15.Semantic504Batch8.CircuitActionReduction

#print axioms M15.Semantic504Batch8.CircuitActionReduction.dim_factor_excess
#print axioms M15.Semantic504Batch8.CircuitActionReduction.dim_factor_above_two
#print axioms M15.Semantic504Batch8.CircuitActionReduction.dim_factor_strict_decrease
#print axioms M15.Semantic504Batch8.CircuitActionReduction.dim_factor_six
#print axioms M15.Semantic504Batch8.CircuitActionReduction.radial_scale_pos
#print axioms M15.Semantic504Batch8.CircuitActionReduction.throat_constraint_scaled
#print axioms M15.Semantic504Batch8.CircuitActionReduction.admissible_radius_iff
#print axioms M15.Semantic504Batch8.CircuitActionReduction.spin_phase_radius
#print axioms M15.Semantic504Batch8.CircuitActionReduction.spin_phase_radius_direct
#print axioms M15.Semantic504Batch8.CircuitActionReduction.radius_golden_cosh
#print axioms M15.Semantic504Batch8.CircuitActionReduction.golden_sinh_square
#print axioms M15.Semantic504Batch8.CircuitActionReduction.golden_speed_charge_squares
#print axioms M15.Semantic504Batch8.CircuitActionReduction.flux_ratio_from_charges
#print axioms M15.Semantic504Batch8.CircuitActionReduction.flux_trace_ratio
#print axioms M15.Semantic504Batch8.CircuitActionReduction.action_density_trace_reversal
#print axioms M15.Semantic504Batch8.CircuitActionReduction.fixed_flux_eliminate_scale
#print axioms M15.Semantic504Batch8.CircuitActionReduction.fixed_throat_action_increase
#print axioms M15.Semantic504Batch8.CircuitActionReduction.fixed_flux_action_increase
#print axioms M15.Semantic504Batch8.CircuitActionReduction.boundary_rationalisation
#print axioms M15.Semantic504Batch8.CircuitActionReduction.six_dimensional_flux
#print axioms M15.Semantic504Batch8.CircuitActionReduction.opposite_lift_length_from_speed
#print axioms M15.Semantic504Batch8.CircuitActionReduction.vertical_charge_length
#print axioms M15.Semantic504Batch8.CircuitActionReduction.wick_speed_nonzero
