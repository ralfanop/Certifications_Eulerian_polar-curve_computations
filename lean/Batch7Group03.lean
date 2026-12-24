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


/- Replayed historical module GravAngularResidueCosmology20261201.lean; source-specific matching recorded separately. -/
noncomputable section
namespace M15.Semantic502Batch7.GravAngularResidueCosmology20261201

def G (u : ℝ) := 1/Real.sqrt (1-4*u)
def G2 (u : ℝ) := 2*u*(2*u+1)/Real.sqrt ((1-4*u)^5)

theorem G_eighth : G (1/8)=Real.sqrt 2 := by
  unfold G
  rw [show (1:ℝ)-4*(1/8)=1/2 by norm_num, Real.sqrt_div (by norm_num : (0:ℝ)≤1), Real.sqrt_one]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h]

theorem G2_eighth : G2 (1/8)=5*Real.sqrt 2/4 := by
  unfold G2
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have he : Real.sqrt ((1-4*(1/8:ℝ))^5)=1/(4*Real.sqrt 2) := by
    rw [show ((1:ℝ)-4*(1/8))^5=1/32 by norm_num, Real.sqrt_div (by norm_num : (0:ℝ)≤1), Real.sqrt_one]
    have h32 : Real.sqrt 32=4*Real.sqrt 2 := by
      calc
        Real.sqrt 32=Real.sqrt (16*2) := by norm_num
        _=4*Real.sqrt 2 := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤16), show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq_eq_abs]; norm_num]
    rw [h32]
  rw [he]
  field_simp [h] <;> ring

theorem G_six_ratio : (G (1/8))^6/((G (1/8))^6-1)=8/7 := by
  rw [G_eighth,show (Real.sqrt 2)^6=((Real.sqrt 2)^2)^3 by ring, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

-- Pochhammer coefficients at z=-1/2; the actual pole argument has slope two.
def residueCoeff (b d2 d0 : ℚ) := -d2*b^2/16-d0*b/4

theorem polar_coefficients (b d2 d0 : ℚ) :
    residueCoeff b d2 d0 =
      d2*((-1/2)*(-1/2+1))*b^2/(2*2)+d0*(-1/2)*b/2 := by
  unfold residueCoeff
  ring

theorem residue_scalar : residueCoeff 5 1 0 = -25/16 := by norm_num [residueCoeff]
theorem residue_tensor : residueCoeff 1 2 (-8) = 15/8 := by norm_num [residueCoeff]
theorem residue_sum : residueCoeff 5 1 0+residueCoeff 1 2 (-8)=5/16 := by norm_num [residueCoeff]

-- Null-energy obstruction once the geometric contraction is established.
theorem null_throat_obstruction (r rdd k p : ℝ) (hr : 0<r) (hdd : 0<rdd)
    (hk : k ≠ 0) : -2*rdd/r*k^2 ≠ p^2 := by
  have h : -2*rdd/r<0 := div_neg_of_neg_of_pos (by linarith) hr
  have hk2 : 0<k^2 := sq_pos_of_ne_zero hk
  have hn := mul_neg_of_neg_of_pos h hk2
  intro he
  rw [he] at hn
  exact (not_lt_of_ge (sq_nonneg p)) hn

theorem massive_velocity_normalization (a p : ℝ) (ha : a ≠ 0) :
    -(Real.sqrt (1+p^2/a^2))^2 + a^2*(p/a^2)^2 = -1 := by
  rw [Real.sq_sqrt (by positivity : 0≤1+p^2/a^2)]
  field_simp [ha] <;> ring

theorem tidal_static_limit (L a C : ℝ) (hL : L ≠ 0) (ha : a ≠ 0)
    (hc : C=a^6/(2*L^2)) :
    -1/L^2+2*C/a^6=0 := by
  rw [hc]
  field_simp [ha,hL] <;> ring

-- Conformal duration is not periodic time: the strict forward reach condition.
theorem antipodal_reach_condition (T : ℝ) :
    Real.pi<T/2 ↔ 2*Real.pi<T := by constructor <;> intro h <;> linarith

end M15.Semantic502Batch7.GravAngularResidueCosmology20261201


#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.G_eighth
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.G2_eighth
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.G_six_ratio
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.polar_coefficients
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.residue_scalar
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.residue_tensor
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.residue_sum
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.null_throat_obstruction
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.massive_velocity_normalization
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.tidal_static_limit
#print axioms M15.Semantic502Batch7.GravAngularResidueCosmology20261201.antipodal_reach_condition
