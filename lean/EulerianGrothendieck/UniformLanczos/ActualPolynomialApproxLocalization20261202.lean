import UniformLanczos.ActualContinuousFreud20261202
import UniformLanczos.ActualSpectralFreudBridge20261202
import UniformLanczos.ActualMultiplierDifference20261202
import UniformLanczos.ActualJacobiBandwidth20261202

noncomputable section
open Polynomial
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContinuousCalculus20261202
open UniformLanczos.ActualContinuousFreud20261202
open UniformLanczos.ActualPolynomialCalculus20261202
open UniformLanczos.ActualSpectralFreudBridge20261202
open UniformLanczos.ActualMultiplierDifference20261202
open UniformLanczos.ActualJacobiBandwidth20261202
namespace UniformLanczos.ActualPolynomialApproxLocalization20261202

theorem polynomial_restriction_entry (M : ℕ) [Fact (4≤M)] (p : ℝ[X]) (i j : ℕ) :
    continuousJacobi M (restrictFunction p.eval p.continuous) (lp.single 2 j (1:ℝ)) i =
      polynomialOperator M p (lp.single 2 j (1:ℝ)) i := by
  rw [actual_continuous_integral,polynomial_integral_entry]

theorem continuous_entry_difference_bound (M : ℕ) [Fact (4≤M)]
    (f g : C(supportInterval,ℝ)) (i j : ℕ) :
    ‖continuousJacobi M f (lp.single 2 j (1:ℝ)) i -
      continuousJacobi M g (lp.single 2 j (1:ℝ)) i‖ ≤ ‖f-g‖ := by
  let v : SeqH := lp.single 2 j (1:ℝ)
  have hv : ‖v‖=1 := by
    dsimp [v]
    rw [lp.norm_single (by norm_num)]
    norm_num
  let T := continuousJacobi M f-continuousJacobi M g
  change ‖(continuousJacobi M f v) i-(continuousJacobi M g v) i‖≤_
  have h : (T v) i=(continuousJacobi M f v) i-(continuousJacobi M g v) i := by
    simp [T,ContinuousLinearMap.sub_apply,lp.coeFn_sub]
  rw [← h]
  calc
    _ ≤ ‖T v‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖T‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖T‖ := by rw [hv,mul_one]
    _ ≤ _ := continuous_lipschitz M f g

/-- A uniform polynomial approximation gives a quantitative off-band
bound on the actual infinite Jacobi functional calculus. -/
theorem offband_approximation_bound (M : ℕ) [Fact (4≤M)]
    (f : C(supportInterval,ℝ)) (p : ℝ[X]) (i j : ℕ)
    (hij : p.natDegree + j < i) :
    ‖continuousJacobi M f (lp.single 2 j (1:ℝ)) i‖ ≤
      ‖f - restrictFunction p.eval p.continuous‖ := by
  have h := continuous_entry_difference_bound M f (restrictFunction p.eval p.continuous) i j
  rw [polynomial_restriction_entry,actual_polynomial_band M p i j hij,sub_zero] at h
  exact h

end UniformLanczos.ActualPolynomialApproxLocalization20261202
#print axioms UniformLanczos.ActualPolynomialApproxLocalization20261202.polynomial_restriction_entry
#print axioms UniformLanczos.ActualPolynomialApproxLocalization20261202.continuous_entry_difference_bound
#print axioms UniformLanczos.ActualPolynomialApproxLocalization20261202.offband_approximation_bound
