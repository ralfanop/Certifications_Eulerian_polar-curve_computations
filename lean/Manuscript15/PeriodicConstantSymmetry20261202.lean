import Manuscript15.PeriodicConstantInverse20261202
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicConstantSymmetry20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicConstantInverse20261202
open Manuscript15.PeriodicSecondWeakDomain20261202
variable (T : ℝ) [Fact (0 < T)]

theorem mode_symmetry (d : ℝ) (n : ℤ) (x y : ℂ) :
    ⟪multiplier d n*x,y⟫_ℂ = ⟪x,multiplier d n*y⟫_ℂ := by
  change ⟪multiplier d n • x,y⟫_ℂ = ⟪x,multiplier d n • y⟫_ℂ
  rw [inner_smul_left,inner_smul_right]
  have hc : (starRingEnd ℂ) (multiplier d n) = multiplier d n := by
    unfold multiplier
    exact Complex.conj_ofReal _
  rw [hc]

theorem static_symmetric (d : ℝ) (hd : 0 < d) (u v : CircleL2 T) :
    ⟪staticInverse T d hd u,v⟫_ℂ = ⟪u,staticInverse T d hd v⟫_ℂ := by
  rw [← (fourierEquiv T).inner_map_map (staticInverse T d hd u) v,
    ← (fourierEquiv T).inner_map_map u (staticInverse T d hd v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [static_inverse_coeff,static_inverse_coeff,mode_symmetry]

theorem static_selfAdjoint (d : ℝ) (hd : 0 < d) :
    IsSelfAdjoint (staticInverse T d hd) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  exact static_symmetric T d hd u v

theorem static_norm_bound (d : ℝ) (hd : 0 < d) :
    ‖staticInverse T d hd‖ ≤ d⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd.le)
  intro f
  change ‖(fourierEquiv T).symm (coeffInverse d hd (fourierEquiv T f))‖ ≤ d⁻¹*‖f‖
  rw [(fourierEquiv T).symm.norm_map,← (fourierEquiv T).norm_map f]
  exact diagonal_norm (multiplier d) d⁻¹ (inv_nonneg.mpr hd.le)
    (multiplier_bound d hd) (fourierEquiv T f)

theorem static_differential_graph_closed (d : ℝ) (hd : 0 < d) :
    IsClosed {p : CircleL2 T × CircleL2 T |
      secondModes T p.1 ((d:ℂ) • p.1-p.2)} := by
  have he : {p : CircleL2 T × CircleL2 T |
      secondModes T p.1 ((d:ℂ) • p.1-p.2)} =
      {p : CircleL2 T × CircleL2 T | p.1 = staticInverse T d hd p.2} := by
    ext p
    exact (static_graph T d hd p.1 p.2).symm
  rw [he]
  exact isClosed_eq continuous_fst ((staticInverse T d hd).continuous.comp continuous_snd)

end Manuscript15.PeriodicConstantSymmetry20261202
#print axioms Manuscript15.PeriodicConstantSymmetry20261202.mode_symmetry
#print axioms Manuscript15.PeriodicConstantSymmetry20261202.static_symmetric
#print axioms Manuscript15.PeriodicConstantSymmetry20261202.static_selfAdjoint
#print axioms Manuscript15.PeriodicConstantSymmetry20261202.static_norm_bound
#print axioms Manuscript15.PeriodicConstantSymmetry20261202.static_differential_graph_closed
