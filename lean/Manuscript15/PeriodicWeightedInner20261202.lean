import Manuscript15.PeriodicWeightedCoercivity20261202

/-! Weighted L2 sesquilinear integrals, with the actual Lp representatives
and almost-everywhere linearity. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeightedInner20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
variable (T : ℝ) [Fact (0 < T)]

def weightedInner (k : AddCircle T → ℝ) (u v : CircleL2 T) : ℂ :=
  ∫ x, (k x:ℂ)*⟪u x,v x⟫_ℂ ∂μ T

theorem weighted_inner_integrable (k : AddCircle T → ℝ) (u v : CircleL2 T)
    (C : ℝ) (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    Integrable (fun x => (k x:ℂ)*⟪u x,v x⟫_ℂ) (μ T) := by
  apply (L2.integrable_inner (𝕜 := ℂ) u v).bdd_mul hk
  exact Filter.Eventually.of_forall fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hb x

theorem weighted_inner_add_left (k : AddCircle T → ℝ) (u v w : CircleL2 T)
    (C : ℝ) (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    weightedInner T k (u+v) w = weightedInner T k u w + weightedInner T k v w := by
  unfold weightedInner
  rw [← integral_add (weighted_inner_integrable T k u w C hk hb)
    (weighted_inner_integrable T k v w C hk hb)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with x hx
  change (u+v) x = u x+v x at hx
  simp only [hx,inner_add_left,mul_add]

theorem weighted_inner_smul_left (k : AddCircle T → ℝ) (u v : CircleL2 T) (c : ℂ) :
    weightedInner T k (c • u) v = (starRingEnd ℂ) c * weightedInner T k u v := by
  unfold weightedInner
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with x hx
  change (c • u) x = c • u x at hx
  rw [hx,inner_smul_left]
  ring

theorem weighted_inner_hermitian (k : AddCircle T → ℝ) (u v : CircleL2 T) :
    (starRingEnd ℂ) (weightedInner T k v u) = weightedInner T k u v := by
  unfold weightedInner
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (starRingEnd ℂ) ((k x:ℂ)*⟪v x,u x⟫_ℂ) = (k x:ℂ)*⟪u x,v x⟫_ℂ
    rw [map_mul,Complex.conj_ofReal,inner_conj_symm]

theorem weighted_inner_diagonal (k : AddCircle T → ℝ) (u : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    (weightedInner T k u u).re = ∫ x, k x*‖u x‖^2 ∂μ T := by
  unfold weightedInner
  have h := Complex.reCLM.integral_comp_comm (weighted_inner_integrable T k u u C hk hb)
  change (∫ x, ((k x:ℂ)*⟪u x,u x⟫_ℂ).re ∂μ T) =
    (∫ x, (k x:ℂ)*⟪u x,u x⟫_ℂ ∂μ T).re at h
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change ((k x:ℂ)*⟪u x,u x⟫_ℂ).re = k x*‖u x‖^2
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (fun y : ℝ => k x*y) (inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

end Manuscript15.PeriodicWeightedInner20261202
#print axioms Manuscript15.PeriodicWeightedInner20261202.weighted_inner_integrable
#print axioms Manuscript15.PeriodicWeightedInner20261202.weighted_inner_add_left
#print axioms Manuscript15.PeriodicWeightedInner20261202.weighted_inner_smul_left
#print axioms Manuscript15.PeriodicWeightedInner20261202.weighted_inner_hermitian
#print axioms Manuscript15.PeriodicWeightedInner20261202.weighted_inner_diagonal
