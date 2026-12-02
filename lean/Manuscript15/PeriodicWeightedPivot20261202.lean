import Manuscript15.PeriodicWeightedForm20261202

/-! The gravitational operator has the K-weighted pivot, not the
unweighted circle inner product. Construct its positive definite core
and explicit equivalent norm on actual circle L2. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeightedPivot20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedInner20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201
variable {T : ℝ} [Fact (0 < T)]

def pivotInner (b : Background T) (u w : CircleL2 T) : ℂ :=
  weightedInner T (k b) u w

theorem pivot_lower_pos (b : Background T) : 0 < K b.m b.amax 1 :=
  K_pos b.m b.amax 1 b.hm (b.hmin.trans_le b.hA) zero_le_one

theorem pivot_diagonal (b : Background T) (u : CircleL2 T) :
    (pivotInner b u u).re = ∫ x, k b x*‖u x‖^2 ∂μ T :=
  weighted_inner_diagonal T _ _ _ b.hK (k_bound b)

theorem pivot_density_integrable (b : Background T) (u : CircleL2 T) :
    Integrable (fun x => k b x*‖u x‖^2) (μ T) := by
  have hk : AEStronglyMeasurable (k b) (μ T) := by
    change AEStronglyMeasurable (fun x => K b.m (b.a x) (b.z x)) (μ T)
    simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp_aestronglyMeasurable b.hK
  apply (square_integrable T u).bdd_mul hk
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact k_bound b x

theorem pivot_equiv (b : Background T) (u : CircleL2 T) :
    K b.m b.amax 1*‖u‖^2 ≤ (pivotInner b u u).re ∧
      (pivotInner b u u).re ≤ K b.m b.amin 0*‖u‖^2 := by
  rw [pivot_diagonal,← square_integral T u,← integral_const_mul,← integral_const_mul]
  have hi := pivot_density_integrable b u
  constructor
  · apply integral_mono ((square_integrable T u).const_mul _) hi
    intro x
    exact mul_le_mul_of_nonneg_right
      (K_bounds b.m (b.a x) b.amin b.amax (b.z x) b.hm b.hmin
        (b.ha x).1 (b.ha x).2 (b.hz x).1 (b.hz x).2).1 (sq_nonneg _)
  · apply integral_mono hi ((square_integrable T u).const_mul _)
    intro x
    exact mul_le_mul_of_nonneg_right
      (K_bounds b.m (b.a x) b.amin b.amax (b.z x) b.hm b.hmin
        (b.ha x).1 (b.ha x).2 (b.hz x).1 (b.hz x).2).2 (sq_nonneg _)

theorem pivot_positive (b : Background T) (u : CircleL2 T) (hu : u ≠ 0) :
    0 < (pivotInner b u u).re :=
  (mul_pos (pivot_lower_pos b) (pow_pos (norm_pos_iff.mpr hu) _)).trans_le
    (pivot_equiv b u).1

def pivotCore (b : Background T) : InnerProductSpace.Core ℂ (CircleL2 T) where
  inner := pivotInner b
  conj_inner_symm u v := weighted_inner_hermitian T (k b) u v
  add_left u v w := weighted_inner_add_left T (k b) u v w _ b.hK (k_bound b)
  smul_left u v c := weighted_inner_smul_left T (k b) u v c
  re_inner_nonneg u := le_trans (mul_nonneg (pivot_lower_pos b).le (sq_nonneg _))
    (pivot_equiv b u).1
  definite u hu := by
    by_contra hn
    have hp := pivot_positive b u hn
    rw [hu] at hp
    exact (lt_irrefl (0:ℝ)) hp

end Manuscript15.PeriodicWeightedPivot20261202
#print axioms Manuscript15.PeriodicWeightedPivot20261202.pivot_lower_pos
#print axioms Manuscript15.PeriodicWeightedPivot20261202.pivot_diagonal
#print axioms Manuscript15.PeriodicWeightedPivot20261202.pivot_density_integrable
#print axioms Manuscript15.PeriodicWeightedPivot20261202.pivot_equiv
#print axioms Manuscript15.PeriodicWeightedPivot20261202.pivot_positive
#print axioms Manuscript15.PeriodicWeightedPivot20261202.pivotCore
