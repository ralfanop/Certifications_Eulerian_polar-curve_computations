import Manuscript15.PeriodicWeightedMultiplierAlgebra20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedReciprocal20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicWeightedMultiplierAlgebra20261202
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarNormEquivalence20261201
variable {T : ℝ} [Fact (0 < T)]

theorem lower_positive (b : Background T) :
    0 < K b.m b.amax 1 :=
  K_pos b.m b.amax 1 b.hm (b.hmin.trans_le b.hA) (by norm_num)

theorem reciprocal_bound (b : Background T) (x : AddCircle T) :
    |(k b x)⁻¹| ≤ (K b.m b.amax 1)⁻¹ := by
  have hp : 0 < k b x := K_pos b.m (b.a x) (b.z x) b.hm
    (b.hmin.trans_le (b.ha x).1) (b.hz x).1
  rw [abs_of_pos (inv_pos.mpr hp)]
  apply inv_le_inv_of_le (lower_positive b)
  exact (K_bounds b.m (b.a x) b.amin b.amax (b.z x) b.hm b.hmin
    (b.ha x).1 (b.ha x).2 (b.hz x).1 (b.hz x).2).1

def reciprocalField (b : Background T) (u : CircleL2 T) : CircleL2 T :=
  multiply (fun x => (k b x)⁻¹) u ((K b.m b.amax 1)⁻¹)
    (by
      have hr : AEStronglyMeasurable (k b) (μ T) := by
        change AEStronglyMeasurable (fun x => K b.m (b.a x) (b.z x)) (μ T)
        simpa only [Function.comp_def,Complex.ofReal_re] using
          Complex.continuous_re.comp_aestronglyMeasurable b.hK
      have hi : AEStronglyMeasurable (fun x => (k b x)⁻¹) (μ T) :=
        (hr.aemeasurable.inv).aestronglyMeasurable
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable hi)
    (reciprocal_bound b)

theorem reciprocal_ae (b : Background T) (u : CircleL2 T) :
    (reciprocalField b u : AddCircle T → ℂ) =ᵐ[μ T]
      fun x => (((k b x)⁻¹:ℝ):ℂ) * u x := by
  unfold reciprocalField
  exact multiply_ae _ _ _ _ _

theorem reciprocal_left (b : Background T) (u : CircleL2 T) :
    reciprocalField b (Kfield b u) = u := by
  apply Lp.ext
  filter_upwards [reciprocal_ae b (Kfield b u),Kfield_ae b u] with x h1 h2
  change reciprocalField b (Kfield b u) x = u x
  change reciprocalField b (Kfield b u) x = (((k b x)⁻¹:ℝ):ℂ)*Kfield b u x at h1
  change Kfield b u x = (k b x:ℂ)*u x at h2
  have hp : 0 < k b x := K_pos b.m (b.a x) (b.z x) b.hm
    (b.hmin.trans_le (b.ha x).1) (b.hz x).1
  have hn : (k b x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [h1,h2,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem reciprocal_right (b : Background T) (u : CircleL2 T) :
    Kfield b (reciprocalField b u) = u := by
  apply Lp.ext
  filter_upwards [Kfield_ae b (reciprocalField b u),reciprocal_ae b u] with x h1 h2
  change Kfield b (reciprocalField b u) x = u x
  change Kfield b (reciprocalField b u) x = (k b x:ℂ)*reciprocalField b u x at h1
  change reciprocalField b u x = (((k b x)⁻¹:ℝ):ℂ)*u x at h2
  have hp : 0 < k b x := K_pos b.m (b.a x) (b.z x) b.hm
    (b.hmin.trans_le (b.ha x).1) (b.hz x).1
  have hn : (k b x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [h1,h2,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem Kfield_surjective (b : Background T) : Function.Surjective (Kfield b) :=
  fun u => ⟨reciprocalField b u,reciprocal_right b u⟩

end Manuscript15.PeriodicWeightedReciprocal20261202
#print axioms Manuscript15.PeriodicWeightedReciprocal20261202.lower_positive
#print axioms Manuscript15.PeriodicWeightedReciprocal20261202.reciprocal_bound
#print axioms Manuscript15.PeriodicWeightedReciprocal20261202.reciprocal_ae
#print axioms Manuscript15.PeriodicWeightedReciprocal20261202.reciprocal_left
#print axioms Manuscript15.PeriodicWeightedReciprocal20261202.reciprocal_right
#print axioms Manuscript15.PeriodicWeightedReciprocal20261202.Kfield_surjective
