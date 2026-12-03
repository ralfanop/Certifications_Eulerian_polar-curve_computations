import Manuscript15.PeriodicWeightedVariational20261202

/-! Bounded real multiplication on actual circle L2 representatives.
Construct the flux and potential fields without assuming their L2 membership. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedInner20261202
open Manuscript15.PeriodicWeightedForm20261202
variable {T : ℝ} [Fact (0 < T)]

theorem product_mem (k : AddCircle T → ℝ) (u : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    MemLp (fun x => (k x:ℂ)*u x) 2 (μ T) := by
  have h := (Lp.memLp u).norm.const_mul C
  apply h.mono' (hk.mul (Lp.aestronglyMeasurable u))
  filter_upwards with x
  change ‖(k x:ℂ)*u x‖ ≤ C*‖u x‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

def multiply (k : AddCircle T → ℝ) (u : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) : CircleL2 T :=
  (product_mem k u C hk hb).toLp _

theorem multiply_ae (k : AddCircle T → ℝ) (u : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    (multiply k u C hk hb : AddCircle T → ℂ) =ᵐ[μ T] fun x => (k x:ℂ)*u x :=
  (product_mem k u C hk hb).coeFn_toLp

theorem multiply_inner_left (k : AddCircle T → ℝ) (u v : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    ⟪multiply k u C hk hb,v⟫_ℂ = weightedInner T k u v := by
  rw [L2.inner_def]
  unfold weightedInner
  apply integral_congr_ae
  filter_upwards [multiply_ae k u C hk hb] with x hx
  rw [hx]
  change ⟪(k x:ℂ) • u x,v x⟫_ℂ = _
  rw [inner_smul_left]
  exact congrArg (fun y : ℂ => y*⟪u x,v x⟫_ℂ) (Complex.conj_ofReal (k x))

theorem multiply_inner_right (k : AddCircle T → ℝ) (u v : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    ⟪u,multiply k v C hk hb⟫_ℂ = weightedInner T k u v := by
  rw [L2.inner_def]
  unfold weightedInner
  apply integral_congr_ae
  filter_upwards [multiply_ae k v C hk hb] with x hx
  rw [hx]
  change ⟪u x,(k x:ℂ) • v x⟫_ℂ = _
  rw [inner_smul_right]

def Kfield (b : Background T) (u : CircleL2 T) : CircleL2 T :=
  multiply (k b) u _ b.hK (k_bound b)

def Vfield (b : Background T) (u : CircleL2 T) : CircleL2 T :=
  multiply (v b) u _ b.hV (v_bound b)

theorem Kfield_ae (b : Background T) (u : CircleL2 T) :
    (Kfield b u : AddCircle T → ℂ) =ᵐ[μ T] fun x => (k b x:ℂ)*u x :=
  multiply_ae (k b) u _ b.hK (k_bound b)

theorem Vfield_ae (b : Background T) (u : CircleL2 T) :
    (Vfield b u : AddCircle T → ℂ) =ᵐ[μ T] fun x => (v b x:ℂ)*u x :=
  multiply_ae (v b) u _ b.hV (v_bound b)

end Manuscript15.PeriodicWeightedMultiplication20261202
#print axioms Manuscript15.PeriodicWeightedMultiplication20261202.product_mem
#print axioms Manuscript15.PeriodicWeightedMultiplication20261202.multiply_ae
#print axioms Manuscript15.PeriodicWeightedMultiplication20261202.multiply_inner_left
#print axioms Manuscript15.PeriodicWeightedMultiplication20261202.multiply_inner_right
#print axioms Manuscript15.PeriodicWeightedMultiplication20261202.Kfield_ae
#print axioms Manuscript15.PeriodicWeightedMultiplication20261202.Vfield_ae
