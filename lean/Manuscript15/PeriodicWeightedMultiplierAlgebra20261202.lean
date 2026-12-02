import Manuscript15.PeriodicWeightedMultiplication20261202
noncomputable section
open MeasureTheory AddCircle
namespace Manuscript15.PeriodicWeightedMultiplierAlgebra20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicWeightedEnergy20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedMultiplication20261202
open Manuscript15.ReducedScalarCoercivity20261201
variable {T : ℝ} [Fact (0 < T)]

theorem multiply_add (k : AddCircle T → ℝ) (u v : CircleL2 T) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    multiply k (u+v) C hk hb = multiply k u C hk hb + multiply k v C hk hb := by
  apply Lp.ext
  filter_upwards [multiply_ae k (u+v) C hk hb, multiply_ae k u C hk hb,
    multiply_ae k v C hk hb, Lp.coeFn_add u v,
    Lp.coeFn_add (multiply k u C hk hb) (multiply k v C hk hb)] with x h huv hv ha hs
  change multiply k (u+v) C hk hb x = _ 
  change multiply k (u+v) C hk hb x = (k x:ℂ)*(u+v) x at h
  change multiply k u C hk hb x = (k x:ℂ)*u x at huv
  change multiply k v C hk hb x = (k x:ℂ)*v x at hv
  change (u+v) x = u x+v x at ha
  change (multiply k u C hk hb+multiply k v C hk hb) x =
    multiply k u C hk hb x+multiply k v C hk hb x at hs
  rw [h,ha,hs,huv,hv,mul_add]

theorem multiply_smul (k : AddCircle T → ℝ) (u : CircleL2 T) (r : ℂ) (C : ℝ)
    (hk : AEStronglyMeasurable (fun x => (k x:ℂ)) (μ T))
    (hb : ∀ x, |k x| ≤ C) :
    multiply k (r • u) C hk hb = r • multiply k u C hk hb := by
  apply Lp.ext
  filter_upwards [multiply_ae k (r • u) C hk hb, multiply_ae k u C hk hb,
    Lp.coeFn_smul r u, Lp.coeFn_smul r (multiply k u C hk hb)] with x h hu hs ht
  change multiply k (r • u) C hk hb x = (r • multiply k u C hk hb) x
  change multiply k (r • u) C hk hb x = (k x:ℂ)*(r • u) x at h
  change multiply k u C hk hb x = (k x:ℂ)*u x at hu
  change (r • u) x = r*u x at hs
  change (r • multiply k u C hk hb) x = r*multiply k u C hk hb x at ht
  rw [h,hs,ht,hu]
  ring

theorem Kfield_injective (b : Background T) : Function.Injective (Kfield b) := by
  intro u v h
  apply Lp.ext
  filter_upwards [Kfield_ae b u,Kfield_ae b v] with x hu hv
  have he : Kfield b u x = Kfield b v x := congrArg (fun w : CircleL2 T => w x) h
  change Kfield b u x = (k b x:ℂ)*u x at hu
  change Kfield b v x = (k b x:ℂ)*v x at hv
  rw [hu,hv] at he
  have hk : (k b x:ℂ) ≠ 0 := by
    have hp : 0 < k b x := K_pos b.m (b.a x) (b.z x) b.hm
      (b.hmin.trans_le (b.ha x).1) (b.hz x).1
    exact_mod_cast hp.ne'
  exact mul_left_cancel₀ hk he

theorem Kfield_add (b : Background T) (u v : CircleL2 T) :
    Kfield b (u+v) = Kfield b u+Kfield b v :=
  multiply_add (k b) u v _ b.hK (k_bound b)

theorem Vfield_smul (b : Background T) (u : CircleL2 T) (r : ℂ) :
    Vfield b (r • u) = r • Vfield b u :=
  multiply_smul (v b) u r _ b.hV (v_bound b)

end Manuscript15.PeriodicWeightedMultiplierAlgebra20261202
#print axioms Manuscript15.PeriodicWeightedMultiplierAlgebra20261202.multiply_add
#print axioms Manuscript15.PeriodicWeightedMultiplierAlgebra20261202.multiply_smul
#print axioms Manuscript15.PeriodicWeightedMultiplierAlgebra20261202.Kfield_injective
#print axioms Manuscript15.PeriodicWeightedMultiplierAlgebra20261202.Kfield_add
#print axioms Manuscript15.PeriodicWeightedMultiplierAlgebra20261202.Vfield_smul
