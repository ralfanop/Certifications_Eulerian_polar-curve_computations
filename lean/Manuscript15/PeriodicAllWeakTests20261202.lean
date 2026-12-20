import Manuscript15.PeriodicWeakModeTesting20261202
import Manuscript15.PeriodicFourierDenseRange20261202

noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicAllWeakTests20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicFourierDenseRange20261202
open Manuscript15.PeriodicSpectralGreen20261202
open Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicWeakModeTesting20261202
variable (T : ℝ) [Fact (0 < T)]

def modeParam (n : ℤ) : ↥PeriodicFourierMultiplier20261201.Seq :=
  lp.single 2 n (weight n:ℂ)

theorem modeParam_field (n : ℤ) : inclusion T (modeParam n) = mode T n :=
  circle_basis_preimage T n

theorem modeParam_derivative (n : ℤ) :
    physicalDerivative T (modeParam n) = modeDerivative T n := by
  have h := (physicalModes_graph T (mode T n) (physicalDerivative T (modeParam n))).2
    ⟨modeParam n,modeParam_field T n,rfl⟩
  apply (fourierEquiv T).injective
  ext j
  rw [h j,show modeDerivative T n = (c T*(Complex.I*(n:ℂ))) • mode T n by rfl,repr_smul]
  change c T * (Complex.I * (j:ℂ) * (@fourierBasis T inferInstance).repr (mode T n) j) =
    (c T * (Complex.I*(n:ℂ))) * (@fourierBasis T inferInstance).repr (mode T n) j
  unfold mode
  rw [HilbertBasis.repr_self]
  by_cases he : j=n
  · subst j
    ring
  · simp [lp.coeFn_single,Pi.single_eq_of_ne he]

def allTests (u w : CircleL2 T) : Prop :=
  ∀ g : ↥PeriodicFourierMultiplier20261201.Seq,
    ⟪inclusion T g,w⟫_ℂ = -⟪physicalDerivative T g,u⟫_ℂ

theorem allTests_iff (u w : CircleL2 T) :
    allTests T u w ↔ physicalModes T u w := by
  constructor
  · intro h
    apply (modeTest_iff T u w).1
    intro n
    have hh := h (modeParam n)
    rw [modeParam_field,modeParam_derivative] at hh
    exact hh
  · intro h g
    obtain ⟨f,hf,hw⟩ := (physicalModes_graph T u w).1 h
    rw [← hf,← hw]
    have hh := physical_green T g f
    rw [hh,neg_neg]

theorem allTests_exists (u : CircleL2 T) :
    (∃ w : CircleL2 T, allTests T u w) ↔ spectralH1 T u := by
  simp_rw [allTests_iff]
  exact physicalModes_exists T u

theorem allTests_unique (u v w : CircleL2 T)
    (hv : allTests T u v) (hw : allTests T u w) : v=w :=
  physicalModes_unique T u v w ((allTests_iff T u v).1 hv) ((allTests_iff T u w).1 hw)

end Manuscript15.PeriodicAllWeakTests20261202
#print axioms Manuscript15.PeriodicAllWeakTests20261202.modeParam_field
#print axioms Manuscript15.PeriodicAllWeakTests20261202.modeParam_derivative
#print axioms Manuscript15.PeriodicAllWeakTests20261202.allTests_iff
#print axioms Manuscript15.PeriodicAllWeakTests20261202.allTests_exists
#print axioms Manuscript15.PeriodicAllWeakTests20261202.allTests_unique
