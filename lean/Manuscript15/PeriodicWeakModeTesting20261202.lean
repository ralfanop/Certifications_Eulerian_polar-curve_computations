import Manuscript15.PeriodicPhysicalWeakDomain20261202

/-! Actual weak testing on every Fourier basis vector, not just a
formal coefficient identity. Extension to all smooth periodic tests
requires their classical derivative identification. -/
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate
namespace Manuscript15.PeriodicWeakModeTesting20261202
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicPhysicalWeakDomain20261202
variable (T : ℝ) [Fact (0 < T)]

def mode (n : ℤ) : CircleL2 T := (@fourierBasis T inferInstance) n

def modeDerivative (n : ℤ) : CircleL2 T :=
  (c T * (Complex.I*(n:ℂ))) • mode T n

theorem repr_inner (u : CircleL2 T) (n : ℤ) :
    fourierEquiv T u n = ⟪mode T n,u⟫_ℂ :=
  (@fourierBasis T inferInstance).repr_apply_apply u n

theorem mode_factor_conj (n : ℤ) :
    (starRingEnd ℂ) (c T * (Complex.I*(n:ℂ))) =
      -(c T * (Complex.I*(n:ℂ))) := by
  have hc : (starRingEnd ℂ) (c T) = c T := by
    change (starRingEnd ℂ) (((2*Real.pi/T:ℝ):ℂ)) = (((2*Real.pi/T:ℝ):ℂ))
    exact Complex.conj_ofReal _
  rw [map_mul,hc,map_mul,Complex.conj_I,Complex.conj_intCast]
  ring

def modeTest (u v : CircleL2 T) : Prop :=
  ∀ n : ℤ, ⟪mode T n,v⟫_ℂ = -⟪modeDerivative T n,u⟫_ℂ

theorem modeTest_iff (u v : CircleL2 T) :
    modeTest T u v ↔ physicalModes T u v := by
  constructor
  · intro h n
    rw [repr_inner,repr_inner,h n]
    unfold modeDerivative
    rw [inner_smul_left,mode_factor_conj]
    ring
  · intro h n
    rw [← repr_inner,h n,repr_inner]
    unfold modeDerivative
    rw [inner_smul_left,mode_factor_conj]
    ring

theorem modeTest_exists (u : CircleL2 T) :
    (∃ v : CircleL2 T, modeTest T u v) ↔ spectralH1 T u := by
  simp_rw [modeTest_iff]
  exact physicalModes_exists T u

theorem modeTest_unique (u v w : CircleL2 T)
    (hv : modeTest T u v) (hw : modeTest T u w) : v=w :=
  physicalModes_unique T u v w ((modeTest_iff T u v).1 hv) ((modeTest_iff T u w).1 hw)

end Manuscript15.PeriodicWeakModeTesting20261202
#print axioms Manuscript15.PeriodicWeakModeTesting20261202.repr_inner
#print axioms Manuscript15.PeriodicWeakModeTesting20261202.mode_factor_conj
#print axioms Manuscript15.PeriodicWeakModeTesting20261202.modeTest_iff
#print axioms Manuscript15.PeriodicWeakModeTesting20261202.modeTest_exists
#print axioms Manuscript15.PeriodicWeakModeTesting20261202.modeTest_unique
