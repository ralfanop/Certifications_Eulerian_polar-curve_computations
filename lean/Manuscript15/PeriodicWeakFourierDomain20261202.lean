import Manuscript15.PeriodicSpectralGreen20261202

/-! Characterize the weak derivative tested against every Fourier mode.
No finite-mode restriction on the differentiated field. The classical
smooth-test-function comparison is still separate. -/
noncomputable section
open MeasureTheory AddCircle
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicWeakFourierDomain20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202

variable (T : ℝ) [Fact (0 < T)]

def weakModes (u v : CircleL2 T) : Prop :=
  ∀ n : ℤ, fourierEquiv T v n = Complex.I*(n:ℂ)*fourierEquiv T u n

theorem weakModes_unique (u v w : CircleL2 T)
    (hv : weakModes T u v) (hw : weakModes T u w) : v=w := by
  apply (fourierEquiv T).injective
  ext n
  exact (hv n).trans (hw n).symm

theorem spectral_weakModes (f : Seq) :
    weakModes T (inclusion T f) (angularDerivative T f) :=
  Manuscript15.PeriodicSpectralGreen20261202.angular_repr T f

theorem weakModes_sq (u v : CircleL2 T) (h : weakModes T u v) (n : ℤ) :
    ‖(weight n:ℂ)*fourierEquiv T u n‖^2 =
      ‖fourierEquiv T u n‖^2+‖fourierEquiv T v n‖^2 := by
  have hw : weight n ^ 2 = 1+(n:ℝ)^2 := by
    unfold weight
    exact Real.sq_sqrt (by positivity)
  rw [h n,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (weight_pos n),mul_pow,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_intCast,mul_pow,sq_abs,hw]
  ring

theorem weakModes_domain (u v : CircleL2 T) (h : weakModes T u v) :
    spectralH1 T u := by
  unfold spectralH1
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).2
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  have he : (fun n : ℤ => ‖(weight n:ℂ)*fourierCoeff u n‖^2) =
      (fun n : ℤ => ‖fourierEquiv T u n‖^2+‖fourierEquiv T v n‖^2) := by
    funext n
    rw [← fourierBasis_repr]
    exact weakModes_sq T u v h n
  rw [he]
  exact (sq_summable (fourierEquiv T u)).add (sq_summable (fourierEquiv T v))

theorem weakModes_graph (u v : CircleL2 T) :
    weakModes T u v ↔ ∃ f : Seq, inclusion T f = u ∧ angularDerivative T f = v := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (inclusion_range T u).2 (weakModes_domain T u v h)
    refine ⟨f,hf,?_⟩
    have h' := spectral_weakModes T f
    rw [hf] at h'
    exact weakModes_unique T u _ _ h' h
  · rintro ⟨f,rfl,rfl⟩
    exact spectral_weakModes T f

theorem weakModes_exists (u : CircleL2 T) :
    (∃ v : CircleL2 T, weakModes T u v) ↔ spectralH1 T u := by
  constructor
  · rintro ⟨v,h⟩
    exact weakModes_domain T u v h
  · intro h
    obtain ⟨f,rfl⟩ := (inclusion_range T u).2 h
    exact ⟨angularDerivative T f,spectral_weakModes T f⟩

end Manuscript15.PeriodicWeakFourierDomain20261202
#print axioms Manuscript15.PeriodicWeakFourierDomain20261202.weakModes_unique
#print axioms Manuscript15.PeriodicWeakFourierDomain20261202.spectral_weakModes
#print axioms Manuscript15.PeriodicWeakFourierDomain20261202.weakModes_sq
#print axioms Manuscript15.PeriodicWeakFourierDomain20261202.weakModes_domain
#print axioms Manuscript15.PeriodicWeakFourierDomain20261202.weakModes_graph
#print axioms Manuscript15.PeriodicWeakFourierDomain20261202.weakModes_exists
