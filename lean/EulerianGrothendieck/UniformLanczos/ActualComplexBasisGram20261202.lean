import UniformLanczos.ActualWeightedTailBridge
import UniformLanczos.ActualComplexResolvent20261202
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Polynomial
open scoped InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexResolvent20261202
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualWeightedTailBridge
namespace UniformLanczos.ActualComplexBasisGram20261202

def basisFunction (M : ℕ) [h : Fact (4≤M)] (j : ℕ) : C(supportInterval,ℂ) :=
  ⟨fun x : supportInterval => Complex.ofReal ((normalized M h.out j).eval (x:ℝ)),
    Complex.continuous_ofReal.comp ((normalized M h.out j).continuous.comp continuous_subtype_val)⟩

def complexBasisVector (M : ℕ) [Fact (4≤M)] (j : ℕ) : ComplexH M :=
  ContinuousMap.toLp 2 (weightedMeasure M) ℂ (basisFunction M j)

theorem complex_gram (M : ℕ) [h : Fact (4≤M)] (i j : ℕ) :
    ⟪complexBasisVector M i,complexBasisVector M j⟫_ℂ =
      if i=j then 1 else 0 := by
  unfold complexBasisVector
  rw [ContinuousMap.inner_toLp]
  have he : (fun x : supportInterval => basisFunction M j x*star (basisFunction M i x)) =
      fun x : supportInterval => Complex.ofReal ((normalized M h.out j).eval (x:ℝ)*(normalized M h.out i).eval (x:ℝ)) := by
    funext x
    change Complex.ofReal ((normalized M h.out j).eval (x:ℝ))*star (Complex.ofReal ((normalized M h.out i).eval (x:ℝ)))=_
    simp
  change (∫ x : supportInterval, basisFunction M j x * star (basisFunction M i x) ∂weightedMeasure M) = _
  calc
    _ = ∫ x : supportInterval, Complex.ofReal ((normalized M h.out j).eval (x:ℝ)*(normalized M h.out i).eval (x:ℝ)) ∂weightedMeasure M := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact congrFun he x
    _ = _ := by
      rw [integral_complex_ofReal]
      have hr := poly_inner M (normalized M h.out i) (normalized M h.out j)
      unfold polyImage at hr
      rw [ContinuousMap.inner_toLp] at hr
      change (∫ x : supportInterval, (normalized M h.out j).eval (x:ℝ)*
        star ((normalized M h.out i).eval (x:ℝ)) ∂weightedMeasure M)=_ at hr
      simp only [star_trivial] at hr
      rw [hr,actual_poly_pairing]
      split <;> simp

theorem complex_orthonormal (M : ℕ) [Fact (4≤M)] :
    Orthonormal ℂ (complexBasisVector M) :=
  orthonormal_iff_ite.mpr (complex_gram M)

theorem complex_basis_norm (M : ℕ) [Fact (4≤M)] (j : ℕ) :
    ‖complexBasisVector M j‖=1 :=
  (complex_orthonormal M).norm_eq_one j

end UniformLanczos.ActualComplexBasisGram20261202
#print axioms UniformLanczos.ActualComplexBasisGram20261202.complex_gram
#print axioms UniformLanczos.ActualComplexBasisGram20261202.complex_orthonormal
#print axioms UniformLanczos.ActualComplexBasisGram20261202.complex_basis_norm
