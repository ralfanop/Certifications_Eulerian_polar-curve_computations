import M16PeterWeylDensity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Normalized Haar measure on the actual unit quaternion group and
the L² density of the algebra of fundamental matrix coefficients.
This does not yet identify the span of individual irreducible
coefficients with this algebra or the Hodge and Dirac eigenfamilies. -/

noncomputable section
open M16S3Geometry M16S3Frame M16SU2Harmonic M16PeterWeylDensity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix

namespace M16HaarDensity

local instance : Group Sphere where
  mul x y := ⟨qMul x.val y.val,by rw [qSq_mul,x.property,y.property,one_mul]⟩
  one := ⟨qOne,by norm_num [qSq,qOne]⟩
  inv x := ⟨qConj x.val,by rw [qSq_conj,x.property]⟩
  mul_assoc x y z := Subtype.ext (qMul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (qOne_mul x.val)
  mul_one x := Subtype.ext (qMul_one x.val)
  inv_mul_cancel x := Subtype.ext (qConj_mul_self x.val x.property)

local instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp sphere_compact
local instance : Nonempty Sphere := ⟨1⟩

local instance : IsTopologicalGroup Sphere where
  continuous_mul := by
    have h : Continuous (fun p : Sphere × Sphere => qMul p.1.val p.2.val) := by
      unfold qMul
      fun_prop
    exact h.subtype_mk _
  continuous_inv := by
    have h : Continuous (fun p : Sphere => qConj p.val) := by
      unfold qConj
      fun_prop
    exact h.subtype_mk _

/-- Haar measure normalized by the compact set equal to the whole group. -/
def haarProbability : Measure Sphere :=
  Measure.haarMeasure (⊤ : PositiveCompacts Sphere)

theorem haar_mass_one : haarProbability Set.univ = 1 := by
  change Measure.haarMeasure (⊤ : PositiveCompacts Sphere) Set.univ = 1
  simpa using (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Sphere)))

local instance : IsProbabilityMeasure haarProbability := ⟨haar_mass_one⟩

local instance : haarProbability.IsMulLeftInvariant := by
  unfold haarProbability
  infer_instance

local instance : haarProbability.Regular := by
  unfold haarProbability
  infer_instance

theorem haar_left (f : Sphere → ℂ) (g : Sphere) :
    (∫ x, f (g*x) ∂haarProbability) = ∫ x, f x ∂haarProbability :=
  integral_mul_left_eq_self f g

theorem coefficient_group_mul (x y : Sphere) :
    rep (x*y).val = rep x.val * rep y.val := rep_mul x.val y.val

/-- A nontrivial character of a fixed left translation has integral zero. -/
theorem haar_vanishing_of_phase (f : Sphere → ℂ) (g : Sphere) (c : ℂ)
    (hc : c ≠ 1) (h : ∀ x, f (g*x) = c*f x) :
    (∫ x, f x ∂haarProbability) = 0 := by
  have he : (∫ x, f x ∂haarProbability) =
      c * (∫ x, f x ∂haarProbability) := by
    rw [← integral_const_mul]
    exact (haar_left f g).symm.trans (integral_congr_ae (Filter.Eventually.of_forall h))
  have hz : (c-1)*(∫ x, f x ∂haarProbability) = 0 := by
    rw [sub_mul,one_mul,← he,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

/-- The antipodal group element gives mean zero for every fundamental
matrix coefficient, independently of any assumption of orthogonality. -/
theorem fundamental_mean_zero (i j : Fin 2) :
    (∫ x, coefficient i j x ∂haarProbability) = 0 := by
  let g : Sphere := ⟨(-1,0,0,0),by norm_num [qSq]⟩
  apply haar_vanishing_of_phase (coefficient i j) g (-1) (by norm_num)
  intro x
  change rep (qMul (-1,0,0,0) x.val) i j = -1 * rep x.val i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rep,qMul,Complex.mul_re,Complex.mul_im] <;> ring

/-- Orthogonality of the two rows of fundamental coefficients under Haar:
left multiplication by i changes the sign of their mixed product. -/
theorem fundamental_cross_rows (j l : Fin 2) :
    (∫ x, coefficient 0 j x * star (coefficient 1 l x) ∂haarProbability) = 0 := by
  let g : Sphere := ⟨qi,by norm_num [qi,qSq]⟩
  apply haar_vanishing_of_phase _ g (-1) (by norm_num)
  intro x
  change rep (qMul qi x.val) 0 j * star (rep (qMul qi x.val) 1 l) =
    -1 * (rep x.val 0 j * star (rep x.val 1 l))
  fin_cases j <;> fin_cases l <;> apply Complex.ext <;>
    simp [rep,qi,qMul,Complex.mul_re,Complex.mul_im] <;> ring

theorem uniform_coefficient_dense :
    Dense (coefficientAlgebra : Set C(Sphere,ℂ)) := by
  intro f
  have h : f ∈ coefficientAlgebra.topologicalClosure := by
    rw [coefficientAlgebra_dense]
    exact StarSubalgebra.mem_top
  exact h

/-- The same concrete algebra is dense in Haar L²; both stages of the
density argument are verified, not a premise of spectral completeness. -/
theorem haar_L2_coefficient_dense :
    Dense ((ContinuousMap.toLp 2 haarProbability ℂ :
      C(Sphere,ℂ) →L[ℂ] Lp ℂ 2 haarProbability) ''
        (coefficientAlgebra : Set C(Sphere,ℂ))) := by
  let T : C(Sphere,ℂ) →L[ℂ] Lp ℂ 2 haarProbability :=
    ContinuousMap.toLp 2 haarProbability ℂ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℂ haarProbability (by norm_num)
  have hsub : Set.range T ⊆ closure (T '' (coefficientAlgebra : Set C(Sphere,ℂ))) := by
    rintro _ ⟨f,rfl⟩
    exact image_closure_subset_closure_image T.continuous
      ⟨f,uniform_coefficient_dense f,rfl⟩
  intro u
  have hu := closure_mono hsub (hd u)
  simpa only [closure_closure] using hu

#print axioms haar_mass_one
#print axioms haar_left
#print axioms coefficient_group_mul
#print axioms haar_vanishing_of_phase
#print axioms fundamental_mean_zero
#print axioms fundamental_cross_rows
#print axioms uniform_coefficient_dense
#print axioms haar_L2_coefficient_dense

end M16HaarDensity
