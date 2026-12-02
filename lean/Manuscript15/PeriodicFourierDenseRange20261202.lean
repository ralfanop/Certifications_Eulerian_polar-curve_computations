import Manuscript15.PeriodicFourierSobolev20261201

/-! Dense range of the concrete compact periodic inclusion of #902.
Construct preimages for every individual Fourier mode and prove density
using the orthonormal Fourier basis, not a density hypothesis. -/
noncomputable section
open MeasureTheory AddCircle Set Submodule
open scoped ENNReal InnerProductSpace
namespace Manuscript15.PeriodicFourierDenseRange20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201

theorem single_preimage (n : ℤ) (c : ℂ) :
    smoothing (lp.single 2 n ((weight n:ℂ)*c) : Seq) = lp.single 2 n c := by
  ext j
  rw [smoothing_apply]
  by_cases h : j=n
  · subst j
    simp only [lp.coeFn_single, Pi.single_eq_same]
    rw [← mul_assoc,mul_comm (mult n),weighted_mult,one_mul]
  · simp [lp.coeFn_single,Pi.single_eq_of_ne h]

theorem smoothing_range_single (n : ℤ) (c : ℂ) :
    (lp.single 2 n c : Seq) ∈ smoothing.range :=
  ⟨lp.single 2 n ((weight n:ℂ)*c),single_preimage n c⟩

theorem smoothing_orthogonal_zero :
    smoothing.rangeᗮ = ⊥ := by
  apply le_antisymm
  · intro f hf
    have hz : ∀ n : ℤ, f n = 0 := by
      intro n
      have h := (Submodule.mem_orthogonal _ _).1 hf
        (lp.single 2 n (1:ℂ)) (smoothing_range_single n 1)
      simpa [lp.inner_single_left] using h
    have he : f = 0 := by
      ext n
      exact hz n
    simpa [he]
  · exact bot_le

theorem smoothing_dense :
    smoothing.range.topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,smoothing_orthogonal_zero]
  simp

variable (T : ℝ) [Fact (0 < T)]

theorem circle_basis_preimage (n : ℤ) :
    inclusion T (lp.single 2 n (weight n:ℂ)) = (@fourierBasis T inferInstance) n := by
  change (fourierEquiv T).symm (smoothing (lp.single 2 n (weight n:ℂ))) = _
  have he := single_preimage n 1
  rw [mul_one] at he
  rw [he]
  exact HilbertBasis.repr_symm_single (@fourierBasis T inferInstance) n

theorem inclusion_dense :
    (inclusion T).range.topologicalClosure = ⊤ := by
  have hs : (Submodule.span ℂ (Set.range (@fourierBasis T inferInstance))) ≤ (inclusion T).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact ⟨lp.single 2 n (weight n:ℂ),circle_basis_preimage T n⟩
  have h := Submodule.topologicalClosure_mono hs
  rw [coe_fourierBasis,span_fourierLp_closure_eq_top (by simp)] at h
  exact top_le_iff.mp h

end Manuscript15.PeriodicFourierDenseRange20261202
#print axioms Manuscript15.PeriodicFourierDenseRange20261202.single_preimage
#print axioms Manuscript15.PeriodicFourierDenseRange20261202.smoothing_range_single
#print axioms Manuscript15.PeriodicFourierDenseRange20261202.smoothing_orthogonal_zero
#print axioms Manuscript15.PeriodicFourierDenseRange20261202.smoothing_dense
#print axioms Manuscript15.PeriodicFourierDenseRange20261202.circle_basis_preimage
#print axioms Manuscript15.PeriodicFourierDenseRange20261202.inclusion_dense
