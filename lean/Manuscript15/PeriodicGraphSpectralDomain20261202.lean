import Manuscript15.PeriodicGraphSpectralCoordinates20261202
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.SetTheory.Cardinal.Basic
noncomputable section
open MeasureTheory AddCircle Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2000000
namespace Manuscript15.PeriodicGraphSpectralDomain20261202
open Manuscript15.PeriodicWeightedForm20261202
open Manuscript15.PeriodicWeightedHilbert20261202
open Manuscript15.PeriodicPivotHilbert20261202
open Manuscript15.PeriodicWeightedPivotEmbedding20261202
open Manuscript15.PeriodicWeightedRealization20261202
open Manuscript15.PeriodicWeightedPositiveSpectrum20261202
open Manuscript15.PeriodicWeightedSpectralOrthogonality20261202
open Manuscript15.CoerciveFormGraph20261201
open Manuscript15.CoerciveCompactSpectrum20261201
open Manuscript15.PeriodicGraphEigenspace20261202
open Manuscript15.PeriodicGraphSpectralComplete20261202
open Manuscript15.PeriodicGraphMultiplicity20261202
open Manuscript15.PeriodicGraphEigenTests20261202
open Manuscript15.PeriodicGraphBasisVectors20261202
open Manuscript15.PeriodicGraphHilbertBasis20261202
open Manuscript15.PeriodicGraphSpectralCoordinates20261202
variable {T : ℝ} [Fact (0 < T)]
local instance (b : Background T) : CompleteSpace (EnergySpace b) := energy_complete b
local instance (b : Background T) : CompleteSpace (PivotSpace b) := pivot_complete b
def spectralDomain (b : Background T) (u : PivotSpace b) : Prop :=
  Memℓp (fun i : EigenIndex b => eigenvalue b i * coeff b u i) 2
theorem spectral_domain_iff (b : Background T) (u : PivotSpace b) :
    (∃ f : PivotSpace b, weightedGraph b u f) ↔ spectralDomain b u := by
  constructor
  · rintro ⟨f,hf⟩
    have h := (graph_coordinates_iff b u f).1 hf
    have he : (fun i : EigenIndex b => eigenvalue b i * coeff b u i) = fun i => (graphBasis b).repr f i := by
      funext i
      exact (h i).symm
    unfold spectralDomain
    rw [he]
    exact lp.memℓp ((graphBasis b).repr f)
  · intro h
    let a : lp (fun _ : EigenIndex b => ℂ) 2 := ⟨_,h⟩
    refine ⟨(graphBasis b).repr.symm a,(graph_coordinates_iff b u _).2 ?_⟩
    intro i
    unfold coeff
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
theorem spectral_domain_sq_iff (b : Background T) (u : PivotSpace b) :
    spectralDomain b u ↔ Summable (fun i : EigenIndex b => ‖eigenvalue b i * coeff b u i‖^2) := by
  unfold spectralDomain
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (f := fun i : EigenIndex b => eigenvalue b i * coeff b u i) (by norm_num : 0 < (2:ℝ≥0∞).toReal))
theorem spectral_domain_real_iff (b : Background T) (u : PivotSpace b) :
    (∃ f : PivotSpace b, weightedGraph b u f) ↔ Summable
      (fun i : EigenIndex b => ((eigenvalue b i).re)^2 * ‖coeff b u i‖^2) := by
  rw [spectral_domain_iff,spectral_domain_sq_iff]
  have he : ∀ i : EigenIndex b, ‖eigenvalue b i * coeff b u i‖^2 =
      ((eigenvalue b i).re)^2 * ‖coeff b u i‖^2 := by
    intro i
    have hr : eigenvalue b i = ((eigenvalue b i).re:ℂ) := by
      apply Complex.ext <;> simp [(basisVector_real b i).1]
    rw [norm_mul,mul_pow,hr,Complex.norm_real,Real.norm_eq_abs,sq_abs] <;> rfl
  simp only [he]

/-- Countability follows from the actual countable Fourier family transported to
the weighted pivot, not from a countability assumption on its spectrum. -/
theorem eigenIndex_countable (b : Background T) : Countable (EigenIndex b) := by
  classical
  let w : ℤ → PivotSpace b := fun n =>
    (pivotEquiv b).symm ((@fourierBasis T inferInstance) n)
  let E : ℤ → Set (EigenIndex b) := fun n =>
    Function.support (fun i => ‖coeff b (w n) i‖ ^ (2:ℕ))
  have hE : ∀ n : ℤ, (E n).Countable := by
    intro n
    have hs := (memℓp_gen_iff (f := fun i : EigenIndex b => (graphBasis b).repr (w n) i)
      (by norm_num : 0 < (2:ℝ≥0∞).toReal)).1 (lp.memℓp ((graphBasis b).repr (w n)))
    have hs' : Summable (fun i : EigenIndex b => ‖coeff b (w n) i‖ ^ (2:ℕ)) := by
      simpa only [coeff,ENNReal.toReal_ofNat,Real.rpow_two] using hs
    exact hs'.countable_support
  have hcover : (Set.univ : Set (EigenIndex b)) ⊆ ⋃ n, E n := by
    intro i _
    by_contra hi
    have hz : ∀ n : ℤ, coeff b (w n) i = 0 := by
      intro n
      by_contra hn
      apply hi
      refine Set.mem_iUnion.mpr ⟨n,?_⟩
      change ‖coeff b (w n) i‖ ^ (2:ℕ) ≠ 0
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
    have hinner : ∀ n : ℤ, ⟪graphBasis b i,w n⟫_ℂ = 0 := by
      intro n
      rw [← (graphBasis b).repr_apply_apply]
      exact hz n
    let u := graphBasis b i
    have hsum : HasSum
        (fun n : ℤ => (@fourierBasis T inferInstance).repr (pivotEquiv b u) n • w n) u := by
      have h := ((@fourierBasis T inferInstance).hasSum_repr (pivotEquiv b u)).mapL
        (pivotEquiv b).symm.toContinuousLinearMap
      simpa only [map_smul,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply,w] using h
    have hh := hsum.mapL (innerSL ℂ (graphBasis b i))
    have hzero : HasSum (fun _ : ℤ => (0:ℂ)) ⟪graphBasis b i,u⟫_ℂ := by
      simpa only [map_smul,innerSL_apply_apply,hinner,smul_zero] using hh
    have he : ⟪graphBasis b i,u⟫_ℂ = 0 := by
      simpa using hzero.tsum_eq.symm
    have hu : graphBasis b i = 0 := inner_self_eq_zero.mp (by simpa only [u] using he)
    exact basisVector_nonzero b i ((graphBasis_apply b i).symm.trans hu)
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hE).mono hcover)

/-- The weighted pivot is infinite dimensional because its underlying circle
L2 space contains the full linearly independent Fourier family. -/
theorem eigenIndex_infinite (b : Background T) : Infinite (EigenIndex b) := by
  classical
  by_contra hn
  letI : Finite (EigenIndex b) := not_infinite_iff_finite.mp hn
  letI : Fintype (EigenIndex b) := Fintype.ofFinite _
  letI : FiniteDimensional ℂ (PivotSpace b) :=
    (graphBasis b).toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let F := (toL2 b).symm.toLinearMap
  have hF : LinearMap.ker F = ⊥ := LinearMap.ker_eq_bot.mpr (toL2 b).symm.injective
  have hli : LinearIndependent ℂ
      (F ∘ ((@fourierBasis T inferInstance) : ℤ → Manuscript15.PeriodicFourierSobolev20261201.CircleL2 T)) :=
    (@fourierBasis T inferInstance).orthonormal.linearIndependent.map' F hF
  exact (Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _) hli

/-- The spectral index has exactly countably infinite cardinality. -/
theorem eigenIndex_cardinal (b : Background T) :
    Cardinal.mk (EigenIndex b) = Cardinal.aleph0 := by
  letI := eigenIndex_countable b
  letI := eigenIndex_infinite b
  exact Cardinal.mk_eq_aleph0 _

/-- A numbering of the actual eigenbasis, preserving multiplicities, exists. -/
theorem eigenIndex_nat_equiv (b : Background T) :
    Nonempty (EigenIndex b ≃ ℕ) := by
  apply Cardinal.eq.mp
  exact (eigenIndex_cardinal b).trans (Cardinal.mk_eq_aleph0 ℕ).symm

end Manuscript15.PeriodicGraphSpectralDomain20261202
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.spectral_domain_iff
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.spectral_domain_sq_iff
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.spectral_domain_real_iff

#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.eigenIndex_countable

#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.eigenIndex_infinite
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.eigenIndex_cardinal
#print axioms Manuscript15.PeriodicGraphSpectralDomain20261202.eigenIndex_nat_equiv
