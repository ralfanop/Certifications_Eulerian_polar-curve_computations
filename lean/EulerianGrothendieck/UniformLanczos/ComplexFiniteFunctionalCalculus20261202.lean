import UniformLanczos.ActualComplexPowerEntries20261202
import UniformLanczos.ActualExteriorNeumann20261202

noncomputable section
open Finset
open scoped InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualComplexBasisGram20261202
open UniformLanczos.ActualComplexMultiplierEntries20261202
open UniformLanczos.ActualComplexPowerEntries20261202
open UniformLanczos.ActualComplexResolvent20261202
open UniformLanczos.ComplexMultiplierAlgebra20261202
open UniformLanczos.ComplexCoordinateAlgebra20261202
open UniformLanczos.ActualExteriorNeumann20261202
namespace UniformLanczos.ComplexFiniteFunctionalCalculus20261202

theorem entry_add (M : ℕ) [Fact (4≤M)] (f g : C(supportInterval,ℂ)) (i j : ℕ) :
    entry M (f+g) i j=entry M f i j+entry M g i j := by
  have h := complex_multiplier_sub M (f+g) g
  rw [add_sub_cancel_right] at h
  have he : multiplierOperator M (f+g)=multiplierOperator M f+multiplierOperator M g := by
    rw [h,sub_add_cancel]
  unfold entry
  rw [he,ContinuousLinearMap.add_apply,inner_add_right]

theorem entry_smul (M : ℕ) [Fact (4≤M)] (a : ℂ) (f : C(supportInterval,ℂ)) (i j : ℕ) :
    entry M (a • f) i j=a*entry M f i j := by
  unfold entry
  rw [complex_multiplier_smul,ContinuousLinearMap.smul_apply,inner_smul_right]

theorem entry_finset_sum (M : ℕ) [Fact (4≤M)] (s : Finset ℕ)
    (f : ℕ → C(supportInterval,ℂ)) (i j : ℕ) :
    entry M (∑ n ∈ s,f n) i j=∑ n ∈ s,entry M (f n) i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz := entry_smul M 0 (1:C(supportInterval,ℂ)) i j
    simpa using hz
  | insert n s hn ih => rw [Finset.sum_insert hn,entry_add,ih,Finset.sum_insert hn]

def partialSumMap (z : ℂ) (N : ℕ) : C(supportInterval,ℂ) :=
  ∑ n ∈ range N, (z⁻¹^(n+1)) • coordinate^n

theorem partial_entry (M : ℕ) [Fact (4≤M)] (z : ℂ) (N i j : ℕ) :
    entry M (partialSumMap z N) i j=∑ n ∈ range N,term M z i j n := by
  unfold partialSumMap
  rw [entry_finset_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [entry_smul,coordinate_power_entry]
  rfl

end UniformLanczos.ComplexFiniteFunctionalCalculus20261202
#print axioms UniformLanczos.ComplexFiniteFunctionalCalculus20261202.entry_add
#print axioms UniformLanczos.ComplexFiniteFunctionalCalculus20261202.entry_smul
#print axioms UniformLanczos.ComplexFiniteFunctionalCalculus20261202.entry_finset_sum
#print axioms UniformLanczos.ComplexFiniteFunctionalCalculus20261202.partial_entry
