import UniformLanczos.ComplexFiniteFunctionalCalculus20261202
import UniformLanczos.ExteriorFiniteRemainder20261202
import UniformLanczos.ExteriorEntryLocalization20261202

noncomputable section
open Finset Filter
open scoped Topology
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContourResolvent20261202
open UniformLanczos.ComplexCoordinateAlgebra20261202
open UniformLanczos.ActualComplexMultiplierEntries20261202
open UniformLanczos.ComplexFiniteFunctionalCalculus20261202
open UniformLanczos.ActualExteriorNeumann20261202
open UniformLanczos.ExteriorFiniteRemainder20261202
open UniformLanczos.ExteriorEntryLocalization20261202
namespace UniformLanczos.ActualExteriorResolventIdentification20261202

theorem partial_pointwise (z : ℂ) (N : ℕ) (x : supportInterval) :
    partialSumMap z N x=∑ n ∈ range N,z⁻¹*(((x:ℝ):ℂ)/z)^n := by
  unfold partialSumMap
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,
    smul_eq_mul,coordinate,ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl
  intro n hn
  rw [pow_succ,div_pow,div_eq_mul_inv,← inv_pow]
  ring

def exterior (z : ℂ) (hz : 1/2 < ‖z‖) : C(supportInterval,ℂ) :=
  contourResolvent z (‖z‖-1/2) (sub_pos.mpr hz) (separation_exterior_disk z)

theorem uniform_entry_remainder (M : ℕ) [Fact (4≤M)] (z : ℂ) (hz : 1/2 < ‖z‖)
    (N i j : ℕ) :
    ‖entry M (exterior z hz) i j - ∑ n ∈ range N,term M z i j n‖ ≤
      (‖z‖-1/2)⁻¹*((1/2:ℝ)/‖z‖)^N := by
  rw [← partial_entry M z N i j]
  apply (entry_difference_bound M (exterior z hz) (partialSumMap z N) i j).trans
  have hpos : 0 < ‖z‖ := by linarith
  have hnonneg : 0 ≤ (‖z‖-1/2)⁻¹*((1/2:ℝ)/‖z‖)^N :=
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hz).le)
      (pow_nonneg (div_nonneg (by norm_num) hpos.le) N)
  apply (ContinuousMap.norm_le _ hnonneg).2
  intro x
  change ‖(z-((x:ℝ):ℂ))⁻¹-partialSumMap z N x‖≤_
  rw [partial_pointwise]
  exact uniform_scalar_remainder z hz N x

/-- Identification of the absolutely convergent Neumann entry series
with the literal weighted-space resolvent entry. -/
theorem exterior_entry_identification (M : ℕ) [Fact (4≤M)] (z : ℂ)
    (hz : 1/2 < ‖z‖) (i j : ℕ) :
    entry M (exterior z hz) i j=kernel M z i j := by
  have hp : 0<‖z‖ := by linarith
  have hr : (1/2:ℝ)/‖z‖<1 := (div_lt_one hp).2 hz
  have hlim : Tendsto (fun N : ℕ => (‖z‖-1/2)⁻¹*((1/2:ℝ)/‖z‖)^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤(1/2:ℝ)/‖z‖) hr).const_mul (‖z‖-1/2)⁻¹
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ range N,term M z i j n) atTop
      (𝓝 (entry M (exterior z hz) i j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ hlim
    exact Filter.Eventually.of_forall (fun N => by
      rw [norm_sub_rev]
      exact uniform_entry_remainder M z hz N i j)
  have hs : Summable (term M z i j) := (exterior_series_summable M z hz i j).of_norm
  exact tendsto_nhds_unique hsum hs.hasSum.tendsto_sum_nat

theorem literal_exterior_decay (M : ℕ) [Fact (4≤M)] (z : ℂ)
    (hz : 1/2 < ‖z‖) (i j : ℕ) :
    ‖entry M (exterior z hz) i j‖ ≤ ‖z‖⁻¹*((1/2:ℝ)*‖z‖⁻¹)^(Nat.dist i j)*
      (1-(1/2:ℝ)*‖z‖⁻¹)⁻¹ := by
  rw [exterior_entry_identification M z hz i j]
  exact exterior_entry_decay M z hz i j

end UniformLanczos.ActualExteriorResolventIdentification20261202
#print axioms UniformLanczos.ActualExteriorResolventIdentification20261202.partial_pointwise
#print axioms UniformLanczos.ActualExteriorResolventIdentification20261202.uniform_entry_remainder
#print axioms UniformLanczos.ActualExteriorResolventIdentification20261202.exterior_entry_identification
#print axioms UniformLanczos.ActualExteriorResolventIdentification20261202.literal_exterior_decay
