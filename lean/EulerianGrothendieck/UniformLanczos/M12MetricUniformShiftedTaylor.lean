import UniformLanczos.M12MetricShiftedBondError
import UniformLanczos.Theorem516ProfileBounds20261206
import UniformLanczos.Theorem516Conditional20261207

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem516Contract20261205
namespace UniformLanczos.M12MetricUniformShiftedTaylor

open UniformLanczos.M12MetricShiftedBondError UniformLanczos.M12MetricProfileWindow
open UniformLanczos.ActualLocalizedRemainder20261205 UniformLanczos.Theorem516ProfileBounds20261206
open UniformLanczos.Theorem516SmoothProfiles20261206 UniformLanczos.Theorem516Conditional20261207
/-- Obtain one Taylor constant on the full enlarged positive interval
using the existing smooth retraction and the exact FiniteRate input. -/
theorem uniform_shifted_bond_taylor (b : Profiles) (N : ℕ)
    (hb : ∀ k<N, AnalyticOnNhd ℝ (b k) (Ioi 0)) (hr : FiniteRate b N)
    (lo hi ε : ℝ) (hε : 0<ε) (hlo : ε<lo) (hhi : lo≤hi) :
    ∃ C : ℝ, 0<C ∧ ∃ M0 : ℕ, 4≤M0 ∧
      ∀ M j : ℕ, M0≤M → (j:ℝ)/(M:ℝ)∈Icc lo hi →
      ∀ m : ℤ, |(m:ℝ)|≤ε*(M:ℝ) →
      |actualBond M ((j:ℤ)+m) -
        ∑ q ∈ range N,(1/(M:ℝ))^q*bondJet b ((j:ℝ)/(M:ℝ)) q m|
        ≤ C*(1/(M:ℝ))^N*W m^N := by
  let K : Set ℝ := Icc (lo-ε) (hi+ε)
  have hKpos : K ⊆ Ioi 0 := fun x hx => (sub_pos.mpr hlo).trans_le hx.1
  obtain ⟨C,hC,M0,hM0,hF⟩ := actual_profile_bond_window b N hr K isCompact_Icc hKpos
  obtain ⟨c,η,hpos,hball,_,_,_⟩ := positive_profile_retraction (lo-ε) (hi+ε)
    (sub_pos.mpr hlo) (by linarith)
  obtain ⟨D,hD,hT⟩ := extended_global_taylor (finiteProfile b N) c η hpos
    (finite_profile_analytic b N hb) N
  refine ⟨C+(N:ℝ)*D,by positivity,M0,hM0,?_⟩
  intro M j hM hj m hm
  have hMp : 0<M := by omega
  have hMr : (M:ℝ)≠0 := by exact_mod_cast hMp.ne'
  have hdist : |(((j:ℤ)+m:ℤ):ℝ)-(j:ℝ)|≤ε*(M:ℝ) := by
    push_cast
    convert hm using 1 <;> ring
  obtain ⟨hmpos,hmK⟩ := metric_window_membership M j hMp ((j:ℤ)+m) lo hi ε hε hlo hj hdist
  have hcast : ((((j:ℤ)+m).toNat:ℕ):ℝ)=(j:ℝ)+(m:ℝ) := by
    push_cast
    exact_mod_cast (Int.toNat_of_nonneg hmpos.le)
  have hshift : (((j:ℤ)+m).toNat:ℝ)/(M:ℝ) =
      (j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)) := by rw [hcast]; ring
  have hf := hF M hM ((j:ℤ)+m) hmpos hmK
  rw [hshift] at hf
  have hf' : |actualBond M ((j:ℤ)+m) -
      ∑ k ∈ range N,(1/(M:ℝ))^k*b k ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)))|
      ≤ C*(1/(M:ℝ))^N := by
    simpa only [one_div,div_eq_mul_inv,mul_one,one_mul,inv_pow,mul_comm] using hf
  have hjK : (j:ℝ)/(M:ℝ)∈K := ⟨by linarith [hj.1],by linarith [hj.2]⟩
  have hshiftK : (j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ))∈K := by rw [← hshift]; exact hmK
  have ht := hT ((j:ℝ)/(M:ℝ)) (1/(M:ℝ)) (by positivity) (hball hjK) m
  have hleft : (∑ k ∈ range N,(1/(M:ℝ))^k*
      extended (finiteProfile b N) c η k ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)))) =
      ∑ k ∈ range N,(1/(M:ℝ))^k*b k ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ))) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hret : retract c η ((j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ))) =
        (j:ℝ)/(M:ℝ)+(m:ℝ)*(1/(M:ℝ)) :=
      retract_identity c η (hball hshiftK)
    rw [extended,hret]
    simp only [finiteProfile,if_pos (mem_range.mp hk)]
  have hright : (∑ q ∈ range N,(1/(M:ℝ))^q*bondJet (finiteProfile b N) ((j:ℝ)/(M:ℝ)) q m) =
      ∑ q ∈ range N,(1/(M:ℝ))^q*bondJet b ((j:ℝ)/(M:ℝ)) q m := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [finite_profile_jet b N q (mem_range.mp hq)]
  rw [hleft,hright] at ht
  exact shifted_bond_error b N M j hMp m C ((N:ℝ)*D) hC.le (by positivity) hf' ht

end UniformLanczos.M12MetricUniformShiftedTaylor
#print axioms UniformLanczos.M12MetricUniformShiftedTaylor.uniform_shifted_bond_taylor
