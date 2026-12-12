import UniformLanczos.Theorem516Contract20261205

set_option maxHeartbeats 6000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem59 UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12FiniteRateDescent

theorem finite_rate_drop_one (b : Profiles) (N : ℕ) (hr : FiniteRate b (N+1))
    (hb : ContinuousOn (b N) (Ioi 0)) : FiniteRate b N := by
  intro S hS hpos
  obtain ⟨C,hC,M0,hM0,herr⟩ := hr S hS hpos
  have hK : IsCompact ((fun a => |b N a|) '' S) :=
    hS.image_of_continuousOn (hb.mono hpos).abs
  obtain ⟨D,hD⟩ := hK.bddAbove
  refine ⟨C+max D 0,by linarith [le_max_right D 0],M0,hM0,?_⟩
  intro M j hM hj
  let a : ℝ := (j:ℝ)/(M:ℝ)
  have hMnat : 1≤M := by omega
  have hMreal : 1≤(M:ℝ) := by exact_mod_cast hMnat
  have hMp : 0<(M:ℝ) := by linarith
  have hD' : |b N a| ≤ max D 0 :=
    (hD (Set.mem_image_of_mem _ hj)).trans (le_max_left _ _)
  have h := herr M j hM hj
  rw [Finset.sum_range_succ] at h
  change |Real.sqrt (betaM M j)/(M:ℝ) -
    ∑ q∈range N,b q a/(M:ℝ)^q|≤_
  have he : Real.sqrt (betaM M j)/(M:ℝ) - ∑ q∈range N,b q a/(M:ℝ)^q =
      (Real.sqrt (betaM M j)/(M:ℝ) -
        (∑ q∈range N,b q a/(M:ℝ)^q + b N a/(M:ℝ)^N)) + b N a/(M:ℝ)^N := by ring
  rw [he]
  have hpow : (M:ℝ)^N≤(M:ℝ)^(N+1) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg hMp.le N) (sub_nonneg.mpr hMreal)]
  have hC' : C/(M:ℝ)^(N+1)≤C/(M:ℝ)^N :=
    div_le_div_of_nonneg_left hC.le (pow_pos hMp _) hpow
  calc
    _ ≤ |Real.sqrt (betaM M j)/(M:ℝ) -
        (∑ q∈range N,b q a/(M:ℝ)^q + b N a/(M:ℝ)^N)| + |b N a/(M:ℝ)^N| :=
      abs_add_le _ _
    _ ≤ C/(M:ℝ)^(N+1)+max D 0/(M:ℝ)^N := by
      apply add_le_add h
      rw [abs_div,abs_of_nonneg (pow_nonneg hMp.le _)]
      exact div_le_div_of_nonneg_right hD' (pow_nonneg hMp.le _)
    _ ≤ C/(M:ℝ)^N+max D 0/(M:ℝ)^N := add_le_add_right hC' _
    _ = _ := by rw [add_div]

end UniformLanczos.M12FiniteRateDescent
#print axioms UniformLanczos.M12FiniteRateDescent.finite_rate_drop_one
