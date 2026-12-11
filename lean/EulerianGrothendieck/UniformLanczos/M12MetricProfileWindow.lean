import UniformLanczos.KreinMetric521Contract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.KreinMetric521Contract
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12MetricProfileWindow

/-- The finite-rate premise controls actual integer bonds throughout
an enlarged compact window; it is not merely a bound at the centre. -/
theorem actual_profile_bond_window (b : Profiles) (N : ℕ) (hr : FiniteRate b N)
    (S : Set ℝ) (hS : IsCompact S) (hpos : S ⊆ Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ M0 : ℕ, 4 ≤ M0 ∧ ∀ M : ℕ, M0 ≤ M →
      ∀ m : ℤ, 0 < m → (m.toNat:ℝ)/(M:ℝ) ∈ S →
      |actualBond M m - ∑ q∈range N, b q ((m.toNat:ℝ)/(M:ℝ))/(M:ℝ)^q| ≤ C/(M:ℝ)^N := by
  obtain ⟨C,hC,M0,hM0,h⟩ := hr S hS hpos
  refine ⟨C,hC,M0,hM0,?_⟩
  intro M hM m hm hmem
  simpa only [actualBond,if_pos hm] using h M m.toNat hM hmem

/-- A positive compact proportional-index interval has an explicit
enlargement containing all integer bonds within a proportional radius. -/
theorem metric_window_membership (M j : ℕ) (hM : 0 < M) (m : ℤ)
    (lo hi ε : ℝ) (hε : 0 < ε) (hlo : ε < lo)
    (hj : (j:ℝ)/(M:ℝ) ∈ Icc lo hi)
    (hm : |(m:ℝ)-(j:ℝ)|≤ε*(M:ℝ)) :
    0 < m ∧ (m.toNat:ℝ)/(M:ℝ) ∈ Icc (lo-ε) (hi+ε) := by
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hjlo := (le_div_iff₀ hM').mp hj.1
  have hjhi := (div_le_iff₀ hM').mp hj.2
  have hdist := abs_le.mp hm
  have hmlo : (lo-ε)*(M:ℝ)≤(m:ℝ) := by nlinarith [hdist.1,hjlo]
  have hmhi : (m:ℝ)≤(hi+ε)*(M:ℝ) := by nlinarith [hdist.2,hjhi]
  have hmpos : 0 < (m:ℝ) := lt_of_lt_of_le (mul_pos (sub_pos.mpr hlo) hM') hmlo
  have hmpos' : 0 < m := by exact_mod_cast hmpos
  have hcast : (m.toNat:ℝ)=(m:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hmpos'.le
  refine ⟨hmpos',?_⟩
  rw [hcast]
  exact ⟨(le_div_iff₀ hM').mpr hmlo,(div_le_iff₀ hM').mpr hmhi⟩

end UniformLanczos.M12MetricProfileWindow
#print axioms UniformLanczos.M12MetricProfileWindow.actual_profile_bond_window
#print axioms UniformLanczos.M12MetricProfileWindow.metric_window_membership
