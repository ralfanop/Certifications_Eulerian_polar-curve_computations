import M12Final
import M12Recurrence
noncomputable section
open Set Finset Complex
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516Conditional20261207
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualStabilityInputs20261205
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open M12BilateralJacobi

open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12RevisedTransfer
namespace UniformLanczos.M12Closure
theorem metric_from_revised (n : ℕ) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (h : UniformLanczos.M12RevisedTransfer.Inputs f γ n) :
    let N := n+1;
    let b := actualProfile f γ;
      (∀ a > 0, ∀ t : ℝ, ∀ q < N,
        Summable (walkTerm b a t q) ∧
        contourCoefficient b γ a t q = ((∑' l, walkTerm b a t q l):ℝ)) ∧
      (∀ a > 0, ∀ t : ℝ,
        contourCoefficient b γ a t 0 = (besselLeading (b 0 a) t:ℂ)) ∧
      (∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 → ∀ T > 0,
        ∃ C : ℝ, 0<C ∧ ∃ M0 : ℕ, 4≤M0 ∧
          ∀ M j : ℕ, ∀ hM : 4≤M, M0≤M →
          (j:ℝ)/(M:ℝ)∈S → ∀ t : ℝ, |t|≤T →
          ‖metric M hM j t -
            (besselLeading (b 0 ((j:ℝ)/(M:ℝ))) t:ℂ) -
            ∑ q ∈ range N, (if q=0 then 0 else
              contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q/(M:ℂ)^q)‖ ≤ C/(M:ℝ)^N) := by
  obtain ⟨hp,hr,_⟩ := UniformLanczos.M12RevisedTransfer.recurrence n f γ h
  exact kreinMetric521 (n+1) (Nat.succ_pos n) (actualProfile f γ) f γ hp hr
#print axioms metric_from_revised
end UniformLanczos.M12Closure
