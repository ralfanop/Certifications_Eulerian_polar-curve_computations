import UniformLanczos.Theorem516Contract20261205
import UniformLanczos.Theorem516ActualPairProducts20261206
import EulerianGrothendieck.KreinBilateralJacobi20261127

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Set Finset Complex
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualStabilityInputs20261205
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
open M12BilateralJacobi
namespace UniformLanczos.KreinMetric521Contract

def bonds (M : ℕ) (hM : 4 ≤ M) : Bonds :=
  ⟨actualBond M, actual_bond_global M hM⟩

def metric (M : ℕ) (hM : 4 ≤ M) (j : ℕ) (t : ℝ) : ℂ :=
  entry (NormedSpace.exp ℂ (((-(2*t):ℝ):ℂ) • J (bonds M hM))) j j

theorem metric_zero (M : ℕ) (hM : 4 ≤ M) (j : ℕ) :
    metric M hM j 0 = 1 := by
  unfold metric
  have hz : (((-(2*(0:ℝ)):ℝ):ℂ) • J (bonds M hM)) = (0:Op) := by simp
  rw [hz, NormedSpace.exp_zero]
  simp [entry, lp.single_apply]

/-- I_0(4tb) in its factorial-series normalization. -/
def besselLeading (b t : ℝ) : ℝ :=
  ∑' l : ℕ, (2*t*b)^(2*l)/((l.factorial:ℝ)^2)

def contourCoefficient (b : Profiles) (γ : ℝ → ℝ → ℂ)
    (a t : ℝ) (q : ℕ) : ℂ :=
  (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
    (∫ v in (0:ℝ)..1,
      Complex.exp (((2*t:ℝ):ℂ)*γ a v)*resolventJet b a (γ a v) q 0 0 *
        deriv (γ a) v)

def walkTerm (b : Profiles) (a t : ℝ) (q l : ℕ) : ℝ :=
  (2*t)^(2*l)/((2*l).factorial:ℝ) *
    ∑ w : Walk (2*l) 0,
      (∏ k : Fin (2*l), ∑ r ∈ range (q+1),
        Polynomial.monomial r (bondJet b a r (walkBondIndex 0 w k))).coeff q

/-- Exact target, including the actual coefficients, their summability
and the compact-uniform error. This proposition is not a proof. -/
def FinalStatement : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
      ProfileConditions b f γ N ∧ FiniteRate b N ∧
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
              contourCoefficient b γ ((j:ℝ)/(M:ℝ)) t q/(M:ℂ)^q)‖ ≤ C/(M:ℝ)^N)

end UniformLanczos.KreinMetric521Contract
#print axioms UniformLanczos.KreinMetric521Contract.metric_zero
