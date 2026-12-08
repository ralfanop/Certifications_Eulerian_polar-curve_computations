import UniformLanczos.ActualUniformAssembly20261205
import UniformLanczos.ActualCanonicalDerivativeCoefficients20261204
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
open Complex Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualUniformAssembly20261205
open UniformLanczos.Theorem59
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.Theorem516Contract20261205

/-- A common open convex holomorphic neighborhood and a C¹ contour of
index one about the frozen spectral interval. Convexity is a sufficient
local choice for contour deformation in (199); it excludes disconnected
or holed analytic neighborhoods admitting unrelated contour components.
The index is normalized exactly as (199). -/
def AdmissibleAt (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (b : Profiles) (N : ℕ) (a : ℝ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧
    (∀ x ∈ Icc (-2*b 0 a) (2*b 0 a), (x:ℂ) ∈ U) ∧
    (∀ k < N, AnalyticOnNhd ℂ (f k) U) ∧
    ContDiff ℝ 1 (γ a) ∧ ContinuousOn (γ a) (Icc 0 1) ∧ γ a 0 = γ a 1 ∧
    (∀ t ∈ Icc (0:ℝ) 1, γ a t ∈ U ∧
      ∀ x ∈ Icc (-2*b 0 a) (2*b 0 a), γ a t ≠ (x:ℂ)) ∧
    (∀ x ∈ Icc (-2*b 0 a) (2*b 0 a),
      IntervalIntegrable (fun t => (γ a t-(x:ℂ))⁻¹*deriv (γ a) t) volume 0 1 ∧
      (2*(Real.pi:ℂ)*I)⁻¹ * (∫ t in (0:ℝ)..1,
        (γ a t-(x:ℂ))⁻¹*deriv (γ a) t) = 1)

/-- The coefficient recursion (200) is imposed on the actual contour
functional. Its reality and all recursive sums must be verified,
rather than relying on a real-part projection or totalized tsum. -/
def ProfileConditions (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) : Prop :=
  (∀ q < N, AnalyticOnNhd ℝ (b q) (Ioi 0)) ∧
  (∀ a > 0, b 0 a = Real.sqrt (UniformLanczos.Profile.F a)) ∧
  (∀ q < N, ∀ x ∈ Ioo (-(1/2):ℝ) (1/2), f q (x:ℂ) = (canonicalF q x:ℂ)) ∧
  (∀ a > 0, AdmissibleAt f γ b N a) ∧
  (∀ a > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ q < N, ∀ k, 0 < k → k ≤ q →
    ∀ i j : ℤ,
      Summable (fun m : ℤ => frozenKernel (b 0 a) (γ a t) i m *
        ((bondJet b a k m:ℂ)*resolventJet b a (γ a t) (q-k) (m-1) j +
         (bondJet b a k (m+1):ℂ)*resolventJet b a (γ a t) (q-k) (m+1) j))) ∧
  (∀ a > 0, ∀ q < N, (contourG f γ b a q).im = 0) ∧
  (∀ a : ℝ, 0 < a → ∀ q : ℕ, q+1 < N →
    (contourG f γ (withoutTop b (q+1)) a (q+1)).im = 0 ∧
    b (q+1) a =
      -(b 0 a*actualG f γ (withoutTop b (q+1)) a (q+1) +
        ∑ k ∈ range q, b (k+1) a*actualG f γ b a (q-k)) /
        (2*deriv UniformLanczos.Profile.H (2*b 0 a)))

def FiniteRate (b : Profiles) (N : ℕ) : Prop :=
  ∀ S : Set ℝ, IsCompact S → S ⊆ Ioi 0 →
    ∃ C : ℝ, 0 < C ∧ ∃ M0 : ℕ, 4 ≤ M0 ∧ ∀ M j : ℕ, M0 ≤ M →
      (j:ℝ)/(M:ℝ) ∈ S →
      |Real.sqrt (betaM M j)/(M:ℝ) -
        ∑ q ∈ range N, b q ((j:ℝ)/(M:ℝ))/(M:ℝ)^q| ≤ C/(M:ℝ)^N

/-- Strict proposed acceptance type for the original statement
(196)-(200): actual canonical coefficients, real-analytic profiles,
admissible contours, genuine recursive sums, exact recursion, uniqueness,
and compact-uniform error at every finite order. This is a definition of
the target, not a proof or an axiom. -/
def FinalStatement : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
      ProfileConditions b f γ N ∧ FiniteRate b N ∧
      (∀ (c : Profiles) (g : ℕ → ℂ → ℂ) (η : ℝ → ℝ → ℂ),
        ProfileConditions c g η N →
        ∀ q < N, ∀ a > 0, c q a = b q a)

end UniformLanczos.Theorem516Contract20261205
