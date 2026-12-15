import UniformLanczos.M12MetricUniformWalkComparison
import UniformLanczos.M12CutoffContourWalkClosure

noncomputable section
open Set Finset Filter
open scoped Topology
open MeasureTheory intervalIntegral
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricUniformWalkComparison
open UniformLanczos.M12MetricContourRateTransport
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffContourWalkClosure
namespace UniformLanczos.M12MetricAssemblyFromCutoff

/-- The sole remaining contour-transfer obligation is the actual bounded
cutoff identity. No uniform metric remainder is a premise. -/
def FiniteCutoffIdentity : Prop :=
  ∀ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (N q : ℕ), q<N → ∀ (a t : ℝ), 0<a →
    ProfileConditions b f γ N →
    ∀ᶠ R : ℕ in atTop,
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
        (∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ a v)*
          cutoffJet b a (γ a v) q R q 0 0*deriv (γ a) v) =
      ((∑' l,cutTerm b a t q R l:ℝ):ℂ)

/-- Exact conditional assembly for the original 5.21 target. The
remaining finite-cutoff identity is stated explicitly. -/
theorem metric_from_cutoff_identity (hcut : FiniteCutoffIdentity) :
    UniformLanczos.KreinMetric521Contract.FinalStatement := by
  intro N hN b f γ hp hr
  have ht (a : ℝ) (ha : 0<a) (t : ℝ) (q : ℕ) (hq : q<N) :
      contourCoefficient b γ a t q = ((∑' l,walkTerm b a t q l:ℝ):ℂ) :=
    cutoff_contour_walk_closure b f γ N q hq a t ha hp (hcut b f γ N q hq a t ha hp)
  refine ⟨?_,?_,?_⟩
  · intro a ha t q hq
    exact ⟨metric_walk_all_orders_summable b a t q,ht a ha t q hq⟩
  · intro a ha t
    exact metric_leading_from_transfer b γ a t (ht a ha t 0 hN)
  · intro S hS hpos T hT
    obtain ⟨Q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    obtain ⟨C,hC,M0,hM0,herr⟩ := uniform_metric_walk_rate_compact b Q
      hp.1 hr S hS hpos T hT.le
    refine ⟨C,hC,M0,hM0,?_⟩
    intro M j hM hMM hj t htT
    exact contour_rate_transport b γ M j (Q+1) hM (by omega) t C
      (fun q hq => ht _ (hpos hj) t q hq) (herr M j hM t hMM hj htT)

end UniformLanczos.M12MetricAssemblyFromCutoff
#print axioms UniformLanczos.M12MetricAssemblyFromCutoff.metric_from_cutoff_identity
