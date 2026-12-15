import UniformLanczos.M12CutoffAdmissibleContourLimit
import UniformLanczos.M12CutoffWalkSeriesLimit
import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.KreinMetric521Contract
import UniformLanczos.M12SpatialCutoff02
import UniformLanczos.ActualLocalizedRemainder20261205
import UniformLanczos.Theorem516Contract20261205

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.M12CutoffAdmissibleContourLimit
open UniformLanczos.M12CutoffWalkSeriesLimit
open UniformLanczos.M12CutoffRecursiveGrowth
namespace UniformLanczos.M12CutoffContourWalkClosure


/-- The all-order M1 problem is reduced to a finite-support carrier
identity. The remaining equality is explicit rather than an axiom. -/
theorem cutoff_contour_walk_closure (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N q : ℕ) (hq : q<N)
    (a t : ℝ) (ha : 0<a) (hp : ProfileConditions b f γ N)
    (hfinite : ∀ᶠ R : ℕ in atTop,
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
        (∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ a v)*
          cutoffJet b a (γ a v) q R q 0 0*deriv (γ a) v) =
      ((∑' l,cutTerm b a t q R l:ℝ):ℂ)) :
    contourCoefficient b γ a t q = ((∑' l,walkTerm b a t q l:ℝ):ℂ) := by
  have hb : b 0 a=leading a := (hp.2.1 a ha).trans (leading_sqrt ha).symm
  have hγ := hp.2.2.2.1 a ha
  have hleft := cutoff_admissible_contour_limit b f γ N a t ha hb hγ q q le_rfl
  have hright := cutoff_walk_series_limit b a t ha q (fun k hk => hp.1 k (hk.trans_lt hq))
  have hcast : Tendsto (fun R : ℕ => ((∑' l,cutTerm b a t q R l:ℝ):ℂ)) atTop
      (𝓝 ((∑' l,walkTerm b a t q l:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hright
  have heq :
      (fun R : ℕ => (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
        (∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ a v)*
          cutoffJet b a (γ a v) q R q 0 0*deriv (γ a) v)) =ᶠ[atTop]
      (fun R : ℕ => ((∑' l,cutTerm b a t q R l:ℝ):ℂ)) := hfinite
  exact tendsto_nhds_unique hleft (hcast.congr' (Filter.EventuallyEq.symm heq))

end UniformLanczos.M12CutoffContourWalkClosure
#print axioms UniformLanczos.M12CutoffContourWalkClosure.cutoff_contour_walk_closure
