import M15_V607L_TailPicard
import M15_V607K_JostFixedBasis

/-! Arbitrary radial accuracy through the actual moving singular endpoint.
Use a=sqrt(d), not a=d, for the inner Taylor seed; then finish the
transport by a finite sequence of actual Volterra integrals. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE M15.SpatialContinuation M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def spatialPotential (t : ℝ) := Parametric.physicalPotential g.generator.scatteringProfile 1 c t

theorem spatialPotential_continuous : Continuous (g.spatialPotential c) := by
  have hU : Continuous g.generator.U := continuous_iff_continuousAt.mpr fun t =>
    (g.generator.U_deriv t).continuousAt
  have hP : Continuous (fun t : ℝ => P k n c (t:ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((P_analytic k n c (g.reg (globalStrip_real g.Bpos t))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)
  have he : g.spatialPotential c=fun t => P k n c (g.generator.U t:ℂ) := by
    funext t
    rw [g.basis_potential_real c,g.generator.distance_U]
    rfl
  rw [he]
  exact hP.comp hU

theorem innerFrame_rhs (v : State) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t => g.innerFrame c v w t)
      (frameRhs w (g.spatialPotential c t) t (g.innerFrame c v w t)) t := by
  have h := g.innerFrame_hasDerivAt c v w t
  unfold frameRhs innerFrame spatialPotential
  rw [regularFrame_recover]
  exact h

end M15.Normalized.ComplexGeometry.LogGeometry
