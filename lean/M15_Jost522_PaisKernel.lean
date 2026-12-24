import M15_Jost522_VolterraBoundary

/-! Exact real-frequency planePhase conjugation of the outgoing Green kernel.
This identifies the rank-one minus Volterra decomposition before taking
operator determinants. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace M15.Jost522.Fredholm

def planePhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem planePhase_norm (x : ℝ) : ‖planePhase x‖ = 1 := by
  rw [planePhase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem planePhase_inverse (x : ℝ) : planePhase (-x)*planePhase x = 1 := by
  rw [planePhase,planePhase,← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem phase_conjugated_green (x y : ℝ) :
    planePhase (-x)*freeGreen x y*planePhase y = Complex.I/2 - gapKernel x y := by
  unfold planePhase freeGreen waveKernel
  rw [show Complex.exp (Complex.I*((-x:ℝ):ℂ)) *
      (Complex.I/2*Complex.exp (Complex.I*((|x-y|:ℝ):ℂ))) *
      Complex.exp (Complex.I*(y:ℂ)) =
      Complex.I/2*(Complex.exp (Complex.I*((-x:ℝ):ℂ)) *
        Complex.exp (Complex.I*((|x-y|:ℝ):ℂ)) *
        Complex.exp (Complex.I*(y:ℂ))) by ring,
    ← Complex.exp_add,← Complex.exp_add]
  by_cases h : y ≤ x
  · rw [gapKernel_below h,abs_of_nonneg (sub_nonneg.mpr h)]
    have he : Complex.I*((-x:ℝ):ℂ)+Complex.I*((x-y:ℝ):ℂ)+Complex.I*(y:ℂ)=0 := by
      push_cast; ring
    rw [he,Complex.exp_zero,mul_one,sub_zero]
  · have h' : x ≤ y := le_of_not_ge h
    rw [gapKernel_above h',abs_of_nonpos (sub_nonpos.mpr h')]
    have he : Complex.I*((-x:ℝ):ℂ)+Complex.I*((-(x-y):ℝ):ℂ)+Complex.I*(y:ℂ)=
      2*Complex.I*((y-x:ℝ):ℂ) := by push_cast; ring
    rw [he]; ring

namespace Eulerian

theorem concrete_solution_bounded (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖concreteVolterraSolution σ z x‖ ≤
      ∑' n : ℕ, ((1+‖(σ:ℂ)*z‖)*potential.measure.real univ)^n/(n.factorial : ℝ) :=
  volterraSolution_bound potential.measure _ (couplingWeight_cont σ z) _ (couplingWeight_norm σ z) x

theorem concrete_solution_meas (σ : ℝ) (z : ℂ) :
    StronglyMeasurable (concreteVolterraSolution σ z) :=
  volterraSolution_meas potential.measure _ (couplingWeight_cont σ z) _ (couplingWeight_norm σ z)

theorem concrete_solution_normalized (σ : ℝ) (z : ℂ) :
    Tendsto (concreteVolterraSolution σ z) atTop (𝓝 1) :=
  volterraSolution_normalized potential.measure _ (couplingWeight_cont σ z) _ (couplingWeight_norm σ z)

theorem concrete_solution_unique (σ : ℝ) (z : ℂ) (g : ℝ → ℂ)
    (hg : StronglyMeasurable g) (K : ℝ) (hK : ∀ y, ‖g y‖ ≤ K)
    (he : ∀ x, g x = 1 + ∫ y, gapKernel x y *
      ((v y : ℂ)-(σ:ℂ)*z*(W y:ℂ))*g y) : g = concreteVolterraSolution σ z := by
  apply solution_unique potential.measure _ (couplingWeight_cont σ z) _ (couplingWeight_norm σ z) g hg K hK
  intro x
  rw [he x]
  congr 1
  calc
    _ = ∫ y, ((v y : ℂ)-(σ:ℂ)*z*(W y:ℂ))*(gapKernel x y*g y) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = ∫ y, couplingWeight σ z y * (gapKernel x y*g y) ∂potential.measure :=
      (coupling_integral_density σ z _).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring

end Eulerian
end M15.Jost522.Fredholm
