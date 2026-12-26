import M15_V574E_Tails

/-! From the weighted series to the physical complex-frequency ODE.
The only change of multiplier is division by the nonzero wave number. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm couplingWeight_density
  coupling_integral_density physicalPotential physicalPotential_cont physicalPotential_even)

variable (k : UpperWave) (base : Profile)

def physicalGreen (x y : ℝ) : ℂ := freeGreen k x y / k.q

def physicalGap (x y : ℝ) : ℂ := gapKernel k x y / k.q

theorem physicalGreen_exact (x y : ℝ) :
    physicalGreen k x y = Complex.I/(2*k.q)*Complex.exp (Complex.I*k.q*((|x-y|:ℝ):ℂ)) := by
  unfold physicalGreen freeGreen waveKernel
  field_simp [k.nonzero]

theorem physicalGap_exact (x y : ℝ) (h : x ≤ y) :
    physicalGap k x y = Complex.I/(2*k.q)*(1-Complex.exp (2*Complex.I*k.q*((y-x:ℝ):ℂ))) := by
  unfold physicalGap
  rw [gapKernel_above k h]
  field_simp [k.nonzero]

theorem physicalGreen_norm (x y : ℝ) :
    ‖physicalGreen k x y‖ ≤ 1/(2*‖k.q‖) := by
  rw [physicalGreen_exact,norm_mul,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num]
  have he : ‖Complex.exp (Complex.I*k.q*((|x-y|:ℝ):ℂ))‖ ≤ 1 := by
    change ‖expPhase (Complex.I*k.q) |x-y|‖ ≤ 1
    rw [phase_norm_formula,← Real.exp_zero,Real.exp_le_exp]
    nlinarith [mul_nonneg k.im_nonneg (abs_nonneg (x-y))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/(2*‖k.q‖))

theorem physicalGap_norm (x y : ℝ) : ‖physicalGap k x y‖ ≤ 1/‖k.q‖ := by
  rw [physicalGap,norm_div]
  exact div_le_div_of_nonneg_right (gapKernel_norm k x y) (norm_nonneg _)

def scaledWeight (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := couplingWeight base σ z x/k.q

def scaledBound (σ : ℝ) (z : ℂ) : ℝ := (1+‖(σ:ℂ)*z‖)/‖k.q‖

theorem scaledWeight_cont (σ : ℝ) (z : ℂ) : Continuous (scaledWeight k base σ z) :=
  (couplingWeight_cont base σ z).div_const _

theorem scaledWeight_norm (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖scaledWeight k base σ z x‖ ≤ scaledBound k σ z := by
  rw [scaledWeight,scaledBound,norm_div]
  exact div_le_div_of_nonneg_right (couplingWeight_norm base σ z x) (norm_nonneg _)

def solution (σ : ℝ) (z : ℂ) : ℝ → ℂ :=
    volterraSolution k base.measure (scaledWeight k base σ z)

def determinant (σ : ℝ) (z : ℂ) : ℂ :=
    minorDet k base.measure (scaledWeight k base σ z)

def amplitude (σ : ℝ) (z : ℂ) : ℂ :=
    incomingAmplitude k base.measure (scaledWeight k base σ z)

theorem determinant_eq_amplitude (σ : ℝ) (z : ℂ) :
    determinant k base σ z = amplitude k base σ z :=
  integral_minor_jost_pais k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z)

theorem minor_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖fullFredholmTerm k n base.measure (scaledWeight k base σ z)‖) :=
  fullFredholm_norm_summable k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z)

theorem solution_bound (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖solution k base σ z x‖ ≤ ∑' n : ℕ, (scaledBound k σ z*base.measure.real univ)^n/(n.factorial:ℝ) :=
  volterraSolution_bound k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z) x

theorem solution_meas (σ : ℝ) (z : ℂ) : StronglyMeasurable (solution k base σ z) :=
  volterraSolution_meas k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z)

theorem solution_normalized (σ : ℝ) (z : ℂ) :
    Tendsto (solution k base σ z) atTop (𝓝 1) :=
  volterraSolution_normalized k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z)

theorem scaled_integral (σ : ℝ) (z : ℂ) (g : ℝ → ℂ) :
    (∫ y, scaledWeight k base σ z y*g y ∂base.measure) =
      ∫ y, physicalPotential base σ z y/k.q*g y := by
  unfold scaledWeight
  calc
    _ = ∫ y, couplingWeight base σ z y*(g y/k.q) ∂base.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = ∫ y, physicalPotential base σ z y*(g y/k.q) := coupling_integral_density base σ z _
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring

theorem solution_equation (σ : ℝ) (z : ℂ) (x : ℝ) :
    solution k base σ z x = 1 + ∫ y, physicalGap k x y*physicalPotential base σ z y*solution k base σ z y := by
  unfold solution
  rw [volterraSolution_equation k base.measure _ (scaledWeight_cont k base σ z) _ (scaledWeight_norm k base σ z)]
  congr 1
  calc
    _ = ∫ y, scaledWeight k base σ z y*(gapKernel k x y*volterraSolution k base.measure (scaledWeight k base σ z) y)
        ∂base.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = _ := by
      rw [scaled_integral]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by unfold physicalGap; ring

def source (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
    physicalPotential base σ z x*solution k base σ z x

theorem source_integrable (σ : ℝ) (z : ℂ) : Integrable (source k base σ z) := by
  let C := 1+‖(σ:ℂ)*z‖
  let B := ∑' n : ℕ, (scaledBound k σ z*base.measure.real univ)^n/(n.factorial:ℝ)
  apply (base.density_integrable.const_mul (C*B)).mono'
  · exact ((physicalPotential_cont base σ z).stronglyMeasurable.mul (solution_meas k base σ z)).aestronglyMeasurable
  · filter_upwards [] with x
    have hd : 0 ≤ base.density x := (base.density_pos x).le
    have hu : ‖physicalPotential base σ z x‖ ≤ C*base.density x := by
      rw [show physicalPotential base σ z x = couplingWeight base σ z x*(base.density x:ℂ) from
        (couplingWeight_density base σ z x).symm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (couplingWeight_norm base σ z x) hd
    rw [source,norm_mul]
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ (C*base.density x)*B := mul_le_mul hu (solution_bound k base σ z x) (norm_nonneg _) (mul_nonneg hC0 hd)
      _ = _ := by unfold Profile.density; ring

theorem solution_tails (σ : ℝ) (z : ℂ) (x : ℝ) :
    solution k base σ z x =
      1+(Complex.I/(2*k.q))*(rightTail (source k base σ z) x-complexModulated k (source k base σ z) x) := by
  rw [solution_equation]
  congr 1
  have h := gap_integral_tails k _ (source_integrable k base σ z) x
  rw [show (fun y => physicalGap k x y*physicalPotential base σ z y*solution k base σ z y) =
    (fun y => (k.q)⁻¹*(gapKernel k x y*source k base σ z y)) from funext fun y => by
    unfold physicalGap source; ring,integral_const_mul,h]
  field_simp [k.nonzero]; exact Or.inl (mul_comm _ _)

theorem solution_cont (σ : ℝ) (z : ℂ) : Continuous (solution k base σ z) := by
  -- Establish continuity of the modulated tail without presupposing a continuous source.
  rw [funext (solution_tails k base σ z)]
  apply continuous_const.add
  apply continuous_const.mul
  apply (rightTail_cont _ (source_integrable k base σ z)).sub
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := x-1
  have hax : a < x := by dsimp [a]; linarith
  have he : (fun y => complexModulated k (source k base σ z) y) =ᶠ[𝓝 x]
      fun y => expPhase (-(2*Complex.I*k.q)) y*rightTail (cutoffSource k (source k base σ z) a) y := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    exact complexModulated_cutoff k _ a y hy.le
  exact ((expPhase_cont _).mul (rightTail_cont _ (cutoffSource_integrable k _ (source_integrable k base σ z) a))).continuousAt.congr he.symm

theorem source_cont (σ : ℝ) (z : ℂ) : Continuous (source k base σ z) :=
  (physicalPotential_cont base σ z).mul (solution_cont k base σ z)

theorem solution_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (solution k base σ z) (-complexModulated k (source k base σ z) x) x := by
  rw [funext (solution_tails k base σ z)]
  have hA := rightTail_deriv _ (source_integrable k base σ z) (source_cont k base σ z) x
  have hB := complexModulated_deriv k _ (source_integrable k base σ z) (source_cont k base σ z) x
  convert (hasDerivAt_const x (1:ℂ)).add ((hA.sub hB).const_mul (Complex.I/(2*k.q))) using 1
  field_simp [k.nonzero]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem solution_second_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (solution k base σ z))
      (source k base σ z x-2*Complex.I*k.q*deriv (solution k base σ z) x) x := by
  have he : deriv (solution k base σ z) = fun y => -complexModulated k (source k base σ z) y :=
    funext fun y => (solution_deriv k base σ z y).deriv
  rw [he]
  convert (complexModulated_deriv k _ (source_integrable k base σ z) (source_cont k base σ z) x).neg using 1
  ring

theorem amplitude_source (σ : ℝ) (z : ℂ) :
    amplitude k base σ z = 1+(Complex.I/(2*k.q))*(∫ y, source k base σ z y) := by
  unfold amplitude incomingAmplitude
  congr 1
  rw [← integral_const_mul]
  calc
    _ = ∫ y, scaledWeight k base σ z y*((Complex.I/2)*solution k base σ z y) ∂base.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by unfold solution; ring
    _ = _ := by
      rw [scaled_integral]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by unfold source; ring

end M15.Jost522.Fredholm.ComplexWave
