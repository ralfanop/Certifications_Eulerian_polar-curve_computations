import M15_V574D_Asymptotics

noncomputable section
set_option maxHeartbeats 1200000
open Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General
variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq

theorem generalRight_normalization (σ : ℝ) (z : ℂ) (x : ℝ) :
    expPhase (-(q:ℂ)*Complex.I) x * generalFrequencyRightJost base q hq σ z x =
      generalFrequencySolution base q hq σ z x := by
  unfold generalFrequencyRightJost rightJost generalFrequencySolution expPhase
  rw [← mul_assoc,← Complex.exp_add]
  push_cast
  rw [show -(q:ℂ)*Complex.I*(x:ℂ)+Complex.I*((q:ℂ)*(x:ℂ)) = 0 by ring,Complex.exp_zero,one_mul]

theorem generalRight_outgoing (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => expPhase (-(q:ℂ)*Complex.I) x *
      generalFrequencyRightJost base q hq σ z x) atTop (𝓝 1) := by
  simpa only [generalRight_normalization] using generalFrequencySolution_normalized base q hq σ z

theorem generalLeft_reflection (σ : ℝ) (z : ℂ) (x : ℝ) :
    generalFrequencyLeftJost base q hq σ z (-x) =
      generalFrequencyRightJost base q hq σ z x := by
  simp [generalFrequencyLeftJost,generalFrequencyRightJost,leftJost]

theorem generalRight_derivative_normalization (σ : ℝ) (z : ℂ) (x : ℝ) :
    expPhase (-(q:ℂ)*Complex.I) x*deriv (generalFrequencyRightJost base q hq σ z) x =
      (q:ℂ)*(Complex.I*generalFrequencySolution base q hq σ z x +
        deriv (concreteVolterraSolution P σ z) (q*x)) := by
  rw [(generalFrequencyRightJost_deriv base q hq σ z x).deriv,
    (rightJost_deriv P σ z (q*x)).deriv]
  unfold generalFrequencySolution
  -- The normalization removes the outgoing phase exactly.
  have he : expPhase (-(q:ℂ)*Complex.I) x * expPhase Complex.I (q*x) = 1 := by
    unfold expPhase
    rw [← Complex.exp_add]
    push_cast
    rw [show -(q:ℂ)*Complex.I*(x:ℂ)+Complex.I*((q:ℂ)*(x:ℂ)) = 0 by ring,Complex.exp_zero]
  calc
    _ = (q:ℂ)*(expPhase (-(q:ℂ)*Complex.I) x * expPhase Complex.I (q*x)) * (Complex.I*concreteVolterraSolution P σ z (q*x) + deriv (concreteVolterraSolution P σ z) (q*x)) := by ring
    _ = _ := by rw [he,mul_one]

theorem generalRight_derivative_outgoing (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => expPhase (-(q:ℂ)*Complex.I) x *
      deriv (generalFrequencyRightJost base q hq σ z) x) atTop (𝓝 ((q:ℂ)*Complex.I)) := by
  simp_rw [generalRight_derivative_normalization]
  have h := ((generalFrequencySolution_normalized base q hq σ z).const_mul Complex.I).add
    ((rightJost_modulated_deriv_top P σ z).comp (frequency_dilation_top q hq))
  simpa only [Function.comp_apply,mul_one,add_zero] using h.const_mul (q:ℂ)

variable (r : ℝ) (hr : r ≠ 0)

theorem signedRight_outgoing (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => expPhase (-(r:ℂ)*Complex.I) x *
      signedRightJost base r hr σ z x) atTop (𝓝 1) := by
  by_cases hp : 0 < r
  · simpa only [signedRightJost,dif_pos hp] using generalRight_outgoing base r hp σ z
  · have h := Complex.continuous_conj.continuousAt.tendsto.comp
      (generalRight_outgoing base (-r) (neg_frequency_pos r hr hp) σ (conj z))
    have hh : Tendsto (fun x => conj (expPhase (-((-r:ℝ):ℂ)*Complex.I) x *
        generalFrequencyRightJost base (-r) (neg_frequency_pos r hr hp) σ (conj z) x)) atTop (𝓝 1) := by
      simpa only [Function.comp_apply,map_one] using h
    convert hh using 1
    funext x
    simp only [signedRightJost,dif_neg hp,map_mul,expPhase,← Complex.exp_conj,Complex.ofReal_neg,
      map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,mul_neg]
    congr 2
    ring

theorem signedLeft_outgoing (σ : ℝ) (z : ℂ) :
    Tendsto (fun x => expPhase (-(r:ℂ)*Complex.I) x *
      signedLeftJost base r hr σ z (-x)) atTop (𝓝 1) := by
  have h := signedRight_outgoing base r hr σ z
  by_cases hp : 0 < r
  · simpa only [signedRightJost,signedLeftJost,dif_pos hp,generalLeft_reflection] using h
  · simpa only [signedRightJost,signedLeftJost,dif_neg hp,generalLeft_reflection] using h

end M15.Jost522.Fredholm.Parametric.General
