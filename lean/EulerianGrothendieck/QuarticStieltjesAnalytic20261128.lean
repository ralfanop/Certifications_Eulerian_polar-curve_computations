import Mathlib
import EulerianGrothendieck.QuarticStieltjes20261128

/-! Actual Eulerian sech Mellin derivative, including the analytic bounds.
This module does not assume a derivative of the integral. The Connon
evaluation and the identification of the Dirichlet beta Mellin transform
are separate remaining tasks. -/
namespace M12.QuarticStieltjesAnalytic
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology

def eulerianSech (t : ℝ) : ℂ :=
  ((2 / (Real.exp t + Real.exp (-t)) : ℝ) : ℂ)

theorem eulerianSech_eq (t : ℝ) :
    eulerianSech t = ((1 / Real.cosh t : ℝ) : ℂ) := by
  unfold eulerianSech
  rw [Real.cosh_eq]
  congr 1
  field_simp

theorem sech_continuous : Continuous eulerianSech := by
  unfold eulerianSech
  apply Complex.continuous_ofReal.comp
  apply continuous_const.div
  · exact Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)
  · intro t
    positivity

theorem sech_norm_le_exp (t : ℝ) :
    ‖eulerianSech t‖ ≤ 2 * Real.exp (-t) := by
  rw [eulerianSech, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity : 0 < Real.exp t + Real.exp (-t))]
  have h : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [sq_nonneg (Real.exp (-t))]

theorem sech_exp_decay :
    eulerianSech =O[atTop] (fun t : ℝ => Real.exp (-(1:ℝ) * t)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall ?_)
  intro t
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using sech_norm_le_exp t

theorem sech_bounded_zero :
    eulerianSech =O[𝓝[>] (0:ℝ)] (fun t : ℝ => t ^ (-(0:ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  simpa using (sech_norm_le_exp t).trans (by linarith : 2 * Real.exp (-t) ≤ 2)

theorem actual_mellin_derivative :
    MellinConvergent (fun t => Real.log t • eulerianSech t) (1:ℂ) ∧
    HasDerivAt (mellin eulerianSech)
      (∫ t : ℝ in Ioi 0, Real.log t • eulerianSech t) (1:ℂ) := by
  have hloc : LocallyIntegrableOn eulerianSech (Ioi 0) volume :=
    sech_continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : eulerianSech =O[atTop] (fun t : ℝ => t ^ (-(2:ℝ))) :=
    sech_exp_decay.trans (Real.isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1) 2).isBigO
  have h := mellin_hasDerivAt_of_isBigO_rpow hloc htop
    (by norm_num : (1:ℂ).re < (2:ℝ)) sech_bounded_zero
    (by norm_num : (0:ℝ) < (1:ℂ).re)
  simpa [mellin] using h

theorem actual_gamma_derivative :
    HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 :=
  Real.hasDerivAt_Gamma_one

/-- Discharge the Gamma premise in the previously checked product rule.
The remaining beta value and derivative are explicitly stated. -/
theorem mellin_product_gamma_discharged (beta : ℝ → ℝ)
    (hb0 : beta 1 = Real.pi/4)
    (hb : HasDerivAt beta
      ((Real.pi/4)*(Real.eulerMascheroniConstant + M12.QuarticStieltjes.quarticLog)) 1) :
    HasDerivAt (fun s => 2*Real.Gamma s*beta s)
      (Real.pi/2*M12.QuarticStieltjes.quarticLog) 1 :=
  M12.QuarticStieltjes.mellin_product_derivative beta Real.eulerMascheroniConstant
    actual_gamma_derivative hb0 hb

#print axioms eulerianSech_eq
#print axioms sech_continuous
#print axioms sech_norm_le_exp
#print axioms sech_exp_decay
#print axioms sech_bounded_zero
#print axioms actual_mellin_derivative
#print axioms actual_gamma_derivative
#print axioms mellin_product_gamma_discharged
end
end M12.QuarticStieltjesAnalytic
