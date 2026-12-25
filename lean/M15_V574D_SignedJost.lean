import M15_V574D_PhysicalTrace
import M15_Jost574_NormalizedScattering

/-! Signed real wave numbers. The negative-frequency solution is the
conjugate of the positive-frequency solution at conjugate coupling.
The Wronskian is computed with actual real-coordinate derivatives. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General

variable (base : Profile) (q : ℝ) (hq : q ≠ 0)

include hq in
theorem neg_frequency_pos (hp : ¬ 0 < q) : 0 < -q :=
  neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hq)

def signedRightJost (σ : ℝ) (z : ℂ) : ℝ → ℂ :=
  if hp : 0 < q then generalFrequencyRightJost base q hp σ z
  else fun x => conj (generalFrequencyRightJost base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)

def signedLeftJost (σ : ℝ) (z : ℂ) : ℝ → ℂ :=
  if hp : 0 < q then generalFrequencyLeftJost base q hp σ z
  else fun x => conj (generalFrequencyLeftJost base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)

def signedDet (σ : ℝ) (z : ℂ) : ℂ :=
  if hp : 0 < q then generalFrequencyDet base q hp σ z
  else conj (generalFrequencyDet base (-q) (neg_frequency_pos q hq hp) σ (conj z))

def signedWronskian (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  signedLeftJost base q hq σ z x * deriv (signedRightJost base q hq σ z) x -
    deriv (signedLeftJost base q hq σ z) x * signedRightJost base q hq σ z x

theorem real_deriv_conj {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun y => conj (f y)) (conj d) x := by
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

theorem physicalPotential_conj (σ : ℝ) (z : ℂ) (x : ℝ) :
    conj (physicalPotential base σ (conj z) x) = physicalPotential base σ z x := by
  simp [physicalPotential]

theorem signedRightJost_differentiable (σ : ℝ) (z : ℂ) (x : ℝ) :
    DifferentiableAt ℝ (signedRightJost base q hq σ z) x := by
  unfold signedRightJost
  split
  · exact (generalFrequencyRightJost_deriv base _ _ σ z x).differentiableAt
  · exact (real_deriv_conj (generalFrequencyRightJost_deriv base _ _ σ (conj z) x)).differentiableAt

theorem signedLeftJost_differentiable (σ : ℝ) (z : ℂ) (x : ℝ) :
    DifferentiableAt ℝ (signedLeftJost base q hq σ z) x := by
  unfold signedLeftJost
  split
  · exact (generalFrequencyLeftJost_deriv base _ _ σ z x).differentiableAt
  · exact (real_deriv_conj (generalFrequencyLeftJost_deriv base _ _ σ (conj z) x)).differentiableAt

theorem signedRightJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (signedRightJost base q hq σ z))
      ((physicalPotential base σ z x-(q:ℂ)^2)*signedRightJost base q hq σ z x) x := by
  unfold signedRightJost
  split
  · exact generalFrequencyRightJost_ode base _ _ σ z x
  · rename_i hp
    let f := generalFrequencyRightJost base (-q) (neg_frequency_pos q hq hp) σ (conj z)
    have hd : deriv (fun y => conj (f y)) = fun y => conj (deriv f y) :=
      funext fun y => (real_deriv_conj
        (generalFrequencyRightJost_deriv base (-q) (neg_frequency_pos q hq hp) σ (conj z) y)).deriv.trans
          (congrArg conj (generalFrequencyRightJost_deriv base (-q) (neg_frequency_pos q hq hp) σ (conj z) y).deriv).symm
    change HasDerivAt (deriv (fun y => conj (f y))) _ x
    rw [hd]
    have h := real_deriv_conj (generalFrequencyRightJost_ode base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)
    simp only [map_mul,map_sub,map_pow,Complex.ofReal_neg,map_neg,Complex.conj_ofReal,neg_sq,
      physicalPotential_conj] at h
    exact h

theorem signedLeftJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (signedLeftJost base q hq σ z))
      ((physicalPotential base σ z x-(q:ℂ)^2)*signedLeftJost base q hq σ z x) x := by
  unfold signedLeftJost
  split
  · exact generalFrequencyLeftJost_ode base _ _ σ z x
  · rename_i hp
    let f := generalFrequencyLeftJost base (-q) (neg_frequency_pos q hq hp) σ (conj z)
    have hd : deriv (fun y => conj (f y)) = fun y => conj (deriv f y) :=
      funext fun y => (real_deriv_conj
        (generalFrequencyLeftJost_deriv base (-q) (neg_frequency_pos q hq hp) σ (conj z) y)).deriv.trans
          (congrArg conj (generalFrequencyLeftJost_deriv base (-q) (neg_frequency_pos q hq hp) σ (conj z) y).deriv).symm
    change HasDerivAt (deriv (fun y => conj (f y))) _ x
    rw [hd]
    have h := real_deriv_conj (generalFrequencyLeftJost_ode base (-q) (neg_frequency_pos q hq hp) σ (conj z) x)
    simp only [map_mul,map_sub,map_pow,Complex.ofReal_neg,map_neg,Complex.conj_ofReal,neg_sq,
      physicalPotential_conj] at h
    exact h

theorem signedWronskian_identity (σ : ℝ) (z : ℂ) (x : ℝ) :
    signedWronskian base q hq σ z x = 2*Complex.I*(q:ℂ)*signedDet base q hq σ z := by
  by_cases hp : 0 < q
  · simpa only [signedWronskian,signedRightJost,signedLeftJost,signedDet,dif_pos hp]
      using generalFrequencyWronskian_identity base q hp σ z x
  · let p := neg_frequency_pos q hq hp
    have hR := real_deriv_conj (generalFrequencyRightJost_deriv base (-q) p σ (conj z) x)
    have hL := real_deriv_conj (generalFrequencyLeftJost_deriv base (-q) p σ (conj z) x)
    have h := congrArg conj (generalFrequencyWronskian_identity base (-q) p σ (conj z) x)
    simp only [generalFrequencyWronskian,map_sub,map_mul,map_ofNat,Complex.conj_I,Complex.ofReal_neg,
      map_neg,Complex.conj_ofReal,neg_mul,mul_neg,neg_neg] at h
    simp only [signedWronskian,signedRightJost,signedLeftJost,signedDet,dif_neg hp,hR.deriv,hL.deriv]
    rw [(generalFrequencyRightJost_deriv base (-q) p σ (conj z) x).deriv,
      (generalFrequencyLeftJost_deriv base (-q) p σ (conj z) x).deriv] at h
    exact h

theorem signedWronskian_constant (σ : ℝ) (z : ℂ) (x y : ℝ) :
    signedWronskian base q hq σ z x = signedWronskian base q hq σ z y := by
  rw [signedWronskian_identity,signedWronskian_identity]

theorem signedDet_real_nonzero (σ d : ℝ) : signedDet base q hq σ (d:ℂ) ≠ 0 := by
  unfold signedDet
  split
  · exact generalFrequencyDet_nonzero base _ _ σ d
  · simp only [Complex.conj_ofReal,map_ne_zero]
    exact generalFrequencyDet_nonzero base _ _ σ d

def signedTransmission (σ d : ℝ) : ℂ := (signedDet base q hq σ (d:ℂ))⁻¹

theorem signedTransmission_wronskian (σ d x : ℝ) :
    signedTransmission base q hq σ d =
      (2*Complex.I*(q:ℂ))/signedWronskian base q hq σ (d:ℂ) x := by
  rw [signedTransmission,signedWronskian_identity]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  field_simp [signedDet_real_nonzero base q hq σ d,Complex.I_ne_zero]

theorem signedWronskian_real_nonzero (σ d x : ℝ) :
    signedWronskian base q hq σ (d:ℂ) x ≠ 0 := by
  rw [signedWronskian_identity]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn)
    (signedDet_real_nonzero base q hq σ d)

end M15.Jost522.Fredholm.Parametric.General
