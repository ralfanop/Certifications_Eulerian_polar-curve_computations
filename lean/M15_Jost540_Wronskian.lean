import M15_Jost540_TailODE
import M15_Jost540_EntireMinor

/-! Identification of the two actual differentiated Jost solutions and
their constant Wronskian with the convergent incoming amplitude. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Filter Set Topology
namespace M15.Jost522.Fredholm

theorem rightTail_top (g : ℝ → ℂ) (hg : Integrable g) :
    Tendsto (rightTail g) atTop (𝓝 0) := by
  have he : (⋂ x : ℝ, Ioi x) = ∅ := by
    ext y
    simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false]
    exact fun h => lt_irrefl y (h y)
  have ht := tendsto_setIntegral_of_antitone (f := g) (μ := volume)
    (s := fun x : ℝ => Ioi x) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi h) ⟨0,hg.integrableOn⟩
  simpa [rightTail,he] using ht

theorem rightTail_neg_top (g : ℝ → ℂ) (hg : Integrable g) :
    Tendsto (fun x => rightTail g (-x)) atTop (𝓝 (∫ y, g y)) := by
  have he : (⋃ x : ℝ, Ioi (-x)) = univ := by
    ext y
    simp only [mem_iUnion,mem_Ioi,mem_univ,iff_true]
    exact ⟨1-y,by linarith⟩
  have ht := tendsto_setIntegral_of_monotone (f := g) (μ := volume)
    (s := fun x : ℝ => Ioi (-x)) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi (neg_le_neg h)) hg.integrableOn
  simpa [rightTail,he] using ht

theorem rightModulated_top (g : ℝ → ℂ) (hg : Integrable g) :
    Tendsto (rightModulated g) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : (fun x => ‖rightModulated g x‖) =
      fun x => ‖rightTail (fun y => expPhase (2*Complex.I) y*g y) x‖ := by
    funext x
    rw [rightModulated,norm_mul]
    have h := expPhase_imag_norm (-2) x
    rw [Complex.ofReal_neg,Complex.ofReal_ofNat] at h
    rw [h,one_mul]
  rw [he]
  exact tendsto_zero_iff_norm_tendsto_zero.mp (rightTail_top _ (modulated_integrable g hg))

theorem expPhase_opposite (c : ℂ) (x : ℝ) :
    expPhase c (-x) * expPhase c x = 1 := by
  unfold expPhase
  rw [← Complex.exp_add]
  push_cast
  rw [show c*(-(x:ℂ))+c*(x:ℂ)=0 by ring,Complex.exp_zero]

namespace Eulerian

theorem physicalPotential_even (σ : ℝ) (z : ℂ) (x : ℝ) :
    physicalPotential σ z (-x) = physicalPotential σ z x := by
  have hv : v (-x) = v x := by simp [radialV,r_even,q_even]
  have hk : kappa (-x) = kappa x := by simp [radialKappa,r_even,p_odd]
  have hw : W (-x) = W x := by simp only [radialW,hv,hk]
  rw [physicalPotential,physicalPotential,hv,hw]

def leftJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ := rightJost σ z (-x)

theorem leftJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (leftJost σ z) (-deriv (rightJost σ z) (-x)) x := by
  have h := rightJost_deriv σ z (-x)
  rw [← h.deriv] at h
  convert h.scomp x (hasDerivAt_neg x) using 1
  simp

theorem leftJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (leftJost σ z))
      ((physicalPotential σ z x-1)*leftJost σ z x) x := by
  rw [show deriv (leftJost σ z) = fun y => -deriv (rightJost σ z) (-y) from
    funext fun y => (leftJost_deriv σ z y).deriv]
  convert ((rightJost_ode σ z (-x)).scomp x (hasDerivAt_neg x)).neg using 1
  rw [physicalPotential_even]
  simp [leftJost]

def physicalWronskian (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  leftJost σ z x * deriv (rightJost σ z) x -
    deriv (leftJost σ z) x * rightJost σ z x

theorem physicalWronskian_deriv_zero (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (physicalWronskian σ z) 0 x := by
  have hr := rightJost_deriv σ z x
  rw [← hr.deriv] at hr
  have hl := leftJost_deriv σ z x
  rw [← hl.deriv] at hl
  convert (hl.mul (rightJost_ode σ z x)).sub ((leftJost_ode σ z x).mul hr) using 1
  ring

theorem physicalWronskian_constant (σ : ℝ) (z : ℂ) :
    physicalWronskian σ z = fun _ => physicalWronskian σ z 0 := by
  refine eq_of_fderiv_eq (g := fun _ => physicalWronskian σ z 0)
    (fun x => (physicalWronskian_deriv_zero σ z x).differentiableAt)
    (differentiable_const _) ?_ (0:ℝ) rfl
  intro x
  rw [(physicalWronskian_deriv_zero σ z x).hasFDerivAt.fderiv, fderiv_const]
  ext
  simp

theorem rightJost_modulated_deriv_top (σ : ℝ) (z : ℂ) :
    Tendsto (deriv (concreteVolterraSolution σ z)) atTop (𝓝 0) := by
  have he : deriv (concreteVolterraSolution σ z) =
      fun y => -rightModulated (solutionSource σ z) y :=
    funext fun y => (concrete_solution_deriv σ z y).deriv
  rw [he]
  simpa using (rightModulated_top _ (solutionSource_integrable σ z)).neg

theorem solution_incoming_combination (σ : ℝ) (z : ℂ) (x : ℝ) :
    2*Complex.I*concreteVolterraSolution σ z x + deriv (concreteVolterraSolution σ z) x =
      2*Complex.I - rightTail (solutionSource σ z) x := by
  rw [concrete_solution_tails σ z x,(concrete_solution_deriv σ z x).deriv]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem concreteAmplitude_source (σ : ℝ) (z : ℂ) :
    concreteAmplitude σ z = 1 + (Complex.I/2)*(∫ y, solutionSource σ z y) := by
  rw [concrete_incoming_amplitude,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  unfold solutionSource physicalPotential
  ring

theorem physicalWronskian_incoming (σ : ℝ) (z : ℂ) (x : ℝ) :
    physicalWronskian σ z x =
      concreteVolterraSolution σ z x *
        (2*Complex.I - rightTail (solutionSource σ z) (-x)) +
      concreteVolterraSolution σ z (-x)*deriv (concreteVolterraSolution σ z) x := by
  unfold physicalWronskian
  rw [(leftJost_deriv σ z x).deriv,(rightJost_deriv σ z x).deriv,
    (rightJost_deriv σ z (-x)).deriv]
  unfold leftJost rightJost
  rw [← solution_incoming_combination σ z (-x)]
  calc
    _ = (expPhase Complex.I (-x)*expPhase Complex.I x)*
      (concreteVolterraSolution σ z x*(2*Complex.I*concreteVolterraSolution σ z (-x)+
       deriv (concreteVolterraSolution σ z) (-x)) +
       concreteVolterraSolution σ z (-x)*deriv (concreteVolterraSolution σ z) x) := by ring
    _ = _ := by rw [expPhase_opposite,one_mul]

theorem physicalWronskian_limit (σ : ℝ) (z : ℂ) :
    Tendsto (physicalWronskian σ z) atTop (𝓝 (2*Complex.I*concreteAmplitude σ z)) := by
  have h1 := (concrete_solution_normalized σ z).mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℂ)*Complex.I) atTop (𝓝 (2*Complex.I))).sub
      (rightTail_neg_top _ (solutionSource_integrable σ z)))
  have h2 : Tendsto (fun x => concreteVolterraSolution σ z (-x) *
      deriv (concreteVolterraSolution σ z) x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := ∑' n : ℕ, ((1+‖(σ:ℂ)*z‖)*potential.measure.real univ)^n/(n.factorial:ℝ)
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp (rightJost_modulated_deriv_top σ z)).const_mul B
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun x => B*‖deriv (concreteVolterraSolution σ z) x‖) ?_ ?_
    · intro x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (concrete_solution_bounded σ z (-x)) (norm_nonneg _)
    · simpa only [mul_zero] using ht
  have ht := h1.add h2
  simp only [one_mul,add_zero] at ht
  rw [concreteAmplitude_source]
  have he : 2*Complex.I*(1+(Complex.I/2)*(∫ y, solutionSource σ z y)) =
      2*Complex.I - ∫ y, solutionSource σ z y := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he]
  exact ht.congr fun x => (physicalWronskian_incoming σ z x).symm

theorem physicalWronskian_eq_amplitude (σ : ℝ) (z : ℂ) (x : ℝ) :
    physicalWronskian σ z x = 2*Complex.I*concreteAmplitude σ z := by
  have h := physicalWronskian_limit σ z
  rw [physicalWronskian_constant] at h ⊢
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem concrete_minor_eq_jost_data (σ : ℝ) (z : ℂ) :
    concreteMinorDet σ z = rightJost σ z 0 * deriv (rightJost σ z) 0 / Complex.I := by
  rw [concrete_integral_minor_jost_pais]
  have h := physicalWronskian_eq_amplitude σ z 0
  unfold physicalWronskian at h
  rw [(leftJost_deriv σ z 0).deriv] at h
  simp only [leftJost,neg_zero] at h
  apply (eq_div_iff Complex.I_ne_zero).mpr
  linear_combination -h/2

end Eulerian
end M15.Jost522.Fredholm
