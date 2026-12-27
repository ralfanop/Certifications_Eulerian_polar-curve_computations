import M15_V607K_CauchyCoefficients
import M15_V607G_GlobalMatching

/-! The actual fixed-Cauchy-data parity solutions in the regularized
free frame have entire frequency dependence for each fixed position.
Their Taylor coefficients are determined without a frequency-dependent
matching radius. The remainder is uniform throughout an inner overlap. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open Set Filter Topology Complex
namespace M15.Threshold

theorem regularC_entire (t : ℝ) : Differentiable ℂ (fun w => regularC w t) := by
  unfold regularC
  fun_prop

theorem regularS_entire (t : ℝ) : Differentiable ℂ (fun w => regularS w t) := by
  let F := fun w : ℂ => Complex.sinh (w*(t:ℂ))
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hs : (fun w => regularS w t)=dslope F 0 := by
    funext w
    by_cases hw : w=0
    · subst w
      rw [dslope_same,regularS,if_pos rfl]
      have h := (Complex.hasDerivAt_sinh (0*(t:ℂ))).comp 0
        ((hasDerivAt_id (0:ℂ)).mul_const (t:ℂ))
      simpa [F,zero_mul,Complex.cosh_zero,mul_one,one_mul] using h.deriv.symm
    · rw [regularS,if_neg hw,dslope_of_ne F hw,slope_def_field,sub_zero]
      simp [F,div_eq_mul_inv,mul_comm]
  rw [hs]
  have h := (Complex.differentiableOn_dslope (show (univ:Set ℂ)∈𝓝 (0:ℂ) from univ_mem)).2 hF.differentiableOn
  simpa only [differentiableOn_univ] using h

theorem regularC_neg (w : ℂ) (t : ℝ) : regularC (-w) t=regularC w t := by
  simp [regularC,neg_mul,Complex.cosh_neg]

theorem regularS_neg (w : ℂ) (t : ℝ) : regularS (-w) t=regularS w t := by
  by_cases hw : w=0
  · simp [hw]
  · simp [regularS,hw,neg_mul,Complex.sinh_neg]

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.SpatialContinuation M15.CentralODE M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def innerFrame (v : State) (w : ℂ) (t : ℝ) : State :=
  regularFrame w t (g.basis c v (-w^2) t) (g.basisMom c v (-w^2) t)

theorem innerFrame_entire (v : State) (t : ℝ) :
    Differentiable ℂ (fun w => g.innerFrame c v w t) := by
  have hE : Differentiable ℂ (fun w : ℂ => -w^2) := by fun_prop
  have hf := (differentiableOn_univ.mp (g.basis_analytic c v t).differentiableOn).comp hE
  have hp := (differentiableOn_univ.mp (g.basisMom_analytic c v t).differentiableOn).comp hE
  unfold innerFrame regularFrame
  exact ((regularC_entire t).mul hf |>.sub ((regularS_entire t).mul hp)).prodMk
    (((hE.mul (regularS_entire t)).mul hf).add ((regularC_entire t).mul hp))

theorem innerFrame_even (v : State) (w : ℂ) (t : ℝ) :
    g.innerFrame c v (-w) t=g.innerFrame c v w t := by
  simp [innerFrame,regularFrame,regularC_neg,regularS_neg]

theorem innerFrame_zero_position (v : State) (w : ℂ) : g.innerFrame c v w 0=v := by
  unfold innerFrame
  rw [regularFrame_zero_position]
  exact g.basisState_zero c v (-w^2)

theorem innerFrame_uniform :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (w : ℂ) (d : ℝ), 0≤d → ‖w‖*d≤1 →
      (∀ t∈Icc 0 d, ‖g.innerFrame c v w t‖≤Real.exp K*‖v‖) ∧
      (∀ a b : ℝ, 0≤a → a≤b → b≤d →
       ‖g.innerFrame c v w b-g.innerFrame c v w a‖≤
          K*(Real.exp K*‖v‖)*(1/(1+a)-1/(1+b))) := by
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  refine ⟨M*frameConstant^2,by positivity,fun v w d hd hwd => ?_⟩
  let e := -w^2
  let f := g.basis c v e
  let p := g.basisMom c v e
  let V := Parametric.physicalPotential g.generator.scatteringProfile 1 c
  have h := regular_transport hd hwd hM
    (fun t ht => by simpa [V,abs_of_nonneg ht] using hV t)
    (fun t => g.basis_deriv c v e t)
    (fun t => by simpa [e,V,energyCoeff,sub_neg_eq_add] using g.basisMom_deriv c v e t)
  have hv : (f 0,p 0)=v := g.basisState_zero c v e
  dsimp only at h
  change (∀ t∈Icc 0 d, ‖regularFrame w t (f t) (p t)‖≤Real.exp (M*frameConstant^2)*‖(f 0,p 0)‖) ∧ _ at h
  rw [hv] at h
  exact h

def innerCoefficient (v : State) (t : ℝ) (m : ℕ) : State :=
  fixedTaylor (fun w => g.innerFrame c v w t) m

theorem innerCoefficient_series (v : State) (t : ℝ) (w : ℂ) :
    HasSum (fun m => w^m • g.innerCoefficient c v t m) (g.innerFrame c v w t) :=
  fixedTaylor_hasSum (g.innerFrame_entire c v t) w

theorem innerCoefficient_zero (v : State) (t : ℝ) :
    g.innerCoefficient c v t 0=g.innerFrame c v 0 t :=
  fixedTaylor_zero (g.innerFrame_entire c v t)

theorem innerCoefficient_all_order_bounds :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (t : ℝ), 0≤t →
      (∀ m : ℕ, ‖g.innerCoefficient c v t m‖≤Real.exp K*‖v‖*(1+t)^m) ∧
      ∀ (w : ℂ), ‖w‖*(1+t)≤1/2 → ∀ N : ℕ,
        ‖g.innerFrame c v w t-∑ m ∈ Finset.range N,w^m • g.innerCoefficient c v t m‖≤
          2*(Real.exp K*‖v‖)*(‖w‖*(1+t))^N := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  refine ⟨K,hK,fun v t ht => ?_⟩
  let ρ := 1/(1+t)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρi : ρ⁻¹=1+t := by simp [ρ]
  have hb (w : ℂ) (hw : ‖w‖=ρ) : ‖g.innerFrame c v w t‖≤Real.exp K*‖v‖ := by
    apply (h v w t ht ?_).1 t ⟨ht,le_rfl⟩
    rw [hw]
    dsimp [ρ]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨fun m => ?_,fun w hw N => ?_⟩
  · have hh := fixedTaylor_bound (g.innerFrame_entire c v t) hρ hb m
    rwa [hρi] at hh
  · have hh : ‖w‖/ρ≤1/2 := by rw [div_eq_mul_inv,hρi]; exact hw
    have H := fixedTaylor_remainder (g.innerFrame_entire c v t) hρ (by positivity) hb hh N
    simpa only [div_eq_mul_inv,hρi,innerCoefficient] using H

end M15.Normalized.ComplexGeometry.LogGeometry
