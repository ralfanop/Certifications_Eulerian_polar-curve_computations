import M15_V607U_CriticalLogIntegration
import M15_V607U_TransverseKernelClosed

/-! The actual quadratic coefficient, after both spatial and logarithmic
finite parts, with separate radial and inverse-log error terms. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem transverseFactor_two (v : State) :
    g.transverseFactor c v 2=(g.asymptoticData c v).2*(2/3:ℂ) := by
  unfold transverseFactor
  rw [show (2:ℕ)=2*1 by norm_num,transverseSpatialCoefficient_even]
  norm_num

theorem transverseCritical_mixed_remainder (v : State) :
    ∃ Q : ℕ→ℂ[X], (∀ j,(Q j).natDegree≤j) ∧
      HasLogLayers (fun ell => g.centralLogPotential c ell 1) Q ∧
      ∃ l₀ : ℂ, ∃ C : ℝ, 0≤C ∧
      Tendsto (g.transverseResidual c v 2) atTop (𝓝 l₀) ∧
      ∀ N : ℕ, 2≤N → ∃ l : ℂ, ∃ A : ℝ, 0≤A ∧
        ∀ ell≥max 1 (Real.log 4),
          ‖(g.innerCoefficient c v (Real.exp ell) 2).2-
            (g.transverseFactor c v 2*criticalLogPrimitive Q N ell+l)‖≤
            A/ell^(N-1)+C/Real.exp ell := by
  obtain ⟨l₀,C,hC,hl₀,hsp⟩ := g.transverseCriticalFinitePart c v
  obtain ⟨Q,hQ,hjet,hlog⟩ := g.criticalMoment_integrated_layers c
  refine ⟨Q,hQ,hjet,l₀,C,hC,hl₀,fun N hN => ?_⟩
  obtain ⟨l,A,hA,_,_,hr⟩ := hlog N hN
  let a := g.transverseFactor c v 2
  let B := ‖a‖*(A/((N-1:ℕ):ℝ))
  refine ⟨a*l+l₀,B,by dsimp [B]; positivity,fun ell he => ?_⟩
  have he1 := (le_max_left 1 (Real.log 4)).trans he
  have he4 := (le_max_right 1 (Real.log 4)).trans he
  have ht : 4≤Real.exp ell := by
    have H := Real.exp_le_exp.mpr he4
    rwa [Real.exp_log (by norm_num : (0:ℝ)<4)] at H
  let M := g.spatialMoment c 1 (Real.exp ell)
  let P := criticalLogPrimitive Q N ell
  let U := (g.innerCoefficient c v (Real.exp ell) 2).2
  have H := hsp _ ht
  change ‖U-(M*a+l₀)‖≤C/Real.exp ell at H
  change ‖U-(a*P+(a*l+l₀))‖≤_
  rw [show U-(a*P+(a*l+l₀))=(U-(M*a+l₀))+a*(M-(P+l)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add H (mul_le_mul_of_nonneg_left (hr ell he1) (norm_nonneg a))).trans_eq
    (by dsimp [B]; ring)

end M15.Normalized.ComplexGeometry.LogGeometry
