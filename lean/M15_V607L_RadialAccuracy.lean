import M15_V607L_FinitePartBridge

/-! Select the three independent truncation depths to achieve any
prescribed radial error at the actual moving endpoint. -/
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem finitePart_endpoint_radial_accuracy (v : State) (s : ℕ) :
    ∃ (F : ℕ→ℝ→State) (C T : ℝ), 0≤C ∧ 16≤T ∧
      (∀ m, SpatialModel (g.zeroKernelApprox c) v m (F m) ∧ Continuous (F m)) ∧
      ∀ d≥T, ‖g.innerFrame c v ((1/d:ℝ):ℂ) d-
        g.finitePartEndpoint c F d (s+2) (2*s)‖≤C/d^s := by
  obtain ⟨F,C,G,K,T,H,hC,hG,hK,hT,hH,hmodel,h⟩ :=
    g.finitePart_bridge_all_orders c v (2*s+2) (by omega)
  let D := 64*G*C*‖v‖*2^(2*(s+2))+8*G*H (s+2)+2*Real.exp K*‖v‖*K^(2*s)
  have hHN := hH (s+2)
  refine ⟨F,D,T,by dsimp [D]; positivity,hT,hmodel,fun d hd => ?_⟩
  let a := Real.sqrt d
  have hd0 : 0<d := by linarith [hT.trans hd]
  have ha0 : 0<a := Real.sqrt_pos.2 hd0
  have hasq : a^2=d := Real.sq_sqrt hd0.le
  have ha1 : 1≤a := by
    dsimp [a]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [hT.trans hd])
  have ha2 : (1+a)^2≤4*a^2 := by nlinarith
  have Q := h d hd (s+2) (2*s)
  dsimp only at Q
  refine Q.trans ?_
  change 2*G*(1+a)^2*(2*(C*‖v‖*(1+a)^2)*(2/a)^(2*(s+2))+
    H (s+2)/a^(2*s+2))+2*(Real.exp K*‖v‖)*(K/a)^(2*s)≤_
  calc
    _ ≤ 2*G*(4*a^2)*(2*(C*‖v‖*(4*a^2))*(2/a)^(2*(s+2))+
      H (s+2)/a^(2*s+2))+2*(Real.exp K*‖v‖)*(K/a)^(2*s) := by gcongr
    _ = D/d^s := by
      dsimp [D]
      rw [div_pow,div_pow,show 2*(s+2)=2*s+4 by omega,pow_add,pow_add a]
      rw [← hasq,pow_mul]
      field_simp [ha0.ne']
      <;> ring

end M15.Normalized.ComplexGeometry.LogGeometry
