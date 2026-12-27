import M15_V607L_FinitePartPrimitive
import M15_V607L_ConcreteFrame

/-! Backward Volterra approximants of the concrete zero-frequency frame.
Each successive tail integral improves the radial decay by one power.
Only the fixed asymptotic data, and the actual Eulerian potential, enter
the approximation. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.CentralODE

def zeroTailApprox (V : ℝ→ℂ) (P : State) : ℕ→ℝ→State
  | 0 => fun _ => P
  | N+1 => fun t => P-tailPrimitive (fun s => frameRhs 0 (V s) s (zeroTailApprox V P N s)) t

theorem zeroTailApprox_cont (V : ℝ→ℂ) (hV : Continuous V) (P : State) (N : ℕ) :
    Continuous (zeroTailApprox V P N) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    exact continuous_const.sub (tailPrimitive_continuous _ (frameRhs_continuous 0 hV ih))

theorem backward_tail_error {V : ℝ→ℂ} (hV : Continuous V)
    {z : ℝ→State} (hz : ∀ t, HasDerivAt z (frameRhs 0 (V t) t (z t)) t)
    {P : State} (hP : Tendsto z atTop (𝓝 P))
    {M A : ℝ} (hM : 0≤M) (hMb : ∀ t≥1, ‖V t‖≤M/(1+t)^4)
    (hA : 0≤A) (hzb : ∀ t≥1, ‖z t‖≤A) :
    ∀ N : ℕ, ∀ t≥1,
      ‖z t-zeroTailApprox V P N t‖≤2*A*(M*frameConstant^2)^N/t^N := by
  let K := M*frameConstant^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hc := frameRhs_continuous 0 hV hzc
  have hPnorm : ‖P‖≤A := le_of_tendsto hP.norm ((eventually_ge_atTop (1:ℝ)).mono hzb)
  have hkernel (t : ℝ) (ht : 1≤t) (v : State) :
      ‖frameRhs 0 (V t) t v‖≤K/t^2*‖v‖ := by
    have ht0 : 0<t := zero_lt_one.trans_le ht
    refine (frameRhs_bound (w:=0) (by linarith) (by simp) hM (hMb t ht) v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply div_le_div_of_nonneg_left hK (by positivity)
    nlinarith
  have hb0 : ∀ t≥1, ‖frameRhs 0 (V t) t (z t)‖≤(K*A)/t^(1+1:ℕ) := by
    intro t ht
    refine (hkernel t ht (z t)).trans ((mul_le_mul_of_nonneg_left (hzb t ht) (by positivity)).trans_eq ?_)
    norm_num
    ring
  have hi := tail_integrable_of_power hc.continuousOn (by positivity) (show 0<(1:ℕ) by decide) hb0
  have hsol (t : ℝ) (ht : 1≤t) : z t=P-∫ s in Ioi t,frameRhs 0 (V s) s (z s) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hz s) (hi.mono_set (Ioi_subset_Ioi ht)) hP]
    abel
  intro N
  induction N with
  | zero =>
    intro t ht
    simp only [zeroTailApprox,pow_zero,mul_one,div_one]
    linarith [norm_sub_le (z t) P,hzb t ht]
  | succ N ih =>
    let p := zeroTailApprox V P N
    let C := 2*A*K^N
    have hC : 0≤C := by dsimp [C]; positivity
    have hp := zeroTailApprox_cont V hV P N
    have hpc := frameRhs_continuous 0 hV hp
    have hdc := frameRhs_continuous 0 hV (hzc.sub hp)
    have hdec (t : ℝ) (ht : 1≤t) :
        ‖frameRhs 0 (V t) t (z t-p t)‖≤K*C/t^(N+1+1) := by
      have ht0 : 0<t := zero_lt_one.trans_le ht
      refine (hkernel t ht _).trans ((mul_le_mul_of_nonneg_left (ih t ht) (by positivity)).trans_eq ?_)
      change K/t^2*(C/t^N)=K*C/t^(N+1+1)
      rw [show N+1+1=N+2 by omega,pow_add]
      rw [div_mul_div_comm, mul_comm (t^2) (t^N)]
    have hdi := tail_integrable_of_power hdc.continuousOn (show 0≤K*C by positivity) (Nat.succ_pos N) hdec
    have hpe : (fun s => frameRhs 0 (V s) s (p s))=
        fun s => frameRhs 0 (V s) s (z s)-frameRhs 0 (V s) s (z s-p s) := by
      funext s
      rw [frameRhs_sub]
      abel
    have hpi : IntegrableOn (fun s => frameRhs 0 (V s) s (p s)) (Ioi 1) := by rw [hpe]; exact hi.sub hdi
    intro t ht
    have ht0 := zero_lt_one.trans_le ht
    rw [zeroTailApprox,hsol t ht]
    change ‖(P-∫ s in Ioi t,frameRhs 0 (V s) s (z s))-(P-tailPrimitive (fun s => frameRhs 0 (V s) s (p s)) t)‖≤_
    rw [tailPrimitive_eq (frameRhs_continuous 0 hV hp) hpi ht]
    have he : (P-∫ s in Ioi t,frameRhs 0 (V s) s (z s))-
      (P-∫ s in Ioi t,frameRhs 0 (V s) s (p s))=
      -(∫ s in Ioi t,frameRhs 0 (V s) s (z s-p s)) := by
      simp_rw [frameRhs_sub]
      rw [integral_sub (hi.mono_set (Ioi_subset_Ioi ht)) (hpi.mono_set (Ioi_subset_Ioi ht))]
      abel
    change ‖(P-∫ s in Ioi t,frameRhs 0 (V s) s (z s))-
      (P-∫ s in Ioi t,frameRhs 0 (V s) s (p s))‖≤_
    rw [he,norm_neg]
    refine (tail_integral_power_bound hdc.continuousOn (show 0≤K*C by positivity) (Nat.succ_pos N) hdec ht).trans ?_
    have hN : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_pos N
    calc
      _ ≤ K*C/t^(N+1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact le_mul_of_one_le_left (by positivity) hN
      _ = _ := by dsimp [C,K]; rw [pow_succ]; ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def zeroFrameApprox (v : State) (N : ℕ) (t : ℝ) : State :=
  zeroTailApprox (g.spatialPotential c) (g.asymptoticData c v) N t

theorem zeroFrameApprox_cont (v : State) (N : ℕ) : Continuous (g.zeroFrameApprox c v N) :=
  zeroTailApprox_cont _ (g.spatialPotential_continuous c) _ _

theorem zeroFrameApprox_all_orders :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (N : ℕ) (t : ℝ), 1≤t →
      ‖g.innerFrame c v 0 t-g.zeroFrameApprox c v N t‖≤
      2*(Real.exp K*‖v‖)*K^N/t^N := by
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  let K := M*frameConstant^2
  refine ⟨K,by dsimp [K]; positivity,fun v N t ht => ?_⟩
  let V := g.spatialPotential c
  have hV' (s : ℝ) (hs : 0≤s) : ‖V s‖≤M/(1+s)^4 := by
    simpa [V,spatialPotential,abs_of_nonneg hs] using hV s
  have hzb (s : ℝ) (hs : 1≤s) : ‖g.innerFrame c v 0 s‖≤Real.exp K*‖v‖ := by
    have hs0 : 0≤s := by linarith
    have hh := (regular_transport (w:=0) hs0 (by simp) hM hV'
      (fun t => g.basis_deriv c v (-(0:ℂ)^2) t)
      (fun t => by simpa [V,spatialPotential,energyCoeff] using g.basisMom_deriv c v 0 t)).1 s ⟨hs0,le_rfl⟩
    change ‖g.innerFrame c v 0 s‖≤Real.exp K*‖(g.basis c v (-(0:ℂ)^2) 0,g.basisMom c v (-(0:ℂ)^2) 0)‖ at hh
    simpa only [g.basis_zero,g.basisMom_zero,Prod.eta] using hh
  exact backward_tail_error (g.spatialPotential_continuous c) (fun s => g.innerFrame_rhs c v 0 s)
    (g.asymptoticData_limit c v) hM (fun s hs => hV' s (by linarith)) (by positivity) hzb N t ht

end M15.Normalized.ComplexGeometry.LogGeometry
