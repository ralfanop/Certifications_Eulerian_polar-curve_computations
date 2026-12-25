import M15_Jost540_DetMinorBridge
import M15_Jost540_CycleLog

/-! Identify the prior trace-log determinant on its actual convergence
neighborhood with the unique entire scalar-ray Fredholm determinant,
and then the physical Jost data and flux of the concrete Eulerian pencil. -/
noncomputable section
set_option maxHeartbeats 1200000
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace M15.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

theorem scaled_absoluteDet_analyticAt (A : Op) (hA : Nuclear A) (w : ℂ)
    (hw : ‖w • A‖ < 1) : AnalyticAt ℂ (fun t : ℂ => absoluteDet e (t • A)) w := by
  have h1 : ‖A*(w • (1:Op))‖ < 1 := by simpa only [mul_smul_comm,mul_one] using hw
  have ha := (absoluteDet_jacobi e A (w • 1) 1 hA h1).1
  have hshift : AnalyticAt ℂ (fun t : ℂ => t-w) w := analyticAt_id.sub analyticAt_const
  have h := ha.comp_of_eq hshift (sub_self w)
  convert h using 1
  funext t
  simp only [Function.comp_apply,affineA,affineM,mul_add,mul_smul_comm,mul_one,← add_smul]
  rw [add_sub_cancel]

end M15.Fredholm
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
local notation "H" => Ltwo potential.measure
local notation "Op" => H →L[ℂ] H

theorem concrete_det_eq_minor_of_conjugate_small {ι : Type*}
    (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ)
    (hsmall : ‖rootOp*(potential.G*couplingOp σ z)*inverseRootOp‖ < 1) :
    concreteDet e σ z = concreteMinorDet σ z := by
  let A := -(potential.G*couplingOp σ z)
  let B := rootOp*A*inverseRootOp
  have hA : Nuclear A := by
    change Nuclear (-(potential.G*couplingOp σ z))
    rw [← neg_mul]
    exact (potential.G_astra_nuclear.left (-1)).right _
  have hB : Nuclear B := (hA.left _).right _
  have hBsmall : ‖B‖ < 1 := by
    simpa only [B,A,mul_neg,neg_mul,norm_neg] using hsmall
  let r := 2/(1+‖B‖)
  have hdpos : 0 < 1+‖B‖ := by positivity
  have hr : 1 < r := (lt_div_iff₀ hdpos).2 (by linarith)
  have hs (t : ℂ) : absoluteDet e (t • B) = absoluteDet e (t • A) := by
    have hn : Nuclear (t • A) := by
      rw [show t • A = (t • (1:Op))*A by rw [smul_mul_assoc,one_mul]]
      exact hA.left _
    have hh := absoluteDet_similarity e hn rootOp inverseRootOp root_inverse_right root_inverse_left
    simpa only [mul_smul_comm,smul_mul_assoc,B] using hh
  have he : (fun t : ℂ => absoluteDet e (t • B)) =ᶠ[𝓝 0] scaledMinorDet σ z := by
    filter_upwards [concrete_det_germ_eq_scaled_minor e σ z] with t ht
    rw [hs]
    change absoluteDet e (t • (-(potential.G*couplingOp σ z))) = _
    simpa only [smul_neg] using ht
  have ha : AnalyticOnNhd ℂ (fun t : ℂ => absoluteDet e (t • B)) (Metric.ball 0 r) := by
    intro w hw
    apply scaled_absoluteDet_analyticAt e B hB w
    apply (norm_smul_le w B).trans_lt
    have hn : ‖w‖ < r := by simpa [Metric.mem_ball,dist_zero_right] using hw
    have hbound : r*‖B‖ < 1 := by
      dsimp [r]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hdpos).2 (by linarith)
    exact (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)).trans_lt hbound
  have hb : AnalyticOnNhd ℂ (scaledMinorDet σ z) (Metric.ball 0 r) :=
    (scaledMinorDet_entire σ z).differentiableOn.analyticOnNhd Metric.isOpen_ball
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball (0:ℂ) r).isPreconnected
    (Metric.mem_ball_self (zero_lt_one.trans hr)) he
  have h := heq (show (1:ℂ) ∈ Metric.ball 0 r by simpa [Metric.mem_ball,dist_zero_right] using hr)
  change absoluteDet e ((1:ℂ) • B) = scaledMinorDet σ z 1 at h
  rw [hs,one_smul,scaledMinorDet_one] at h
  unfold concreteDet absolutePencilDet
  rw [concrete_pencil_eq]
  exact h

theorem concrete_det_minor_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) :
    concreteDet e σ =ᶠ[𝓝 0] concreteMinorDet σ := by
  have he (z : ℂ) : rootOp*(potential.G*couplingOp σ z)*inverseRootOp =
      rootOp*potential.G*potential.V*inverseRootOp -
        (z*(σ:ℂ)) • (rootOp*potential.G*potential.Wop*inverseRootOp) := by
    rw [couplingOp_eq,mul_sub,mul_smul_comm,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc]
    simp only [mul_assoc]
  have hc : Continuous (fun z : ℂ => ‖rootOp*(potential.G*couplingOp σ z)*inverseRootOp‖) := by
    simp_rw [he]
    fun_prop
  have h0 : ‖rootOp*(potential.G*couplingOp σ 0)*inverseRootOp‖ < 1 := by
    rw [he]
    simpa only [zero_mul,zero_smul,sub_zero] using concrete_conjugate_small
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with z hz
  exact concrete_det_eq_minor_of_conjugate_small e σ z hz

theorem concrete_det_minor_jost_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) :
    concreteDet e σ =ᶠ[𝓝 0] fun z => rightJost σ z 0*deriv (rightJost σ z) 0/Complex.I := by
  filter_upwards [concrete_det_minor_germ e σ] with z hz
  exact hz.trans (concrete_minor_eq_jost_data σ z)

theorem concrete_entire_determinant_unique {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ)
    (D : ℂ → ℂ) (hD : Differentiable ℂ D) (he : D =ᶠ[𝓝 0] concreteDet e σ) :
    D = concreteMinorDet σ :=
  (hD.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((concrete_minor_det_entire σ).differentiableOn.analyticOnNhd isOpen_univ)
    (he.trans (concrete_det_minor_germ e σ))

theorem concrete_entire_determinant_wronskian (σ : ℝ) (z : ℂ) (x : ℝ) :
    2*Complex.I*concreteMinorDet σ z = physicalWronskian σ z x := by
  rw [concrete_integral_minor_jost_pais,physicalWronskian_eq_amplitude]

theorem concrete_entire_determinant_transmission (σ d : ℝ) :
    transmissionAmplitude σ d = (concreteMinorDet σ (d:ℂ))⁻¹ := by
  rw [concrete_integral_minor_jost_pais]
  rfl

theorem transmitted_incoming_limit (σ d : ℝ) :
    Tendsto (fun x => transmissionAmplitude σ d * localIncoming σ (d:ℂ) (-x))
      atTop (𝓝 1) := by
  simpa only [transmission_normalizes_incoming] using
    (localIncoming_left σ (d:ℂ)).const_mul (transmissionAmplitude σ d)

theorem transmitted_outgoing_limit (σ d : ℝ) :
    Tendsto (fun x => transmissionAmplitude σ d * localIncoming σ (d:ℂ) x)
      atTop (𝓝 (transmissionAmplitude σ d)) := by
  simpa only [mul_one] using (localIncoming_right σ (d:ℂ)).const_mul (transmissionAmplitude σ d)

theorem transmitted_no_right_incoming (σ d : ℝ) :
    Tendsto (fun x => transmissionAmplitude σ d * localReflected σ (d:ℂ) x)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using (localReflected_right σ (d:ℂ)).const_mul (transmissionAmplitude σ d)

theorem concrete_det_reciprocal_flux (σ d : ℝ) :
    Complex.normSq (concreteMinorDet σ (d:ℂ)) = (transmissionFlux σ d)⁻¹ := by
  rw [transmission_minor_flux,inv_inv]

theorem real_minor_nonzero (σ d : ℝ) : concreteMinorDet σ (d:ℂ) ≠ 0 := by
  rw [concrete_integral_minor_jost_pais]
  exact real_incoming_nonzero σ d


end M15.Jost522.Fredholm.Eulerian
