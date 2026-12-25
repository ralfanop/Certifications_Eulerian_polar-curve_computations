import M15_Jost540_StaticGlobal
import M15_Jost540_RankJacobi

/-! Jacobi's formula and the local trace expansion of the actual static
minor determinant at every regular complex coupling. -/
noncomputable section
set_option maxHeartbeats 2500000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
local notation "H" => Ltwo staticMassMeasure
local notation "Op" => H →L[ℂ] H
local notation "V" => staticVolterraOp
local notation "K" => staticOp
local notation "Q" => fun z : ℂ => Ring.inverse (1+z • V)
local notation "P" => fun z : ℂ => (1-z • K : Op)
local notation "D" => staticMinorDet

theorem staticVolterra_inverse_deriv (z : ℂ) :
    HasDerivAt Q (-(Q z*V*Q z)) z := by
  have hu := staticVolterra_global_unit z
  let J := hu.unit
  have hJ : (↑J : Op) = 1+z • V := hu.unit_spec
  have hd : HasDerivAt (fun w : ℂ => 1+w • V) V z := by
    simpa only [_root_.id,one_smul] using ((hasDerivAt_id z).smul_const V).const_add (1:Op)
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) J
  rw [hJ] at hi
  have he := hi.comp_hasDerivAt z hd
  have hinv : (↑J⁻¹ : Op) = Q z := by rw [← Ring.inverse_unit,hJ]
  convert he using 1
  simp only [hinv,neg_apply,mulLeftRight_apply]

theorem staticDet_deriv_rank (z : ℂ) :
    HasDerivAt D (-staticFunctional (Q z staticOne) +
      z*staticFunctional ((Q z*V*Q z) staticOne)) z := by
  rw [show D = fun w => 1-w*staticFunctional (Q w staticOne) from
    funext staticMinorDet_global_rank]
  have hq := (ContinuousLinearMap.apply ℂ H staticOne).hasFDerivAt.comp_hasDerivAt z
    (staticVolterra_inverse_deriv z)
  have hf := staticFunctional.hasFDerivAt.comp_hasDerivAt z hq
  have h := ((hasDerivAt_id z).mul hf).const_sub 1
  convert h using 1
  simp only [_root_.id,one_mul,neg_apply,map_neg,Function.comp_apply,apply_apply]
  ring

theorem staticVolterra_inverse_trace_zero {ι : Type*} (e : HilbertBasis ι ℂ H) (z : ℂ) :
    tr e (Q z*V) = 0 := by
  change tr e (Ring.inverse (1+z • V)*V) = 0
  rw [show 1+z • V = 1-(-z) • V by simp,
    summable_power_trace e _ _ (staticVolterra_scaled_summable z) staticVolterra_nuclear]
  simp_rw [smul_pow,smul_mul_assoc,← pow_succ,trace_smul,staticVolterra_all_traces,mul_zero,tsum_zero]

theorem staticPencil_rank_sum (z : ℂ) :
    P z = 1+z • V+updateRank staticOne ((-z) • staticFunctional) := by
  have h : updateRank staticOne ((-z) • staticFunctional) = (-z) • staticRank := by
    ext f
    simp [updateRank,staticRank,smul_smul]
  rw [h,staticVolterra_rank_difference,smul_sub,neg_smul]
  abel

theorem staticPencil_rank_slope :
    -K = -(-V)+updateRank staticOne (-staticFunctional) := by
  have h : updateRank staticOne (-staticFunctional) = -staticRank := by
    ext f
    simp [updateRank,staticRank]
  rw [h,staticVolterra_rank_difference]
  abel

theorem staticDet_trace_response {ι : Type*} (e : HilbertBasis ι ℂ H) (z : ℂ)
    (hd : D z ≠ 0) :
    tr e (Ring.inverse (P z)*(-K)) =
      (D z)⁻¹ * (-staticFunctional (Q z staticOne) +
        z*staticFunctional ((Q z*V*Q z) staticOne)) := by
  have hden : 1+((-z) • staticFunctional) (Q z staticOne) ≠ 0 := by
    simpa only [smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg,
      ← staticMinorDet_global_rank] using hd
  have hn : Nuclear (-V) := by
    simpa using nuc_smul V staticVolterra_nuclear (-1:ℂ)
  have hz : tr e (Q z*(-V)) = 0 := by
    rw [mul_neg,← neg_one_smul ℂ,trace_smul,staticVolterra_inverse_trace_zero e z,mul_zero]
  rw [staticPencil_rank_sum,staticPencil_rank_slope,
    rank_pencil_trace_response e _ _ _ _ _ (staticVolterra_global_unit z) hn hz hden]
  simp only [smul_apply,smul_eq_mul,neg_apply,mul_neg,neg_mul,map_neg,neg_neg,
    ← sub_eq_add_neg,← staticMinorDet_global_rank]

theorem staticDet_jacobi_at {ι : Type*} (e : HilbertBasis ι ℂ H) (z : ℂ)
    (hd : D z ≠ 0) :
    HasDerivAt D (-D z*tr e (Ring.inverse (P z)*K)) z := by
  have ht := staticDet_trace_response e z hd
  rw [mul_neg,← neg_one_smul ℂ,trace_smul] at ht
  convert staticDet_deriv_rank z using 1
  field_simp [hd] at ht
  simp only [mul_apply] at ht ⊢
  linear_combination ht

def staticShifted (s : ℂ) : Op := Ring.inverse (P s)*K

theorem staticShifted_nuclear (s : ℂ) : Nuclear (staticShifted s) :=
  staticOp_nuclear.left _

theorem staticShifted_eq (s : ℂ) :
    radial K ((-s) • (1:Op)) 1 = staticShifted s := by
  simp [radial,staticShifted,mul_smul_comm,sub_eq_add_neg]

theorem staticShifted_base_unit (s : ℂ) (hs : D s ≠ 0) :
    IsUnit (1+K*((-s) • (1:Op))) := by
  simpa [mul_smul_comm,sub_eq_add_neg] using staticPencil_unit_of_det s hs

theorem staticShifted_line (s w : ℂ) :
    line K ((-s) • (1:Op)) 1 1 w = P (s+w) := by
  simp only [line,Complex.ofReal_one,mul_one,mul_sub,mul_smul_comm,
    neg_smul,add_smul,sub_eq_add_neg]
  simp [mul_add,mul_smul_comm,add_comm]

theorem staticShifted_analytic (s : ℂ) : AnalyticAt ℂ (fun w => D (s+w)) 0 := by
  apply ((staticMinorDet_entire.differentiableOn.analyticOnNhd isOpen_univ) (s+0) (mem_univ _)).comp
  exact analyticAt_const.add analyticAt_id

theorem staticShifted_jacobi {ι : Type*} (e : HilbertBasis ι ℂ H)
    (s : ℂ) (hs : D s ≠ 0) :
    Jacobi e K ((-s) • (1:Op)) 1 1 (fun w => D (s+w)) := by
  have ha := staticShifted_analytic s
  have h0 : (fun w => D (s+w)) 0 ≠ 0 := by simpa using hs
  refine ⟨ha,h0,?_⟩
  filter_upwards [ha.continuousAt.eventually_ne h0] with w hw
  have h := (staticDet_jacobi_at e (s+w) hw).comp w ((hasDerivAt_id w).const_add s)
  simpa only [Function.comp_def,_root_.id,mul_one,Complex.ofReal_one,staticShifted_line,
    neg_one_mul] using h

theorem staticShifted_relative {ι : Type*} (e : HilbertBasis ι ℂ H)
    (s : ℂ) (hs : D s ≠ 0) :
    (fun w => D (s+w)/D s) =ᶠ[𝓝 0] det e (staticShifted s) 1 := by
  simpa only [add_zero,staticShifted_eq] using
    eq2156 e K ((-s) • (1:Op)) 1 staticOp_nuclear (staticShifted_base_unit s hs)
      1 _ (staticShifted_jacobi e s hs)

theorem staticShifted_resolvent_det {ι : Type*} (e : HilbertBasis ι ℂ H)
    (s : ℂ) (hs : D s ≠ 0) :
    IsResolventDet e (staticShifted s) 1 (fun w => D (s+w)) := by
  rw [← staticShifted_eq]
  exact (jacobi_iff e K ((-s) • (1:Op)) 1 (staticShifted_base_unit s hs) 1 _).mp
    (staticShifted_jacobi e s hs)

theorem staticShifted_log_trace {ι : Type*} (e : HilbertBasis ι ℂ H)
    (s : ℂ) (hs : D s ≠ 0) :
    Expands (negLog (fun w => D (s+w)))
      (fun n => tr e ((staticShifted s)^(n+1))) := by
  have hj := staticShifted_resolvent_det e s hs
  filter_upwards [hj.2.2, resolvent_regular (staticShifted s) 1] with w hw hn
  rw [hw]
  simpa only [Complex.ofReal_one,one_pow,one_mul] using
    response_series e (staticShifted_nuclear s) 1 hn

theorem staticShifted_log_coefficient {ι : Type*} (e : HilbertBasis ι ℂ H)
    (s : ℂ) (hs : D s ≠ 0) (n : ℕ) :
    cf (negLog (fun w => D (s+w))) n = tr e ((staticShifted s)^(n+1)) :=
  (staticShifted_log_trace e s hs).coeff n

theorem staticShifted_equation (s : ℂ) (hs : D s ≠ 0) :
    P s*staticShifted s = K := by
  rw [staticShifted,← mul_assoc,Ring.mul_inverse_cancel _ (staticPencil_unit_of_det s hs),one_mul]

theorem staticShifted_unique (s : ℂ) (hs : D s ≠ 0) (B : Op) (hB : P s*B = K) :
    B = staticShifted s := by
  calc
    B = Ring.inverse (P s)*P s*B := by rw [Ring.inverse_mul_cancel _ (staticPencil_unit_of_det s hs),one_mul]
    _ = staticShifted s := by rw [mul_assoc,hB]; rfl

theorem staticShifted_factor (s w : ℂ) (hs : D s ≠ 0) :
    P (s+w) = P s*(1-w • staticShifted s) := by
  rw [mul_sub,mul_one,mul_smul_comm,staticShifted_equation s hs]
  simp [add_smul]
  abel

theorem staticShifted_log_derivative_series {ι : Type*} (e : HilbertBasis ι ℂ H)
    (s : ℂ) (hs : D s ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝 0,
      HasSum (fun n : ℕ => -(w^n*tr e ((staticShifted s)^(n+1))))
        (deriv D (s+w)/D (s+w)) := by
  filter_upwards [staticShifted_log_trace e s hs] with w hw
  have hd := ((staticMinorDet_entire (s+w)).hasDerivAt.comp w
    ((hasDerivAt_id w).const_add s)).deriv
  have h : deriv (fun w => D (s+w)) w = deriv D (s+w) := by
    simpa only [Function.comp_def,_root_.id,mul_one] using hd
  simpa only [negLog, Pi.neg_apply, Pi.div_apply,h,neg_neg] using hw.neg

end M15.Jost522.Fredholm.Eulerian
