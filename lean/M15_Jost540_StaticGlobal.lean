import M15_Jost540_StaticDetBridge

/-! Global resolvent and regularity criterion for the concrete static
pencil. The causal operator is quasinilpotent by a factorial bound on
its actual Hilbert-space powers. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Eulerian
open M15.Fredholm
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H
local notation "L" => staticVolterraKernel.toL2 ω
local notation "V" => staticVolterraOp
local notation "m" => staticMassMeasure.real univ
local notation "C" => staticJBound

theorem staticVolterra_row_norm (x : ℝ) : ‖(L).row x‖ ≤ Real.sqrt m*C := by
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have he : ‖(L).row x‖^2 = ∫ y, ‖(L).k x y‖^2 ∂ω := by
    rw [L2Kernel.row,row_norm_sq]
    simp only [RCLike.norm_conj]
  have hi : Integrable (fun y => ‖(L).k x y‖^2) ω :=
    (integrable_const (C^2)).mono'
      ((staticVolterraKernel.row_meas x).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖‖staticVolterraKernel.k x y‖^2‖ ≤ C^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (staticVolterraKernel.norm_le x y) 2)
  have hle : ‖(L).row x‖^2 ≤ m*C^2 := by
    rw [he,← smul_eq_mul,← integral_const]
    exact integral_mono hi (integrable_const _) (fun y => pow_le_pow_left₀ (norm_nonneg _) (staticVolterraKernel.norm_le x y) 2)
  have hs : (Real.sqrt m*C)^2 = m*C^2 := by rw [mul_pow,Real.sq_sqrt hm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) staticJBound_nonneg)).mp (hle.trans_eq hs.symm)

theorem staticVolterra_raw_bound (f : H) (x : ℝ) :
    ‖(L).raw f x‖ ≤ Real.sqrt m*C*‖f‖ :=
  ((L).raw_bound f x).trans (mul_le_mul_of_nonneg_right (staticVolterra_row_norm x) (norm_nonneg _))

theorem staticIter_row_integrable (n : ℕ) (x : ℝ) :
    Integrable (fun y => staticGap x y*staticIter n y) ω := by
  apply (staticDiagonal_integrable.mul_const (staticTraceMass^n/(n.factorial:ℝ))).mono'
  · exact (((staticGap_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).mul
      (staticIter_meas n)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (staticGap_nonneg x y) (staticIter_nonneg n y))]
      exact mul_le_mul (staticGap_le x y) (staticIter_factorial_bound n y) (staticIter_nonneg n y) (staticJ_nonneg y)

theorem staticVolterra_power_pointwise (f : H) (n : ℕ) :
    ∀ᵐ x ∂ω, ‖((V^(n+1):Op) f) x‖ ≤ (Real.sqrt m*C*‖f‖)*staticIter n x := by
  induction n with
  | zero =>
    filter_upwards [(L).operator_raw_ae f] with x hx
    change V f x = (L).raw f x at hx
    simpa only [Nat.zero_add,pow_one,staticIter,mul_one,hx] using staticVolterra_raw_bound f x
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [staticVolterraOp_ae ((V^(n+1):Op) f)] with x hx
    change ‖V ((V^(n+1):Op) f) x‖ ≤ _
    rw [show V ((V^(n+1):Op) f) x = _ from hx]
    apply (norm_integral_le_integral_norm _).trans
    let a := Real.sqrt m*C*‖f‖
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) staticJBound_nonneg) (norm_nonneg _)
    have hfi : Integrable (fun y => (staticGap x y:ℂ)*((V^(n+1):Op) f) y) ω := by
      have hf := (Lp.memLp ((V^(n+1):Op) f)).integrable (by norm_num)
      apply (hf.norm.const_mul C).mono'
      · exact ((staticVolterraKernel.row_meas x).mul (Lp.stronglyMeasurable _)).aestronglyMeasurable
      · exact ae_of_all _ fun y => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (staticVolterraKernel.norm_le x y) (norm_nonneg _)
    calc
      _ ≤ ∫ y, a*(staticGap x y*staticIter n y) ∂ω := by
        apply integral_mono_ae hfi.norm ((staticIter_row_integrable n x).const_mul a)
        filter_upwards [ih] with y hy
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (staticGap_nonneg x y)]
        rw [← mul_left_comm]
        exact mul_le_mul_of_nonneg_left hy (staticGap_nonneg x y)
      _ = _ := by rw [integral_const_mul,staticIter]

theorem staticVolterra_power_norm (n : ℕ) :
    ‖(V^(n+1):Op)‖ ≤ (C*m)*(staticTraceMass^n/(n.factorial:ℝ)) := by
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hc := staticJBound_nonneg
  have hM := staticTraceMass_nonneg
  let a := staticTraceMass^n/(n.factorial:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let B := Real.sqrt m*C*‖f‖*a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hle : ‖((V^(n+1):Op) f)‖^2 ≤ m*B^2 := by
    rw [ltwo_norm_sq,← smul_eq_mul,← integral_const]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide)) (integrable_const _)
    filter_upwards [staticVolterra_power_pointwise f n] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans
      (mul_le_mul_of_nonneg_left (staticIter_factorial_bound n x) (by positivity))) 2
  have he : m*B^2 = (C*m*a*‖f‖)^2 := by
    dsimp [B]
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hm]
    ring
  rw [he] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

theorem staticVolterra_scaled_summable (ξ : ℂ) :
    Summable (fun n : ℕ => ‖(((-ξ) • V)^n : Op)‖) := by
  rw [← summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((Real.summable_pow_div_factorial (‖ξ‖*staticTraceMass)).mul_left (‖ξ‖*C*m))
  intro n
  rw [smul_pow]
  change ‖((-ξ) ^ (n+1)) • (V^(n+1):Op)‖ ≤ _
  calc
    _ ≤ ‖ξ‖^(n+1)*‖(V^(n+1):Op)‖ := by
      simpa only [norm_pow,norm_neg] using (ContinuousLinearMap.opNorm_smul_le ((-ξ)^(n+1)) (V^(n+1):Op))
    _ ≤ ‖ξ‖^(n+1)*((C*m)*(staticTraceMass^n/(n.factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (staticVolterra_power_norm n) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [pow_succ,mul_pow]; ring

theorem staticVolterra_global_unit (ξ : ℂ) : IsUnit (1+ξ • V) := by
  simpa using (summable_power_inverse ((-ξ) • V) (staticVolterra_scaled_summable ξ)).1

theorem staticYVector_global_resolvent (ξ : ℂ) :
    Ring.inverse (1+ξ • V) staticOne = staticYVector ξ := by
  rw [← staticYVector_equation ξ,← mul_apply,Ring.inverse_mul_cancel _ (staticVolterra_global_unit ξ),one_apply]

theorem staticMinorDet_global_rank (ξ : ℂ) :
    staticMinorDet ξ = 1-ξ*staticFunctional (Ring.inverse (1+ξ • V) staticOne) := by
  rw [staticYVector_global_resolvent,staticFunctional_integral,staticMinorDet_response ξ]
  have he : (∫ y, (staticJ y:ℂ)*staticY ξ y ∂ω) = ∫ y, (staticJ y:ℂ)*staticYVector ξ y ∂ω := by
    apply integral_congr_ae
    filter_upwards [staticYVector_ae ξ] with y hy
    rw [hy]
  rw [he]

theorem staticPencil_factor (ξ : ℂ) :
    1-ξ • staticOp = (1+ξ • V)*(1+updateRank (Ring.inverse (1+ξ • V) staticOne)
      ((-ξ) • staticFunctional)) := by
  rw [← rank_pencil_factor _ _ _ (staticVolterra_global_unit ξ)]
  have h : updateRank staticOne ((-ξ) • staticFunctional) = (-ξ) • staticRank := by
    ext f
    simp [updateRank,staticRank,smul_smul]
  rw [h,staticVolterra_rank_difference,smul_sub,neg_smul]
  abel

theorem staticPencil_unit_of_det (ξ : ℂ) (h : staticMinorDet ξ ≠ 0) :
    IsUnit (1-ξ • staticOp) := by
  rw [staticPencil_factor ξ]
  apply (staticVolterra_global_unit ξ).mul
  apply rank_one_unit
  rw [smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg,← staticMinorDet_global_rank]
  exact h

theorem staticPencil_zero_eigenvector (ξ : ℂ) (h : staticMinorDet ξ = 0) :
    staticYVector ξ ≠ 0 ∧ (1-ξ • staticOp) (staticYVector ξ) = 0 := by
  have hv : 1-ξ*staticFunctional (staticYVector ξ) = 0 := by
    rwa [staticMinorDet_global_rank,staticYVector_global_resolvent] at h
  have hn : staticYVector ξ ≠ 0 := by
    intro hz
    simp [hz] at hv
  refine ⟨hn,?_⟩
  rw [staticPencil_factor ξ,staticYVector_global_resolvent]
  have he : (1+updateRank (staticYVector ξ) ((-ξ) • staticFunctional)) (staticYVector ξ) = 0 := by
    simp only [add_apply,one_apply,updateRank,smulRight_apply,smul_apply,smul_eq_mul,neg_mul]
    calc
      _ = (1+ -(ξ*staticFunctional (staticYVector ξ))) • staticYVector ξ := by rw [add_smul,one_smul]
      _ = 0 := by rw [← sub_eq_add_neg,hv,zero_smul]
  rw [mul_apply,he,map_zero]

theorem staticPencil_unit_iff (ξ : ℂ) :
    IsUnit (1-ξ • staticOp) ↔ staticMinorDet ξ ≠ 0 := by
  refine ⟨?_,staticPencil_unit_of_det ξ⟩
  intro hu hzero
  obtain ⟨hy,hker⟩ := staticPencil_zero_eigenvector ξ hzero
  apply hy
  calc
    staticYVector ξ = (Ring.inverse (1-ξ • staticOp)*(1-ξ • staticOp)) (staticYVector ξ) := by
      rw [Ring.inverse_mul_cancel _ hu,one_apply]
    _ = 0 := by rw [mul_apply,hker,map_zero]

theorem staticJ_pos (x : ℝ) : 0 < staticJ x := by
  have hz : 0 ≤ max x 0 := le_max_right _ _
  apply lt_of_lt_of_le _ (staticJ_antitone (le_max_left x 0))
  rw [staticJ_integral _ hz]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ staticDensity_nonneg)
    (staticDensity_integrableOn _ hz)).2
  have he : Function.support staticDensity = univ :=
    Set.eq_univ_of_forall fun y => inv_ne_zero (pow_ne_zero _ (r_pos y).ne')
  rw [he,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact lt_of_lt_of_le (by simp : 0 < volume (Icc (max x 0) (max x 0+1)))
    (measure_mono Icc_subset_Ici_self)

theorem staticTraceMass_pos : 0 < staticTraceMass := by
  unfold staticTraceMass
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ staticJ_nonneg) staticDiagonal_integrable).2
  have he : Function.support staticJ = univ :=
    Set.eq_univ_of_forall fun x => (staticJ_pos x).ne'
  rw [he]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (staticMass_interval_nonzero 0 1 le_rfl zero_lt_one))
    (measure_mono (subset_univ _))

theorem staticOp_ne_zero : staticOp ≠ 0 := by
  intro he
  obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ H
  have ht := staticOp_trace b
  rw [he] at ht
  simp [tr] at ht
  have hz : staticTraceMass = 0 := by
    change (∫ x, staticJ x ∂ω) = 0
    exact_mod_cast ht.symm
  exact staticTraceMass_pos.ne' hz

theorem staticMinorDet_nonzero_below_norm (ξ : ℂ) (h : ‖ξ‖*‖staticOp‖ < 1) :
    staticMinorDet ξ ≠ 0 := by
  apply (staticPencil_unit_iff ξ).mp
  have h' : ‖ξ • staticOp‖ < 1 := (ContinuousLinearMap.opNorm_smul_le ξ staticOp).trans_lt h
  exact scaledResolvent_unit staticOp ξ h'

end M15.Jost522.Fredholm.Eulerian
