import M15_V574C_StaticDetBridge

/-! Global resolvent and regularity criterion for the concrete static
pencil. The causal operator is quasinilpotent by a factorial bound on
its actual Hilbert-space powers. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator) [IsFiniteMeasure gen.staticMassMeasure]
open M15.Fredholm
local notation "ω" => gen.staticMassMeasure
local notation "H" => Ltwo ω
local notation "Op" => H →L[ℂ] H
local notation "L" => gen.staticVolterraKernel.toL2 ω
local notation "V" => gen.staticVolterraOp
local notation "m" => gen.staticMassMeasure.real univ
local notation "C" => gen.staticJBound

theorem staticVolterra_row_norm (x : ℝ) : ‖(L).row x‖ ≤ Real.sqrt m*C := by
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have he : ‖(L).row x‖^2 = ∫ y, ‖(L).k x y‖^2 ∂ω := by
    rw [L2Kernel.row,row_norm_sq]
    simp only [RCLike.norm_conj]
  have hi : Integrable (fun y => ‖(L).k x y‖^2) ω :=
    (integrable_const (C^2)).mono'
      ((gen.staticVolterraKernel.row_meas x).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖‖gen.staticVolterraKernel.k x y‖^2‖ ≤ C^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (gen.staticVolterraKernel.norm_le x y) 2)
  have hle : ‖(L).row x‖^2 ≤ m*C^2 := by
    rw [he,← smul_eq_mul,← integral_const]
    exact integral_mono hi (integrable_const _) (fun y => pow_le_pow_left₀ (norm_nonneg _) (gen.staticVolterraKernel.norm_le x y) 2)
  have hs : (Real.sqrt m*C)^2 = m*C^2 := by rw [mul_pow,Real.sq_sqrt hm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) gen.staticJBound_nonneg)).mp (hle.trans_eq hs.symm)

theorem staticVolterra_raw_bound (f : H) (x : ℝ) :
    ‖(L).raw f x‖ ≤ Real.sqrt m*C*‖f‖ :=
  ((L).raw_bound f x).trans (mul_le_mul_of_nonneg_right (gen.staticVolterra_row_norm x) (norm_nonneg _))

omit [IsFiniteMeasure gen.staticMassMeasure] in
theorem staticIter_row_integrable (n : ℕ) (x : ℝ) :
    Integrable (fun y => gen.staticGap x y*gen.staticIter n y) ω := by
  apply (gen.staticDiagonal_integrable.mul_const (gen.staticTraceMass^n/(n.factorial:ℝ))).mono'
  · exact (((gen.staticGap_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable).mul
      (gen.staticIter_meas n)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (gen.staticGap_nonneg x y) (gen.staticIter_nonneg n y))]
      exact mul_le_mul (gen.staticGap_le x y) (gen.staticIter_factorial_bound n y) (gen.staticIter_nonneg n y) (gen.staticJ_nonneg y)

theorem staticVolterra_power_pointwise (f : H) (n : ℕ) :
    ∀ᵐ x ∂ω, ‖((V^(n+1):Op) f) x‖ ≤ (Real.sqrt m*C*‖f‖)*gen.staticIter n x := by
  induction n with
  | zero =>
    filter_upwards [(L).operator_raw_ae f] with x hx
    change V f x = (L).raw f x at hx
    simpa only [Nat.zero_add,pow_one,staticIter,mul_one,hx] using gen.staticVolterra_raw_bound f x
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [gen.staticVolterraOp_ae ((V^(n+1):Op) f)] with x hx
    change ‖V ((V^(n+1):Op) f) x‖ ≤ _
    rw [show V ((V^(n+1):Op) f) x = _ from hx]
    apply (norm_integral_le_integral_norm _).trans
    let a := Real.sqrt m*C*‖f‖
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) gen.staticJBound_nonneg) (norm_nonneg _)
    have hfi : Integrable (fun y => (gen.staticGap x y:ℂ)*((V^(n+1):Op) f) y) ω := by
      have hf := (Lp.memLp ((V^(n+1):Op) f)).integrable (by norm_num)
      apply (hf.norm.const_mul C).mono'
      · exact ((gen.staticVolterraKernel.row_meas x).mul (Lp.stronglyMeasurable _)).aestronglyMeasurable
      · exact ae_of_all _ fun y => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (gen.staticVolterraKernel.norm_le x y) (norm_nonneg _)
    calc
      _ ≤ ∫ y, a*(gen.staticGap x y*gen.staticIter n y) ∂ω := by
        apply integral_mono_ae hfi.norm ((gen.staticIter_row_integrable n x).const_mul a)
        filter_upwards [ih] with y hy
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gen.staticGap_nonneg x y)]
        rw [← mul_left_comm]
        exact mul_le_mul_of_nonneg_left hy (gen.staticGap_nonneg x y)
      _ = _ := by rw [integral_const_mul,staticIter]

theorem staticVolterra_power_norm (n : ℕ) :
    ‖(V^(n+1):Op)‖ ≤ (C*m)*(gen.staticTraceMass^n/(n.factorial:ℝ)) := by
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hc := gen.staticJBound_nonneg
  have hM := gen.staticTraceMass_nonneg
  let a := gen.staticTraceMass^n/(n.factorial:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let B := Real.sqrt m*C*‖f‖*a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hle : ‖((V^(n+1):Op) f)‖^2 ≤ m*B^2 := by
    rw [ltwo_norm_sq,← smul_eq_mul,← integral_const]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide)) (integrable_const _)
    filter_upwards [gen.staticVolterra_power_pointwise f n] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans
      (mul_le_mul_of_nonneg_left (gen.staticIter_factorial_bound n x) (by positivity))) 2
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
    ((Real.summable_pow_div_factorial (‖ξ‖*gen.staticTraceMass)).mul_left (‖ξ‖*C*m))
  intro n
  rw [smul_pow]
  change ‖((-ξ) ^ (n+1)) • (V^(n+1):Op)‖ ≤ _
  calc
    _ ≤ ‖ξ‖^(n+1)*‖(V^(n+1):Op)‖ := by
      simpa only [norm_pow,norm_neg] using (ContinuousLinearMap.opNorm_smul_le ((-ξ)^(n+1)) (V^(n+1):Op))
    _ ≤ ‖ξ‖^(n+1)*((C*m)*(gen.staticTraceMass^n/(n.factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (gen.staticVolterra_power_norm n) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by rw [pow_succ,mul_pow]; ring

theorem staticVolterra_global_unit (ξ : ℂ) : IsUnit (1+ξ • V) := by
  simpa using (summable_power_inverse ((-ξ) • V) (gen.staticVolterra_scaled_summable ξ)).1

theorem staticYVector_global_resolvent (ξ : ℂ) :
    Ring.inverse (1+ξ • V) gen.staticOne = gen.staticYVector ξ := by
  rw [← gen.staticYVector_equation ξ,← mul_apply,Ring.inverse_mul_cancel _ (gen.staticVolterra_global_unit ξ),one_apply]

theorem staticMinorDet_global_rank (ξ : ℂ) :
    gen.staticMinorDet ξ = 1-ξ*gen.staticFunctional (Ring.inverse (1+ξ • V) gen.staticOne) := by
  rw [gen.staticYVector_global_resolvent,gen.staticFunctional_integral,gen.staticMinorDet_response ξ]
  have he : (∫ y, (gen.staticJ y:ℂ)*gen.staticY ξ y ∂ω) = ∫ y, (gen.staticJ y:ℂ)*gen.staticYVector ξ y ∂ω := by
    apply integral_congr_ae
    filter_upwards [gen.staticYVector_ae ξ] with y hy
    rw [hy]
  rw [he]

theorem staticPencil_factor (ξ : ℂ) :
    1-ξ • gen.staticOp = (1+ξ • V)*(1+updateRank (Ring.inverse (1+ξ • V) gen.staticOne)
      ((-ξ) • gen.staticFunctional)) := by
  rw [← rank_pencil_factor _ _ _ (gen.staticVolterra_global_unit ξ)]
  have h : updateRank gen.staticOne ((-ξ) • gen.staticFunctional) = (-ξ) • gen.staticRank := by
    ext f
    simp [updateRank,staticRank,smul_smul]
  rw [h,gen.staticVolterra_rank_difference,smul_sub,neg_smul]
  abel

theorem staticPencil_unit_of_det (ξ : ℂ) (h : gen.staticMinorDet ξ ≠ 0) :
    IsUnit (1-ξ • gen.staticOp) := by
  rw [gen.staticPencil_factor ξ]
  apply (gen.staticVolterra_global_unit ξ).mul
  apply rank_one_unit
  rw [smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg,← gen.staticMinorDet_global_rank]
  exact h

theorem staticPencil_zero_eigenvector (ξ : ℂ) (h : gen.staticMinorDet ξ = 0) :
    gen.staticYVector ξ ≠ 0 ∧ (1-ξ • gen.staticOp) (gen.staticYVector ξ) = 0 := by
  have hv : 1-ξ*gen.staticFunctional (gen.staticYVector ξ) = 0 := by
    rwa [gen.staticMinorDet_global_rank,gen.staticYVector_global_resolvent] at h
  have hn : gen.staticYVector ξ ≠ 0 := by
    intro hz
    simp [hz] at hv
  refine ⟨hn,?_⟩
  rw [gen.staticPencil_factor ξ,gen.staticYVector_global_resolvent]
  have he : (1+updateRank (gen.staticYVector ξ) ((-ξ) • gen.staticFunctional)) (gen.staticYVector ξ) = 0 := by
    simp only [add_apply,one_apply,updateRank,smulRight_apply,smul_apply,smul_eq_mul,neg_mul]
    calc
      _ = (1+ -(ξ*gen.staticFunctional (gen.staticYVector ξ))) • gen.staticYVector ξ := by rw [add_smul,one_smul]
      _ = 0 := by rw [← sub_eq_add_neg,hv,zero_smul]
  rw [mul_apply,he,map_zero]

theorem staticPencil_unit_iff (ξ : ℂ) :
    IsUnit (1-ξ • gen.staticOp) ↔ gen.staticMinorDet ξ ≠ 0 := by
  refine ⟨?_,gen.staticPencil_unit_of_det ξ⟩
  intro hu hzero
  obtain ⟨hy,hker⟩ := gen.staticPencil_zero_eigenvector ξ hzero
  apply hy
  calc
    gen.staticYVector ξ = (Ring.inverse (1-ξ • gen.staticOp)*(1-ξ • gen.staticOp)) (gen.staticYVector ξ) := by
      rw [Ring.inverse_mul_cancel _ hu,one_apply]
    _ = 0 := by rw [mul_apply,hker,map_zero]

omit [IsFiniteMeasure gen.staticMassMeasure] in
theorem staticTraceMass_pos : 0 < gen.staticTraceMass := gen.staticTrace_pos

theorem staticMinorDet_nonzero_below_norm (ξ : ℂ) (h : ‖ξ‖*‖gen.staticOp‖ < 1) :
    gen.staticMinorDet ξ ≠ 0 := by
  apply (gen.staticPencil_unit_iff ξ).mp
  have h' : ‖ξ • gen.staticOp‖ < 1 := (ContinuousLinearMap.opNorm_smul_le ξ gen.staticOp).trans_lt h
  exact scaledResolvent_unit gen.staticOp ξ h'

end M15.Normalized.Generator
