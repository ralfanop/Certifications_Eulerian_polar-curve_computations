import M15_V590Q_OperatorThresholdAudit

noncomputable section
set_option maxHeartbeats 650000
open Set Filter Topology Complex MeasureTheory
namespace M15.GeneralContour
open M15.Jost522.Fredholm

abbrev BSpace := BoundedContinuousFunction ℝ ℂ
variable (k : OrderedKernel) (ν : Measure ℝ) [IsFiniteMeasure ν]
variable (U : ℝ → ℂ) (hU : Continuous U) (C : ℝ) (hC : ∀ y, ‖U y‖ ≤ C)

def volRaw (f : BSpace) (x : ℝ) : ℂ := ∫ y, gapKernel k x y*U y*f y ∂ν

include hU hC
theorem volRaw_integrable (f : BSpace) (x : ℝ) :
    Integrable (fun y => gapKernel k x y*U y*f y) ν := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  apply (integrable_const (C*‖f‖)).mono'
  · exact (((k.cont.comp (continuous_const.prodMk continuous_id)).mul hU).mul f.continuous).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (1*C)*‖f‖ := mul_le_mul (mul_le_mul (k.bound _ _) (hC _) (norm_nonneg _) zero_le_one)
          (f.norm_coe_le_norm y) (norm_nonneg _) (by positivity)
        _ = _ := by ring

omit hU in
theorem volRaw_bound (f : BSpace) (x : ℝ) : ‖volRaw k ν U f x‖ ≤ (C*ν.real univ)*‖f‖ := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h : ‖∫ y, gapKernel k x y*U y*f y ∂ν‖ ≤ ∫ y : ℝ, C*‖f‖ ∂ν := norm_integral_le_of_norm_le (integrable_const (C*‖f‖) : Integrable (fun _ : ℝ => C*‖f‖) ν)
    (ae_of_all _ fun y => by
      rw [norm_mul,norm_mul]
      calc
        ‖gapKernel k x y‖*‖U y‖*‖f y‖ ≤ (1*C)*‖f‖ := mul_le_mul
          (mul_le_mul (k.bound _ _) (hC _) (norm_nonneg _) zero_le_one) (f.norm_coe_le_norm y)
          (norm_nonneg _) (by positivity)
        _ = _ := by ring)
  rw [integral_const,smul_eq_mul] at h
  exact h.trans_eq (by ring)

theorem volRaw_cont (f : BSpace) : Continuous (volRaw k ν U f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C*‖f‖)
  · exact Eventually.of_forall fun z => (((k.cont.comp (continuous_const.prodMk continuous_id)).mul hU).mul f.continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ae_of_all _ fun y => ?_
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (1*C)*‖f‖ := mul_le_mul (mul_le_mul (k.bound _ _) (hC _) (norm_nonneg _) zero_le_one)
        (f.norm_coe_le_norm y) (norm_nonneg _) (mul_nonneg zero_le_one ((norm_nonneg (U 0)).trans (hC 0)))
      _ = _ := by ring
  · exact integrable_const _
  · exact ae_of_all _ fun y => ((((k.cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul continuous_const).continuousAt (x:=x)).tendsto

def volBCF (f : BSpace) : BSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup (volRaw k ν U f) (volRaw_cont k ν U hU C hC f)
    ((C*ν.real univ)*‖f‖) (volRaw_bound k ν U C hC f)

theorem volBCF_apply (f : BSpace) (x : ℝ) : volBCF k ν U hU C hC f x = volRaw k ν U f x := rfl

def volCLM : BSpace →L[ℂ] BSpace :=
  LinearMap.mkContinuous
    { toFun := volBCF k ν U hU C hC
      map_add' := fun f g => by
        ext x
        simp only [volBCF_apply,volRaw,BoundedContinuousFunction.add_apply,mul_add]
        exact integral_add (volRaw_integrable k ν U hU C hC f x) (volRaw_integrable k ν U hU C hC g x)
      map_smul' := fun a f => by
        ext x
        simp only [volBCF_apply,volRaw,BoundedContinuousFunction.smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by ring }
    (C*ν.real univ) (fun f =>
      (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg ((norm_nonneg (U 0)).trans (hC 0)) ENNReal.toReal_nonneg) (norm_nonneg _))).mpr
        (volRaw_bound k ν U C hC f))

theorem volCLM_apply (f : BSpace) (x : ℝ) :
    volCLM k ν U hU C hC f x = ∫ y, gapKernel k x y*U y*f y ∂ν := rfl

theorem volCLM_pow_apply (f : BSpace) (j : ℕ) (x : ℝ) :
    ((volCLM k ν U hU C hC)^j) f x = homogeneousIter k ν U f j x := by
  induction j generalizing x with
  | zero => simp [homogeneousIter]
  | succ j ih =>
    rw [pow_succ']
    change volCLM k ν U hU C hC (((volCLM k ν U hU C hC)^j) f) x = _
    rw [volCLM_apply,homogeneousIter]
    simp_rw [ih]

theorem volCLM_power_bound (j : ℕ) :
    ‖(volCLM k ν U hU C hC)^j‖ ≤ (C*ν.real univ)^j/(j.factorial:ℝ) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  rw [volCLM_pow_apply]
  exact (homogeneous_iterate_bound k ν U f hU f.continuous.stronglyMeasurable C ‖f‖ hC f.norm_coe_le_norm j x).trans_eq (mul_comm _ _)

theorem volCLM_power_summable :
    Summable (fun j : ℕ => ‖(volCLM k ν U hU C hC)^j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (volCLM_power_bound k ν U hU C hC) (Real.summable_pow_div_factorial _)

omit hU hC in
theorem bcf_summable_power_inverse (V : (BSpace →L[ℂ] BSpace)) (h : Summable (fun n : ℕ => ‖V^n‖)) :
    IsUnit (1-V) ∧ Ring.inverse (1-V) = ∑' n : ℕ, V^n := by
  have hs : Summable (fun n : ℕ => V^n) := h.of_norm
  let B := ∑' n : ℕ, V^n
  have hL : V*B = ∑' n : ℕ, V^(n+1) := by
    rw [← hs.tsum_mul_left]
    simp_rw [pow_succ']
  have hR : B*V = ∑' n : ℕ, V^(n+1) := by
    rw [← hs.tsum_mul_right]
    simp_rw [pow_succ]
  have hB : B = 1 + ∑' n : ℕ, V^(n+1) := by
    simpa only [pow_zero] using hs.tsum_eq_zero_add
  have hl : (1-V)*B = 1 := by rw [sub_mul,one_mul,hL,hB]; abel
  have hr : B*(1-V) = 1 := by rw [mul_sub,mul_one,hR,hB]; abel
  have hu := isUnit_iff_exists.mpr ⟨B,hl,hr⟩
  refine ⟨hu,?_⟩
  calc
    Ring.inverse (1-V) = Ring.inverse (1-V)*((1-V)*B) := by rw [hl,mul_one]
    _ = B := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]

theorem volCLM_unit : IsUnit (1-volCLM k ν U hU C hC) :=
  (bcf_summable_power_inverse _ (volCLM_power_summable k ν U hU C hC)).1

theorem volCLM_inverse_series : Ring.inverse (1-volCLM k ν U hU C hC) = ∑' j : ℕ,(volCLM k ν U hU C hC)^j :=
  (bcf_summable_power_inverse _ (volCLM_power_summable k ν U hU C hC)).2

theorem volCLM_inverse_bound :
    ‖Ring.inverse (1-volCLM k ν U hU C hC)‖ ≤ ∑' j : ℕ,(C*ν.real univ)^j/(j.factorial:ℝ) := by
  rw [volCLM_inverse_series]
  exact (norm_tsum_le_tsum_norm (volCLM_power_summable k ν U hU C hC)).trans
    (Summable.tsum_le_tsum (volCLM_power_bound k ν U hU C hC) (volCLM_power_summable k ν U hU C hC)
      (Real.summable_pow_div_factorial _))

end M15.GeneralContour
