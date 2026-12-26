import M15_V607C_ConcreteLogScale

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric MeasureTheory M15.Threshold
open scoped Topology InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

theorem BKernel.weighted_integral_continuous (F : BKernel) (f : WeightedL2 (-1)) :
    Continuous (fun x : ℝ => ∫ y, F (x,y)*f y ∂weightMeasure (-1)) := by
  apply continuous_of_dominated (bound:=fun y => ‖F‖*‖f y‖)
  · intro x
    exact (F.integrable_row_mul (weightMeasure (-1)) f x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (norm_nonneg _)
  · exact ((Lp.memLp f).integrable (by norm_num)).norm.const_mul ‖F‖
  · exact ae_of_all _ fun y => (F.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem BKernel.weighted_op_zero (F : BKernel) (h : F.op (weightMeasure (-1))=0) : F=0 := by
  let K := F.asBounded.toL2 (weightMeasure (-1))
  have hiz (f : WeightedL2 (-1)) :
      (fun x : ℝ => ∫ y, F (x,y)*f y ∂weightMeasure (-1)) = fun _ => 0 := by
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := volume) _ (F.weighted_integral_continuous f) continuous_const
    have hf := F.op_ae (weightMeasure (-1)) f
    rw [h,ContinuousLinearMap.zero_apply] at hf
    have hz : (fun x : ℝ => (0:WeightedL2 (-1)) x) =ᵐ[weightMeasure (-1)] fun _ => 0 := Lp.coeFn_zero ℂ 2 (weightMeasure (-1))
    exact (ae_weightMeasure (-1)).mp (hf.symm.trans hz)
  ext xy
  rcases xy with ⟨x,y⟩
  have hrow : K.row x = 0 := by
    have h' : K.raw (K.row x) x=0 := by
      rw [K.raw_integral]
      change (∫ y, F (x,y)*K.row x y ∂weightMeasure (-1))=0
      exact congrFun (hiz (K.row x)) x
    exact inner_self_eq_zero.mp h'
  have he := (K.row_mem x).coeFn_toLp
  change (fun y => K.row x y) =ᵐ[weightMeasure (-1)] fun y => conj (F (x,y)) at he
  rw [hrow] at he
  have hz : (fun x : ℝ => (0:WeightedL2 (-1)) x) =ᵐ[weightMeasure (-1)] fun _ => 0 := Lp.coeFn_zero ℂ 2 (weightMeasure (-1))
  have hconj : (fun y : ℝ => conj (F (x,y))) = fun _ => 0 :=
    MeasureTheory.Measure.eq_of_ae_eq ((ae_weightMeasure (-1)).mp (he.symm.trans hz))
      (continuous_conj.comp (F.continuous.comp (continuous_const.prodMk continuous_id))) continuous_const
  have hy := congrFun hconj y
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hy

end M15.Jost522.Fredholm

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem coreLift_zero (R : ℝ) (F : BKernel) (h : g.coreLift c R F=0) : F=0 := by
  apply F.weighted_op_zero
  apply (g.coreTransfer c R).injective
  change g.coreLift c R F = g.coreTransfer c R 0
  rw [h,map_zero]

theorem core_even_odd_independent (R : ℝ) (hR : 0 < R) (u v : ℂ)
    (h : u • g.evenOp c R 0+v • g.oddOp c R 0=0) :
    u=0 ∧ v=0 := by
  have he : (0:ℂ) ∈ ball 0 R := mem_ball_self hR
  have hk : u • g.coreEvenBCF c R 0+v • g.coreOddBCF c R 0=0 := by
    apply g.coreLift_zero c R
    simpa [map_add,map_smul,evenOp,oddOp] using h
  have hker (x y : ℝ) := congrArg (fun F : BKernel => F (x,y)) hk
  have hu : u=0 := by
    have h0 := hker 0 0
    simp [g.coreEvenBCF_apply c R he,g.coreOddBCF_apply c R he,evenCore,oddCore,damping,
      g.evenBasis_zero,g.oddBasis_zero] at h0
    exact h0
  have hv : v=0 := by
    by_contra hv
    have ho : ∀ x : ℝ, g.oddBasis c 0 x=0 := by
      intro x
      have hx := hker x x
      have hd : damping (g.coreExponent c R) x ≠ 0 := damping_ne _ _
      simp only [hu,zero_smul,zero_add,BoundedContinuousFunction.smul_apply,smul_eq_mul,
        g.coreOddBCF_apply c R he,oddCore,BoundedContinuousFunction.coe_zero,Pi.zero_apply] at hx
      by_contra hn'
      exact (mul_ne_zero hv (mul_ne_zero (mul_ne_zero hd hd) (div_ne_zero (mul_ne_zero hn' hn') (by norm_num)))) hx
    have hder := g.oddBasis_deriv_zero c 0
    rw [show g.oddBasis c 0 = fun _ => 0 from funext ho,deriv_const] at hder
    norm_num at hder
  exact ⟨hu,hv⟩

theorem regular_jump_coefficient_ne (R : ℝ) (hR : 0 < R) {L : ℂ} (hL : L ≠ 0)
    (ha : g.zeroA c ≠ 0) :
    (-L/(g.zeroB c)^2) • g.evenOp c R 0+(L/(g.zeroA c)^2) • g.oddOp c R 0 ≠ 0 := by
  intro he
  exact (div_ne_zero hL (pow_ne_zero _ ha)) (g.core_even_odd_independent c R hR _ _ he).2

theorem even_jump_coefficient_ne (R : ℝ) (hR : 0 < R) {L : ℂ} (hL : L ≠ 0)
    (ha : g.zeroA c ≠ 0) :
    (-L*(g.zeroA c)^2) • g.evenOp c R 0 ≠ 0 := by
  intro he
  have h := g.core_even_odd_independent c R hR (-L*(g.zeroA c)^2) 0 (by simpa using he)
  exact mul_ne_zero (neg_ne_zero.mpr hL) (pow_ne_zero _ ha) h.1

theorem odd_jump_coefficient_ne (R : ℝ) (hR : 0 < R) {L : ℂ} (hL : L ≠ 0)
    (hb : g.zeroB c ≠ 0) :
    (L*(g.zeroB c)^2) • g.oddOp c R 0 ≠ 0 := by
  intro he
  have h := g.core_even_odd_independent c R hR 0 (L*(g.zeroB c)^2) (by simpa using he)
  exact mul_ne_zero hL (pow_ne_zero _ hb) h.2

end M15.Normalized.ComplexGeometry.LogGeometry
