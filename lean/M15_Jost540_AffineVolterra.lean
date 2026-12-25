import M15_Jost540_GlobalPencil

/-! Differentiation of the actual Volterra operator and of its rank-one
functional with respect to complex coupling, with mixed trace identities. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric
open M15.Fredholm

variable (P : Profile)
local notation "H" => Ltwo P.measure
local notation "Op" => H →L[ℂ] H
local notation "V" => volterraOp P
local notation "K" => concreteVolterraKernel P

def rankFunctional (σ : ℝ) (z : ℂ) : H →L[ℂ] ℂ :=
  innerSL ℂ (dualWeight P σ z)

def rankVector : H := (Complex.I/2) • constantVector P

theorem rankFunctional_integral (σ : ℝ) (z : ℂ) (f : H) :
    rankFunctional P σ z f = ∫ y, couplingWeight P σ z y*f y ∂P.measure := by
  change ⟪dualWeight P σ z,f⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(show (fun y => dualWeight P σ z y) =ᵐ[P.measure]
      fun y => conj (couplingWeight P σ z y) from MemLp.coeFn_toLp _)] with y hy
  rw [RCLike.inner_apply,hy]
  simp [mul_comm]

theorem couplingWeight_affine (σ : ℝ) (z : ℂ) (y : ℝ) :
    couplingWeight P σ z y = couplingWeight P σ 0 y +
      z*(couplingWeight P σ 1 y - couplingWeight P σ 0 y) := by
  unfold couplingWeight
  ring

theorem couplingWeight_mul_integrable (σ : ℝ) (z : ℂ) (f : H) :
    Integrable (fun y => couplingWeight P σ z y*f y) P.measure := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  refine (hf.norm.const_mul (1+‖(σ:ℂ)*z‖)).mono'
    (((couplingWeight_cont P σ z).stronglyMeasurable.mul (Lp.stronglyMeasurable f)).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (couplingWeight_norm P σ z y) (norm_nonneg _)

theorem rankFunctional_affine (σ : ℝ) (z : ℂ) :
    rankFunctional P σ z = rankFunctional P σ 0 +
      z • (rankFunctional P σ 1-rankFunctional P σ 0) := by
  ext f
  simp only [add_apply,smul_apply,sub_apply,smul_eq_mul,rankFunctional_integral]
  have hi : Integrable (fun y => z*(couplingWeight P σ 1 y*f y-couplingWeight P σ 0 y*f y)) P.measure :=
    ((couplingWeight_mul_integrable P σ 1 f).sub (couplingWeight_mul_integrable P σ 0 f)).const_mul z
  rw [← integral_sub (couplingWeight_mul_integrable P σ 1 f) (couplingWeight_mul_integrable P σ 0 f),
    ← integral_const_mul,← integral_add (couplingWeight_mul_integrable P σ 0 f) hi]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [couplingWeight_affine P σ z y]
    ring

theorem volterraOp_integral (σ : ℝ) (z : ℂ) (f : H) :
    (fun x => V σ z f x) =ᵐ[P.measure] fun x =>
      ∫ y, gapKernel x y*couplingWeight P σ z y*f y ∂P.measure :=
  ((K σ z).toL2 P.measure).operator_ae f

theorem volterra_integrable (σ : ℝ) (z : ℂ) (f : H) (x : ℝ) :
    Integrable (fun y => gapKernel x y*couplingWeight P σ z y*f y) P.measure := by
  have hf := (Lp.memLp f).integrable (by norm_num)
  refine (hf.norm.const_mul (1+‖(σ:ℂ)*z‖)).mono'
    (((K σ z).row_meas x).mul (Lp.stronglyMeasurable f)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((K σ z).norm_le x y) (norm_nonneg _)

theorem volterraOp_affine (σ : ℝ) (z : ℂ) :
    V σ z = V σ 0 + z • (V σ 1 - V σ 0) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [volterraOp_integral P σ z f,volterraOp_integral P σ 0 f,volterraOp_integral P σ 1 f,
    Lp.coeFn_add (V σ 0 f) (z • (V σ 1 f - V σ 0 f)),
    Lp.coeFn_smul z (V σ 1 f - V σ 0 f), Lp.coeFn_sub (V σ 1 f) (V σ 0 f)] with x h h0 h1 ha hs hd
  change V σ z f x = (V σ 0 f + z • (V σ 1 f - V σ 0 f)) x
  rw [h,ha]
  simp only [Pi.add_apply,hs,Pi.smul_apply,hd,Pi.sub_apply,smul_eq_mul,h0,h1]
  have hi : Integrable (fun y => z*(gapKernel x y*couplingWeight P σ 1 y*f y-gapKernel x y*couplingWeight P σ 0 y*f y)) P.measure :=
    ((volterra_integrable P σ 1 f x).sub (volterra_integrable P σ 0 f x)).const_mul z
  rw [← integral_sub (volterra_integrable P σ 1 f x) (volterra_integrable P σ 0 f x),
    ← integral_const_mul, ← integral_add (volterra_integrable P σ 0 f x) hi]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [couplingWeight_affine P σ z y]; ring

def volterraSlope (σ : ℝ) : Op := V σ 1 - V σ 0

def functionalSlope (σ : ℝ) : H →L[ℂ] ℂ := rankFunctional P σ 1 - rankFunctional P σ 0

theorem volterraOp_deriv (σ : ℝ) (z : ℂ) :
    HasDerivAt (V σ) (volterraSlope P σ) z := by
  have he : V σ = fun w : ℂ => V σ 0 + w • volterraSlope P σ :=
    funext (volterraOp_affine P σ)
  rw [he]
  simpa only [one_smul,_root_.id] using ((hasDerivAt_id z).smul_const (volterraSlope P σ)).const_add (V σ 0)

theorem rankFunctional_deriv (σ : ℝ) (z : ℂ) :
    HasDerivAt (rankFunctional P σ) (functionalSlope P σ) z := by
  have he : rankFunctional P σ = fun w : ℂ => rankFunctional P σ 0 + w • functionalSlope P σ :=
    funext (rankFunctional_affine P σ)
  rw [he]
  simpa only [one_smul,_root_.id] using ((hasDerivAt_id z).smul_const (functionalSlope P σ)).const_add (rankFunctional P σ 0)

theorem volterra_upper (σ : ℝ) (z : ℂ) (x y : ℝ) (h : y ≤ x) :
    (K σ z).k x y = 0 := by
  change gapKernel x y*couplingWeight P σ z y = 0
  rw [gapKernel_below h,zero_mul]

theorem mixed_volterra_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (σ τ : ℝ) (z w : ℂ) (n : ℕ) :
    tr e ((V σ z)^n * V τ w) = 0 := by
  cases n with
  | zero =>
    rw [pow_zero,one_mul]
    exact concrete_volterra_first_trace P e τ w
  | succ n =>
    unfold volterraOp tr
    rw [← (K σ z).positivePower_op P.measure n,BoundedKernel.trace_product]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun x => by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun y => by
        change ((K σ z).positivePower P.measure n).k x y * (K τ w).k y x = 0
        by_cases hy : y ≤ x
        · rw [(K σ z).upper_power_zero P.measure (volterra_upper P σ z) n x y hy,zero_mul]
        · rw [volterra_upper P τ w y x (le_of_not_ge hy),mul_zero]

theorem volterraSlope_nuclear (σ : ℝ) : Nuclear (volterraSlope P σ) := by
  unfold volterraSlope
  rw [sub_eq_add_neg,← neg_one_mul]
  exact (concrete_volterra_nuclear P σ 1).add' ((concrete_volterra_nuclear P σ 0).left _)

theorem volterra_inverse_mixed_trace {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ τ : ℝ) (z w : ℂ) :
    tr e (Ring.inverse (1-V σ z)*V τ w) = 0 := by
  have hn : Nuclear (V τ w) := concrete_volterra_nuclear P τ w
  rw [summable_power_trace e _ _ (volterra_power_summable P σ z) hn]
  simp_rw [mixed_volterra_trace P e σ τ z w]
  exact tsum_zero

theorem volterra_inverse_slope_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    tr e (Ring.inverse (1-V σ z)*volterraSlope P σ) = 0 := by
  unfold volterraSlope
  rw [mul_sub]
  have h1 : Nuclear (Ring.inverse (1-V σ z)*V σ 1) :=
    (concrete_volterra_nuclear P σ 1).left _
  have h0 : Nuclear (Ring.inverse (1-V σ z)*V σ 0) :=
    (concrete_volterra_nuclear P σ 0).left _
  let Q := Ring.inverse (1-V σ z)
  change tr e (Q*V σ 1-Q*V σ 0) = 0
  rw [sub_eq_add_neg,show -(Q*V σ 0) = (-1:Op)*(Q*V σ 0) by simp,
    trace_add e h1 (h0.left _),neg_one_mul,← neg_one_smul ℂ,trace_smul,
    volterra_inverse_mixed_trace P e,volterra_inverse_mixed_trace P e,mul_zero,add_zero]

end M15.Jost522.Fredholm.Parametric
