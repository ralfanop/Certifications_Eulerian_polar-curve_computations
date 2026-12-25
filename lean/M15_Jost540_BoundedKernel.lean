import M15_Jost522_HSTraceKernel

/-! Composition of genuine bounded integral kernels on a finite measure
space. In particular the result applies to every power, not just finitely
many powers of the outgoing Eulerian operator. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

structure BoundedKernel where
  k : ℝ → ℝ → ℂ
  measurable_k : StronglyMeasurable (fun xy : ℝ × ℝ => k xy.1 xy.2)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ x y, ‖k x y‖ ≤ bound

namespace BoundedKernel
variable (K L : BoundedKernel) (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem row_meas (x : ℝ) : StronglyMeasurable (K.k x) :=
  K.measurable_k.comp_measurable (measurable_const.prodMk measurable_id)

theorem col_meas (y : ℝ) : StronglyMeasurable (fun x => K.k x y) :=
  K.measurable_k.comp_measurable (measurable_id.prodMk measurable_const)

theorem integrable_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℂ) (hf : StronglyMeasurable f) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)

theorem norm_integral_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℂ) (hf : StronglyMeasurable f) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) : ‖∫ x, f x ∂μ‖ ≤ μ.real univ * B := by
  refine (norm_integral_le_integral_norm f).trans ?_
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono (integrable_bounded μ f hf B hB).norm (integrable_const B) hB

def toL2 : L2Kernel ν ν := by
  apply L2Kernel.ofSquareIntegral K.k K.measurable_k
  · intro x
    refine (integrable_const (K.bound^2)).mono' ((K.row_meas x).norm.pow 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_le x y) 2
  · have hmeas := (K.measurable_k.norm.pow 2).integral_prod_right' (ν := ν)
    refine (integrable_const (ν.real univ*K.bound^2)).mono' hmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← smul_eq_mul, ← integral_const]
    apply integral_mono
    · refine (integrable_const (K.bound^2)).mono' ((K.row_meas x).norm.pow 2).aestronglyMeasurable ?_
      exact ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_le x y) 2
    · exact integrable_const _
    · exact fun y => pow_le_pow_left₀ (norm_nonneg _) (K.norm_le x y) 2

abbrev op : Ltwo ν →L[ℂ] Ltwo ν := (K.toL2 ν).operator

def compose : BoundedKernel where
  k x y := ∫ z, K.k x z * L.k z y ∂ν
  measurable_k := by
    have h : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
        K.k p.1.1 p.2 * L.k p.2 p.1.2) :=
      (K.measurable_k.comp_measurable
        ((measurable_fst.fst).prodMk measurable_snd)).mul
      (L.measurable_k.comp_measurable
        (measurable_snd.prodMk measurable_fst.snd))
    exact h.integral_prod_right'
  bound := ν.real univ * (K.bound * L.bound)
  bound_nonneg := mul_nonneg ENNReal.toReal_nonneg (mul_nonneg K.bound_nonneg L.bound_nonneg)
  norm_le x y := norm_integral_bound ν _ ((K.row_meas x).mul (L.col_meas y)) _
    (fun z => by change ‖K.k x z * L.k z y‖ ≤ _; rw [norm_mul]; exact mul_le_mul (K.norm_le x z) (L.norm_le z y) (norm_nonneg _) K.bound_nonneg)

theorem compose_op : (K.compose L ν).op ν = K.op ν * L.op ν := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [((K.compose L ν).toL2 ν).operator_ae f,
    (K.toL2 ν).operator_ae (L.op ν f)] with x hx hy
  change (K.compose L ν).op ν f x = K.op ν (L.op ν f) x
  rw [hx, hy]
  change (∫ y, (∫ z, K.k x z * L.k z y ∂ν) * f y ∂ν) =
    ∫ z, K.k x z * L.op ν f z ∂ν
  have hf : Integrable (fun y => f y) ν := (Lp.memLp f).integrable (by norm_num)
  let g : ℝ → ℝ → ℂ := fun y z => K.k x z * L.k z y * f y
  have hm : StronglyMeasurable (Function.uncurry g) := by
    exact (((K.row_meas x).comp_measurable measurable_snd).mul
      (L.measurable_k.comp_measurable (measurable_snd.prodMk measurable_fst))).mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_fst)
  have hg : Integrable (Function.uncurry g) (ν.prod ν) := by
    refine ((hf.norm.mul_prod (integrable_const (K.bound*L.bound) : Integrable (fun _ : ℝ => K.bound*L.bound) ν))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖K.k x p.2 * L.k p.2 p.1 * f p.1‖ ≤ ‖f p.1‖ * (K.bound*L.bound)
    rw [norm_mul,norm_mul,mul_comm ‖f p.1‖]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (K.norm_le x p.2) (L.norm_le p.2 p.1) (norm_nonneg _) K.bound_nonneg) (norm_nonneg _)
  calc
    _ = ∫ y, ∫ z, g y z ∂ν ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => (integral_mul_const (f y) _).symm
    _ = ∫ z, ∫ y, g y z ∂ν ∂ν := integral_integral_swap hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(L.toL2 ν).operator_ae f] with z hz
      change L.op ν f z = ∫ y, L.k z y * f y ∂ν at hz
      rw [hz, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by dsimp [g]; ring

def starKernel : BoundedKernel where
  k x y := conj (K.k y x)
  measurable_k := Complex.continuous_conj.comp_stronglyMeasurable
    (K.measurable_k.comp_measurable (measurable_snd.prodMk measurable_fst))
  bound := K.bound
  bound_nonneg := K.bound_nonneg
  norm_le x y := by simpa only [Complex.norm_conj] using K.norm_le y x

theorem starKernel_op : (K.starKernel).op ν = (K.op ν).adjoint := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [adjoint_inner_left]
  rw [L2.inner_def,L2.inner_def]
  let h : ℝ → ℝ → ℂ := fun x y => conj (f x) * K.k x y * g y
  have hf : Integrable (fun x => f x) ν := (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable (fun y => g y) ν := (Lp.memLp g).integrable (by norm_num)
  have hm : StronglyMeasurable (Function.uncurry h) :=
    (((Complex.continuous_conj.comp_stronglyMeasurable (Lp.stronglyMeasurable f)).comp_measurable measurable_fst).mul
      K.measurable_k).mul ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)
  have hi : Integrable (Function.uncurry h) (ν.prod ν) := by
    refine ((hf.norm.const_mul K.bound).mul_prod hg.norm).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖conj (f p.1) * K.k p.1 p.2 * g p.2‖ ≤ K.bound * ‖f p.1‖ * ‖g p.2‖
    rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm K.bound]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (K.norm_le p.1 p.2) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ∫ y, ∫ x, h x y ∂ν ∂ν := by
      apply integral_congr_ae
      filter_upwards [(K.starKernel.toL2 ν).operator_ae f] with y hy
      rw [RCLike.inner_apply,hy]
      change g y * conj (∫ x, conj (K.k x y) * f x ∂ν) = _
      rw [← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [map_mul,Complex.conj_conj,h]; ring
    _ = ∫ x, ∫ y, h x y ∂ν ∂ν := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(K.toL2 ν).operator_ae g] with x hx
      rw [RCLike.inner_apply,hx]
      change (∫ y, h x y ∂ν) = (∫ y, K.k x y * g y ∂ν) * conj (f x)
      rw [mul_comm,← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by dsimp [h]; ring

end BoundedKernel
end M15.Jost522.Fredholm
