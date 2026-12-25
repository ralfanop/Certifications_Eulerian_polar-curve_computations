import M15_Jost540_StaticWeights
import M15_Jost522_HSTraceKernel
import M15_Jost522_NuclearAlgebra
import M15_Jost522_TraceCyclic

/-! The actual positive trace-class static Birman–Schwinger operator.
No artificial identification with the positive-frequency kernel. -/
noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Eulerian

local notation "θ" => staticBaseMeasure
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "G" => Ltwo θ

instance : SigmaFinite staticMassMeasure := by
  unfold staticMassMeasure
  infer_instance

theorem staticDiagonal_bound (x : ℝ) (hx : 0 ≤ x) :
    staticJ x * staticMassDensity x ≤ 4*(staticC^2)⁻¹*q x := by
  have h1 := mul_le_mul (staticJ_crude_bound x hx) (staticMassDensity_bound x)
    (staticMassDensity_nonneg x) (by positivity)
  have hr := static_radius_upper x hx
  have he : (staticC^2)⁻¹*(1+x)⁻¹*(4*r x*q x) ≤ 4*(staticC^2)⁻¹*q x := by
    have hr' : (1+x)⁻¹*r x ≤ 1 := by
      rw [inv_mul_eq_div]
      exact (div_le_one (by positivity)).mpr hr
    calc
      _ = (4*(staticC^2)⁻¹*q x)*((1+x)⁻¹*r x) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by positivity) (q_pos x).le) hr'
  exact h1.trans he

theorem staticDiagonal_density_integrable :
    IntegrableOn (fun x => staticJ x*staticMassDensity x) (Ici 0) := by
  refine ((q_integrable.const_mul (4*(staticC^2)⁻¹)).integrableOn).mono'
    (staticJ_meas.stronglyMeasurable.mul staticMassDensity_cont.stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (staticJ_nonneg x) (staticMassDensity_nonneg x))]
  exact staticDiagonal_bound x hx

theorem staticDiagonal_integrable : Integrable staticJ ω := by
  unfold staticMassMeasure
  rw [integrable_withDensity_iff_integrable_smul' (staticMassDensity_cont.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (staticMassDensity_nonneg _),smul_eq_mul,mul_comm] using
    staticDiagonal_density_integrable

def staticFactor (x y : ℝ) : ℂ := if x ≤ y then 1 else 0

theorem staticFactor_meas : StronglyMeasurable (fun xy : ℝ × ℝ => staticFactor xy.1 xy.2) := by
  exact stronglyMeasurable_const.indicator (measurableSet_le measurable_fst measurable_snd)

theorem staticFactor_row (x : ℝ) :
    Integrable (fun y => ‖staticFactor x y‖^2) θ := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((staticFactor_meas.comp_measurable (measurable_const.prodMk measurable_id)).norm.pow 2).aestronglyMeasurable
  · exact ae_of_all _ fun y => by by_cases h : x ≤ y <;> simp [staticFactor,h]

theorem staticFactor_row_integral (x : ℝ) :
    (∫ y, ‖staticFactor x y‖^2 ∂θ) = staticJ x := by
  rw [show (fun y => ‖staticFactor x y‖^2) = (Ici x).indicator (fun _ => (1:ℝ)) by
    funext y; by_cases h : x ≤ y <;> simp [staticFactor,h,indicator]]
  rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul,mul_one]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rfl

def staticFactorKernel : L2Kernel ω θ :=
  L2Kernel.ofSquareIntegral staticFactor staticFactor_meas staticFactor_row (by
    simp_rw [staticFactor_row_integral]
    exact staticDiagonal_integrable)

def staticOp : H →L[ℂ] H := staticFactorKernel.operator.comp staticFactorKernel.operator.adjoint

theorem staticOp_nuclear : M15.Fredholm.Nuclear staticOp := by
  by_cases hn : Nontrivial H
  · letI := hn
    obtain ⟨ι,b,hb⟩ := exists_hilbertBasis ℂ G
    have hs := staticFactorKernel.operator_hs b b.orthonormal
    obtain ⟨N,hN⟩ := hs_adjoint_product_nuclear b _ _ hs hs
    rw [staticOp,← hN]
    exact N.astra_nuclear
  · letI : Subsingleton H := not_nontrivial_iff_subsingleton.mp hn
    have he : staticOp = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      exact Subsingleton.elim _ _
    rw [he]
    exact M15.Fredholm.Nuclear.zero'

theorem staticOp_selfAdjoint : staticOp.adjoint = staticOp := by
  unfold staticOp
  rw [adjoint_comp,adjoint_adjoint]

theorem staticOp_quadratic (f : H) :
    ⟪f,staticOp f⟫_ℂ = (‖staticFactorKernel.operator.adjoint f‖^2 : ℝ) := by
  unfold staticOp
  rw [comp_apply,← adjoint_inner_left,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem staticOp_positive (f : H) : 0 ≤ (⟪f,staticOp f⟫_ℂ).re := by
  rw [staticOp_quadratic,Complex.ofReal_re]
  positivity

theorem staticFactor_pair (x y : ℝ) :
    (∫ s, staticFactor x s * conj (staticFactor y s) ∂θ) = (staticJ (max x y):ℂ) := by
  have he : (fun s => staticFactor x s*conj (staticFactor y s)) =
      (Ici (max x y)).indicator (fun _ => (1:ℂ)) := by
    funext s
    by_cases hx : x ≤ s <;> by_cases hy : y ≤ s <;>
      simp [staticFactor,hx,hy,max_le_iff,indicator]
  rw [he,integral_indicator measurableSet_Ici,integral_const,Complex.real_smul,mul_one]
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rfl

theorem staticOp_kernel (f : H) :
    (fun x => staticOp f x) =ᵐ[ω] fun x => ∫ y, (staticJ (max x y):ℂ)*f y ∂ω := by
  let A := staticFactorKernel
  filter_upwards [A.operator_raw_ae (A.operator.adjoint f)] with x hx
  change staticOp f x = A.raw (A.operator.adjoint f) x at hx
  rw [hx,L2Kernel.raw,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.operator_ae (A.row x)] with y hy
  rw [RCLike.inner_apply,hy]
  have hrow : (fun s => A.row x s) =ᵐ[θ] fun s => conj (staticFactor x s) :=
    (A.row_mem x).coeFn_toLp
  have hi : (∫ s, A.k y s * A.row x s ∂θ) =
      ∫ s, staticFactor y s * conj (staticFactor x s) ∂θ := by
    apply integral_congr_ae
    filter_upwards [hrow] with s hs
    rw [hs]
    rfl
  change f y * conj (∫ s, A.k y s * A.row x s ∂θ) = _
  rw [hi,staticFactor_pair,max_comm,Complex.conj_ofReal,mul_comm]

end M15.Jost522.Fredholm.Eulerian
