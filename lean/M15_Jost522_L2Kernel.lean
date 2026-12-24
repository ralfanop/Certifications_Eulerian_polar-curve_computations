import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.l2Space
import M15_Jost522_HSProduct

/-! Actual bounded integral maps between complex L² spaces, with a
Bessel estimate for their Hilbert--Schmidt sums. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

abbrev Ltwo {α : Type*} [MeasurableSpace α] (μ : Measure α) := Lp ℂ 2 μ

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν]

theorem ltwo_norm_sq (f : Ltwo μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all _ fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

structure L2Kernel (μ : Measure α) (ν : Measure β) where
  k : α → β → ℂ
  measurable_k : StronglyMeasurable (fun xy : α × β => k xy.1 xy.2)
  row_mem : ∀ x, MemLp (fun y => conj (k x y)) 2 ν
  mass_mem : MemLp (fun x => ‖(row_mem x).toLp (fun y => conj (k x y))‖) 2 μ

theorem row_norm_sq {f : β → ℂ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖^2 = ∫ y, ‖f y‖^2 ∂ν := by
  rw [ltwo_norm_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]

-- Construction from actual square-integrability of the pointwise kernel.
def L2Kernel.ofSquareIntegral (k : α → β → ℂ)
    (hk : StronglyMeasurable (fun xy : α × β => k xy.1 xy.2))
    (hr : ∀ x, Integrable (fun y => ‖k x y‖^2) ν)
    (hm : Integrable (fun x => ∫ y, ‖k x y‖^2 ∂ν) μ) :
    L2Kernel μ ν := by
  have hs (x : α) : StronglyMeasurable (fun y => k x y) :=
    hk.comp_measurable (measurable_const.prodMk measurable_id)
  have hrow (x : α) : MemLp (fun y => conj (k x y)) 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
    · exact (Complex.continuous_conj.comp_stronglyMeasurable (hs x)).aestronglyMeasurable
    · simpa only [Complex.norm_conj] using hr x
  refine ⟨k,hk,hrow,?_⟩
  have he (x : α) : ‖(hrow x).toLp (fun y => conj (k x y))‖^2 =
      ∫ y, ‖k x y‖^2 ∂ν := by
    rw [row_norm_sq]
    simp only [Complex.norm_conj]
  have hsqrt : (fun x => ‖(hrow x).toLp (fun y => conj (k x y))‖) =
      fun x => Real.sqrt (∫ y, ‖k x y‖^2 ∂ν) := by
    funext x
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  apply (memLp_two_iff_integrable_sq ?_).2
  · simpa only [he] using hm
  · rw [hsqrt]
    exact (Real.continuous_sqrt.comp_stronglyMeasurable
      ((hk.norm.pow 2).integral_prod_right')).aestronglyMeasurable

namespace L2Kernel
variable (K : L2Kernel μ ν)

def row (x : α) : Ltwo ν := (K.row_mem x).toLp (fun y => conj (K.k x y))

def raw (f : Ltwo ν) (x : α) : ℂ := ⟪K.row x, f⟫_ℂ

theorem raw_integral (f : Ltwo ν) (x : α) :
    K.raw f x = ∫ y, K.k x y * f y ∂ν := by
  unfold raw
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(K.row_mem x).coeFn_toLp] with y hy
  change K.row x y = conj (K.k x y) at hy
  rw [RCLike.inner_apply, hy]
  simp [mul_comm]

theorem raw_meas (f : Ltwo ν) : StronglyMeasurable (K.raw f) := by
  rw [show K.raw f = (fun x => ∫ y, K.k x y * f y ∂ν) from funext (K.raw_integral f)]
  exact (K.measurable_k.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).integral_prod_right'

theorem raw_bound (f : Ltwo ν) (x : α) :
    ‖K.raw f x‖ ≤ ‖K.row x‖ * ‖f‖ := norm_inner_le_norm _ _

theorem raw_mem (f : Ltwo ν) : MemLp (K.raw f) 2 μ := by
  refine (K.mass_mem.const_mul ‖f‖).mono' (K.raw_meas f).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simpa [mul_comm, row] using K.raw_bound f x

def mapL : Ltwo ν →ₗ[ℂ] Ltwo μ where
  toFun f := (K.raw_mem f).toLp (K.raw f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(K.raw_mem (f+g)).coeFn_toLp,
      (K.raw_mem f).coeFn_toLp, (K.raw_mem g).coeFn_toLp,
      Lp.coeFn_add ((K.raw_mem f).toLp (K.raw f)) ((K.raw_mem g).toLp (K.raw g))]
      with x hfg hf hg hsum
    simp only [Pi.add_apply] at hsum
    rw [hfg,hsum,hf,hg]
    exact inner_add_right _ _ _
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [(K.raw_mem (z • f)).coeFn_toLp, (K.raw_mem f).coeFn_toLp,
      Lp.coeFn_smul z ((K.raw_mem f).toLp (K.raw f))]
      with x hzf hf hsm
    simp only [Pi.smul_apply, RingHom.id_apply] at hsm ⊢
    rw [hzf,hsm,hf]
    exact inner_smul_right _ _ _

def massNorm : ℝ := (eLpNorm (fun x => ‖K.row x‖) 2 μ).toReal

theorem mapL_bound (f : Ltwo ν) : ‖K.mapL f‖ ≤ K.massNorm * ‖f‖ := by
  change ‖(K.raw_mem f).toLp (K.raw f)‖ ≤ _
  rw [Lp.norm_toLp, massNorm, mul_comm]
  have h : eLpNorm (K.raw f) 2 μ ≤ eLpNorm (‖f‖ • (fun x => ‖K.row x‖)) 2 μ :=
    eLpNorm_mono_ae (ae_of_all _ fun x => by
      simpa [Real.norm_of_nonneg, norm_nonneg, mul_comm] using K.raw_bound f x)
  rw [eLpNorm_const_smul] at h
  have hfin : eLpNorm (fun x => ‖K.row x‖) 2 μ ≠ ∞ := K.mass_mem.2.ne
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by rw [enorm_eq_nnnorm]; exact ENNReal.coe_ne_top) hfin) h).trans_eq ?_
  rw [ENNReal.toReal_mul]
  rw [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg (norm_nonneg f)]

def operator : Ltwo ν →L[ℂ] Ltwo μ :=
  K.mapL.mkContinuous K.massNorm K.mapL_bound

theorem operator_ae (f : Ltwo ν) :
    (fun x => K.operator f x) =ᵐ[μ] fun x => ∫ y, K.k x y * f y ∂ν := by
  have h := (K.raw_mem f).coeFn_toLp
  exact h.trans (ae_of_all _ fun x => K.raw_integral f x)

theorem operator_raw_ae (f : Ltwo ν) :
    (fun x => K.operator f x) =ᵐ[μ] K.raw f := (K.raw_mem f).coeFn_toLp

theorem operator_hs {ι : Type*} (b : ι → Ltwo ν) (hb : Orthonormal ℂ b) :
    Summable (fun n => ‖K.operator (b n)‖^2) := by
  apply summable_of_sum_le (fun n => sq_nonneg _)
    (c := ∫ x, ‖K.row x‖^2 ∂μ)
  intro s
  have hi (n : ι) : Integrable (fun x => ‖K.raw (b n) x‖^2) μ :=
    (K.raw_mem (b n)).integrable_norm_pow (p := 2) (by decide)
  have he (n : ι) : ‖K.operator (b n)‖^2 = ∫ x, ‖K.raw (b n) x‖^2 ∂μ := by
    rw [ltwo_norm_sq]
    apply integral_congr_ae
    filter_upwards [K.operator_raw_ae (b n)] with x hx
    rw [hx]
  simp_rw [he]
  rw [← integral_finset_sum s (fun n _ => hi n)]
  have hr : Integrable (fun x => ‖K.row x‖^2) μ := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using K.mass_mem.integrable_norm_pow (p := 2) (by decide)
  apply integral_mono (integrable_finset_sum s (fun n _ => hi n)) hr
  intro x
  have hh := hb.sum_inner_products_le (s := s) (K.row x)
  simpa [raw, norm_inner_symm] using hh

end L2Kernel
end M15.Jost522.Fredholm
