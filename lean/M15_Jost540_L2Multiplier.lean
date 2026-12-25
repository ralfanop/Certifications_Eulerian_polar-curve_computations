import M15_Jost540_PotentialBound
import Mathlib.MeasureTheory.Function.L2Space

/-! Bounded multiplication on the genuine real L² quotient, including symmetry and the
potential contribution to the quadratic form. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace
namespace M15.ClosedForm

abbrev H := Lp ℝ 2 (volume : Measure ℝ)

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)
include hV hC

theorem mul_memLp (f : H) : MemLp (fun x => V x * f x) 2 volume := by
  apply (Lp.memLp f).of_le_mul (c := C)
  · exact hV.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs (V x)]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def mulLp (f : H) : H := (mul_memLp V C hV hC f).toLp (fun x => V x * f x)

theorem mulLp_ae (f : H) :
    mulLp V C hV hC f =ᵐ[volume] fun x => V x * f x :=
  (mul_memLp V C hV hC f).coeFn_toLp

theorem mulLp_norm (f : H) : ‖mulLp V C hV hC f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLp_ae V C hV hC f] with x hx
  rw [hx,norm_mul,Real.norm_eq_abs (V x)]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def mulLinear : H →ₗ[ℝ] H where
  toFun := mulLp V C hV hC
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mulLp_ae V C hV hC (f+g),mulLp_ae V C hV hC f,
      mulLp_ae V C hV hC g,Lp.coeFn_add f g,
      Lp.coeFn_add (mulLp V C hV hC f) (mulLp V C hV hC g)] with x hfg hf hg hsum hsum'
    change _ = _ at hfg hf hg
    simp only [Pi.add_apply] at hsum hsum'
    rw [hfg,hsum,hsum',hf,hg,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mulLp_ae V C hV hC (c • f),mulLp_ae V C hV hC f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (mulLp V C hV hC f)] with x hcf hf hsm hsm'
    simp only [Pi.smul_apply,smul_eq_mul] at hsm hsm'
    change (mulLp V C hV hC (c • f)) x = (c • mulLp V C hV hC f) x
    rw [hcf,hsm,hsm',hf]
    ring

def multiplier : H →L[ℝ] H :=
  (mulLinear V C hV hC).mkContinuous C (mulLp_norm V C hV hC)

theorem multiplier_ae (f : H) :
    multiplier V C hV hC f =ᵐ[volume] fun x => V x * f x :=
  mulLp_ae V C hV hC f

theorem multiplier_bound (f : H) : ‖multiplier V C hV hC f‖ ≤ C * ‖f‖ :=
  mulLp_norm V C hV hC f

theorem multiplier_inner (f g : H) :
    ⟪f, multiplier V C hV hC g⟫_ℝ = ∫ x, f x * (V x * g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae V C hV hC g] with x hx
  simp only [RCLike.inner_apply',RCLike.conj_to_real]
  rw [hx]

theorem multiplier_symm (f g : H) :
    ⟪f, multiplier V C hV hC g⟫_ℝ = ⟪multiplier V C hV hC f, g⟫_ℝ := by
  rw [multiplier_inner V C hV hC,real_inner_comm g (multiplier V C hV hC f),
    multiplier_inner V C hV hC]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

theorem multiplier_inner_abs (f : H) :
    |⟪f,multiplier V C hV hC f⟫_ℝ| ≤ C * ‖f‖^2 := by
  calc
    |⟪f,multiplier V C hV hC f⟫_ℝ| = ‖⟪f,multiplier V C hV hC f⟫_ℝ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖multiplier V C hV hC f‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖ * (C * ‖f‖) := mul_le_mul_of_nonneg_left (multiplier_bound V C hV hC f) (norm_nonneg _)
    _ = _ := by ring

theorem multiplier_inner_nonneg (hV0 : ∀ x, 0 ≤ V x) (f : H) :
    0 ≤ ⟪f,multiplier V C hV hC f⟫_ℝ := by
  rw [multiplier_inner V C hV hC]
  apply integral_nonneg
  intro x
  change 0 ≤ f x * (V x * f x)
  nlinarith [mul_nonneg (hV0 x) (sq_nonneg (f x))]

omit hV in
theorem multiplier_bound_nonneg : 0 ≤ C := (abs_nonneg _).trans (hC 0)

end M15.ClosedForm
