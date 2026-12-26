import M15_V590Q_OperatorThresholdAudit
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
set_option maxHeartbeats 550000
open Set Filter Topology Complex MeasureTheory
open scoped ENNReal
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm physicalPotential coupling_integral_density)

def b (y : ℝ) := 1+|y|

theorem b_pos (y : ℝ) : 0 < b y := by unfold b; positivity
theorem b_ge (y : ℝ) : 1 ≤ b y := by unfold b; linarith [abs_nonneg y]
theorem b_cont : Continuous b := continuous_const.add _root_.continuous_abs
theorem distance_le_b (x y : ℝ) : gapDistance 0 x y ≤ b y := by
  simpa [burden,b] using gapDistance_le 0 x y

theorem inverse_square_integrable : Integrable (fun y : ℝ => 1/(b y)^2) := by
  have h := integrable_one_add_norm (μ:=volume) (E:=ℝ) (r:=2) (by norm_num)
  convert h using 1
  funext x
  rw [Real.norm_eq_abs,Real.rpow_neg (by positivity),Real.rpow_two,b,one_div]

theorem density_secondMoment (base : Profile) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ y, base.density y ≤ C/(b y)^4) :
    Integrable (fun y => (b y)^2) base.measure := by
  apply (integrable_withDensity_iff_integrable_smul' base.density_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  apply (inverse_square_integrable.const_mul C).mono'
  · exact (base.density_meas.ennreal_ofReal.ennreal_toReal.stronglyMeasurable.smul (b_cont.pow 2).stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [] with y
    change ‖(ENNReal.ofReal (base.density y)).toReal • b y ^ 2‖ ≤ C * (1 / b y ^ 2)
    have hp : 0 ≤ base.density y := (base.density_pos y).le
    rw [ENNReal.toReal_ofReal hp,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
    calc
      _ ≤ (C/(b y)^4)*(b y)^2 := mul_le_mul_of_nonneg_right (h y) (sq_nonneg _)
      _ = C*(1/(b y)^2) := by field_simp [(b_pos y).ne']; ring

def moment2 (base : Profile) : Measure ℝ :=
  base.measure.withDensity fun y => ENNReal.ofReal ((b y)^2)

theorem moment2_finite (base : Profile) (h : Integrable (fun y => (b y)^2) base.measure) :
    IsFiniteMeasure (moment2 base) :=
  isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

theorem moment2_integral (base : Profile) (f : ℝ → ℂ) :
    (∫ y, f y ∂moment2 base) = ∫ y, ((b y:ℂ)^2)*f y ∂base.measure := by
  unfold moment2
  rw [integral_withDensity_eq_integral_toReal_smul ((b_cont.pow 2).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (ENNReal.ofReal (b y ^ 2)).toReal • f y = _
    rw [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow]

def kernel2Fun (q : ℂ) (x y : ℝ) : ℂ := gap q (gapDistance 0 x y)/((b y:ℂ)^2)

theorem b_complex_ne (y : ℝ) : (b y:ℂ) ≠ 0 := by exact_mod_cast (b_pos y).ne'

theorem kernel2Fun_cont (q : ℂ) : Continuous (fun xy : ℝ×ℝ => kernel2Fun q xy.1 xy.2) := by
  unfold kernel2Fun
  apply (gap_cont.comp (continuous_const.prodMk (by fun_prop))).div
  · exact (Complex.continuous_ofReal.comp (b_cont.comp continuous_snd)).pow 2
  · exact fun p => pow_ne_zero 2 (b_complex_ne p.2)

theorem kernel2Fun_bound {q : ℂ} (hq : 0 ≤ q.im) (x y : ℝ) : ‖kernel2Fun q x y‖ ≤ 1 := by
  rw [kernel2Fun,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (b_pos y).le]
  apply (div_le_one (pow_pos (b_pos y) 2 : 0 < b y^2)).mpr
  exact ((gap_norm hq (le_max_right _ _)).trans (distance_le_b x y)).trans (by nlinarith [b_ge y])

theorem kernel2Fun_below (q : ℂ) {x y : ℝ} (hy : y ≤ x) : kernel2Fun q x y=0 := by
  have hh : y-max 0 x ≤ 0 := sub_nonpos.mpr (hy.trans (le_max_right _ _))
  simp [kernel2Fun,gapDistance,max_eq_right hh,gap_zero_distance]

def kernel2 (q : ℂ) (hq : 0 ≤ q.im) : OrderedKernel :=
  ⟨kernel2Fun q,kernel2Fun_cont q,kernel2Fun_bound hq,fun h => kernel2Fun_below q h⟩

theorem kernel2_integral (base : Profile) (σ : ℝ) (c q : ℂ) (hq : 0 ≤ q.im) (x : ℝ) (f : ℝ → ℂ) :
    (∫ y, gapKernel (kernel2 q hq) x y*couplingWeight base σ c y*f y ∂moment2 base) =
      ∫ y, gap q (gapDistance 0 x y)*physicalPotential base σ c y*f y := by
  rw [moment2_integral]
  calc
    _ = ∫ y, couplingWeight base σ c y*(gap q (gapDistance 0 x y)*f y) ∂base.measure := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change ((b y:ℂ)^2)*(kernel2Fun q x y*couplingWeight base σ c y*f y)=_
        unfold kernel2Fun
        field_simp [b_complex_ne y]
        ring
    _ = _ := by rw [coupling_integral_density]; apply integral_congr_ae; exact ae_of_all _ fun y => by unfold physicalPotential; ring

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem profile_density_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, g.generator.scatteringProfile.density y ≤ C/(b y)^4 := by
  obtain ⟨C,hC,h⟩ := g.actual_tail_upper (-1)
  refine ⟨C,hC,fun y => ?_⟩
  have he : Parametric.physicalPotential g.generator.scatteringProfile 1 (-1) y =
      (g.generator.scatteringProfile.density y:ℂ) := by
    simp [Parametric.physicalPotential,Profile.density]
  have hh := h y
  rw [he,Complex.norm_real] at hh
  change |g.generator.scatteringProfile.density y| ≤ _ at hh
  have hp : 0 ≤ g.generator.scatteringProfile.density y := (g.generator.scatteringProfile.density_pos y).le
  rw [abs_of_nonneg hp] at hh
  exact hh

theorem profile_secondMoment : Integrable (fun y => (b y)^2) g.generator.scatteringProfile.measure := by
  obtain ⟨C,hC,h⟩ := g.profile_density_tail
  exact density_secondMoment _ _ hC h

end M15.Normalized.ComplexGeometry.LogGeometry
