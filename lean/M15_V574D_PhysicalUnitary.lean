import M15_Jost574_GeneralPhysicalMinors
import M15_Jost540_PhysicalUnitary

/-! A genuine unitary identification of the physical weighted L² space
with its rescaled profile space.  The normalization is sqrt(q). -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric.General

variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "P" => dilatedProfile base q hq
local notation "ν" => base.measure
local notation "μ" => Profile.measure (dilatedProfile base q hq)
local notation "H" => Ltwo μ
local notation "H₀" => Ltwo ν
local notation "massc" => ENNReal.ofReal q⁻¹
local notation "a" => (Real.sqrt q : ℂ)

theorem generalFrequencyDilation_inv_preserving :
    MeasurePreserving (frequencyDilation q hq).symm (massc • ν) μ :=
  MeasurePreserving.symm _ (general_frequencyDilation_preserving base q hq)

include hq in
theorem generalFrequencyMeasure_rescale : ENNReal.ofReal q • (massc • ν) = ν := by
  rw [smul_smul,← ENNReal.ofReal_mul hq.le,mul_inv_cancel₀ hq.ne',ENNReal.ofReal_one,one_smul]

def generalDilationMemLp (f : H₀) : MemLp (fun s => a*f (s/q)) 2 μ := by
  have h := ((Lp.memLp f).smul_measure (c := massc) ENNReal.ofReal_ne_top).comp_measurePreserving
    (general_frequencyDilation_preserving base q hq)
  have hs := h.const_smul a
  simpa only [Function.comp_def,Pi.smul_apply,smul_eq_mul,frequencyDilation_apply] using hs

def generalDilationLinear : H₀ →ₗ[ℂ] H where
  toFun f := (generalDilationMemLp base q hq f).toLp _
  map_add' f g := by
    apply Lp.ext
    have ha := (general_frequencyDilation_preserving base q hq).quasiMeasurePreserving.ae (Measure.ae_smul_measure (Lp.coeFn_add f g) massc)
    filter_upwards [(generalDilationMemLp base q hq (f+g)).coeFn_toLp,
      (generalDilationMemLp base q hq f).coeFn_toLp,(generalDilationMemLp base q hq g).coeFn_toLp,ha,
      Lp.coeFn_add ((generalDilationMemLp base q hq f).toLp _) ((generalDilationMemLp base q hq g).toLp _)] with s hs hf hg hab hadd
    rw [hs,hadd]
    simp only [Pi.add_apply,hf,hg]
    change (f+g) (frequencyDilation q hq s) = _ at hab
    rw [frequencyDilation_apply] at hab
    rw [hab]
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    apply Lp.ext
    have hs := (general_frequencyDilation_preserving base q hq).quasiMeasurePreserving.ae (Measure.ae_smul_measure (Lp.coeFn_smul r f) massc)
    filter_upwards [(generalDilationMemLp base q hq (r • f)).coeFn_toLp,
      (generalDilationMemLp base q hq f).coeFn_toLp,hs,
      Lp.coeFn_smul r ((generalDilationMemLp base q hq f).toLp _)] with s h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4]
    simp only [Pi.smul_apply,smul_eq_mul,h2]
    change (r • f) (frequencyDilation q hq s) = _ at h3
    rw [frequencyDilation_apply] at h3
    rw [h3]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem generalDilationLinear_ae (f : H₀) :
    (fun s => generalDilationLinear base q hq f s) =ᵐ[μ] fun s => a*f (s/q) :=
  (generalDilationMemLp base q hq f).coeFn_toLp

theorem generalDilationLinear_norm_sq (f : H₀) : ‖generalDilationLinear base q hq f‖^2 = ‖f‖^2 := by
  rw [ltwo_norm_sq,ltwo_norm_sq]
  calc
    _ = ∫ s, ‖a*f (frequencyDilation q hq s)‖^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [generalDilationLinear_ae base q hq f] with s hs
      rw [hs,frequencyDilation_apply]
    _ = ∫ y, ‖a*f y‖^2 ∂massc • ν :=
      (general_frequencyDilation_preserving base q hq).integral_comp' (fun y => ‖a*f y‖^2)
    _ = _ := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le),smul_eq_mul]
      simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg q),
        Real.sq_sqrt hq.le]
      rw [integral_const_mul,← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul]

def generalDilationIsometry : H₀ →ₗᵢ[ℂ] H where
  toLinearMap := generalDilationLinear base q hq
  norm_map' f := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (generalDilationLinear_norm_sq base q hq f).le |>.antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (generalDilationLinear_norm_sq base q hq f).ge)

def generalInverseDilationMemLp (g : H) : MemLp (fun x => a⁻¹*g (q*x)) 2 ν := by
  have h := (Lp.memLp g).comp_measurePreserving (generalFrequencyDilation_inv_preserving base q hq)
  have h' := h.smul_measure (c := ENNReal.ofReal q) ENNReal.ofReal_ne_top
  rw [generalFrequencyMeasure_rescale base q hq] at h'
  simpa only [Function.comp_def,Pi.smul_apply,smul_eq_mul,frequencyDilation_symm_apply]
    using h'.const_smul a⁻¹

theorem generalDilationIsometry_surjective : Function.Surjective (generalDilationIsometry base q hq) := by
  intro g
  let f := (generalInverseDilationMemLp base q hq g).toLp _
  refine ⟨f,?_⟩
  apply Lp.ext
  have hff : (fun x => f x) =ᵐ[ν] fun x => a⁻¹*g (q*x) :=
    (generalInverseDilationMemLp base q hq g).coeFn_toLp
  have hff' := Measure.ae_smul_measure hff massc
  have hh := (general_frequencyDilation_preserving base q hq).quasiMeasurePreserving.ae hff'
  filter_upwards [generalDilationLinear_ae base q hq f,hh] with s hs hf
  change generalDilationLinear base q hq f s = g s
  rw [hs]
  change f (frequencyDilation q hq s) = _ at hf
  rw [frequencyDilation_apply] at hf
  rw [hf, mul_comm q (s/q),div_mul_cancel₀ _ hq.ne',← mul_assoc,
    mul_inv_cancel₀ (dilation_sqrt_ne q hq),one_mul]

def generalFrequencyUnitary : H₀ ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (generalDilationIsometry base q hq) (generalDilationIsometry_surjective base q hq)

theorem generalFrequencyUnitary_ae (f : H₀) :
    (fun s => generalFrequencyUnitary base q hq f s) =ᵐ[μ] fun s => a*f (s/q) :=
  generalDilationLinear_ae base q hq f

theorem generalFrequencyUnitary_norm (f : H₀) : ‖generalFrequencyUnitary base q hq f‖ = ‖f‖ :=
  (generalFrequencyUnitary base q hq).norm_map f

theorem generalFrequencyUnitary_inner (f g : H₀) :
    ⟪generalFrequencyUnitary base q hq f, generalFrequencyUnitary base q hq g⟫_ℂ = ⟪f,g⟫_ℂ :=
  (generalFrequencyUnitary base q hq).inner_map_map f g

end M15.Jost522.Fredholm.Parametric.General
