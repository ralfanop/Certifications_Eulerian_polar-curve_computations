import M15_Jost540_ParamPhysicalKernel

/-! A genuine unitary identification of the physical weighted L² space
with its rescaled profile space.  The normalization is sqrt(q). -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric

variable (q : ℝ) (hq : 0 < q)
local notation "P" => frequencyProfile q hq
local notation "ν" => Eulerian.potential.measure
local notation "μ" => Profile.measure (frequencyProfile q hq)
local notation "H" => Ltwo μ
local notation "H₀" => Ltwo ν
local notation "massc" => ENNReal.ofReal q⁻¹
local notation "a" => (Real.sqrt q : ℂ)

include hq in
theorem dilation_sqrt_ne : a ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'

theorem frequencyDilation_symm_apply (x : ℝ) : (frequencyDilation q hq).symm x = q*x := by
  apply (frequencyDilation q hq).injective
  rw [MeasurableEquiv.apply_symm_apply,frequencyDilation_apply,mul_comm q x,mul_div_cancel_right₀ _ hq.ne']

theorem frequencyDilation_inv_preserving :
    MeasurePreserving (frequencyDilation q hq).symm (massc • ν) μ :=
  MeasurePreserving.symm _ (frequencyDilation_preserving q hq)

include hq in
theorem frequencyMeasure_rescale : ENNReal.ofReal q • (massc • ν) = ν := by
  rw [smul_smul,← ENNReal.ofReal_mul hq.le,mul_inv_cancel₀ hq.ne',ENNReal.ofReal_one,one_smul]

def dilationMemLp (f : H₀) : MemLp (fun s => a*f (s/q)) 2 μ := by
  have h := ((Lp.memLp f).smul_measure (c := massc) ENNReal.ofReal_ne_top).comp_measurePreserving
    (frequencyDilation_preserving q hq)
  have hs := h.const_smul a
  simpa only [Function.comp_def,Pi.smul_apply,smul_eq_mul,frequencyDilation_apply] using hs

def dilationLinear : H₀ →ₗ[ℂ] H where
  toFun f := (dilationMemLp q hq f).toLp _
  map_add' f g := by
    apply Lp.ext
    have ha := (frequencyDilation_preserving q hq).quasiMeasurePreserving.ae (Measure.ae_smul_measure (Lp.coeFn_add f g) massc)
    filter_upwards [(dilationMemLp q hq (f+g)).coeFn_toLp,
      (dilationMemLp q hq f).coeFn_toLp,(dilationMemLp q hq g).coeFn_toLp,ha,
      Lp.coeFn_add ((dilationMemLp q hq f).toLp _) ((dilationMemLp q hq g).toLp _)] with s hs hf hg hab hadd
    rw [hs,hadd]
    simp only [Pi.add_apply,hf,hg]
    change (f+g) (frequencyDilation q hq s) = _ at hab
    rw [frequencyDilation_apply] at hab
    rw [hab]
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    apply Lp.ext
    have hs := (frequencyDilation_preserving q hq).quasiMeasurePreserving.ae (Measure.ae_smul_measure (Lp.coeFn_smul r f) massc)
    filter_upwards [(dilationMemLp q hq (r • f)).coeFn_toLp,
      (dilationMemLp q hq f).coeFn_toLp,hs,
      Lp.coeFn_smul r ((dilationMemLp q hq f).toLp _)] with s h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4]
    simp only [Pi.smul_apply,smul_eq_mul,h2]
    change (r • f) (frequencyDilation q hq s) = _ at h3
    rw [frequencyDilation_apply] at h3
    rw [h3]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem dilationLinear_ae (f : H₀) :
    (fun s => dilationLinear q hq f s) =ᵐ[μ] fun s => a*f (s/q) :=
  (dilationMemLp q hq f).coeFn_toLp

theorem dilationLinear_norm_sq (f : H₀) : ‖dilationLinear q hq f‖^2 = ‖f‖^2 := by
  rw [ltwo_norm_sq,ltwo_norm_sq]
  calc
    _ = ∫ s, ‖a*f (frequencyDilation q hq s)‖^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [dilationLinear_ae q hq f] with s hs
      rw [hs,frequencyDilation_apply]
    _ = ∫ y, ‖a*f y‖^2 ∂massc • ν :=
      (frequencyDilation_preserving q hq).integral_comp' (fun y => ‖a*f y‖^2)
    _ = _ := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le),smul_eq_mul]
      simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg q),
        Real.sq_sqrt hq.le]
      rw [integral_const_mul,← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul]

def dilationIsometry : H₀ →ₗᵢ[ℂ] H where
  toLinearMap := dilationLinear q hq
  norm_map' f := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (dilationLinear_norm_sq q hq f).le |>.antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (dilationLinear_norm_sq q hq f).ge)

def inverseDilationMemLp (g : H) : MemLp (fun x => a⁻¹*g (q*x)) 2 ν := by
  have h := (Lp.memLp g).comp_measurePreserving (frequencyDilation_inv_preserving q hq)
  have h' := h.smul_measure (c := ENNReal.ofReal q) ENNReal.ofReal_ne_top
  rw [frequencyMeasure_rescale q hq] at h'
  simpa only [Function.comp_def,Pi.smul_apply,smul_eq_mul,frequencyDilation_symm_apply]
    using h'.const_smul a⁻¹

theorem dilationIsometry_surjective : Function.Surjective (dilationIsometry q hq) := by
  intro g
  let f := (inverseDilationMemLp q hq g).toLp _
  refine ⟨f,?_⟩
  apply Lp.ext
  have hff : (fun x => f x) =ᵐ[ν] fun x => a⁻¹*g (q*x) :=
    (inverseDilationMemLp q hq g).coeFn_toLp
  have hff' := Measure.ae_smul_measure hff massc
  have hh := (frequencyDilation_preserving q hq).quasiMeasurePreserving.ae hff'
  filter_upwards [dilationLinear_ae q hq f,hh] with s hs hf
  change dilationLinear q hq f s = g s
  rw [hs]
  change f (frequencyDilation q hq s) = _ at hf
  rw [frequencyDilation_apply] at hf
  rw [hf, mul_comm q (s/q),div_mul_cancel₀ _ hq.ne',← mul_assoc,
    mul_inv_cancel₀ (dilation_sqrt_ne q hq),one_mul]

def frequencyUnitary : H₀ ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (dilationIsometry q hq) (dilationIsometry_surjective q hq)

theorem frequencyUnitary_ae (f : H₀) :
    (fun s => frequencyUnitary q hq f s) =ᵐ[μ] fun s => a*f (s/q) :=
  dilationLinear_ae q hq f

theorem frequencyUnitary_norm (f : H₀) : ‖frequencyUnitary q hq f‖ = ‖f‖ :=
  (frequencyUnitary q hq).norm_map f

theorem frequencyUnitary_inner (f g : H₀) :
    ⟪frequencyUnitary q hq f, frequencyUnitary q hq g⟫_ℂ = ⟪f,g⟫_ℂ :=
  (frequencyUnitary q hq).inner_map_map f g

end M15.Jost522.Fredholm.Parametric
