import SpecialImaginaryPoint.EulerianQuaternionBetaMoments
import SpecialImaginaryPoint.EulerianQuaternionSU2
import SpecialImaginaryPoint.EulerianBetaPadeTransform
import SpecialImaginaryPoint.EulerianJacobiPadeIdentification
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-! Compact moment determinacy and the actual equality of the quaternion
square marginal with Mathlib's beta measure. The independent rotation
recurrence and the independent beta change of variable are both imported. -/
namespace M14.EulerianSpin
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Quaternion

local instance betaIdentificationQuaternionMeasurable : MeasurableSpace ℍ := borel ℍ
local instance betaIdentificationQuaternionBorel : BorelSpace ℍ := ⟨rfl⟩
local instance betaIdentificationQuaternionFiniteDim : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective

local instance betaIdentificationSU2Measurable : MeasurableSpace SU2 := borel SU2
local instance betaIdentificationSU2Borel : BorelSpace SU2 := ⟨rfl⟩

abbrev CatalanInterval := Icc (0:ℝ) 1
abbrev catalanBetaMeasure : Measure ℝ := ProbabilityTheory.betaMeasure (1/2) (3/2)

local instance : IsFiniteMeasure quaternionSquareLaw :=
  ⟨by rw [quaternionSquareLaw_mass]; norm_num⟩
local instance : IsFiniteMeasure catalanBetaMeasure :=
  ⟨by rw [catalanBeta_probability]; norm_num⟩
local instance : CompactSpace CatalanInterval :=
  isCompact_iff_compactSpace.mp isCompact_Icc

theorem catalanBetaDensity_nonneg (x : ℝ) : 0 ≤ catalanBetaDensity x := by
  unfold catalanBetaDensity
  split_ifs <;> positivity

theorem catalanBeta_measureIntegral (f : ℝ → ℝ) :
    (∫ x, f x ∂catalanBetaMeasure) =
      ∫ x in Ioo (0:ℝ) 1, catalanBetaDensity x*f x := by
  have hm : Measurable (ProbabilityTheory.betaPDF (1/2) (3/2)) :=
    (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
  change (∫ x, f x ∂volume.withDensity (ProbabilityTheory.betaPDF (1/2) (3/2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ProbabilityTheory.betaPDF, beta_density_exact,
    ENNReal.toReal_ofReal (catalanBetaDensity_nonneg _), smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have hz : catalanBetaDensity x = 0 := by
      unfold catalanBetaDensity
      have hn : ¬ (0 < x ∧ x < 1) := fun hh => hx ⟨hh.1,hh.2⟩
      rw [if_neg hn]
    rw [hz,zero_mul]

theorem catalanBeta_supported :
    catalanBetaMeasure (CatalanInterval)ᶜ = 0 := by
  change (volume.withDensity (ProbabilityTheory.betaPDF (1/2) (3/2)))
    (Icc (0:ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro x hx
  by_cases h : x ≤ 0
  · exact ProbabilityTheory.betaPDF_eq_zero_of_nonpos h
  · have hx1 : 1 ≤ x := by
      by_contra! hl
      exact hx ⟨le_of_lt (lt_of_not_ge h),hl.le⟩
    exact ProbabilityTheory.betaPDF_eq_zero_of_one_le hx1

theorem quaternionSquareLaw_compl :
    quaternionSquareLaw (CatalanInterval)ᶜ = 0 := by
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _),
    quaternionSquareLaw_supported,quaternionSquareLaw_mass,tsub_self]

theorem beta_angular_moments (n : ℕ) :
    (∫ x, x^n ∂catalanBetaMeasure) = angularMoment n := by
  rw [catalanBeta_measureIntegral (fun x : ℝ => x^n),catalanBeta_setIntegral]
  let f : ℝ → ℝ := fun t => Real.sin t^(2*n)*Real.cos t^2
  have hc : Continuous f := by unfold f; fun_prop
  have hsymmetric : ∀ t : ℝ, f (Real.pi-t)=f t := by
    intro t
    simp [f,Real.sin_pi_sub,Real.cos_pi_sub]
  have h := intervalIntegral.integral_comp_sub_left f (a:=0) (b:=Real.pi/2) Real.pi
  have hh : (∫ t in (0:ℝ)..(Real.pi/2), f t) =
      ∫ t in (Real.pi/2)..Real.pi, f t := by
    simp_rw [hsymmetric] at h
    convert h using 1 <;> ring
  have hl : IntervalIntegrable f volume 0 (Real.pi/2) := hc.intervalIntegrable _ _
  have hr : IntervalIntegrable f volume (Real.pi/2) Real.pi := hc.intervalIntegrable _ _
  have ha := intervalIntegral.integral_add_adjacent_intervals hl hr
  rw [← hh] at ha
  unfold angularMoment
  change _ = (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi, f t)
  rw [← ha,← two_mul,← mul_assoc,intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi/2),
    ← integral_const_mul,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp [f]
  rw [pow_mul]
  ring

theorem beta_catalan_moments (n : ℕ) :
    (∫ x, x^n ∂catalanBetaMeasure) = catMoment n := by
  rw [beta_angular_moments,angularMoment_eq]

/-! A finite measure supported on a compact real interval is determined by
its power moments. The result is equality as measures on ℝ. -/
def compactLaw (μ : Measure ℝ) : Measure CatalanInterval :=
  Measure.comap Subtype.val μ

theorem compactLaw_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (compactLaw μ) := by
  constructor
  unfold compactLaw
  rw [comap_subtype_coe_apply measurableSet_Icc]
  exact (measure_lt_top μ _)

theorem compactLaw_map (μ : Measure ℝ) (h : μ (CatalanInterval)ᶜ = 0) :
    (compactLaw μ).map (Subtype.val : CatalanInterval → ℝ) = μ := by
  unfold compactLaw
  rw [map_comap_subtype_coe measurableSet_Icc]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact h

theorem compactLaw_moments (μ : Measure ℝ) (h : μ (CatalanInterval)ᶜ = 0) (n : ℕ) :
    (∫ x : CatalanInterval, x.val^n ∂compactLaw μ) = ∫ x, x^n ∂μ := by
  have hmap := compactLaw_map μ h
  have hm : Measurable (Subtype.val : CatalanInterval → ℝ) := measurable_subtype_coe
  have hi := integral_map (μ:=compactLaw μ) hm.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x^n) ((compactLaw μ).map Subtype.val) from
      (show Measurable (fun x : ℝ => x^n) by fun_prop).aestronglyMeasurable)
  rw [hmap] at hi
  exact hi.symm

def compactIntegral (μ : Measure CatalanInterval) [IsFiniteMeasure μ] :
    C(CatalanInterval,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => by
        change (∫ x, f x+g x ∂μ) = _
        exact integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => by
        change (∫ x, c • f x ∂μ) = c • (∫ x, f x ∂μ)
        exact integral_smul c f }
    (μ.real univ) (fun f => by
      change ‖∫ x, f x ∂μ‖ ≤ μ.real univ*‖f‖
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x))

theorem compactIntegral_apply (μ : Measure CatalanInterval) [IsFiniteMeasure μ]
    (f : C(CatalanInterval,ℝ)) :
    compactIntegral μ f = ∫ x, f x ∂μ := rfl

theorem compact_power_determinacy (μ ν : Measure CatalanInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x, x.val^n ∂μ) = ∫ x, x.val^n ∂ν) :
    μ = ν := by
  have hpoly (p : Polynomial ℝ) :
      compactIntegral μ (p.toContinuousMapOn CatalanInterval) =
        compactIntegral ν (p.toContinuousMapOn CatalanInterval) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he : (p+q).toContinuousMapOn CatalanInterval =
          p.toContinuousMapOn CatalanInterval+q.toContinuousMapOn CatalanInterval := by
        ext x
        simp [Polynomial.toContinuousMapOn_apply]
      rw [he,map_add,map_add,hp,hq]
    | monomial n a =>
      simp only [compactIntegral_apply,Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, Polynomial.eval_monomial]
      rw [integral_const_mul,integral_const_mul,h n]
  have hclosed : IsClosed {f : C(CatalanInterval,ℝ) |
      compactIntegral μ f = compactIntegral ν f} :=
    isClosed_eq (compactIntegral μ).continuous (compactIntegral ν).continuous
  have hsub : (polynomialFunctions CatalanInterval : Set C(CatalanInterval,ℝ)) ⊆
      {f | compactIntegral μ f = compactIntegral ν f} := by
    intro f hf
    rw [polynomialFunctions_coe] at hf
    obtain ⟨p,rfl⟩ := hf
    exact hpoly p
  have hclosure := closure_minimal hsub hclosed
  rw [← Subalgebra.topologicalClosure_coe,polynomialFunctions.topologicalClosure] at hclosure
  let μf : FiniteMeasure CatalanInterval := ⟨μ,inferInstance⟩
  let νf : FiniteMeasure CatalanInterval := ⟨ν,inferInstance⟩
  have he : μf = νf := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let g : C(CatalanInterval,ℝ) := ⟨f,f.continuous⟩
    have hg := hclosure (show g ∈ (⊤ : Subalgebra ℝ C(CatalanInterval,ℝ)) by trivial)
    exact hg
  exact congrArg (fun m : FiniteMeasure CatalanInterval => (m : Measure CatalanInterval)) he

theorem real_compact_moment_determinacy (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (CatalanInterval)ᶜ = 0) (hν : ν (CatalanInterval)ᶜ = 0)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ=ν := by
  letI := compactLaw_finite μ
  letI := compactLaw_finite ν
  have he : compactLaw μ = compactLaw ν := by
    apply compact_power_determinacy
    intro n
    rw [compactLaw_moments μ hμ,compactLaw_moments ν hν,h n]
  rw [← compactLaw_map μ hμ,← compactLaw_map ν hν,he]

theorem quaternionSquareLaw_eq_beta :
    quaternionSquareLaw = catalanBetaMeasure := by
  apply real_compact_moment_determinacy _ _ quaternionSquareLaw_compl catalanBeta_supported
  intro n
  rw [quaternionSquareLaw_moments,beta_catalan_moments]

theorem su2_traceSquare_eq_beta :
    su2Haar.map (fun U : SU2 => ((Matrix.trace U.val).re/2)^2) =
      catalanBetaMeasure := by
  rw [su2_traceSquare_law,quaternionSquareLaw_eq_beta]

def haarTransform (s : ℝ) : ℝ :=
  ∫ U : SU2, 1/(1+s*((Matrix.trace U.val).re/2)^2) ∂su2Haar

theorem haarTransform_beta (s : ℝ) :
    haarTransform s = ∫ x in Ioo (0:ℝ) 1, catalanBetaDensity x*(1/(1+s*x)) := by
  let f : ℝ → ℝ := fun x => 1/(1+s*x)
  have hm : Measurable (fun U : SU2 => ((Matrix.trace U.val).re/2)^2) := by
    apply Continuous.measurable
    unfold Matrix.trace
    fun_prop
  have hi := integral_map (μ:=su2Haar) hm.aemeasurable
    (show AEStronglyMeasurable f (su2Haar.map (fun U : SU2 => ((Matrix.trace U.val).re/2)^2)) from
      (show Measurable f by unfold f; fun_prop).aestronglyMeasurable)
  rw [su2_traceSquare_eq_beta,catalanBeta_measureIntegral] at hi
  exact hi.symm

theorem haarTransform_exact (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    haarTransform (4*r/(1-r)^2)=1-r := by
  rw [haarTransform_beta,beta_density_transform_exact r hr hr1]

theorem pade_tendsto_Haar (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (padeIter r) atTop (𝓝 (haarTransform (4*r/(1-r)^2))) := by
  rw [haarTransform_beta]
  exact pade_tendsto_beta_density r hr hr1

theorem jacobi_tendsto_Haar (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => jacobiSpectralScalar (n+1) (4*r/(1-r)^2)) atTop
      (𝓝 (haarTransform (4*r/(1-r)^2))) := by
  simp_rw [jacobi_pade_exact r hr hr1]
  exact pade_tendsto_Haar r hr hr1

/-! Return to the physical parameter s ≥ 0, including s = 0. -/
def haarPadeParameter (s : ℝ) : ℝ :=
  (Real.sqrt (1+s)-1)/(Real.sqrt (1+s)+1)

theorem haarPadeParameter_pos_lt_one (s : ℝ) (hs : 0 < s) :
    0 < haarPadeParameter s ∧ haarPadeParameter s < 1 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1+s by linarith)
  have hroot : 1 < Real.sqrt (1+s) := by
    by_contra! h
    nlinarith [Real.sqrt_nonneg (1+s),sq_nonneg (Real.sqrt (1+s)-1)]
  have hd : 0 < Real.sqrt (1+s)+1 := by linarith
  unfold haarPadeParameter
  exact ⟨div_pos (by linarith) hd,(div_lt_one hd).2 (by linarith)⟩

theorem haarPadeParameter_inverse (s : ℝ) (hs : 0 ≤ s) :
    4*haarPadeParameter s/(1-haarPadeParameter s)^2 = s := by
  let t := Real.sqrt (1+s)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t^2=1+s := Real.sq_sqrt (by linarith)
  have hd : t+1 ≠ 0 := by linarith
  change 4*((t-1)/(t+1))/(1-(t-1)/(t+1))^2 = s
  have he : 1-(t-1)/(t+1)=2/(t+1) := by field_simp [hd] <;> ring
  rw [he]
  field_simp [hd] <;> nlinarith [hsq]

theorem haarTransform_zero : haarTransform 0 = 1 := by
  unfold haarTransform
  simp [su2Haar_mass,measureReal_def]

theorem haarTransform_closed (s : ℝ) (hs : 0 ≤ s) :
    haarTransform s = 2/(1+Real.sqrt (1+s)) := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    rw [haarTransform_zero]
    norm_num
  · have hr := haarPadeParameter_pos_lt_one s h
    have he := haarTransform_exact (haarPadeParameter s) hr.1 hr.2
    rw [haarPadeParameter_inverse s hs] at he
    rw [he]
    unfold haarPadeParameter
    have hd : Real.sqrt (1+s)+1 ≠ 0 := by positivity
    field_simp [hd] <;> ring

theorem padeIter_zero_parameter (n : ℕ) : padeIter 0 n = 1 := by
  cases n <;> simp [padeIter,padeStep]

theorem pade_tendsto_Haar_nonneg (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (padeIter (haarPadeParameter s)) atTop (𝓝 (haarTransform s)) := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    have he : haarPadeParameter 0 = 0 := by norm_num [haarPadeParameter]
    rw [he,haarTransform_zero]
    have hf : padeIter 0 = (fun _ : ℕ => (1:ℝ)) := by
      funext n
      exact padeIter_zero_parameter n
    rw [hf]
    exact tendsto_const_nhds
  · have hr := haarPadeParameter_pos_lt_one s h
    have he := pade_tendsto_Haar (haarPadeParameter s) hr.1 hr.2
    rwa [haarPadeParameter_inverse s hs] at he

theorem jacobi_tendsto_Haar_nonneg (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => jacobiSpectralScalar (n+1) s) atTop (𝓝 (haarTransform s)) := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    rw [haarTransform_zero]
    have he : (fun n : ℕ => jacobiSpectralScalar (n+1) 0) = fun _ => 1 := by
      funext n
      exact jacobi_spectralScalar_zero _ (by omega)
    rw [he]
    exact tendsto_const_nhds
  · have hr := haarPadeParameter_pos_lt_one s h
    have he := jacobi_tendsto_Haar (haarPadeParameter s) hr.1 hr.2
    rwa [haarPadeParameter_inverse s hs] at he

#print axioms catalanBetaDensity_nonneg
#print axioms catalanBeta_measureIntegral
#print axioms catalanBeta_supported
#print axioms quaternionSquareLaw_compl
#print axioms beta_angular_moments
#print axioms beta_catalan_moments
#print axioms compactLaw_finite
#print axioms compactLaw_map
#print axioms compactLaw_moments
#print axioms compactIntegral_apply
#print axioms compact_power_determinacy
#print axioms real_compact_moment_determinacy
#print axioms quaternionSquareLaw_eq_beta
#print axioms su2_traceSquare_eq_beta
#print axioms haarTransform_beta
#print axioms haarTransform_exact
#print axioms pade_tendsto_Haar
#print axioms jacobi_tendsto_Haar
#print axioms haarPadeParameter_pos_lt_one
#print axioms haarPadeParameter_inverse
#print axioms haarTransform_zero
#print axioms haarTransform_closed
#print axioms padeIter_zero_parameter
#print axioms pade_tendsto_Haar_nonneg
#print axioms jacobi_tendsto_Haar_nonneg
end
end M14.EulerianSpin
