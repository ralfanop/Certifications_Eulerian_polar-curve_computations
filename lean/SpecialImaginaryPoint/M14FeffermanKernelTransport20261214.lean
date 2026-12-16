import SpecialImaginaryPoint.M14FeffermanClosedGraph

/-! Author December 14 baseline, Theorem 5.6 and Proposition 5.7.
The actual spatial Gram kernel and the potential in the independent
Fefferman circle model. Reuse the established quaternion Haar invariance.
The global smooth metric realization is not inferred from these identities. -/
noncomputable section
namespace Manuscript14.FeffermanKernelTransport
open M14.EulerianSpin Manuscript14.FeffermanGlobal
open Set Metric MeasureTheory
open scoped Quaternion ENNReal
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩
local instance : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective
local instance : IsFiniteMeasure quaternionHaar :=
  ⟨by rw [quaternionHaar_mass]; norm_num⟩

theorem axial_continuous : Continuous axial := by
  unfold axial
  exact (((Quaternion.continuous_re.comp continuous_subtype_val).pow 2).add
    ((Quaternion.continuous_imI.comp continuous_subtype_val).pow 2)).sub
    ((Quaternion.continuous_imJ.comp continuous_subtype_val).pow 2) |>.sub
    ((Quaternion.continuous_imK.comp continuous_subtype_val).pow 2)

theorem axial_range (q : Q) : axial q ∈ Icc (-1:ℝ) 1 := by
  have h := quaternion_unit_coordinates q
  constructor <;> unfold axial <;>
    nlinarith [sq_nonneg q.val.re,sq_nonneg q.val.imI,
      sq_nonneg q.val.imJ,sq_nonneg q.val.imK]

theorem axial_right_phase (z : C) (q : Q) :
    axial (quaternionRight (phase z) q)=axial q := by
  have hz : ‖z.val‖=1 := by simpa [mem_sphere,dist_zero_right] using z.property
  have h := Complex.sq_norm z.val
  rw [hz,one_pow,Complex.normSq_apply] at h
  simp [axial,quaternionRight_value,phase,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul]
  linear_combination -(q.val.re^2+q.val.imI^2-q.val.imJ^2-q.val.imK^2)*h

theorem axial_antipode (q : Q) : axial (minusSphere q)=axial q := by
  simp [axial,minusSphere]
  <;> ring

theorem axial_two_phase (a b : C) (q : Q) :
    axial (quaternionLeft (phase a) (quaternionRight (phase b) q))=axial q := by
  rw [phase_axial_invariant,axial_right_phase]

def kernel (c : ℝ) (q r : Q) : ℂ :=
  (Real.exp (c*axial q*axial r):ℂ)

theorem kernel_continuous (c : ℝ) (q : Q) : Continuous (kernel c q) := by
  unfold kernel
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul axial_continuous))

theorem kernel_norm_bound (c : ℝ) (q r : Q) : ‖kernel c q r‖≤Real.exp |c| := by
  have hq : |axial q|≤1 := abs_le.mpr (axial_range q)
  have hr : |axial r|≤1 := abs_le.mpr (axial_range r)
  have hh : |c*axial q*axial r|≤|c| := by
    rw [abs_mul,abs_mul]
    calc
      |c| * |axial q| * |axial r| ≤ |c| * |axial q| * 1 :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ |c| := by
        rw [mul_one]
        simpa using mul_le_mul_of_nonneg_left hq (abs_nonneg c)
  unfold kernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans hh)

theorem kernel_symmetric (c : ℝ) (q r : Q) : kernel c q r=kernel c r q := by
  unfold kernel
  congr 2
  ring

theorem kernel_left_phase (c : ℝ) (z : C) (q r : Q) :
    kernel c (quaternionLeft (phase z) q) r=kernel c q r := by
  simp only [kernel,phase_axial_invariant]

theorem kernel_right_phase (c : ℝ) (z : C) (q r : Q) :
    kernel c (quaternionRight (phase z) q) r=kernel c q r := by
  simp only [kernel,axial_right_phase]

theorem kernel_antipode (c : ℝ) (q r : Q) :
    kernel c (minusSphere q) r=kernel c q r := by
  simp only [kernel,axial_antipode]

theorem left_integral_transport (z : C) (f : Q → ℂ) (hf : Continuous f) :
    (∫ q,f (quaternionLeft (phase z) q) ∂quaternionHaar)=∫ q,f q ∂quaternionHaar := by
  have hm : Measurable (quaternionLeft (phase z)) :=
    (sphereLift_continuous _).measurable
  have hh := integral_map_of_stronglyMeasurable (μ:=quaternionHaar) hm
    hf.stronglyMeasurable
  rw [quaternionHaar_left] at hh
  exact hh.symm

theorem right_integral_transport (z : C) (f : Q → ℂ) (hf : Continuous f) :
    (∫ q,f (quaternionRight (phase z) q) ∂quaternionHaar)=∫ q,f q ∂quaternionHaar := by
  have hm : Measurable (quaternionRight (phase z)) :=
    (sphereLift_continuous _).measurable
  have hh := integral_map_of_stronglyMeasurable (μ:=quaternionHaar) hm
    hf.stronglyMeasurable
  rw [quaternionHaar_right] at hh
  exact hh.symm

def gram (c : ℝ) (f : Q → ℂ) (q : Q) : ℂ :=
  ∫ r,kernel c q r*f r ∂quaternionHaar

theorem gram_integrable (c : ℝ) (f : Q → ℂ) (hf : Continuous f) (q : Q) :
    Integrable (fun r=>kernel c q r*f r) quaternionHaar :=
  ((kernel_continuous c q).mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem gram_output_left (c : ℝ) (z : C) (f : Q → ℂ) (q : Q) :
    gram c f (quaternionLeft (phase z) q)=gram c f q := by
  simp only [gram,kernel_left_phase]

theorem gram_output_right (c : ℝ) (z : C) (f : Q → ℂ) (q : Q) :
    gram c f (quaternionRight (phase z) q)=gram c f q := by
  simp only [gram,kernel_right_phase]

theorem gram_input_left (c : ℝ) (z : C) (f : Q → ℂ) (hf : Continuous f) (q : Q) :
    gram c (f ∘ quaternionLeft (phase z)) q=gram c f q := by
  unfold gram
  have h := left_integral_transport z (fun r=>kernel c q r*f r)
    ((kernel_continuous c q).mul hf)
  simpa only [Function.comp_apply,kernel,phase_axial_invariant] using h

theorem gram_input_right (c : ℝ) (z : C) (f : Q → ℂ) (hf : Continuous f) (q : Q) :
    gram c (f ∘ quaternionRight (phase z)) q=gram c f q := by
  unfold gram
  have h := right_integral_transport z (fun r=>kernel c q r*f r)
    ((kernel_continuous c q).mul hf)
  simpa only [Function.comp_apply,kernel,axial_right_phase] using h

def cylinderGram (c : ℝ) (f : C × Q → ℂ) (p : C × Q) : ℂ :=
  gram c (fun q=>f (p.1,q)) p.2

theorem cylinder_gram_pullback (c : ℝ) (f : C × Q → ℂ) (hf : Continuous f) :
    cylinderGram c (f ∘ phi)=cylinderGram c f ∘ phi := by
  funext p
  change gram c ((fun q=>f (p.1,q)) ∘ quaternionLeft (phase (conjugate p.1))) p.2 =
    gram c (fun q=>f (p.1,q)) (quaternionLeft (phase (conjugate p.1)) p.2)
  have hcont : Continuous (fun q : Q => f (p.1,q)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  rw [gram_input_left c _ _ hcont,gram_output_left]

def potential (f : C × Q → ℂ) (p : C × Q) : ℂ := (axial p.2^2:ℝ) * f p

theorem potential_pullback (f : C × Q → ℂ) :
    potential (f ∘ phi)=potential f ∘ phi := by
  funext p
  simp [potential,phi_axial_invariant]

theorem potential_deckF (f : C × Q → ℂ) :
    potential (f ∘ deckF)=potential f ∘ deckF := by
  funext p
  simp [potential,deckF,axial_antipode]

theorem cylinder_gram_deckE (c : ℝ) (f : C × Q → ℂ) :
    cylinderGram c (f ∘ deckE)=cylinderGram c f ∘ deckE := by
  funext p
  rfl

def axialLaw : Measure ℝ := quaternionHaar.map axial

theorem axial_law_mass : axialLaw univ=1 := by
  rw [axialLaw,Measure.map_apply axial_continuous.measurable MeasurableSet.univ,
    preimage_univ,quaternionHaar_mass]

theorem axial_law_support : axialLaw (Icc (-1:ℝ) 1)=1 := by
  rw [axialLaw,Measure.map_apply axial_continuous.measurable measurableSet_Icc]
  have he : axial ⁻¹' Icc (-1:ℝ) 1 = univ := by
    ext q
    exact iff_true_intro (axial_range q)
  rw [he,quaternionHaar_mass]

theorem gram_axial_reduction (c : ℝ) (g : ℝ → ℂ) (hg : Continuous g) (q : Q) :
    gram c (g ∘ axial) q=
      ∫ t,(Real.exp (c*axial q*t):ℂ)*g t ∂axialLaw := by
  unfold gram axialLaw kernel
  have hcont : Continuous (fun t : ℝ => (Real.exp (c*axial q*t):ℂ)*g t) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hg
  exact (integral_map_of_stronglyMeasurable (μ:=quaternionHaar)
    axial_continuous.measurable hcont.stronglyMeasurable).symm

theorem gram_bound (c : ℝ) (f : Q → ℂ) (hf : Continuous f) (q : Q) :
    ‖gram c f q‖≤Real.exp |c| * (∫ r,‖f r‖ ∂quaternionHaar) := by
  unfold gram
  calc
    _ ≤ ∫ r,‖kernel c q r*f r‖ ∂quaternionHaar := norm_integral_le_integral_norm _
    _ ≤ ∫ r,Real.exp |c| * ‖f r‖ ∂quaternionHaar := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _=>norm_nonneg _)
      · exact (hf.norm.const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact ae_of_all _ (fun r=>by
          change ‖kernel c q r * f r‖ ≤ Real.exp |c| * ‖f r‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (kernel_norm_bound c q r) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

end Manuscript14.FeffermanKernelTransport

#print axioms Manuscript14.FeffermanKernelTransport.axial_continuous
#print axioms Manuscript14.FeffermanKernelTransport.axial_range
#print axioms Manuscript14.FeffermanKernelTransport.axial_right_phase
#print axioms Manuscript14.FeffermanKernelTransport.axial_antipode
#print axioms Manuscript14.FeffermanKernelTransport.axial_two_phase
#print axioms Manuscript14.FeffermanKernelTransport.kernel_continuous
#print axioms Manuscript14.FeffermanKernelTransport.kernel_norm_bound
#print axioms Manuscript14.FeffermanKernelTransport.kernel_symmetric
#print axioms Manuscript14.FeffermanKernelTransport.kernel_left_phase
#print axioms Manuscript14.FeffermanKernelTransport.kernel_right_phase
#print axioms Manuscript14.FeffermanKernelTransport.kernel_antipode
#print axioms Manuscript14.FeffermanKernelTransport.left_integral_transport
#print axioms Manuscript14.FeffermanKernelTransport.right_integral_transport
#print axioms Manuscript14.FeffermanKernelTransport.gram_integrable
#print axioms Manuscript14.FeffermanKernelTransport.gram_output_left
#print axioms Manuscript14.FeffermanKernelTransport.gram_output_right
#print axioms Manuscript14.FeffermanKernelTransport.gram_input_left
#print axioms Manuscript14.FeffermanKernelTransport.gram_input_right
#print axioms Manuscript14.FeffermanKernelTransport.cylinder_gram_pullback
#print axioms Manuscript14.FeffermanKernelTransport.potential_pullback
#print axioms Manuscript14.FeffermanKernelTransport.potential_deckF
#print axioms Manuscript14.FeffermanKernelTransport.cylinder_gram_deckE
#print axioms Manuscript14.FeffermanKernelTransport.axial_law_mass
#print axioms Manuscript14.FeffermanKernelTransport.axial_law_support
#print axioms Manuscript14.FeffermanKernelTransport.gram_axial_reduction
#print axioms Manuscript14.FeffermanKernelTransport.gram_bound
