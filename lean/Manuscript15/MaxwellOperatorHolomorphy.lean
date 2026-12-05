import Mathlib
noncomputable section
open NormedSpace MeasureTheory Filter ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal Topology
namespace Manuscript15.MaxwellOperatorHolomorphy

abbrev BCF := ℝ →ᵇ ℂ
abbrev Linfty := Lp ℂ ⊤ (volume : Measure ℝ)
abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

def coefficientLinear : BCF →ₗ[ℂ] Linfty :=
  LinearMap.codRestrict (Lp.LpSubmodule ℂ ℂ ⊤ volume)
    ((ContinuousMap.toAEEqFunLinearMap volume).comp
      (BoundedContinuousFunction.toContinuousMapLinearMap ℝ ℂ ℂ))
    (fun f => (Lp.mem_Lp_iff_memLp).2 (by
      exact (show MemLp (⇑f) ⊤ (volume : Measure ℝ) from BoundedContinuousFunction.memLp_top f).ae_eq
        (f.toContinuousMap.coeFn_toAEEqFun volume).symm))

theorem coefficient_ae_linear (f : BCF) :
    coefficientLinear f =ᵐ[volume] f :=
  AEEqFun.coeFn_mk f _

theorem coefficient_bound (f : BCF) : ‖coefficientLinear f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg f)
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [coefficient_ae_linear f] with x hx
  rw [hx]
  exact BoundedContinuousFunction.norm_coe_le_norm f x

def coefficient : BCF →L[ℂ] Linfty :=
  LinearMap.mkContinuous coefficientLinear 1 (fun f => by simpa using coefficient_bound f)

def positive (psi : BCF) (mu : ℂ) : BCF := exp (mu • psi)
def negative (psi : BCF) (mu : ℂ) : BCF := exp (mu • (-psi))
theorem positive_entire (psi : BCF) : Differentiable ℂ (positive psi) := by
  unfold positive
  exact differentiable_exp_smul_const ℂ psi
theorem negative_entire (psi : BCF) : Differentiable ℂ (negative psi) := by
  unfold negative
  exact differentiable_exp_smul_const ℂ (-psi)

theorem coefficient_entire (psi : BCF) :
    Differentiable ℂ (fun mu => coefficient (negative psi mu)) :=
  coefficient.differentiable.comp (negative_entire psi)

def potential (psi c : BCF) (k : ℝ) (mu : ℂ) : BCF :=
  c*negative psi mu + (k:ℂ)^2 • positive psi mu

theorem potential_entire (psi c : BCF) (k : ℝ) :
    Differentiable ℂ (potential psi c k) := by
  unfold potential
  exact ((negative_entire psi).const_mul c).add ((positive_entire psi).const_smul ((k:ℂ)^2))

theorem operator_entire {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F G : Linfty →L[ℂ] (H →L[ℂ] H)) (psi c : BCF) (k : ℝ) :
    Differentiable ℂ (fun mu => F (coefficient (negative psi mu)) +
      G (coefficient (potential psi c k mu))) :=
  (F.differentiable.comp (coefficient_entire psi)).add
    (G.differentiable.comp (coefficient.differentiable.comp (potential_entire psi c k)))

section Inverse
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def unitOfEquiv (e : H ≃L[ℂ] H) : (H →L[ℂ] H)ˣ where
  val := e.toContinuousLinearMap
  inv := e.symm.toContinuousLinearMap
  val_inv := by ext x; exact e.apply_symm_apply x
  inv_val := by ext x; exact e.symm_apply_apply x

theorem inverse_at (A : ℂ → H →L[ℂ] H) (mu : ℂ)
    (h : DifferentiableAt ℂ A mu) (e : H ≃L[ℂ] H)
    (he : A mu=e.toContinuousLinearMap) :
    DifferentiableAt ℂ (fun z => Ring.inverse (A z)) mu := by
  have hu : IsUnit (A mu) := ⟨unitOfEquiv e,he.symm⟩
  exact (differentiableAt_inverse hu).comp mu h

theorem inverse_on (A : ℂ → H →L[ℂ] H) (U : Set ℂ)
    (h : DifferentiableOn ℂ A U)
    (hinv : ∀ z ∈ U, ∃ e : H ≃L[ℂ] H, A z=e.toContinuousLinearMap) :
    DifferentiableOn ℂ (fun z => Ring.inverse (A z)) U := by
  intro z hz
  obtain ⟨e,he⟩ := hinv z hz
  have hu : IsUnit (A z) := ⟨unitOfEquiv e,he.symm⟩
  exact (differentiableAt_inverse hu).comp_differentiableWithinAt z (h z hz)

theorem inverse_derivative (A : ℂ → H →L[ℂ] H) (mu : ℂ)
    (A' : ℂ →L[ℂ] (H →L[ℂ] H))
    (h : HasFDerivAt A A' mu) (e : H ≃L[ℂ] H)
    (he : A mu=e.toContinuousLinearMap) :
    HasFDerivAt (fun z => Ring.inverse (A z))
      ((-ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)
        (e.symm.toContinuousLinearMap) (e.symm.toContinuousLinearMap)).comp A') mu := by
  have hh := hasFDerivAt_ringInverse (𝕜:=ℂ) (unitOfEquiv e)
  have hh' : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)
        e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap) (A mu) := by
    rw [he]
    exact hh
  exact hh'.comp mu h
end Inverse
end Manuscript15.MaxwellOperatorHolomorphy
#print axioms Manuscript15.MaxwellOperatorHolomorphy.coefficient_ae_linear
#print axioms Manuscript15.MaxwellOperatorHolomorphy.coefficient_bound
#print axioms Manuscript15.MaxwellOperatorHolomorphy.positive_entire
#print axioms Manuscript15.MaxwellOperatorHolomorphy.negative_entire
#print axioms Manuscript15.MaxwellOperatorHolomorphy.coefficient_entire
#print axioms Manuscript15.MaxwellOperatorHolomorphy.potential_entire
#print axioms Manuscript15.MaxwellOperatorHolomorphy.operator_entire
#print axioms Manuscript15.MaxwellOperatorHolomorphy.inverse_at
#print axioms Manuscript15.MaxwellOperatorHolomorphy.inverse_on
#print axioms Manuscript15.MaxwellOperatorHolomorphy.inverse_derivative
