import UniformLanczos.M12CutoffActualTaylor
import UniformLanczos.M12NormalizedSimplePole
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-! Actual finite spatial cutoff, real perturbation and contour functional
calculus. Use the pinned Mathlib CFC integration theorem, not a new
Dunford-calculus axiom. The arbitrary-order coefficient transfer is a
separate subsequent step. -/

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter MeasureTheory Complex
open scoped Topology
open M12BilateralJacobi M12AnalyticResolvent
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.M12NormalizedSimplePole
open UniformLanczos.M12BoundedJacobiExtension
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffPerturbationNorm
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.Theorem516Contract20261205

namespace UniformLanczos.M12CutoffCFCTransfer

/-- Transfer the existing self-adjointness of the nonnegative bounded
Jacobi family to signed real bounded coefficients by affine normalization. -/
theorem signed_bounded_jacobi_selfadjoint (u : ℤ → ℝ) (B : ℝ)
    (hB : 0≤B) (hu : ∀ m, |u m|≤B) :
    IsSelfAdjoint (boundedJacobi u B hB hu) := by
  let D : ℝ := 4*(B+1)
  have hD : 0<D := by dsimp [D]; positivity
  let v : Bonds := ⟨fun m => (u m+B)/D,fun m => by
    have hm := abs_le.mp (hu m)
    constructor
    · exact div_nonneg (by linarith [hm.1]) hD.le
    · apply (div_le_iff₀ hD).2
      dsimp [D]
      linarith [hm.2]⟩
  let e : Bonds := frozenBonds (1/2) (by norm_num) le_rfl
  have he : boundedJacobi u B hB hu = (D:ℂ) • J v - ((2*B:ℝ):ℂ) • J e := by
    ext x m
    rw [bounded_jacobi_apply]
    change _ = (D:ℂ)*J v x m-((2*B:ℝ):ℂ)*J e x m
    rw [J_apply,J_apply]
    change _ = (D:ℂ)*((((u m+B)/D:ℝ):ℂ)*x (m-1) +
      (((u (m+1)+B)/D:ℝ):ℂ)*x (m+1)) -
      ((2*B:ℝ):ℂ)*(((1/2:ℝ):ℂ)*x (m-1)+((1/2:ℝ):ℂ)*x (m+1))
    push_cast
    have hd : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
    field_simp [hd] <;> ring
  rw [he]
  have hv := J_selfAdjoint v
  have hw := J_selfAdjoint e
  change star (J v)=J v at hv
  change star (J e)=J e at hw
  change star ((D:ℂ) • J v-((2*B:ℝ):ℂ) • J e)=_
  simp only [star_sub,star_smul,hv,hw]
  simp

theorem cutoff_coefficient_selfadjoint (b : Profiles) (a : ℝ) (Q R k : ℕ) :
    IsSelfAdjoint (cutoffCoeffOp b a Q R k) := by
  unfold cutoffCoeffOp
  split
  · exact signed_bounded_jacobi_selfadjoint _ _ _ _
  · simp [IsSelfAdjoint]

/-- The real slice is self-adjoint, even if the Taylor coefficients
have either sign and the global bound on the actual bonds is not retained. -/
theorem real_cutoff_selfadjoint (b : Profiles) (a h : ℝ) (Q R : ℕ) :
    IsSelfAdjoint (cutoffComplexOperator b a Q R (h:ℂ)) := by
  unfold cutoffComplexOperator
  change star (∑ k∈range (Q+1), (h:ℂ)^k • cutoffCoeffOp b a Q R k)=_
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he := cutoff_coefficient_selfadjoint b a Q R k
  change star (cutoffCoeffOp b a Q R k)=_ at he
  rw [star_smul,star_pow,he]
  simp

/-- Real spectra of the perturbed bounded cutoff stay within the
enlarged frozen interval. The existing norm estimate supplies the margin. -/
theorem real_cutoff_spectrum_enlarged (b : Profiles) (a h ε : ℝ)
    (Q R : ℕ) (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (hh : |h| ≤ 1) (hε : |h| * perturbationBound b a Q R ≤ ε) :
    spectrum ℂ (cutoffComplexOperator b a Q R (h:ℂ)) ⊆
      (fun x : ℝ => (x:ℂ)) '' Icc (-2*b 0 a-ε) (2*b 0 a+ε) := by
  let A := cutoffComplexOperator b a Q R (h:ℂ)
  let A0 := cutoffComplexOperator b a Q R 0
  have hA : IsSelfAdjoint A := real_cutoff_selfadjoint b a h Q R
  have hd : ‖A-A0‖≤ε := by
    exact (cutoff_difference_norm b a Q R (h:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs] using hh)).trans
      (by simpa [Complex.norm_real,Real.norm_eq_abs] using hε)
  have hA0 : ‖A0‖≤2*b 0 a := by
    dsimp [A0]
    rw [cutoff_complex_zero b a Q R h0 h1]
    exact frozen_norm_le _ h0 h1
  have hn : ‖A‖≤2*b 0 a+ε := by
    calc
      _ = ‖(A-A0)+A0‖ := by rw [sub_add_cancel]
      _ ≤ ‖A-A0‖+‖A0‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  intro z hz
  have hz' : z∈spectrum ℂ A := hz
  have hr := hA.mem_spectrum_eq_re hz'
  have hnorm : ‖z‖≤2*b 0 a+ε := by
    calc
      _ ≤ ‖A‖*‖(1:Op)‖ := spectrum.norm_le_norm_mul_of_mem hz'
      _ ≤ ‖A‖*1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = _ := mul_one _
      _ ≤ _ := hn
  have habs : |z.re|≤2*b 0 a+ε := (Complex.abs_re_le_norm z).trans hnorm
  have hpair := abs_le.mp habs
  exact ⟨z.re,⟨by linarith [hpair.1],hpair.2⟩,hr.symm⟩

/-- The scalar inverse function in Mathlib's CFC is the *actual*
bounded resolvent, not an entrywise formal inverse. -/
theorem normal_resolvent_cfc (A : Op) (hA : IsStarNormal A) (z : ℂ)
    (hz : ∀ x∈spectrum ℂ A,z≠x) :
    cfc (fun x : ℂ => (z-x)⁻¹) A = resolvent A z := by
  have hc : ContinuousOn (fun x : ℂ => z-x) (spectrum ℂ A) :=
    (continuous_const.sub continuous_id).continuousOn
  rw [cfc_inv (f := fun x : ℂ => z-x) (a := A)
    (fun x hx => sub_ne_zero.mpr (hz x hx)) hc hA]
  rw [cfc_sub (fun _ : ℂ => z) (fun x : ℂ => x) A continuous_const.continuousOn continuous_id.continuousOn,
    cfc_const z A hA,cfc_id' ℂ A hA]
  rfl

/-- The exponential evaluated by CFC is the actual norm-convergent
operator exponential used in the manuscript. -/
theorem normal_exponential_cfc (A : Op) (hA : IsStarNormal A) (c : ℂ) :
    cfc (fun x : ℂ => Complex.exp (c*x)) A = NormedSpace.exp ℂ (c • A) := by
  have hn : IsStarNormal (c • A) := by
    rw [← cfc_const_mul_id c A hA]
    exact cfc_predicate _ _
  rw [cfc_comp_const_mul c Complex.exp A (Complex.continuous_exp.continuousOn) hA,
    CFC.complex_exp_eq_normedSpace_exp hn]

/-- Apply Mathlib's CFC integral theorem to the literal scalar Cauchy
integrand. The contour may be any closed C¹ curve having the specified
winding on the actual spectrum. No extra operator identity is assumed. -/
theorem normal_contour_cfc (A : Op) (hA : IsStarNormal A)
    (f : ℂ → ℂ) (γ : ℝ → ℂ)
    (hf : Differentiable ℂ f) (hγ : ContDiff ℝ 1 γ) (hclose : γ 0=γ 1)
    (havoid : ∀ v∈Icc (0:ℝ) 1, ∀ x∈spectrum ℂ A, γ v≠x)
    (hw : ∀ x∈spectrum ℂ A,
      contourNorm*(∫ v in (0:ℝ)..1,(γ v-x)⁻¹*deriv γ v)=1) :
    (∫ v in Ioc (0:ℝ) 1, (contourNorm*f (γ v)*deriv γ v) • resolvent A (γ v)) = cfc f A := by
  let F : ℝ → ℂ → ℂ := fun v x =>
    (contourNorm*f (γ v)*deriv γ v)*(γ v-x)⁻¹
  have hden : Continuous (fun p : ℝ × ℂ => γ p.1-p.2) :=
    (hγ.continuous.comp continuous_fst).sub continuous_snd
  have hcoef : Continuous (fun v : ℝ => contourNorm*f (γ v)*deriv γ v) :=
    (continuous_const.mul (hf.continuous.comp hγ.continuous)).mul hγ.continuous_deriv_one
  have hF : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ spectrum ℂ A) := by
    exact (hcoef.comp continuous_fst).continuousOn.mul
      (hden.continuousOn.inv₀ (fun p hp => sub_ne_zero.mpr (havoid p.1 hp.1 p.2 hp.2)))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (spectrum.isCompact A)).exists_bound_of_continuousOn hF
  have hsub : Ioc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := fun _ hx => ⟨hx.1.le,hx.2⟩
  have hF' : ContinuousOn (Function.uncurry F) (Ioc (0:ℝ) 1 ×ˢ spectrum ℂ A) :=
    hF.mono (fun _ hp => ⟨hsub hp.1,hp.2⟩)
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by
    simp [Measure.restrict_apply]⟩
  have hbound : ∀ᵐ v ∂(volume.restrict (Ioc (0:ℝ) 1)),
      ∀ x∈spectrum ℂ A, ‖F v x‖≤M :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun v hv x hx => hM (v,x) ⟨hsub hv,hx⟩)
  have hcfc := cfc_setIntegral (μ := volume) measurableSet_Ioc F (fun _ => M) A
    hF' hbound (integrable_const M).hasFiniteIntegral hA
  have hscalar (x : ℂ) (hx : x∈spectrum ℂ A) :
      (∫ v in Ioc (0:ℝ) 1,F v x)=f x := by
    have ha : ∀ v∈Icc (0:ℝ) 1,γ v≠x := fun v hv => havoid v hv x hx
    have hi : IntervalIntegrable (fun v => (γ v-x)⁻¹*deriv γ v) volume 0 1 :=
      (((hγ.continuous.sub continuous_const).continuousOn.inv₀
        (fun v hv => sub_ne_zero.mpr (ha v hv))).mul
        hγ.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hs := normalized_simple_pole f γ x hf hγ hclose ha hi (hw x hx)
    unfold poleIntegral at hs
    simp only [pow_one] at hs
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = contourNorm*(∫ v in (0:ℝ)..1,(f (γ v)/(γ v-x))*deriv γ v) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v hv
        dsimp [F]
        rw [div_eq_mul_inv]
        ring
      _ = _ := hs
  have he : (∫ v in Ioc (0:ℝ) 1, cfc (F v) A) = cfc f A := by
    rw [← hcfc]
    exact cfc_congr hscalar
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  have ha : ∀ x∈spectrum ℂ A,γ v≠x := fun x hx => havoid v (hsub hv) x hx
  have hcont : ContinuousOn (fun x : ℂ => (γ v-x)⁻¹) (spectrum ℂ A) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ (fun x hx => sub_ne_zero.mpr (ha x hx))
  change _ = cfc (fun x : ℂ => (contourNorm*f (γ v)*deriv γ v)*(γ v-x)⁻¹) A
  rw [cfc_const_mul _ _ A hcont,normal_resolvent_cfc A hA _ ha]

/-- The contour of the actual frozen Jacobi operator is evaluated with
exactly the existing admissibility contract. This is the zeroth operator
identity, before taking an entry or any normalized Taylor coefficient. -/
theorem frozen_exponential_contour (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a t : ℝ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (hγ : AdmissibleAt f γ b N a) :
    let A := J (frozenBonds (b 0 a) h0 h1)
    (∫ v in Ioc (0:ℝ) 1,
      (contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ a v)*deriv (γ a) v) •
        resolvent A (γ a v)) = NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • A) := by
  dsimp
  let A := J (frozenBonds (b 0 a) h0 h1)
  have hA : IsStarNormal A := (J_selfAdjoint _).isStarNormal
  obtain ⟨U,ho,hconv,hband,hf,hcd,hcont,hclose,havoid,hw⟩ := hγ
  have hs := frozen_spectrum_subset (b 0 a) h0 h1
  have ha : ∀ v∈Icc (0:ℝ) 1,∀ x∈spectrum ℂ A,γ a v≠x := by
    intro v hv x hx
    obtain ⟨y,hy,rfl⟩ := hs hx
    exact (havoid v hv).2 y hy
  have hw' : ∀ x∈spectrum ℂ A,
      contourNorm*(∫ v in (0:ℝ)..1,(γ a v-x)⁻¹*deriv (γ a) v)=1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hs hx
    exact (hw y hy).2
  change _ = NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • A)
  rw [normal_contour_cfc A hA (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) (γ a)
    (by fun_prop : Differentiable ℂ (fun z => Complex.exp (((2*t:ℝ):ℂ)*z))) hcd hclose ha hw',
    normal_exponential_cfc A hA]

end UniformLanczos.M12CutoffCFCTransfer
#print axioms UniformLanczos.M12CutoffCFCTransfer.signed_bounded_jacobi_selfadjoint
#print axioms UniformLanczos.M12CutoffCFCTransfer.cutoff_coefficient_selfadjoint
#print axioms UniformLanczos.M12CutoffCFCTransfer.real_cutoff_selfadjoint
#print axioms UniformLanczos.M12CutoffCFCTransfer.real_cutoff_spectrum_enlarged
#print axioms UniformLanczos.M12CutoffCFCTransfer.normal_resolvent_cfc
#print axioms UniformLanczos.M12CutoffCFCTransfer.normal_exponential_cfc
#print axioms UniformLanczos.M12CutoffCFCTransfer.normal_contour_cfc
#print axioms UniformLanczos.M12CutoffCFCTransfer.frozen_exponential_contour
