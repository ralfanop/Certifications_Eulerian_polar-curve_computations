import SpecialImaginaryPoint.M14BlochRayIdentification

/-! M14 Theorem 9.3, topological part. The nonzero-spinor quotient has
Mathlib's actual coinduced quotient topology, and the Bloch sphere
has its ambient real-product subtype topology. No transported topology
or inverse-continuity assumption is introduced. A compact auxiliary
sup-norm sphere is used solely as a surjective cover of the rays. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace Manuscript14.BlochTopology
open Manuscript14Section89 Manuscript14.BlochRayIdentification

local instance sphereTopologicalSpace : TopologicalSpace Sphere := by
  unfold Sphere
  infer_instance

local instance sphereT2Space : T2Space Sphere := by
  unfold Sphere
  infer_instance

abbrev UnitSpinor := Metric.sphere (0 : Spinor) 1

def unitToNonzero (u : UnitSpinor) : NonzeroSpinor :=
  ⟨u.val, by
    intro h
    have hu := u.property
    simp [Metric.mem_sphere, h] at hu⟩

theorem unitToNonzero_continuous : Continuous unitToNonzero :=
  continuous_subtype_val.subtype_mk _

def unitProjection (u : UnitSpinor) : Rays :=
  Quotient.mk raySetoid (unitToNonzero u)

theorem unitProjection_continuous : Continuous unitProjection := by
  have hm : Continuous (Quotient.mk raySetoid : NonzeroSpinor → Rays) :=
    continuous_quotient_mk'
  exact hm.comp unitToNonzero_continuous

theorem unitProjection_surjective : Function.Surjective unitProjection := by
  intro r
  induction r using Quotient.inductionOn with
  | _ v =>
    have hv : ‖v.val‖ ≠ 0 := norm_ne_zero_iff.mpr v.property
    let c : ℂ := ((‖v.val‖⁻¹ : ℝ):ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hv)
    have hnorm : ‖c • v.val‖ = 1 := by
      rw [norm_smul]
      change ‖((‖v.val‖⁻¹ : ℝ):ℂ)‖ * ‖v.val‖ = 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ hv
    let u : UnitSpinor := ⟨c • v.val, by simpa [Metric.mem_sphere, dist_eq_norm] using hnorm⟩
    refine ⟨u, ?_⟩
    change Quotient.mk raySetoid (unitToNonzero u) = Quotient.mk raySetoid v
    apply Quotient.sound
    exact ray_symm v (unitToNonzero u) ⟨c, hc, rfl⟩

/-- Compactness is proved from a compact cover, not postulated. -/
instance raysCompact : CompactSpace Rays :=
  Function.Surjective.compactSpace unitProjection_continuous unitProjection_surjective

theorem onSphere_continuous : Continuous onSphere := by
  have c0 : Continuous (fun u : NonzeroSpinor => u.val 0) :=
    (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
  have c1 : Continuous (fun u : NonzeroSpinor => u.val 1) :=
    (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
  have cn0 := Complex.continuous_normSq.comp c0
  have cn1 := Complex.continuous_normSq.comp c1
  have cn : Continuous (fun u : NonzeroSpinor => nrm u.val) := cn0.add cn1
  have cp := (Complex.continuous_conj.comp c0).mul c1
  have hb : Continuous (fun u : NonzeroSpinor => bloch u.val) := by
    apply continuous_pi_iff.mpr
    intro i
    have hm : Continuous (fun u : NonzeroSpinor => blochNum u.val i) := by
      fin_cases i
      · exact continuous_const.mul (Complex.continuous_re.comp cp)
      · exact continuous_const.mul (Complex.continuous_im.comp cp)
      · exact cn0.sub cn1
    exact hm.div cn (fun u => (nrm_pos u).ne')
  exact hb.subtype_mk (fun u => bloch_unit u.val (nrm_pos u).ne')

theorem quotientBloch_continuous : Continuous quotientBloch :=
  onSphere_continuous.quotient_lift
    (fun u v h => Subtype.ext (bloch_ray_const u v h))

def blochHomeomorph : Rays ≃ₜ Sphere :=
  blochEquiv.toHomeomorphOfContinuousClosed
    quotientBloch_continuous quotientBloch_continuous.isClosedMap

theorem blochHomeomorph_apply (r : Rays) : blochHomeomorph r = quotientBloch r := rfl

theorem blochHomeomorph_theta (r : Rays) :
    blochHomeomorph (thetaRay r) = antipode (blochHomeomorph r) :=
  theta_antipode r

theorem antipode_continuous : Continuous antipode := by
  have hc : Continuous (fun u : Sphere => -u.val) := continuous_neg.comp continuous_subtype_val
  exact hc.subtype_mk _

theorem thetaRay_continuous : Continuous thetaRay := by
  have he : thetaRay = (fun r => blochHomeomorph.symm (antipode (blochHomeomorph r))) := by
    funext r
    apply blochHomeomorph.injective
    rw [blochHomeomorph.apply_symm_apply]
    exact blochHomeomorph_theta r
  rw [he]
  exact blochHomeomorph.symm.continuous.comp (antipode_continuous.comp blochHomeomorph.continuous)

/-- Exact topological and free-involution clauses; the measure
pushforward clause is a separate assertion, not silently assumed. -/
theorem theorem_9_3_topological :
    ∃ e : Rays ≃ₜ Sphere,
      (∀ r, e r = quotientBloch r) ∧
      (∀ r, e (thetaRay r) = antipode (e r)) ∧
      Function.Involutive thetaRay ∧
      (∀ r, thetaRay r ≠ r) :=
  ⟨blochHomeomorph, blochHomeomorph_apply, blochHomeomorph_theta,
    thetaRay_involutive, thetaRay_no_fixed⟩

end Manuscript14.BlochTopology

#print axioms Manuscript14.BlochTopology.unitToNonzero
#print axioms Manuscript14.BlochTopology.unitToNonzero_continuous
#print axioms Manuscript14.BlochTopology.unitProjection
#print axioms Manuscript14.BlochTopology.unitProjection_continuous
#print axioms Manuscript14.BlochTopology.unitProjection_surjective
#print axioms Manuscript14.BlochTopology.raysCompact
#print axioms Manuscript14.BlochTopology.onSphere_continuous
#print axioms Manuscript14.BlochTopology.quotientBloch_continuous
#print axioms Manuscript14.BlochTopology.blochHomeomorph
#print axioms Manuscript14.BlochTopology.blochHomeomorph_apply
#print axioms Manuscript14.BlochTopology.blochHomeomorph_theta
#print axioms Manuscript14.BlochTopology.antipode_continuous
#print axioms Manuscript14.BlochTopology.thetaRay_continuous
#print axioms Manuscript14.BlochTopology.theorem_9_3_topological
