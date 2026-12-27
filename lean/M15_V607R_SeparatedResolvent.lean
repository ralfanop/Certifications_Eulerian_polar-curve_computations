import M15_V607R_SeparatedGlobal

/-! Separated absolute arrays transferred to the actual weighted Green operator and quantitative
radial estimates on each prescribed finite set of logarithmic sheets. -/
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Complex Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def separatedRadialMomentum (j : ℤ) (r : ℝ) (N L : ℕ) : ℂ :=
  g.separatedMovingMomentum c j (g.generator.U r⁻¹) N L

/-- Exact-center approximants to both Jost ratios and the Green operator,
with a common two-parameter remainder and protected denominators. -/
theorem separated_profile_radial_accuracy (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j∈S,
      let ζ := deck j (thresholdChart r)
      let e := energy ζ
      let b := g.separatedRadialMomentum c j r N L
      let err := C*r*radialMixedFactor r N L
      δ*r≤‖g.transferA c e r⁻¹ b‖ ∧ δ*r≤‖g.transferB c e r⁻¹ b‖ ∧
      g.transferA c e r⁻¹ b≠0 ∧ g.transferB c e r⁻¹ b≠0 ∧
      ‖g.impedance c ζ-g.transferImpedance c e r⁻¹ b‖≤err ∧
      ‖g.admittance c ζ-g.transferAdmittance c e r⁻¹ b‖≤err ∧
      ‖g.projectiveOp c R ζ-g.transferOp c R e r⁻¹ b‖≤err := by
  obtain ⟨C,δ,hC,hδ,h⟩ := g.separated_global_accuracy c S R hR N L
  refine ⟨C,δ,hC,hδ,?_⟩
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have h' := (hU.comp tendsto_inv_nhdsGT_zero).eventually h
  filter_upwards [h'] with r hr
  intro j hj
  have H := hr j hj
  simpa only [Function.comp_def,g.generator.distance_U,movingZ,one_div,inv_inv,div_inv_eq_mul,
    mixedFactor_radial,separatedRadialMomentum,one_mul] using H

/-- The approximation converges to the weighted integral operator of the
actual Green kernel (not just a formal projective expression). -/
theorem separated_profile_actual_resolvent (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j∈S,
      let ζ := deck j (thresholdChart r)
      let b := g.separatedRadialMomentum c j r N L
      let T := g.transferOp c R (energy ζ) r⁻¹ b
      g.W c ζ≠0 ∧
      ‖g.projectiveOp c R ζ-T‖≤C*r*radialMixedFactor r N L ∧
      ∀ f : WeightedL2 (g.coreWeight c R),
        ((fun x => g.projectiveOp c R ζ f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
          fun x => ∫ y, g.green c x y ζ*f y) ∧
        ‖g.projectiveOp c R ζ f-T f‖≤C*r*radialMixedFactor r N L*‖f‖ := by
  obtain ⟨C,δ,hC,hδ,h⟩ := g.separated_profile_radial_accuracy c S R hR N L
  refine ⟨C,hC,?_⟩
  filter_upwards [h,g.finite_radial_regular c S R hR] with r ha hb
  intro j hj
  obtain ⟨he,hw⟩ := hb j hj
  have hop := (ha j hj).2.2.2.2.2.2
  refine ⟨hw,hop,fun f => ⟨g.projectiveOp_ae c R he hw f,?_⟩⟩
  rw [← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg f))

end M15.Normalized.ComplexGeometry.LogGeometry
