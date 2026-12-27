import M15_V607Q_FiniteGlobal

/-! Identification with the actual weighted Green operator and quantitative
radial estimates on each prescribed finite set of logarithmic sheets. -/
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Complex Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem finite_radial_regular (S : Finset ℤ) (R : ℝ) (hR : 0<R) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j∈S,
      energy (deck j (thresholdChart r)) ∈ ball 0 R ∧
      g.W c (deck j (thresholdChart r))≠0 := by
  obtain ⟨δ,hδ,h⟩ := g.finite_sheet_product_lower c S
  filter_upwards [h,radial_energy_tendsto.eventually (Metric.ball_mem_nhds (0:ℂ) hR),
    self_mem_nhdsWithin] with r hp he hr
  intro j hj
  have hab : g.Aat c j r*g.Bat c j r≠0 :=
    norm_pos_iff.mp ((mul_pos hδ (show 0<r from hr)).trans_le (hp j hj))
  refine ⟨?_,?_⟩
  · simpa only [energy,deck_exp] using he
  · rw [g.W_center,mul_assoc]
    exact mul_ne_zero (by norm_num) hab

def absoluteRadialMomentum (j : ℤ) (r : ℝ) (N L : ℕ) : ℂ :=
  g.absoluteMovingProfileMomentum c j (g.generator.U r⁻¹) N L

def radialMixedFactor (r : ℝ) (N L : ℕ) : ℝ :=
  r^(2*(N+1))+1/(Real.log r⁻¹)^(L+1)

theorem mixedFactor_radial (r : ℝ) (N L : ℕ) :
    mixedFactor r⁻¹ (Real.log r⁻¹) N L = radialMixedFactor r N L := by
  simp only [mixedFactor,radialMixedFactor,one_div,inv_pow,inv_inv,← pow_mul]

/-- Exact-center approximants to both Jost ratios and the Green operator,
with a common two-parameter remainder and protected denominators. -/
theorem absolute_profile_radial_accuracy (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j∈S,
      let ζ := deck j (thresholdChart r)
      let e := energy ζ
      let b := g.absoluteRadialMomentum c j r N L
      let err := C*r*radialMixedFactor r N L
      δ*r≤‖g.transferA c e r⁻¹ b‖ ∧ δ*r≤‖g.transferB c e r⁻¹ b‖ ∧
      g.transferA c e r⁻¹ b≠0 ∧ g.transferB c e r⁻¹ b≠0 ∧
      ‖g.impedance c ζ-g.transferImpedance c e r⁻¹ b‖≤err ∧
      ‖g.admittance c ζ-g.transferAdmittance c e r⁻¹ b‖≤err ∧
      ‖g.projectiveOp c R ζ-g.transferOp c R e r⁻¹ b‖≤err := by
  obtain ⟨C,δ,hC,hδ,h⟩ := g.absolute_profile_global_accuracy c S R hR N L
  refine ⟨C,δ,hC,hδ,?_⟩
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have h' := (hU.comp tendsto_inv_nhdsGT_zero).eventually h
  filter_upwards [h'] with r hr
  intro j hj
  have H := hr j hj
  simpa only [Function.comp_def,g.generator.distance_U,movingZ,one_div,inv_inv,div_inv_eq_mul,
    mixedFactor_radial,absoluteRadialMomentum,one_mul] using H

/-- The approximation converges to the weighted integral operator of the
actual Green kernel (not just a formal projective expression). -/
theorem absolute_profile_actual_resolvent (S : Finset ℤ) (R : ℝ) (hR : 0<R)
    (N L : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j∈S,
      let ζ := deck j (thresholdChart r)
      let b := g.absoluteRadialMomentum c j r N L
      let T := g.transferOp c R (energy ζ) r⁻¹ b
      g.W c ζ≠0 ∧
      ‖g.projectiveOp c R ζ-T‖≤C*r*radialMixedFactor r N L ∧
      ∀ f : WeightedL2 (g.coreWeight c R),
        ((fun x => g.projectiveOp c R ζ f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
          fun x => ∫ y, g.green c x y ζ*f y) ∧
        ‖g.projectiveOp c R ζ f-T f‖≤C*r*radialMixedFactor r N L*‖f‖ := by
  obtain ⟨C,δ,hC,hδ,h⟩ := g.absolute_profile_radial_accuracy c S R hR N L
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
