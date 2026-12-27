import M15_V607R_HomogeneousResolvent

/-! A fixed-order projective residual estimate on the complete logarithmic
cover. It is normalized by the explicitly specified Cauchy envelopes
and by the magnitude of the exact meromorphic quantity. No artificial
regularization at a pole or unweighted absolute bound is asserted. -/
noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem homogeneous_operator_residual (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (hw : g.W c ζ≠0) (N L : ℕ) :
    let M := g.homogeneousEnvelope c ζ
    let H := g.coreCauchyEnvelope c R
    let T := g.projectiveOp c R ζ
    ‖g.homogeneousDsum c ζ N • T-g.homogeneousGreenSum c R ζ N L‖≤
      24*M*(H+‖T‖)*((1/2:ℝ)^N+(1/2:ℝ)^L) := by
  dsimp only
  let M := g.homogeneousEnvelope c ζ
  let H := g.coreCauchyEnvelope c R
  let T := g.projectiveOp c R ζ
  let D := g.homogeneousD c ζ
  let d := g.homogeneousDsum c ζ N
  let U := g.homogeneousGreen c R ζ
  let V := g.homogeneousGreenSum c R ζ N L
  have heq : D • T=U := g.homogeneousGreen_identity c R ζ hw
  have hd : ‖D-d‖≤2*M*(1/2:ℝ)^N := (g.homogeneous_fixed_error c ζ N).1
  have hU : ‖U-V‖≤24*M*H*((1/2:ℝ)^N+(1/2:ℝ)^L) :=
    g.homogeneousGreen_fixed_error c R hR ζ he N L
  have hM := (g.homogeneousEnvelope_pos c ζ).le
  change ‖d • T-V‖≤24*M*(H+‖T‖)*((1/2:ℝ)^N+(1/2:ℝ)^L)
  rw [show d • T-V=(d-D) • T+(U-V) by rw [← heq,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  have hs := ContinuousLinearMap.opNorm_smul_le (d-D) T
  rw [norm_sub_rev d D] at hs
  refine (add_le_add (hs.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hU).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hM (norm_nonneg T)) (show 0≤(1/2:ℝ)^N by positivity),
    mul_nonneg (mul_nonneg hM (norm_nonneg T)) (show 0≤(1/2:ℝ)^L by positivity)]

theorem fixed_order_projective_all_sheets (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (N L : ℕ) :
    ∀ j : ℤ, g.W c (deck j ζ)≠0 →
      let z := deck j ζ
      let M := g.homogeneousEnvelope c z
      let H := g.coreCauchyEnvelope c R
      let d := g.homogeneousDsum c z N
      let I := g.impedance c z
      let A := g.admittance c z
      let T := g.projectiveOp c R z
      ‖d*I-g.homogeneousOsum c z N‖/(M*(1+‖I‖))≤2*(1/2:ℝ)^N ∧
      ‖d*A-g.homogeneousEsum c z N‖/(M*(1+‖A‖))≤2*(1/2:ℝ)^N ∧
      ‖d • T-g.homogeneousGreenSum c R z N L‖/(M*(H+‖T‖))≤
        24*((1/2:ℝ)^N+(1/2:ℝ)^L) := by
  intro j hw
  let z := deck j ζ
  have hM := g.homogeneousEnvelope_pos c z
  have hH := g.coreCauchyEnvelope_pos c R
  have he' : ‖energy z‖≤R/4 := by simpa [z,energy,deck_exp] using he
  obtain ⟨hi,hj⟩ := g.homogeneous_pair_residual c z hw N
  have ht := g.homogeneous_operator_residual c R hR z he' hw N L
  dsimp only
  constructor
  · apply (div_le_iff₀ (mul_pos hM (by positivity))).mpr
    exact hi.trans_eq (by ring)
  constructor
  · apply (div_le_iff₀ (mul_pos hM (by positivity))).mpr
    exact hj.trans_eq (by ring)
  · apply (div_le_iff₀ (mul_pos hM (by positivity))).mpr
    exact ht.trans_eq (by ring)

/-- The homogeneous operator residual is the actual Green integral
residual applied to every weighted input, on the common energy disk. -/
theorem homogeneous_green_apply (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (hw : g.W c ζ≠0) (N L : ℕ)
    (f : WeightedL2 (g.coreWeight c R)) :
    ((fun x => g.projectiveOp c R ζ f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
      fun x => ∫ y, g.green c x y ζ*f y) ∧
    ‖(g.homogeneousDsum c ζ N • g.projectiveOp c R ζ-g.homogeneousGreenSum c R ζ N L) f‖≤
      24*g.homogeneousEnvelope c ζ*(g.coreCauchyEnvelope c R+‖g.projectiveOp c R ζ‖)*
        ((1/2:ℝ)^N+(1/2:ℝ)^L)*‖f‖ := by
  have he' : energy ζ∈ball (0:ℂ) R := by
    rw [mem_ball_zero_iff]
    linarith
  exact ⟨g.projectiveOp_ae c R he' hw f,
    (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right
      (g.homogeneous_operator_residual c R hR ζ he hw N L) (norm_nonneg _))⟩

end M15.Normalized.ComplexGeometry.LogGeometry
