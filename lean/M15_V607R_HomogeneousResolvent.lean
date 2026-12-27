import M15_V607R_HomogeneousCover

/-! Uniform fixed-order estimate for the entire homogeneous resolvent
numerator, in the actual weighted operator norm. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex Metric
namespace M15.Threshold

theorem homogeneous_smul_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b : ℂ} {X Y : F} {M H u v : ℝ} (hM : 0≤M) (hH : 0≤H)
    (hu : 0≤u) (hu1 : u≤1) (_hv : 0≤v)
    (ha : ‖a‖≤2*M) (hab : ‖a-b‖≤2*M*u) (hX : ‖X‖≤2*H)
    (hXY : ‖X-Y‖≤2*H*v) :
    ‖a • X-b • Y‖≤8*M*H*(u+v) := by
  have hb : ‖b‖≤4*M := by
    have h := norm_sub_le_norm_sub_add_norm_sub b a 0
    rw [sub_zero,sub_zero,norm_sub_rev b a] at h
    linarith [mul_le_mul_of_nonneg_left hu1 (show 0≤2*M by positivity)]
  rw [show a • X-b • Y=(a-b) • X+b • (X-Y) by simp only [sub_smul,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul hab hX (norm_nonneg _) (by positivity))
    (mul_le_mul hb hXY (norm_nonneg _) (by positivity))).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hM hH) hu]

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def homogeneousGreen (R : ℝ) (ζ : ℂ) : g.CoreOp c R :=
  g.homogeneousD c ζ • g.crossOp c R (energy ζ)+
  g.homogeneousE c ζ • g.evenOp c R (energy ζ)+
  g.homogeneousO c ζ • g.oddOp c R (energy ζ)

def homogeneousGreenSum (R : ℝ) (ζ : ℂ) (N L : ℕ) : g.CoreOp c R :=
  ∑ m ∈ Finset.range L, (energy ζ)^m •
    (g.homogeneousDsum c ζ N • g.coreCrossCoefficient c R m+
    g.homogeneousEsum c ζ N • g.coreEvenCoefficient c R m+
    g.homogeneousOsum c ζ N • g.coreOddCoefficient c R m)

theorem homogeneousGreen_identity (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0) :
    g.homogeneousD c ζ • g.projectiveOp c R ζ=g.homogeneousGreen c R ζ := by
  obtain ⟨hi,hj⟩ := g.homogeneous_regular_identity c ζ hw
  simp only [projectiveOp,homogeneousGreen,smul_add,smul_smul,hi,hj]

theorem homogeneous_core_bound (R : ℝ) (hR : 0<R) {e : ℂ} (he : ‖e‖≤R/4)
    (F : ℂ→g.CoreOp c R) (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (hFM : diskEnvelope F (R/2)≤g.coreCauchyEnvelope c R) (L : ℕ) :
    ‖F e-∑ m ∈ Finset.range L,e^m • diskTaylor F (R/2) m‖≤
      2*g.coreCauchyEnvelope c R*(1/2:ℝ)^L := by
  have hsub : closedBall (0:ℂ) (R/2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hr : 0<R/2 := by positivity
  have hz : ‖e‖/(R/2)≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have h := diskTaylor_remainder (hF.differentiableOn.mono hsub) hr
    (g.coreCauchyEnvelope_pos c R).le
    (fun w hw => (diskEnvelope_bound (hF.continuousOn.mono hsub) hw).trans hFM) hz L
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hz L)
    (by have := g.coreCauchyEnvelope_pos c R; positivity))

theorem homogeneousGreen_fixed_error (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (N L : ℕ) :
    ‖g.homogeneousGreen c R ζ-g.homogeneousGreenSum c R ζ N L‖≤
      24*g.homogeneousEnvelope c ζ*g.coreCauchyEnvelope c R*((1/2:ℝ)^N+(1/2:ℝ)^L) := by
  let M := g.homogeneousEnvelope c ζ
  let H := g.coreCauchyEnvelope c R
  let e := energy ζ
  let u := (1/2:ℝ)^N
  let v := (1/2:ℝ)^L
  have hM := (g.homogeneousEnvelope_pos c ζ).le
  have hH := (g.coreCauchyEnvelope_pos c R).le
  have hu : 0≤u := by positivity
  have hu1 : u≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hv : 0≤v := by positivity
  obtain ⟨hd,ha,hb⟩ := g.homogeneous_exact_bound c ζ
  obtain ⟨hd',ha',hb'⟩ := g.homogeneous_fixed_error c ζ N
  have hbnd (F : ℂ→g.CoreOp c R) (hF : AnalyticOnNhd ℂ F (ball 0 R))
      (hFM : diskEnvelope F (R/2)≤H) :
      ‖F e‖≤2*H ∧ ‖F e-∑ m ∈ Finset.range L,e^m • diskTaylor F (R/2) m‖≤2*H*v := by
    have h := g.homogeneous_core_bound c R hR he F hF hFM 0
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] at h
    exact ⟨h,g.homogeneous_core_bound c R hR he F hF hFM L⟩
  obtain ⟨hc,hc'⟩ := hbnd _ (g.crossOp_analytic c R) (le_max_left _ _)
  obtain ⟨hee,hee'⟩ := hbnd _ (g.evenOp_analytic c R) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hoo,hoo'⟩ := hbnd _ (g.oddOp_analytic c R) ((le_max_right _ _).trans (le_max_right _ _))
  have h1 := homogeneous_smul_error hM hH hu hu1 hv hd hd' hc hc'
  have h2 := homogeneous_smul_error hM hH hu hu1 hv ha ha' hee hee'
  have h3 := homogeneous_smul_error hM hH hu hu1 hv hb hb' hoo hoo'
  unfold homogeneousGreen homogeneousGreenSum
  simp only [smul_add,Finset.sum_add_distrib,coreCrossCoefficient,coreEvenCoefficient,coreOddCoefficient]
  simp_rw [smul_comm (energy ζ ^ _) (g.homogeneousDsum c ζ N),
    smul_comm (energy ζ ^ _) (g.homogeneousEsum c ζ N),
    smul_comm (energy ζ ^ _) (g.homogeneousOsum c ζ N)]
  rw [← Finset.smul_sum,← Finset.smul_sum,← Finset.smul_sum]
  rw [show g.homogeneousD c ζ • g.crossOp c R e+g.homogeneousE c ζ • g.evenOp c R e+
      g.homogeneousO c ζ • g.oddOp c R e-
      (g.homogeneousDsum c ζ N • (∑ m ∈ Finset.range L,e^m • diskTaylor (g.crossOp c R) (R/2) m)+
        g.homogeneousEsum c ζ N • (∑ m ∈ Finset.range L,e^m • diskTaylor (g.evenOp c R) (R/2) m)+
        g.homogeneousOsum c ζ N • (∑ m ∈ Finset.range L,e^m • diskTaylor (g.oddOp c R) (R/2) m))=
      (g.homogeneousD c ζ • g.crossOp c R e-g.homogeneousDsum c ζ N •
        (∑ m ∈ Finset.range L,e^m • diskTaylor (g.crossOp c R) (R/2) m))+
      (g.homogeneousE c ζ • g.evenOp c R e-g.homogeneousEsum c ζ N •
        (∑ m ∈ Finset.range L,e^m • diskTaylor (g.evenOp c R) (R/2) m))+
      (g.homogeneousO c ζ • g.oddOp c R e-g.homogeneousOsum c ζ N •
        (∑ m ∈ Finset.range L,e^m • diskTaylor (g.oddOp c R) (R/2) m)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by
    dsimp [M,H,u,v]; ring))

/-- All winding indices at one common truncation order. The norm is scaled
by analytic envelopes, without a lower-bound assumption at true poles. -/
theorem all_sheets_homogeneous_fixed_order (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (N L : ℕ) :
    ∀ j : ℤ, ‖g.homogeneousGreen c R (deck j ζ)-g.homogeneousGreenSum c R (deck j ζ) N L‖/
      (g.homogeneousEnvelope c (deck j ζ)*g.coreCauchyEnvelope c R)≤
      24*((1/2:ℝ)^N+(1/2:ℝ)^L) := by
  intro j
  have he' : ‖energy (deck j ζ)‖≤R/4 := by simpa only [energy,deck_exp] using he
  apply (div_le_iff₀ (mul_pos (g.homogeneousEnvelope_pos c _) (g.coreCauchyEnvelope_pos c R))).mpr
  exact (g.homogeneousGreen_fixed_error c R hR _ he' N L).trans_eq (by ring)

end M15.Normalized.ComplexGeometry.LogGeometry
