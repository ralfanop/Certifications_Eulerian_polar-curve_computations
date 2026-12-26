import M15_V590Q_CoreOperators

noncomputable section
set_option maxHeartbeats 950000
open Set Complex Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def projectiveBCF (R : ℝ) (ζ : ℂ) : BKernel :=
  g.coreCrossBCF c R (energy ζ)+g.admittance c ζ • g.coreEvenBCF c R (energy ζ)+
    g.impedance c ζ • g.coreOddBCF c R (energy ζ)

def projectiveOp (R : ℝ) (ζ : ℂ) : g.CoreOp c R :=
  g.crossOp c R (energy ζ)+g.admittance c ζ • g.evenOp c R (energy ζ)+
    g.impedance c ζ • g.oddOp c R (energy ζ)

theorem projectiveOp_lift (R : ℝ) (ζ : ℂ) :
    g.projectiveOp c R ζ = g.coreLift c R (g.projectiveBCF c R ζ) := by
  simp [projectiveOp,projectiveBCF,crossOp,evenOp,oddOp]

theorem projectiveBCF_apply (R : ℝ) {ζ : ℂ} (he : energy ζ ∈ ball 0 R) (hw : g.W c ζ ≠ 0) (x y : ℝ) :
    g.projectiveBCF c R ζ (x,y) = damping (g.coreExponent c R) x*damping (g.coreExponent c R) y*g.green c x y ζ := by
  rw [g.projective_green c hw]
  simp only [projectiveBCF,BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,
    g.coreCrossBCF_apply c R he,g.coreEvenBCF_apply c R he,g.coreOddBCF_apply c R he]
  ring

theorem projectiveOp_ae (R : ℝ) {ζ : ℂ} (he : energy ζ ∈ ball 0 R) (hw : g.W c ζ ≠ 0)
    (f : WeightedL2 (g.coreWeight c R)) :
    (fun x => g.projectiveOp c R ζ f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
      fun x => ∫ y, g.green c x y ζ*f y := by
  rw [g.projectiveOp_lift]
  exact g.coreLift_ae c R _ _ (g.projectiveBCF_apply c R he hw) f

def coreDomain (R : ℝ) : Set ℂ := energy ⁻¹' ball 0 R

theorem energy_entire : AnalyticOnNhd ℂ energy univ :=
  fun _ _ => analyticAt_cexp.pow 2

theorem coreDomain_open (R : ℝ) : IsOpen (coreDomain R) :=
  isOpen_ball.preimage ((continuous_iff_continuousOn_univ.mpr energy_entire.continuousOn))

theorem coreDomain_spec (R : ℝ) {ζ : ℂ} :
    ζ ∈ coreDomain R ↔ energy ζ ∈ ball 0 R := Iff.rfl

theorem projectiveOp_meromorphic (R : ℝ) :
    MeromorphicOn (g.projectiveOp c R) (coreDomain R) := by
  have hE := energy_entire.mono (subset_univ (coreDomain R))
  have hmap : MapsTo energy (coreDomain R) (ball 0 R) := fun _ h => h
  have ha : MeromorphicOn (g.admittance c) (coreDomain R) := fun z _ => g.admittance_meromorphic c z (mem_univ _)
  have hi : MeromorphicOn (g.impedance c) (coreDomain R) := fun z _ => g.impedance_meromorphic c z (mem_univ _)
  exact (((g.crossOp_analytic c R).comp hE hmap).meromorphicOn.add
    (ha.smul
      (((g.evenOp_analytic c R).comp hE hmap).meromorphicOn))).add
    (hi.smul
      (((g.oddOp_analytic c R).comp hE hmap).meromorphicOn))

theorem projectiveOp_regular (R : ℝ) {ζ : ℂ} (he : ζ ∈ coreDomain R) (hw : g.W c ζ ≠ 0) :
    AnalyticAt ℂ (g.projectiveOp c R) ζ := by
  have hE := energy_entire ζ (mem_univ _)
  obtain ⟨hA,hB⟩ := g.center_ne_of_W c hw
  have hb := g.centerB_analytic c ζ (mem_univ _)
  have ha := g.centerA_analytic c ζ (mem_univ _)
  exact ((((g.crossOp_analytic c R _ he).comp hE).add
    ((ha.div hb hB).smul ((g.evenOp_analytic c R _ he).comp hE)))).add
    ((hb.div ha hA).smul ((g.oddOp_analytic c R _ he).comp hE))

theorem projectiveOp_deck_equal (R : ℝ) (j : ℤ) {ζ : ℂ}
    (h : g.deckCross c j ζ=0) (hw : g.W c ζ ≠ 0) (hw' : g.W c (deck j ζ) ≠ 0) :
    g.projectiveOp c R ζ = g.projectiveOp c R (deck j ζ) := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hw
  obtain ⟨hA,hB⟩ := g.center_ne_of_W c hw'
  have hh : g.centerA c ζ*g.centerB c (deck j ζ) = g.centerA c (deck j ζ)*g.centerB c ζ :=
    sub_eq_zero.mp h
  have hi := (projective_ratio_iff ha hA).mpr hh
  have hj := (projective_admittance_iff hb hB).mpr hh
  simp only [projectiveOp,energy,deck_exp]
  unfold impedance admittance
  rw [hi,hj]

theorem projectiveOp_period (R : ℝ) (j : ℤ) (h : j ∈ g.deckPeriodSubgroup c) {ζ : ℂ}
    (hw : g.W c ζ ≠ 0) (hw' : g.W c (deck j ζ) ≠ 0) :
    g.projectiveOp c R ζ = g.projectiveOp c R (deck j ζ) :=
  g.projectiveOp_deck_equal c R j (h ζ) hw hw'

end M15.Normalized.ComplexGeometry.LogGeometry
