import M15_V590R_CubicObstruction
import M15_V590R_JostDifferential

noncomputable section
set_option maxHeartbeats 700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

theorem uncoupled_cross_re (base : Profile) {r : ℝ} (hr : 0 < r) :
    (laplaceCross base 0 0 r).re =
      -r-r^2*(∫ x in Ioi (0:ℝ), reducedProduct base 0 0 r x).re := by
  have h := laplaceCross_integral base 0 0 hr
  have he := reducedProduct_subtraction base 0 0 hr
  have h' : laplaceCross base 0 0 r = -(r:ℂ)-(r:ℂ)^2*(∫ x in Ioi (0:ℝ), reducedProduct base 0 0 r x) := by
    rw [h,he]
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
    ring
  rw [h']
  simp [Complex.sub_re,Complex.neg_re,pow_two,Complex.mul_re,Complex.mul_im]

theorem uncoupled_impedance_difference_re (base : Profile) {r : ℝ} (hr : 0 < r) :
    (laplaceImpedance base 0 0 r-laplaceImpedance base 0 0 0).re =
      (-r-r^2*(∫ x in Ioi (0:ℝ), reducedProduct base 0 0 r x).re)/
      ((laplaceA base 0 0 0).re*(laplaceA base 0 0 r).re) := by
  have ha : (laplaceA base 0 0 0).re ≠ 0 := by have := positive_laplaceA_one_le base le_rfl; linarith
  have har : (laplaceA base 0 0 r).re ≠ 0 := by have := positive_laplaceA_one_le base hr.le; linarith
  have hreal (s : ℝ) (hs : 0 ≤ s) : laplaceA base 0 0 s = ((laplaceA base 0 0 s).re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa using positive_laplaceA_real base hs
  have hA : laplaceA base 0 0 0 ≠ 0 := by rw [hreal 0 le_rfl]; exact_mod_cast ha
  have hAr : laplaceA base 0 0 r ≠ 0 := by rw [hreal r hr.le]; exact_mod_cast har
  have he : laplaceImpedance base 0 0 r-laplaceImpedance base 0 0 0 =
      laplaceCross base 0 0 r/(laplaceA base 0 0 0*laplaceA base 0 0 r) := by
    unfold laplaceImpedance laplaceCross
    field_simp [hA,hAr]
    ring
  rw [he,hreal 0 le_rfl,hreal r hr.le,← Complex.ofReal_mul,Complex.div_ofReal_re,uncoupled_cross_re base hr]
  simp only [Complex.ofReal_re]

theorem uncoupled_centerLaplace (g : M15.Normalized.Generator) {s : ℝ} (hs : 0 ≤ s) :
    centerLaplace g s hs = (laplaceA g.scatteringProfile 0 0 (s/2)).re := by
  have he : (laplaceWave (s/2)).val=imaginaryWave s := by
    simp [laplaceWave,imaginaryWave,max_eq_left (show 0 ≤ s/2 by positivity)]; ring
  have h : laplaceSol g.scatteringProfile 0 0 (s/2) 0 = sol 0 g.scatteringProfile 0 0 (imaginaryWave s) (imaginaryWave_nonneg hs) 0 := by
    unfold laplaceSol
    congr 1
  simpa [centerLaplace,laplaceA,rightData,laplaceSol] using congrArg Complex.re h.symm

theorem uncoupled_laplaceA_convex (g : M15.Normalized.Generator) {r : ℝ} (hr : 0 < r) :
    0 ≤ (laplaceA g.scatteringProfile 0 0 0).re-2*(laplaceA g.scatteringProfile 0 0 r).re+
      (laplaceA g.scatteringProfile 0 0 (2*r)).re := by
  have h := full_second_difference_ge_first 0 g.scatteringProfile (show 0 ≤ 2*r by positivity) 0
  have hh := (iterR_triple 0 g.scatteringProfile (show 0 ≤ 2*r by positivity) 1 0).convex
  have h' : 0 ≤ centerSecond g (2*r) (by positivity) := hh.trans h
  unfold centerSecond at h'
  rw [uncoupled_centerLaplace,uncoupled_centerLaplace,uncoupled_centerLaplace] at h'
  simpa [show 2*r/2=r by ring,show 2*(2*r)/2=2*r by ring] using h'

theorem uncoupled_laplaceA_no_second_bound (g : M15.Normalized.Generator) :
    ¬ ∃ K δ : ℝ, 0 < δ ∧ ∀ r > 0, r < δ →
      (laplaceA g.scatteringProfile 0 0 0).re-2*(laplaceA g.scatteringProfile 0 0 r).re+
      (laplaceA g.scatteringProfile 0 0 (2*r)).re ≤ K*r^2 := by
  rintro ⟨K,δ,hδ,h⟩
  apply actual_uncoupled_no_quadratic_bound g
  refine ⟨K/4,2*δ,by positivity,fun s hs hsδ => ?_⟩
  have h' := h (s/2) (by positivity) (by linarith)
  unfold centerSecond
  rw [uncoupled_centerLaplace,uncoupled_centerLaplace,uncoupled_centerLaplace]
  simpa [show 2*(s/2)=s by ring,show 2*s/2=s by ring,show K*(s/2)^2=K/4*s^2 by ring] using h'

theorem actual_uncoupled_impedance_no_cubic_bound (g : M15.Normalized.Generator)
    (hMom : Integrable (fun y => (b y)^2) g.scatteringProfile.measure)
    (C : ℝ) (hC : 0 ≤ C) (hv : ∀ x : ℝ, ‖Parametric.physicalPotential g.scatteringProfile 0 0 x‖ ≤ C/(1+|x|)^4) :
    letI := moment2_finite _ hMom
    let A := fun r => (laplaceA g.scatteringProfile 0 0 r).re
    let I₀ := (thresholdI g.scatteringProfile 0 0).re
    let a₁ := (solutionDerivative g.scatteringProfile 0 0 0).re
    ¬ ∃ M δ : ℝ, 0 < δ ∧ ∀ r > 0, r < δ →
      ((laplaceImpedance g.scatteringProfile 0 0 r-laplaceImpedance g.scatteringProfile 0 0 0).re+
        r/(A 0)^2-(-I₀/(A 0)^2+a₁/(A 0)^3)*r^2)/r^3 ≤ M := by
  dsimp only
  letI := moment2_finite _ hMom
  let A := fun r => (laplaceA g.scatteringProfile 0 0 r).re
  let I := fun r => (∫ x in Ioi (0:ℝ), reducedProduct g.scatteringProfile 0 0 r x).re
  let I₀ := (thresholdI g.scatteringProfile 0 0).re
  let a₁ := (solutionDerivative g.scatteringProfile 0 0 0).re
  have hd : Tendsto (fun r : ℝ => (A r-A 0)/r) (𝓝[>] (0:ℝ)) (𝓝 a₁) := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (laplaceA_derivative g.scatteringProfile 0 0)
    simpa [A,a₁,Function.comp_def,Complex.div_ofReal_re,Complex.sub_re] using ht
  intro h
  apply uncoupled_laplaceA_no_second_bound g
  apply cubic_bound_forces_second_bound A I a₁ I₀
    (fun r hr => positive_laplaceA_one_le _ hr)
    (fun r hr => positive_laplaceA_le_zero _ hr)
    (fun r hr => reducedProduct_integral_positive_le _ C hC hv hr.le) hd
    (fun r hr => uncoupled_laplaceA_convex g hr)
  obtain ⟨M,δ,hδ,hM⟩ := h
  refine ⟨M,δ,hδ,fun r hr hrδ => ?_⟩
  have h' := hM r hr hrδ
  rw [uncoupled_impedance_difference_re _ hr] at h'
  exact h'

end M15.Threshold
