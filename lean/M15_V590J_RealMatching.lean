import M15_V590J_RayNormalization
import M15_V590I_ResonanceCriterion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact identification at zero distortion, by changing variables in the
physical Volterra equation. The cutoff is only a clamping of the
parameter domain; the entire outgoing infinite tail is retained. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}

theorem coordinate_clamp (d : RayData k n c y q) (x : ℝ) :
    d.coordinate x = d.coordinate (max d.R x) := by
  unfold coordinate rayDistance
  rw [max_eq_right (le_max_left _ _)]

theorem kernel_clamp (d : RayData k n c y q) (x t : ℝ) :
    orderedGap d.coordinate q x t = orderedGap d.coordinate q (max d.R x) t := by
  unfold orderedGap
  rw [d.coordinate_clamp x]
  congr 3
  rw [d.coordinate_clamp (max x t),d.coordinate_clamp (max (max d.R x) t)]
  simp only [← max_assoc,max_self]

theorem weighted_integral (d : RayData k n c y q) (f : ℝ → ℂ) (x : ℝ) :
    (∫ t, orderedGap d.coordinate q x t*d.multiplier t*f t ∂d.measure) =
    ∫ t in Ioi (max d.R x), (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate t-d.coordinate (max d.R x))))*
        (P k n c (shifted y t)*Jplus k n (shifted y t))*f t := by
  have hx : d.R ≤ max d.R x := le_max_left _ _
  simp only [d.kernel_clamp x]
  unfold measure
  rw [integral_withDensity_eq_integral_toReal_smul d.density_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun t => (ENNReal.ofReal (d.density t)).toReal •
      (orderedGap d.coordinate q (max d.R x) t*d.multiplier t*f t)) =
      (Ioi (max d.R x)).indicator (fun t =>
      (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate t-d.coordinate (max d.R x))))*
        (P k n c (shifted y t)*Jplus k n (shifted y t))*f t) := by
    funext t
    by_cases ht : max d.R x < t
    · rw [indicator_of_mem (show t ∈ Ioi (max d.R x) from ht),ENNReal.toReal_ofReal (d.density_pos t).le,Complex.real_smul]
      rw [show (d.density t:ℂ)*(orderedGap d.coordinate q (max d.R x) t*d.multiplier t*f t) =
        orderedGap d.coordinate q (max d.R x) t*((d.density t:ℂ)*d.multiplier t)*f t by ring,
        d.density_multiplier,d.weight_exact (hx.trans ht.le),orderedGap_above _ _ ht.le]
      field_simp [d.nonzero]
    · rw [indicator_of_not_mem (show t ∉ Ioi (max d.R x) from ht),orderedGap_below _ _ (le_of_not_gt ht),zero_mul,zero_mul,smul_zero]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,Set.inter_eq_left.mpr (Ioi_subset_Ioi hx)]

variable {w : UpperWave} (d : RayData k n c 0 w.q)
def realGenerator : Generator := scaledGenerator k d.hk.le n

theorem coordinate_real (x : ℝ) :
    d.coordinate x = (d.realGenerator.distance (max d.R x):ℂ) := by
  rw [d.coordinate_clamp x,d.coordinate_exact (le_max_left _ _),continuedDistance_real]
  rfl

theorem shifted_zero (x : ℝ) : shifted 0 x = (x:ℂ) := by simp [shifted]

theorem jac_real {x : ℝ} (hx : d.R ≤ x) :
    Jplus k n (shifted 0 x) = (d.realGenerator.D x:ℂ) := by
  rw [shifted_zero]
  exact Jplus_real k d.hk.le n (d.Rpos.trans_le hx) (by simpa [shifted_zero] using d.ray_outer hx)

theorem potential_real (x : ℝ) :
    P k n c (shifted 0 x) =
    Parametric.physicalPotential d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance x) := by
  rw [shifted_zero,P,scaledV_real k d.hk.le,scaledW_real k d.hk.le]
  simp [Parametric.physicalPotential,realGenerator,Generator.scatteringProfile]

theorem distance_image (a : ℝ) :
    d.realGenerator.distance '' Ioi a = Ioi (d.realGenerator.distance a) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact d.realGenerator.distance_strictMono hx
  · intro ht
    obtain ⟨x,rfl⟩ := d.realGenerator.distance_surjective t
    exact ⟨x,d.realGenerator.distance_strictMono.lt_iff_lt.mp ht,rfl⟩

def physicalCandidate (x : ℝ) : ℂ :=
  solution w d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance (max d.R x))

theorem physicalCandidate_equation (x : ℝ) :
    d.physicalCandidate x = 1+∫ t, orderedGap d.coordinate w.q x t*d.multiplier t*d.physicalCandidate t ∂d.measure := by
  let a := max d.R x
  let g := d.realGenerator
  let f := fun s => physicalGap w (g.distance a) s *
    Parametric.physicalPotential g.scatteringProfile 1 c s * solution w g.scatteringProfile 1 c s
  rw [d.weighted_integral]
  change solution w g.scatteringProfile 1 c (g.distance a) = 1+_
  rw [solution_equation]
  congr 1
  change (∫ s, f s) = _
  have hcut : f = (Ioi (g.distance a)).indicator f := by
    funext s
    by_cases hs : g.distance a < s
    · rw [indicator_of_mem (show s ∈ Ioi (g.distance a) from hs)]
    · rw [indicator_of_not_mem (show s ∉ Ioi (g.distance a) from hs)]
      unfold f physicalGap
      rw [gapKernel_below w (le_of_not_gt hs)]
      simp
  conv_lhs => rw [hcut,integral_indicator measurableSet_Ioi,← d.distance_image a]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (g.distance_deriv t).hasDerivWithinAt) g.distance_strictMono.injective.injOn f]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hRt : d.R ≤ t := (le_max_left _ _).trans ht.le
  have hRa : d.R ≤ a := le_max_left _ _
  dsimp only
  rw [abs_of_pos (g.D_pos t),Complex.real_smul]
  unfold f
  rw [physicalGap_exact _ _ _ (g.distance_strictMono.monotone ht.le),d.coordinate_real t,d.coordinate_real a,
    max_eq_right hRt,max_eq_right hRa,d.potential_real,d.jac_real hRt]
  unfold physicalCandidate
  rw [max_eq_right hRt,Complex.ofReal_sub]
  ring

theorem normalized_real_matching :
    d.physicalCandidate = d.normalizedJost := by
  apply d.normalizedJost_unique (d.physicalCandidate)
    (((solution_cont w d.realGenerator.scatteringProfile 1 c).comp
    (d.realGenerator.distance_cont.comp (continuous_const.max continuous_id))).stronglyMeasurable)
    (∑' j : ℕ, (scaledBound w 1 c*d.realGenerator.scatteringProfile.measure.real univ)^j/(j.factorial:ℝ))
    (fun x => solution_bound w d.realGenerator.scatteringProfile 1 c _)
  exact d.physicalCandidate_equation

theorem jost_real_matching (x : ℝ) (hx : d.R ≤ x) :
    d.jost x = rightJost w d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance x) := by
  rw [jost,← d.normalized_real_matching,d.coordinate_real,max_eq_right hx]
  unfold physicalCandidate rightJost expPhase
  rw [max_eq_right hx]

theorem momentum_real_matching (x : ℝ) (hx : d.R < x) :
    d.spatialMomentum x = deriv (rightJost w d.realGenerator.scatteringProfile 1 c) (d.realGenerator.distance x) := by
  have h := d.jost_deriv hx
  have h' := ((rightJost_deriv w d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance x)).scomp x
    (d.realGenerator.distance_deriv x))
  have he : d.jost =ᶠ[𝓝 x] (fun t => rightJost w d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance t)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact d.jost_real_matching t ht.le
  have hEq := h.unique (h'.congr_of_eventuallyEq he)
  rw [d.jac_real hx.le] at hEq
  rw [(rightJost_deriv w d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance x)).deriv]
  have hD : (d.realGenerator.D x:ℂ) ≠ 0 := by exact_mod_cast (d.realGenerator.D_pos x).ne'
  rw [Complex.real_smul] at hEq
  exact mul_left_cancel₀ hD hEq

end M15.Normalized.ComplexGeometry.RayData
