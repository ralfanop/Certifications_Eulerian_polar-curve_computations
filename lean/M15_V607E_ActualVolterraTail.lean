import M15_V590J_RayJost
import M15_V607E_MixedVolterraFamily

noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open MeasureTheory Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour M15.VolterraRemainder

variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

def actualPicard (x : ℝ) (N : ℕ) : ℝ → ℂ :=
  picard (volume.restrict (Ioi x)) d.kernel.K (fun u => d.weight u/q) N

def physicalMass (x : ℝ) : ℝ := ∫ u in Ioi x, ‖d.weight u‖

theorem physicalMass_integrable : IntegrableOn (fun t => ‖d.weight t‖) (Ioi d.R) := by
  apply (d.density_integrable.const_mul d.C).mono'
    d.weight_cont.norm.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (d.weight_bound t).trans_eq (by unfold density; ring)

theorem physicalMass_nonneg (x : ℝ) : 0 ≤ d.physicalMass x :=
  integral_nonneg fun _ => norm_nonneg _

theorem actualWeight_integrable {x : ℝ} (hx : d.R ≤ x) :
    Integrable (fun u => d.weight u/q) (volume.restrict (Ioi x)) := by
  have hw : IntegrableOn d.weight (Ioi x) :=
    (d.physicalMass_integrable.mono_set (Ioi_subset_Ioi hx)).mono'
      d.weight_cont.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  exact hw.div_const q

theorem actualWeight_mass (x : ℝ) :
    (∫ u in Ioi x, ‖d.weight u/q‖) = d.physicalMass x/‖q‖ := by
  simp_rw [norm_div, div_eq_mul_inv, integral_mul_const, physicalMass]

theorem actualPicard_equation {x t : ℝ} (hx : d.R ≤ x) (ht : x ≤ t) :
    d.normalizedJost t = 1 + applyKernel (volume.restrict (Ioi x))
      d.kernel.K (fun u => d.weight u/q) d.normalizedJost t := by
  rw [d.normalizedJost_physical_integral (hx.trans ht)]
  congr 1
  unfold applyKernel
  have hfun : (fun u => d.kernel.K t u * (d.weight u/q*d.normalizedJost u)) =
      (Ioi t).indicator (fun u =>
        (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate u-d.coordinate t)))*
          (P k n c (shifted y u)*Jplus k n (shifted y u))*d.normalizedJost u) := by
    funext u
    change orderedGap d.coordinate q t u * _ = _
    by_cases hu : t < u
    · rw [indicator_of_mem (show u ∈ Ioi t from hu),orderedGap_above _ _ hu.le,
        d.weight_exact (hx.trans (ht.trans hu.le))]
      field_simp [d.nonzero]
      <;> ring
    · rw [indicator_of_not_mem (show u ∉ Ioi t from hu),orderedGap_below _ _ (le_of_not_gt hu),zero_mul]
  rw [hfun,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi ht)]

/-- A weight approximant and its equation defect give an actual solution
error (not merely a formal coefficient identity). -/
theorem actual_perturbed_weight_error {x : ℝ} (hx : d.R ≤ x)
    (hsmall : d.physicalMass x/‖q‖ ≤ 1/2) (v p : ℝ → ℂ)
    (hv : Integrable v (volume.restrict (Ioi x))) (hp : StronglyMeasurable p)
    {D epsilon eta : ℝ} (hD : 0 ≤ D) (heps : 0 ≤ epsilon) (heta : 0 ≤ eta)
    (hvError : (∫ u in Ioi x, ‖d.weight u/q-v u‖) ≤ eta)
    (hpb : ∀ t ≥ x, ‖p t‖ ≤ D)
    (hr : ∀ t ≥ x, ‖p t-(1+applyKernel (volume.restrict (Ioi x)) d.kernel.K v p t)‖ ≤ epsilon) :
    ∀ t ≥ x, ‖d.normalizedJost t-p t‖ ≤ 2*(epsilon+D*eta) := by
  have hs : ∀ᵐ u ∂volume.restrict (Ioi x), u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  let B := ∑' m : ℕ, ((d.C/‖q‖)*d.measure.real univ)^m/(m.factorial:ℝ)
  have hB : 0 ≤ B := (norm_nonneg (d.normalizedJost x)).trans (d.normalizedJost_bounded x)
  have h := solution_perturbed_weight_bound (volume.restrict (Ioi x)) d.kernel.K
    (fun u => d.weight u/q) v d.normalizedJost p (Ici x) d.kernel.cont.stronglyMeasurable
    d.kernel.bound (d.actualWeight_integrable hx) hv d.normalizedJost_meas hp
    hs ⟨x,by simp⟩ hB hD heps heta (A:=1/2) (by norm_num)
    (by rw [actualWeight_mass]; exact hsmall) hvError
    (fun t _ => d.normalizedJost_bounded t) hpb
    (fun t ht => d.actualPicard_equation hx ht) hr
  intro t ht
  convert h t ht using 1 <;> ring

/-- At every point of the actual causal ray, the error after N substitutions
is bounded by the (N+1)-st power of the dimensionless physical tail mass. -/
theorem actualPicard_error {x : ℝ} (hx : d.R ≤ x)
    (hsmall : d.physicalMass x/‖q‖ ≤ 1/2) (N : ℕ) :
    ∀ t ≥ x, ‖d.normalizedJost t - d.actualPicard x N t‖ ≤
      2*(d.physicalMass x/‖q‖)^(N+1) := by
  let A := d.physicalMass x/‖q‖
  let B := ∑' m : ℕ, ((d.C/‖q‖)*d.measure.real univ)^m/(m.factorial:ℝ)
  have hB : 0 ≤ B := (norm_nonneg (d.normalizedJost x)).trans (d.normalizedJost_bounded x)
  have hA : 0 ≤ A := div_nonneg (d.physicalMass_nonneg x) (norm_nonneg q)
  have hs : ∀ᵐ u ∂volume.restrict (Ioi x), u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  exact small_mass_picard_error (volume.restrict (Ioi x)) d.kernel.K
    (fun u => d.weight u/q) d.normalizedJost (Ici x) d.kernel.cont.stronglyMeasurable d.kernel.bound
    (d.weight_cont.div_const q).stronglyMeasurable (d.actualWeight_integrable hx)
    d.normalizedJost_meas hs ⟨x,by simp⟩ hB hA hsmall
    (by rw [actualWeight_mass])
    (fun t _ => d.normalizedJost_bounded t) (fun t ht => d.actualPicard_equation hx ht) N

/-- Positive radial rescaling preserves the causal ray and its cutoff. -/
def rescalePositive (a : ℝ) (ha : 0 < a) : RayData k n c y ((a:ℂ)*q) where
  hk := d.hk
  hn := d.hn
  R := d.R
  Rpos := d.Rpos
  C := d.C
  Cnonneg := d.Cnonneg
  nonzero := mul_ne_zero (by exact_mod_cast ha.ne') d.nonzero
  reg := d.reg
  mass := d.mass
  proj := fun x hx => by
    rw [mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_nonneg ha.le (d.proj x hx)

/-- Rescale a ray at unit imaginary frequency to the true radial
frequency without changing its geometric cutoff. -/
def radialRay (d : RayData k n c y I) (s : ℝ) (hs : 0 < s) :
    RayData k n c y (I/(s:ℂ)) where
  hk := d.hk
  hn := d.hn
  R := d.R
  Rpos := d.Rpos
  C := d.C
  Cnonneg := d.Cnonneg
  nonzero := div_ne_zero I_ne_zero (by exact_mod_cast hs.ne')
  reg := d.reg
  mass := d.mass
  proj := fun x hx => by
    have he : I/(s:ℂ)*Jplus k n (shifted y x) =
      ((1/s:ℝ):ℂ)*(I*Jplus k n (shifted y x)) := by push_cast; ring
    rw [he,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_nonneg (by positivity) (d.proj x hx)

end M15.Normalized.ComplexGeometry.RayData

namespace M15.Normalized.ComplexGeometry

theorem fixed_radial_ray_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) (hy : 0 < (I*phase k n y).im) :
    ∃ R : ℝ, 0 < R ∧ ∀ x > R,
      ∃ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R < x := by
  obtain ⟨d⟩ := rayData_exists hk hn c y I hy
  refine ⟨d.R,d.Rpos,fun x hx => ?_⟩
  exact ⟨d.radialRay _ ((d.Rpos.trans hx).trans_le
    ((scaledGenerator k hk.le n).distance_ge (d.Rpos.trans hx).le)),hx⟩

end M15.Normalized.ComplexGeometry
