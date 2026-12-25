import M15_Jost540_FullLineThreshold

/-! The two energy inequalities in Eq. (1312), as a general analytic lemma.
The boundary term at infinity is explicitly controlled. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.NodeInequality

theorem finite_node_bound (u du : ℝ → ℝ) (a x : ℝ) (hax : a ≤ x)
    (hu : ∀ y, HasDerivAt u (du y) y) (hdu : Continuous du) (ha : u a=0) :
    u x^2 ≤ (x-a)*(∫ y in a..x, du y^2) := by
  rcases hax.eq_or_lt with e|h
  · subst x; simp [ha]
  let L := x-a
  have hL : 0 < L := sub_pos.mpr h
  let c := u x/L
  have hc : c*L = u x := div_mul_cancel₀ _ hL.ne'
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hu y)
    (hdu.intervalIntegrable a x)
  rw [ha,sub_zero] at hI
  have hn := intervalIntegral.integral_nonneg (μ := volume) hax (fun y _ => sq_nonneg (du y-c))
  have he : (fun y => (du y-c)^2) = fun y => du y^2-2*c*du y+c^2 := by
    funext y; ring
  rw [he,intervalIntegral.integral_add,
    intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,hI,
    intervalIntegral.integral_const,smul_eq_mul] at hn
  · change 0 ≤ (∫ y in a..x, du y^2)-2*c*u x+L*c^2 at hn
    have hp := mul_nonneg hL.le hn
    rw [← hc] at hp
    change u x^2 ≤ L*(∫ y in a..x, du y^2)
    rw [← hc]
    nlinarith only [hp]
  · exact (hdu.pow 2).intervalIntegrable _ _
  · exact (continuous_const.mul hdu).intervalIntegrable _ _
  · exact ((hdu.pow 2).sub (continuous_const.mul hdu)).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

theorem infinite_node_bound (u du : ℝ → ℝ) (a x : ℝ) (hax : a ≤ x)
    (hu : ∀ y, HasDerivAt u (du y) y) (hdu : Continuous du) (ha : u a=0)
    (hI : IntegrableOn (fun y => du y^2) (Ioi a)) :
    u x^2 ≤ (x-a)*(∫ y in Ioi a, du y^2) := by
  refine (finite_node_bound u du a x hax hu hdu ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hax)
  rw [intervalIntegral.integral_of_le hax]
  exact setIntegral_mono_set hI (ae_of_all _ fun y => sq_nonneg (du y))
    (Ioc_subset_Ioi_self.eventuallyLE)

theorem node_weighted_bound (u du v : ℝ → ℝ) (a : ℝ)
    (hu : ∀ y, HasDerivAt u (du y) y) (hdu : Continuous du) (ha : u a=0)
    (hI : IntegrableOn (fun y => du y^2) (Ioi a)) (hv : ∀ x, 0 ≤ v x)
    (hV : IntegrableOn (fun x => v x*u x^2) (Ioi a))
    (hM : IntegrableOn (fun x => (x-a)*v x) (Ioi a)) :
    (∫ x in Ioi a, v x*u x^2) ≤
      (∫ x in Ioi a, (x-a)*v x)*(∫ y in Ioi a, du y^2) := by
  rw [← integral_mul_const]
  apply integral_mono_ae hV (hM.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hb := mul_le_mul_of_nonneg_left
    (infinite_node_bound u du a x hx.le hu hdu ha hI) (hv x)
  convert hb using 1; ring

theorem tail_energy_identity (u du V : ℝ → ℝ) (a : ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (ha : u a=0)
    (hI : IntegrableOn (fun x => du x^2) (Ioi a))
    (hV : IntegrableOn (fun x => V x*u x^2) (Ioi a))
    (ht : Tendsto (fun x => u x*du x) atTop (𝓝 0)) :
    (∫ x in Ioi a, du x^2) = -(∫ x in Ioi a, V x*u x^2) := by
  have hd (x : ℝ) : HasDerivAt (fun x => u x*du x)
      (du x^2+V x*u x^2) x := by
    convert (hu x).mul (hdu x) using 1
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd a).continuousAt.continuousWithinAt (fun x _ => hd x) (hI.add hV) ht
  rw [integral_add hI hV,ha,zero_mul,sub_zero] at h
  linarith

theorem tail_energy_upper (u du V v : ℝ → ℝ) (a : ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x) (hdu : ∀ x, HasDerivAt du (V x*u x) x)
    (ha : u a=0)
    (hI : IntegrableOn (fun x => du x^2) (Ioi a))
    (hV : IntegrableOn (fun x => V x*u x^2) (Ioi a))
    (hvI : IntegrableOn (fun x => v x*u x^2) (Ioi a))
    (hVlow : ∀ x ≥ a, -V x ≤ v x)
    (ht : Tendsto (fun x => u x*du x) atTop (𝓝 0)) :
    (∫ x in Ioi a, du x^2) ≤ ∫ x in Ioi a, v x*u x^2 := by
  rw [tail_energy_identity u du V a hu hdu ha hI hV ht,← integral_neg]
  apply integral_mono_ae hV.neg hvI
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change -(V x*u x^2) ≤ v x*u x^2
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (hVlow x hx.le) (sq_nonneg _)

end M15.NodeInequality
