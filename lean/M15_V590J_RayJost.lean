import M15_V590J_EulerianTailContour

/-! Explicit Volterra construction on the actual Eulerian shifted
proper-distance end, with the complex metric Jacobian in the source. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open Set Filter Topology Complex MeasureTheory
open scoped Interval ENNReal
namespace M15.GeneralContour

def orderedGap (F : ℝ → ℂ) (q : ℂ) (x t : ℝ) : ℂ :=
  (I/2)*(1-Complex.exp (2*I*q*(F (max x t)-F x)))

theorem orderedGap_below (F : ℝ → ℂ) (q : ℂ) {x t : ℝ} (h : t ≤ x) :
    orderedGap F q x t = 0 := by simp [orderedGap,max_eq_left h]

theorem orderedGap_above (F : ℝ → ℂ) (q : ℂ) {x t : ℝ} (h : x ≤ t) :
    orderedGap F q x t = (I/2)*(1-Complex.exp (2*I*q*(F t-F x))) := by
  rw [orderedGap,max_eq_right h]

theorem orderedGap_cont (F : ℝ → ℂ) (hF : Continuous F) (q : ℂ) :
    Continuous (fun xt : ℝ × ℝ => orderedGap F q xt.1 xt.2) := by
  unfold orderedGap
  fun_prop

theorem exp_projected_bound (q d : ℂ) (h : 0 ≤ (q*d).im) :
    ‖Complex.exp (2*I*q*d)‖ ≤ 1 := by
  rw [Complex.norm_exp,← Real.exp_zero,Real.exp_le_exp]
  have he : (2*I*q*d).re = -2*(q*d).im := by simp [Complex.mul_re,Complex.mul_im]; ring
  linarith

theorem orderedGap_norm (F : ℝ → ℂ) (q : ℂ)
    (hproj : ∀ x t : ℝ, x ≤ t → 0 ≤ (q*(F t-F x)).im) (x t : ℝ) :
    ‖orderedGap F q x t‖ ≤ 1 := by
  have h := exp_projected_bound q (F (max x t)-F x) (hproj x _ (le_max_left _ _))
  have h1 := norm_sub_le (1:ℂ) (Complex.exp (2*I*q*(F (max x t)-F x)))
  rw [norm_one] at h1
  rw [orderedGap,norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
  linarith

def contourKernel (F : ℝ → ℂ) (hF : Continuous F) (q : ℂ)
    (hproj : ∀ x t : ℝ, x ≤ t → 0 ≤ (q*(F t-F x)).im) : OrderedKernel :=
  ⟨orderedGap F q, orderedGap_cont F hF q, orderedGap_norm F q hproj, fun h => orderedGap_below F q h⟩

end M15.GeneralContour

namespace M15.Normalized.ComplexGeometry
open M15.GeneralContour

structure RayData (k : ℝ) (n : ℕ) (c : ℂ) (y : ℝ) (q : ℂ) where
  hk : 0 < k
  hn : 0 < n
  R : ℝ
  Rpos : 0 < R
  C : ℝ
  Cnonneg : 0 ≤ C
  nonzero : q ≠ 0
  reg : ∀ z ∈ stripEnd R |y|, z ∈ regular k n ∧ z ∈ outer k n
  mass : ∀ x ≥ R, ‖P k n c (shifted y x)*Jplus k n (shifted y x)‖ ≤ C/x^6
  proj : ∀ x ≥ R, 0 ≤ (q*Jplus k n (shifted y x)).im

theorem rayData_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (y : ℝ) (q : ℂ)
    (hq : 0 < (q*phase k n y).im) : Nonempty (RayData k n c y q) := by
  obtain ⟨R,C,hR,hC,hm⟩ := strip_weighted_tail hk hn |y| c
  obtain ⟨S,hS,hs⟩ := shifted_J_projected_positive hk hn y hq
  refine ⟨⟨hk,hn,max R S,hR.trans_le (le_max_left _ _),C,hC,?_,?_,?_,?_⟩⟩
  · intro he; simp [he] at hq
  · intro z hz
    exact ⟨(hm z ((le_max_left _ _).trans hz.1) hz.2).1,(hm z ((le_max_left _ _).trans hz.1) hz.2).2.1⟩
  · intro x hx
    have hh := (hm (shifted y x) (by rw [shifted_re]; exact (le_max_left _ _).trans hx) (by simp [shifted_im])).2.2
    simpa [shifted_re] using hh
  · exact fun x hx => hs x ((le_max_right _ _).trans hx)

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d : RayData k n c y q)

def coordinate : ℝ → ℂ := rayDistance k d.hk.le n y d.R

def jac : ℝ → ℂ := rayJac k n y d.R

theorem ray_regular (x : ℝ) : shifted y (max d.R x) ∈ regular k n ∧ shifted y (max d.R x) ∈ outer k n :=
  d.reg _ (by exact ⟨by simp [shifted_re],by simp [shifted_im]⟩)

theorem ray_outer {x : ℝ} (hx : d.R ≤ x) : shifted y x ∈ outer k n :=
  (d.reg _ ⟨by simpa [shifted_re] using hx,by simp [shifted_im]⟩).2

theorem coordinate_cont : Continuous d.coordinate :=
  rayDistance_cont k d.hk.le n y d.R (fun _ hx => d.ray_outer hx)

theorem coordinate_exact {x : ℝ} (hx : d.R ≤ x) :
    d.coordinate x = continuedDistance k d.hk.le n x y :=
  rayDistance_exact k d.hk.le n y d.R |y| d.Rpos (fun z hz => (d.reg z hz).2) le_rfl hx

theorem coordinate_deriv {x : ℝ} (hx : d.R < x) :
    HasDerivAt d.coordinate (Jplus k n (shifted y x)) x :=
  rayDistance_deriv k d.hk.le n y d.R (fun _ hz => d.ray_outer hz) hx

theorem coordinate_order (x t : ℝ) (h : x ≤ t) :
    0 ≤ (q*(d.coordinate t-d.coordinate x)).im :=
  rayDistance_gap k d.hk.le n y d.R (fun _ hz => d.ray_outer hz) q d.proj h

def kernel : OrderedKernel :=
  contourKernel d.coordinate d.coordinate_cont q d.coordinate_order

def weight (x : ℝ) : ℂ := P k n c (shifted y (max d.R x))*d.jac x

theorem weight_cont : Continuous d.weight := by
  have hc : Continuous (fun x : ℝ => shifted y (max d.R x)) := (shifted_cont y).comp (continuous_const.max continuous_id)
  have hp : Continuous (fun x : ℝ => P k n c (shifted y (max d.R x))) :=
    (show ContinuousOn (P k n c) (regular k n) from fun z hz => (P_analytic k n c hz).continuousAt.continuousWithinAt).comp_continuous hc (fun x => (d.ray_regular x).1)
  exact hp.mul (rayJac_cont k n y d.R (fun _ hx => d.ray_outer hx))

theorem weight_exact {x : ℝ} (hx : d.R ≤ x) :
    d.weight x = P k n c (shifted y x)*Jplus k n (shifted y x) := by
  simp [weight,jac,rayJac,max_eq_right hx]

theorem weight_bound (x : ℝ) : ‖d.weight x‖ ≤ d.C/(max d.R x)^6 := by
  unfold weight jac rayJac
  exact d.mass _ (le_max_left _ _)

def density (x : ℝ) : ℝ := ((max d.R x)^6)⁻¹

theorem density_pos (x : ℝ) : 0 < d.density x := by
  unfold density
  exact inv_pos.mpr (pow_pos (d.Rpos.trans_le (le_max_left _ _)) _)

theorem density_cont : Continuous d.density := by
  unfold density
  exact ((continuous_const.max continuous_id).pow 6).inv₀ (fun x => pow_ne_zero _ ((d.Rpos.trans_le (le_max_left _ _)).ne'))

theorem density_integrable : IntegrableOn d.density (Ioi d.R) := by
  have hi : IntegrableOn (fun x : ℝ => x^(-6:ℝ)) (Ioi d.R) := integrableOn_Ioi_rpow_of_lt (by norm_num) d.Rpos
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [density,max_eq_right hx.le,show (-6:ℝ) = -(6:ℝ) by norm_num,Real.rpow_neg (d.Rpos.trans hx).le,
    show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]

def measure : Measure ℝ := (volume.restrict (Ioi d.R)).withDensity (fun x => ENNReal.ofReal (d.density x))

instance finiteMeasure : IsFiniteMeasure d.measure := isFiniteMeasure_withDensity_ofReal d.density_integrable.hasFiniteIntegral

def multiplier (x : ℝ) : ℂ := d.weight x * ((max d.R x:ℝ):ℂ)^6/q

theorem multiplier_cont : Continuous d.multiplier := by
  unfold multiplier
  exact (d.weight_cont.mul (Complex.continuous_ofReal.comp (continuous_const.max continuous_id) |>.pow 6)).div_const _

theorem multiplier_bound (x : ℝ) : ‖d.multiplier x‖ ≤ d.C/‖q‖ := by
  have hx : 0 < max d.R x := d.Rpos.trans_le (le_max_left _ _)
  rw [multiplier,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.le]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (le_div_iff₀ (pow_pos hx _)).mp (d.weight_bound x)

theorem density_multiplier (x : ℝ) : (d.density x:ℂ)*d.multiplier x = d.weight x/q := by
  unfold density multiplier
  push_cast
  have hx : (max d.R x:ℝ) ≠ 0 := (d.Rpos.trans_le (le_max_left _ _)).ne'
  have hxc : ((max d.R x:ℝ):ℂ)≠0 := by exact_mod_cast hx
  field_simp [hxc,d.nonzero]

def normalizedJost : ℝ → ℂ := volterraSolution d.kernel d.measure d.multiplier

def jost (x : ℝ) : ℂ := Complex.exp (I*q*d.coordinate x)*d.normalizedJost x

theorem normalizedJost_bounded (x : ℝ) :
    ‖d.normalizedJost x‖ ≤ ∑' m : ℕ, ((d.C/‖q‖)*d.measure.real univ)^m/(m.factorial:ℝ) :=
  volterraSolution_bound d.kernel d.measure d.multiplier d.multiplier_cont _ d.multiplier_bound x

theorem normalizedJost_meas : StronglyMeasurable d.normalizedJost :=
  volterraSolution_meas d.kernel d.measure d.multiplier d.multiplier_cont _ d.multiplier_bound

theorem normalizedJost_equation (x : ℝ) :
    d.normalizedJost x = 1 + ∫ t, orderedGap d.coordinate q x t*d.multiplier t*d.normalizedJost t ∂d.measure :=
  volterraSolution_equation d.kernel d.measure d.multiplier d.multiplier_cont _ d.multiplier_bound x

theorem normalizedJost_tendsto : Tendsto d.normalizedJost atTop (𝓝 1) :=
  volterraSolution_normalized d.kernel d.measure d.multiplier d.multiplier_cont _ d.multiplier_bound

theorem jost_normalized : Tendsto (fun x => Complex.exp (-(I*q*d.coordinate x))*d.jost x) atTop (𝓝 1) := by
  apply d.normalizedJost_tendsto.congr'
  filter_upwards [] with x
  rw [jost,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem jost_ne_zero : d.jost ≠ 0 := by
  intro he
  have ht := d.jost_normalized
  simp only [he,Pi.zero_apply,mul_zero] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

theorem normalizedJost_unique (f : ℝ → ℂ) (hf : StronglyMeasurable f)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B)
    (he : ∀ x, f x = 1+∫ t, orderedGap d.coordinate q x t*d.multiplier t*f t ∂d.measure) :
    f = d.normalizedJost :=
  solution_unique d.kernel d.measure d.multiplier d.multiplier_cont _ d.multiplier_bound f hf B hb he

theorem normalizedJost_physical_integral {x : ℝ} (hx : d.R ≤ x) :
    d.normalizedJost x = 1 + ∫ t in Ioi x,
      (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate t-d.coordinate x)))*
        (P k n c (shifted y t)*Jplus k n (shifted y t))*d.normalizedJost t := by
  rw [d.normalizedJost_equation]
  congr 1
  unfold measure
  rw [integral_withDensity_eq_integral_toReal_smul d.density_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun t => (ENNReal.ofReal (d.density t)).toReal •
      (orderedGap d.coordinate q x t*d.multiplier t*d.normalizedJost t)) =
      (Ioi x).indicator (fun t =>
      (I/(2*q))*(1-Complex.exp (2*I*q*(d.coordinate t-d.coordinate x)))*
        (P k n c (shifted y t)*Jplus k n (shifted y t))*d.normalizedJost t) := by
    funext t
    by_cases ht : x < t
    · rw [indicator_of_mem (show t ∈ Ioi x from ht),ENNReal.toReal_ofReal (d.density_pos t).le,Complex.real_smul]
      rw [show (d.density t:ℂ)*(orderedGap d.coordinate q x t*d.multiplier t*d.normalizedJost t) =
        orderedGap d.coordinate q x t*((d.density t:ℂ)*d.multiplier t)*d.normalizedJost t by ring,
        d.density_multiplier,d.weight_exact (hx.trans ht.le),orderedGap_above _ _ ht.le]
      field_simp [d.nonzero]
    · rw [indicator_of_not_mem (show t ∉ Ioi x from ht),orderedGap_below _ _ (le_of_not_gt ht),zero_mul,zero_mul,smul_zero]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,Set.inter_eq_left.mpr (Ioi_subset_Ioi hx)]

end RayData

theorem actual_lower_rayJost {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {y : ℝ} (hy : 0 < y) (hangle : 2*(n:ℝ)*k*y < Real.pi) :
    ∃ q : ℂ, 0 < q.re ∧ q.im < 0 ∧ ∃ d : RayData k n c y q,
      d.jost ≠ 0 ∧ Tendsto (fun x => Complex.exp (-(I*q*d.coordinate x))*d.jost x) atTop (𝓝 1) := by
  obtain ⟨q,hqr,hqi,hq⟩ := phase_contains_lower hk hn hy hangle
  obtain ⟨d⟩ := rayData_exists hk hn c y q hq
  exact ⟨q,hqr,hqi,d,d.jost_ne_zero,d.jost_normalized⟩

end M15.Normalized.ComplexGeometry
