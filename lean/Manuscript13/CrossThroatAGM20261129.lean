import Mathlib
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean

/-! Real Landen substitution on the positive half-line. The
arithmetic-geometric iteration is Mathlib's NNReal.agm; the integral
invariance is proved directly, rather than assumed. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.CrossThroatAGM20261129
noncomputable section

def periodIntegrand (a b t : ℝ) : ℝ :=
  1 / Real.sqrt ((t^2+a^2)*(t^2+b^2))
def period (a b : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), periodIntegrand a b t
def landen (a b t : ℝ) : ℝ := (t-a*b/t)/2

theorem landen_deriv (a b t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
    HasDerivWithinAt (landen a b) ((1+a*b/t^2)/2) (Ioi 0) t := by
  have ht' : 0 < t := ht
  have h := ((hasDerivAt_id t).sub
    ((hasDerivAt_const t (a*b)).div (hasDerivAt_id t) (ne_of_gt ht))).div_const 2
  convert h.hasDerivWithinAt using 1
  · rfl
  · simp [id_eq]
    field_simp [ne_of_gt ht']
    <;> ring

theorem landen_inj (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    InjOn (landen a b) (Ioi 0) := by
  intro x hx y hy h
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  unfold landen at h
  field_simp [ne_of_gt hx',ne_of_gt hy'] at h
  have hz : (x-y)*(x*y+a*b) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

theorem landen_image (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    landen a b '' Ioi 0 = univ := by
  apply Set.eq_univ_of_forall
  intro x
  let s := Real.sqrt (x^2+a*b)
  have hs : s^2 = x^2+a*b := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ht : 0 < x+s := by
    by_contra! hh
    have hp : s ≤ -x := by linarith
    nlinarith [mul_pos ha hb, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ -x+s by linarith)]
  refine ⟨x+s,ht,?_⟩
  unfold landen
  field_simp [ne_of_gt ht]
  nlinarith [hs]

theorem landen_squares (a b t : ℝ) (ht : 0 < t) :
    ((t^2+a^2)*(t^2+b^2)) =
      4*t^2*(landen a b t ^ 2 + ((a+b)/2)^2) := by
  unfold landen
  field_simp [ne_of_gt ht]
  <;> ring

theorem landen_jacobian_weight (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    |(1+a*b/t^2)/2| * periodIntegrand ((a+b)/2) (Real.sqrt (a*b)) (landen a b t) =
      periodIntegrand a b t * 2 := by
  have hab : 0 < a*b := mul_pos ha hb
  have hm : 0 < (a+b)/2 := by positivity
  have h1 : 0 < landen a b t ^ 2 + ((a+b)/2)^2 := by positivity
  have h2 : 0 < landen a b t ^ 2 + a*b := by positivity
  have hs : Real.sqrt (landen a b t ^ 2+a*b) = (t+a*b/t)/2 := by
    apply (Real.sqrt_eq_iff_eq_sq h2.le (by positivity : 0 ≤ (t+a*b/t)/2)).2
    unfold landen
    field_simp [ne_of_gt ht]
    <;> ring
  have hd : Real.sqrt ((t^2+a^2)*(t^2+b^2)) =
      2*t*Real.sqrt (landen a b t ^ 2+((a+b)/2)^2) := by
    rw [landen_squares a b t ht,Real.sqrt_mul (by positivity : 0 ≤ 4*t^2)]
    have h : Real.sqrt (4*t^2) = 2*t := by
      rw [show 4*t^2 = (2*t)^2 by ring,Real.sqrt_sq (by positivity)]
    rw [h]
  unfold periodIntegrand
  rw [abs_of_pos (by positivity),Real.sq_sqrt hab.le,
    Real.sqrt_mul h1.le,hs,hd]
  have hn : 0 < (t+a*b/t)/2 := by positivity
  field_simp [ne_of_gt ht,ne_of_gt (Real.sqrt_pos.2 h1),ne_of_gt hn]
  <;> ring

theorem period_even (a b t : ℝ) : periodIntegrand a b (-t) = periodIntegrand a b t := by
  simp [periodIntegrand]

theorem period_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (periodIntegrand a b) := by
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  have h := (integrable_inv_one_add_mul_sq (b := m⁻¹) (inv_ne_zero hm.ne')).const_mul (m^2)⁻¹
  apply h.mono'
  · unfold periodIntegrand
    have hden (t : ℝ) : Real.sqrt ((t^2+a^2)*(t^2+b^2)) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    exact (continuous_const.div (Real.continuous_sqrt.comp
      ((continuous_id.pow 2 |>.add continuous_const).mul
        (continuous_id.pow 2 |>.add continuous_const))) hden).aestronglyMeasurable
  · filter_upwards [] with t
    have hma : m ≤ a := min_le_left _ _
    have hmb : m ≤ b := min_le_right _ _
    have hA : t^2+m^2 ≤ t^2+a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hma) (show 0 ≤ a+m by positivity)]
    have hB : t^2+m^2 ≤ t^2+b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hmb) (show 0 ≤ b+m by positivity)]
    have hp : (t^2+m^2)^2 ≤ (t^2+a^2)*(t^2+b^2) := by
      simpa [pow_two] using mul_le_mul hA hB (by positivity) (by positivity)
    have hd := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (by positivity : 0 ≤ t^2+m^2)] at hd
    unfold periodIntegrand
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 1/(t^2+m^2) := one_div_le_one_div_of_le (by positivity) hd
      _ = _ := by
        have hd' : 1+(m⁻¹*t)^2 ≠ 0 := by positivity
        field_simp [hm.ne',hd',show t^2+m^2 ≠ 0 by positivity]
        <;> ring

theorem period_whole (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ, periodIntegrand a b t) = 2*period a b := by
  have hi := period_integrable a b ha hb
  have h := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi] at h
  have he : (∫ t in Iic (0:ℝ), periodIntegrand a b t) = period a b := by
    rw [integral_Iic_eq_integral_Iio]
    unfold period
    have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi 0) t :=
      fun t _ => (hasDerivAt_id t).neg.hasDerivWithinAt
    have hj : InjOn (fun x : ℝ => -x) (Ioi 0) := fun x _ y _ h => neg_inj.mp h
    have him : (fun x : ℝ => -x) '' Ioi (0:ℝ) = Iio 0 := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact Set.mem_Iio.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hy))
      · intro hx
        exact ⟨-x,Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx)),neg_neg x⟩
    have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hj (periodIntegrand a b)
    rw [him] at hsub
    simpa only [abs_neg,abs_one,one_smul,period_even] using hsub
  rw [he] at h
  change period a b + period a b = _ at h
  linarith [h]

theorem landen_period_invariant (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    period a b = period ((a+b)/2) (Real.sqrt (a*b)) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (landen_deriv a b) (landen_inj a b ha hb)
    (periodIntegrand ((a+b)/2) (Real.sqrt (a*b)))
  rw [landen_image a b ha hb,Measure.restrict_univ,
    period_whole _ _ (by positivity) (by positivity)] at h
  have he : (∫ t in Ioi (0:ℝ), |(1+a*b/t^2)/2| •
      periodIntegrand ((a+b)/2) (Real.sqrt (a*b)) (landen a b t)) = period a b * 2 := by
    unfold period
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change |(1+a*b/t^2)/2| * periodIntegrand ((a+b)/2) (Real.sqrt (a*b)) (landen a b t) = periodIntegrand a b t * 2
    exact landen_jacobian_weight a b t ha hb ht
  rw [he] at h
  linarith

end
end Manuscript13.CrossThroatAGM20261129
#print axioms Manuscript13.CrossThroatAGM20261129.periodIntegrand
#print axioms Manuscript13.CrossThroatAGM20261129.period
#print axioms Manuscript13.CrossThroatAGM20261129.landen
#print axioms Manuscript13.CrossThroatAGM20261129.landen_deriv
#print axioms Manuscript13.CrossThroatAGM20261129.landen_inj
#print axioms Manuscript13.CrossThroatAGM20261129.landen_image
#print axioms Manuscript13.CrossThroatAGM20261129.landen_squares
#print axioms Manuscript13.CrossThroatAGM20261129.landen_jacobian_weight
#print axioms Manuscript13.CrossThroatAGM20261129.period_even
#print axioms Manuscript13.CrossThroatAGM20261129.period_integrable
#print axioms Manuscript13.CrossThroatAGM20261129.period_whole
#print axioms Manuscript13.CrossThroatAGM20261129.landen_period_invariant
