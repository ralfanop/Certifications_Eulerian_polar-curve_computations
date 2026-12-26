import M15_V590O_LogRemainder

noncomputable section
set_option maxHeartbeats 950000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Threshold

def modelRemainder (s x : ℝ) : ℝ := laplaceRemainder s x/x^4

theorem modelRemainder_contOn (s : ℝ) :
    ContinuousOn (modelRemainder s) (Ioi 0) :=
  (laplaceRemainder_cont s).continuousOn.div (continuous_id.pow 4).continuousOn
    (fun x hx => pow_ne_zero 4 (ne_of_gt (show 0 < x from hx)))

theorem modelRemainder_nonneg {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    0 ≤ modelRemainder s x := div_nonneg (laplaceRemainder_nonneg hs hx.le) (by positivity)

theorem modelRemainder_upper {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    modelRemainder s x ≤ s^2/6/x := by
  unfold modelRemainder
  refine (div_le_div_of_nonneg_right (laplaceRemainder_quadratic_upper hs hx.le) (by positivity)).trans_eq ?_
  field_simp; ring

theorem modelRemainder_lower {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    s^2/6/x-s^3/24 ≤ modelRemainder s x := by
  unfold modelRemainder
  refine Eq.trans_le ?_ (div_le_div_of_nonneg_right (laplaceRemainder_cubic_lower hs hx.le) (by positivity))
  field_simp; ring

theorem modelRemainder_tail_bound {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) :
    modelRemainder s x ≤ s/2*x^(-2:ℝ) := by
  unfold modelRemainder
  refine (div_le_div_of_nonneg_right (laplaceRemainder_linear_upper hs hx.le) (by positivity)).trans_eq ?_
  rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hx.le,Real.rpow_two]
  field_simp; ring

theorem modelRemainder_integrable {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    IntegrableOn (modelRemainder s) (Ioi a) := by
  apply ((integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) ha).const_mul (s/2)).mono'
    (((modelRemainder_contOn s).mono (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := ha.trans hx
  rw [Real.norm_of_nonneg (modelRemainder_nonneg hs hx')]
  exact modelRemainder_tail_bound hs hx'

theorem modelRemainder_tail_integral {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) :
    0 ≤ (∫ x in Ioi a, modelRemainder s x) ∧
    (∫ x in Ioi a, modelRemainder s x) ≤ s/2/a := by
  constructor
  · apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact modelRemainder_nonneg hs (ha.trans hx)
  · calc
      _ ≤ ∫ x in Ioi a, s/2*x^(-2:ℝ) := by
        apply integral_mono_ae (modelRemainder_integrable hs ha)
          ((integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) ha).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact modelRemainder_tail_bound hs (ha.trans hx)
      _ = _ := by
        rw [MeasureTheory.integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
        norm_num [Real.rpow_neg ha.le,Real.rpow_one,div_eq_mul_inv]

theorem modelRemainder_middle {s b : ℝ} (hs : 0 ≤ s) (hb : 1 ≤ b) :
    s^2/6*Real.log b-s^3/24*(b-1) ≤
      (∫ x in (1:ℝ)..b, modelRemainder s x) ∧
    (∫ x in (1:ℝ)..b, modelRemainder s x) ≤ s^2/6*Real.log b := by
  have hcont : ContinuousOn (modelRemainder s) (Icc 1 b) :=
    (modelRemainder_contOn s).mono (fun x hx => zero_lt_one.trans_le hx.1)
  have hint : IntervalIntegrable (modelRemainder s) volume 1 b := hcont.intervalIntegrable_of_Icc hb
  have hbase : ContinuousOn (fun x : ℝ => s^2/6/x) (Icc 1 b) :=
    continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (zero_lt_one.trans_le hx.1))
  have he : (∫ x in (1:ℝ)..b, s^2/6/x) = s^2/6*Real.log b := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hb),div_one]
  constructor
  · have h := intervalIntegral.integral_mono_on hb
      ((hbase.sub continuousOn_const).intervalIntegrable_of_Icc hb) hint
      (fun x hx => modelRemainder_lower hs (zero_lt_one.trans_le hx.1))
    rw [intervalIntegral.integral_sub (hbase.intervalIntegrable_of_Icc hb) intervalIntegrable_const,
      he,intervalIntegral.integral_const,smul_eq_mul] at h
    convert h using 1 <;> ring
  · rw [← he]
    exact intervalIntegral.integral_mono_on hb hint (hbase.intervalIntegrable_of_Icc hb)
      (fun x hx => modelRemainder_upper hs (zero_lt_one.trans_le hx.1))

def modelLogIntegral (s : ℝ) : ℝ := ∫ x in Ioi (1:ℝ), modelRemainder s x

/-- For the inverse fourth-power tail the integrated gap remainder has
the exact leading logarithmic coefficient 1/6 along the positive
Laplace parameter, with a uniform quadratic error bound. -/
theorem modelLog_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    s^2/6*Real.log (1/s)-s^2/24 ≤ modelLogIntegral s ∧
    modelLogIntegral s ≤ s^2/6*Real.log (1/s)+s^2/2 := by
  let b := 1/s
  have hb : 1 ≤ b := (le_div_iff₀ hs).mpr (by linarith)
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hmid := modelRemainder_middle hs.le hb
  have htail := modelRemainder_tail_integral hs.le hb0
  have he : modelLogIntegral s = (∫ x in (1:ℝ)..b, modelRemainder s x)+∫ x in Ioi b, modelRemainder s x := by
    unfold modelLogIntegral
    rw [intervalIntegral.integral_of_le hb]
    rw [← MeasureTheory.setIntegral_union (by rw [Set.disjoint_left]; exact fun x hx hy => not_lt_of_ge hx.2 hy)
      measurableSet_Ioi ((modelRemainder_integrable hs.le zero_lt_one).mono_set (fun x hx => hx.1))
      (modelRemainder_integrable hs.le hb0)]
    have hset : Ioi (1:ℝ) = Ioc 1 b ∪ Ioi b := by
      ext x
      constructor
      · intro hx
        by_cases hh : x ≤ b
        · exact Or.inl ⟨hx,hh⟩
        · exact Or.inr (lt_of_not_ge hh)
      · rintro (hx|hx)
        · exact hx.1
        · exact hb.trans_lt hx
    rw [hset]
  have h1 : s^3/24*(b-1) ≤ s^2/24 := by
    dsimp [b]
    have hh : s^3/24*(1/s-1)=s^2/24-s^3/24 := by field_simp; ring
    rw [hh]; linarith [pow_nonneg hs.le 3]
  have h2 : s/2/b=s^2/2 := by dsimp [b]; field_simp; ring
  constructor
  · rw [he]
    change s^2/6*Real.log b-s^2/24 ≤ _
    linarith [hmid.1,htail.1]
  · rw [he]
    change _ ≤ s^2/6*Real.log b+s^2/2
    linarith [hmid.2,htail.2]

end M15.Threshold
