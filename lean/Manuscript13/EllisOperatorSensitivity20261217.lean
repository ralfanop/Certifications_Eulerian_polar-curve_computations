import Manuscript13.EllisComplexResolvent20261127
/-! Scale sensitivity of the actual complex Birman--Schwinger operator,
with explicit rational weight estimates and operator-norm control. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.EllisOperatorSensitivity20261217
noncomputable section
open Manuscript13.EllisComplexResolvent20261127
open Manuscript13.EllisFourier20261124 (potential)
open Manuscript13.MellinPlancherelMultiplier20261124 (mulOperator_norm_le)

def realWeight (a x : ℝ) : ℝ := a/(x^2+a^2)

theorem weight_eq_realWeight (a x : ℝ) (ha : 0<a) :
    weight a x=(realWeight a x:ℂ) := by
  unfold weight potential realWeight
  rw [← div_pow,Real.sqrt_sq_eq_abs,abs_of_pos (div_pos ha (by positivity))]

theorem realWeight_pos (a x : ℝ) (ha : 0<a) : 0<realWeight a x := by
  unfold realWeight
  positivity

theorem realWeight_bound (a x : ℝ) (ha : 0<a) : realWeight a x≤1/a := by
  unfold realWeight
  apply (div_le_div_iff₀ (by positivity : 0<x^2+a^2) ha).2
  nlinarith [sq_nonneg x]

theorem realWeight_diff (a b x : ℝ) (ha : 0<a) (hb : 0<b) :
    realWeight a x-realWeight b x=(a-b)*(x^2-a*b)/((x^2+a^2)*(x^2+b^2)) := by
  unfold realWeight
  field_simp [show x^2+a^2 ≠ 0 by positivity,show x^2+b^2 ≠ 0 by positivity] <;> ring

theorem realWeight_diff_sign (a b x : ℝ) (ha : 0<a) (hb : 0<b) (hab : a<b) :
    realWeight a x≤realWeight b x ↔ a*b≤x^2 := by
  have h := realWeight_diff a b x ha hb
  have hd : 0<(x^2+a^2)*(x^2+b^2) := by positivity
  constructor
  · intro hh
    have hn : (a-b)*(x^2-a*b)≤0 := by
      have hh' : (a-b)*(x^2-a*b)/((x^2+a^2)*(x^2+b^2)) ≤ 0 := by rw [← h]; linarith
      simpa only [zero_mul] using (div_le_iff₀ hd).mp hh'
    by_contra h'
    have hp := mul_pos_of_neg_of_neg (sub_neg.mpr hab) (sub_neg.mpr (lt_of_not_ge h'))
    linarith
  · intro hh
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab.le) (sub_nonneg.mpr hh)
    have hh' := div_nonpos_of_nonpos_of_nonneg hn hd.le
    rw [← h] at hh'
    linarith

theorem realWeight_crossing (a b x : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≠b) :
    realWeight a x=realWeight b x ↔ x^2=a*b := by
  have h := realWeight_diff a b x ha hb
  constructor
  · intro hh
    rw [hh,sub_self] at h
    have he : (a-b)*(x^2-a*b)=0 :=
      (div_eq_zero_iff.mp h.symm).resolve_right (by positivity)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab))
  · intro hh
    rw [hh,sub_self,mul_zero,zero_div] at h
    exact sub_eq_zero.mp h

theorem weight_difference_bound (a b x : ℝ) (ha : 0<a) (hb : 0<b) :
    ‖weight a x-weight b x‖≤|a-b|/(a*b) := by
  rw [weight_eq_realWeight a x ha,weight_eq_realWeight b x hb,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,realWeight_diff a b x ha hb,abs_div,abs_mul,
    abs_of_pos (show 0<(x^2+a^2)*(x^2+b^2) by positivity)]
  apply (div_le_div_iff₀ (by positivity : 0<(x^2+a^2)*(x^2+b^2)) (mul_pos ha hb)).2
  have h1 : |x^2-a*b|≤x^2+a*b := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg x,mul_pos ha hb]
  have h2 : (x^2+a*b)*(a*b)≤(x^2+a^2)*(x^2+b^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (x^2),mul_nonneg (sq_nonneg x)
      (show 0≤a^2+b^2-a*b by nlinarith [sq_nonneg (a-b),mul_pos ha hb])]
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_pos ha hb).le
  nlinarith only [mul_le_mul_of_nonneg_left (h3.trans h2) (abs_nonneg (a-b))]

theorem weightOperator_bound (a : ℝ) (ha : 0<a) : ‖weightOperator a ha‖≤1/a :=
  mulOperator_norm_le _ _ _ _ _

theorem weightOperator_difference (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : H) :
    ‖weightOperator a ha f-weightOperator b hb f‖≤(|a-b|/(a*b))*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightOperator_ae a ha f,weightOperator_ae b hb f,
    Lp.coeFn_sub (weightOperator a ha f) (weightOperator b hb f)] with x h1 h2 hs
  rw [hs]
  change ‖weightOperator a ha f x-weightOperator b hb f x‖≤_
  rw [h1,h2,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (weight_difference_bound a b x ha hb) (norm_nonneg _)

theorem weightOperator_difference_norm (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ‖weightOperator a ha-weightOperator b hb‖≤|a-b|/(a*b) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact weightOperator_difference a b ha hb f

theorem weightOperator_commute (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : H) :
    weightOperator a ha (weightOperator b hb f)=weightOperator b hb (weightOperator a ha f) := by
  apply Lp.ext
  filter_upwards [weightOperator_ae a ha (weightOperator b hb f),weightOperator_ae b hb f,
    weightOperator_ae b hb (weightOperator a ha f),weightOperator_ae a ha f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem bs_operator_norm (a k : ℝ) (ha : 0<a) (hk : 0<k) :
    ‖birmanSchwinger a k ha hk‖≤1/(a^2*k^2) := by
  unfold birmanSchwinger
  calc
    _ ≤ ‖weightOperator a ha‖*‖(freeResolvent k hk).comp (weightOperator a ha)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖weightOperator a ha‖*(‖freeResolvent k hk‖*‖weightOperator a ha‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1/a)*((1/k^2)*(1/a)) :=
      mul_le_mul (weightOperator_bound a ha) (mul_le_mul (freeResolvent_norm_le k hk)
        (weightOperator_bound a ha) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

theorem bs_scale_difference_apply (a b k : ℝ) (ha : 0<a) (hb : 0<b) (hk : 0<k) (f : H) :
    birmanSchwinger a k ha hk f-birmanSchwinger b k hb hk f=
      (weightOperator a ha-weightOperator b hb) (freeResolvent k hk (weightOperator a ha f))+
      weightOperator b hb (freeResolvent k hk ((weightOperator a ha-weightOperator b hb) f)) := by
  rw [birmanSchwinger_apply,birmanSchwinger_apply]
  simp only [ContinuousLinearMap.sub_apply,map_sub]
  abel

theorem bs_scale_difference_norm (a b k : ℝ) (ha : 0<a) (hb : 0<b) (hk : 0<k) :
    ‖birmanSchwinger a k ha hk-birmanSchwinger b k hb hk‖≤
      (|a-b|/(a*b))*(1/k^2)*(1/a+1/b) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖birmanSchwinger a k ha hk f-birmanSchwinger b k hb hk f‖≤_
  rw [bs_scale_difference_apply a b k ha hb hk f]
  have hw (d : ℝ) (hd : 0<d) (u : H) : ‖weightOperator d hd u‖≤(1/d)*‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (weightOperator_bound d hd) (norm_nonneg _))
  have hr (u : H) : ‖freeResolvent k hk u‖≤(1/k^2)*‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (freeResolvent_norm_le k hk) (norm_nonneg _))
  have h1 : ‖(weightOperator a ha-weightOperator b hb) (freeResolvent k hk (weightOperator a ha f))‖≤
      (|a-b|/(a*b))*((1/k^2)*((1/a)*‖f‖)) := by
    exact (weightOperator_difference a b ha hb _).trans
      (mul_le_mul_of_nonneg_left ((hr _).trans (mul_le_mul_of_nonneg_left (hw a ha f) (by positivity))) (by positivity))
  have h2 : ‖weightOperator b hb (freeResolvent k hk ((weightOperator a ha-weightOperator b hb) f))‖≤
      (1/b)*((1/k^2)*((|a-b|/(a*b))*‖f‖)) := by
    exact (hw b hb _).trans (mul_le_mul_of_nonneg_left ((hr _).trans
      (mul_le_mul_of_nonneg_left (weightOperator_difference a b ha hb f) (by positivity))) (by positivity))
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

theorem bs_scale_local_bound (a b k A : ℝ) (hA : 0<A) (ha : A≤a) (hb : A≤b) (hk : 0<k) :
    ‖birmanSchwinger a k (hA.trans_le ha) hk-birmanSchwinger b k (hA.trans_le hb) hk‖≤
      2*|a-b|/(A^3*k^2) := by
  apply (bs_scale_difference_norm a b k (hA.trans_le ha) (hA.trans_le hb) hk).trans
  have ha' : 0<a := hA.trans_le ha
  have hb' : 0<b := hA.trans_le hb
  have h1 : |a-b|/(a*b)≤|a-b|/(A*A) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul ha hb hA.le (hA.le.trans ha))
  have h2 : 1/a+1/b≤1/A+1/A :=
    add_le_add (one_div_le_one_div_of_le hA ha) (one_div_le_one_div_of_le hA hb)
  calc
    _ ≤ (|a-b|/(A*A))*(1/k^2)*(1/A+1/A) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)
    _ = _ := by ring

theorem bs_shift_difference_apply (a k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) (f : H) :
    birmanSchwinger a k ha hk f-birmanSchwinger a l ha hl f=
      weightOperator a ha ((freeResolvent k hk-freeResolvent l hl) (weightOperator a ha f)) := by
  rw [birmanSchwinger_apply,birmanSchwinger_apply,ContinuousLinearMap.sub_apply,map_sub]

theorem bs_shift_difference_bound (a k l : ℝ) (ha : 0<a) (hk : 0<k) (hl : 0<l) :
    ‖birmanSchwinger a k ha hk-birmanSchwinger a l ha hl‖≤
      (1/a^2)*‖freeResolvent k hk-freeResolvent l hl‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖birmanSchwinger a k ha hk f-birmanSchwinger a l ha hl f‖≤_
  rw [bs_shift_difference_apply a k l ha hk hl f]
  have hw (u : H) : ‖weightOperator a ha u‖≤(1/a)*‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (weightOperator_bound a ha) (norm_nonneg _))
  calc
    _ ≤ (1/a)*‖(freeResolvent k hk-freeResolvent l hl) (weightOperator a ha f)‖ := hw _
    _ ≤ (1/a)*(‖freeResolvent k hk-freeResolvent l hl‖*‖weightOperator a ha f‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ (1/a)*(‖freeResolvent k hk-freeResolvent l hl‖*((1/a)*‖f‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw f) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

theorem bs_joint_difference (a b k l : ℝ) (ha : 0<a) (hb : 0<b) (hk : 0<k) (hl : 0<l) :
    ‖birmanSchwinger a k ha hk-birmanSchwinger b l hb hl‖≤
      (|a-b|/(a*b))*(1/k^2)*(1/a+1/b)+(1/b^2)*‖freeResolvent k hk-freeResolvent l hl‖ := by
  have he : birmanSchwinger a k ha hk-birmanSchwinger b l hb hl =
      (birmanSchwinger a k ha hk-birmanSchwinger b k hb hk)+
      (birmanSchwinger b k hb hk-birmanSchwinger b l hb hl) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (bs_scale_difference_norm a b k ha hb hk)
    (bs_shift_difference_bound b k l hb hk hl))

theorem realWeight_origin (a : ℝ) (ha : 0<a) : realWeight a 0=1/a := by
  unfold realWeight
  field_simp [ha.ne'] <;> ring

theorem realWeight_half (a : ℝ) (ha : 0<a) : realWeight a a=1/(2*a) := by
  unfold realWeight
  field_simp [ha.ne'] <;> ring

theorem realWeight_crossing_value (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    realWeight a (Real.sqrt (a*b))=1/(a+b) := by
  unfold realWeight
  rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
  field_simp [show a*b+a^2 ≠ 0 by positivity,show a+b ≠ 0 by positivity] <;> ring

theorem potential_weight_sq (a x : ℝ) (ha : 0<a) : potential a x=realWeight a x^2 := by
  unfold potential realWeight
  rw [div_pow]

theorem potential_difference_bound (a b x : ℝ) (ha : 0<a) (hb : 0<b) :
    |potential a x-potential b x|≤(|a-b|/(a*b))*(1/a+1/b) := by
  rw [potential_weight_sq a x ha,potential_weight_sq b x hb,
    show realWeight a x^2-realWeight b x^2=(realWeight a x-realWeight b x)*(realWeight a x+realWeight b x) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (realWeight_pos a x ha).le (realWeight_pos b x hb).le)]
  have h := weight_difference_bound a b x ha hb
  rw [weight_eq_realWeight a x ha,weight_eq_realWeight b x hb,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact mul_le_mul h (add_le_add (realWeight_bound a x ha) (realWeight_bound b x hb)) (add_nonneg (realWeight_pos a x ha).le (realWeight_pos b x hb).le) (by positivity)

theorem potential_crossing (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    potential a (Real.sqrt (a*b))=potential b (Real.sqrt (a*b)) := by
  rw [potential_weight_sq a _ ha,potential_weight_sq b _ hb,realWeight_crossing_value a b ha hb]
  have h := realWeight_crossing_value b a hb ha
  rw [mul_comm b a,add_comm b a] at h
  rw [h]
end
end Manuscript13.EllisOperatorSensitivity20261217
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight
#print axioms Manuscript13.EllisOperatorSensitivity20261217.weight_eq_realWeight
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_pos
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_bound
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_diff
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_diff_sign
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_crossing
#print axioms Manuscript13.EllisOperatorSensitivity20261217.weight_difference_bound
#print axioms Manuscript13.EllisOperatorSensitivity20261217.weightOperator_bound
#print axioms Manuscript13.EllisOperatorSensitivity20261217.weightOperator_difference
#print axioms Manuscript13.EllisOperatorSensitivity20261217.weightOperator_difference_norm
#print axioms Manuscript13.EllisOperatorSensitivity20261217.weightOperator_commute
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_operator_norm
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_scale_difference_apply
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_scale_difference_norm
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_scale_local_bound
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_shift_difference_apply
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_shift_difference_bound
#print axioms Manuscript13.EllisOperatorSensitivity20261217.bs_joint_difference
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_origin
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_half
#print axioms Manuscript13.EllisOperatorSensitivity20261217.realWeight_crossing_value
#print axioms Manuscript13.EllisOperatorSensitivity20261217.potential_weight_sq
#print axioms Manuscript13.EllisOperatorSensitivity20261217.potential_difference_bound
#print axioms Manuscript13.EllisOperatorSensitivity20261217.potential_crossing
