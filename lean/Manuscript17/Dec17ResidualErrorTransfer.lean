import Mathlib
noncomputable section
namespace Manuscript17.Dec17ResidualErrorTransfer
/-! M17 residual spectral approximation: quantitative relative error
transfer from positive endpoint enclosures to condition numbers.
Analytic residual error estimates are hypotheses, not claimed here. -/
def cond (l u : ℝ) := u/l
def err (l u dl du : ℝ) := (l*du-u*dl)/(l*(l+dl))
theorem exact_error (l u dl du : ℝ) (hl : l ≠ 0) (hd : l+dl ≠ 0) :
    cond (l+dl) (u+du)-cond l u=err l u dl du := by
  unfold cond err
  field_simp [hl,hd] <;> ring
theorem denominator_lower (l dl e : ℝ) (hl : 0<l) (he : |dl|≤e) (he' : e<l) :
    0<l+dl := by linarith [(abs_le.mp he).1]
theorem numerator_bound (l u dl du a b : ℝ) (hl : 0≤l) (hu : 0≤u)
    (ha : |dl|≤a) (hb : |du|≤b) :
    |l*du-u*dl|≤l*b+u*a := by
  calc
    _ ≤ |l*du|+|u*dl| := abs_sub _ _
    _ = l*|du|+u*|dl| := by rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hu]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb hl) (mul_le_mul_of_nonneg_left ha hu)
theorem absolute_error_bound (l u dl du a b : ℝ) (hl : 0<l) (hu : 0≤u)
    (ha : |dl|≤a) (hb : |du|≤b) (ha' : a<l) :
    |cond (l+dl) (u+du)-cond l u|≤(l*b+u*a)/(l*(l-a)) := by
  have hd := denominator_lower l dl a hl ha ha'
  have hp : 0<l*(l-a) := mul_pos hl (sub_pos.mpr ha')
  have hq : 0<l*(l+dl) := mul_pos hl hd
  have hn := numerator_bound l u dl du a b hl.le hu ha hb
  rw [exact_error l u dl du hl.ne' hd.ne',err,abs_div,abs_of_pos hq]
  exact (div_le_div_of_nonneg_right hn hq.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hn) hp
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp ha).1]) hl.le))
theorem cond_monotone_upper (l u v : ℝ) (hl : 0≤l) (h : u≤v) :
    cond l u≤cond l v := div_le_div_of_nonneg_right h hl
theorem cond_antitone_lower (l m u : ℝ) (hl : 0<l) (hm : l≤ m) (hu : 0≤u) :
    cond m u≤cond l u := div_le_div_of_nonneg_left hu hl hm
theorem enclosure (l u L U : ℝ) (hL : 0<L) (hl : L≤l) (hu : u≤U) (h : 0≤U) :
    cond l u≤cond L U :=
  (cond_monotone_upper l u U (hL.le.trans hl) hu).trans (cond_antitone_lower L l U hL hl h)
theorem lower_enclosure (l u L U : ℝ) (hl : 0<l) (hL : l≤L) (hu : U≤u) (h : 0≤U) :
    cond L U≤cond l u :=
  (cond_antitone_lower l L U hl hL h).trans (cond_monotone_upper l U u hl.le hu)
theorem relative_upper (l u dl du e f : ℝ) (hl : 0<l) (hu : 0<u)
    (he : e<1) (hd : -e*l≤dl) (hf : du≤f*u) (hf' : 0≤1+f) :
    cond (l+dl) (u+du)≤cond l u*((1+f)/(1-e)) := by
  have hp : 0<(1-e)*l := mul_pos (sub_pos.mpr he) hl
  have h := enclosure (l+dl) (u+du) ((1-e)*l) ((1+f)*u) hp (by linarith) (by linarith) (mul_nonneg hf' hu.le)
  unfold cond at *
  convert h using 1
  field_simp [hl.ne',ne_of_gt (sub_pos.mpr he)] <;> ring
theorem relative_lower (l u dl du e f : ℝ) (hl : 0<l) (hu : 0<u)
    (hd : 0<l+dl) (he : 0≤e) (hd' : dl≤e*l) (hf : -f*u≤du) (hf' : f≤1) :
    cond l u*((1-f)/(1+e))≤cond (l+dl) (u+du) := by
  have h := lower_enclosure (l+dl) (u+du) ((1+e)*l) ((1-f)*u) hd (by linarith) (by linarith) (mul_nonneg (sub_nonneg.mpr hf') hu.le)
  unfold cond at *
  convert h using 1
  field_simp [hl.ne',show 1+e≠0 by linarith] <;> ring
theorem relative_upper_deficit (e f : ℝ) (he : e<1) :
    (1+f)/(1-e)-1=(e+f)/(1-e) := by field_simp [ne_of_gt (sub_pos.mpr he)] <;> ring
theorem relative_lower_deficit (e f : ℝ) (he : 0≤e) :
    1-(1-f)/(1+e)=(e+f)/(1+e) := by field_simp [show 1+e≠0 by linarith] <;> ring
theorem common_scale (l u c : ℝ) (hc : c≠0) : cond (c*l) (c*u)=cond l u := by
  unfold cond
  by_cases hl : l=0
  · simp [hl]
  · field_simp [hc,hl]
theorem midpoint_gap (l u : ℝ) : (u+l)/2-(u-l)/2=l := by ring
theorem midpoint_sum (l u : ℝ) : (u+l)/2+(u-l)/2=u := by ring
theorem normalized_gap (l u : ℝ) (hl : 0<l) (hu : l≤u) :
    0≤(u-l)/(u+l) ∧ (u-l)/(u+l)<1 := by
  have hp : 0<u+l := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hu) hp.le,(div_lt_iff₀ hp).2 (by linarith)⟩
theorem gap_condition (l u : ℝ) (hl : 0<l) (hu : l≤u) :
    (1+(u-l)/(u+l))/(1-(u-l)/(u+l))=cond l u := by
  have hp : u+l≠0 := by linarith
  have hq : 1-(u-l)/(u+l)≠0 := by linarith [(normalized_gap l u hl hu).2]
  unfold cond
  field_simp [hl.ne',hp,hq] <;> ring
theorem modular_gap (l u : ℝ) (hl : 0<l) (hu : l≤u) :
    cond l u=2 ↔ (u-l)/(u+l)=1/3 := by
  have hp : 0<u+l := by linarith
  unfold cond
  rw [div_eq_iff hl.ne',div_eq_iff hp.ne']
  constructor <;> intro h <;> linarith
theorem modular_upper_test (l u : ℝ) (hl : 0<l) :
    cond l u<2 ↔ u<2*l := by unfold cond; exact div_lt_iff₀ hl
theorem modular_lower_test (l u : ℝ) (hl : 0<l) :
    2<cond l u ↔ 2*l<u := by unfold cond; exact lt_div_iff₀ hl
theorem perturbed_modular_upper (l u dl du a b : ℝ) (hl : 0<l)
    (ha : |dl|≤a) (hb : |du|≤b) (ha' : a<l) (h : u+b<2*(l-a)) :
    cond (l+dl) (u+du)<2 := by
  apply (modular_upper_test _ _ (denominator_lower l dl a hl ha ha')).2
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
theorem perturbed_modular_lower (l u dl du a b : ℝ) (hl : 0<l)
    (ha : |dl|≤a) (hb : |du|≤b) (ha' : a<l) (h : 2*(l+a)<u-b) :
    2<cond (l+dl) (u+du) := by
  apply (modular_lower_test _ _ (denominator_lower l dl a hl ha ha')).2
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
theorem inverse_height_order (c : ℝ) (hc : 1<c) : 0<1/Real.sqrt c ∧ 1/Real.sqrt c<1 := by
  have hp : 0<Real.sqrt c := Real.sqrt_pos.2 (by linarith)
  have hq : 1<Real.sqrt c := by nlinarith [Real.sq_sqrt (by linarith : 0≤c),Real.sqrt_nonneg c]
  exact ⟨div_pos (by norm_num) hp,(div_lt_iff₀ hp).2 (by linarith)⟩
theorem height_product (c : ℝ) (hc : 0<c) : Real.sqrt c*(1/Real.sqrt c)=1 := by
  field_simp [(Real.sqrt_pos.2 hc).ne']
theorem reciprocal_condition (l u : ℝ) (hl : 0<l) (hu : 0<u) :
    cond (1/u) (1/l)=cond l u := by unfold cond; field_simp [hl.ne',hu.ne']
#print axioms exact_error
#print axioms denominator_lower
#print axioms numerator_bound
#print axioms absolute_error_bound
#print axioms cond_monotone_upper
#print axioms cond_antitone_lower
#print axioms enclosure
#print axioms lower_enclosure
#print axioms relative_upper
#print axioms relative_lower
#print axioms relative_upper_deficit
#print axioms relative_lower_deficit
#print axioms common_scale
#print axioms midpoint_gap
#print axioms midpoint_sum
#print axioms normalized_gap
#print axioms gap_condition
#print axioms modular_gap
#print axioms modular_upper_test
#print axioms modular_lower_test
#print axioms perturbed_modular_upper
#print axioms perturbed_modular_lower
#print axioms inverse_height_order
#print axioms height_product
#print axioms reciprocal_condition
end Manuscript17.Dec17ResidualErrorTransfer
