import Mathlib
noncomputable section
namespace Manuscript17.Dec17CompanionGram
/-! M17 prop:m17-markoff-condition. Actual companion eigenvector overlap
and the two-column Gram minimisation, before the already certified
matching of its two branches. Classical optimal block scaling and the
spectral theorem for positive Hermitian matrices are inputs. -/
def norm2 (x : ℝ) := x^2+1
def gramTrace (a b : ℝ) := a^2+b^2
def gramDet (a b c : ℝ) := a^2*b^2*(1-c^2)
def discriminant (a b c : ℝ) := gramTrace a b ^2-4*gramDet a b c
def ePlus (a b c : ℝ) := (gramTrace a b+Real.sqrt (discriminant a b c))/2
def eMinus (a b c : ℝ) := (gramTrace a b-Real.sqrt (discriminant a b c))/2

theorem hyperbolic_overlap_sq (x y X : ℝ) (hxy : x*y=1) (hX : x+y=X) :
    norm2 x*norm2 y=X^2 := by
  unfold norm2
  nlinarith [congrArg (fun q : ℝ => q^2) hxy,congrArg (fun q : ℝ => q^2) hX]
theorem hyperbolic_overlap (x y X : ℝ) (hxy : x*y=1) (hX : x+y=X)
    (hpos : 0<X) :
    (x*y+1)/Real.sqrt (norm2 x*norm2 y)=2/X := by
  rw [hyperbolic_overlap_sq x y X hxy hX,Real.sqrt_sq_eq_abs,abs_of_pos hpos,hxy]
  norm_num
theorem elliptic_overlap_sq (x y X : ℝ) (hu : x^2+y^2=1) (hX : 2*x=X) :
    (x^2-y^2+1)^2+(2*x*y)^2=X^2 := by
  have hh := congrArg (fun q : ℝ => q^2) hu
  have hx := congrArg (fun q : ℝ => q^2) hX
  nlinarith only [hu,hh,hx]
theorem elliptic_overlap (x y X : ℝ) (hu : x^2+y^2=1) (hX : 2*x=X) (hp : 0<X) :
    Real.sqrt ((x^2-y^2+1)^2+(2*x*y)^2)/2=X/2 := by
  rw [elliptic_overlap_sq x y X hu hX,Real.sqrt_sq_eq_abs,abs_of_pos hp]
theorem overlap_ell_range (X : ℝ) (h : 0<X) (hu : X<2) : 0<X/2 ∧ X/2<1 := by
  constructor <;> linarith
theorem overlap_hyp_range (X : ℝ) (h : 2<X) : 0<2/X ∧ 2/X<1 := by
  have hp : 0<X := by linarith
  exact ⟨div_pos (by norm_num) hp,(div_lt_iff₀ hp).2 (by linarith)⟩
theorem gram_discriminant_form (a b c : ℝ) :
    discriminant a b c=(a^2-b^2)^2+4*a^2*b^2*c^2 := by
  unfold discriminant gramTrace gramDet; ring
theorem gram_discriminant_nonneg (a b c : ℝ) : 0≤discriminant a b c := by
  rw [gram_discriminant_form]; positivity
theorem gram_det_positive (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0≤c) (hc' : c<1) :
    0<gramDet a b c := by
  unfold gramDet
  have h : 0<1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hc') (show 0<1+c by linarith)]
  positivity
theorem gram_eigen_sum (a b c : ℝ) : ePlus a b c+eMinus a b c=gramTrace a b := by
  unfold ePlus eMinus; ring
theorem gram_eigen_product (a b c : ℝ) : ePlus a b c*eMinus a b c=gramDet a b c := by
  have h := Real.sq_sqrt (gram_discriminant_nonneg a b c)
  unfold ePlus eMinus
  unfold discriminant at h ⊢
  nlinarith only [h]
theorem gram_eigen_order (a b c : ℝ) : eMinus a b c≤ePlus a b c := by
  unfold eMinus ePlus
  linarith [Real.sqrt_nonneg (discriminant a b c)]
theorem gram_eigen_pos (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0≤c) (hc' : c<1) :
    0<ePlus a b c ∧ 0<eMinus a b c := by
  have hp : 0<ePlus a b c := by unfold ePlus gramTrace; positivity
  have hd := gram_det_positive a b c ha hb hc hc'
  have he := gram_eigen_product a b c
  refine ⟨hp,?_⟩
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hp.le hn
  linarith
theorem gram_trace_min (a b : ℝ) : 2*a*b≤gramTrace a b := by
  unfold gramTrace
  nlinarith [sq_nonneg (a-b)]
theorem gram_trace_min_eq (a b : ℝ) : gramTrace a b=2*a*b ↔ a=b := by
  unfold gramTrace
  constructor
  · intro h
    have hh : (a-b)^2=0 := by nlinarith
    nlinarith
  · rintro rfl; ring
theorem normalized_discriminant_bound (a b c : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0≤c) (hc' : c≤1) :
    (c*gramTrace a b)^2≤discriminant a b c := by
  have hh : 0≤1-c^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc') (show 0≤1+c by linarith)]
  have he : discriminant a b c-(c*gramTrace a b)^2=(1-c^2)*(a^2-b^2)^2 := by
    unfold discriminant gramTrace gramDet; ring
  linarith [mul_nonneg hh (sq_nonneg (a^2-b^2))]
theorem normalized_root_bound (a b c : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0≤c) (hc' : c≤1) :
    c*gramTrace a b≤Real.sqrt (discriminant a b c) := by
  have h := Real.sqrt_le_sqrt (normalized_discriminant_bound a b c ha hb hc hc')
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hc (by unfold gramTrace; positivity))] at h
  exact h
theorem gram_ratio_lower (a b c : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0≤c) (hc' : c<1) : (1+c)/(1-c)≤ePlus a b c/eMinus a b c := by
  have hp := gram_eigen_pos a b c ha hb hc hc'
  apply (div_le_div_iff₀ (sub_pos.mpr hc') hp.2).2
  have h := normalized_root_bound a b c ha hb hc hc'.le
  unfold ePlus eMinus
  nlinarith only [h]
theorem equal_column_discriminant (a c : ℝ) :
    discriminant a a c=(2*a^2*c)^2 := by
  unfold discriminant gramTrace gramDet; ring
theorem equal_column_eigenvalues (a c : ℝ) (hc : 0≤c) :
    ePlus a a c=a^2*(1+c) ∧ eMinus a a c=a^2*(1-c) := by
  unfold ePlus eMinus
  rw [equal_column_discriminant,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0≤2*a^2*c)]
  unfold gramTrace
  constructor <;> ring
theorem equal_column_ratio (a c : ℝ) (ha : 0<a) (hc : 0≤c) (hc' : c<1) :
    ePlus a a c/eMinus a a c=(1+c)/(1-c) := by
  obtain ⟨h1,h2⟩ := equal_column_eigenvalues a c hc
  rw [h1,h2]
  field_simp [ha.ne',ne_of_gt (sub_pos.mpr hc')]
theorem actual_gram_condition_min (c : ℝ) (hc : 0≤c) (hc' : c<1) :
    IsLeast {v : ℝ | ∃ a b : ℝ, 0<a ∧ 0<b ∧ v=Real.sqrt (ePlus a b c/eMinus a b c)}
      (Real.sqrt ((1+c)/(1-c))) := by
  constructor
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    rw [equal_column_ratio 1 c (by norm_num) hc hc']
  · rintro v ⟨a,b,ha,hb,rfl⟩
    exact Real.sqrt_le_sqrt (gram_ratio_lower a b c ha hb hc hc')
theorem elliptic_ratio_formula (X : ℝ) (h : 0<X) (hu : X<2) :
    (1+X/2)/(1-X/2)=(2+X)/(2-X) := by
  have hn : 2-X≠0 := by linarith
  have hn' : 1-X/2≠0 := by linarith
  field_simp [hn,hn'] <;> ring
theorem hyperbolic_ratio_formula (X : ℝ) (h : 2<X) :
    (1+2/X)/(1-2/X)=(X+2)/(X-2) := by
  have hn : X≠0 := by linarith
  have hn' : X-2≠0 := by linarith
  have hq : 1-2/X≠0 := by
    intro he
    have hh : 2/X=1 := by linarith
    have := (div_eq_iff hn).mp hh
    linarith
  field_simp [hn,hn',hq] <;> ring
theorem golden_collision_condition_sq :
    (6/Real.sqrt 5+2)/(6/Real.sqrt 5-2)=((1+Real.sqrt 5)/2)^4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hp : 0<Real.sqrt 5 := by positivity
  have hl : Real.sqrt 5<3 := by nlinarith
  have hd : 6/Real.sqrt 5-2≠0 := by
    intro he
    have hh : 6/Real.sqrt 5=2 := by linarith
    have := (div_eq_iff hp.ne').mp hh
    linarith
  apply (div_eq_iff hd).2
  field_simp [hp.ne']
  nlinarith [congrArg (fun x : ℝ => x*Real.sqrt 5) hs,congrArg (fun x : ℝ => x*(Real.sqrt 5)^2) hs,congrArg (fun x : ℝ => x*(Real.sqrt 5)^3) hs]
#print axioms hyperbolic_overlap_sq
#print axioms hyperbolic_overlap
#print axioms elliptic_overlap_sq
#print axioms elliptic_overlap
#print axioms overlap_ell_range
#print axioms overlap_hyp_range
#print axioms gram_discriminant_form
#print axioms gram_discriminant_nonneg
#print axioms gram_det_positive
#print axioms gram_eigen_sum
#print axioms gram_eigen_product
#print axioms gram_eigen_order
#print axioms gram_eigen_pos
#print axioms gram_trace_min
#print axioms gram_trace_min_eq
#print axioms normalized_discriminant_bound
#print axioms normalized_root_bound
#print axioms gram_ratio_lower
#print axioms equal_column_discriminant
#print axioms equal_column_eigenvalues
#print axioms equal_column_ratio
#print axioms actual_gram_condition_min
#print axioms elliptic_ratio_formula
#print axioms hyperbolic_ratio_formula
#print axioms golden_collision_condition_sq
end Manuscript17.Dec17CompanionGram
