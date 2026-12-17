import Mathlib
noncomputable section
namespace Manuscript17.Dec16CassiniInversion
/-! Sections 9 and 10.1--10.3, prop:cassini-hyperboloid-inversion,
thm:cassini-projective-null-lift and cor:cassini-explicit-projective-section.
The actual all-level rotational quartic, Euclidean inversion and affine
projective section. No claim of a new proof of classical hyperbolic
geometry or one-point compactification. -/
abbrev P := Fin 3 → ℝ
def S (p : P) := p 0^2+p 1^2+p 2^2
def H (p : P) := p 0^2-p 1^2-p 2^2
def F (p : P) := S p^2-H p
def inv (p : P) : P := fun i => p i/S p
def xi (p : P) : ℂ := (p 0:ℂ)+Complex.I*(Real.sqrt (p 1^2+p 2^2):ℂ)
def lift (p : P) : Fin 6 → ℝ := ![p 1,p 2,S p,p 0,1,1]
def ambient (v : Fin 6 → ℝ) := v 0^2+v 1^2+v 2^2-v 3^2+v 4^2-v 5^2
def sectionEq (v : Fin 6 → ℝ) := v 2*v 4-v 0^2-v 1^2-v 3^2

theorem S_nonnegative (p : P) : 0 ≤ S p := by unfold S; positivity
theorem S_zero (p : P) : S p=0 ↔ p=0 := by
  constructor
  · intro h
    unfold S at h
    have h0 : p 0=0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2)]
    have h1 : p 1=0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 2)]
    have h2 : p 2=0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
    funext i; fin_cases i <;> simp [h0,h1,h2]
  · rintro rfl; simp [S]
theorem S_positive (p : P) (h : p≠0) : 0 < S p := by
  exact lt_of_le_of_ne (S_nonnegative p) (Ne.symm (fun he => h ((S_zero p).mp he)))
theorem H_le_S (p : P) : H p ≤ S p := by
  unfold H S; nlinarith [sq_nonneg (p 1),sq_nonneg (p 2)]
theorem H_add_S (p : P) : H p+S p=2*p 0^2 := by unfold H S; ring
theorem squared_modulus (p : P) :
    Complex.normSq (xi p^2-1/2)=F p+1/4 := by
  have hs := Real.sq_sqrt (show 0 ≤ p 1^2+p 2^2 by positivity)
  simp [xi,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,F,S,H]
  have he : Real.sqrt (p 1*p 1+p 2*p 2)*Real.sqrt (p 1*p 1+p 2*p 2)=p 1*p 1+p 2*p 2 := by simpa [pow_two] using hs
  calc
    _ = (p 0*p 0-(p 1*p 1+p 2*p 2)-2⁻¹)^2+4*(p 0)^2*(p 1*p 1+p 2*p 2) := by
      rw [he]
      linear_combination 4*(p 0)^2*he
    _ = _ := by ring
theorem rotational_equivalence (p : P) (c : ℝ) (hc : 0 ≤ c) :
    ‖xi p^2-1/2‖=c ↔ F p=c^2-1/4 := by
  have h := squared_modulus p
  rw [← Complex.sq_norm] at h
  constructor
  · intro he; rw [he] at h; linarith
  · intro he
    rw [he] at h
    nlinarith [norm_nonneg (xi p^2-1/2)]
theorem inversion_S (p : P) (h : p≠0) : S (inv p)=1/S p := by
  have hp := (S_positive p h).ne'
  change (p 0/S p)^2+(p 1/S p)^2+(p 2/S p)^2=1/S p
  rw [div_pow,div_pow,div_pow,← add_div,← add_div]
  change S p/(S p)^2=1/S p
  field_simp [hp]
theorem inversion_H (p : P) (h : p≠0) : H (inv p)=H p/(S p)^2 := by
  have hp := (S_positive p h).ne'
  unfold H inv
  field_simp [hp] <;> ring
theorem inversion_nonzero (p : P) (h : p≠0) : inv p≠0 := by
  have hp := S_positive p h
  intro he
  have hh := inversion_S p h
  rw [he, (S_zero (0:P)).mpr rfl] at hh
  have hpos : 0 < 1/S p := by positivity
  linarith
theorem inversion_involution (p : P) (h : p≠0) : inv (inv p)=p := by
  have hp := (S_positive p h).ne'
  funext i
  change (p i/S p)/S (inv p)=p i
  rw [inversion_S p h]
  field_simp [hp]
theorem inversion_hyperboloid (p : P) (h : p≠0) :
    H (inv p)=1 ↔ F p=0 := by
  rw [inversion_H p h,div_eq_iff (pow_ne_zero 2 (S_positive p h).ne')]
  unfold F
  constructor <;> intro he <;> linarith
theorem inverse_hyperboloid_to_critical (p : P) (h : H p=1) : F (inv p)=0 := by
  have hp : p≠0 := by intro he; simp [he,H] at h
  exact (inversion_hyperboloid (inv p) (inversion_nonzero p hp)).mp (by rw [inversion_involution p hp,h])
theorem inversion_sign (p : P) (h : p≠0) :
    (0 < inv p 0 ↔ 0 < p 0) ∧ (inv p 0 < 0 ↔ p 0 < 0) := by
  have hp := S_positive p h
  constructor
  · exact div_pos_iff_of_pos_right hp
  · change p 0 / S p < 0 ↔ p 0 < 0
    rw [div_lt_iff₀ hp,zero_mul]
theorem critical_bounded (p : P) (h : F p=0) : S p≤1 := by
  have he := H_le_S p
  unfold F at h
  nlinarith [S_nonnegative p]
theorem critical_zero_section (p : P) (h : F p=0) (ht : p 0=0) : p=0 := by
  have he := H_add_S p
  unfold F at h
  rw [ht] at he
  have hh : S p=0 := by nlinarith [S_nonnegative p,sq_nonneg (S p)]
  exact (S_zero p).mp hh
theorem critical_sheet (p : P) (h : F p=0) (hp : p≠0) : 0<p 0 ∨ p 0<0 := by
  have hn : p 0≠0 := fun ht => hp (critical_zero_section p h ht)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact Or.inr hneg
  · exact Or.inl hpos
theorem lift_level (p : P) : ambient (lift p)=F p := by simp [ambient,lift,F,H]; ring
theorem lift_section (p : P) : sectionEq (lift p)=0 := by simp [sectionEq,lift,S]; ring
theorem lift_injective : Function.Injective lift := by
  intro p q h
  have h0 := congrFun h 3
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  funext i
  fin_cases i
  · simpa [lift] using h0
  · simpa [lift] using h1
  · simpa [lift] using h2
theorem section_chart_nonzero (v : Fin 6 → ℝ) (hv : v≠0)
    (hn : ambient v=0) (hs : sectionEq v=0) (he : v 4=v 5) : v 4≠0 := by
  intro h4
  have h5 : v 5=0 := by linarith
  unfold sectionEq at hs
  rw [h4,mul_zero] at hs
  have h0 : v 0=0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 3)]
  have h1 : v 1=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 3)]
  have h3 : v 3=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  unfold ambient at hn
  rw [h0,h1,h3,h4,h5] at hn
  have h2 : v 2=0 := by nlinarith
  apply hv; funext i
  fin_cases i <;> simp [h0,h1,h2,h3,h4,h5]
theorem chart_recovery (v : Fin 6 → ℝ) (hs : sectionEq v=0)
    (h4 : v 4=1) (h5 : v 5=1) :
    lift (![v 3,v 0,v 1]:P)=v := by
  have h2 : v 2=v 0^2+v 1^2+v 3^2 := by unfold sectionEq at hs; rw [h4,mul_one] at hs; linarith
  funext i
  fin_cases i <;> simp [lift,S,h4,h5,h2] <;> ring
theorem ambient_homogeneous (v : Fin 6 → ℝ) (a : ℝ) :
    ambient (fun i => a*v i)=a^2*ambient v := by unfold ambient; ring
theorem level_normalization (v : Fin 6 → ℝ) (c : ℝ) (hc : c^2-1/4≠0)
    (h : ambient v=c^2-1/4) :
    ambient (fun i => (1/Real.sqrt |c^2-1/4|)*v i)=(c^2-1/4)/|c^2-1/4| := by
  rw [ambient_homogeneous,h,div_pow,Real.sq_sqrt (abs_nonneg _)]
  ring
theorem critical_sign_transition (p : P) (c : ℝ) (hc : 0<c) (h : F p=c^2-1/4) :
    (ambient (lift p)<0 ↔ c<1/2) ∧ (ambient (lift p)=0 ↔ c=1/2) ∧
      (0<ambient (lift p) ↔ 1/2<c) := by
  rw [lift_level,h]
  constructor
  · constructor <;> intro hh <;> nlinarith
  constructor <;> constructor <;> intro hh <;> nlinarith
#print axioms S_nonnegative
#print axioms S_zero
#print axioms S_positive
#print axioms H_le_S
#print axioms H_add_S
#print axioms squared_modulus
#print axioms rotational_equivalence
#print axioms inversion_S
#print axioms inversion_H
#print axioms inversion_nonzero
#print axioms inversion_involution
#print axioms inversion_hyperboloid
#print axioms inverse_hyperboloid_to_critical
#print axioms inversion_sign
#print axioms critical_bounded
#print axioms critical_zero_section
#print axioms critical_sheet
#print axioms lift_level
#print axioms lift_section
#print axioms lift_injective
#print axioms section_chart_nonzero
#print axioms chart_recovery
#print axioms ambient_homogeneous
#print axioms level_normalization
#print axioms critical_sign_transition
end Manuscript17.Dec16CassiniInversion
