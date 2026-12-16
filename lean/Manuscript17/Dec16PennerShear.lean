import Mathlib

/-! M17, m17-kennedy-traces, m17-penner-markoff, m17-penner-shear.
The Ptolemy flip and the Fock-coordinate convention are taken as the
classical input. The new statements concern the trace normalisation. -/
noncomputable section
namespace Manuscript17.Dec16Penner

def scale (a b c : ℝ) := (a^2+b^2+c^2)/(a*b*c)
def flip (a b c : ℝ) := (a^2+b^2)/c
def shear (τ : ℝ) := 4/(τ^2-4)
def shearJ (χ : ℝ) := 256*(1+χ+χ^2)^3/(χ^2*(1+χ)^2)
def η : ℝ := Real.sqrt 2-1
def τ₁ : ℝ := 2*(1+Real.sqrt 2)
def τ₂ : ℝ := Real.sqrt (2*(1+Real.sqrt 2))
def F (τ : ℝ) := 2*τ/Real.sqrt (τ^2-4)

theorem scale_positive (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < scale a b c := by unfold scale; positivity

theorem normalized_markoff (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (scale a b c*a)^2+(scale a b c*b)^2+(scale a b c*c)^2 =
      (scale a b c*a)*(scale a b c*b)*(scale a b c*c) := by
  unfold scale
  field_simp [ha.ne',hb.ne',hc.ne']
  <;> ring

theorem scale_rescaling (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hk : 0 < k) :
    scale (k*a) (k*b) (k*c) = scale a b c/k := by
  unfold scale
  field_simp [ha.ne',hb.ne',hc.ne',hk.ne']
  <;> ring

theorem normalized_rescaling (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hk : 0 < k) :
    scale (k*a) (k*b) (k*c)*(k*a) = scale a b c*a ∧
    scale (k*a) (k*b) (k*c)*(k*b) = scale a b c*b ∧
    scale (k*a) (k*b) (k*c)*(k*c) = scale a b c*c := by
  rw [scale_rescaling a b c k ha hb hc hk]
  constructor
  · field_simp [hk.ne']
  constructor <;> field_simp [hk.ne']

theorem flip_positive (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < flip a b c := by unfold flip; positivity

theorem flip_scale_preservation (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scale a b (flip a b c) = scale a b c := by
  have hsum : a^2+b^2 ≠ 0 := by positivity
  unfold scale flip
  field_simp [ha.ne',hb.ne',hc.ne',hsum]
  <;> ring

theorem normalized_vieta (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scale a b c*flip a b c = (scale a b c*a)*(scale a b c*b)-scale a b c*c := by
  unfold scale flip
  field_simp [ha.ne',hb.ne',hc.ne']
  <;> ring

theorem markoff_converse (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a^2+b^2+c^2=a*b*c) : scale a b c = 1 := by
  unfold scale
  rw [h]
  exact div_self (by positivity)

theorem fixed_diagonal_discriminant (X τ Z : ℝ)
    (h : Z^2-τ*X*Z+X^2+τ^2=0) :
    τ*X-Z=Z ↔ (τ^2-4)*X^2-4*τ^2=0 := by
  have hf : (2*Z-τ*X)^2=(τ^2-4)*X^2-4*τ^2 := by nlinarith only [h]
  constructor
  · intro hfix
    rw [← hf]
    have he : 2*Z-τ*X=0 := by linarith
    rw [he]; norm_num
  · intro hz
    rw [hz] at hf
    nlinarith

theorem critical_shear_ratio (τ : ℝ) (h : 2 < τ) :
    (F τ/τ)^2 = shear τ := by
  have hτ : τ ≠ 0 := by positivity
  have hp : 0 < τ^2-4 := by nlinarith
  have hs : Real.sqrt (τ^2-4) ≠ 0 := by positivity
  unfold F shear
  rw [div_pow, div_pow, Real.sq_sqrt hp.le]
  field_simp [hτ,hp.ne']
  <;> ring

theorem shear_positive (τ : ℝ) (h : 2 < τ) : 0 < shear τ := by
  unfold shear
  exact div_pos (by norm_num) (by nlinarith)

theorem shear_legendre (τ : ℝ) (h : 2 < τ) :
    4/τ^2 = shear τ/(1+shear τ) := by
  have hτ : τ ≠ 0 := by positivity
  have hp : τ^2-4 ≠ 0 := by nlinarith
  have hs : 1+shear τ ≠ 0 := by have := shear_positive τ h; positivity
  unfold shear at hs ⊢
  field_simp [hτ,hp,hs]
  <;> ring

theorem shear_modular_formula (χ : ℝ) (h : 0 < χ) :
    256*((χ/(1+χ))^2-χ/(1+χ)+1)^3 /
      ((χ/(1+χ))^2*(1-χ/(1+χ))^2) = shearJ χ := by
  have h1 : 1+χ ≠ 0 := by positivity
  have h2 : 1-χ/(1+χ) ≠ 0 := by
    intro he
    have hh : χ/(1+χ)=1 := by linarith
    have := (div_eq_iff h1).mp hh
    linarith
  have h3 : χ/(1+χ) ≠ 0 := div_ne_zero h.ne' h1
  unfold shearJ
  field_simp [h.ne',h1,h2,h3]
  <;> ring

theorem shear_modular_reciprocal (χ : ℝ) (h : 0 < χ) : shearJ (1/χ) = shearJ χ := by
  have h1 : 1+χ ≠ 0 := by positivity
  have h2 : 1+1/χ ≠ 0 := by positivity
  unfold shearJ
  field_simp [h.ne',h1,h2]
  <;> ring

theorem kennedy_ratio_pos : 0 < η := by
  unfold η
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  nlinarith

theorem kennedy_quadratic : η^2+2*η=1 := by
  unfold η
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem trace_square_relation : τ₂^2 = τ₁ := by
  unfold τ₂ τ₁
  exact Real.sq_sqrt (by positivity)

theorem trace_kennedy_inverse : τ₁ = 2/η := by
  have hp := kennedy_ratio_pos
  apply (eq_div_iff hp.ne').2
  unfold τ₁ η
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem critical_shear_first : shear τ₁ = η/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : τ₁^2-4 ≠ 0 := by unfold τ₁; nlinarith [Real.sqrt_nonneg 2]
  unfold shear
  apply (div_eq_iff hp).2
  unfold τ₁ η
  ring_nf
  nlinarith [congrArg (fun x : ℝ => x*Real.sqrt 2) h]

theorem critical_shear_second : shear τ₂ = 2/η := by
  have hp := kennedy_ratio_pos
  unfold shear
  rw [trace_square_relation]
  have hn : τ₁-4 ≠ 0 := by unfold τ₁; unfold η at hp; linarith
  field_simp [hp.ne',hn]
  unfold τ₁ η
  ring

theorem critical_shears_product : shear τ₁*shear τ₂=1 := by
  rw [critical_shear_first,critical_shear_second]
  field_simp [kennedy_ratio_pos.ne']

theorem F_square (τ : ℝ) (h : 2 < τ) :
    F τ^2 = 4*τ^2/(τ^2-4) := by
  unfold F
  rw [div_pow,Real.sq_sqrt (by nlinarith : 0 ≤ τ^2-4)]
  ring

theorem reciprocal_shear_under_F (τ : ℝ) (h : 2 < τ) :
    shear (F τ) = 1/shear τ := by
  have hp : τ^2-4 ≠ 0 := by nlinarith
  have he : 4*τ^2/(τ^2-4)-4=16/(τ^2-4) := by
    field_simp [hp]
    <;> ring
  unfold shear
  rw [F_square τ h,he]
  field_simp [hp]
  <;> ring

theorem F_involution (τ : ℝ) (h : 2 < τ) : F (F τ) = τ := by
  have hp : 0 < τ^2-4 := by nlinarith
  have hf : 0 < F τ := by unfold F; positivity
  have he : F τ^2-4=16/(τ^2-4) := by
    rw [F_square τ h]
    field_simp [hp.ne']
    <;> ring
  have hgt : 2 < F τ := by
    have hn : 0 < 16/(τ^2-4) := by positivity
    by_contra! hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ F τ+2 by positivity)]
  have hs : F (F τ)^2 = τ^2 := by
    rw [F_square (F τ) hgt,he,F_square τ h]
    field_simp [hp.ne']
    <;> ring
  have hff : 0 < F (F τ) := by
    have hpos : 0 < F τ ^ 2 - 4 := by nlinarith
    unfold F at ⊢
    exact div_pos (mul_pos (by norm_num) hf) (Real.sqrt_pos.2 hpos)
  nlinarith [mul_pos hff (show 0 < τ by linarith)]

theorem unique_fixed_trace (τ : ℝ) (h : 2 < τ) : F τ = τ ↔ τ = Real.sqrt 8 := by
  have hp : 0 < τ^2-4 := by nlinarith
  have h8 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  constructor
  · intro he
    have hs := F_square τ h
    rw [he] at hs
    have he' := (eq_div_iff hp.ne').mp hs
    have hz : τ^2*(τ^2-8)=0 := by nlinarith only [he']
    have hτ : τ^2 ≠ 0 := by positivity
    have hq := (mul_eq_zero.mp hz).resolve_left hτ
    have hs8 := Real.sqrt_nonneg 8
    nlinarith
  · intro he
    have hs := F_square τ h
    have ht : τ^2=8 := by rw [he,h8]
    rw [ht] at hs
    norm_num at hs
    have hf : 0 < F τ := by unfold F; positivity
    nlinarith
#print axioms scale_positive
#print axioms normalized_markoff
#print axioms scale_rescaling
#print axioms normalized_rescaling
#print axioms flip_positive
#print axioms flip_scale_preservation
#print axioms normalized_vieta
#print axioms markoff_converse
#print axioms fixed_diagonal_discriminant
#print axioms critical_shear_ratio
#print axioms shear_positive
#print axioms shear_legendre
#print axioms shear_modular_formula
#print axioms shear_modular_reciprocal
#print axioms kennedy_ratio_pos
#print axioms kennedy_quadratic
#print axioms trace_square_relation
#print axioms trace_kennedy_inverse
#print axioms critical_shear_first
#print axioms critical_shear_second
#print axioms critical_shears_product
#print axioms F_square
#print axioms reciprocal_shear_under_F
#print axioms F_involution
#print axioms unique_fixed_trace
end Manuscript17.Dec16Penner
