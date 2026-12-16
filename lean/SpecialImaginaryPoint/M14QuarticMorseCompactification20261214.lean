import SpecialImaginaryPoint.M14QuarticTopology

/-! December 14 manuscript: actual auxiliary Morse function and its
reciprocal-coordinate extension, local projective equation and the
twice-punctured normalized real curve. The one-point compactification
model is the one already constructed in #843. Scheme normalization and
the E6 analytic classification are classical inputs, not reproved. -/
noncomputable section
namespace Manuscript14.QuarticMorseCompactification
open Manuscript14.ElementaryEquations Manuscript14.QuarticTopology
open Set Filter Topology
open scoped OnePoint

theorem quartic_completed_square (x : ℝ) :
    quartic x+1/32=(x^2-1/4)^2 := by
  unfold quartic
  ring

theorem quartic_minimum_locus (x : ℝ) :
    -1/32≤quartic x ∧ (quartic x= -1/32 ↔ x=1/2 ∨ x= -1/2) := by
  have h := quartic_completed_square x
  refine ⟨by nlinarith [sq_nonneg (x^2-1/4)],?_⟩
  constructor
  · intro he
    have hz : (x^2-1/4)^2=0 := by linarith
    have hx : x^2-1/4=0 := by nlinarith
    have hp : (x-1/2)*(x+1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with h1|h2
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num [quartic]

def radicand (x : ℝ) := 1+2*quartic x
def morse (x : ℝ) := -(Real.sqrt (radicand x))⁻¹

theorem radicand_lower (x : ℝ) : 15/16≤radicand x := by
  unfold radicand
  linarith [(quartic_minimum_locus x).1]

theorem morse_negative (x : ℝ) : morse x<0 := by
  unfold morse
  exact neg_neg_of_pos (inv_pos.mpr (Real.sqrt_pos.2 (by linarith [radicand_lower x])))

theorem morse_order (x y : ℝ) : morse x ≤ morse y ↔ quartic x≤quartic y := by
  have hx : 0<Real.sqrt (radicand x) := Real.sqrt_pos.2 (by linarith [radicand_lower x])
  have hy : 0<Real.sqrt (radicand y) := Real.sqrt_pos.2 (by linarith [radicand_lower y])
  unfold morse
  rw [neg_le_neg_iff,inv_le_inv₀ hy hx]
  constructor
  · intro h
    have hsq : (Real.sqrt (radicand x))^2≤(Real.sqrt (radicand y))^2 :=
      pow_le_pow_left₀ hx.le h 2
    rw [Real.sq_sqrt (by linarith [radicand_lower x]),Real.sq_sqrt (by linarith [radicand_lower y])] at hsq
    unfold radicand at hsq
    linarith
  · intro h
    apply Real.sqrt_le_sqrt
    unfold radicand
    linarith

theorem morse_minimum_locus (x : ℝ) :
    (∀ y : ℝ,morse x ≤ morse y) ↔ x=1/2 ∨ x= -1/2 := by
  constructor
  · intro h
    have hh := (morse_order x (1/2)).mp (h (1/2))
    have he : quartic (1/2)= -1/32 := by norm_num [quartic]
    rw [he] at hh
    exact (quartic_minimum_locus x).2.mp (le_antisymm hh (quartic_minimum_locus x).1)
  · intro h y
    apply (morse_order x y).mpr
    rw [(quartic_minimum_locus x).2.mpr h]
    exact (quartic_minimum_locus y).1

def qprime (x : ℝ) := 4*x^3-x

theorem quartic_derivative (x : ℝ) : HasDerivAt quartic (qprime x) x := by
  unfold quartic qprime
  convert (((hasDerivAt_id x).pow 4).sub ((hasDerivAt_id x).pow 2 |>.div_const 2)).add
    (hasDerivAt_const x (1/32:ℝ)) using 1 <;> try (funext y) <;> norm_num [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq] <;> ring

theorem qprime_derivative (x : ℝ) : HasDerivAt qprime (12*x^2-1) x := by
  unfold qprime
  convert (((hasDerivAt_id x).pow 3).const_mul 4).sub (hasDerivAt_id x) using 1 <;> try (funext y) <;> norm_num [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq] <;> ring

theorem radicand_derivative (x : ℝ) : HasDerivAt radicand (2*qprime x) x := by
  unfold radicand
  exact ((quartic_derivative x).const_mul 2).const_add 1

theorem morse_derivative (x : ℝ) :
    HasDerivAt morse (qprime x/(Real.sqrt (radicand x))^3) x := by
  have hp : 0<radicand x := by linarith [radicand_lower x]
  have hn := (Real.sqrt_pos.2 hp).ne'
  have h := (((radicand_derivative x).sqrt hp.ne').inv hn).neg
  unfold morse
  convert h using 1
  field_simp [hn] <;> ring

theorem morse_critical_locus (x : ℝ) :
    deriv morse x=0 ↔ x=0 ∨ x=1/2 ∨ x= -1/2 := by
  rw [(morse_derivative x).deriv]
  have hn := (Real.sqrt_pos.2 (show 0<radicand x by linarith [radicand_lower x])).ne'
  rw [div_eq_zero_iff]
  simp only [pow_eq_zero_iff (by norm_num : (3:ℕ)≠0),hn,or_false]
  have he : qprime x=x*(2*x-1)*(2*x+1) := by unfold qprime; ring
  rw [he,mul_eq_zero,mul_eq_zero]
  constructor
  · rintro ((h|h)|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem morse_second_critical (x : ℝ) (hx : qprime x=0) :
    deriv (deriv morse) x=(12*x^2-1)/(Real.sqrt (radicand x))^3 := by
  have he : deriv morse=fun y=>qprime y/(Real.sqrt (radicand y))^3 :=
    funext fun y=>(morse_derivative y).deriv
  rw [he]
  have hp : 0<radicand x := by linarith [radicand_lower x]
  have hn := (Real.sqrt_pos.2 hp).ne'
  have hd := (qprime_derivative x).div ((radicand_derivative x).sqrt hp.ne' |>.pow 3)
    (pow_ne_zero _ hn)
  have hd' : HasDerivAt (fun y=>qprime y/(Real.sqrt (radicand y))^3) _ x := hd
  rw [hd'.deriv,hx]
  simp only [Pi.pow_apply]
  field_simp [hn] <;> ring

theorem morse_minima_nondegenerate :
    0<deriv (deriv morse) (1/2) ∧ 0<deriv (deriv morse) (-1/2) := by
  constructor
  · rw [morse_second_critical (1/2) (by norm_num [qprime])]
    exact div_pos (by norm_num) (pow_pos (Real.sqrt_pos.2 (by linarith [radicand_lower (1/2)])) _)
  · rw [morse_second_critical (-1/2) (by norm_num [qprime])]
    exact div_pos (by norm_num) (pow_pos (Real.sqrt_pos.2 (by linarith [radicand_lower (-1/2)])) _)

theorem morse_zero_nondegenerate : deriv (deriv morse) 0<0 := by
  rw [morse_second_critical _ (by norm_num [qprime])]
  norm_num
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (Real.sqrt_pos.2 (by linarith [radicand_lower 0])) _)

def reciprocalRadicand (t : ℝ) := 2-t^2+17*t^4/16
def reciprocalMorse (t : ℝ) := -t^2*(Real.sqrt (reciprocalRadicand t))⁻¹

theorem reciprocal_radicand_lower (t : ℝ) : 7/4≤reciprocalRadicand t := by
  unfold reciprocalRadicand
  nlinarith [sq_nonneg (t^2-1/2),sq_nonneg (t^2)]

theorem reciprocal_chart_identity (t : ℝ) (ht : t≠0) :
    morse (1/t)=reciprocalMorse t := by
  have he : radicand (1/t)*t^4=reciprocalRadicand t := by
    unfold radicand quartic reciprocalRadicand
    field_simp [ht] <;> ring
  have ht2 : 0<t^2 := sq_pos_of_ne_zero ht
  have hr : 0<radicand (1/t) := by linarith [radicand_lower (1/t)]
  have hs : Real.sqrt (reciprocalRadicand t)=Real.sqrt (radicand (1/t))*t^2 := by
    rw [← he,Real.sqrt_mul hr.le,show t^4=(t^2)^2 by ring,Real.sqrt_sq ht2.le]
  unfold morse reciprocalMorse
  rw [hs]
  field_simp [(Real.sqrt_pos.2 hr).ne',ht] <;> ring

theorem reciprocal_morse_smooth (n : WithTop ℕ∞) :
    ContDiff ℝ n reciprocalMorse := by
  have hc : ContDiff ℝ n reciprocalRadicand := by unfold reciprocalRadicand; fun_prop
  have hs := hc.sqrt (fun t=>(show 0<reciprocalRadicand t by linarith [reciprocal_radicand_lower t]).ne')
  have hi := hs.inv (fun t=>(Real.sqrt_pos.2
    (show 0<reciprocalRadicand t by linarith [reciprocal_radicand_lower t])).ne')
  unfold reciprocalMorse
  exact ((contDiff_id.pow 2).neg).mul hi

theorem reciprocal_morse_value : reciprocalMorse 0=0 := by
  simp [reciprocalMorse]

def reciprocalFactor (t : ℝ) := (Real.sqrt (reciprocalRadicand t))⁻¹

theorem reciprocal_factor_smooth (n : WithTop ℕ∞) : ContDiff ℝ n reciprocalFactor := by
  have hc : ContDiff ℝ n reciprocalRadicand := by unfold reciprocalRadicand; fun_prop
  exact (hc.sqrt (fun t=>(show 0<reciprocalRadicand t by linarith [reciprocal_radicand_lower t]).ne')).inv
    (fun t=>(Real.sqrt_pos.2 (show 0<reciprocalRadicand t by linarith [reciprocal_radicand_lower t])).ne')

theorem reciprocal_morse_derivative (t : ℝ) :
    deriv reciprocalMorse t= -2*t*reciprocalFactor t-t^2*deriv reciprocalFactor t := by
  have h := ((reciprocal_factor_smooth 1).differentiable one_ne_zero t).hasDerivAt
  have hh := ((hasDerivAt_id t).pow 2).neg.mul h
  convert hh.deriv using 1
  · rfl
  · simp
    ring

theorem reciprocal_morse_critical : deriv reciprocalMorse 0=0 := by
  rw [reciprocal_morse_derivative]
  ring

theorem reciprocal_morse_second : deriv (deriv reciprocalMorse) 0= -Real.sqrt 2 := by
  have he : deriv reciprocalMorse=fun t=> -2*t*reciprocalFactor t-t^2*deriv reciprocalFactor t :=
    funext reciprocal_morse_derivative
  rw [he]
  have h1 := ((reciprocal_factor_smooth 1).differentiable one_ne_zero 0).hasDerivAt
  have h2 := ((reciprocal_factor_smooth (1+1)).deriv'.differentiable one_ne_zero 0).hasDerivAt
  have h := (((hasDerivAt_id (0:ℝ)).const_mul (-2)).mul h1).sub
    (((hasDerivAt_id (0:ℝ)).pow 2).mul h2)
  have h' : HasDerivAt (fun t : ℝ => -2*t*reciprocalFactor t-t^2*deriv reciprocalFactor t) _ 0 := h
  rw [h'.deriv]
  simp only [id_eq,mul_zero,zero_mul,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,
    sub_zero,add_zero,zero_add,pow_one]
  unfold reciprocalFactor reciprocalRadicand
  norm_num
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  field_simp [hn] <;> nlinarith

def chartDenominator (t : ℝ) := 1-t^2/2+t^4/32
def chartU (t : ℝ) := t^3/chartDenominator t
def chartV (t : ℝ) := -t^4/chartDenominator t

theorem local_denominator_positive (t : ℝ) (ht : |t|≤1) :
    0<chartDenominator t := by
  have hsq : t^2≤1 := by
    nlinarith [sq_abs t,mul_nonneg (sub_nonneg.mpr ht) (show 0≤1+|t| by positivity)]
  unfold chartDenominator
  nlinarith [sq_nonneg (t^2)]

theorem local_projective_equation (t : ℝ) (ht : |t|≤1) :
    chartU t^4-chartU t^2*chartV t^2/2+chartV t^4/32+chartV t^3=0 := by
  have hn := (local_denominator_positive t ht).ne'
  unfold chartU chartV
  field_simp [hn]
  unfold chartDenominator
  ring

theorem local_projective_tangent (t : ℝ) (ht : |t|≤1) (hn : t≠0) :
    chartV t/chartU t= -t := by
  unfold chartV chartU
  field_simp [hn,(local_denominator_positive t ht).ne'] <;> ring

end Manuscript14.QuarticMorseCompactification

#print axioms Manuscript14.QuarticMorseCompactification.quartic_completed_square
#print axioms Manuscript14.QuarticMorseCompactification.quartic_minimum_locus
#print axioms Manuscript14.QuarticMorseCompactification.radicand_lower
#print axioms Manuscript14.QuarticMorseCompactification.morse_negative
#print axioms Manuscript14.QuarticMorseCompactification.morse_order
#print axioms Manuscript14.QuarticMorseCompactification.morse_minimum_locus
#print axioms Manuscript14.QuarticMorseCompactification.quartic_derivative
#print axioms Manuscript14.QuarticMorseCompactification.qprime_derivative
#print axioms Manuscript14.QuarticMorseCompactification.radicand_derivative
#print axioms Manuscript14.QuarticMorseCompactification.morse_derivative
#print axioms Manuscript14.QuarticMorseCompactification.morse_critical_locus
#print axioms Manuscript14.QuarticMorseCompactification.morse_second_critical
#print axioms Manuscript14.QuarticMorseCompactification.morse_minima_nondegenerate
#print axioms Manuscript14.QuarticMorseCompactification.morse_zero_nondegenerate
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_radicand_lower
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_chart_identity
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_morse_smooth
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_morse_value
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_factor_smooth
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_morse_derivative
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_morse_critical
#print axioms Manuscript14.QuarticMorseCompactification.reciprocal_morse_second
#print axioms Manuscript14.QuarticMorseCompactification.local_denominator_positive
#print axioms Manuscript14.QuarticMorseCompactification.local_projective_equation
#print axioms Manuscript14.QuarticMorseCompactification.local_projective_tangent
