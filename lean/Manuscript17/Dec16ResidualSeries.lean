import Mathlib
noncomputable section
namespace Manuscript17.Dec16ResidualSeries
/-! Cyclohedral.tex §8.2, §8.4, §8.5: exact Taylor-jet algebra.
The analytic expansions of the inverse Langevin and MRS profiles are inputs;
the polynomial certificates below do not assert analytic remainder estimates. -/
def F3 (a : ℚ) := a/12-a^2/20+4*a^3/525
def D (a : ℚ) := 1/12-a/20+4*a^2/525
def J2 (a : ℚ) := 12+36*a/5+564*a^2/175
def Q3 (x : ℚ) := 5/4+x
def Q5 (x : ℚ) := 9/8+3*x/2+x^2/2
def G (a x : ℚ) := 24+48/5*(2+x)*a+48/175*(35+45*x+22*x^2)*a^2
def L (a : ℚ) := G a (-1)
def U (a : ℚ) := G a 1
def C2 (a : ℚ) := 1+4*a/5+124*a^2/175
def B1 (a x : ℚ) := x-22/35*a*(1-x^2)

theorem profile_factor (a : ℚ) : F3 a = a*D a := by
  unfold F3 D; ring
theorem reciprocal_jet (a : ℚ) :
    D a*J2 a = 1+a^3*(-93/875+752*a/30625) := by
  unfold D J2; ring
theorem reciprocal_exact_error (a : ℚ) (h : D a ≠ 0) :
    1/D a-J2 a = a^3*(93/875-752*a/30625)/D a := by
  have he := reciprocal_jet a
  apply (eq_div_iff h).2
  field_simp [h]
  nlinarith only [he]
theorem profile_square_jet (a : ℚ) :
    (4*F3 a)^2 = a^2/9+a^3*(-2/15+ (1/25+32/1575)*a-32/2625*a^2+256/275625*a^3) := by
  unfold F3; ring
theorem cubic_divided_difference (v w : ℚ) :
    v^3-w^3=(v-w)*(v^2+v*w+w^2) := by ring
theorem quintic_divided_difference (v w : ℚ) :
    v^5-w^5=(v-w)*(v^4+v^3*w+v^2*w^2+v*w^3+w^4) := by ring
theorem cubic_rotated (c d : ℚ) :
    (c+d)^2+(c+d)*(c-d)+(c-d)^2=3*c^2+d^2 := by ring
theorem quintic_rotated (c d : ℚ) :
    (c+d)^4+(c+d)^3*(c-d)+(c+d)^2*(c-d)^2+(c+d)*(c-d)^3+(c-d)^4 =
      5*c^4+10*c^2*d^2+d^4 := by ring
theorem cubic_angular_average (x : ℚ) :
    6*((1+x)/2)*(3/8)+2*((1-x)/2)*(1/8)=Q3 x := by
  unfold Q3; ring
theorem quintic_angular_average (x : ℚ) :
    10*((1+x)/2)^2*(5/16)+20*((1+x)/2)*((1-x)/2)*(1/16)+
      2*((1-x)/2)^2*(1/16)=Q5 x := by
  unfold Q5; ring
theorem symbol_truncated_substitution (a x : ℚ) :
    J2 a+12+(144/5)*(a/3-a^2/5)*Q3 x+(19008/175)*(a^2/9)*Q5 x=G a x := by
  unfold J2 Q3 Q5 G; ring
theorem chebyshev_jet (a x : ℚ) :
    G a x=24+48/5*(2+x)*a+48/175*(46+45*x+11*(2*x^2-1))*a^2 := by
  unfold G; ring
theorem lower_jet (a : ℚ) : L a=24+48*a/5+576*a^2/175 := by
  unfold L G; ring
theorem upper_jet (a : ℚ) : U a=24+144*a/5+4896*a^2/175 := by
  unfold U G; ring
theorem width_jet (a : ℚ) : U a-L a=96*a*(9*a+7)/35 := by
  unfold U L G; ring
theorem midpoint_jet (a : ℚ) : (U a+L a)/2=24+96*a/5+2736*a^2/175 := by
  unfold U L G; ring
theorem width_positive (a : ℚ) (ha : 0 < a) : 0 < U a-L a := by
  rw [width_jet]; positivity
theorem lower_positive (a : ℚ) (ha : 0 ≤ a) : 0 < L a := by
  rw [lower_jet]; positivity
theorem symbol_difference (a x y : ℚ) :
    G a y-G a x=(y-x)*(48*a/5+48*a^2/175*(45+22*(x+y))) := by
  unfold G; ring
theorem symbol_increasing (a x y : ℚ) (ha : 0 < a) (hx : -1 ≤ x) (hy : x < y) :
    G a x < G a y := by
  have hh : 0 < 45+22*(x+y) := by linarith
  have hp : 0 < (y-x)*(48*a/5+48*a^2/175*(45+22*(x+y))) := by positivity
  rw [← symbol_difference] at hp
  linarith
theorem normalised_numerator (a x : ℚ) :
    2*G a x-U a-L a=96*a*(22*a*x^2+45*a*x-22*a+35*x)/175 := by
  unfold G U L; ring
theorem normalised_jet_error (a x : ℚ) :
    2*G a x-U a-L a-(U a-L a)*B1 a x =
      19008*a^3*(1-x^2)/1225 := by
  unfold G U L B1; ring
theorem normalised_endpoint (a : ℚ) (ha : 0 < a) :
    (2*G a (-1)-U a-L a)/(U a-L a) = -1 ∧
    (2*G a 1-U a-L a)/(U a-L a) = 1 := by
  have hn := (width_positive a ha).ne'
  change (2*L a-U a-L a)/(U a-L a) = -1 ∧
    (2*U a-U a-L a)/(U a-L a) = 1
  constructor <;> apply (div_eq_iff hn).2 <;> ring
theorem condition_jet_error (a : ℚ) :
    U a-L a*C2 a= -a^3*(8256/875+71424*a/30625) := by
  unfold U L G C2; ring
theorem condition_jet_exact (a : ℚ) (ha : 0 ≤ a) :
    U a/L a-C2 a= -a^3*(8256/875+71424*a/30625)/L a := by
  have h := (lower_positive a ha).ne'
  have he := condition_jet_error a
  apply (eq_div_iff h).2
  field_simp [h]
  nlinarith only [he]
#print axioms profile_factor
#print axioms reciprocal_jet
#print axioms reciprocal_exact_error
#print axioms profile_square_jet
#print axioms cubic_divided_difference
#print axioms quintic_divided_difference
#print axioms cubic_rotated
#print axioms quintic_rotated
#print axioms cubic_angular_average
#print axioms quintic_angular_average
#print axioms symbol_truncated_substitution
#print axioms chebyshev_jet
#print axioms lower_jet
#print axioms upper_jet
#print axioms width_jet
#print axioms midpoint_jet
#print axioms width_positive
#print axioms lower_positive
#print axioms symbol_difference
#print axioms symbol_increasing
#print axioms normalised_numerator
#print axioms normalised_jet_error
#print axioms normalised_endpoint
#print axioms condition_jet_error
#print axioms condition_jet_exact
end Manuscript17.Dec16ResidualSeries
