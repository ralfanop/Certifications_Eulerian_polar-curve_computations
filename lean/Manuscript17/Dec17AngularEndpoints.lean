import Mathlib
noncomputable section
namespace Manuscript17.Dec17AngularEndpoints
open Real MeasureTheory intervalIntegral Set
/-! M17 thm:m17-res-endpoints, eq:m17-res-PQ through eq:m17-res-kappa.
The angular integrals, the actual integration by parts and the endpoint
transfer. Differentiation under the integral in the analytic inverse
Langevin profile and the MRS inverse are explicit hypotheses, not
asserted as new classical results. -/
def P (h : ℝ→ℝ) (a : ℝ) := ∫ u in (0:ℝ)..(Real.pi/2), h (a*Real.sin u)
def Q (h : ℝ→ℝ) (a : ℝ) := ∫ u in (0:ℝ)..(Real.pi/2), Real.sin u^2*h (a*Real.sin u)
def P1 (g : ℝ→ℝ) (a : ℝ) := ∫ u in (0:ℝ)..(Real.pi/2), Real.sin u*g (a*Real.sin u)
def Q1 (g : ℝ→ℝ) (a : ℝ) := ∫ u in (0:ℝ)..(Real.pi/2), Real.sin u^3*g (a*Real.sin u)
def boundary (h : ℝ→ℝ) (a u : ℝ) := Real.sin u*Real.cos u*h (a*Real.sin u)
def jet (h g : ℝ→ℝ) (a u : ℝ) :=
  (1-2*Real.sin u^2)*h (a*Real.sin u)+a*(Real.sin u-Real.sin u^3)*g (a*Real.sin u)
def Phi (h : ℝ→ℝ) (a : ℝ) := a^2*Q h a/Real.pi
def low (h : ℝ→ℝ) (a : ℝ) := 4/Real.pi*P h a
def high (h g : ℝ→ℝ) (a : ℝ) := 4/Real.pi*(P h a+a*P1 g a)

theorem boundary_zero (h : ℝ→ℝ) (a : ℝ) : boundary h a 0=0 := by simp [boundary]
theorem boundary_right (h : ℝ→ℝ) (a : ℝ) : boundary h a (Real.pi/2)=0 := by simp [boundary]
theorem boundary_derivative (h g : ℝ→ℝ) (a u : ℝ)
    (hd : ∀ x, HasDerivAt h (g x) x) :
    HasDerivAt (boundary h a) (jet h g a u) u := by
  have hh := (hd (a*Real.sin u)).comp u ((Real.hasDerivAt_sin u).const_mul a)
  have hb := ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)).mul hh
  convert hb using 1
  · rfl
  · simp only [jet,Function.comp_apply,Pi.mul_apply]
    linear_combination (-h (a*Real.sin u)-a*Real.sin u*g (a*Real.sin u))*(Real.sin_sq_add_cos_sq u)
theorem angular_h_integrable (h : ℝ→ℝ) (a : ℝ) (hc : Continuous h) :
    IntervalIntegrable (fun u => h (a*Real.sin u)) volume 0 (Real.pi/2) :=
  (hc.comp (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
theorem angular_Q_integrable (h : ℝ→ℝ) (a : ℝ) (hc : Continuous h) :
    IntervalIntegrable (fun u => Real.sin u^2*h (a*Real.sin u)) volume 0 (Real.pi/2) :=
  ((Real.continuous_sin.pow 2).mul (hc.comp (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
theorem angular_P1_integrable (g : ℝ→ℝ) (a : ℝ) (hc : Continuous g) :
    IntervalIntegrable (fun u => Real.sin u*g (a*Real.sin u)) volume 0 (Real.pi/2) :=
  (Real.continuous_sin.mul (hc.comp (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
theorem angular_Q1_integrable (g : ℝ→ℝ) (a : ℝ) (hc : Continuous g) :
    IntervalIntegrable (fun u => Real.sin u^3*g (a*Real.sin u)) volume 0 (Real.pi/2) :=
  ((Real.continuous_sin.pow 3).mul (hc.comp (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
theorem jet_integrable (h g : ℝ→ℝ) (a : ℝ) (hh : Continuous h) (hg : Continuous g) :
    IntervalIntegrable (jet h g a) volume 0 (Real.pi/2) := by
  have hc : Continuous (jet h g a) := by unfold jet; fun_prop
  exact hc.intervalIntegrable _ _
theorem jet_integral_zero (h g : ℝ→ℝ) (a : ℝ) (hh : Continuous h) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt h (g x) x) :
    (∫ u in (0:ℝ)..(Real.pi/2),jet h g a u)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => boundary_derivative h g a u hd) (jet_integrable h g a hh hg),
    boundary_zero,boundary_right,sub_self]
theorem jet_split (h g : ℝ→ℝ) (a : ℝ) :
    jet h g a=(fun u => (h (a*Real.sin u)-2*(Real.sin u^2*h (a*Real.sin u)))+
      a*(Real.sin u*g (a*Real.sin u)-Real.sin u^3*g (a*Real.sin u))) := by
  funext u; unfold jet; ring
theorem jet_integral_split (h g : ℝ→ℝ) (a : ℝ) (hh : Continuous h) (hg : Continuous g) :
    (∫ u in (0:ℝ)..(Real.pi/2),jet h g a u)=P h a-2*Q h a+a*(P1 g a-Q1 g a) := by
  rw [jet_split]
  have hP := angular_h_integrable h a hh
  have hQ := angular_Q_integrable h a hh
  have hP1 := angular_P1_integrable g a hg
  have hQ1 := angular_Q1_integrable g a hg
  rw [intervalIntegral.integral_add (hP.sub (hQ.const_mul 2)) ((hP1.sub hQ1).const_mul a),
    intervalIntegral.integral_sub hP (hQ.const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hP1 hQ1]
  rfl
theorem actual_PQ_identity (h g : ℝ→ℝ) (a : ℝ) (hh : Continuous h) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt h (g x) x) :
    P h a-2*Q h a+a*(P1 g a-Q1 g a)=0 := by
  rw [← jet_integral_split h g a hh hg,jet_integral_zero h g a hh hg hd]
theorem PplusQ (h g : ℝ→ℝ) (a : ℝ)
    (he : P h a-2*Q h a+a*(P1 g a-Q1 g a)=0) :
    P h a+a*P1 g a=2*Q h a+a*Q1 g a := by linarith
theorem Phi_derivative (h g : ℝ→ℝ) (a : ℝ)
    (hd : HasDerivAt (Q h) (Q1 g a) a) :
    HasDerivAt (Phi h) ((2*a*Q h a+a^2*Q1 g a)/Real.pi) a := by
  convert ((hasDerivAt_pow 2 a).mul hd).div_const Real.pi using 1
  · rfl
  · simp
theorem aP_derivative (h g : ℝ→ℝ) (a : ℝ) (hd : HasDerivAt (P h) (P1 g a) a) :
    HasDerivAt (fun v => v*P h v) (P h a+a*P1 g a) a := by
  convert (hasDerivAt_id a).mul hd using 1
  · rfl
  · simp [id_eq]
theorem high_Phi (h g : ℝ→ℝ) (a : ℝ) (ha : 0<a)
    (he : P h a-2*Q h a+a*(P1 g a-Q1 g a)=0)
    (hd : HasDerivAt (Q h) (Q1 g a) a) :
    high h g a=4*deriv (Phi h) a/a := by
  rw [(Phi_derivative h g a hd).deriv]
  unfold high
  rw [PplusQ h g a he]
  field_simp [Real.pi_ne_zero,ha.ne'] <;> ring
theorem F_prime_transfer (a d : ℝ) (ha : 0<a) (hd : 0<d) (F' : ℝ)
    (h : F'*d=a/2) : F'=a/(2*d) := by
  apply (eq_div_iff (by positivity : 2*d≠0)).2
  linarith
theorem high_inverse_derivative (a d F' : ℝ) (ha : 0<a) (hd : 0<d)
    (h : F'*d=a/2) : 4*d/a=2/F' := by
  rw [F_prime_transfer a d ha hd F' h]
  field_simp [ha.ne',hd.ne'] <;> ring
theorem P_at_zero (h : ℝ→ℝ) (hh : h 0=12) : P h 0=6*Real.pi := by
  unfold P
  simp [hh,intervalIntegral.integral_const,smul_eq_mul]
  ring
theorem low_at_zero (h : ℝ→ℝ) (hh : h 0=12) : low h 0=24 := by
  unfold low
  rw [P_at_zero h hh]
  field_simp [Real.pi_ne_zero] <;> norm_num
theorem P_nonnegative (h : ℝ→ℝ) (a : ℝ) (hh : ∀ x, 0≤h x) : 0≤P h a := by
  unfold P
  apply intervalIntegral.integral_nonneg (by positivity)
  intro u hu
  exact hh _
theorem Q_le_P (h : ℝ→ℝ) (a : ℝ) (hh : Continuous h) (hp : ∀ x, 0≤h x) :
    Q h a≤P h a := by
  unfold Q P
  apply intervalIntegral.integral_mono_on (by positivity) (angular_Q_integrable h a hh) (angular_h_integrable h a hh)
  intro u hu
  have hs : Real.sin u^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq u,sq_nonneg (Real.cos u)]
  simpa using mul_le_mul_of_nonneg_right hs (hp (a*Real.sin u))
theorem Phi_upper (h : ℝ→ℝ) (a : ℝ) (hh : Continuous h) (hp : ∀ x, 0≤h x) :
    Phi h a≤a^2*P h a/Real.pi := by
  unfold Phi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Q_le_P h a hh hp) (sq_nonneg a)) Real.pi_pos.le
theorem condition_from_P (h g : ℝ→ℝ) (a : ℝ) (hp : 0<P h a) :
    high h g a/low h a=1+a*P1 g a/P h a := by
  unfold high low
  field_simp [Real.pi_ne_zero,hp.ne'] <;> ring
theorem lower_endpoint_transfer (a P I : ℝ) (ha : 0<a) (h : a*P=Real.pi/2*I) :
    4/Real.pi*P=2*I/a := by
  field_simp [Real.pi_ne_zero,ha.ne']
  linarith
#print axioms boundary_zero
#print axioms boundary_right
#print axioms boundary_derivative
#print axioms angular_h_integrable
#print axioms angular_Q_integrable
#print axioms angular_P1_integrable
#print axioms angular_Q1_integrable
#print axioms jet_integrable
#print axioms jet_integral_zero
#print axioms jet_split
#print axioms jet_integral_split
#print axioms actual_PQ_identity
#print axioms PplusQ
#print axioms Phi_derivative
#print axioms aP_derivative
#print axioms high_Phi
#print axioms F_prime_transfer
#print axioms high_inverse_derivative
#print axioms P_at_zero
#print axioms low_at_zero
#print axioms P_nonnegative
#print axioms Q_le_P
#print axioms Phi_upper
#print axioms condition_from_P
#print axioms lower_endpoint_transfer
end Manuscript17.Dec17AngularEndpoints
