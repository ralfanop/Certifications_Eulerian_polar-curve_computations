import M15V641Chapter19ThetaQuartic
import M15V641Chapter19FrickePositive

/-! Chapter 19: the actual Legendre function on the positive imaginary axis.
Real theta lattice sums, rigorous range and uniqueness. -/
open Complex Set Filter
open scoped Topology
namespace M15V641.Chapter19.ThetaAxis
noncomputable section
open M15V641.Chapter19.Modular M15V641.Chapter19.ThetaQuartic
open M15V641.Chapter19.FrickePositive
set_option maxHeartbeats 500000

def T (a y : ℝ) := ∑' n : ℤ, Real.exp (-Real.pi*((n:ℝ)+a)^2*y)
def u (y : ℝ) := T (1/2) y ^ 2 / T 0 y ^ 2

theorem thetaTerm_real (a y : ℝ) (n : ℤ) :
    thetaTerm (a:ℂ) (I*(y:ℂ)) n = (Real.exp (-Real.pi*((n:ℝ)+a)^2*y):ℂ) := by
  rw [thetaTerm]
  simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_intCast]
  congr 1
  linear_combination (Real.pi:ℂ)*((n:ℂ)+a)^2*y*Complex.I_sq

theorem T_summable (a y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℤ => Real.exp (-Real.pi*((n:ℝ)+a)^2*y)) := by
  have h := summable_norm_iff.2 (theta_summable (a:ℂ) (I*(y:ℂ)) (by simpa [mul_im] using hy))
  simpa only [thetaTerm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using h

theorem T_repr (a y : ℝ) : theta (a:ℂ) (I*(y:ℂ)) = (T a y:ℂ) := by
  unfold theta T
  rw [Complex.ofReal_tsum]
  exact tsum_congr (thetaTerm_real a y)

theorem T_pos (a y : ℝ) (hy : 0 < y) : 0 < T a y :=
  lt_of_lt_of_le (Real.exp_pos _) ((T_summable a y hy).le_tsum (0:ℤ) (fun n _ => (Real.exp_pos _).le))

theorem T0_ge_one (y : ℝ) (hy : 0 < y) : 1 ≤ T 0 y := by
  simpa [T] using ((T_summable 0 y hy).le_tsum (0:ℤ) (fun n _ => (Real.exp_pos _).le))

theorem T_mono {a x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : T a y ≤ T a x := by
  exact (T_summable a y (hx.trans_le hxy)).tsum_le_tsum
    (fun n => Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ((n:ℝ)+a))) (sub_nonneg.mpr hxy)]))
    (T_summable a x hx)

theorem u_pos (y : ℝ) (hy : 0 < y) : 0 < u y := by
  unfold u
  have h2 := T_pos (1/2) y hy
  have h3 := T_pos 0 y hy
  positivity

theorem lambda_repr (y : ℝ) : lambda (I*(y:ℂ)) = ((u y)^2:ℝ) := by
  unfold lambda u
  rw [← theta_zero,← ofReal_zero,T_repr,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,T_repr]
  push_cast
  ring

theorem imag_inversion (y : ℝ) (hy : 0 < y) :
    -1/(I*(y:ℂ)) = I*((y⁻¹:ℝ):ℂ) := by
  push_cast
  field_simp [ofReal_ne_zero.2 hy.ne',Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem u_inversion (y : ℝ) (hy : 0 < y) : u (y⁻¹)^2 = 1-u y^2 := by
  have h3 : jacobiTheta (I*(y:ℂ)) ≠ 0 := by
    rw [← theta_zero,← ofReal_zero,T_repr]
    exact ofReal_ne_zero.2 (T_pos 0 y hy).ne'
  have he := lambda_inversion (I*(y:ℂ)) (by simpa [mul_im] using hy) h3
  rw [imag_inversion y hy,lambda_repr,lambda_repr] at he
  exact_mod_cast he

theorem u_lt_one (y : ℝ) (hy : 0 < y) : u y < 1 := by
  have h := u_inversion y hy
  have h' := u_pos (y⁻¹) (inv_pos.2 hy)
  have h0 := u_pos y hy
  nlinarith

theorem T_continuousAt (a y : ℝ) (hy : 0 < y) : ContinuousAt (T a) y := by
  have hi : ContinuousAt (fun x : ℝ => I*(x:ℂ)) y := by fun_prop
  have hθ : ContinuousAt (theta (a:ℂ)) (I*(y:ℂ)) := by
    rw [show theta (a:ℂ) = (fun τ => Complex.exp (Real.pi*I*(a:ℂ)^2*τ)*jacobiTheta₂ ((a:ℂ)*τ) τ) from funext (theta_shift (a:ℂ))]
    apply ContinuousAt.mul
    · fun_prop
    · have hh := continuousAt_jacobiTheta₂ ((a:ℂ)*(I*(y:ℂ))) (τ := I*(y:ℂ))
        (by simpa [mul_im] using hy)
      exact hh.comp (f := fun z : ℂ => ((a:ℂ)*z,z)) (show ContinuousAt (fun z : ℂ => ((a:ℂ)*z,z)) (I*(y:ℂ)) by fun_prop)
  have hθ' : ContinuousAt (fun x : ℝ => theta (a:ℂ) (I*(x:ℂ))) y := hθ.comp (f := fun x : ℝ => I*(x:ℂ)) hi
  have h : ContinuousAt (fun x : ℝ => (theta (a:ℂ) (I*(x:ℂ))).re) y :=
    Complex.continuous_re.continuousAt.comp hθ'
  simpa only [T_repr,ofReal_re] using h

theorem u_continuousOn : ContinuousOn u (Ioi 0) := by
  intro y hy
  exact (((T_continuousAt (1/2) y hy).pow 2).div ((T_continuousAt 0 y hy).pow 2)
    (pow_ne_zero 2 (T_pos 0 y hy).ne')).continuousWithinAt

theorem theta_half_real (y : ℝ) (hy : 0 < y) :
    T 0 (y/2)^2 = T 0 y^2 + T (1/2) y^2 ∧
    T (1/2) (y/2)^2 = 2 * T 0 y * T (1/2) y := by
  have ha := theta3_duplication (I*(y:ℂ)) (by simpa [mul_im] using hy)
  have hb := theta2_half_duplication (I*(y:ℂ)) (by simpa [mul_im] using hy)
  have he : I*(y:ℂ)/2 = I*((y/2:ℝ):ℂ) := by push_cast; ring
  rw [he,← theta_zero,← theta_zero,← ofReal_zero,T_repr,T_repr,
      show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,T_repr] at ha
  rw [he,← theta_zero,← ofReal_zero,T_repr,
      show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,T_repr,T_repr] at hb
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem u_half (y : ℝ) (hy : 0 < y) :
    u (y/2)^2 = 4*u y/(1+u y)^2 := by
  obtain ⟨h3,h2⟩ := theta_half_real y hy
  have hp := T_pos 0 y hy
  have hq := T_pos (1/2) y hy
  unfold u
  rw [h2,h3]
  field_simp
  <;> ring

theorem halfMap_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    4*a/(1+a)^2 < 4*b/(1+b)^2 := by
  have hb' : 0 < b := ha.trans hab
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hp : 0 < (b-a)*(1-a*b) := by
    apply mul_pos (sub_pos.mpr hab)
    nlinarith [mul_pos ha (sub_pos.mpr hb)]
  nlinarith

theorem u_double_order (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : u x ≤ u y) :
    u (2*x) ≤ u (2*y) := by
  by_contra! h'
  have h1 := halfMap_strictMono (u_pos (2*y) (by positivity)) h' (u_lt_one (2*x) (by positivity))
  rw [← u_half (2*y) (by positivity), ← u_half (2*x) (by positivity),
      show 2*y/2=y by ring,show 2*x/2=x by ring] at h1
  nlinarith [u_pos x hx,u_pos y hy]

theorem T_half_lower (y : ℝ) (hy : 0 < y) :
    Real.exp (-Real.pi*y/4) ≤ T (1/2) y := by
  have h := (T_summable (1/2) y hy).le_tsum (0:ℤ) (fun n _ => (Real.exp_pos _).le)
  convert h using 1
  congr 1
  norm_num
  ring

theorem half_square_min (n : ℤ) : (1:ℝ)/4 ≤ ((n:ℝ)+1/2)^2 := by
  rcases le_or_gt 0 n with hn|hn
  · have h : 0 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith
  · have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith

theorem T_half_upper (y : ℝ) (hy : 1 ≤ y) :
    T (1/2) y ≤ T (1/2) 1 * Real.exp (-Real.pi*(y-1)/4) := by
  unfold T
  rw [← tsum_mul_right]
  apply (T_summable (1/2) y (by linarith)).tsum_le_tsum _ ((T_summable (1/2) 1 (by norm_num)).mul_right _)
  intro n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hp := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (half_square_min n))) (sub_nonneg.mpr hy)
  nlinarith

theorem u_bounds (y : ℝ) (hy : 1 ≤ y) :
    Real.exp (-Real.pi*y/2) / T 0 1 ^ 2 ≤ u y ∧
    u y ≤ (T (1/2) 1 ^ 2 * Real.exp (Real.pi/2)) * Real.exp (-Real.pi*y/2) := by
  have hy' : 0 < y := by linarith
  have h0 := T_pos 0 y hy'
  have h01 := T_pos 0 1 (by norm_num)
  have h2 := T_pos (1/2) y hy'
  have h21 := T_pos (1/2) 1 (by norm_num)
  have ha := T_mono (a := 0) (x := 1) (y := y) (by norm_num) hy
  have hb := T_half_lower y hy'
  have hc := T_half_upper y hy
  have hq := T0_ge_one y hy'
  have he : Real.exp (-Real.pi*y/4)^2 = Real.exp (-Real.pi*y/2) := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  constructor
  · rw [← he]
    unfold u
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hA : (T 0 y)^2 ≤ (T 0 1)^2 := by nlinarith
    have hB : Real.exp (-Real.pi*y/4)^2 ≤ (T (1/2) y)^2 := by nlinarith [Real.exp_pos (-Real.pi*y/4)]
    exact mul_le_mul hB hA (sq_nonneg _) (sq_nonneg _)
  · unfold u
    have hA : T (1/2) y ^ 2 ≤ (T (1/2) 1 * Real.exp (-Real.pi*(y-1)/4))^2 := by
      nlinarith [mul_pos h21 (Real.exp_pos (-Real.pi*(y-1)/4))]
    have hB : T (1/2) y ^ 2 / T 0 y ^ 2 ≤ T (1/2) y ^ 2 :=
      div_le_self (sq_nonneg _) (by nlinarith)
    apply hB.trans (hA.trans_eq ?_)
    rw [mul_pow,pow_two (Real.exp _),← Real.exp_add, mul_assoc,← Real.exp_add]
    congr 2
    ring

theorem u_dyadic_order (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : u x ≤ u y) (n : ℕ) :
    u (2^n*x) ≤ u (2^n*y) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hh := u_double_order (2^n*x) (2^n*y) (by positivity) (by positivity) ih
    simpa only [pow_succ',mul_assoc] using hh

theorem u_strictAnti : StrictAntiOn u (Ioi 0) := by
  intro x hx y hy hxy
  by_contra! h
  let A := T 0 1 ^ 2
  let B := T (1/2) 1 ^ 2 * Real.exp (Real.pi/2)
  have hA : 0 < A := by unfold A; have hh := T_pos 0 1 (by norm_num); positivity
  have hB : 0 < B := by unfold B; have hh := T_pos (1/2) 1 (by norm_num); positivity
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  let c := Real.pi*(y-x)/2
  have hc : 0 < c := by unfold c; exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hxy)) (by norm_num)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (1/x) (A*B/c)) (show (1:ℝ)<2 by norm_num)
  have hn1 : 1/x < (2:ℝ)^n := (le_max_left _ _).trans_lt hn
  have hn2 : A*B/c < (2:ℝ)^n := (le_max_right _ _).trans_lt hn
  have hnx : 1 ≤ 2^n*x := (div_lt_iff₀ hx').1 hn1 |>.le
  have hny : 1 ≤ 2^n*y := hnx.trans (mul_le_mul_of_nonneg_left hxy.le (by positivity))
  have hed := u_dyadic_order x y hx' hy' h n
  have hlow := (u_bounds _ hnx).1
  have hupp := (u_bounds _ hny).2
  change Real.exp (-Real.pi*(2^n*x)/2)/A ≤ _ at hlow
  change _ ≤ B*Real.exp (-Real.pi*(2^n*y)/2) at hupp
  have hex := hlow.trans (hed.trans hupp)
  have hmult := (div_le_iff₀ hA).1 hex
  have hef : Real.exp ((2:ℝ)^n*c) * Real.exp (-Real.pi*(2^n*y)/2) =
      Real.exp (-Real.pi*(2^n*x)/2) := by
    rw [← Real.exp_add]; congr 1; unfold c; ring
  rw [← hef, mul_right_comm B _ A, mul_comm B A] at hmult
  have hle : Real.exp ((2:ℝ)^n*c) ≤ A*B :=
    (mul_le_mul_right (Real.exp_pos _)).1 hmult
  have hgt := (div_lt_iff₀ hc).1 hn2
  linarith [Real.add_one_le_exp ((2:ℝ)^n*c)]

theorem u_arbitrarily_small (r : ℝ) (hr : 0 < r) : ∃ y : ℝ, 0 < y ∧ u y < r := by
  let B := T (1/2) 1 ^ 2 * Real.exp (Real.pi/2)
  have hB : 0 < B := by unfold B; have hh := T_pos (1/2) 1 (by norm_num); positivity
  let y := max 1 (2*(B/r+1)/Real.pi)
  have hy : 1 ≤ y := le_max_left _ _
  have hy' : 0 < y := by linarith
  have hM : 2*(B/r+1)/Real.pi ≤ y := le_max_right _ _
  have hE : B/r < Real.exp (Real.pi*y/2) := by
    have htmp := (div_le_iff₀ Real.pi_pos).1 hM
    linarith [Real.add_one_le_exp (Real.pi*y/2)]
  refine ⟨y,hy',?_⟩
  have hh := (u_bounds y hy).2
  change u y ≤ B*Real.exp (-Real.pi*y/2) at hh
  apply hh.trans_lt
  rw [show -Real.pi*y/2= -(Real.pi*y/2) by ring,Real.exp_neg,← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  have hE' := (div_lt_iff₀ hr).1 hE
  simpa [mul_comm] using hE'

theorem u_surjective (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : ∃ y > 0, u y = r := by
  have hs : 0 < Real.sqrt (1-r^2) := Real.sqrt_pos.2 (by nlinarith [hr.1,hr.2])
  obtain ⟨y,hy,hsmall⟩ := u_arbitrarily_small (min r (Real.sqrt (1-r^2))) (lt_min hr.1 hs)
  have ha := hsmall.trans_le (min_le_left _ _)
  have hb := hsmall.trans_le (min_le_right _ _)
  have hu := u_pos y hy
  have hi := u_pos (y⁻¹) (inv_pos.2 hy)
  have hS := Real.sq_sqrt (show 0 ≤ 1-r^2 by nlinarith [hr.1,hr.2])
  have hI := u_inversion y hy
  have hr' : r < u (y⁻¹) := by nlinarith [hr.1,Real.sqrt_nonneg (1-r^2)]
  have hmem : r ∈ Icc (u y) (u (y⁻¹)) := ⟨ha.le,hr'.le⟩
  obtain ⟨z,hz,hz'⟩ := (isPreconnected_Ioi.intermediate_value
    (show y ∈ Ioi (0:ℝ) from hy) (show y⁻¹ ∈ Ioi (0:ℝ) from inv_pos.2 hy)
    u_continuousOn) hmem
  exact ⟨z,hz,hz'⟩

/-- Existence and uniqueness for the actual modular lambda, without invoking
an unproved elliptic inverse theorem. The identification with K is separate. -/
theorem lambda_existsUnique (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃! y : ℝ, 0 < y ∧ lambda (I*(y:ℂ)) = (r:ℂ)^2 := by
  obtain ⟨y,hy,he⟩ := u_surjective r hr
  refine ⟨y,⟨hy,?_⟩,?_⟩
  · rw [lambda_repr,he,ofReal_pow]
  · intro z hz
    have h1 := hz.2
    rw [lambda_repr,← ofReal_pow] at h1
    have he' : u z ^ 2 = r^2 := ofReal_injective h1
    have hz' : u z = r := by nlinarith [u_pos z hz.1,hr.1]
    exact u_strictAnti.injOn hz.1 hy (hz'.trans he.symm)


end
end M15V641.Chapter19.ThetaAxis

#print axioms M15V641.Chapter19.ThetaAxis.T
#print axioms M15V641.Chapter19.ThetaAxis.u
#print axioms M15V641.Chapter19.ThetaAxis.thetaTerm_real
#print axioms M15V641.Chapter19.ThetaAxis.T_summable
#print axioms M15V641.Chapter19.ThetaAxis.T_repr
#print axioms M15V641.Chapter19.ThetaAxis.T_pos
#print axioms M15V641.Chapter19.ThetaAxis.T0_ge_one
#print axioms M15V641.Chapter19.ThetaAxis.T_mono
#print axioms M15V641.Chapter19.ThetaAxis.u_pos
#print axioms M15V641.Chapter19.ThetaAxis.lambda_repr
#print axioms M15V641.Chapter19.ThetaAxis.imag_inversion
#print axioms M15V641.Chapter19.ThetaAxis.u_inversion
#print axioms M15V641.Chapter19.ThetaAxis.u_lt_one
#print axioms M15V641.Chapter19.ThetaAxis.T_continuousAt
#print axioms M15V641.Chapter19.ThetaAxis.u_continuousOn
#print axioms M15V641.Chapter19.ThetaAxis.theta_half_real
#print axioms M15V641.Chapter19.ThetaAxis.u_half
#print axioms M15V641.Chapter19.ThetaAxis.halfMap_strictMono
#print axioms M15V641.Chapter19.ThetaAxis.u_double_order
#print axioms M15V641.Chapter19.ThetaAxis.T_half_lower
#print axioms M15V641.Chapter19.ThetaAxis.half_square_min
#print axioms M15V641.Chapter19.ThetaAxis.T_half_upper
#print axioms M15V641.Chapter19.ThetaAxis.u_bounds
#print axioms M15V641.Chapter19.ThetaAxis.u_dyadic_order
#print axioms M15V641.Chapter19.ThetaAxis.u_strictAnti
#print axioms M15V641.Chapter19.ThetaAxis.u_arbitrarily_small
#print axioms M15V641.Chapter19.ThetaAxis.u_surjective
#print axioms M15V641.Chapter19.ThetaAxis.lambda_existsUnique
