import SpecialImaginaryPoint.EulerianSpinCompletion

/-! The literal Brillouin identity in eq:spin-q, including the finite
Zeeman partition, the removable zero and the susceptibility.
Reuse the already certified q, inverse and variance results. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.BrillouinIdentification
open M14.EulerianSpinLaw Filter
open scoped Topology BigOperators

def order (n : ℕ) : ℝ := (n:ℝ)+1
def halfArg (t : ℝ) := t/2
def fullArg (n : ℕ) (t : ℝ) := order n*t/2
def coth (t : ℝ) := Real.cosh t/Real.sinh t
def brillouinRaw (n : ℕ) (t : ℝ) :=
  (order n*coth (fullArg n t)-coth (halfArg t))/(n:ℝ)
def brillouin (n : ℕ) (t : ℝ) := if t=0 then 0 else brillouinRaw n t

theorem P_mul_geometric (n : ℕ) (r : ℝ) :
    (1-r)*P n r=1-r^(n+1) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    unfold P at *
    rw [Finset.sum_range_succ]
    rw [mul_add,ih,pow_succ]
    ring

theorem exp_power (t : ℝ) (n : ℕ) :
    Real.exp (-(n:ℝ)*t)=(Real.exp (-t))^n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem raw_geometric (n : ℕ) (t : ℝ) :
    (1-Real.exp (-t))*rawMoment n 0 t =
      Real.exp (spin n*t)*(1-Real.exp (-(order n)*t)) := by
  rw [raw_zero_factor]
  rw [← mul_assoc,mul_comm (1-Real.exp (-t)) (Real.exp (spin n*t)),mul_assoc,P_mul_geometric]
  congr 2
  rw [← exp_power]
  congr 2
  unfold order
  push_cast
  ring

theorem half_nonzero (t : ℝ) (ht : t≠0) : Real.sinh (halfArg t)≠0 :=
  Real.sinh_ne_zero.mpr (div_ne_zero ht two_ne_zero)

theorem full_nonzero (n : ℕ) (t : ℝ) (ht : t≠0) : Real.sinh (fullArg n t)≠0 :=
  Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero (by unfold order; positivity) ht) two_ne_zero)

theorem exponential_half (t : ℝ) :
    1-Real.exp (-t)=2*Real.exp (-halfArg t)*Real.sinh (halfArg t) := by
  unfold halfArg
  rw [Real.sinh_eq]
  have h1 : Real.exp (-(t/2))*Real.exp (t/2)=1 := by rw [← Real.exp_add]; ring_nf; simp
  have h2 : Real.exp (-(t/2))*Real.exp (-(t/2))=Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  rw [show 2*Real.exp (-(t/2))*((Real.exp (t/2)-Real.exp (-(t/2)))/2)=Real.exp (-(t/2))*Real.exp (t/2)-Real.exp (-(t/2))*Real.exp (-(t/2)) by ring,h1,h2]

theorem raw_hyperbolic (n : ℕ) (t : ℝ) (ht : t≠0) :
    rawMoment n 0 t=Real.sinh (fullArg n t)/Real.sinh (halfArg t) := by
  have h := raw_geometric n t
  rw [show -order n*t= -(order n*t) by ring,exponential_half t,exponential_half (order n*t)] at h
  have he : Real.exp (spin n*t)*Real.exp (-halfArg (order n*t))=
      Real.exp (-halfArg t) := by
    rw [← Real.exp_add]
    congr 1
    unfold spin order halfArg
    ring
  have harg : halfArg (order n*t)=fullArg n t := rfl
  have h' : 2*Real.exp (-halfArg t)*Real.sinh (halfArg t)*rawMoment n 0 t=
      2*Real.exp (-halfArg t)*Real.sinh (fullArg n t) := by
    calc
      _ = _ := h
      _ = _ := by rw [← he]; rw [harg]; ring
  apply (eq_div_iff (half_nonzero t ht)).2
  apply mul_left_cancel₀ (show (2:ℝ)*Real.exp (-halfArg t)≠0 by positivity)
  linear_combination h'

theorem partition_hyperbolic (n : ℕ) (t : ℝ) (ht : t≠0) :
    logPartition n t=Real.log (Real.sinh (fullArg n t)/(order n*Real.sinh (halfArg t))) := by
  rw [actual_partition,raw_hyperbolic n t ht]
  unfold order
  congr 1
  rw [div_div, mul_comm]

theorem raw_hyperbolic_positive (n : ℕ) (t : ℝ) (ht : t≠0) :
    0<Real.sinh (fullArg n t)/Real.sinh (halfArg t) := by
  rw [← raw_hyperbolic n t ht]
  exact raw_zero_pos n t

def quotient (n : ℕ) (t : ℝ) := Real.sinh (fullArg n t)/Real.sinh (halfArg t)

theorem quotient_hasDerivAt (n : ℕ) (t : ℝ) (ht : t≠0) :
    HasDerivAt (quotient n)
      ((order n/2*coth (fullArg n t)-1/2*coth (halfArg t))*quotient n t) t := by
  have hf : HasDerivAt (fullArg n) (order n/2) t := by
    unfold fullArg
    simpa using ((hasDerivAt_id t).const_mul (order n)).div_const 2
  have hh : HasDerivAt halfArg (1/2) t := (hasDerivAt_id t).div_const 2
  have hd := ((Real.hasDerivAt_sinh (fullArg n t)).comp t hf).div
    ((Real.hasDerivAt_sinh (halfArg t)).comp t hh) (half_nonzero t ht)
  convert hd using 1
  · rfl
  · unfold quotient coth
    simp only [Function.comp_apply]
    field_simp [half_nonzero t ht,full_nonzero n t ht] <;> ring

theorem raw_mean_hyperbolic (n : ℕ) (t : ℝ) (ht : t≠0) :
    mean n t=order n/2*coth (fullArg n t)-1/2*coth (halfArg t) := by
  have he : rawMoment n 0 =ᶠ[𝓝 t] quotient n := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show t∈({0}:Set ℝ)ᶜ from ht)] with v hv
    exact raw_hyperbolic n v hv
  have hd := ((quotient_hasDerivAt n t ht).congr_of_eventuallyEq he).deriv
  rw [(rawMoment_hasDerivAt n 0 t).deriv] at hd
  unfold mean
  rw [hd]
  have hq : quotient n t=rawMoment n 0 t := (raw_hyperbolic n t ht).symm
  rw [hq]
  exact mul_div_cancel_right₀ _ (raw_zero_pos n t).ne'

theorem q_raw (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) : q n t=brillouinRaw n t := by
  rw [q_eq_mean n hn,raw_mean_hyperbolic n t ht]
  unfold brillouinRaw spin
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hn'] <;> ring

theorem q_identification (n : ℕ) (hn : 0<n) (t : ℝ) : q n t=brillouin n t := by
  by_cases ht : t=0
  · subst t
    have he := q_odd n hn 0
    simp only [neg_zero] at he
    unfold brillouin
    rw [if_pos rfl]
    linarith
  · rw [brillouin,if_neg ht]
    exact q_raw n hn t ht

theorem brillouin_hasDerivAt (n : ℕ) (hn : 0<n) (t : ℝ) :
    HasDerivAt (brillouin n) (variance n t/spin n) t := by
  rw [← funext (q_identification n hn)]
  exact q_hasDerivAt n hn t

theorem brillouin_strictMono (n : ℕ) (hn : 0<n) : StrictMono (brillouin n) := by
  rw [← funext (q_identification n hn)]
  exact q_strictMono n hn

theorem brillouin_odd (n : ℕ) (hn : 0<n) (t : ℝ) :
    brillouin n (-t)= -brillouin n t := by
  rw [← q_identification n hn,← q_identification n hn,q_odd n hn]

theorem brillouin_range (n : ℕ) (hn : 0<n) :
    Set.range (brillouin n)=Set.Ioo (-1:ℝ) 1 := by
  rw [← funext (q_identification n hn),q_range n hn]

theorem brillouin_inverse (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y∈Set.Ioo (-1:ℝ) 1) :
    brillouin n (inverseSpin n y)=y := by
  rw [← q_identification n hn]
  exact inverse_right n hn y hy

theorem coth_hasDerivAt (t : ℝ) (ht : t≠0) :
    HasDerivAt coth (-1/Real.sinh t^2) t := by
  have hh := (Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) (Real.sinh_ne_zero.mpr ht)
  convert hh using 1
  · rfl
  · field_simp [Real.sinh_ne_zero.mpr ht]
    nlinarith [Real.cosh_sq_sub_sinh_sq t]

def susceptibility (n : ℕ) (t : ℝ) : ℝ :=
  (1/Real.sinh (halfArg t)^2-order n^2/Real.sinh (fullArg n t)^2)/(2*(n:ℝ))

theorem raw_hasDerivAt (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) :
    HasDerivAt (brillouinRaw n) (susceptibility n t) t := by
  have hf : HasDerivAt (fullArg n) (order n/2) t := by
    unfold fullArg
    simpa using ((hasDerivAt_id t).const_mul (order n)).div_const 2
  have hh : HasDerivAt halfArg (1/2) t := (hasDerivAt_id t).div_const 2
  have h1 := (coth_hasDerivAt (fullArg n t) (fun h=>full_nonzero n t ht (by simp [h]))).comp t hf
  have h2 := (coth_hasDerivAt (halfArg t) (fun h=>half_nonzero t ht (by simp [h]))).comp t hh
  convert ((h1.const_mul (order n)).sub h2).div_const (n:ℝ) using 1
  · rfl
  · unfold susceptibility
    ring

theorem susceptibility_exact (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) :
    susceptibility n t=variance n t/spin n := by
  have he : brillouin n =ᶠ[𝓝 t] brillouinRaw n := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show t∈({0}:Set ℝ)ᶜ from ht)] with v hv
    exact if_neg hv
  exact ((raw_hasDerivAt n hn t ht).congr_of_eventuallyEq he).unique (brillouin_hasDerivAt n hn t)

theorem susceptibility_positive (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) :
    0<susceptibility n t := by
  rw [susceptibility_exact n hn t ht]
  exact div_pos (variance_positive n hn t) (spin_pos n hn)

end Manuscript14.BrillouinIdentification

#print axioms Manuscript14.BrillouinIdentification.order
#print axioms Manuscript14.BrillouinIdentification.halfArg
#print axioms Manuscript14.BrillouinIdentification.fullArg
#print axioms Manuscript14.BrillouinIdentification.coth
#print axioms Manuscript14.BrillouinIdentification.brillouinRaw
#print axioms Manuscript14.BrillouinIdentification.brillouin
#print axioms Manuscript14.BrillouinIdentification.P_mul_geometric
#print axioms Manuscript14.BrillouinIdentification.exp_power
#print axioms Manuscript14.BrillouinIdentification.raw_geometric
#print axioms Manuscript14.BrillouinIdentification.half_nonzero
#print axioms Manuscript14.BrillouinIdentification.full_nonzero
#print axioms Manuscript14.BrillouinIdentification.exponential_half
#print axioms Manuscript14.BrillouinIdentification.raw_hyperbolic
#print axioms Manuscript14.BrillouinIdentification.partition_hyperbolic
#print axioms Manuscript14.BrillouinIdentification.raw_hyperbolic_positive
#print axioms Manuscript14.BrillouinIdentification.quotient
#print axioms Manuscript14.BrillouinIdentification.quotient_hasDerivAt
#print axioms Manuscript14.BrillouinIdentification.raw_mean_hyperbolic
#print axioms Manuscript14.BrillouinIdentification.q_raw
#print axioms Manuscript14.BrillouinIdentification.q_identification
#print axioms Manuscript14.BrillouinIdentification.brillouin_hasDerivAt
#print axioms Manuscript14.BrillouinIdentification.brillouin_strictMono
#print axioms Manuscript14.BrillouinIdentification.brillouin_odd
#print axioms Manuscript14.BrillouinIdentification.brillouin_range
#print axioms Manuscript14.BrillouinIdentification.brillouin_inverse
#print axioms Manuscript14.BrillouinIdentification.coth_hasDerivAt
#print axioms Manuscript14.BrillouinIdentification.susceptibility
#print axioms Manuscript14.BrillouinIdentification.raw_hasDerivAt
#print axioms Manuscript14.BrillouinIdentification.susceptibility_exact
#print axioms Manuscript14.BrillouinIdentification.susceptibility_positive
