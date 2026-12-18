import Mathlib
noncomputable section
namespace Manuscript17.Dec17NeckEnergy
open Real Set MeasureTheory intervalIntegral
/-! M17 thm:m17-pi-modular: exact neck test function and its
energy integral. Smooth approximation, concentration of a smooth
density on caps, and the min-max principle are inputs, not reproved. -/
def primitive (q : ℝ) := (Real.log (1+q)-Real.log (1-q))/2
def neck (T q : ℝ) := primitive q/T
def energyDensity (T q : ℝ) := (1-q^2)*(1/(T*(1-q^2)))^2
def cap (T : ℝ) := Real.tanh T
theorem cap_pos (T : ℝ) (h : 0<T) : 0<cap T := by
  unfold cap
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos _)
theorem cap_lt_one (T : ℝ) : cap T<1 := by unfold cap; exact Real.tanh_lt_one T
theorem cap_neg_one (T : ℝ) : -1<cap T := by unfold cap; exact Real.neg_one_lt_tanh T
theorem primitive_odd (q : ℝ) : primitive (-q)= -primitive q := by
  unfold primitive
  rw [show 1+ -q=1-q by ring,show 1- -q=1+q by ring]
  ring
theorem primitive_zero : primitive 0=0 := by simp [primitive]
theorem denominator_pos (q : ℝ) (h : -1<q) (h' : q<1) : 0<1-q^2 := by
  nlinarith [mul_pos (sub_pos.mpr h') (show 0<1+q by linarith)]
theorem primitive_derivative (q : ℝ) (h : -1<q) (h' : q<1) :
    HasDerivAt primitive (1/(1-q^2)) q := by
  have h1 : 0<1+q := by linarith
  have h2 : 0<1-q := by linarith
  have hd1 := ((hasDerivAt_const q (1:ℝ)).add (hasDerivAt_id q)).log h1.ne'
  have hd2 := ((hasDerivAt_const q (1:ℝ)).sub (hasDerivAt_id q)).log h2.ne'
  unfold primitive
  convert (hd1.sub hd2).div_const 2 using 1
  · rfl
  · simp [id_eq]
    field_simp [h1.ne',h2.ne',(denominator_pos q h h').ne'] <;> ring
theorem neck_odd (T q : ℝ) : neck T (-q)= -neck T q := by unfold neck; rw [primitive_odd]; ring
theorem neck_derivative (T q : ℝ) (h : -1<q) (h' : q<1) :
    HasDerivAt (neck T) (1/(T*(1-q^2))) q := by
  unfold neck
  convert (primitive_derivative q h h').div_const T using 1
  <;> ring
theorem neck_derivative_pos (T q : ℝ) (hT : 0<T) (h : -1<q) (h' : q<1) :
    0<deriv (neck T) q := by
  rw [(neck_derivative T q h h').deriv]
  exact div_pos (by norm_num) (mul_pos hT (denominator_pos q h h'))
theorem neck_energy_identity (T q : ℝ) (hT : T≠0) (h : -1<q) (h' : q<1) :
    energyDensity T q=1/T^2*(1/(1-q^2)) := by
  unfold energyDensity
  field_simp [hT,(denominator_pos q h h').ne'] <;> ring
theorem neck_energy_actual (T q : ℝ) (hT : T≠0) (h : -1<q) (h' : q<1) :
    (1-q^2)*(deriv (neck T) q)^2=1/T^2*(1/(1-q^2)) := by
  rw [(neck_derivative T q h h').deriv]
  exact neck_energy_identity T q hT h h'
theorem primitive_of_tanh (T : ℝ) : primitive (cap T)=T := by
  have hp : 0<Real.exp (2*T) := Real.exp_pos _
  have hden : Real.exp (2*T)+1≠0 := by positivity
  have he : cap T=(Real.exp (2*T)-1)/(Real.exp (2*T)+1) := by
    unfold cap
    first
    | exact?
    | rw [Real.tanh_eq]
      rw [Real.exp_neg, show 2*T=T+T by ring, Real.exp_add]
      field_simp [(Real.exp_pos T).ne'] <;> ring
    | rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, show 2*T=T+T by ring, Real.exp_add]
      field_simp [(Real.exp_pos T).ne'] <;> ring
  have h1 : 1+cap T=2*Real.exp (2*T)/(Real.exp (2*T)+1) := by rw [he]; field_simp [hden]; ring
  have h2 : 1-cap T=2/(Real.exp (2*T)+1) := by rw [he]; field_simp [hden]; ring
  unfold primitive
  rw [h1,h2,Real.log_div (by positivity) hden,Real.log_div (by norm_num) hden,Real.log_mul (by norm_num) hp.ne',Real.log_exp]
  ring
theorem neck_cap_value (T : ℝ) (hT : T≠0) : neck T (cap T)=1 := by unfold neck; rw [primitive_of_tanh,div_self hT]
theorem neck_negative_cap_value (T : ℝ) (hT : T≠0) : neck T (-cap T)= -1 := by rw [neck_odd,neck_cap_value T hT]
theorem reciprocal_integrable (T : ℝ) (hT : 0<T) :
    IntervalIntegrable (fun q : ℝ => 1/(1-q^2)) volume (-cap T) (cap T) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith [cap_pos T hT] : -cap T≤cap T)]
  intro q hq
  have h1 : -1<q := by linarith [hq.1,cap_lt_one T]
  have h2 : q<1 := hq.2.trans_lt (cap_lt_one T)
  have hn := (denominator_pos q h1 h2).ne'
  exact (by fun_prop (disch := assumption) : ContinuousAt (fun q : ℝ => 1/(1-q^2)) q).continuousWithinAt
theorem neck_reciprocal_integral (T : ℝ) (hT : 0<T) :
    (∫ q in (-cap T)..cap T,1/(1-q^2))=2*T := by
  have hp := cap_pos T hT
  have hle : -cap T≤cap T := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive)
    (fun q hq => primitive_derivative q (by rw [uIcc_of_le hle] at hq; linarith [hq.1,cap_lt_one T])
      (by rw [uIcc_of_le hle] at hq; exact hq.2.trans_lt (cap_lt_one T))) (reciprocal_integrable T hT)]
  rw [primitive_odd,primitive_of_tanh]
  ring
theorem exact_neck_energy (T : ℝ) (hT : 0<T) :
    2*Real.pi/T^2*(∫ q in (-cap T)..cap T,1/(1-q^2))=4*Real.pi/T := by
  rw [neck_reciprocal_integral T hT]
  field_simp [hT.ne'] <;> ring
theorem neck_energy_small (T : ℝ) (hT : 4<T) : 4*Real.pi/T<Real.pi := by
  apply (div_lt_iff₀ (by linarith : 0<T)).2
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hT)]
theorem neck_rayleigh (T mass : ℝ) (hT : 4<T) (hm : Real.pi/2< mass) :
    (4*Real.pi/T)/mass<2 := by
  have hp : 0< mass := by linarith [Real.pi_pos]
  apply (div_lt_iff₀ hp).2
  linarith [neck_energy_small T hT]
theorem smoothed_rayleigh_margin (T mass δ : ℝ) (hT : 0<T) (hm : 0< mass)
    (hδ : δ<2 * mass-4*Real.pi/T) : (4*Real.pi/T+δ)/mass<2 := by
  exact (div_lt_iff₀ hm).2 (by linarith)
theorem cap_density_norm_lower (mass δ : ℝ) (h : 0≤δ) (hm : 0≤ mass) (h' : δ≤1) :
    (1-δ)^2 * mass≤ mass := by
  have hh : (1-δ)^2≤1 := by nlinarith [mul_nonneg h (sub_nonneg.mpr h')]
  nlinarith [mul_le_mul_of_nonneg_right hh hm]
theorem modular_crossing (f : ℝ→ℝ) (hc : ContinuousOn f (Icc 0 1))
    (h0 : f 0=8*Real.pi) (h1 : f 1<2*Real.pi) :
    ∃ t ∈ Ioo 0 1, f t=2*Real.pi := by
  have h : (2*Real.pi) ∈ Icc (f 1) (f 0) := ⟨h1.le,by rw [h0]; linarith [Real.pi_pos]⟩
  have hh := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hc.neg
    (show -(2*Real.pi) ∈ Icc (-f 0) (-f 1) from ⟨by linarith [h.2],by linarith [h.1]⟩)
  obtain ⟨t,ht,he⟩ := hh
  have he' : f t=2*Real.pi := by change -f t= -(2*Real.pi) at he; linarith
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he'⟩
  · intro e; rw [← e,h0] at he'; linarith [Real.pi_pos]
  · intro e; rw [e] at he'; linarith
theorem modular_crossing_nonround (f : ℝ→ℝ) (t : ℝ) (h : f t=2*Real.pi) :
    f t≠8*Real.pi := by rw [h]; linarith [Real.pi_pos]
theorem lower_branch_calibration (area eig : ℝ) (h : area*eig=2*Real.pi) :
    Real.sqrt (area*eig/Real.pi)=Real.sqrt 2 := by rw [h]; congr 1; field_simp [Real.pi_ne_zero]
#print axioms cap_pos
#print axioms cap_lt_one
#print axioms cap_neg_one
#print axioms primitive_odd
#print axioms primitive_zero
#print axioms denominator_pos
#print axioms primitive_derivative
#print axioms neck_odd
#print axioms neck_derivative
#print axioms neck_derivative_pos
#print axioms neck_energy_identity
#print axioms neck_energy_actual
#print axioms primitive_of_tanh
#print axioms neck_cap_value
#print axioms neck_negative_cap_value
#print axioms reciprocal_integrable
#print axioms neck_reciprocal_integral
#print axioms exact_neck_energy
#print axioms neck_energy_small
#print axioms neck_rayleigh
#print axioms smoothed_rayleigh_margin
#print axioms cap_density_norm_lower
#print axioms modular_crossing
#print axioms modular_crossing_nonround
#print axioms lower_branch_calibration
end Manuscript17.Dec17NeckEnergy
