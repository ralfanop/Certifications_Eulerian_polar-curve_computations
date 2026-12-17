import Mathlib
/-! M15 20261215 DEDEKIND_COMPLETE, thm:grav-elastic-uniform,
cor:grav-elastic-multimode and thm:grav-elastic-limit. Exact oscillator
and tolerance consequences of the stated forcing-integral/Gronwall bound.
Volterra existence, convergence of the curvature measures, and passage
to the limit in the forced equation are independent analytic obligations. -/
noncomputable section
namespace Manuscript15.ElasticImpulse

def frequency (k μ : ℝ) := Real.sqrt (k/μ)
def impulse (a w D : ℝ) := 2*w*D/a
def amplitude (a w D Ω : ℝ) := impulse a w D/Ω
def displacement (a w D Ω τ : ℝ) := amplitude a w D Ω * Real.sin (Ω*τ)
def velocity (a w D Ω τ : ℝ) := impulse a w D * Real.cos (Ω*τ)
def energy (μ Ω x v : ℝ) := μ*(v^2+Ω^2*x^2)/2
def bound (a w Ω : ℝ) := Real.exp (2*w/(a*Ω))-1

theorem frequency_positive (k μ : ℝ) (hk : 0<k) (hμ : 0<μ) :
    0<frequency k μ := Real.sqrt_pos.2 (div_pos hk hμ)

theorem frequency_restoring (k μ : ℝ) (hk : 0≤k) (hμ : 0<μ) :
    μ*frequency k μ ^ 2=k := by
  unfold frequency
  rw [Real.sq_sqrt (div_nonneg hk hμ.le)]
  field_simp [ne_of_gt hμ]

theorem impulse_positive (a w D : ℝ) (ha : 0<a) (hw : 0<w) (hD : 0<D) :
    0 < impulse a w D := by unfold impulse; positivity

theorem amplitude_positive (a w D Ω : ℝ) (ha : 0<a) (hw : 0<w)
    (hD : 0<D) (hΩ : 0<Ω) : 0<amplitude a w D Ω :=
  div_pos (impulse_positive a w D ha hw hD) hΩ

theorem amplitude_relative (a w D Ω : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) (hΩ : Ω ≠ 0) :
    amplitude a w D Ω/D=2*w/(a*Ω) := by
  unfold amplitude impulse
  field_simp [ha,hD,hΩ] <;> ring

theorem amplitude_times_frequency (a w D Ω : ℝ) (hΩ : Ω ≠ 0) :
    Ω*amplitude a w D Ω=impulse a w D := by
  unfold amplitude
  field_simp [hΩ]

theorem displacement_at_throat (a w D Ω : ℝ) : displacement a w D Ω 0=0 := by
  simp [displacement]

theorem velocity_jump (a w D Ω : ℝ) : velocity a w D Ω 0=impulse a w D := by
  simp [velocity]

theorem impulse_jump_with_feedback (a w D Ω : ℝ) :
    velocity a w D Ω 0=2*w*(D+displacement a w D Ω 0)/a := by
  simp [velocity,displacement,impulse]

theorem displacement_derivative (a w D Ω τ : ℝ) (hΩ : Ω ≠ 0) :
    HasDerivAt (displacement a w D Ω) (velocity a w D Ω τ) τ := by
  have h := (Real.hasDerivAt_sin (Ω*τ)).comp τ ((hasDerivAt_id τ).const_mul Ω)
  have hh := h.const_mul (amplitude a w D Ω)
  convert hh using 1
  · rfl
  · unfold velocity
    rw [← amplitude_times_frequency a w D Ω hΩ]
    ring

theorem velocity_derivative (a w D Ω τ : ℝ) (hΩ : Ω ≠ 0) :
    HasDerivAt (velocity a w D Ω) (-(Ω^2*displacement a w D Ω τ)) τ := by
  have h := (Real.hasDerivAt_cos (Ω*τ)).comp τ ((hasDerivAt_id τ).const_mul Ω)
  have hh := h.const_mul (impulse a w D)
  convert hh using 1
  · rfl
  · unfold displacement
    rw [← amplitude_times_frequency a w D Ω hΩ]
    ring

theorem free_mode_equation (a w D Ω τ : ℝ) (hΩ : Ω ≠ 0) :
    deriv (deriv (displacement a w D Ω)) τ + Ω^2*displacement a w D Ω τ=0 := by
  have h : deriv (displacement a w D Ω)=velocity a w D Ω :=
    funext fun t => (displacement_derivative a w D Ω t hΩ).deriv
  rw [h,(velocity_derivative a w D Ω τ hΩ).deriv]
  ring

theorem displacement_bound (a w D Ω τ : ℝ) (ha : 0<a) (hw : 0<w)
    (hD : 0<D) (hΩ : 0<Ω) :
    |displacement a w D Ω τ|≤amplitude a w D Ω := by
  unfold displacement
  have hp := amplitude_positive a w D Ω ha hw hD hΩ
  rw [abs_mul,abs_of_pos hp]
  have hs : |Real.sin (Ω*τ)|≤1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  simpa using mul_le_mul_of_nonneg_left hs hp.le

theorem displacement_attains_bound (a w D Ω : ℝ) (hΩ : Ω ≠ 0) :
    displacement a w D Ω (Real.pi/(2*Ω))=amplitude a w D Ω := by
  unfold displacement
  rw [show Ω*(Real.pi/(2*Ω))=Real.pi/2 by field_simp [hΩ] <;> ring,Real.sin_pi_div_two,mul_one]

theorem velocity_bound (a w D Ω τ : ℝ) (ha : 0<a) (hw : 0<w) (hD : 0<D) :
    |velocity a w D Ω τ| ≤ impulse a w D := by
  unfold velocity
  have hp := impulse_positive a w D ha hw hD
  rw [abs_mul,abs_of_pos hp]
  have hc : |Real.cos (Ω*τ)|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  simpa using mul_le_mul_of_nonneg_left hc hp.le

theorem energy_rotation (μ Ω a w D τ : ℝ) (hΩ : Ω ≠ 0) :
    energy μ Ω (displacement a w D Ω τ) (velocity a w D Ω τ)=
    μ*impulse a w D ^ 2/2 := by
  unfold energy displacement velocity
  have h := Real.sin_sq_add_cos_sq (Ω*τ)
  have he := amplitude_times_frequency a w D Ω hΩ
  calc
    _ = μ*((impulse a w D)^2*(Real.cos (Ω*τ)^2+Real.sin (Ω*τ)^2))/2 := by
      rw [← he]
      ring
    _ = _ := by rw [add_comm (Real.cos (Ω*τ)^2), h]; ring

theorem residual_energy (μ Ω a w D τ : ℝ) (hΩ : Ω ≠ 0) (ha : a ≠ 0) :
    energy μ Ω (displacement a w D Ω τ) (velocity a w D Ω τ)=2*μ*w^2*D^2/a^2 := by
  rw [energy_rotation μ Ω a w D τ hΩ]
  unfold impulse
  field_simp [ha] <;> ring

theorem modal_energy_controls_displacement (μ Ω x v E : ℝ) (hμ : 0<μ) (hΩ : 0<Ω)
    (hE : energy μ Ω x v≤E) :
    x^2≤2*E/(μ*Ω^2) := by
  unfold energy at hE
  apply (le_div_iff₀ (by positivity : 0<μ*Ω^2)).2
  nlinarith [mul_nonneg hμ.le (sq_nonneg v)]

theorem modal_energy_controls_velocity (μ Ω x v E : ℝ) (hμ : 0<μ)
    (hE : energy μ Ω x v≤E) :
    v^2≤2*E/μ := by
  unfold energy at hE
  apply (le_div_iff₀ hμ).2
  nlinarith [mul_nonneg hμ.le (mul_nonneg (sq_nonneg Ω) (sq_nonneg x))]

theorem exponential_bound_nonnegative (a w Ω : ℝ) (ha : 0<a) (hw : 0≤w) (hΩ : 0<Ω) :
    0≤bound a w Ω := by
  unfold bound
  have hh : 0≤2*w/(a*Ω) := by positivity
  have he := Real.exp_le_exp.mpr hh
  rw [Real.exp_zero] at he
  linarith

theorem exponential_bound_zero (a Ω : ℝ) : bound a 0 Ω=0 := by simp [bound]

theorem log_tolerance_iff (a w Ω ε : ℝ) (ha : 0<a) (hΩ : 0<Ω) (hε : 0≤ε) :
    bound a w Ω≤ε ↔ w≤a*Ω/2*Real.log (1+ε) := by
  unfold bound
  have hp : 0<1+ε := by linarith
  have hden : 0<a*Ω := mul_pos ha hΩ
  constructor
  · intro h
    have he : Real.exp (2*w/(a*Ω))≤1+ε := by linarith
    rw [← Real.exp_log hp] at he
    have hh := Real.exp_le_exp.mp he
    have h' := (div_le_iff₀ hden).1 hh
    linarith
  · intro h
    have hh : 2*w/(a*Ω)≤Real.log (1+ε) := (div_le_iff₀ hden).2 (by linarith)
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log hp] at he
    linarith

theorem impulse_tolerance_iff (a w Ω ε : ℝ) (ha : 0<a) (hΩ : 0<Ω) :
    2*w/(a*Ω)≤ε ↔ w≤a*Ω*ε/2 := by
  rw [div_le_iff₀ (mul_pos ha hΩ)]
  constructor <;> intro h <;> nlinarith

theorem log_speed_suffices_for_impulse (a w Ω ε : ℝ) (ha : 0<a) (hΩ : 0<Ω)
    (hε : 0≤ε) (h : w≤a*Ω/2*Real.log (1+ε)) :
    w≤a*Ω*ε/2 := by
  have hl := Real.log_le_sub_one_of_pos (show 0<1+ε by linarith)
  have hm := mul_le_mul_of_nonneg_left (show Real.log (1+ε)≤ε by linarith) (show 0≤a*Ω/2 by positivity)
  nlinarith

theorem impulse_below_uniform_bound (a w Ω : ℝ) :
    2*w/(a*Ω)≤bound a w Ω := by
  unfold bound
  linarith [Real.add_one_le_exp (2*w/(a*Ω))]

theorem bound_from_integrated_force (a w Ω D W F : ℝ) (ha : 0<a) (hΩ : 0<Ω)
    (hD : 0<D) (hF : F≤2*w/a)
    (hW : W≤Ω*D*(Real.exp (F/Ω)-1)) :
    W/(Ω*D)≤bound a w Ω := by
  have hf : F/Ω≤2*w/(a*Ω) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hF hΩ.le
  have he := Real.exp_le_exp.mpr hf
  apply (div_le_iff₀ (mul_pos hΩ hD)).2
  unfold bound
  exact le_trans hW (by nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hΩ.le hD.le)])

theorem rotation_norm (x v θ : ℝ) :
    (x*Real.cos θ+v*Real.sin θ)^2+(-x*Real.sin θ+v*Real.cos θ)^2=x^2+v^2 := by
  linear_combination (x^2+v^2)*Real.sin_sq_add_cos_sq θ

theorem kick_energy_increment (μ Ω x v f D : ℝ) :
    energy μ Ω x (v+f*(D+x))-energy μ Ω x v =
    μ*v*f*(D+x)+μ*f^2*(D+x)^2/2 := by
  unfold energy
  ring

theorem zero_displacement_kick (μ Ω f D : ℝ) :
    energy μ Ω 0 (f*D)=μ*f^2*D^2/2 := by
  unfold energy
  ring

theorem scale_invariance_relative_amplitude (a w D Ω k : ℝ) (ha : a ≠ 0)
    (hD : D ≠ 0) (hΩ : Ω ≠ 0) (hk : k ≠ 0) :
    amplitude (k*a) w D (Ω/k)/D=amplitude a w D Ω/D := by
  unfold amplitude impulse
  field_simp [ha,hD,hΩ,hk] <;> ring

end Manuscript15.ElasticImpulse

#print axioms Manuscript15.ElasticImpulse.frequency_positive
#print axioms Manuscript15.ElasticImpulse.frequency_restoring
#print axioms Manuscript15.ElasticImpulse.impulse_positive
#print axioms Manuscript15.ElasticImpulse.amplitude_positive
#print axioms Manuscript15.ElasticImpulse.amplitude_relative
#print axioms Manuscript15.ElasticImpulse.amplitude_times_frequency
#print axioms Manuscript15.ElasticImpulse.displacement_at_throat
#print axioms Manuscript15.ElasticImpulse.velocity_jump
#print axioms Manuscript15.ElasticImpulse.impulse_jump_with_feedback
#print axioms Manuscript15.ElasticImpulse.displacement_derivative
#print axioms Manuscript15.ElasticImpulse.velocity_derivative
#print axioms Manuscript15.ElasticImpulse.free_mode_equation
#print axioms Manuscript15.ElasticImpulse.displacement_bound
#print axioms Manuscript15.ElasticImpulse.displacement_attains_bound
#print axioms Manuscript15.ElasticImpulse.velocity_bound
#print axioms Manuscript15.ElasticImpulse.energy_rotation
#print axioms Manuscript15.ElasticImpulse.residual_energy
#print axioms Manuscript15.ElasticImpulse.modal_energy_controls_displacement
#print axioms Manuscript15.ElasticImpulse.modal_energy_controls_velocity
#print axioms Manuscript15.ElasticImpulse.exponential_bound_nonnegative
#print axioms Manuscript15.ElasticImpulse.exponential_bound_zero
#print axioms Manuscript15.ElasticImpulse.log_tolerance_iff
#print axioms Manuscript15.ElasticImpulse.impulse_tolerance_iff
#print axioms Manuscript15.ElasticImpulse.log_speed_suffices_for_impulse
#print axioms Manuscript15.ElasticImpulse.impulse_below_uniform_bound
#print axioms Manuscript15.ElasticImpulse.bound_from_integrated_force
#print axioms Manuscript15.ElasticImpulse.rotation_norm
#print axioms Manuscript15.ElasticImpulse.kick_energy_increment
#print axioms Manuscript15.ElasticImpulse.zero_displacement_kick
#print axioms Manuscript15.ElasticImpulse.scale_invariance_relative_amplitude
