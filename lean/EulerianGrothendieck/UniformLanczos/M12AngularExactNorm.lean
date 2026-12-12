import UniformLanczos.M12AngularScalarFactor
import UniformLanczos.M12ModulusSpectrumEndpoint

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set IsometricContinuousFunctionalCalculus
open scoped ContinuousFunctionalCalculus
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.M12AngularCFCQuotient
open UniformLanczos.M12AngularScalarFactor UniformLanczos.M12ModulusSpectrumEndpoint
namespace UniformLanczos.M12AngularExactNorm

theorem angular_scalar_tanh (t x : ℝ) : angularScalar t x=Real.tanh (t*x) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,show -(t*x)=(-t)*x by ring]
  unfold angularScalar
  have hd := (add_pos (Real.exp_pos (t*x)) (Real.exp_pos ((-t)*x))).ne'
  field_simp [hd] <;> ring

theorem tanh_nonnegative_on_positive (x : ℝ) (hx : 0≤x) : 0≤Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)) (Real.cosh_pos x).le

theorem angular_abs (t x : ℝ) (hx : 0≤x) :
    |angularScalar t x|=Real.tanh (|t| * x) := by
  rw [angular_scalar_tanh]
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht,abs_of_nonneg (tanh_nonnegative_on_positive _ (mul_nonneg ht hx))]
  · rw [abs_of_neg (lt_of_not_ge ht),neg_mul]
    have h : 0≤Real.tanh (-(t*x)) :=
      tanh_nonnegative_on_positive _ (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hx))
    have he : Real.tanh (t*x) = -Real.tanh (-(t*x)) := by rw [Real.tanh_neg,neg_neg]
    rw [he,abs_neg,abs_of_nonneg h]

/-- Compare the exact exponential quotients directly at two points. -/
theorem angular_scalar_monotone (a b : ℝ) (hab : a≤b) :
    Real.tanh a≤Real.tanh b := by
  rw [show Real.tanh a = angularScalar 1 a by rw [angular_scalar_tanh,one_mul],
    show Real.tanh b = angularScalar 1 b by rw [angular_scalar_tanh,one_mul]]
  unfold angularScalar
  simp only [one_mul,neg_one_mul]
  apply (div_le_div_iff₀ (add_pos (Real.exp_pos a) (Real.exp_pos (-a)))
    (add_pos (Real.exp_pos b) (Real.exp_pos (-b)))).2
  have h1 := Real.exp_le_exp.mpr hab
  have h2 := Real.exp_le_exp.mpr (neg_le_neg hab)
  have h := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  nlinarith only [h]

theorem angular_cfc_norm_exact (u : Bonds) (t : ℝ) (hJ : ‖J u‖=1/2) :
    ‖cfc (angularScalar t) (polarModulus u)‖=Real.tanh (|t|/2) := by
  obtain ⟨hb,he⟩ := actual_modulus_half_endpoint u hJ
  have hD := (contract_polar_modulus u).1
  have hc : ContinuousOn (angularScalar t) (spectrum ℝ (polarModulus u)) :=
    (angular_scalar_continuous t).continuousOn
  have hnon : 0≤Real.tanh (|t|/2) := tanh_nonnegative_on_positive _ (by positivity)
  apply le_antisymm
  · apply (norm_cfc_le_iff (angularScalar t) (polarModulus u) hnon hc hD).2
    intro x hx
    have h := hb hx
    rw [Real.norm_eq_abs,angular_abs t x h.1]
    apply angular_scalar_monotone
    have hh := mul_le_mul_of_nonneg_left h.2 (abs_nonneg t)
    linarith
  · have h := norm_apply_le_norm_cfc (angularScalar t) (polarModulus u) he hc hD
    rw [Real.norm_eq_abs,angular_abs t (1/2) (by norm_num)] at h
    simpa only [div_eq_mul_inv,one_div,one_mul] using h

theorem angular_actual_norm_exact (u : Bonds) (V : Op) (t : ℝ)
    (hV : PolarBlock u (polarModulus u) V) (hJ : ‖J u‖=1/2) :
    ‖V*cfc (angularScalar t) (polarModulus u)‖=Real.tanh (|t|/2) := by
  rw [angular_actual_norm_transport u V t hV,angular_cfc_norm_exact u t hJ]

end UniformLanczos.M12AngularExactNorm
#print axioms UniformLanczos.M12AngularExactNorm.angular_scalar_tanh
#print axioms UniformLanczos.M12AngularExactNorm.tanh_nonnegative_on_positive
#print axioms UniformLanczos.M12AngularExactNorm.angular_abs
#print axioms UniformLanczos.M12AngularExactNorm.angular_scalar_monotone
#print axioms UniformLanczos.M12AngularExactNorm.angular_cfc_norm_exact
#print axioms UniformLanczos.M12AngularExactNorm.angular_actual_norm_exact
