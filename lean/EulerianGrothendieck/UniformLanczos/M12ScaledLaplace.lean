import UniformLanczos.KreinExactContract
import Bridge.Saddle.Laplace

set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Complex Set
open EulerianBridge.Saddle
namespace UniformLanczos.M12ScaledLaplace

/-- Exact normalization of the already proved convolution transform.
This uses the actual density at all positive orders, including 1,2,3. -/
theorem scaled_laplace (M : ℕ) (hM : 0<M) (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z*(x:ℂ))*(gM M x:ℂ)) =
      A (z/(M:ℂ))^M := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hmc : (M:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hM)
  let f : ℝ → ℂ := fun y => Complex.exp ((z/(M:ℂ))*(y:ℂ))*(w M y:ℂ)
  have he (x : ℝ) : Complex.exp (z*(x:ℂ))*(gM M x:ℂ) =
      (M:ℂ)*f ((M:ℝ)*x) := by
    unfold gM
    dsimp [f]
    push_cast
    have hz : z/(M:ℂ)*((M:ℂ)*(x:ℂ))=z*(x:ℂ) := by
      field_simp [hmc]
    rw [hz]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left f (M:ℝ),
    abs_of_pos (inv_pos.mpr hm),Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
    ← mul_assoc,mul_inv_cancel₀ hmc,one_mul]
  exact laplace_w M hM _

end UniformLanczos.M12ScaledLaplace
#print axioms UniformLanczos.M12ScaledLaplace.scaled_laplace
