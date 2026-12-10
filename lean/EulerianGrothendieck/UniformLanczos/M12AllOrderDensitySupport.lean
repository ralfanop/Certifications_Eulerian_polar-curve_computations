import UniformLanczos.Lemma513ActualGM
import Bridge.Saddle.Laplace

noncomputable section
open Set MeasureTheory
open EulerianBridge.Saddle UniformLanczos.Lemma56
namespace UniformLanczos.M12AllOrderDensitySupport

/-- Literal positivity on the open support for every positive
order. At order one the density is the actual half-open indicator. -/
theorem density_interior_pos (M : ℕ) (hM : 0<M) {x : ℝ}
    (hx : x∈Ioo (-(1/2:ℝ)) (1/2)) : 0<gM M x := by
  by_cases h : M=1
  · subst M
    unfold gM
    norm_num
    rw [w_one_eq,if_pos ⟨by linarith [hx.1],hx.2.le⟩]
    norm_num
  · unfold gM
    exact mul_pos (by exact_mod_cast hM)
      (w_scaled_pos (by omega : 2≤M) hx)

theorem density_outside (M : ℕ) (hM : 0<M) {x : ℝ}
    (hx : (1/2:ℝ) < |x|) : gM M x=0 := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  unfold gM
  rw [w_support M hM _ (by
    rw [abs_mul,abs_of_pos hm]
    nlinarith [mul_lt_mul_of_pos_left hx hm]),mul_zero]

theorem density_bounded (M : ℕ) (x : ℝ) :
    0≤gM M x ∧ gM M x≤(M:ℝ) := by
  unfold gM
  exact ⟨mul_nonneg (Nat.cast_nonneg M) (w_nonneg M _),
    by simpa using mul_le_mul_of_nonneg_left (w_le_one M ((M:ℝ)*x)) (Nat.cast_nonneg M)⟩

end UniformLanczos.M12AllOrderDensitySupport
#print axioms UniformLanczos.M12AllOrderDensitySupport.density_interior_pos
#print axioms UniformLanczos.M12AllOrderDensitySupport.density_outside
#print axioms UniformLanczos.M12AllOrderDensitySupport.density_bounded
