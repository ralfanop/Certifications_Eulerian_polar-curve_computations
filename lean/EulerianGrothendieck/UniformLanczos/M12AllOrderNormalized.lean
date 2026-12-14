import UniformLanczos.M12AllOrderGram
import UniformLanczos.ActualOrthogonalJacobi20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 (family family_degree_monic family_orthogonal interior_nonroot)
open UniformLanczos.Theorem59
open UniformLanczos.M12AllOrderMoments UniformLanczos.M12AllOrderGram
open UniformLanczos.ActualOrthogonalJacobi20261130 (multiplication_offband multiplication_adjacent)
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.M12AllOrderNormalized

def normalized (M : ℕ) (hM : 0 < M) (n : ℕ) : ℝ[X] :=
  (Real.sqrt (normSq M hM n))⁻¹ • P M hM n

theorem normalized_norm (M : ℕ) (hM : 0 < M) (n : ℕ) :
    momentFunctional M hM (normalized M hM n*normalized M hM n) = 1 := by
  have hp := normSq_pos M hM n
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  unfold normalized
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul]
  change (Real.sqrt (normSq M hM n))⁻¹ *
    ((Real.sqrt (normSq M hM n))⁻¹ * normSq M hM n) = 1
  field_simp
  nlinarith

theorem normalized_offband (M : ℕ) (hM : 0 < M) (i j : ℕ) (hij : i+1 < j) :
    momentFunctional M hM (X*normalized M hM i*normalized M hM j) = 0 := by
  unfold normalized P
  simp only [mul_smul_comm,smul_mul_assoc,map_smul]
  rw [multiplication_offband _ (moment_square_pos M hM) i j hij]
  simp

/-- The actual adjacent matrix element of multiplication by x is the
positive square root of the literal Hankel recurrence coefficient. -/
theorem normalized_adjacent (M : ℕ) (hM : 0 < M) (n : ℕ) :
    momentFunctional M hM (X*normalized M hM n*normalized M hM (n+1)) =
      actualBond M ((n:ℤ)+1) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h0 := normSq_pos M hM n
  have h1 := normSq_pos M hM (n+1)
  have hs0 := Real.sq_sqrt h0.le
  have hs1 := Real.sq_sqrt h1.le
  have hp0 := Real.sqrt_pos.2 h0
  have hp1 := Real.sqrt_pos.2 h1
  have hr := actual_beta_ratio M hM n
  have hβ : 0 < betaM M (n+1) := by
    have hh : 0 < betaM M (n+1)/(M:ℝ)^2 := by rw [hr]; positivity
    have he := (lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp hh
    simpa only [zero_mul] using he
  have hb : Real.sqrt (betaM M (n+1))/(M:ℝ) =
      Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n) := by
    have he : (Real.sqrt (betaM M (n+1))/(M:ℝ))^2 =
        (Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n))^2 := by
      rw [div_pow,div_pow,Real.sq_sqrt hβ.le,hs0,hs1,hr]
    have hleft : 0 ≤ Real.sqrt (betaM M (n+1))/(M:ℝ) := by positivity
    have hright : 0 ≤ Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n) := by positivity
    nlinarith
  have hi : (0:ℤ) < (n:ℤ)+1 := by omega
  have hnat : ((n:ℤ)+1).toNat = n+1 := by omega
  rw [actualBond,if_pos hi,hnat,hb]
  unfold normalized P
  simp only [mul_smul_comm,smul_mul_assoc,map_smul]
  rw [multiplication_adjacent _ (moment_square_pos M hM) n]
  change (Real.sqrt (normSq M hM (n+1)))⁻¹ *
      ((Real.sqrt (normSq M hM n))⁻¹ * normSq M hM (n+1)) = _
  calc
    _ = (Real.sqrt (normSq M hM (n+1)))⁻¹ *
        ((Real.sqrt (normSq M hM n))⁻¹ * (Real.sqrt (normSq M hM (n+1)))^2) := by
      rw [hs1]
    _ = _ := by
      field_simp [hp0.ne',hp1.ne'] <;> ring

end UniformLanczos.M12AllOrderNormalized
#print axioms UniformLanczos.M12AllOrderNormalized.normalized_norm
#print axioms UniformLanczos.M12AllOrderNormalized.normalized_offband
#print axioms UniformLanczos.M12AllOrderNormalized.normalized_adjacent
