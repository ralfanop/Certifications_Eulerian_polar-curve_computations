import UniformLanczos.M12AllOrderMoments
import UniformLanczos.ActualOrthogonalJacobi20261130

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 (family family_degree_monic family_orthogonal interior_nonroot)
open UniformLanczos.Theorem59
open UniformLanczos.M12AllOrderDensitySupport UniformLanczos.M12AllOrderMoments
namespace UniformLanczos.M12AllOrderGram

/-- Strict positivity of the actual moment functional, even for M=1.
The proof uses a positive-measure open interval rather than requiring
continuity of the density at the two endpoints. -/
theorem moment_square_pos (M : ℕ) (hM : 0<M) (p : ℝ[X]) (hp : p≠0) :
    0 < momentFunctional M hM (p*p) := by
  obtain ⟨x,hx,hpx⟩ := interior_nonroot p hp
  let U : Set ℝ := Ioo (-(1/2:ℝ)) (1/2) ∩ {y | p.eval y ≠ 0}
  have hU : IsOpen U := isOpen_Ioo.inter
    ((isClosed_eq p.continuous continuous_const).isOpen_compl)
  have hxU : x∈U := ⟨hx,hpx⟩
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp hU x hxU
  change 0 < ∫ y : ℝ, (p*p).eval y*gM M y
  rw [integral_pos_iff_support_of_nonneg
    (fun y => by rw [Polynomial.eval_mul]; exact mul_nonneg (mul_self_nonneg _) (density_bounded M y).1)
    (eval_weight_integrable M hM (p*p))]
  have hsub : Metric.ball x eps ⊆ Function.support (fun y : ℝ => (p*p).eval y*gM M y) := by
    intro y hy
    have hh := hball hy
    change (p*p).eval y*gM M y ≠ 0
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (mul_ne_zero hh.2 hh.2) (density_interior_pos M hM hh.1).ne'
  exact (show 0<(volume:Measure ℝ) (Metric.ball x eps) by
    rw [Real.volume_ball]; positivity).trans_le (measure_mono hsub)

theorem actual_hankel_norm_ratio (M : ℕ) (hM : 0 < M) (n : ℕ) :
    let L := momentFunctional M hM
    let P := family L
    recSq (fun k => L (X^k)) n =
      L (P (n+1)*P (n+1))/L (P n*P n) := by
  dsimp only
  apply recSq_eq_norm_ratio
  · intro i
    exact (family_degree_monic _ i).1
  · intro i
    exact (family_degree_monic _ i).2
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · rw [mul_comm]
      exact family_orthogonal _ (moment_square_pos M hM) j i h
    · exact family_orthogonal _ (moment_square_pos M hM) i j h
  · intro i
    exact moment_square_pos M hM _ (family_degree_monic _ i).2.ne_zero

theorem actual_moment_scale (M : ℕ) (hM : 0 < M) (k : ℕ) :
    momentFunctional M hM (X^k) = (M:ℝ)⁻¹^k*wMoment M k := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  change (∫ x : ℝ, (X^k:ℝ[X]).eval x*gM M x) = _
  simp only [Polynomial.eval_pow,Polynomial.eval_X]
  have hpt (x : ℝ) : x^k*gM M x =
      ((M:ℝ)⁻¹^k*(M:ℝ))*(((M:ℝ)*x)^k*w M ((M:ℝ)*x)) := by
    have hck : (M:ℝ)⁻¹^k*(M:ℝ)^k = 1 := by
      rw [← mul_pow,inv_mul_cancel₀ hm.ne',one_pow]
    unfold gM
    rw [mul_pow]
    calc
      _ = ((M:ℝ)⁻¹^k*(M:ℝ)^k)*((M:ℝ)*(x^k*w M ((M:ℝ)*x))) := by rw [hck]; ring
      _ = _ := by ring
  simp_rw [hpt]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x : ℝ => x^k*w M x) (M:ℝ),
    smul_eq_mul,abs_of_pos (inv_pos.mpr hm)]
  unfold wMoment
  rw [mul_assoc,← mul_assoc (M:ℝ),mul_inv_cancel₀ hm.ne',one_mul]

def P (M : ℕ) (hM : 0 < M) (n : ℕ) : ℝ[X] :=
  family (momentFunctional M hM) n

def normSq (M : ℕ) (hM : 0 < M) (n : ℕ) : ℝ :=
  momentFunctional M hM (P M hM n*P M hM n)

theorem normSq_pos (M : ℕ) (hM : 0 < M) (n : ℕ) : 0 < normSq M hM n :=
  moment_square_pos M hM _ (family_degree_monic _ n).2.ne_zero

theorem actual_beta_ratio (M : ℕ) (hM : 0 < M) (n : ℕ) :
    betaM M (n+1)/(M:ℝ)^2 = normSq M hM (n+1)/normSq M hM n := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have h := actual_hankel_norm_ratio M hM n
  dsimp only at h
  have he : (fun k => momentFunctional M hM (X^k)) =
      (fun k => (M:ℝ)⁻¹^k*wMoment M k) := funext (actual_moment_scale M hM)
  rw [he,recSq_scale (inv_ne_zero hm)] at h
  change _ = normSq M hM (n+1)/normSq M hM n at h
  unfold betaM
  rw [Nat.add_sub_cancel]
  rw [← h]
  rw [div_eq_mul_inv,inv_pow,mul_comm]

end UniformLanczos.M12AllOrderGram
#print axioms UniformLanczos.M12AllOrderGram.moment_square_pos
#print axioms UniformLanczos.M12AllOrderGram.actual_hankel_norm_ratio
#print axioms UniformLanczos.M12AllOrderGram.actual_moment_scale
#print axioms UniformLanczos.M12AllOrderGram.normSq_pos
#print axioms UniformLanczos.M12AllOrderGram.actual_beta_ratio
