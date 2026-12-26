import M15_V607C_LogObstruction
import M15_V607C_ResonantJumps

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric Polynomial M15.Threshold
open scoped Topology
namespace M15.Threshold

theorem expNeg_positive_limit : Tendsto expNeg atTop (𝓝[>] (0:ℝ)) :=
  tendsto_inf.mpr ⟨expNeg_limit,tendsto_principal.mpr (Eventually.of_forall fun _ => Real.exp_pos _)⟩

def projectedJump (L : ℂ) (F : ℝ → ℂ) (t : ℝ) : ℝ :=
  ((star L)*F (expNeg t)).re

theorem radial_log_projection {F : ℝ → ℂ} {L : ℂ} (N : ℕ)
    (h : Tendsto (fun r => (Real.log (1/r):ℂ)^2*(F r/(r:ℂ)^N)) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun t => t^2*(projectedJump L F t/(expNeg t)^N)) atTop (𝓝 (Complex.normSq L)) := by
  have ht := (h.comp expNeg_positive_limit).const_mul (star L)
  rw [show star L*L=(Complex.normSq L:ℂ) by rw [mul_comm]; exact Complex.mul_conj L] at ht
  have hh := Complex.continuous_re.continuousAt.tendsto.comp ht
  apply (by simpa only [Complex.ofReal_re] using hh : Tendsto _ atTop (𝓝 (Complex.normSq L))).congr
  intro t
  have he : Real.log (1/expNeg t)=t := by simp [expNeg,one_div,← Real.exp_neg]
  change (star L*((Real.log (1/expNeg t):ℂ)^2*(F (expNeg t)/(expNeg t:ℂ)^N))).re=_
  rw [he]
  have h' : star L*((t:ℂ)^2*(F (expNeg t)/(expNeg t:ℂ)^N)) =
      ((t^2:ℝ):ℂ)*(star L*F (expNeg t))/(((expNeg t)^N:ℝ):ℂ) := by push_cast; ring
  rw [h',Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold projectedJump
  ring

theorem radial_inverse_log_obstruction {F : ℝ → ℂ} {L : ℂ} (N : ℕ) (hL : L ≠ 0)
    (h : Tendsto (fun r => (Real.log (1/r):ℂ)^2*(F r/(r:ℂ)^N)) (𝓝[>] (0:ℝ)) (𝓝 L))
    (P : ℕ → Polynomial ℝ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop, |projectedJump L F t-expHorner P N t| ≤ C*(expNeg t)^(N+1) :=
  finite_log_polynomial_obstruction_next_order _ P N (Complex.normSq_pos.mpr hL).ne'
    (radial_log_projection N h) C

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

include g in
theorem halfLogJump_ne (hn : 1 < n) {i j : ℤ} (hij : i ≠ j) :
    halfLogJump (k:=k) (n:=n) i j ≠ 0 := by
  have hn1 : (n:ℂ)-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show n ≠ 1 by omega)
  have hnk : (2*(n:ℂ)*(k:ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast g.hn.ne')) (by exact_mod_cast g.hk.ne')
  have hij' : ((j-i:ℤ):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hij.symm
  unfold halfLogJump
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hn1) (pow_ne_zero _ hnk)) hij')
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) I_ne_zero)

theorem half_impedance_log_polynomial_excluded (hn : 1 < n) {i j : ℤ} (hij : i ≠ j)
    (ha : g.zeroA (1/2) ≠ 0) (P : ℕ → Polynomial ℝ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop,
      |projectedJump (halfLogJump (k:=k) (n:=n) i j/(g.zeroA (1/2))^2)
        (fun r => g.Iat (1/2) j r-g.Iat (1/2) i r) t-expHorner P 3 t| ≤ C*(expNeg t)^4 :=
  radial_inverse_log_obstruction 3 (div_ne_zero (g.halfLogJump_ne hn hij) (pow_ne_zero _ ha))
    (g.half_log_impedance_jump i j ha) P C

theorem half_admittance_log_polynomial_excluded (hn : 1 < n) {i j : ℤ} (hij : i ≠ j)
    (hb : g.zeroB (1/2) ≠ 0) (P : ℕ → Polynomial ℝ) (C : ℝ) :
    ¬ ∀ᶠ t in atTop,
      |projectedJump (-halfLogJump (k:=k) (n:=n) i j/(g.zeroB (1/2))^2)
        (fun r => g.Hat (1/2) j r-g.Hat (1/2) i r) t-expHorner P 3 t| ≤ C*(expNeg t)^4 :=
  radial_inverse_log_obstruction 3 (div_ne_zero (neg_ne_zero.mpr (g.halfLogJump_ne hn hij)) (pow_ne_zero _ hb))
    (g.half_log_admittance_jump i j hb) P C

theorem half_normalized_determinant_jump (i j : ℤ) :
    Tendsto (fun r => ((Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹)*g.Dat (1/2) i j r)
      (𝓝[>] (0:ℝ)) (𝓝 (halfLogJump (k:=k) (n:=n) i j)) := by
  simpa [Dat,halfLogJump,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
    g.half_actual_pair_log_frequency_explicit i j

theorem half_regular_operator_log_jump (R : ℝ) (hR : 0 < R) (i j : ℤ)
    (ha : g.zeroA (1/2) ≠ 0) (hb : g.zeroB (1/2) ≠ 0) :
    Tendsto (fun r => ((Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹) •
        (g.projectiveOp (1/2) R (deck j (thresholdChart r))-g.projectiveOp (1/2) R (deck i (thresholdChart r))))
      (𝓝[>] (0:ℝ))
      (𝓝 ((-halfLogJump (k:=k) (n:=n) i j/(g.zeroB (1/2))^2) • g.evenOp (1/2) R 0+
        (halfLogJump (k:=k) (n:=n) i j/(g.zeroA (1/2))^2) • g.oddOp (1/2) R 0)) :=
  g.normalized_operator_jump (1/2) R hR i j ha hb (g.half_normalized_determinant_jump i j)

theorem half_even_resonant_operator_log_jump (R : ℝ) (hR : 0 < R) (i j : ℤ)
    (ha : g.zeroA (1/2) ≠ 0) (hb : g.zeroB (1/2)=0) :
    Tendsto (fun r => ((Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹*(r:ℂ)^2) •
        (g.projectiveOp (1/2) R (deck j (thresholdChart r))-g.projectiveOp (1/2) R (deck i (thresholdChart r))))
      (𝓝[>] (0:ℝ))
      (𝓝 ((-halfLogJump (k:=k) (n:=n) i j*(g.zeroA (1/2))^2) • g.evenOp (1/2) R 0)) :=
  g.even_normalized_operator_jump (1/2) R hR i j ha hb (g.half_normalized_determinant_jump i j)

theorem half_odd_resonant_operator_log_jump (R : ℝ) (hR : 0 < R) (i j : ℤ)
    (ha : g.zeroA (1/2)=0) (hb : g.zeroB (1/2) ≠ 0) :
    Tendsto (fun r => ((Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹*(r:ℂ)^2) •
        (g.projectiveOp (1/2) R (deck j (thresholdChart r))-g.projectiveOp (1/2) R (deck i (thresholdChart r))))
      (𝓝[>] (0:ℝ))
      (𝓝 ((halfLogJump (k:=k) (n:=n) i j*(g.zeroB (1/2))^2) • g.oddOp (1/2) R 0)) :=
  g.odd_normalized_operator_jump (1/2) R hR i j ha hb (g.half_normalized_determinant_jump i j)

end M15.Normalized.ComplexGeometry.LogGeometry
