import M15_V607I_LogGlobalTransfer

/-! Exact nonlinear composition of a momentum correction with global
Jost quotients. The finite polynomial has one coefficient at every
power, and the tail is a geometric remainder, not a formal identity. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

theorem geometric_inverse_remainder (z : ℂ) (N : ℕ) (hz : 1-z≠0) :
    1/(1-z)=(∑ j ∈ Finset.range N, z^j)+z^N/(1-z) := by
  have hh := geom_sum_mul_neg z N
  field_simp [hz]
  linear_combination -hh

theorem one_sub_nonzero_half {z : ℂ} (hz : ‖z‖≤1/2) :
    1-z≠0 := by
  intro h
  have he : z=1 := by linear_combination -h
  rw [he,norm_one] at hz
  norm_num at hz

theorem geometric_inverse_norm_remainder (w z : ℂ) (N : ℕ) (hz : ‖z‖≤1/2) :
    ‖w/(1-z)-w*(∑ j ∈ Finset.range N, z^j)‖≤2*‖w‖*‖z‖^N := by
  have h0 := one_sub_nonzero_half hz
  have h1 : 1/2≤‖1-z‖ := by
    have h := norm_add_le (1-z) z
    rw [sub_add_cancel,norm_one] at h
    linarith
  have he : w/(1-z)-w*(∑ j ∈ Finset.range N, z^j)=w*(z^N)/(1-z) := by
    have hh := geometric_inverse_remainder z N h0
    field_simp [h0] at hh ⊢
    linear_combination w*hh
  rw [he,norm_div,norm_mul,norm_pow]
  apply (div_le_iff₀ (norm_pos_iff.mpr h0)).mpr
  have hh := mul_le_mul_of_nonneg_left h1 (show 0≤2*‖w‖*‖z‖^N by positivity)
  nlinarith

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def impedanceFactor (e : ℂ) (s : ℝ) (b h : ℂ) :=
    h*g.oddBasis c e s/g.transferA c e s b

def admittanceFactor (e : ℂ) (s : ℝ) (b h : ℂ) :=
    -h*g.evenBasis c e s/g.transferB c e s b

def impedancePolynomial (e : ℂ) (s : ℝ) (b h : ℂ) (N : ℕ) :=
    g.transferImpedance c e s b + (h/(g.transferA c e s b)^2) *
      ∑ j ∈ Finset.range N, (g.impedanceFactor c e s b h)^j

def admittancePolynomial (e : ℂ) (s : ℝ) (b h : ℂ) (N : ℕ) :=
    g.transferAdmittance c e s b + (-h/(g.transferB c e s b)^2) *
      ∑ j ∈ Finset.range N, (g.admittanceFactor c e s b h)^j

theorem transferA_factor (e : ℂ) (s : ℝ) (b h : ℂ)
    (hA : g.transferA c e s b≠0) :
    g.transferA c e s (b+h)=g.transferA c e s b*(1-g.impedanceFactor c e s b h) := by
  have hh : g.transferA c e s (b+h)=g.transferA c e s b-h*g.oddBasis c e s := by
    unfold transferA; ring
  rw [hh]
  unfold impedanceFactor
  field_simp [hA]

theorem transferB_factor (e : ℂ) (s : ℝ) (b h : ℂ)
    (hB : g.transferB c e s b≠0) :
    g.transferB c e s (b+h)=g.transferB c e s b*(1-g.admittanceFactor c e s b h) := by
  have hh : g.transferB c e s (b+h)=g.transferB c e s b+h*g.evenBasis c e s := by
    unfold transferB; ring
  rw [hh]
  unfold admittanceFactor
  field_simp [hB]

theorem impedance_mobius_difference (e : ℂ) (s : ℝ) (b h : ℂ)
    (hA : g.transferA c e s b≠0) (hz : 1-g.impedanceFactor c e s b h≠0) :
    g.transferImpedance c e s (b+h)-g.transferImpedance c e s b =
      (h/(g.transferA c e s b)^2)/(1-g.impedanceFactor c e s b h) := by
  have hA' : g.transferA c e s (b+h)≠0 := by
    rw [g.transferA_factor c e s b h hA]
    exact mul_ne_zero hA hz
  rw [g.transferImpedance_difference c e s (b+h) b hA' hA,
    g.transferA_factor c e s b h hA]
  field_simp [hA,hz] <;> ring <;> simp

theorem admittance_mobius_difference (e : ℂ) (s : ℝ) (b h : ℂ)
    (hB : g.transferB c e s b≠0) (hz : 1-g.admittanceFactor c e s b h≠0) :
    g.transferAdmittance c e s (b+h)-g.transferAdmittance c e s b =
      (-h/(g.transferB c e s b)^2)/(1-g.admittanceFactor c e s b h) := by
  have hB' : g.transferB c e s (b+h)≠0 := by
    rw [g.transferB_factor c e s b h hB]
    exact mul_ne_zero hB hz
  rw [g.transferAdmittance_difference c e s (b+h) b hB' hB,
    g.transferB_factor c e s b h hB]
  field_simp [hB,hz] <;> ring <;> simp

theorem impedance_mobius_remainder (e : ℂ) (s : ℝ) (b h : ℂ) (N : ℕ)
    (hA : g.transferA c e s b≠0) (hz : ‖g.impedanceFactor c e s b h‖≤1/2) :
    ‖g.transferImpedance c e s (b+h)-g.impedancePolynomial c e s b h N‖≤
      2*‖h/(g.transferA c e s b)^2‖*‖g.impedanceFactor c e s b h‖^N := by
  unfold impedancePolynomial
  rw [← sub_sub,g.impedance_mobius_difference c e s b h hA (one_sub_nonzero_half hz)]
  exact geometric_inverse_norm_remainder _ _ N hz

theorem admittance_mobius_remainder (e : ℂ) (s : ℝ) (b h : ℂ) (N : ℕ)
    (hB : g.transferB c e s b≠0) (hz : ‖g.admittanceFactor c e s b h‖≤1/2) :
    ‖g.transferAdmittance c e s (b+h)-g.admittancePolynomial c e s b h N‖≤
      2*‖-h/(g.transferB c e s b)^2‖*‖g.admittanceFactor c e s b h‖^N := by
  unfold admittancePolynomial
  rw [← sub_sub,g.admittance_mobius_difference c e s b h hB (one_sub_nonzero_half hz)]
  exact geometric_inverse_norm_remainder _ _ N hz

def operatorMobiusPolynomial (R : ℝ) (e : ℂ) (s : ℝ) (b h : ℂ) (N : ℕ) : g.CoreOp c R :=
  g.crossOp c R e + g.admittancePolynomial c e s b h N • g.evenOp c R e +
    g.impedancePolynomial c e s b h N • g.oddOp c R e

theorem operator_mobius_remainder (R : ℝ) (e : ℂ) (s : ℝ) (b h : ℂ) (N : ℕ)
    (hA : g.transferA c e s b≠0) (hB : g.transferB c e s b≠0)
    (hI : ‖g.impedanceFactor c e s b h‖≤1/2) (hD : ‖g.admittanceFactor c e s b h‖≤1/2) :
    ‖g.transferOp c R e s (b+h)-g.operatorMobiusPolynomial c R e s b h N‖ ≤
      (2*‖-h/(g.transferB c e s b)^2‖*‖g.admittanceFactor c e s b h‖^N)*‖g.evenOp c R e‖ +
      (2*‖h/(g.transferA c e s b)^2‖*‖g.impedanceFactor c e s b h‖^N)*‖g.oddOp c R e‖ := by
  unfold transferOp operatorMobiusPolynomial
  rw [show g.crossOp c R e+g.transferAdmittance c e s (b+h) • g.evenOp c R e+
      g.transferImpedance c e s (b+h) • g.oddOp c R e-
      (g.crossOp c R e+g.admittancePolynomial c e s b h N • g.evenOp c R e+
        g.impedancePolynomial c e s b h N • g.oddOp c R e) =
      (g.transferAdmittance c e s (b+h)-g.admittancePolynomial c e s b h N) • g.evenOp c R e+
      (g.transferImpedance c e s (b+h)-g.impedancePolynomial c e s b h N) • g.oddOp c R e by
        simp only [sub_smul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add
    (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (g.admittance_mobius_remainder c e s b h N hB hD) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (g.impedance_mobius_remainder c e s b h N hA hI) (norm_nonneg _))

end M15.Normalized.ComplexGeometry.LogGeometry
