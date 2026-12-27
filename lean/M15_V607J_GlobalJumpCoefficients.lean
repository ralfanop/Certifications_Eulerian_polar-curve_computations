import M15_V607I_GlobalTransferAudit

/-! Frequency-independent leading coefficients of the true global
Jost quotients and the weighted resolvent, including each resonance
parity and the inverse-log-square exceptional sheet jump. No unknown
frequency-dependent matching basis appears in these coefficients. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def Aregularizer (r : ℝ) : ℂ := if g.zeroA c=0 then r else 1
def Bregularizer (r : ℝ) : ℂ := if g.zeroB c=0 then r else 1

def Acoefficient : ℂ := if g.zeroA c=0 then 1/g.zeroB c else g.zeroA c
def Bcoefficient : ℂ := if g.zeroB c=0 then -1/g.zeroA c else g.zeroB c

theorem Acoefficient_ne : g.Acoefficient c≠0 := by
  unfold Acoefficient
  split_ifs with h
  · exact div_ne_zero one_ne_zero
      ((laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_left (fun h' => h' h))
  · exact h

theorem Bcoefficient_ne : g.Bcoefficient c≠0 := by
  unfold Bcoefficient
  split_ifs with h
  · exact div_ne_zero (by norm_num)
      ((laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_right (fun h' => h' h))
  · exact h

theorem Aregularized_limit (j : ℤ) :
    Tendsto (fun r => g.Aat c j r/g.Aregularizer c r) (𝓝[>] (0:ℝ)) (𝓝 (g.Acoefficient c)) := by
  by_cases ha : g.zeroA c=0
  · have hb := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_left (fun h => h ha)
    simpa [Aregularizer,Acoefficient,ha] using g.odd_Aat_linear c j ha hb
  · simpa [Aregularizer,Acoefficient,ha] using g.Aat_limit c j

theorem Bregularized_limit (j : ℤ) :
    Tendsto (fun r => g.Bat c j r/g.Bregularizer c r) (𝓝[>] (0:ℝ)) (𝓝 (g.Bcoefficient c)) := by
  by_cases hb : g.zeroB c=0
  · have ha := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_right (fun h => h hb)
    simpa [Bregularizer,Bcoefficient,hb] using g.even_Bat_linear c j ha hb
  · simpa [Bregularizer,Bcoefficient,hb] using g.Bat_limit c j

def jumpScale (c : ℂ) (r : ℝ) : ℂ :=
  if c=1/2 then (Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹ else ((r:ℂ)^3)⁻¹

def jumpUnit (k : ℝ) (n : ℕ) (c : ℂ) : ℂ :=
  if c=1/2 then halfLogJump (k:=k) (n:=n) 0 1 else cubicJump (k:=k) (n:=n) c 0 1

theorem cubic_jump_pair_linear (i j : ℤ) :
    cubicJump (k:=k) (n:=n) c i j = ((j-i:ℤ):ℂ)*cubicJump (k:=k) (n:=n) c 0 1 := by
  simp [cubicJump]; ring

theorem half_jump_pair_linear (i j : ℤ) :
    halfLogJump (k:=k) (n:=n) i j = ((j-i:ℤ):ℂ)*halfLogJump (k:=k) (n:=n) 0 1 := by
  simp [halfLogJump]; ring

include g in
theorem jumpUnit_ne (h : c≠1/2 ∨ 1<n) : jumpUnit k n c≠0 := by
  unfold jumpUnit
  split_ifs with hc
  · exact g.halfLogJump_ne (h.resolve_left (fun h' => h' hc)) (i:=0) (j:=1) (by decide)
  · exact g.cubic_unit_jump_nonzero c hc

theorem actual_normalized_pair_limit (i j : ℤ) :
    Tendsto (fun r => jumpScale c r*g.Dat c i j r) (𝓝[>] (0:ℝ))
      (𝓝 (((j-i:ℤ):ℂ)*jumpUnit k n c)) := by
  by_cases hc : c=1/2
  · subst c
    rw [show jumpScale (1/2:ℂ)=(fun r : ℝ => (Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹) by funext r; simp [jumpScale],
      show jumpUnit k n (1/2:ℂ)=halfLogJump (k:=k) (n:=n) 0 1 by simp [jumpUnit],← half_jump_pair_linear]
    exact g.half_normalized_determinant_jump i j
  · simp only [jumpScale,jumpUnit,if_neg hc,← cubic_jump_pair_linear]
    simpa [Dat,cubicJump,div_eq_mul_inv,mul_comm] using g.actual_pair_cubic_frequency_limit c i j

def impedanceJumpCoefficient : ℂ := jumpUnit k n c/(g.Acoefficient c)^2
def admittanceJumpCoefficient : ℂ := -(jumpUnit k n c)/(g.Bcoefficient c)^2

theorem impedanceJumpCoefficient_ne (h : c≠1/2 ∨ 1<n) : g.impedanceJumpCoefficient c≠0 :=
  div_ne_zero (g.jumpUnit_ne c h) (pow_ne_zero _ (g.Acoefficient_ne c))

theorem admittanceJumpCoefficient_ne (h : c≠1/2 ∨ 1<n) : g.admittanceJumpCoefficient c≠0 :=
  div_ne_zero (neg_ne_zero.mpr (g.jumpUnit_ne c h)) (pow_ne_zero _ (g.Bcoefficient_ne c))

theorem global_impedance_pair_coefficient (i j : ℤ) :
    Tendsto (fun r => (jumpScale c r*(g.Aregularizer c r)^2)*(g.Iat c j r-g.Iat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 (((j-i:ℤ):ℂ)*g.impedanceJumpCoefficient c)) := by
  have hl := g.actual_normalized_pair_limit c i j
  have h := hl.div ((g.Aregularized_limit c i).mul (g.Aregularized_limit c j))
    (mul_ne_zero (g.Acoefficient_ne c) (g.Acoefficient_ne c))
  rw [← pow_two, mul_div_assoc] at h
  apply h.congr'
  filter_upwards [g.Aat_eventually_ne c i,g.Aat_eventually_ne c j,self_mem_nhdsWithin] with r hi hj hr
  have hr0 : 0<r := hr
  have hR : g.Aregularizer c r≠0 := by
    unfold Aregularizer
    split_ifs
    · exact_mod_cast hr0.ne'
    · exact one_ne_zero
  rw [g.Iat_sub_eq c i j r hi hj]
  field_simp [hi,hj,hR]
  <;> ring

theorem global_admittance_pair_coefficient (i j : ℤ) :
    Tendsto (fun r => (jumpScale c r*(g.Bregularizer c r)^2)*(g.Hat c j r-g.Hat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 (((j-i:ℤ):ℂ)*g.admittanceJumpCoefficient c)) := by
  have hl := (g.actual_normalized_pair_limit c i j).neg
  have h := hl.div ((g.Bregularized_limit c i).mul (g.Bregularized_limit c j))
    (mul_ne_zero (g.Bcoefficient_ne c) (g.Bcoefficient_ne c))
  rw [← pow_two,← mul_neg, mul_div_assoc] at h
  apply h.congr'
  filter_upwards [g.Bat_eventually_ne c i,g.Bat_eventually_ne c j,self_mem_nhdsWithin] with r hi hj hr
  have hr0 : 0<r := hr
  have hR : g.Bregularizer c r≠0 := by
    unfold Bregularizer
    split_ifs
    · exact_mod_cast hr0.ne'
    · exact one_ne_zero
  rw [g.Hat_sub_eq c i j r hi hj]
  field_simp [hi,hj,hR]
  <;> ring

def operatorJumpCoefficient (R : ℝ) : g.CoreOp c R :=
  if g.zeroA c=0 then g.impedanceJumpCoefficient c • g.oddOp c R 0
  else if g.zeroB c=0 then g.admittanceJumpCoefficient c • g.evenOp c R 0
  else g.admittanceJumpCoefficient c • g.evenOp c R 0+
    g.impedanceJumpCoefficient c • g.oddOp c R 0

theorem operatorJumpCoefficient_ne (R : ℝ) (hR : 0<R) (h : c≠1/2 ∨ 1<n) :
    g.operatorJumpCoefficient c R≠0 := by
  have hi := g.impedanceJumpCoefficient_ne c h
  have hd := g.admittanceJumpCoefficient_ne c h
  have hind := g.core_even_odd_independent c R hR
  unfold operatorJumpCoefficient
  split_ifs
  · intro hz
    exact hi (hind 0 _ (by simpa only [zero_smul,zero_add,add_zero] using hz)).2
  · intro hz
    exact hd (hind _ 0 (by simpa only [zero_smul,zero_add,add_zero] using hz)).1
  · intro hz
    exact hi (hind _ _ hz).2

theorem global_operator_pair_coefficient (R : ℝ) (hR : 0<R) (i j : ℤ) :
    Tendsto (fun r => (jumpScale c r*g.resonanceScale c r) •
      (g.projectiveOp c R (deck j (thresholdChart r))-g.projectiveOp c R (deck i (thresholdChart r))))
      (𝓝[>] (0:ℝ)) (𝓝 (((j-i:ℤ):ℂ) • g.operatorJumpCoefficient c R)) := by
  have hl := g.actual_normalized_pair_limit c i j
  by_cases ha : g.zeroA c=0
  · have hb := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_left (fun h => h ha)
    have h := g.odd_normalized_operator_jump c R hR i j ha hb hl
    simp only [resonanceScale,ha,true_or,if_true,operatorJumpCoefficient,impedanceJumpCoefficient,Acoefficient,smul_smul]
    convert h using 1 <;> congr 1
    field_simp [show g.zeroB c≠0 from hb]
    <;> ring
  · by_cases hb : g.zeroB c=0
    · have h := g.even_normalized_operator_jump c R hR i j ha hb hl
      simp only [resonanceScale,hb,or_true,if_true,operatorJumpCoefficient,ha,if_false,
        admittanceJumpCoefficient,Bcoefficient,smul_smul]
      convert h using 1 <;> congr 1
      field_simp [ha]
      <;> ring
    · have h := g.normalized_operator_jump c R hR i j ha hb hl
      simp only [resonanceScale,ha,hb,false_or,if_false,mul_one,operatorJumpCoefficient,
        impedanceJumpCoefficient,admittanceJumpCoefficient,Acoefficient,Bcoefficient,smul_add,smul_smul]
      convert h using 1 <;> congr 1 <;> congr 1 <;> ring

end M15.Normalized.ComplexGeometry.LogGeometry
