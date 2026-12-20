import Mathlib
/-! M15 20261215 DEDEKIND_COMPLETE, SHA256 b2390f9924798802953479dedfc27513e24ac4cfe2dcccd045ee94a5d6cfa4dc.
thm:grav-station-transfer; eq:grav-station-transfer-factor; eq:grav-station-parallel-amplitude.
The following is the exact scalar and matrix transfer, conditional on the
Wronskian and integrated quotient identities. The geometric Jacobi ODE,
profile convergence and integral convergence are separate obligations. -/
noncomputable section
namespace Manuscript15.StationJacobiTransfer
def A (R q I : ℝ) : ℝ := 1 + R*q*I
def B (R I : ℝ) : ℝ := R^2*I
def C (R q I : ℝ) : ℝ := 2*q/R+q^2*I
def outX (R q I x v : ℝ) : ℝ := A R q I*x+B R I*v
def outV (R q I x v : ℝ) : ℝ := C R q I*x+A R q I*v

theorem incoming_wronskian (R q x v : ℝ) :
  R*v-(-q)*x=R*v+q*x := by ring

theorem quotient_transfer (R q I x v y : ℝ) (hR : R ≠ 0)
    (h : y/R-x/R=(R*v+q*x)*I) :
    y=outX R q I x v := by
  unfold outX A B
  have he : y/R=(x/R+(R*v+q*x)*I) := by linarith
  calc
    y = (y/R)*R := by field_simp [hR]
    _ = _ := by rw [he]; field_simp [hR] <;> ring

theorem derivative_transfer (R q I x v y u : ℝ) (hR : R ≠ 0)
    (hy : y=outX R q I x v) (h : R*u-q*y=R*v+q*x) :
    u=outV R q I x v := by
  rw [hy] at h
  unfold outX A B at h
  unfold outV C A
  apply (mul_right_cancel₀ hR)
  calc
    u*R = q*( (1+R*q*I)*x+R^2*I*v)+R*v+q*x := by linarith
    _ = _ := by field_simp [hR] <;> ring

theorem transfer_determinant (R q I : ℝ) (hR : R ≠ 0) :
    A R q I ^ 2-B R I*C R q I=1 := by
  unfold A B C
  field_simp [hR] <;> ring

theorem transfer_wronskian (R q I x v y u : ℝ) (hR : R ≠ 0) :
    outX R q I x v*outV R q I y u-outV R q I x v*outX R q I y u=x*u-v*y := by
  unfold outX outV
  calc
    _ = (A R q I ^ 2-B R I*C R q I)*(x*u-v*y) := by ring
    _ = _ := by rw [transfer_determinant R q I hR,one_mul]

theorem inverse_position (R q I x v : ℝ) (hR : R ≠ 0) :
    A R q I*outX R q I x v-B R I*outV R q I x v=x := by
  unfold outX outV
  calc
    _ = (A R q I ^ 2-B R I*C R q I)*x := by ring
    _ = x := by rw [transfer_determinant R q I hR,one_mul]

theorem inverse_velocity (R q I x v : ℝ) (hR : R ≠ 0) :
    -C R q I*outX R q I x v+A R q I*outV R q I x v=v := by
  unfold outX outV
  calc
    _ = (A R q I ^ 2-B R I*C R q I)*v := by ring
    _ = v := by rw [transfer_determinant R q I hR,one_mul]

theorem parallel_outgoing (R q I x : ℝ) :
    outX R q I x 0=A R q I*x ∧ outV R q I x 0=C R q I*x := by
  simp [outX,outV]

theorem parallel_amplification (R q I x : ℝ) (hx : x ≠ 0) :
    outX R q I x 0/x=1+R*q*I := by
  rw [(parallel_outgoing R q I x).1]
  simp [hx,A,C]

theorem parallel_slope (R q I x : ℝ) (hx : x ≠ 0) :
    outV R q I x 0/x=2*q/R+q^2*I := by
  rw [(parallel_outgoing R q I x).2]
  simp [hx,A,C]

theorem parallel_strict_widening (R q I x : ℝ) (hR : 0<R) (hq : 0<q)
    (hI : 0<I) (hx : 0<x) : x<outX R q I x 0 := by
  rw [(parallel_outgoing R q I x).1]
  unfold A
  nlinarith [mul_pos (mul_pos (mul_pos hR hq) hI) hx]

theorem parallel_positive_slope (R q I x : ℝ) (hR : 0<R) (hq : 0<q)
    (hI : 0≤I) (hx : 0<x) : 0<outV R q I x 0 := by
  rw [(parallel_outgoing R q I x).2]
  unfold C
  exact mul_pos (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) hx

def shellIntegral (a H : ℝ) : ℝ := 2/a*(1-1/H)

theorem shell_integral_positive (a H : ℝ) (ha : 0<a) (hH : 1<H) :
    0<shellIntegral a H := by
  unfold shellIntegral
  have hh : 1/H < 1 := (div_lt_iff₀ (by linarith : 0<H)).2 (by linarith)
  exact mul_pos (by positivity) (by linarith)

theorem shell_diag (a H : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) :
    A (a*H) 1 (shellIntegral a H)=2*H-1 := by
  unfold A shellIntegral
  field_simp [ha,hH] <;> ring

theorem shell_upper (a H : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) :
    B (a*H) (shellIntegral a H)=2*a*H*(H-1) := by
  unfold B shellIntegral
  field_simp [ha,hH] <;> ring

theorem shell_lower (a H : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) :
    C (a*H) 1 (shellIntegral a H)=2/a := by
  unfold C shellIntegral
  field_simp [ha,hH] <;> ring

theorem shell_factor_position (a H x v : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) :
    outX (a*H) 1 (shellIntegral a H) x v =
    let d := a*(H-1)
    let y := x+d*v
    y+d*(v+2/a*y) := by
  unfold outX
  rw [shell_diag a H ha hH,shell_upper a H ha hH]
  dsimp
  field_simp [ha] <;> ring

theorem shell_factor_velocity (a H x v : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) :
    outV (a*H) 1 (shellIntegral a H) x v=v+2/a*(x+a*(H-1)*v) := by
  unfold outV
  rw [shell_diag a H ha hH,shell_lower a H ha hH]
  field_simp [ha] <;> ring

theorem shell_parallel_amplification (a H x : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) (hx : x ≠ 0) :
    outX (a*H) 1 (shellIntegral a H) x 0/x=2*H-1 := by
  rw [parallel_amplification _ _ _ x hx]
  exact shell_diag a H ha hH

theorem shell_parallel_slope (a H x : ℝ) (ha : a ≠ 0) (hH : H ≠ 0) (hx : x ≠ 0) :
    outV (a*H) 1 (shellIntegral a H) x 0/x=2/a := by
  rw [parallel_slope _ _ _ x hx]
  exact shell_lower a H ha hH

theorem shell_five_amplification (a x : ℝ) (ha : a ≠ 0) (hx : x ≠ 0) :
    outX (a*5) 1 (shellIntegral a 5) x 0/x=9 := by
  rw [shell_parallel_amplification a 5 x ha (by norm_num) hx]
  norm_num

theorem parallel_amplitude_at_entry (R q : ℝ) (hR : R ≠ 0) :
    R*(1/R+q*0)=1 := by field_simp [hR] <;> ring

theorem parallel_amplitude_positive (R R₀ q I : ℝ) (hR : 0<R) (hR₀ : 0<R₀)
    (hq : 0≤q) (hI : 0≤I) :
    0<R*(1/R₀+q*I) := by positivity

theorem parallel_amplitude_at_exit (R q I : ℝ) (hR : R ≠ 0) :
    R*(1/R+q*I)=A R q I := by
  unfold A
  field_simp [hR] <;> ring

end Manuscript15.StationJacobiTransfer

#print axioms Manuscript15.StationJacobiTransfer.incoming_wronskian
#print axioms Manuscript15.StationJacobiTransfer.quotient_transfer
#print axioms Manuscript15.StationJacobiTransfer.derivative_transfer
#print axioms Manuscript15.StationJacobiTransfer.transfer_determinant
#print axioms Manuscript15.StationJacobiTransfer.transfer_wronskian
#print axioms Manuscript15.StationJacobiTransfer.inverse_position
#print axioms Manuscript15.StationJacobiTransfer.inverse_velocity
#print axioms Manuscript15.StationJacobiTransfer.parallel_outgoing
#print axioms Manuscript15.StationJacobiTransfer.parallel_amplification
#print axioms Manuscript15.StationJacobiTransfer.parallel_slope
#print axioms Manuscript15.StationJacobiTransfer.parallel_strict_widening
#print axioms Manuscript15.StationJacobiTransfer.parallel_positive_slope
#print axioms Manuscript15.StationJacobiTransfer.shell_integral_positive
#print axioms Manuscript15.StationJacobiTransfer.shell_diag
#print axioms Manuscript15.StationJacobiTransfer.shell_upper
#print axioms Manuscript15.StationJacobiTransfer.shell_lower
#print axioms Manuscript15.StationJacobiTransfer.shell_factor_position
#print axioms Manuscript15.StationJacobiTransfer.shell_factor_velocity
#print axioms Manuscript15.StationJacobiTransfer.shell_parallel_amplification
#print axioms Manuscript15.StationJacobiTransfer.shell_parallel_slope
#print axioms Manuscript15.StationJacobiTransfer.shell_five_amplification
#print axioms Manuscript15.StationJacobiTransfer.parallel_amplitude_at_entry
#print axioms Manuscript15.StationJacobiTransfer.parallel_amplitude_positive
#print axioms Manuscript15.StationJacobiTransfer.parallel_amplitude_at_exit
