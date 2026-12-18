import Mathlib
noncomputable section
namespace Manuscript17.Dec17HopfDifferential
open Real
/-! M17 thm:m17-hopf-transport. Differential expressions and
commutator on scalar test functions. No new Legendre spectral
classification or self-adjoint domain identification. -/
def q (t : ℝ) := 1-2*t/Real.pi
def angle (x : ℝ) := Real.pi*(1-x)/2
def p (t : ℝ) := t*(Real.pi-t)
def H (v : ℝ→ℝ) (t : ℝ) := -4*deriv (fun x => p x*deriv v x) t
def az (m : ℤ) (t : ℝ) := Real.pi^2*(m:ℝ)^2/p t
theorem q_angle (x : ℝ) : q (angle x)=x := by unfold q angle; field_simp [Real.pi_ne_zero]; ring
theorem angle_q (t : ℝ) : angle (q t)=t := by unfold q angle; field_simp [Real.pi_ne_zero]; ring
theorem q_endpoints : q 0=1 ∧ q Real.pi= -1 := by unfold q; constructor <;> field_simp [Real.pi_ne_zero] <;> ring
theorem q_interior (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi) : -1 < q t ∧ q t < 1 := by
  unfold q
  have h := (div_lt_iff₀ Real.pi_pos).2 (show 2*t < 2*Real.pi by linarith)
  have h' : 0 < 2*t/Real.pi := by positivity
  constructor <;> linarith
theorem p_pos (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi) : 0 < p t := mul_pos ht (sub_pos.mpr ht')
theorem p_symmetry (t : ℝ) : p (Real.pi-t)=p t := by unfold p; ring
theorem q_symmetry (t : ℝ) : q (Real.pi-t)= -q t := by unfold q; field_simp [Real.pi_ne_zero]; ring
theorem p_from_q (t : ℝ) : 1-q t^2=4*p t/Real.pi^2 := by unfold q p; field_simp [Real.pi_ne_zero]; ring
theorem q_derivative (t : ℝ) : HasDerivAt q (-2/Real.pi) t := by
  unfold q
  convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul 2).div_const Real.pi) using 1
  <;> first | rfl | (simp [id_eq]) | (funext x; rfl)
theorem p_derivative (t : ℝ) : HasDerivAt p (Real.pi-2*t) t := by
  unfold p
  convert (hasDerivAt_id t).mul ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t)) using 1
  <;> first | rfl | ring | (simp [id_eq] <;> ring)
theorem transport_first_jet (f : ℝ→ℝ) (t d : ℝ) (hf : HasDerivAt f d (q t)) :
    HasDerivAt (f ∘ q) (d*(-2/Real.pi)) t :=
  hf.comp t (q_derivative t)
theorem flux_transfer (d t : ℝ) : p t*(d*(-2/Real.pi))=(-Real.pi/2)*((1-q t^2)*d) := by
  rw [p_from_q]; field_simp [Real.pi_ne_zero]; ring
theorem second_jet_transfer (d e t : ℝ) :
    -4*((Real.pi-2*t)*(d*(-2/Real.pi))+p t*(e*(-2/Real.pi)^2))=
      -4*((-2*q t)*d+(1-q t^2)*e) := by
  unfold q p
  field_simp [Real.pi_ne_zero] <;> ring
theorem H_eval (v : ℝ→ℝ) (t d e : ℝ) (hd : deriv v t=d) (he : HasDerivAt (deriv v) e t) :
    H v t= -4*((Real.pi-2*t)*d+p t*e) := by
  unfold H
  change -4 * deriv (p * deriv v) t = _
  rw [((p_derivative t).mul he).deriv,hd]
theorem azimuthal_transfer (m : ℤ) (t : ℝ) (ht : 0<t) (ht' : t<Real.pi) :
    4*(m:ℝ)^2/(1-q t^2)=az m t := by
  rw [p_from_q]; unfold az
  field_simp [Real.pi_ne_zero,(p_pos t ht ht').ne'] <;> ring
theorem azimuthal_nonneg (m : ℤ) (t : ℝ) (ht : 0<t) (ht' : t<Real.pi) :
    0 ≤ az m t := by unfold az; exact div_nonneg (by positivity) (p_pos t ht ht').le
theorem azimuthal_even (m : ℤ) (t : ℝ) : az (-m) t=az m t := by simp [az]
theorem azimuthal_reflection (m : ℤ) (t : ℝ) : az m (Real.pi-t)=az m t := by rw [az,az,p_symmetry]
theorem azimuthal_zero (t : ℝ) : az 0 t=0 := by simp [az]
theorem commutator_jet (t g dg ddg v dv ddv : ℝ) :
    -4*((Real.pi-2*t)*(dg*v+g*dv)+p t*(ddg*v+2*dg*dv+g*ddv))
      -g*(-4*((Real.pi-2*t)*dv+p t*ddv)) =
    -4*(((Real.pi-2*t)*dg+p t*ddg)*v+2*p t*dg*dv) := by ring
theorem product_derivative (g v : ℝ→ℝ) (t dg dv : ℝ)
    (hg : HasDerivAt g dg t) (hv : HasDerivAt v dv t) :
    deriv (fun x => g x*v x) t=dg*v t+g t*dv := by exact (hg.mul hv).deriv
theorem commutator_actual (g v : ℝ→ℝ) (t dg ddg dv ddv : ℝ)
    (hg : deriv g t=dg) (hv : deriv v t=dv)
    (hgd : HasDerivAt (deriv g) ddg t) (hvd : HasDerivAt (deriv v) ddv t)
    (hg' : ∀ x, HasDerivAt g (deriv g x) x) (hv' : ∀ x, HasDerivAt v (deriv v x) x) :
    H (fun x => g x*v x) t-g t*H v t=
      -4*(((Real.pi-2*t)*dg+p t*ddg)*v t+2*p t*dg*dv) := by
  have he : deriv (fun x => g x*v x)=(fun x => deriv g x*v x+g x*deriv v x) :=
    funext fun x => ((hg' x).mul (hv' x)).deriv
  have hdd := (hgd.mul (hv' t)).add ((hg' t).mul hvd)
  rw [hg,hv] at hdd
  rw [H_eval v t dv ddv hv hvd]
  have hprod : deriv (fun x => g x*v x) t=dg*v t+g t*dv := by rw [he]; change deriv g t * v t + g t * deriv v t = _; rw [hg,hv]
  have hprod' : HasDerivAt (deriv (fun x => g x*v x)) (ddg*v t+2*dg*dv+g t*ddv) t := by
    rw [he]
    convert hdd using 1 <;> ring
  rw [H_eval _ t _ _ hprod hprod']
  exact commutator_jet t (g t) dg ddg (v t) dv ddv
theorem commutator_test_nonzero (t dg : ℝ) (ht : 0<t) (ht' : t<Real.pi) (hg : dg≠0) :
    -4*(2*p t*dg)≠0 := by
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) (p_pos t ht ht').ne') hg)
theorem multiplier_no_eigenvalue (G : ℝ→ℝ) (h : StrictMono G) (a b c : ℝ)
    (ha : G a=c) (hb : G b=c) : a=b := h.injective (ha.trans hb.symm)
theorem intertwiner_preserves_nonzero_eigenvector {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V→ₗ[ℝ] V) (B : W→ₗ[ℝ] W)
    (T : V≃ₗ[ℝ] W) (h : ∀ x, T (A x)=B (T x)) (v : V) (hv : v≠0) (c : ℝ)
    (he : A v=c • v) : T v≠0 ∧ B (T v)=c • T v := by
  constructor
  · intro hh; apply hv; apply T.injective; simpa using hh
  · rw [← h v,he,map_smul]
#print axioms q_angle
#print axioms angle_q
#print axioms q_endpoints
#print axioms q_interior
#print axioms p_pos
#print axioms p_symmetry
#print axioms q_symmetry
#print axioms p_from_q
#print axioms q_derivative
#print axioms p_derivative
#print axioms transport_first_jet
#print axioms flux_transfer
#print axioms second_jet_transfer
#print axioms H_eval
#print axioms azimuthal_transfer
#print axioms azimuthal_nonneg
#print axioms azimuthal_even
#print axioms azimuthal_reflection
#print axioms azimuthal_zero
#print axioms commutator_jet
#print axioms product_derivative
#print axioms commutator_actual
#print axioms commutator_test_nonzero
#print axioms multiplier_no_eigenvalue
#print axioms intertwiner_preserves_nonzero_eigenvector
end Manuscript17.Dec17HopfDifferential
