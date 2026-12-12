import Mathlib
noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.EWGeometricRigidity

theorem angular_curvature_rigidity (K : ℝ) (R p Q : ℝ → ℝ)
    (h : ∀ x, R x^2*Q x=K-(p x)^2)
    (hp : Tendsto p atTop (𝓝 1))
    (hQ : Tendsto (fun x => R x^2*Q x) atTop (𝓝 0)) :
    K=1 := by
  have hh : Tendsto (fun x => R x^2*Q x+(p x)^2) atTop (𝓝 1) := by
    simpa using hQ.add (hp.pow 2)
  have he : (fun x => R x^2*Q x+(p x)^2) = fun _ : ℝ => K := by
    funext x
    rw [h]
    ring
  rw [he] at hh
  exact tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K)) hh

theorem coordinate_speed_bound (N Nmax t v : ℝ)
    (hN : 0 < N) (hmax : N ≤ Nmax) (ht : t ≥ 0)
    (hv : 0 ≤ v) (hc : v^2 ≤ N^2*t^2) :
    v ≤ Nmax*t := by
  have hn : 0 ≤ N*t := by positivity
  have h1 : v ≤ N*t := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < v+N*t by linarith)]
  exact h1.trans (mul_le_mul_of_nonneg_right hmax ht)

theorem affine_time_velocity_bound (N Nmin E T : ℝ)
    (hN : 0 < Nmin) (hmin : Nmin ≤ N) (hE : E=N^2*T) :
    |T| ≤ |E|/Nmin^2 := by
  have hn : 0 < N := hN.trans_le hmin
  have hs : Nmin^2 ≤ N^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ N+Nmin by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < Nmin^2)).2
  rw [hE, abs_mul, abs_of_nonneg (sq_nonneg N)]
  simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hs (abs_nonneg T))

theorem affine_spatial_speed_bound (N Nmin E T W k : ℝ)
    (hN : 0 < Nmin) (hmin : Nmin ≤ N)
    (hE : E=N^2*T) (hk : W-N^2*T^2=k) :
    W ≤ k+E^2/Nmin^2 := by
  have hn : 0 < N := hN.trans_le hmin
  have hs : Nmin^2 ≤ N^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ N+Nmin by positivity)]
  have he : N^2*T^2=E^2/N^2 := by
    rw [hE]
    field_simp [hn.ne'] <;> ring
  have hle : E^2/N^2 ≤ E^2/Nmin^2 :=
    div_le_div_of_nonneg_left (sq_nonneg E) (by positivity) hs
  linarith

theorem throat_calibration (a beta q : ℝ) (ha : 0 < a) (hb : 0 < beta)
    (hq : q=1/(a*beta^2)) (hcal : a*q=1) :
    beta=1 := by
  rw [hq] at hcal
  field_simp [ha.ne',hb.ne'] at hcal
  have hprod : a*(beta^2-1)=0 := by nlinarith
  have hs : beta^2=1 := by
    have hzero := (mul_eq_zero.mp hprod).resolve_left ha.ne'
    linarith
  have hfact : (beta-1)*(beta+1)=0 := by nlinarith
  have hb1 : beta+1 ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hb1)

end Manuscript15.EWGeometricRigidity

#print axioms Manuscript15.EWGeometricRigidity.angular_curvature_rigidity
#print axioms Manuscript15.EWGeometricRigidity.coordinate_speed_bound
#print axioms Manuscript15.EWGeometricRigidity.affine_time_velocity_bound
#print axioms Manuscript15.EWGeometricRigidity.affine_spatial_speed_bound
#print axioms Manuscript15.EWGeometricRigidity.throat_calibration
