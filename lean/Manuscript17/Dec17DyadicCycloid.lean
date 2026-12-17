import Mathlib
noncomputable section
namespace Manuscript17.Dec17DyadicCycloid
open Real Finset Filter
/-! sec:strong-cycle, spectral form of the dyadic product and
the Eulerian endpoint determinant. Classical Viete product and the
principal Chebyshev spectral branch are inputs; the actual endpoint
derivatives and their common cycloidal normalization are checked. -/
def rad (θ : ℝ) := 2*Real.sin (θ/2)/θ
def slope (θ : ℝ) := (θ*Real.cos (θ/2)-2*Real.sin (θ/2))/θ^2
def gx (θ : ℝ) := rad θ*Real.cos θ
def gy (θ : ℝ) := rad θ*Real.sin θ
def dx (θ : ℝ) := slope θ*Real.cos θ-rad θ*Real.sin θ
def dy (θ : ℝ) := slope θ*Real.sin θ+rad θ*Real.cos θ
def cycX (a t : ℝ) := a*(t-Real.sin t)
def cycY (a t : ℝ) := a*(1-Real.cos t)
def endpointDet := -(dx Real.pi*dy (-Real.pi)-dy Real.pi*dx (-Real.pi))

theorem radius_even (θ : ℝ) : rad (-θ)=rad θ := by
  unfold rad
  rw [show -θ/2= -(θ/2) by ring,Real.sin_neg]
  ring
theorem slope_odd (θ : ℝ) : slope (-θ)= -slope θ := by
  unfold slope
  rw [show -θ/2= -(θ/2) by ring,Real.cos_neg,Real.sin_neg,neg_sq]
  ring
theorem radius_derivative (θ : ℝ) (h : θ ≠ 0) : HasDerivAt rad (slope θ) θ := by
  have hs := (Real.hasDerivAt_sin (θ/2)).comp θ ((hasDerivAt_id θ).div_const 2)
  unfold rad slope
  convert (hs.const_mul 2).div (hasDerivAt_id θ) h using 1
  · rfl
  · simp [id_eq] <;> ring
theorem gx_derivative (θ : ℝ) (h : θ ≠ 0) : HasDerivAt gx (dx θ) θ := by
  unfold gx dx
  convert (radius_derivative θ h).mul (Real.hasDerivAt_cos θ) using 1
  <;> ring
theorem gy_derivative (θ : ℝ) (h : θ ≠ 0) : HasDerivAt gy (dy θ) θ := by
  unfold gy dy
  convert (radius_derivative θ h).mul (Real.hasDerivAt_sin θ) using 1
  <;> ring
theorem radius_endpoint : rad Real.pi=2/Real.pi := by simp [rad]
theorem slope_endpoint : slope Real.pi= -2/Real.pi^2 := by simp [slope]
theorem gx_endpoint : gx Real.pi= -2/Real.pi := by
  simp [gx,radius_endpoint] <;> ring
theorem gy_endpoint : gy Real.pi=0 := by simp [gy]
theorem gx_even (θ : ℝ) : gx (-θ)=gx θ := by simp [gx,radius_even,Real.cos_neg]
theorem gy_odd (θ : ℝ) : gy (-θ)= -gy θ := by simp [gy,radius_even,Real.sin_neg]
theorem dx_odd (θ : ℝ) : dx (-θ)= -dx θ := by
  simp [dx,slope_odd,radius_even,Real.cos_neg,Real.sin_neg]
  ring
theorem dy_even (θ : ℝ) : dy (-θ)=dy θ := by
  simp [dy,slope_odd,radius_even,Real.cos_neg,Real.sin_neg]
theorem dx_endpoint : dx Real.pi=2/Real.pi^2 := by
  simp [dx,slope_endpoint] <;> ring
theorem dy_endpoint : dy Real.pi= -2/Real.pi := by simp [dy,radius_endpoint] <;> ring
theorem endpoint_determinant : endpointDet=8/Real.pi^3 := by
  unfold endpointDet
  rw [dx_odd,dy_even,dx_endpoint,dy_endpoint]
  field_simp [Real.pi_ne_zero] <;> ring
theorem endpoint_determinant_cube : endpointDet=(rad Real.pi)^3 := by
  rw [endpoint_determinant,radius_endpoint]
  ring
theorem cycloid_vertex_x (a : ℝ) : cycX a Real.pi=a*Real.pi := by simp [cycX]
theorem cycloid_vertex_y (a : ℝ) : cycY a Real.pi=2*a := by simp [cycY] <;> ring
theorem cycloid_vertex_ratio (a : ℝ) (ha : 0 < a) :
    cycY a Real.pi/cycX a Real.pi=rad Real.pi := by
  rw [cycloid_vertex_x,cycloid_vertex_y,radius_endpoint]
  field_simp [ha.ne',Real.pi_ne_zero]
theorem cycloid_x_derivative (a t : ℝ) :
    HasDerivAt (cycX a) (a*(1-Real.cos t)) t := by
  unfold cycX
  convert ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul a using 1
  <;> rfl
theorem cycloid_y_derivative (a t : ℝ) :
    HasDerivAt (cycY a) (a*Real.sin t) t := by
  unfold cycY
  convert ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).const_mul a using 1
  <;> ring
theorem cycloid_vertex_speed_sq (a : ℝ) :
    (deriv (cycX a) Real.pi)^2+(deriv (cycY a) Real.pi)^2=4*a^2 := by
  rw [(cycloid_x_derivative a Real.pi).deriv,(cycloid_y_derivative a Real.pi).deriv]
  simp <;> ring
theorem dyadic_finite_transfer (θ : ℝ) (N : ℕ) (lam : ℕ→ℝ)
    (hlam : ∀ k ∈ range N, lam k=Real.cos (θ/2^(k+2))) :
    ∏ k ∈ range N, lam k = ∏ k ∈ range N, Real.cos (θ/2^(k+2)) := by
  exact Finset.prod_congr rfl hlam
theorem dyadic_cycloidal_transfer (lam : ℕ→ℝ)
    (hlam : ∀ k, lam k=Real.cos (Real.pi/2^(k+2)))
    (hprod : Tendsto (fun N : ℕ => ∏ k ∈ range N, Real.cos (Real.pi/2^(k+2))) atTop (nhds (rad Real.pi))) :
    Tendsto (fun N : ℕ => (∏ k ∈ range N, lam k)^3) atTop (nhds endpointDet) := by
  rw [endpoint_determinant_cube]
  have he : (fun N : ℕ => ∏ k ∈ range N, lam k) = (fun N : ℕ => ∏ k ∈ range N, Real.cos (Real.pi/2^(k+2))) := by
    funext N
    exact dyadic_finite_transfer _ _ _ (fun k _ => hlam k)
  rw [← he] at hprod
  exact hprod.pow 3
#print axioms radius_even
#print axioms slope_odd
#print axioms radius_derivative
#print axioms gx_derivative
#print axioms gy_derivative
#print axioms radius_endpoint
#print axioms slope_endpoint
#print axioms gx_endpoint
#print axioms gy_endpoint
#print axioms gx_even
#print axioms gy_odd
#print axioms dx_odd
#print axioms dy_even
#print axioms dx_endpoint
#print axioms dy_endpoint
#print axioms endpoint_determinant
#print axioms endpoint_determinant_cube
#print axioms cycloid_vertex_x
#print axioms cycloid_vertex_y
#print axioms cycloid_vertex_ratio
#print axioms cycloid_x_derivative
#print axioms cycloid_y_derivative
#print axioms cycloid_vertex_speed_sq
#print axioms dyadic_finite_transfer
#print axioms dyadic_cycloidal_transfer
end Manuscript17.Dec17DyadicCycloid
