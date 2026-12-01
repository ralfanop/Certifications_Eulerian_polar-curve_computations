import Mathlib
noncomputable section
namespace Manuscript15.GravCMandMT20261201

def zeta3 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ))/2

theorem cm_norm : (1-zeta3)*star (1-zeta3)=3 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext < ;> simp [zeta3, Complex.mul_re, Complex.mul_im] < ;> nlinarith

theorem cm_kernel_coordinate (w : ℂ) :
    (1-zeta3)*(2*w*((3+Complex.I*(Real.sqrt 3 : ℂ))/6))=2*w := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hi : Complex.I^2 = -1 := Complex.I_sq
  unfold zeta3
  calc
    _ = 2*w*( (3:ℂ)^2-Complex.I^2*((Real.sqrt 3 : ℝ):ℂ)^2)/12 := by ring
    _ = _ := by rw [hi,hs]; ring

-- Chord and tangent coordinates at the actual marked points.
theorem marked_double :
    let m : ℚ := 3*2^2/(2*3)
    let x : ℚ := m^2-2*2
    x=0 ∧ m*(2-x)-3=1 := by norm_num

theorem marked_triple :
    let m : ℚ := (3-1)/(2-0)
    let x : ℚ := m^2-2-0
    x = -1 ∧ m*(2-x)-3=0 := by norm_num

theorem cubic_torsion_points :
    (3:ℚ)^2=2^3+1 ∧ (1:ℚ)^2=0^3+1 ∧ (0:ℚ)^2=(-1)^3+1 := by norm_num

def D (m n : ℝ) := m^2*n^2*(m+n)^2
def Q (m n : ℝ) := m^2+m*n+n^2
def j (m n : ℝ) := 256*(Q m n)^3/D m n

theorem primitive_scaling (k m n : ℝ) (hk : k ≠ 0) (hm : 0 < m) (hn : 0 < n) :
    1/D (k*m) (k*n) = (1/k^6)*(1/D m n) := by
  have hs : m+n ≠ 0 := by positivity
  unfold D
  have h : k*m+k*n=k*(m+n) := by ring
  rw [h]
  field_simp [hk,hm.ne',hn.ne',hs] < ;> ring

theorem area_modular (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    j m n/(512*(Q m n)^3)=1/(2*D m n) := by
  have hq : Q m n ≠ 0 := by unfold Q; positivity
  have hd : D m n ≠ 0 := by unfold D; positivity
  unfold j
  field_simp [hq,hd] < ;> ring

theorem summand_bound (m n : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1/D m n ≤ 1/(m^2*n^2) := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hp : 0 < m^2*n^2 := by positivity
  have hh : 0 ≤ (m+n-1)*(m+n+1) := mul_nonneg (by linarith) (by linarith)
  have hs : 1 ≤ (m+n)^2 := by nlinarith [hh]
  unfold D
  apply one_div_le_one_div_of_le hp
  exact le_mul_of_one_le_right hp.le hs

theorem su3_dimension_inverse_square (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    1/(m*n*(m+n)/2)^2=4/D m n := by
  have hs : m+n ≠ 0 := by positivity
  unfold D
  field_simp [hm.ne',hn.ne',hs] < ;> ring
end Manuscript15.GravCMandMT20261201

#print axioms Manuscript15.GravCMandMT20261201.cm_norm
#print axioms Manuscript15.GravCMandMT20261201.cm_kernel_coordinate
#print axioms Manuscript15.GravCMandMT20261201.marked_double
#print axioms Manuscript15.GravCMandMT20261201.marked_triple
#print axioms Manuscript15.GravCMandMT20261201.cubic_torsion_points
#print axioms Manuscript15.GravCMandMT20261201.primitive_scaling
#print axioms Manuscript15.GravCMandMT20261201.area_modular
#print axioms Manuscript15.GravCMandMT20261201.summand_bound
#print axioms Manuscript15.GravCMandMT20261201.su3_dimension_inverse_square
