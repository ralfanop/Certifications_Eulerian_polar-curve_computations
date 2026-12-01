import Mathlib

/-! M15 1 December 2026, labels grav-antipodal-K, V, R, gapplus,
gapminus, staticop. Regular coefficients and uniform parity-resolved
pointwise estimates. Operator realization remains separate. -/
noncomputable section
namespace Manuscript15.ReducedScalarCoercivity20261201

def K (m a z : ℝ) := (m-3)/(2*m*a^2*(m-3+9*z))
def V (m a z : ℝ) := (m-3)*(m-3-3*z)/(2*a^2*(m-3+9*z)^2)
def R (m z : ℝ) := m*(m-3-3*z)/(m-3+9*z)

theorem K_pos (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a) (hz : 0 ≤ z) :
    0 < K m a z := by
  have h : 0 < m-3 := by linarith
  have hm' : 0 < m := by linarith
  have hd : 0 < m-3+9*z := by linarith
  unfold K
  positivity

theorem V_pos (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 < V m a z := by
  have h : 0 < m-3 := by linarith
  have h' : 0 < m-3-3*z := by linarith
  have hd : 0 < m-3+9*z := by linarith
  unfold V
  positivity

theorem ratio (m a z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) : V m a z = K m a z * R m z := by
  have h : m ≠ 0 := by linarith
  have hd : m-3+9*z ≠ 0 := by linarith
  unfold V K R
  field_simp [h, ha.ne', hd] <;> ring

theorem R_decreasing (m z w : ℝ) (hm : 8 ≤ m)
    (hz : 0 ≤ z) (hzw : z ≤ w) : R m w ≤ R m z := by
  have h1 : 0 < m-3+9*z := by linarith
  have h2 : 0 < m-3+9*w := by linarith
  unfold R
  apply (div_le_div_iff₀ h2 h1).2
  have h3 : 0 ≤ 12*m*(m-3)*(w-z) := by
    have : 0 ≤ m-3 := by linarith
    have : 0 ≤ m := by linarith
    positivity
  nlinarith [h3]

theorem R_increasing (m n z : ℝ) (hm : 8 ≤ m) (hmn : m ≤ n)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) : R m z ≤ R n z := by
  have h1 : 0 < m-3+9*z := by linarith
  have h2 : 0 < n-3+9*z := by linarith
  have h3 : 0 ≤ n-3-3*z := by linarith
  have h4 : 0 ≤ m := by linarith
  have h5 : 0 ≤ (n-m)*((n-3-3*z)*(m-3+9*z)+12*m*z) := by positivity
  unfold R
  apply (div_le_div_iff₀ h1 h2).2
  nlinarith [h5]

theorem R_uniform (m z : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : 8/7 ≤ R m z := by
  calc
    _ = R 8 1 := by norm_num [R]
    _ ≤ R m 1 := R_increasing 8 m 1 (by norm_num) hm (by norm_num) (by norm_num)
    _ ≤ R m z := R_decreasing m z 1 hm hz hz1

theorem even_gap (m z x : ℝ) (hm : 8 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (hz : 0 ≤ z) (hzx : z ≤ 1-x) :
    8*(2+3*x)/(14-9*x) ≤ R m z ∧ 8/7 < 8*(2+3*x)/(14-9*x) := by
  have hw : 0 ≤ 1-x := by linarith
  have hw1 : 1-x ≤ 1 := by linarith
  constructor
  · calc
      _ = R 8 (1-x) := by unfold R; congr 1 <;> ring
      _ ≤ R m (1-x) := R_increasing 8 m (1-x) (by norm_num) hm hw hw1
      _ ≤ R m z := R_decreasing m z (1-x) hm hz hzx
  · apply (lt_div_iff₀ (show 0 < 14-9*x by linarith)).2
    linarith

theorem odd_gap (m z x : ℝ) (hm : 15 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (hz : 0 ≤ z) (hzx : z ≤ 1-x) :
    15*(9+3*x)/(21-9*x) ≤ R m z ∧ 45/7 < 15*(9+3*x)/(21-9*x) := by
  have hw : 0 ≤ 1-x := by linarith
  have hw1 : 1-x ≤ 1 := by linarith
  constructor
  · calc
      _ = R 15 (1-x) := by unfold R; congr 1 <;> ring
      _ ≤ R m (1-x) := R_increasing 15 m (1-x) (by norm_num) hm hw hw1
      _ ≤ R m z := R_decreasing m z (1-x) (by linarith) hz hzx
  · apply (lt_div_iff₀ (show 0 < 21-9*x by linarith)).2
    linarith

theorem static_R (m : ℝ) (hm : 8 ≤ m) : R m (1/3) = m-4 := by
  have h : m-3+9*(1/3:ℝ) ≠ 0 := by linarith
  unfold R
  have hm0 : m ≠ 0 := by linarith
  rw [show m-3+9*(1/3:ℝ)=m by ring, show m-3-3*(1/3:ℝ)=m-4 by ring]
  field_simp [hm0]

theorem form_density_bound (m a z f fp : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (8/7)*K m a z*f^2 ≤ K m a z*fp^2+V m a z*f^2 := by
  have hK := (K_pos m a z hm ha hz).le
  have h := R_uniform m z hm hz hz1
  have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg hK (sq_nonneg f))
  rw [ratio m a z hm ha hz]
  nlinarith [mul_nonneg hK (sq_nonneg fp)]

end Manuscript15.ReducedScalarCoercivity20261201

#print axioms Manuscript15.ReducedScalarCoercivity20261201.K_pos
#print axioms Manuscript15.ReducedScalarCoercivity20261201.V_pos
#print axioms Manuscript15.ReducedScalarCoercivity20261201.ratio
#print axioms Manuscript15.ReducedScalarCoercivity20261201.R_decreasing
#print axioms Manuscript15.ReducedScalarCoercivity20261201.R_increasing
#print axioms Manuscript15.ReducedScalarCoercivity20261201.R_uniform
#print axioms Manuscript15.ReducedScalarCoercivity20261201.even_gap
#print axioms Manuscript15.ReducedScalarCoercivity20261201.odd_gap
#print axioms Manuscript15.ReducedScalarCoercivity20261201.static_R
#print axioms Manuscript15.ReducedScalarCoercivity20261201.form_density_bound
