import Mathlib

/-! M17, m17-markoff-condition, m17-penner-cond, m17-pi-planar,
m17-pi-modular, m17-fourier-normalisation, m17-fourier-polygons.
Classical optimal scaling, Faber--Krahn, Hersch and the Fourier gap
theorems are inputs. We verify the particular scalar consequences and
the exact affine stretch on an arbitrary given zero set. -/
noncomputable section
namespace Manuscript17.Dec16Calibrations
def Dlo (X : ℝ) := Real.sqrt ((2+X)/(2-X))
def Dhi (X : ℝ) := Real.sqrt ((X+2)/(X-2))
def muLo (r : ℝ) := 2*(r^2-1)/(3*(r^2+1))
def muHi (r : ℝ) := 2*(r^2+1)/(3*(r^2-1))
def chiR (r : ℝ) := 4*r^2/(r^2-1)^2

theorem elliptic_match_domain (r : ℝ) (h : 1 < r) :
    0 < 3*muLo r ∧ 3*muLo r < 2 := by
  unfold muLo
  have hp : 0 < r^2-1 := by nlinarith
  have hd : 0 < 3*(r^2+1) := by positivity
  constructor
  · positivity
  · rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).2
    ring_nf
    linarith

theorem hyperbolic_match_domain (r : ℝ) (h : 1 < r) : 2 < 3*muHi r := by
  unfold muHi
  have hp : 0 < r^2-1 := by nlinarith
  have hd : 0 < 3*(r^2-1) := by positivity
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hd).2
  ring_nf
  linarith

theorem elliptic_match_square (r : ℝ) (h : 1 < r) :
    Dlo (3*muLo r)^2 = r^2 := by
  have hd := elliptic_match_domain r h
  have hp : 0 ≤ (2+3*muLo r)/(2-3*muLo r) :=
    div_nonneg (by linarith [hd.1]) (by linarith [hd.2])
  unfold Dlo
  rw [Real.sq_sqrt hp]
  have hn : 2-3*muLo r ≠ 0 := by linarith [hd.2]
  apply (div_eq_iff hn).2
  unfold muLo
  have h1 : r^2+1 ≠ 0 := by positivity
  field_simp [h1]
  <;> ring

theorem hyperbolic_match_square (r : ℝ) (h : 1 < r) :
    Dhi (3*muHi r)^2 = r^2 := by
  have hd := hyperbolic_match_domain r h
  unfold Dhi
  rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  have hn : 3*muHi r-2 ≠ 0 := by linarith
  apply (div_eq_iff hn).2
  unfold muHi
  have h1 : r^2-1 ≠ 0 := by nlinarith
  field_simp [h1]
  <;> ring

theorem elliptic_match_value (r : ℝ) (h : 1 < r) : Dlo (3*muLo r)=r := by
  have hs := elliptic_match_square r h
  have hp : 0 ≤ Dlo (3*muLo r) := Real.sqrt_nonneg _
  nlinarith

theorem hyperbolic_match_value (r : ℝ) (h : 1 < r) : Dhi (3*muHi r)=r := by
  have hs := hyperbolic_match_square r h
  have hp : 0 ≤ Dhi (3*muHi r) := Real.sqrt_nonneg _
  nlinarith

theorem match_product (r : ℝ) (h : 1 < r) : muLo r*muHi r=4/9 := by
  have h1 : r^2-1 ≠ 0 := by nlinarith
  have h2 : r^2+1 ≠ 0 := by positivity
  unfold muLo muHi
  field_simp [h1,h2]
  <;> ring

theorem modular_match_values : muLo 2=2/5 ∧ muHi 2=10/9 := by
  norm_num [muLo,muHi]

theorem elliptic_match_unique (X r : ℝ) (hX : 0 < X) (hX' : X < 2)
    (hr : 1 < r) (he : Dlo X=r) : X=3*muLo r := by
  have hs : Dlo X^2=(2+X)/(2-X) := Real.sq_sqrt (by positivity)
  rw [he] at hs
  have hn : 2-X ≠ 0 := by linarith
  have h := (eq_div_iff hn).mp hs
  unfold muLo
  have h1 : 3*(r^2+1) ≠ 0 := by positivity
  rw [← mul_div_assoc]
  apply (eq_div_iff h1).2
  nlinarith only [h]

theorem hyperbolic_match_unique (X r : ℝ) (hX : 2 < X) (hr : 1 < r)
    (he : Dhi X=r) : X=3*muHi r := by
  have hs : Dhi X^2=(X+2)/(X-2) := Real.sq_sqrt (by positivity)
  rw [he] at hs
  have hn : X-2 ≠ 0 := by linarith
  have h := (eq_div_iff hn).mp hs
  unfold muHi
  have h1 : 3*(r^2-1) ≠ 0 := by nlinarith
  rw [← mul_div_assoc]
  apply (eq_div_iff h1).2
  nlinarith only [h]

theorem shear_match (r : ℝ) (h : 1 < r) :
    (3*muHi r)^2/4-1=chiR r := by
  have h1 : r^2-1 ≠ 0 := by nlinarith
  unfold muHi chiR
  field_simp [h1]
  <;> ring

theorem residual_two_shear : chiR 2 = 16/9 := by norm_num [chiR]

theorem residual_two_trace : 4/((5/2:ℝ)^2-4)=chiR 2 := by norm_num [chiR]

theorem residual_two_modular_value :
    256*(1+chiR 2+(chiR 2)^2)^3/((chiR 2)^2*(1+chiR 2)^2) =
      111284641/50625 := by norm_num [chiR]

def dirCal (area eig root : ℝ) :=
  Real.pi/root*Real.sqrt (area*eig/Real.pi)
def sphereCal (area eig : ℝ) :=
  Real.sqrt (area*eig/Real.pi)
def fourCal (area gap root : ℝ) :=
  Real.sqrt (Real.pi*area)/root*gap

theorem dirichlet_disk_calibration (root : ℝ) (hr : 0 < root) :
    dirCal Real.pi (root^2) root = Real.pi := by
  unfold dirCal
  have hp := Real.pi_ne_zero
  have he : Real.pi*root^2/Real.pi=root^2 := by field_simp [hp]
  rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  field_simp [hr.ne']

theorem dirichlet_homothety (area eig root k : ℝ) (hk : 0 < k) :
    dirCal (k^2*area) (eig/k^2) root = dirCal area eig root := by
  have he : (k^2*area)*(eig/k^2)=area*eig := by
    field_simp [hk.ne']
    <;> ring
  unfold dirCal
  rw [he]

theorem round_sphere_calibration : sphereCal Real.pi 8=Real.sqrt 8 := by
  unfold sphereCal
  congr 1
  field_simp [Real.pi_ne_zero]

theorem lower_sphere_calibration : sphereCal Real.pi 2=Real.sqrt 2 := by
  unfold sphereCal
  congr 1
  field_simp [Real.pi_ne_zero]

theorem reciprocal_moduli (P : ℝ) (hP : P ≠ 0) :
    (2*Complex.I/(P:ℂ))*(Complex.I*(P:ℂ)/2) = -1 := by
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast hP
  field_simp [hp]
  linear_combination 2*(P:ℂ)*Complex.I_sq

theorem fourier_homothety (area gap root k : ℝ) (ha : 0 ≤ area) (hk : 0 < k) :
    fourCal (k^2*area) (gap/k) root=fourCal area gap root := by
  unfold fourCal
  rw [show Real.pi*(k^2*area)=k^2*(Real.pi*area) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs,abs_of_pos hk]
  field_simp [hk.ne']
  <;> ring

theorem fourier_disk_calibration (root : ℝ) (hr : 0 < root) :
    fourCal Real.pi root root=Real.pi := by
  unfold fourCal
  rw [← pow_two,Real.sqrt_sq_eq_abs,abs_of_pos Real.pi_pos]
  field_simp [hr.ne']

theorem affine_stretch_squared_bound (a x y : ℝ) (ha : 1 ≤ a) :
    (x^2+y^2)/a^2 ≤ (x/a)^2+(a*y)^2 := by
  have hp : 0 < a^2 := by positivity
  apply (div_le_iff₀ hp).2
  rw [div_pow]
  have he : x^2/a^2*a^2=x^2 := by field_simp [hp.ne']
  rw [add_mul,he]
  have h2 : 1 ≤ a^2 := by nlinarith
  have h4 : 1 ≤ a^4 := by nlinarith [sq_nonneg (a^2-1)]
  nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h4)]

theorem affine_stretch_gap_exact (S : Set (ℝ × ℝ)) (gap a : ℝ)
    (ha : 1 ≤ a) (hg : 0 ≤ gap)
    (hmin : ∀ v ∈ S, gap^2 ≤ v.1^2+v.2^2)
    (hatt : (gap,0) ∈ S) :
    IsLeast ((fun v : ℝ × ℝ => (v.1/a)^2+(a*v.2)^2) '' S) (gap^2/a^2) := by
  have hp : 0 < a^2 := by positivity
  constructor
  · refine ⟨(gap,0),hatt,?_⟩
    simp [div_pow]
  · rintro b ⟨v,hv,rfl⟩
    exact (div_le_div_of_nonneg_right (hmin v hv) hp.le).trans
      (affine_stretch_squared_bound a v.1 v.2 ha)

theorem affine_stretch_target (base target : ℝ) (hb : 0 < base) (ht : 0 < target)
    (hle : target ≤ base) :
    0 ≤ Real.log (base/target) ∧ Real.exp (-Real.log (base/target))*base=target := by
  have hq : 0 < base/target := by positivity
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ ht).2 (by simpa using hle))
  · rw [Real.exp_neg,Real.exp_log hq]
    field_simp [hb.ne',ht.ne']

theorem polygon_excess_transfer (root n gap : ℝ) (hr : 0 < root) (hn : 0 < n)
    (h : |gap-root-root^3*Real.pi^6/(181440*n^6)| ≤ 4/n^8) :
    |Real.pi/root*gap-Real.pi-root^2*Real.pi^7/(181440*n^6)| ≤
      4*Real.pi/(root*n^8) := by
  have hp : 0 ≤ Real.pi/root := by positivity
  have he : Real.pi/root*(gap-root-root^3*Real.pi^6/(181440*n^6)) =
      Real.pi/root*gap-Real.pi-root^2*Real.pi^7/(181440*n^6) := by
    field_simp [hr.ne',hn.ne']
    <;> ring
  rw [← he,abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ Real.pi/root*(4/n^8) := mul_le_mul_of_nonneg_left h hp
    _ = _ := by
      field_simp [hr.ne',hn.ne']
      <;> ring
#print axioms elliptic_match_domain
#print axioms hyperbolic_match_domain
#print axioms elliptic_match_square
#print axioms hyperbolic_match_square
#print axioms elliptic_match_value
#print axioms hyperbolic_match_value
#print axioms match_product
#print axioms modular_match_values
#print axioms elliptic_match_unique
#print axioms hyperbolic_match_unique
#print axioms shear_match
#print axioms residual_two_shear
#print axioms residual_two_trace
#print axioms residual_two_modular_value
#print axioms dirichlet_disk_calibration
#print axioms dirichlet_homothety
#print axioms round_sphere_calibration
#print axioms lower_sphere_calibration
#print axioms reciprocal_moduli
#print axioms fourier_homothety
#print axioms fourier_disk_calibration
#print axioms affine_stretch_squared_bound
#print axioms affine_stretch_gap_exact
#print axioms affine_stretch_target
#print axioms polygon_excess_transfer
end Manuscript17.Dec16Calibrations
