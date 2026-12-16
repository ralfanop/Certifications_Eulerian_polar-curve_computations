import Mathlib

/-! Manuscript 17, 16 Dec 2026, Prop. m17-hopf-ratio and Thm. m17-hopf-transport.
The Hopf spherical spectrum and Legendre differential expression are inputs
from M15 and the classical literature. This module verifies the manuscript's
finite cutoff and coordinate transport consequences, not those inputs. -/
noncomputable section
namespace Manuscript17.Dec16Hopf
open Finset Real
def invEig (l : ℕ) : ℝ := 1 / (4 * (l+1 : ℝ) * (l+2 : ℝ))
def fullTerm (l : ℕ) : ℝ := (2*(l:ℝ)+3) * invEig l ^ 2
def zonalTerm (l : ℕ) : ℝ := invEig l ^ 2
def cutoffSq (N : ℕ) : ℝ := (∑ l ∈ range N, fullTerm l)
def ratioSq (N : ℕ) : ℝ := 64 * cutoffSq N

theorem inverse_eigenvalue_positive (l : ℕ) : 0 < invEig l := by
  unfold invEig
  positivity

theorem inverse_eigenvalue_first : invEig 0 = 1/8 := by
  norm_num [invEig]

theorem inverse_eigenvalue_le_first (l : ℕ) : invEig l ≤ invEig 0 := by
  rw [inverse_eigenvalue_first]
  unfold invEig
  have hp : 0 < 4*(l+1:ℝ)*(l+2:ℝ) := by positivity
  apply (div_le_iff₀ hp).2
  nlinarith [show 0 ≤ (l:ℝ) by positivity, sq_nonneg (l:ℝ)]

theorem inverse_eigenvalue_strict_step (l : ℕ) : invEig (l+1) < invEig l := by
  unfold invEig
  push_cast
  have hp : 0 < 4*((l:ℝ)+1)*((l:ℝ)+2) := by positivity
  have hq : 0 < 4*((l:ℝ)+1+1)*((l:ℝ)+1+2) := by positivity
  apply (div_lt_div_iff₀ hq hp).2
  nlinarith [show 0 ≤ (l:ℝ) by positivity]

theorem full_term_telescope (l : ℕ) :
    fullTerm l = (1/((l:ℝ)+1)^2 - 1/((l:ℝ)+2)^2)/16 := by
  unfold fullTerm invEig
  have h1 : (l:ℝ)+1 ≠ 0 := by positivity
  have h2 : (l:ℝ)+2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem finite_hs_square (N : ℕ) :
    cutoffSq N = (1-1/((N:ℝ)+1)^2)/16 := by
  induction N with
  | zero => norm_num [cutoffSq]
  | succ n ih =>
    unfold cutoffSq at *
    rw [sum_range_succ, ih, full_term_telescope]
    push_cast
    ring

theorem finite_ratio_square (N : ℕ) : ratioSq N = 4*(1-1/((N:ℝ)+1)^2) := by
  rw [ratioSq, finite_hs_square]
  ring

theorem finite_ratio_lower (N : ℕ) (hN : 1 ≤ N) : 1 < ratioSq N := by
  rw [finite_ratio_square]
  have h : (2:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (show 2 ≤ N+1 by omega)
  have hp : 0 < ((N:ℝ)+1)^2 := by positivity
  have hb : 1/((N:ℝ)+1)^2 ≤ 1/4 := by
    apply (div_le_iff₀ hp).2
    nlinarith [sq_nonneg ((N:ℝ)-1)]
  linarith

theorem finite_ratio_upper (N : ℕ) : ratioSq N < 4 := by
  rw [finite_ratio_square]
  have : 0 < 1/((N:ℝ)+1)^2 := by positivity
  linarith

theorem finite_ratio_strict_step (N : ℕ) : ratioSq N < ratioSq (N+1) := by
  unfold ratioSq cutoffSq
  rw [sum_range_succ]
  have : 0 < fullTerm N := by
    unfold fullTerm
    have h := inverse_eigenvalue_positive N
    positivity
  linarith

theorem finite_ratio_radical (N : ℕ) :
    Real.sqrt (ratioSq N) = 2*Real.sqrt (1-1/((N:ℝ)+1)^2) := by
  rw [finite_ratio_square, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

theorem cutoff_deficit_identity (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    (2-2*Real.sqrt (1-a))*(1+Real.sqrt (1-a)) = 2*a := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hb)
  nlinarith

theorem zonal_partial_fraction (l : ℕ) :
    16*zonalTerm l =
      1/((l:ℝ)+1)^2 + 1/((l:ℝ)+2)^2 -
      2*(1/((l:ℝ)+1)-1/((l:ℝ)+2)) := by
  unfold zonalTerm invEig
  have h1 : (l:ℝ)+1 ≠ 0 := by positivity
  have h2 : (l:ℝ)+2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem zonal_finite_telescope (N : ℕ) :
    ∑ l ∈ range N, (1/((l:ℝ)+1)-1/((l:ℝ)+2)) =
      1-1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem zonal_ratio_sq_from_basel (S : ℝ) (hS : S = Real.pi^2/6) :
    4*(2*S-3) = 4*(Real.pi^2/3-3) := by rw [hS]; ring

def height (θ : ℝ) := 1-2*θ/Real.pi
def angle (q : ℝ) := Real.pi*(1-q)/2
def p (θ : ℝ) := θ*(Real.pi-θ)

theorem height_angle_inverse (q : ℝ) : height (angle q) = q := by
  unfold height angle
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem angle_height_inverse (θ : ℝ) : angle (height θ) = θ := by
  unfold angle height
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem height_range (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    -1 ≤ height θ ∧ height θ ≤ 1 := by
  unfold height
  have h := Real.pi_pos
  have h1 : 2*θ/Real.pi ≤ 2 := (div_le_iff₀ h).2 (by linarith)
  have h2 : 0 ≤ 2*θ/Real.pi := by positivity
  constructor <;> linarith

theorem angle_range (q : ℝ) (h0 : -1 ≤ q) (h1 : q ≤ 1) :
    0 ≤ angle q ∧ angle q ≤ Real.pi := by
  unfold angle
  have hp := Real.pi_pos
  constructor
  · exact div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h1)) (by norm_num)
  · nlinarith [mul_nonneg hp.le (show 0 ≤ q+1 by linarith)]

theorem legendre_coefficient_transport (θ : ℝ) :
    1-height θ^2 = 4*p θ/Real.pi^2 := by
  unfold height p
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem azimuthal_coefficient_transport (θ m : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    4*m^2/(1-height θ^2) = Real.pi^2*m^2/p θ := by
  rw [legendre_coefficient_transport]
  have hp : 0 < p θ := mul_pos h0 (sub_pos.mpr hπ)
  have hpn := hp.ne'
  field_simp [Real.pi_ne_zero, hpn]
  <;> ring

theorem legendre_principal_coefficient (θ : ℝ) :
    (Real.pi/2)^2*(1-height θ^2) = p θ := by
  rw [legendre_coefficient_transport]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem legendre_first_order_coefficient (θ : ℝ) :
    Real.pi * height θ = Real.pi-2*θ := by
  unfold height
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem differential_transport_jet (θ v₁ v₂ : ℝ) :
    -4*((1-height θ^2)*(Real.pi/2)^2*v₂ + Real.pi*height θ*v₁) =
      -4*(p θ*v₂+(Real.pi-2*θ)*v₁) := by
  rw [← mul_assoc (1-height θ^2), mul_comm (1-height θ^2) ((Real.pi/2)^2),
      legendre_principal_coefficient, legendre_first_order_coefficient]

theorem differential_commutator_jet (θ g g₁ g₂ v v₁ v₂ : ℝ) :
    -4*(p θ*(g₂*v+2*g₁*v₁+g*v₂)+(Real.pi-2*θ)*(g₁*v+g*v₁))
      - g*(-4*(p θ*v₂+(Real.pi-2*θ)*v₁)) =
    -4*((p θ*g₂+(Real.pi-2*θ)*g₁)*v+2*p θ*g₁*v₁) := by ring
#print axioms inverse_eigenvalue_positive
#print axioms inverse_eigenvalue_first
#print axioms inverse_eigenvalue_le_first
#print axioms inverse_eigenvalue_strict_step
#print axioms full_term_telescope
#print axioms finite_hs_square
#print axioms finite_ratio_square
#print axioms finite_ratio_lower
#print axioms finite_ratio_upper
#print axioms finite_ratio_strict_step
#print axioms finite_ratio_radical
#print axioms cutoff_deficit_identity
#print axioms zonal_partial_fraction
#print axioms zonal_finite_telescope
#print axioms zonal_ratio_sq_from_basel
#print axioms height_angle_inverse
#print axioms angle_height_inverse
#print axioms height_range
#print axioms angle_range
#print axioms legendre_coefficient_transport
#print axioms azimuthal_coefficient_transport
#print axioms legendre_principal_coefficient
#print axioms legendre_first_order_coefficient
#print axioms differential_transport_jet
#print axioms differential_commutator_jet
end Manuscript17.Dec16Hopf
