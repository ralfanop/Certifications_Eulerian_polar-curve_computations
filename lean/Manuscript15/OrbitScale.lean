import Manuscript15.EllipticRay
import Manuscript15.EllisSection20Overlap
/- M15 PHYSICS v3, 448 pp. SHA-256 of 15.tex
ca4748c86d82851fc2b032d4da920acffc68d3c133584c277bd497e30ba1305d
Prop. 19.1 and Cor. 19.2 (1783–1789). The cited binary quartic formula for Z is an explicit input.
The physical overlap and the amplitude limit are derived without that input.
-/
open MeasureTheory Filter Set Topology Real
noncomputable section
namespace OrbitScale
open EllipticRay

def cm : ℝ := √(5/2)
def overlap (a : ℝ) (p : ℝ → ℝ) := (1/a) * ∫ y in Ioi 0, √(√(p y))
variable {a b c : ℝ} {p : ℝ → ℝ}

theorem cm_factor : √((2/5)*π) = √π / cm := by
  unfold cm
  rw [← Real.sqrt_div pi_pos.le]
  congr 1; ring

theorem reciprocal_factor : √(5/(2*π)) = cm / √π := by
  unfold cm
  rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5/2)]
  congr 1; ring

theorem reciprocal_pair : √((2/5)*π) * √(5/(2*π)) = 1 := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (2/5:ℝ)*π)]
  have he : (2/5:ℝ)*π*(5/(2*π)) = 1 := by field_simp
  rw [he, Real.sqrt_one]

theorem root_formula (hc : 0 < c) {x y : ℝ}
    (hy : y = (c^2 / ((1+x^2)*(c^2+x^2)))^2) : √(√y) = c * Q c x := by
  rw [hy, Real.sqrt_sq (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hc.le]
  unfold Q; ring

theorem overlap_period (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2)
    (hp : ∀ x, p (a*x) = (c^2 / ((1+x^2)*(c^2+x^2)))^2) :
    overlap a p = c * K b := by
  have hs := integral_comp_mul_left_Ioi (fun y => √(√(p y))) 0 ha
  rw [mul_zero, smul_eq_mul] at hs
  unfold overlap
  rw [one_div, ← hs]
  simp_rw [fun x => root_formula hc (hp x)]
  rw [integral_const_mul, ray_period hc h]

theorem overlap_amplitude (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2)
    (hp : ∀ x, p (a*x) = (c^2 / ((1+x^2)*(c^2+x^2)))^2) :
    Tendsto (orbit b c) atTop (𝓝 ((b/c)*overlap a p)) := by
  rw [overlap_period ha hc h hp, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  exact orbit_limit hc h

theorem overlap_normalization (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2)
    (hp : ∀ x, p (a*x) = (c^2 / ((1+x^2)*(c^2+x^2)))^2)
    {Z : ℝ} (hz : Z = √(5/(2*π)) * K b) :
    overlap a p = √((2/5)*π) * c * Z ∧ overlap a p = √π / cm * c * Z := by
  rw [overlap_period ha hc h hp, hz, ← cm_factor]
  have e := congrArg (fun r : ℝ => r * c * K b) reciprocal_pair
  constructor <;> linarith

theorem amplitude_normalization (hb : 0 < b) (hc : 0 < c) (h : c^2 = 1-b^2)
    {A Z : ℝ} (hl : Tendsto (orbit b c) atTop (𝓝 A)) (hz : Z = √(5/(2*π)) * K b) :
    Z = √(5/(2*π)) * (A/b) ∧ Z = cm / √π * (A/b) := by
  have he := tendsto_nhds_unique hl (orbit_limit hc h)
  rw [he, mul_div_cancel_left₀ _ hb.ne', ← reciprocal_factor, hz]
  exact ⟨rfl,rfl⟩

open Manuscript15.EllisSection20Overlap

def potentials (a c y : ℝ) := normalizedV a y * normalizedV (a*c) y

theorem physical_product (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    potentials a c (a*x) = (c^2 / ((1+x^2)*(c^2+x^2)))^2 := by
  exact product_eq_overlapRootSq_square a c x ha.ne' hc.ne'

theorem physical_period (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2) :
    overlap a (potentials a c) = c * K b :=
  overlap_period ha hc h (physical_product ha hc)

theorem physical_amplitude (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2) :
    Tendsto (orbit b c) atTop (𝓝 ((b/c)*overlap a (potentials a c))) :=
  overlap_amplitude ha hc h (physical_product ha hc)

theorem physical_deriv (ha : 0 < a) (hc : 0 < c) (b x : ℝ) :
    HasDerivAt (orbit b c) ((b/c)*√(√(potentials a c (a*x)))) x := by
  rw [root_formula hc (physical_product ha hc x), ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  exact orbit_deriv b hc x

end OrbitScale

#print axioms OrbitScale.cm_factor
#print axioms OrbitScale.reciprocal_factor
#print axioms OrbitScale.reciprocal_pair
#print axioms OrbitScale.root_formula
#print axioms OrbitScale.overlap_period
#print axioms OrbitScale.overlap_amplitude
#print axioms OrbitScale.overlap_normalization
#print axioms OrbitScale.amplitude_normalization
#print axioms OrbitScale.physical_product
#print axioms OrbitScale.physical_period
#print axioms OrbitScale.physical_amplitude
#print axioms OrbitScale.physical_deriv
