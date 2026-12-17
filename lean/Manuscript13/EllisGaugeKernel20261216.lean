import Manuscript13.MagneticPathGauge20261129
import Manuscript13.EllisComplexGram20261128

/-! Gauge action on the actual complex Ellis integral kernel.
An exact phase changes the off-diagonal kernel, but preserves its
diagonal, modulus and finite Gram quadratic forms. -/
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Manuscript13.EllisGaugeKernel20261216
noncomputable section
open Manuscript13.MagneticPathGauge20261129
open Manuscript13.EllisComplexResolvent20261127 (H birmanSchwinger)
open Manuscript13.EllisBirman20261124 (bsKernel diagonal)
open Manuscript13.EllisComplexGram20261128 (weighted_integral_ae)

theorem phase_neg_mul (χ : ℝ → ℝ) (q x : ℝ) :
    phase χ (-q) x*phase χ q x=1 := by
  rw [← phase_comp,neg_add_cancel,phase_zero]

theorem phase_star (χ : ℝ → ℝ) (q x : ℝ) :
    star (phase χ q x) = phase χ (-q) x := by
  unfold phase
  rw [Complex.star_def,← Complex.exp_conj]
  push_cast
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  ring

def phaseLink (χ : ℝ → ℝ) (q u v : ℝ) : ℂ := phase χ q u*phase χ (-q) v

theorem phaseLink_diagonal (χ : ℝ → ℝ) (q u : ℝ) : phaseLink χ q u u=1 := by
  unfold phaseLink
  rw [mul_comm,phase_neg_mul]

theorem phaseLink_norm (χ : ℝ → ℝ) (q u v : ℝ) : ‖phaseLink χ q u v‖=1 := by
  simp [phaseLink,norm_mul,phase_norm]

theorem phaseLink_reverse (χ : ℝ → ℝ) (q u v : ℝ) :
    star (phaseLink χ q u v) = phaseLink χ q v u := by
  unfold phaseLink
  rw [star_mul,phase_star,phase_star,neg_neg,mul_comm]

theorem phaseLink_composition (χ : ℝ → ℝ) (q u v w : ℝ) :
    phaseLink χ q u v*phaseLink χ q v w=phaseLink χ q u w := by
  unfold phaseLink
  calc
    _ = phase χ q u*(phase χ (-q) v*phase χ q v)*phase χ (-q) w := by ring
    _ = _ := by rw [phase_neg_mul,mul_one]

theorem phaseLink_charge_add (χ : ℝ → ℝ) (p q u v : ℝ) :
    phaseLink χ (p+q) u v=phaseLink χ p u v*phaseLink χ q u v := by
  unfold phaseLink
  rw [show -(p+q)= -p+ -q by ring,phase_comp,phase_comp]
  ring

theorem phaseLink_endpoint_integral (χ γ : ℝ → ℝ) (q : ℝ)
    (hχ : ContDiff ℝ 1 χ) (hγ : ContDiff ℝ 1 γ) :
    phaseLink χ q (γ 1) (γ 0)=Complex.exp (Complex.I*((q*lineIntegral χ γ : ℝ):ℂ)) := by
  unfold phaseLink
  rw [← phase_path χ γ q hχ hγ, mul_assoc, mul_comm (phase χ q (γ 0)),phase_neg_mul,mul_one]

theorem phaseLink_add_constant (χ : ℝ → ℝ) (c q u v : ℝ) :
    phaseLink (fun x => χ x+c) q u v=phaseLink χ q u v := by
  unfold phaseLink phase
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

def magneticKernel (χ : ℝ → ℝ) (q a k u v : ℝ) : ℂ :=
  phaseLink χ q u v*(bsKernel a k u v : ℂ)

theorem magneticKernel_diagonal (χ : ℝ → ℝ) (q a k u : ℝ) :
    magneticKernel χ q a k u u=(bsKernel a k u u : ℂ) := by
  simp [magneticKernel,phaseLink_diagonal]

theorem magneticKernel_norm (χ : ℝ → ℝ) (q a k u v : ℝ) :
    ‖magneticKernel χ q a k u v‖=|bsKernel a k u v| := by
  rw [magneticKernel,norm_mul,phaseLink_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem magneticKernel_reverse (χ : ℝ → ℝ) (q a k u v : ℝ) :
    star (magneticKernel χ q a k u v)=magneticKernel χ q a k v u := by
  unfold magneticKernel
  rw [star_mul,phaseLink_reverse]
  rw [show star (↑(bsKernel a k u v) : ℂ) = (↑(bsKernel a k u v) : ℂ) from Complex.conj_ofReal _]
  have he : bsKernel a k u v = bsKernel a k v u := by
    unfold bsKernel
    rw [abs_sub_comm u v]
    ring
  rw [he,mul_comm]

theorem magneticKernel_zero_charge (χ : ℝ → ℝ) (a k u v : ℝ) :
    magneticKernel χ 0 a k u v=(bsKernel a k u v : ℂ) := by
  simp [magneticKernel,phaseLink,phase_zero]

theorem magneticKernel_charge_add (χ : ℝ → ℝ) (p q a k u v : ℝ) :
    magneticKernel χ (p+q) a k u v=phaseLink χ p u v*magneticKernel χ q a k u v := by
  simp only [magneticKernel,phaseLink_charge_add,mul_assoc]

theorem magneticKernel_constant_gauge (χ : ℝ → ℝ) (c q a k u v : ℝ) :
    magneticKernel (fun x => χ x+c) q a k u v=magneticKernel χ q a k u v := by
  simp only [magneticKernel,phaseLink_add_constant]

theorem magneticKernel_integrand (χ : ℝ → ℝ) (q a k u v : ℝ) (f : ℝ → ℂ) :
    magneticKernel χ q a k u v*f v =
      phase χ q u*((bsKernel a k u v : ℂ)*(phase χ (-q) v*f v)) := by
  unfold magneticKernel phaseLink
  ring

theorem magneticKernel_integral (χ : ℝ → ℝ) (q a k u : ℝ) (f : ℝ → ℂ) :
    (∫ v : ℝ, magneticKernel χ q a k u v*f v) =
      phase χ q u*(∫ v : ℝ, (bsKernel a k u v : ℂ)*(phase χ (-q) v*f v)) := by
  simp_rw [magneticKernel_integrand]
  rw [integral_const_mul]

def gaugedBirman (χ : ℝ → ℝ) (hχ : Continuous χ) (q a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    H →L[ℂ] H :=
  (gauge χ hχ q).comp ((birmanSchwinger a k ha hk).comp (gauge χ hχ (-q)))

theorem gaugedBirman_apply (χ : ℝ → ℝ) (hχ : Continuous χ) (q a k : ℝ) (ha : 0 < a) (hk : 0 < k) (f : H) :
    gaugedBirman χ hχ q a k ha hk f=gauge χ hχ q (birmanSchwinger a k ha hk (gauge χ hχ (-q) f)) := rfl

theorem gaugedBirman_intertwines (χ : ℝ → ℝ) (hχ : Continuous χ) (q a k : ℝ)
    (ha : 0 < a) (hk : 0 < k) (f : H) :
    gaugedBirman χ hχ q a k ha hk (gauge χ hχ q f)=gauge χ hχ q (birmanSchwinger a k ha hk f) := by
  rw [gaugedBirman_apply,gauge_inverse]

theorem gaugedBirman_norm_eq (χ : ℝ → ℝ) (hχ : Continuous χ) (q a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    ‖gaugedBirman χ hχ q a k ha hk‖=‖birmanSchwinger a k ha hk‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [gaugedBirman_apply,gauge_isometry]
    calc
      _ ≤ ‖birmanSchwinger a k ha hk‖*‖gauge χ hχ (-q) f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [gauge_isometry]
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    rw [← gauge_isometry χ hχ q (birmanSchwinger a k ha hk f),← gaugedBirman_intertwines]
    calc
      _ ≤ ‖gaugedBirman χ hχ q a k ha hk‖*‖gauge χ hχ q f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [gauge_isometry]

theorem gaugedBirman_eigen (χ : ℝ → ℝ) (hχ : Continuous χ) (q a k : ℝ)
    (ha : 0 < a) (hk : 0 < k) (f : H) (lam : ℂ) (h : birmanSchwinger a k ha hk f=lam • f) :
    gaugedBirman χ hχ q a k ha hk (gauge χ hχ q f)=lam • gauge χ hχ q f := by
  rw [gaugedBirman_intertwines,h,map_smul]

theorem magnetic_diagonal_integral (χ : ℝ → ℝ) (q a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    (∫ u : ℝ, (magneticKernel χ q a k u u).re)=Real.pi/(4*a*k) := by
  simp_rw [magneticKernel_diagonal,Complex.ofReal_re]
  exact Manuscript13.EllisBirman20261124.diagonal_mass a k ha hk

end
end Manuscript13.EllisGaugeKernel20261216
#print axioms Manuscript13.EllisGaugeKernel20261216.phase_neg_mul
#print axioms Manuscript13.EllisGaugeKernel20261216.phase_star
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_diagonal
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_norm
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_reverse
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_composition
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_charge_add
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_endpoint_integral
#print axioms Manuscript13.EllisGaugeKernel20261216.phaseLink_add_constant
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_diagonal
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_norm
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_reverse
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_zero_charge
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_charge_add
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_constant_gauge
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_integrand
#print axioms Manuscript13.EllisGaugeKernel20261216.magneticKernel_integral
#print axioms Manuscript13.EllisGaugeKernel20261216.gaugedBirman
#print axioms Manuscript13.EllisGaugeKernel20261216.gaugedBirman_apply
#print axioms Manuscript13.EllisGaugeKernel20261216.gaugedBirman_intertwines
#print axioms Manuscript13.EllisGaugeKernel20261216.gaugedBirman_norm_eq
#print axioms Manuscript13.EllisGaugeKernel20261216.gaugedBirman_eigen
#print axioms Manuscript13.EllisGaugeKernel20261216.magnetic_diagonal_integral
