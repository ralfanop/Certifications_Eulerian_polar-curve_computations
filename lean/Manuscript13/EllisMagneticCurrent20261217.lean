import Manuscript13.EulerianMagneticApplications20261216
import Manuscript13.EllisFourier20261124
/-! Gauge-covariant current, residual and energy of the scalar Ellis potential. -/
open MeasureTheory Set
namespace Manuscript13.EllisMagneticCurrent20261217
noncomputable section
open Manuscript13.MagneticPathGauge20261129
open Manuscript13.EulerianMagneticApplications20261216
open Manuscript13.EllisFourier20261124 (potential)

def gaugeWave (χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := phase χ q x*f x
def shiftedPotential (A χ : ℝ → ℝ) (x : ℝ) : ℝ := A x+deriv χ x
def probabilityDensity (f : ℝ → ℂ) (x : ℝ) : ℝ := ‖f x‖^2
def covariantCurrent (A : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ :=
  (star (f x)*magneticDerivative A q f x).im
def ellisHamiltonian (a : ℝ) (A : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -magneticDerivative A q (magneticDerivative A q f) x+(potential a x:ℂ)*f x

theorem gaugeWave_inverse (χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) :
    gaugeWave χ (-q) (gaugeWave χ q f)=f := by
  funext x
  unfold gaugeWave
  rw [← mul_assoc,← phase_comp,neg_add_cancel,phase_zero,one_mul]

theorem gaugeWave_add_charge (χ : ℝ → ℝ) (p q : ℝ) (f : ℝ → ℂ) :
    gaugeWave χ (p+q) f=gaugeWave χ p (gaugeWave χ q f) := by
  funext x
  unfold gaugeWave
  rw [phase_comp,mul_assoc]

theorem gaugeWave_modulus (χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ‖gaugeWave χ q f x‖=‖f x‖ := by
  simp only [gaugeWave,norm_mul,phase_norm,one_mul]

theorem density_gauge (χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    probabilityDensity (gaugeWave χ q f) x=probabilityDensity f x := by
  unfold probabilityDensity
  rw [gaugeWave_modulus]

theorem phase_unit_product (χ : ℝ → ℝ) (q x : ℝ) :
    star (phase χ q x)*phase χ q x=1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]
  norm_num

theorem gaugeWave_pair (χ : ℝ → ℝ) (q : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    star (gaugeWave χ q f x)*gaugeWave χ q g x=star (f x)*g x := by
  unfold gaugeWave
  rw [star_mul]
  calc
    _ = (star (phase χ q x)*phase χ q x)*(star (f x)*g x) := by ring
    _ = _ := by rw [phase_unit_product,one_mul]

theorem magneticDerivative_wave (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    magneticDerivative (shiftedPotential A χ) q (gaugeWave χ q f) x=
      gaugeWave χ q (magneticDerivative A q f) x :=
  magnetic_gauge_at A χ q f x hχ hf

theorem current_gauge (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    covariantCurrent (shiftedPotential A χ) q (gaugeWave χ q f) x=
      covariantCurrent A q f x := by
  unfold covariantCurrent
  rw [magneticDerivative_wave A χ q f x hχ hf,gaugeWave_pair]

theorem current_gauge_integral (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (S : Set ℝ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) :
    (∫ x in S, covariantCurrent (shiftedPotential A χ) q (gaugeWave χ q f) x)=
      ∫ x in S, covariantCurrent A q f x := by
  simp_rw [current_gauge A χ q f _ (hχ _) (hf _)]

theorem current_explicit (A : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    covariantCurrent A q f x=(star (f x)*deriv f x).im-q*A x*probabilityDensity f x := by
  unfold covariantCurrent magneticDerivative probabilityDensity
  rw [mul_sub,Complex.sub_im]
  have h : star (f x)*(Complex.I*((q*A x:ℝ):ℂ)*f x)=
      Complex.I*((q*A x:ℝ):ℂ)*(f x*star (f x)) := by ring
  rw [h]
  have he : f x*star (f x)=(‖f x‖^2:ℝ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he]
  simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero,zero_add]

theorem current_zero_charge (A : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    covariantCurrent A 0 f x=(star (f x)*deriv f x).im := by
  rw [current_explicit]
  ring

theorem current_charge_difference (A : ℝ → ℝ) (p q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    covariantCurrent A p f x-covariantCurrent A q f x=
      (q-p)*A x*probabilityDensity f x := by
  rw [current_explicit,current_explicit]
  ring

theorem hamiltonian_gauge (a : ℝ) (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f)
    (hDf : Differentiable ℝ (magneticDerivative A q f)) :
    ellisHamiltonian a (shiftedPotential A χ) q (gaugeWave χ q f) x=
      gaugeWave χ q (ellisHamiltonian a A q f) x := by
  unfold ellisHamiltonian gaugeWave shiftedPotential
  rw [magnetic_gauge_second_order A χ q f hχ hf hDf x]
  ring

theorem eigen_equation_gauge (a : ℝ) (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (lam : ℂ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f)
    (hDf : Differentiable ℝ (magneticDerivative A q f))
    (he : ∀ x, ellisHamiltonian a A q f x=lam*f x) (x : ℝ) :
    ellisHamiltonian a (shiftedPotential A χ) q (gaugeWave χ q f) x=
      lam*gaugeWave χ q f x := by
  rw [hamiltonian_gauge a A χ q f x hχ hf hDf]
  unfold gaugeWave
  rw [he]
  ring

theorem residual_gauge (a : ℝ) (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (lam : ℂ) (x : ℝ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f)
    (hDf : Differentiable ℝ (magneticDerivative A q f)) :
    ellisHamiltonian a (shiftedPotential A χ) q (gaugeWave χ q f) x-lam*gaugeWave χ q f x=
      phase χ q x*(ellisHamiltonian a A q f x-lam*f x) := by
  rw [hamiltonian_gauge a A χ q f x hχ hf hDf]
  unfold gaugeWave
  ring

theorem residual_norm_gauge (a : ℝ) (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (lam : ℂ) (x : ℝ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f)
    (hDf : Differentiable ℝ (magneticDerivative A q f)) :
    ‖ellisHamiltonian a (shiftedPotential A χ) q (gaugeWave χ q f) x-lam*gaugeWave χ q f x‖=
      ‖ellisHamiltonian a A q f x-lam*f x‖ := by
  rw [residual_gauge a A χ q f lam x hχ hf hDf,norm_mul,phase_norm,one_mul]

theorem potential_energy_gauge (a : ℝ) (χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (S : Set ℝ) :
    (∫ x in S, potential a x*probabilityDensity (gaugeWave χ q f) x)=
      ∫ x in S, potential a x*probabilityDensity f x := by
  simp_rw [density_gauge]

theorem total_energy_gauge (a : ℝ) (A χ : ℝ → ℝ) (q : ℝ) (f : ℝ → ℂ) (S : Set ℝ)
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) :
    (∫ x in S, ‖magneticDerivative (shiftedPotential A χ) q (gaugeWave χ q f) x‖^2+
      potential a x*probabilityDensity (gaugeWave χ q f) x)=
    ∫ x in S, ‖magneticDerivative A q f x‖^2+potential a x*probabilityDensity f x := by
  apply integral_congr_ae
  filter_upwards [] with x
  rw [magneticDerivative_wave A χ q f x (hχ x) (hf x),gaugeWave_modulus,density_gauge]

theorem pure_gauge_current (χ : ℝ → ℝ) (q x : ℝ) (hχ : DifferentiableAt ℝ χ x) :
    covariantCurrent (deriv χ) q (phase χ q) x=0 := by
  unfold covariantCurrent
  rw [magnetic_exact_potential χ q x hχ,mul_zero,Complex.zero_im]

theorem pure_gauge_hamiltonian (a : ℝ) (χ : ℝ → ℝ) (q x : ℝ) (hχ : Differentiable ℝ χ) :
    ellisHamiltonian a (deriv χ) q (phase χ q) x=(potential a x:ℂ)*phase χ q x := by
  unfold ellisHamiltonian
  have he : magneticDerivative (deriv χ) q (phase χ q)=fun _=>0 := by
    funext t
    exact magnetic_exact_potential χ q t (hχ t)
  rw [he]
  simp [magneticDerivative]
end
end Manuscript13.EllisMagneticCurrent20261217
#print axioms Manuscript13.EllisMagneticCurrent20261217.gaugeWave
#print axioms Manuscript13.EllisMagneticCurrent20261217.shiftedPotential
#print axioms Manuscript13.EllisMagneticCurrent20261217.probabilityDensity
#print axioms Manuscript13.EllisMagneticCurrent20261217.covariantCurrent
#print axioms Manuscript13.EllisMagneticCurrent20261217.ellisHamiltonian
#print axioms Manuscript13.EllisMagneticCurrent20261217.gaugeWave_inverse
#print axioms Manuscript13.EllisMagneticCurrent20261217.gaugeWave_add_charge
#print axioms Manuscript13.EllisMagneticCurrent20261217.gaugeWave_modulus
#print axioms Manuscript13.EllisMagneticCurrent20261217.density_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.phase_unit_product
#print axioms Manuscript13.EllisMagneticCurrent20261217.gaugeWave_pair
#print axioms Manuscript13.EllisMagneticCurrent20261217.magneticDerivative_wave
#print axioms Manuscript13.EllisMagneticCurrent20261217.current_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.current_gauge_integral
#print axioms Manuscript13.EllisMagneticCurrent20261217.current_explicit
#print axioms Manuscript13.EllisMagneticCurrent20261217.current_zero_charge
#print axioms Manuscript13.EllisMagneticCurrent20261217.current_charge_difference
#print axioms Manuscript13.EllisMagneticCurrent20261217.hamiltonian_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.eigen_equation_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.residual_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.residual_norm_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.potential_energy_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.total_energy_gauge
#print axioms Manuscript13.EllisMagneticCurrent20261217.pure_gauge_current
#print axioms Manuscript13.EllisMagneticCurrent20261217.pure_gauge_hamiltonian
