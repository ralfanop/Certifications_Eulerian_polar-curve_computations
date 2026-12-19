import Manuscript13.EulerianMagneticApplications20261216

/-!
# Manuscript 13, Corollary 4.7: three-dimensional gauge-kernel algebra

Isolates the exact unitary phase-conjugation step on an arbitrary
coordinate type (including EuclideanSpace ℝ (Fin 3)).
The outgoing-resolvent kernel identity and limiting absorption remain
separate obligations, and are not claimed here.
-/
namespace Manuscript13.GaugeSpectralDensityBridge20261219
noncomputable section
variable {X : Type*}

/-- Kernel conjugation by a pointwise phase multiplier. -/
def twistKernel (u : X → ℂ) (K : X → X → ℂ) (x y : X) : ℂ :=
  u x * K x y * star (u y)

/-- Hermitian symmetry is invariant under phase conjugation. -/
theorem twistKernel_hermitian (u : X → ℂ) (K : X → X → ℂ)
    (hK : ∀ x y, K y x = star (K x y)) (x y : X) :
    twistKernel u K y x = star (twistKernel u K x y) := by
  simp only [twistKernel, hK, star_mul, star_star]
  ring

/-- Pointwise unitary kernel conjugation preserves the diagonal. -/
theorem twistKernel_diagonal (u : X → ℂ) (K : X → X → ℂ)
    (hu : ∀ x, star (u x) * u x = 1) (x : X) :
    twistKernel u K x x = K x x := by
  unfold twistKernel
  calc
    u x * K x x * star (u x) = (star (u x) * u x) * K x x := by ring
    _ = K x x := by rw [hu x]; ring

/-- Magnetic gauge phase on an arbitrary spatial coordinate type. -/
def coordinateGaugePhase (χ : X → ℝ) (ω : ℝ) (x : X) : ℂ :=
  Complex.exp (Complex.I * ((ω * χ x : ℝ) : ℂ))

theorem coordinateGaugePhase_unit (χ : X → ℝ) (ω : ℝ) (x : X) :
    star (coordinateGaugePhase χ ω x) * coordinateGaugePhase χ ω x = 1 := by
  have hn : ‖coordinateGaugePhase χ ω x‖ = 1 := by
    simp [coordinateGaugePhase, Complex.norm_exp, Complex.mul_re]
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

/-- The gauge-covariant kernel built from an arbitrary free kernel. -/
def gaugeSpectralKernel (χ : X → ℝ) (ω : ℝ) (K : X → X → ℂ) :
    X → X → ℂ := twistKernel (coordinateGaugePhase χ ω) K

theorem gaugeSpectralKernel_hermitian (χ : X → ℝ) (ω : ℝ)
    (K : X → X → ℂ) (hK : ∀ x y, K y x = star (K x y))
    (x y : X) :
    gaugeSpectralKernel χ ω K y x =
      star (gaugeSpectralKernel χ ω K x y) :=
  twistKernel_hermitian (coordinateGaugePhase χ ω) K hK x y

theorem gaugeSpectralKernel_diagonal (χ : X → ℝ) (ω : ℝ)
    (K : X → X → ℂ) (hK : ∀ x, K x x = 1) (x : X) :
    gaugeSpectralKernel χ ω K x x = 1 := by
  change twistKernel (coordinateGaugePhase χ ω) K x x = 1
  rw [twistKernel_diagonal (coordinateGaugePhase χ ω)
    K (coordinateGaugePhase_unit χ ω), hK]

end
end Manuscript13.GaugeSpectralDensityBridge20261219

#print axioms Manuscript13.GaugeSpectralDensityBridge20261219.twistKernel_hermitian
#print axioms Manuscript13.GaugeSpectralDensityBridge20261219.twistKernel_diagonal
#print axioms Manuscript13.GaugeSpectralDensityBridge20261219.coordinateGaugePhase_unit
#print axioms Manuscript13.GaugeSpectralDensityBridge20261219.gaugeSpectralKernel_hermitian
#print axioms Manuscript13.GaugeSpectralDensityBridge20261219.gaugeSpectralKernel_diagonal
