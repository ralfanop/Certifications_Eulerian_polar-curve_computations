import Manuscript13.CostaNatarioMagnetic20261123

/-! M13 Proposition 4.6, 25 November CROSS_CONNECTIONS, TeX SHA256
4febb370e6329cae2c94e88f4171e652bdeed6616b976fa728f83259e7b275f9.
Coordinate-ring calculation of the full weighted divergence, not a manifold API.
The classical divergence expression and density identification are inputs.
-/
namespace Manuscript13.UltrastationaryKG20261217
open CostaNatario20261123
open scoped BigOperators
variable {R : Type*} [CommRing R]

def horizontal (dt dx : R →+ R) (A u : R) : R := dx u + A * dt u

theorem coframe_time (A v : Fin 3 → R) (t : R) :
    (t + ∑ i, A i * v i) - (∑ i, A i * v i) = t := by ring

/-- The actual metric quadratic form in coframe coordinates. -/
def metricForm (g : Fin 3 → Fin 3 → R) (A v : Fin 3 → R) (t : R) : R :=
  -(t - ∑ i, A i * v i)^2 + ∑ i, ∑ j, g i j * v i * v j

theorem metric_horizontal_frame (g : Fin 3 → Fin 3 → R) (A v : Fin 3 → R) (t : R) :
    metricForm g A v (t + ∑ i, A i * v i) =
      -t^2 + ∑ i, ∑ j, g i j * v i * v j := by
  unfold metricForm
  rw [coframe_time]

/-- Contraction of the inverse coframe metric on a covector. -/
def inverseForm (G : Fin 3 → Fin 3 → R) (A p : Fin 3 → R) (q : R) : R :=
  -q^2 + ∑ i, ∑ j, G i j * (p i + A i * q) * (p j + A j * q)

theorem inverse_time_component (G : Fin 3 → Fin 3 → R) (A : Fin 3 → R) (q : R) :
    inverseForm G A 0 q = -q^2 + ∑ i, ∑ j, G i j * (A i * q) * (A j * q) := by
  simp [inverseForm]

def weightedMagnetic (dx : Fin 3 → R →+ R) (A : Fin 3 → R)
    (W : Fin 3 → Fin 3 → R) (invDensity ζ u : R) : R :=
  invDensity * ∑ i, ∑ j,
    magneticCovDerivative (dx i) ζ (A i) (W i j * magneticCovDerivative (dx j) ζ (A j) u)

def box (dt : R →+ R) (dx : Fin 3 → R →+ R) (A : Fin 3 → R)
    (W : Fin 3 → Fin 3 → R) (invDensity u : R) : R :=
  -dt (dt u) + invDensity * ∑ i, ∑ j,
    horizontal dt (dx i) (A i) (W i j * horizontal dt (dx j) (A j) u)

/-- Horizontal lift on a separated mode; all spatial coefficient fields may vary. -/
theorem horizontal_mode (dt dx : R →+ R)
    (ht : ∀ x y : R, dt (x*y) = dt x*y + x*dt y)
    (hx : ∀ x y : R, dx (x*y) = dx x*y + x*dx y)
    (ζ A e u : R) (he : dt e = -ζ*e) (hex : dx e = 0) (hu : dt u = 0) :
    horizontal dt dx A (e*u) = e * magneticCovDerivative dx ζ A u := by
  simp only [horizontal, magneticCovDerivative, ht, hx, he, hex, hu]
  ring

theorem stationary_magnetic (dt dx : R →+ R)
    (ht : ∀ x y : R, dt (x*y) = dt x*y + x*dt y)
    (ζ A u : R) (hz : dt ζ = 0) (hA : dt A = 0) (hu : dt u = 0)
    (hcomm : dt (dx u) = dx (dt u)) :
    dt (magneticCovDerivative dx ζ A u) = 0 := by
  simp only [magneticCovDerivative, map_sub, ht, hz, hA, hu, hcomm, map_zero]
  ring

/-- Full weighted expression, including derivatives of W = sqrt(det γ) γⁱʲ.
For ζ = iω, -ζ² is ω². Stationarity and the commuting coordinate
derivatives are stated explicitly rather than postulating the conclusion. -/
theorem separated_KG (dt : R →+ R) (dx : Fin 3 → R →+ R)
    (ht : ∀ x y : R, dt (x*y) = dt x*y + x*dt y)
    (hx : ∀ i x y, dx i (x*y) = dx i x*y + x*dx i y)
    (A : Fin 3 → R) (W : Fin 3 → Fin 3 → R)
    (invDensity ζ e u massSquared : R)
    (he : dt e = -ζ*e) (hex : ∀ i, dx i e = 0)
    (hz : dt ζ = 0) (hu : dt u = 0)
    (hA : ∀ i, dt (A i) = 0) (hW : ∀ i j, dt (W i j) = 0)
    (hc : ∀ i, dt (dx i u) = dx i (dt u)) :
    box dt dx A W invDensity (e*u) - massSquared*(e*u) =
      e*(weightedMagnetic dx A W invDensity ζ u - ζ^2*u - massSquared*u) := by
  have htime : dt (dt (e*u)) = ζ^2*e*u := by
    have he1 : dt (e*u) = -(ζ*e*u) := by
      rw [ht, he, hu]
      ring
    rw [he1, map_neg, ht, ht, hz, he, hu] <;> ring
  have hterm (i j : Fin 3) :
      horizontal dt (dx i) (A i) (W i j * horizontal dt (dx j) (A j) (e*u)) =
      e * magneticCovDerivative (dx i) ζ (A i)
        (W i j * magneticCovDerivative (dx j) ζ (A j) u) := by
    rw [horizontal_mode dt (dx j) ht (hx j) ζ (A j) e u he (hex j) hu]
    rw [show W i j * (e * magneticCovDerivative (dx j) ζ (A j) u) =
      e * (W i j * magneticCovDerivative (dx j) ζ (A j) u) by ring]
    apply horizontal_mode dt (dx i) ht (hx i) ζ (A i) e _ he (hex i)
    rw [ht, hW i j, stationary_magnetic dt (dx j) ht ζ (A j) u hz (hA j) hu (hc j)]
    ring
  unfold box weightedMagnetic
  rw [htime]
  simp only [hterm, ← Finset.mul_sum]
  ring

/-- Gauge covariance of the full divergence, using the existing first-order
certificate twice rather than reproving it. -/
theorem weighted_gauge (dx : Fin 3 → R →+ R)
    (hx : ∀ i x y, dx i (x*y) = dx i x*y + x*dx i y)
    (A C : Fin 3 → R) (W : Fin 3 → Fin 3 → R)
    (invDensity ζ h u : R) (hh : ∀ i, dx i h = ζ*C i*h) :
    weightedMagnetic dx (fun i => A i+C i) W invDensity ζ (h*u) =
      h*weightedMagnetic dx A W invDensity ζ u := by
  have he (i j : Fin 3) :
      magneticCovDerivative (dx i) ζ (A i+C i)
        (W i j * magneticCovDerivative (dx j) ζ (A j+C j) (h*u)) =
      h * magneticCovDerivative (dx i) ζ (A i)
        (W i j * magneticCovDerivative (dx j) ζ (A j) u) := by
    rw [gauge_first_order (dx j) (hx j) ζ (A j) (C j) h u (hh j)]
    rw [show W i j * (h * magneticCovDerivative (dx j) ζ (A j) u) =
      h * (W i j * magneticCovDerivative (dx j) ζ (A j) u) by ring]
    exact gauge_first_order (dx i) (hx i) ζ (A i) (C i) h _ (hh i)
  unfold weightedMagnetic
  simp only [he, ← Finset.mul_sum]
  ring

theorem time_shift_coframe (dt dχ A : R) : (dt+dχ)-(A+dχ) = dt-A := by ring

#print axioms Manuscript13.UltrastationaryKG20261217.horizontal
#print axioms Manuscript13.UltrastationaryKG20261217.coframe_time
#print axioms Manuscript13.UltrastationaryKG20261217.metricForm
#print axioms Manuscript13.UltrastationaryKG20261217.metric_horizontal_frame
#print axioms Manuscript13.UltrastationaryKG20261217.inverseForm
#print axioms Manuscript13.UltrastationaryKG20261217.inverse_time_component
#print axioms Manuscript13.UltrastationaryKG20261217.weightedMagnetic
#print axioms Manuscript13.UltrastationaryKG20261217.box
#print axioms Manuscript13.UltrastationaryKG20261217.horizontal_mode
#print axioms Manuscript13.UltrastationaryKG20261217.stationary_magnetic
#print axioms Manuscript13.UltrastationaryKG20261217.separated_KG
#print axioms Manuscript13.UltrastationaryKG20261217.weighted_gauge
#print axioms Manuscript13.UltrastationaryKG20261217.time_shift_coframe
end Manuscript13.UltrastationaryKG20261217
