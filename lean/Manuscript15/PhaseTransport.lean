import Mathlib
/- M15 PHYSICS, 448 pages. Source 15.tex SHA-256
293af6c7bc7e63abac7734f9c7a8aedebd1e832ceba6967d92a3a8a0c12ef1a3
Section 9.10, pp. 150–154. Proposition 9.29, Corollary 9.30 and Proposition 9.32.
Differential identities over a commutative algebra and explicit kernel identities.
Free kernel and positivity inputs are separate from transport. No domain or global holonomy claim.
-/
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate ENNReal
noncomputable section
namespace PhaseTransport
section Differential
variable {R : Type*} [CommRing R]

def cov (D : R → R) (u a f : R) := D f - u * a * f

theorem firstOrder (D : R → R) (u a b e : R)
    (prod : ∀ f g, D (f*g) = D f*g + f*D g) (phase : D e = u*b*e) (f : R) :
    cov D u (a+b) (e*f) = e * cov D u a f := by
  unfold cov; rw [prod, phase]; ring

theorem curvature (D E : R → R) (u a b f : R)
    (pd : ∀ x y, D (x*y) = D x*y + x*D y)
    (pe : ∀ x y, E (x*y) = E x*y + x*E y)
    (sd : ∀ x y, D (x-y) = D x-D y) (se : ∀ x y, E (x-y) = E x-E y)
    (du : D u = 0) (eu : E u = 0) (mixed : D (E f) = E (D f)) :
    cov D u a (cov E u b f) - cov E u b (cov D u a f) = -u * (D b - E a) * f := by
  unfold cov
  simp only [sd, se, pd, pe, du, eu, mixed]
  ring

theorem obstruction [IsDomain R] (u e k : R) (hu : u ≠ 0) (he : e ≠ 0)
    (h : -u * k * e = 0) : k = 0 := by
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right he)).resolve_left (neg_ne_zero.mpr hu)

variable {ι : Type*} [Fintype ι]

def divergence (D : ι → R → R) (u : R) (a : ι → R) (B : ι → ι → R) (r f : R) :=
  r * ∑ i, cov (D i) u (a i) (∑ j, B i j * cov (D j) u (a j) f)

theorem transport (D : ι → R → R) (u : R) (a b : ι → R) (B : ι → ι → R) (r e f : R)
    (prod : ∀ i x y, D i (x*y) = D i x*y + x*D i y)
    (phase : ∀ i, D i e = u*b i*e) :
    divergence D u (a+b) B r (e*f) = e * divergence D u a B r f := by
  have inner (i : ι) : (∑ j, B i j * cov (D j) u ((a+b) j) (e*f)) =
      e * ∑ j, B i j * cov (D j) u (a j) f := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply, firstOrder _ _ _ _ _ (prod j) (phase j), mul_left_comm]
  unfold divergence
  rw [mul_left_comm e r]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner, Pi.add_apply, firstOrder _ _ _ _ _ (prod i) (phase i)]

def horizontal (D : ι → R → R) (T : R → R) (a : ι → R) (i : ι) (g : R) :=
  D i g + a i * T g

theorem separation (D : ι → R → R) (T : R → R) (a : ι → R) (B : ι → ι → R)
    (u w r m e f : R) (h : u^2 = -(w^2))
    (space : ∀ i g, D i (e*g) = e*D i g) (time : ∀ g, T (e*g) = e*(-u*g)) :
    -T (T (e*f)) + r * (∑ i, horizontal D T a i (∑ j, B i j * horizontal D T a j (e*f)))
      - m^2*(e*f) = e * (divergence D u a B r f + (w^2-m^2)*f) := by
  have hor (i : ι) (g : R) : horizontal D T a i (e*g) = e * cov (D i) u (a i) g := by
    unfold horizontal cov; rw [space, time]; ring
  have inner (i : ι) : (∑ j, B i j * horizontal D T a j (e*f)) =
      e * ∑ j, B i j * cov (D j) u (a j) f := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hor, mul_left_comm]
  have outer : (∑ i, horizontal D T a i (∑ j, B i j * horizontal D T a j (e*f))) =
      e * ∑ i, cov (D i) u (a i) (∑ j, B i j * cov (D j) u (a j) f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner, hor]
  rw [outer, time, time, show -u * (-u * f) = -(w^2) * f by rw [← h]; ring]
  unfold divergence; ring
end Differential

open Complex (I)
def phase (x : ℝ) := Complex.exp (x * I)

theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase; rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem shift (t s w : ℝ) : phase (-w*(t+s)) * phase (w*s) = phase (-w*t) := by
  rw [← phase_add]; congr 1; ring

def twist (x y : ℝ) (v : ℂ) := phase (x-y) * v

theorem hermitian (x y : ℝ) (v : ℂ) : conj (twist y x v) = twist x y (conj v) := by
  unfold twist
  rw [map_mul, phase_conj, neg_sub]

theorem diag (x : ℝ) : twist x x 1 = 1 := by simp [twist, phase]

def green (x y k r : ℝ) := twist x y (phase (k*r) / (4 * (Real.pi : ℂ) * r))

theorem incoming (x y k r : ℝ) : conj (green y x k r) = green x y (-k) r := by
  unfold green
  rw [hermitian, map_div₀, phase_conj, neg_mul, map_mul, map_mul, map_ofNat]
  simp

theorem jump (x y k r : ℝ) :
    (green x y k r - conj (green y x k r)) / (2*I) =
      twist x y ((Real.sin (k*r) : ℂ)/(4*(Real.pi:ℂ)*r)) := by
  rw [incoming]
  unfold green twist
  rw [neg_mul, Complex.ofReal_sin]
  unfold phase
  rw [Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  rw [div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero)]
  simp only [div_eq_mul_inv]
  ring

def density (x y k r : ℝ) := twist x y ((k:ℂ)/(4*Real.pi) * (Real.sinc (k*r) : ℂ))

theorem offDiagonal (x y : ℝ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (green x y k r - conj (green y x k r)) / (2*I) = density x y k r := by
  rw [jump]
  unfold density
  rw [Real.sinc_of_ne_zero (mul_pos hk hr).ne', Complex.ofReal_div, Complex.ofReal_mul]
  have hp := Real.pi_pos
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  congr 1
  field_simp [hkc, hrc] <;> ring

theorem normalized (x y r : ℝ) {k : ℝ} (hk : 0 < k) :
    (4 * (Real.pi:ℂ) / k) * density x y k r = twist x y (Real.sinc (k*r)) := by
  unfold density twist
  have hp := Real.pi_pos
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [hkc, hpc] <;> ring

theorem diagonalValue (x k : ℝ) : density x x k 0 = (k:ℂ)/(4*Real.pi) := by
  simp [density, twist, phase]

theorem continuousDensity (x y k : ℝ) : Continuous (density x y k) := by
  unfold density twist
  fun_prop

theorem quadratic {ι : Type*} [Fintype ι] (a : ι → ℝ) (c : ι → ℂ) (K : ι → ι → ℂ) :
    (∑ i, ∑ j, c i * conj (c j) * twist (a i) (a j) (K i j)) =
    ∑ i, ∑ j, (c i*phase (a i)) * conj (c j*phase (a j)) * K i j := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold twist
  rw [map_mul, phase_conj, sub_eq_add_neg, phase_add]; ring

theorem positive {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ι → ι → ℂ)
    (h : ∀ d : ι → ℂ, 0 ≤ (∑ i, ∑ j, d i * conj (d j) * K i j).re) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, c i * conj (c j) * twist (a i) (a j) (K i j)).re := by
  rw [quadratic]; exact h (fun i => c i * phase (a i))

end PhaseTransport

#print axioms PhaseTransport.firstOrder
#print axioms PhaseTransport.curvature
#print axioms PhaseTransport.obstruction
#print axioms PhaseTransport.transport
#print axioms PhaseTransport.separation
#print axioms PhaseTransport.phase_conj
#print axioms PhaseTransport.phase_add
#print axioms PhaseTransport.phase_norm
#print axioms PhaseTransport.shift
#print axioms PhaseTransport.hermitian
#print axioms PhaseTransport.diag
#print axioms PhaseTransport.incoming
#print axioms PhaseTransport.jump
#print axioms PhaseTransport.offDiagonal
#print axioms PhaseTransport.normalized
#print axioms PhaseTransport.diagonalValue
#print axioms PhaseTransport.continuousDensity
#print axioms PhaseTransport.quadratic
#print axioms PhaseTransport.positive
