import Mathlib

noncomputable section
namespace Manuscript15.ReviewV4

-- independent-proof momentum-cancellation
-- M15v4|eq|1432|315|eq:grav-regular-mom|-|eq1432|The canonical shift removes the singular contribution on H nonzero and leaves twice the regular kinetic weight times velocity.
theorem eq1432 (a m d z H Q F v : ℝ) (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (hz : 0 ≤ z) (hh : H ≠ 0) (hq : Q ≠ 0) :
    let B := d+9*z
    let ψ := -3*z/(Q*B)*(F+3*H/m*v)
    let A := -(m*a^2*B)/(2*d)
    let b := 3*z*m/(d*H)
    v/(m*a^2)+Q*ψ/(H*a^2)-b*F/(2*A)=d*v/(m*a^2*B) ∧
      d*v/(m*a^2*B)=2*(d/(2*m*a^2*B))*v := by
  dsimp only
  have hp : 0 < d+9*z := by positivity
  generalize he : d+9*z = D at hp ⊢
  constructor
  · field_simp <;> rw [← he] <;> ring
  · field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1432
-- end-independent-proof

-- independent-proof symplectic-shift
theorem fluxShiftSymplecticV4 (u v p q c : ℝ) :
    u*(q-c*v)-v*(p-c*u)=u*q-v*p ∧ (p-c*u)+c*u=p := by
  constructor <;> ring

#print axioms Manuscript15.ReviewV4.fluxShiftSymplecticV4
-- end-independent-proof

-- independent-proof phase-square
-- M15v4|eq|1433|315|eq:grav-regular-phase-density|-|eq1433|Complete the square and recover the configuration density at the unique stationary momentum.
theorem eq1433 (K V F v P : ℝ) (hk : 0 < K) :
    P*v-P^2/(4*K)+V*F^2=K*v^2+V*F^2-(P-2*K*v)^2/(4*K) ∧
    (P*v-P^2/(4*K)+V*F^2=K*v^2+V*F^2 ↔ P=2*K*v) := by
  have h : P*v-P^2/(4*K)+V*F^2=K*v^2+V*F^2-(P-2*K*v)^2/(4*K) := by field_simp <;> ring
  refine ⟨h,?_⟩
  rw [h,sub_eq_self,div_eq_zero_iff]
  simp [show (4:ℝ)*K ≠ 0 by positivity,sq_eq_zero_iff,sub_eq_zero]

#print axioms Manuscript15.ReviewV4.eq1433
-- end-independent-proof

-- independent-proof phase-stationary
theorem phaseStationarityV4 (P v K c : ℝ) (hk : 0 < K) :
    deriv (fun p : ℝ => p*v-p^2/(4*K)+c) P=0 ↔ P=2*K*v := by
  have h : HasDerivAt (fun p : ℝ => p*v-p^2/(4*K)+c) (v-2*P/(4*K)) P := by
    convert (((hasDerivAt_id' P).mul_const v).sub (((hasDerivAt_id' P).pow 2).div_const (4*K))).add_const c using 1 <;> ring
  rw [h.deriv,sub_eq_zero,eq_div_iff (by positivity : (4:ℝ)*K ≠ 0)]
  constructor <;> intro e <;> linarith only [e]

#print axioms Manuscript15.ReviewV4.phaseStationarityV4
-- end-independent-proof

-- independent-proof flux-boundary
-- M15v4|eq|1430|314|eq:grav-regular-boundary|-|eq1430|Combine the primitive terms and evaluate at a turning point without division by the conformal Hubble rate.
theorem eq1430 (Q H a z m d p v : ℝ) :
    let J := -Q^2*H/(2*a^2)*(3*p^2/z+27*z*v^2/(m^2*(d+9*z)))
    J= -3*Q^2*H*p^2/(2*a^2*z)-27*Q^2*H*z*v^2/(2*a^2*m^2*(d+9*z)) ∧ (H=0 → J=0) := by
  dsimp only
  constructor
  · simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  · intro h; rw [h]; ring

#print axioms Manuscript15.ReviewV4.eq1430
-- end-independent-proof

-- independent-proof homogeneous-gauge
-- M15v4|eq|1435|316|eq:grav-regular-homogeneous-constraint|-|eq1435|Substitution of alpha equal to H times the gauge parameter yields the regular lapse away from a zero and forces alpha zero at a simple turn.
theorem eq1435 (H D α v A : ℝ) (hc : H*v+H^2*(α-A)-D*α=0) :
    (H=0 → D ≠ 0 → α=0) ∧ (∀ T U : ℝ, H ≠ 0 → α=H*T → v=D*T+H*U → A=H*T+U) := by
  constructor
  · intro h hd
    rw [h] at hc
    exact (mul_eq_zero.mp (show D*α=0 by linarith only [hc])).resolve_left hd
  · intro T U h he hv
    rw [he,hv] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    linarith only [hc]

#print axioms Manuscript15.ReviewV4.eq1435
-- end-independent-proof

-- independent-proof gaussian-integral
-- M15v4|eq|1434|315|eq:grav-regular-gaussian|-|eq1434|Evaluate the real Gaussian on a positive time slice with the scale factor retained.
theorem eq1434 (K δ : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    (∫ r : ℝ, 1 / Real.exp (δ*r^2/(4*K))) = Real.sqrt (4*Real.pi*K/δ) := by
  have h : (fun r : ℝ => 1 / Real.exp (δ*r^2/(4*K))) =
      (fun r : ℝ => Real.exp (-(δ/(4*K))*r^2)) := by
    funext r
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  rw [h, integral_gaussian]
  congr 1
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1434
-- end-independent-proof

-- independent-proof imaginary-contour
theorem contourShiftV4 (K v R c : ℂ) (hk : K ≠ 0) :
    let p := 2*K*v + Complex.I*R
    p*v-p^2/(4*K)+c=K*v^2+c+R^2/(4*K) := by
  dsimp only
  have h : (Complex.I*R)^2 = -R^2 := by rw [mul_pow,Complex.I_sq]; ring
  rw [add_sq,h]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.contourShiftV4
-- end-independent-proof

-- independent-proof fourier-second-derivative
-- M15v4|eq|1437|317|eq:grav-homogeneous-spectrum|-|eq1437|Compute the shifted second derivative on each cosine mode. No completeness claim.
theorem eq1437 (P x : ℝ) (n : ℤ) (hp : 0 < P) :
    let w := 2*Real.pi*(n:ℝ)/P;
    -deriv (deriv (fun t : ℝ => Real.cos (w*t))) x - 4*Real.cos (w*x) =
      4*(Real.pi^2*(n:ℝ)^2/P^2-1)*Real.cos (w*x) := by
  intro w
  have h : deriv (fun t : ℝ => Real.cos (w*t)) = fun t => -Real.sin (w*t)*w := by
    funext t
    simpa only [mul_one, Function.comp_def] using ((Real.hasDerivAt_cos (w*t)).comp t ((hasDerivAt_id' t).const_mul w)).deriv
  have g : deriv (fun t : ℝ => -Real.sin (w*t)*w) x = -(Real.cos (w*x)*w)*w := by
    simpa only [mul_one, Function.comp_def, Pi.neg_apply] using
      (((Real.hasDerivAt_sin (w*x)).comp x ((hasDerivAt_id' x).const_mul w)).neg.mul_const w).deriv
  rw [h,g]
  dsimp [w]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1437
-- end-independent-proof

-- independent-proof negative-modes
theorem homogeneousModesV4 (n : ℤ) :
    (n^2-4 < 0 ↔ n = -1 ∨ n = 0 ∨ n = 1) ∧ (n^2-4 = 0 ↔ n = -2 ∨ n = 2) := by
  by_cases h : n < -2
  · have : 0 < n^2-4 := by nlinarith
    omega
  by_cases k : 2 < n
  · have : 0 < n^2-4 := by nlinarith
    omega
  interval_cases n <;> norm_num

#print axioms Manuscript15.ReviewV4.homogeneousModesV4
-- end-independent-proof

-- independent-proof resonant-period
theorem periodResonanceV4 (n N : ℝ) (hn : 0 < N) :
    4*(Real.pi^2*n^2/(N*Real.pi)^2-1) = 0 ↔ n=N ∨ n= -N := by
  have h : 4*(Real.pi^2*n^2/(N*Real.pi)^2-1) = 4*(n-N)*(n+N)/N^2 := by
    field_simp <;> ring
  rw [h,div_eq_zero_iff]
  simp [hn.ne',sub_eq_zero,add_eq_zero_iff_eq_neg]

#print axioms Manuscript15.ReviewV4.periodResonanceV4
-- end-independent-proof

-- independent-proof massive-product
-- M15v4|eq|1439|318|eq:grav-massive-det|-|eq1439|Reduce the normalized product assuming the Euler product evaluation.
theorem eq1439 (m P E : ℝ) (hm : 0 < m) (hp : 0 < P)
    (he : E=Real.sinh (m*P/2)/(m*P/2)) : m^2*P^2*E^2=4*Real.sinh (m*P/2)^2 := by
  rw [he]
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1439
-- end-independent-proof

-- independent-proof signed-continuation
-- M15v4|eq|1440|318|eq:grav-signed-det|-|eq1440|Specialize the hyperbolic expression at mass twice the imaginary unit.
theorem eq1440 (P : ℂ) : 4*Complex.sinh (2*Complex.I*P/2)^2 = -4*Complex.sin P^2 := by
  rw [show 2*Complex.I*P/2=P*Complex.I by ring,Complex.sinh_mul_I,mul_pow,Complex.I_sq]
  ring

#print axioms Manuscript15.ReviewV4.eq1440
-- end-independent-proof

-- independent-proof tensor-conjugation
-- M15v4|eq|1443|318|eq:grav-eucl-tensor-operator|-|eq1443|Pointwise conjugation on the second jet under u equal to a times h.
theorem eq1443 (a b c h v r k : ℝ) (ha : 0 < a) :
    a*(-(2*a*b*v+a^2*r)/a^2+k*h) = -(c*h+2*b*v+a*r)+(k+c/a)*(a*h) := by
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1443
-- end-independent-proof

-- independent-proof tensor-factorization
-- M15v4|eq|1444|318|eq:grav-eucl-tensor-factor|-|eq1444|Expand the formal adjoint product with the logarithmic derivative of the scale factor.
theorem eq1444 (a b c u v r k : ℝ) (ha : 0 < a) :
    let w := b/a
    let D := (c*a-b^2)/a^2;
    -(r-D*u-w*v)-w*(v-w*u)+k*u = -r+(k+c/a)*u := by
  dsimp only
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1444
-- end-independent-proof

-- independent-proof tensor-lower-bound
theorem tensorEnergyBoundV4 (a h v k : ℝ) (ha : 0 < a) :
    k*(a*h)^2 ≤ a^2*(v^2+k*h^2) ∧ (k*(a*h)^2 = a^2*(v^2+k*h^2) ↔ v=0) := by
  have e : a^2*(v^2+k*h^2)=k*(a*h)^2+(a*v)^2 := by ring
  rw [e]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _), by simp [ha.ne']⟩

#print axioms Manuscript15.ReviewV4.tensorEnergyBoundV4
-- end-independent-proof

-- independent-proof forman-sign
-- M15v4|eq|1445|319|eq:grav-tensor-monodromy-det|-|eq1445|Recover the determinant sign from the Forman ratio and unimodularity assuming trace above two.
theorem eq1445 (a b c d D D₀ : ℝ) (h : a*d-b*c=1) (ht : 2<a+d) (hp : 0<D₀)
    (hr : D/D₀=((1-a)*(1-d)-b*c)/(-D₀)) : D=a+d-2 ∧ 0<D := by
  field_simp at hr
  constructor <;> nlinarith

#print axioms Manuscript15.ReviewV4.eq1445
-- end-independent-proof

-- independent-proof antipodal-conjugation
-- M15v4|eq|1456|322|eq:grav-antipodal-factorization|-|eq1456|Verify the factorization on second jets for a positive square root s of K.
theorem eq1456 (s b c f v r R : ℝ) (hs : 0<s) :
    let w := b/s
    let u := s*f
    let u₁ := b*f+s*v
    let u₂ := c*f+2*b*v+s*r
    s*(-(2*s*b*v+s^2*r)/s^2+R*f) =
      -(u₂-(c*s-b^2)/s^2*u-w*u₁)-w*(u₁-w*u)+R*u := by
  dsimp only
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1456
-- end-independent-proof

-- independent-proof wronskian-conservation
-- M15v4|eq|1457|322|eq:grav-antipodal-monodromy|-|eq1457|The two columns of the flux system have determinant with zero derivative.
theorem eq1457 (a b c d : ℝ → ℝ) (x K V : ℝ)
    (ha : HasDerivAt a (c x/K) x) (hb : HasDerivAt b (d x/K) x)
    (hc : HasDerivAt c (V*a x) x) (hd : HasDerivAt d (V*b x) x) :
    HasDerivAt (fun t => a t*d t-b t*c t) 0 x := by
  have h : c x/K*d x+a x*(V*b x)-(d x/K*c x+b x*(V*a x))=0 := by ring
  rw [← h]
  exact (ha.mul hd).sub (hb.mul hc)

#print axioms Manuscript15.ReviewV4.eq1457
-- end-independent-proof

-- independent-proof chebyshev-trace
-- M15v4|eq|1459|322|eq:grav-antipodal-Ndet|-|eq1459|Induction for the N-period trace minus two from the unimodular trace recurrence and first-kind Chebyshev recurrence.
theorem eq1459 (τ : ℝ) (A T : ℕ → ℝ) (a : A 0=2) (b : A 1=τ)
    (c : T 0=1) (d : T 1=τ/2) (h : ∀ i, A (i+2)=τ*A (i+1)-A i)
    (g : ∀ i, T (i+2)=2*(τ/2)*T (i+1)-T i) (n : ℕ) : A n-2=2*(T n-1) := by
  have e : A n=2*T n ∧ A (n+1)=2*T (n+1) := by
    induction n with
    | zero => norm_num [a,b,c,d] <;> ring
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change A (i+2)=2*T (i+2)
      rw [h,g,ih.1,ih.2]
      ring
  rw [e.1]
  ring

#print axioms Manuscript15.ReviewV4.eq1459
-- end-independent-proof

end Manuscript15.ReviewV4
