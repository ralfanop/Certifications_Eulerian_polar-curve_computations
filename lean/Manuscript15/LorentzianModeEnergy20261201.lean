import Mathlib

/-! M15 855-equation edition: grav-bardeen-eta, grav-scalar-Lenergy-d,
grav-tensor-Lenergy-d. Actual derivatives of the real mode energy functions,
with the stated reduced differential equations as hypotheses. -/
noncomputable section
namespace Manuscript15.LorentzianModeEnergy20261201

def scalarWeight (m L a : ℝ) := (m-8)/a^2+6/L^2
def scalarEnergy (m L : ℝ) (a f v : ℝ → ℝ) (t : ℝ) :=
  (v t)^2 + scalarWeight m L (a t)*(f t)^2
def tensorEnergy (m : ℝ) (a f v : ℝ → ℝ) (t : ℝ) :=
  (a t)^2*(v t)^2+m*(f t)^2

theorem bardeen_reduction (m x H Hp C f v w rho p : ℝ)
    (hH : H^2 = -1+x+C) (hHp : Hp = x-2*C)
    (he : -(m-3)*f-3*H*(v+H*f)=rho)
    (ht : w+3*H*v+(2*Hp+H^2-1)*f=p) (hp : p=rho) :
    w+6*H*v+(m-8+6*x)*f=0 := by
  have h : 2*Hp+4*H^2+m-4=m-8+6*x := by linarith
  rw [hp] at ht
  calc
    _ = w+6*H*v+(2*Hp+4*H^2+m-4)*f := by rw [h]
    _ = 0 := by nlinarith [he, ht]

theorem scalarWeight_derivative (m L H t : ℝ) (a : ℝ → ℝ)
    (ha : a t ≠ 0) (h : HasDerivAt a (H*a t) t) :
    HasDerivAt (fun s => scalarWeight m L (a s))
      (-2*H*(m-8)/(a t)^2) t := by
  have hq := ((hasDerivAt_const t (m-8)).div (h.pow 2) (pow_ne_zero 2 ha)).add
    (hasDerivAt_const t (6/L^2))
  convert hq using 1
  · rfl
  · simp only [Pi.pow_apply, Nat.cast_ofNat, pow_one, zero_mul, sub_zero, add_zero]
    field_simp [ha] <;> ring

theorem scalar_energy_derivative (m L H t : ℝ) (a f v : ℝ → ℝ)
    (ha : a t ≠ 0) (hd : HasDerivAt a (H*a t) t)
    (hf : HasDerivAt f (v t) t)
    (hv : HasDerivAt v (-7*H*v t-scalarWeight m L (a t)*f t) t) :
    HasDerivAt (scalarEnergy m L a f v)
      (-14*H*(v t)^2-2*H*(m-8)/(a t)^2*(f t)^2) t := by
  have h := (hv.pow 2).add ((scalarWeight_derivative m L H t a ha hd).mul (hf.pow 2))
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, Nat.cast_ofNat, pow_one]
    ring

theorem tensor_energy_derivative (m H t : ℝ) (a f v : ℝ → ℝ)
    (ha : a t ≠ 0) (hd : HasDerivAt a (H*a t) t)
    (hf : HasDerivAt f (v t) t)
    (hv : HasDerivAt v (-3*H*v t-m/(a t)^2*f t) t) :
    HasDerivAt (tensorEnergy m a f v) (-4*H*(a t)^2*(v t)^2) t := by
  have h := ((hd.pow 2).mul (hv.pow 2)).add ((hf.pow 2).const_mul m)
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, Nat.cast_ofNat, pow_one]
    field_simp [ha] <;> ring

theorem scalar_dissipation (m H a f v : ℝ) (hm : 8 ≤ m) (hH : 0 ≤ H) :
    -14*H*v^2-2*H*(m-8)/a^2*f^2 ≤ 0 := by
  have hm' : 0 ≤ m-8 := by linarith
  have h1 : 0 ≤ 14*H*v^2 := by positivity
  have h2 : 0 ≤ 2*H*(m-8)/a^2*f^2 := by positivity
  linarith

theorem tensor_dissipation (H a v : ℝ) (hH : 0 ≤ H) :
    -4*H*a^2*v^2 ≤ 0 := by
  have h : 0 ≤ 4*H*a^2*v^2 := by positivity
  linarith

theorem scalar_bound (m L a f v E : ℝ) (hm : 8 ≤ m) (hL : L ≠ 0)
    (hE : v^2+scalarWeight m L a*f^2 ≤ E) : f^2 ≤ L^2/6*E := by
  have hm' : 0 ≤ m-8 := by linarith
  have hpos : 0 < L^2/6 := by positivity
  have h1 : 0 ≤ (m-8)/a^2*f^2 := by positivity
  unfold scalarWeight at hE
  have h2 : 6/L^2*f^2 ≤ E := by nlinarith [sq_nonneg v]
  calc
    f^2 = (L^2/6)*(6/L^2*f^2) := by field_simp [hL] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hpos.le

theorem tensor_bound (m a f v E : ℝ) (hm : 0 < m)
    (hE : a^2*v^2+m*f^2 ≤ E) : f^2 ≤ E/m := by
  apply (le_div_iff₀ hm).2
  have h : 0 ≤ a^2*v^2 := by positivity
  nlinarith

theorem static_frequencies (l : ℕ) (hl : 2 ≤ l) :
    0 < (l:ℝ)*((l:ℝ)+2)-4 ∧ 0 < (l:ℝ)*((l:ℝ)+2) := by
  have h : 2 ≤ (l:ℝ) := by exact_mod_cast hl
  have hh : 0 ≤ ((l:ℝ)-2)*((l:ℝ)+4) := by positivity
  constructor <;> nlinarith

end Manuscript15.LorentzianModeEnergy20261201

#print axioms Manuscript15.LorentzianModeEnergy20261201.bardeen_reduction
#print axioms Manuscript15.LorentzianModeEnergy20261201.scalarWeight_derivative
#print axioms Manuscript15.LorentzianModeEnergy20261201.scalar_energy_derivative
#print axioms Manuscript15.LorentzianModeEnergy20261201.tensor_energy_derivative
#print axioms Manuscript15.LorentzianModeEnergy20261201.scalar_dissipation
#print axioms Manuscript15.LorentzianModeEnergy20261201.tensor_dissipation
#print axioms Manuscript15.LorentzianModeEnergy20261201.scalar_bound
#print axioms Manuscript15.LorentzianModeEnergy20261201.tensor_bound
#print axioms Manuscript15.LorentzianModeEnergy20261201.static_frequencies
