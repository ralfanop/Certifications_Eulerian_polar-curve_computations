import Mathlib
noncomputable section
open Finset
namespace Manuscript15.EWMomentUniqueness
def coeff (m : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), m i*m (n-i)
theorem triangular (m : ℕ → ℝ) (hm : m 0=1) (n : ℕ) (hn : 0 < n) :
    coeff m n=2*m n+∑ i ∈ range (n-1), m (i+1)*m (n-(i+1)) := by
  unfold coeff
  rw [sum_range_succ]
  have he : n-1+1=n := by omega
  have hs : (∑ x ∈ range n, m x*m (n-x)) =
      (∑ i ∈ range (n-1), m (i+1)*m (n-(i+1)))+m 0*m (n-0) := by
    calc
      _ = ∑ x ∈ range (n-1+1), m x*m (n-x) := by rw [he]
      _ = _ := by rw [sum_range_succ']
  rw [hs]
  simp [hm]
  ring
theorem square_coeff_injective (m v : ℕ → ℝ) (hm : m 0=1) (hv : v 0=1)
    (h : ∀ n, coeff m n=coeff v n) : m=v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,hm,hv]
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      have hsum : (∑ i ∈ range (n-1), m (i+1)*m (n-(i+1))) =
          ∑ i ∈ range (n-1), v (i+1)*v (n-(i+1)) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [ih (i+1) (by omega),ih (n-(i+1)) (by omega)]
      have he := h n
      rw [triangular m hm n hp,triangular v hv n hp,hsum] at he
      linarith
theorem normalized_moments_injective (m v : ℕ → ℝ)
    (h : ∀ n, m n/((Nat.factorial (2*n)):ℝ)=v n/((Nat.factorial (2*n)):ℝ)) : m=v := by
  funext n
  have hd : ((Nat.factorial (2*n)):ℝ) ≠ 0 := by positivity
  have he := h n
  field_simp [hd] at he
  exact he
theorem inverse_jet_injective (m v : ℕ → ℝ) (P : ℕ → (ℕ → ℝ) → ℝ)
    (hP : ∀ n f g, (∀ k<n, f k=g k) → P n f=P n g)
    (h : ∀ n, ((2*n+2:ℕ):ℝ)*(2*n+1)*m n+P n m=
      ((2*n+2:ℕ):ℝ)*(2*n+1)*v n+P n v) : m=v := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp := hP n m v ih
    have he := h n
    rw [hp] at he
    have hc : 0 < ((2*n+2:ℕ):ℝ)*(2*n+1) := by positivity
    nlinarith
theorem simple_sinc_zero :
    HasDerivAt (fun z : ℂ => Complex.sin (z/2)/(z/2)) (-1/(2*(Real.pi:ℂ))) (2*(Real.pi:ℂ)) := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlin := (hasDerivAt_id (2*(Real.pi:ℂ))).div_const 2
  have hh := (Complex.hasDerivAt_sin _).comp _ hlin
  convert hh.div hlin (by simpa using hp) using 1
  · funext z
    rfl
  · simp [Function.comp_def,Complex.sin_pi,Complex.cos_pi,hp]
    field_simp [hp] <;> ring
end Manuscript15.EWMomentUniqueness
#print axioms Manuscript15.EWMomentUniqueness.triangular
#print axioms Manuscript15.EWMomentUniqueness.square_coeff_injective
#print axioms Manuscript15.EWMomentUniqueness.normalized_moments_injective
#print axioms Manuscript15.EWMomentUniqueness.inverse_jet_injective
#print axioms Manuscript15.EWMomentUniqueness.simple_sinc_zero
