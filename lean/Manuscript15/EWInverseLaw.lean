import Mathlib
noncomputable section
open Finset
namespace Manuscript15.EWInverseLaw
def profile (u F : ℝ) := 1+u^2/2*F^2
theorem recover_generator (u F : ℝ) (hu : u ≠ 0) (hF : 0 ≤ F) :
    Real.sqrt (2*(profile u F-1)/u^2)=F := by
  have he : 2*(profile u F-1)/u^2=F^2 := by unfold profile; field_simp [hu]; ring
  rw [he,Real.sqrt_sq hF]
theorem recover_generator_unique (u F G : ℝ) (hu : u ≠ 0) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : profile u F=profile u G) : F=G := by
  rw [← recover_generator u F hu hF,← recover_generator u G hu hG,h]
def convolutionCoeff (m : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), m i*m (n-i)
theorem triangular_square (m : ℕ → ℝ) (hm : m 0=1) (n : ℕ) (hn : 0 < n) :
    convolutionCoeff m n = 2*m n + ∑ i ∈ range (n-1), m (i+1)*m (n-(i+1)) := by
  unfold convolutionCoeff
  rw [Finset.sum_range_succ]
  have h : n-1+1=n := by omega
  have hs : (∑ x ∈ range n, m x*m (n-x)) =
      (∑ i ∈ range (n-1), m (i+1)*m (n-(i+1))) + m 0*m (n-0) := by
    calc
      (∑ x ∈ range n, m x*m (n-x)) = ∑ x ∈ range (n-1+1), m x*m (n-x) := by rw [h]
      _ = _ := by rw [Finset.sum_range_succ']
  rw [hs]
  simp [hm]
  ring
theorem moment_recovery_step (m m' P : ℝ) (n : ℕ)
    (h : ((2*n+2:ℕ):ℝ)*(2*n+1)*m+P=((2*n+2:ℕ):ℝ)*(2*n+1)*m'+P) : m=m' := by
  have hc : 0 < ((2*n+2:ℕ):ℝ)*(2*n+1) := by positivity
  nlinarith
theorem integrality_leading_coefficient (j : ℂ) (k : ℕ) (e f : ℂ)
    (he : e ≠ 0) (hf : f ≠ 0) (h : e*k*f=j*e*f) :
    j=(k:ℂ) := by
  have hh : (j-(k:ℂ))*(e*f)=0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero he hf))
theorem positive_integral_order (j : ℝ) (k : ℕ) (e f : ℂ)
    (hj : 0 < j) (he : e ≠ 0) (hf : f ≠ 0) (h : e*k*f=(j:ℂ)*e*f) :
    ∃ k : ℕ, 0 < k ∧ j=k := by
  have hh := integrality_leading_coefficient (j:ℂ) k e f he hf h
  have hr : j=(k:ℝ) := by exact_mod_cast hh
  exact ⟨k,by exact_mod_cast (hr ▸ hj),hr⟩
end Manuscript15.EWInverseLaw
#print axioms Manuscript15.EWInverseLaw.recover_generator
#print axioms Manuscript15.EWInverseLaw.recover_generator_unique
#print axioms Manuscript15.EWInverseLaw.triangular_square
#print axioms Manuscript15.EWInverseLaw.moment_recovery_step
#print axioms Manuscript15.EWInverseLaw.integrality_leading_coefficient
#print axioms Manuscript15.EWInverseLaw.positive_integral_order
