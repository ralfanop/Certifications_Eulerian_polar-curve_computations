import Mathlib

noncomputable section
open Finset

namespace Manuscript15.EBJacobiCubical

def volume (n : ℕ) (x : ℝ) : ℝ := x*(x+n)^(n-1)/(n.factorial:ℝ)
def reducedVolume (n : ℕ) (x : ℝ) : ℝ := (x+n)^(n-1)/(n.factorial:ℝ)

theorem reduced_volume (n : ℕ) (x : ℝ) (hx : 0<x) :
    volume n x/x = reducedVolume n x := by
  unfold volume reducedVolume
  field_simp [ne_of_gt hx]

theorem reduced_positive (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x) :
    0<reducedVolume n x := by
  unfold reducedVolume
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  positivity

theorem log_reduced (n : ℕ) (x : ℝ) (hx : 0<x+n) :
    Real.log (reducedVolume n x) =
      ((n-1:ℕ):ℝ)*Real.log (x+n)-Real.log (n.factorial:ℝ) := by
  unfold reducedVolume
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow]

theorem log_reduced_deriv (n : ℕ) (x : ℝ) (hx : 0<x+n) :
    deriv (fun t => Real.log (reducedVolume n t)) x = ((n-1:ℕ):ℝ)/(x+n) := by
  have hloc : (fun t : ℝ => Real.log (reducedVolume n t)) =ᶠ[nhds x]
      (fun t => ((n-1:ℕ):ℝ)*Real.log (t+n)-Real.log (n.factorial:ℝ)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
      (Ioi_mem_nhds hx)] with t ht
    exact log_reduced n t ht
  rw [hloc.deriv_eq]
  have h := ((Real.hasDerivAt_log (ne_of_gt hx)).comp x
    ((hasDerivAt_id x).add_const (n:ℝ)))
  have h' := (h.const_mul ((n-1:ℕ):ℝ)).sub_const (Real.log (n.factorial:ℝ))
  simpa [Function.comp_def,div_eq_mul_inv] using h'.deriv

theorem log_curvature (n : ℕ) (hn : 2≤n) (x : ℝ) (hx : 0≤x) :
    -deriv (deriv (fun t => Real.log (reducedVolume n t))) x / ((n-1:ℕ):ℝ) =
      1/(x+n)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : 0<x+n := by positivity
  have hc : ((n-1:ℕ):ℝ)≠0 := by exact_mod_cast (show n-1≠0 by omega)
  have he : deriv (fun t => Real.log (reducedVolume n t)) =ᶠ[nhds x]
      (fun t : ℝ => ((n-1:ℕ):ℝ)/(t+n)) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually
      (Ioi_mem_nhds hp)] with t ht
    exact log_reduced_deriv n t ht
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const x ((n-1:ℕ):ℝ)).div
      ((hasDerivAt_id x).add_const (n:ℝ)) (ne_of_gt hp)
  have hd' : HasDerivAt (fun t : ℝ => ((n-1:ℕ):ℝ)/(t+n))
      ((0*(x+n)-((n-1:ℕ):ℝ)*1)/(x+n)^2) x := by
    convert hd using 1 <;> rfl
  rw [hd'.deriv]
  simp only [zero_mul,zero_sub,mul_one]
  field_simp [hc,ne_of_gt hp]
  <;> ring

theorem normalized_volume_count (n : ℕ) :
    (n.factorial:ℝ)*volume n 1=(n+1:ℝ)^(n-1) := by
  unfold volume
  rw [one_mul,mul_div_cancel₀ _ (by positivity : (n.factorial:ℝ)≠0)]
  congr 1
  ring

theorem volume_inverse_link (n : ℕ) (hn : 1≤n) :
    (n.factorial:ℝ)*volume n 1/(n+1:ℝ)^(n+1)=1/(n+1:ℝ)^2 := by
  rw [normalized_volume_count,show n+1=n-1+2 by omega,pow_add]
  field_simp
  <;> ring

def variance (n : ℝ) : ℝ := n*(n-1)/(n+1)^2

theorem variance_inverse_link (n : ℝ) (hn : 2≤n) :
    variance n/(n*(n-1))=1/(n+1)^2 := by
  unfold variance
  have h1 : n≠0 := by linarith
  have h2 : n-1≠0 := by linarith
  have h3 : n+1≠0 := by linarith
  field_simp [h1,h2,h3]

/-- Exact endpoint kernel summands of the two imported Jacobi normalizations. -/
def jacobiTerm (beta j : ℕ) : ℝ := ((j:ℝ)+1)*(2*(j:ℝ)+beta+2)*((j:ℝ)+beta+1)

theorem jacobi_sum_zero (N : ℕ) :
    (∑ j ∈ range (N+1), jacobiTerm 0 j) = ((N:ℝ)+1)^2*((N:ℝ)+2)^2/2 := by
  induction N with
  | zero => norm_num [jacobiTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold jacobiTerm
    push_cast
    ring

theorem jacobi_sum_one (N : ℕ) :
    (∑ j ∈ range (N+1), jacobiTerm 1 j) =
      ((N:ℝ)+1)*((N:ℝ)+2)^2*((N:ℝ)+3)/2 := by
  induction N with
  | zero => norm_num [jacobiTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold jacobiTerm
    push_cast
    ring

/-- Pointwise comparison of the exact logarithmic weight with both Jacobi weights. -/
theorem jacobi_weights (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
    x*(1-x)≤x*Real.log (1/x) ∧ x*Real.log (1/x)≤1-x := by
  rw [one_div,Real.log_inv]
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · have h := mul_le_mul_of_nonneg_left h2 hx.le
    have he : x*(x⁻¹-1)=1-x := by field_simp [ne_of_gt hx] <;> ring
    rwa [he] at h

def lower (m : ℝ) (N : ℕ) : ℝ :=
  2*m^2/(((N:ℝ)+1)*((N:ℝ)+2)^2*((N:ℝ)+3))
def upper (m : ℝ) (N : ℕ) : ℝ :=
  2*m^2/(((N:ℝ)+1)^2*((N:ℝ)+2)^2)

theorem jacobi_bounds_order (m : ℝ) (N : ℕ) : lower m N≤upper m N := by
  unfold lower upper
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : 0≤((N:ℝ)+1)*((N:ℝ)+2)^2 := by positivity
  have h' := mul_nonneg h (show 0≤(N:ℝ)+3-((N:ℝ)+1) by linarith)
  nlinarith

/-- The reciprocal finite Jacobi sums are exactly the stated quartic bounds. -/
theorem jacobi_reciprocals (m : ℝ) (N : ℕ) :
    m^2/(∑ j ∈ range (N+1),jacobiTerm 1 j)=lower m N ∧
    m^2/(∑ j ∈ range (N+1),jacobiTerm 0 j)=upper m N := by
  rw [jacobi_sum_one,jacobi_sum_zero]
  unfold lower upper
  constructor <;> field_simp <;> ring

end Manuscript15.EBJacobiCubical

#print axioms Manuscript15.EBJacobiCubical.reduced_volume
#print axioms Manuscript15.EBJacobiCubical.reduced_positive
#print axioms Manuscript15.EBJacobiCubical.log_reduced
#print axioms Manuscript15.EBJacobiCubical.log_reduced_deriv
#print axioms Manuscript15.EBJacobiCubical.log_curvature
#print axioms Manuscript15.EBJacobiCubical.normalized_volume_count
#print axioms Manuscript15.EBJacobiCubical.volume_inverse_link
#print axioms Manuscript15.EBJacobiCubical.variance_inverse_link
#print axioms Manuscript15.EBJacobiCubical.jacobi_sum_zero
#print axioms Manuscript15.EBJacobiCubical.jacobi_sum_one
#print axioms Manuscript15.EBJacobiCubical.jacobi_weights
#print axioms Manuscript15.EBJacobiCubical.jacobi_bounds_order
#print axioms Manuscript15.EBJacobiCubical.jacobi_reciprocals
