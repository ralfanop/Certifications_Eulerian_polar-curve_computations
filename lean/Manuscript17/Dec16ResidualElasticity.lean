import Mathlib
noncomputable section
namespace Manuscript17.Dec16ResidualElasticity
/-! §8.3, §8.5, §8.7. The exponential-tilt variance and inverse-function
identities from M14/M15 and the literature are inputs. These declarations
verify the particular positive-weight truncations and the scalar passage
from those identities to the residual endpoints and Gibbs observables.
No assertion of convergence of finite truncations is made here. -/
open Finset Real
def coeff (n : ℕ) : ℝ := 2^(2*n-1)/(Nat.factorial (2*n):ℝ)
def weight (u : ℝ) (j : ℕ) := coeff (j+2)*u^(2*(j+2))
def mass (u : ℝ) (N : ℕ) := ∑ j ∈ range N, weight u j
def firstMoment (u : ℝ) (N : ℕ) := ∑ j ∈ range N, (j+2:ℝ)*weight u j
def mean (u : ℝ) (N : ℕ) := firstMoment u N/mass u N
def variance (u : ℝ) (N : ℕ) := (∑ j ∈ range N, ((j+2:ℝ)-mean u N)^2*weight u j)/mass u N
def elast (m : ℝ) := 1/(m-1)
def helast (m : ℝ) := m-2

theorem coefficient_positive (n : ℕ) : 0 < coeff n := by
  unfold coeff; positivity
theorem weight_positive (u : ℝ) (hu : 0 < u) (j : ℕ) : 0 < weight u j := by
  unfold weight
  exact mul_pos (coefficient_positive _) (pow_pos hu _)
theorem mass_positive (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 0 < N) : 0 < mass u N := by
  unfold mass
  apply Finset.sum_pos'
  · intro j hj; exact (weight_positive u hu j).le
  · exact ⟨0,mem_range.mpr hN,weight_positive u hu 0⟩
theorem excess_first (u : ℝ) (N : ℕ) :
    firstMoment u N-2*mass u N=∑ j ∈ range N, (j:ℝ)*weight u j := by
  unfold firstMoment mass
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem mean_gt_two (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 1 < N) : 2 < mean u N := by
  have hm := mass_positive u hu N (by omega)
  have hx := excess_first u N
  have hp : 0 < ∑ j ∈ range N, (j:ℝ)*weight u j := by
    apply Finset.sum_pos'
    · intro j hj
      exact mul_nonneg (by positivity) (weight_positive u hu j).le
    · refine ⟨1,mem_range.mpr hN,?_⟩
      simpa using weight_positive u hu 1
  unfold mean
  apply (lt_div_iff₀ hm).2
  linarith
theorem variance_positive (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 1 < N) : 0 < variance u N := by
  have hm := mass_positive u hu N (by omega)
  have hmean := mean_gt_two u hu N hN
  unfold variance
  apply div_pos _ hm
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (sq_nonneg _) (weight_positive u hu j).le
  · refine ⟨0,mem_range.mpr (by omega),?_⟩
    have hn : ((0:ℕ):ℝ)+2-mean u N ≠ 0 := by norm_num; linarith
    exact mul_pos (sq_pos_of_ne_zero hn) (weight_positive u hu 0)
theorem elast_range (m : ℝ) (hm : 2 < m) : 0 < elast m ∧ elast m < 1 := by
  have h : 0 < m-1 := by linarith
  unfold elast
  exact ⟨div_pos (by norm_num) h,(div_lt_iff₀ h).2 (by linarith)⟩
theorem finite_elast_range (u : ℝ) (hu : 0 < u) (N : ℕ) (hN : 1 < N) :
    0 < elast (mean u N) ∧ elast (mean u N) < 1 :=
  elast_range _ (mean_gt_two u hu N hN)
theorem inverse_elast (m : ℝ) (hm : 2 < m) :
    1/elast m-1=helast m := by
  unfold elast helast
  have hn : m-1 ≠ 0 := by linarith
  field_simp [hn]
  <;> ring
theorem helast_pos (m : ℝ) (hm : 2 < m) : 0 < helast m := by unfold helast; linarith
theorem elast_derivative (m : ℝ) (hm : 2 < m) :
    HasDerivAt elast (-1/(m-1)^2) m := by
  have hn : m-1 ≠ 0 := by linarith
  unfold elast
  convert (hasDerivAt_const m (1:ℝ)).div ((hasDerivAt_id m).sub (hasDerivAt_const m (1:ℝ))) hn using 1
  · funext q
    simp [Pi.div_apply,Pi.sub_apply,id_eq]
  · simp only [Pi.sub_apply,id_eq]
    field_simp [hn] <;> ring
theorem discrete_tilt_derivative (u m v : ℝ) (hu : 0 < u) (hm : 2 < m) (hv : 0 < v) :
    u*(-1/(m-1)^2*(2*v/u))= -2*v/(m-1)^2 := by
  have hn : m-1 ≠ 0 := by linarith
  field_simp [hu.ne',hn]
  <;> ring
theorem discrete_tilt_negative (m v : ℝ) (hm : 2 < m) (hv : 0 < v) :
    -2*v/(m-1)^2 < 0 := by
  have hn : 0 < (m-1)^2 := sq_pos_of_ne_zero (by linarith)
  exact div_neg_of_neg_of_pos (by linarith) hn
theorem inverse_tilt_positive (m v : ℝ) (hm : 2 < m) (hv : 0 < v) :
    0 < 2*v/elast m := div_pos (by positivity) (elast_range m hm).1
theorem second_derivative_positive (y h E V : ℝ) (hy : 0 < y) (hh : 0 < h)
    (he : 0 < E) (hv : 0 < V) : 0 < h/y*(E*(1+E)+V) := by positivity

def W (u L : ℝ) := 1-2*L/u
def hInv (u L : ℝ) := 4*u/L
def fPrime (D : ℝ) := 4/D
theorem gibbs_denominator (u L : ℝ) (hu : 0 < u) (hL : 0 < L) :
    0 < 1-W u L := by
  unfold W
  have he : 1-(1-2*L/u)=2*L/u := by ring
  rw [he]; positivity
theorem gibbs_h_identity (u L : ℝ) (hu : 0 < u) (hL : 0 < L) :
    hInv u L=8/(1-W u L) := by
  have h := (gibbs_denominator u L hu hL).ne'
  unfold hInv W at *
  field_simp [hu.ne',hL.ne',h]
  <;> ring
theorem gibbs_fprime_positive (D : ℝ) (hD : 0 < D) : 0 < fPrime D := by unfold fPrime; positivity
theorem gibbs_edges (P Q : ℝ) :
    4/Real.pi*(8*P)=32/Real.pi*P ∧ 4/Real.pi*(4*Q)=16/Real.pi*Q := by
  constructor <;> ring
theorem gibbs_condition_eq (P Q : ℝ) (hP : 0 < P) :
    (16/Real.pi*Q)/(32/Real.pi*P)=2 ↔ Q=4*P := by
  have hp := Real.pi_pos
  have hn : 32/Real.pi*P ≠ 0 := by positivity
  rw [div_eq_iff hn]
  constructor
  · intro h
    field_simp [Real.pi_ne_zero] at h
    linarith
  · intro h
    rw [h]; ring
theorem gibbs_ratio_formula (P Q : ℝ) (hP : 0 < P) :
    (16/Real.pi*Q)/(32/Real.pi*P)=Q/(2*P) := by
  field_simp [Real.pi_ne_zero,hP.ne']
  <;> ring
theorem condition_elasticity (a P P' : ℝ) (hP : 0 < P) :
    (4/Real.pi*(P+a*P'))/(4/Real.pi*P)=1+a*P'/P := by
  field_simp [Real.pi_ne_zero,hP.ne']
  <;> ring
theorem angular_tilt_positive (expectation variance : ℝ)
    (he : 0 < expectation) (hv : 0 ≤ variance) : 0 < expectation+variance := by linarith
theorem upper_edge_identity (a dPhi : ℝ) (ha : 0 < a) (hd : 0 < dPhi) :
    2/(a/(2*dPhi))=4*dPhi/a := by
  field_simp [ha.ne',hd.ne']
  <;> ring
theorem mrs_denominator_identity (a dPhi : ℝ) (ha : 0 < a) :
    a/2*(4*dPhi/a)=2*dPhi := by
  field_simp [ha.ne']
  <;> ring
#print axioms coefficient_positive
#print axioms weight_positive
#print axioms mass_positive
#print axioms excess_first
#print axioms mean_gt_two
#print axioms variance_positive
#print axioms elast_range
#print axioms finite_elast_range
#print axioms inverse_elast
#print axioms helast_pos
#print axioms elast_derivative
#print axioms discrete_tilt_derivative
#print axioms discrete_tilt_negative
#print axioms inverse_tilt_positive
#print axioms second_derivative_positive
#print axioms gibbs_denominator
#print axioms gibbs_h_identity
#print axioms gibbs_fprime_positive
#print axioms gibbs_edges
#print axioms gibbs_condition_eq
#print axioms gibbs_ratio_formula
#print axioms condition_elasticity
#print axioms angular_tilt_positive
#print axioms upper_edge_identity
#print axioms mrs_denominator_identity
end Manuscript17.Dec16ResidualElasticity
