import Mathlib
noncomputable section
open Finset
namespace Manuscript15.EWIntrinsicJetRecursion

theorem radius_jet_recurrence (R V : ℝ → ℝ)
    (hR : AnalyticAt ℝ R 0) (hV : AnalyticAt ℝ V 0)
    (hode : ∀ x, deriv (deriv R) x=V x*R x) (n : ℕ) :
    iteratedDeriv (n+2) R 0 =
      ∑ i ∈ range (n+1), (n.choose i:ℝ)*iteratedDeriv i V 0*iteratedDeriv (n-i) R 0 := by
  have he : deriv (deriv R)=V*R := funext hode
  rw [show n+2=(n+1)+1 by omega,iteratedDeriv_succ',iteratedDeriv_succ',he]
  exact iteratedDeriv_mul hV.contDiffAt hR.contDiffAt

theorem radius_jet_unique (R S V W : ℝ → ℝ)
    (hR : AnalyticAt ℝ R 0) (hS : AnalyticAt ℝ S 0)
    (hV : AnalyticAt ℝ V 0) (hW : AnalyticAt ℝ W 0)
    (hodeR : ∀ x, deriv (deriv R) x=V x*R x)
    (hodeS : ∀ x, deriv (deriv S) x=W x*S x)
    (h0 : R 0=S 0) (h1 : deriv R 0=deriv S 0)
    (hjets : ∀ n, iteratedDeriv n V 0=iteratedDeriv n W 0) :
    ∀ n, iteratedDeriv n R 0=iteratedDeriv n S 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa using h0
    rcases n with _ | n
    · simpa using h1
    change iteratedDeriv (n+2) R 0=iteratedDeriv (n+2) S 0
    rw [radius_jet_recurrence R V hR hV hodeR n,
      radius_jet_recurrence S W hS hW hodeS n]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hjets i,ih (n-i) (by omega)]

theorem curvature_jet_triangular (a : ℝ) (ha : a ≠ 0) (R V : ℝ → ℝ)
    (hR : AnalyticAt ℝ R 0) (hV : AnalyticAt ℝ V 0)
    (hode : ∀ x, deriv (deriv R) x=V x*R x)
    (h0 : R 0=a) (n : ℕ) :
    iteratedDeriv n V 0 =
      (iteratedDeriv (n+2) R 0 -
       ∑ i ∈ range n, (n.choose i:ℝ)*iteratedDeriv i V 0*iteratedDeriv (n-i) R 0)/a := by
  have h := radius_jet_recurrence R V hR hV hode n
  rw [Finset.sum_range_succ] at h
  simp [h0] at h
  apply (eq_div_iff ha).2
  linarith

end Manuscript15.EWIntrinsicJetRecursion

#print axioms Manuscript15.EWIntrinsicJetRecursion.radius_jet_recurrence
#print axioms Manuscript15.EWIntrinsicJetRecursion.radius_jet_unique
#print axioms Manuscript15.EWIntrinsicJetRecursion.curvature_jet_triangular
