import Mathlib
noncomputable section
open Finset Set
namespace Manuscript15.ToroidalPowerDomain
variable {ι : Type*}
def phase (θ r : ι → ℝ) (z : ℝ × ℝ) (i : ι) := z.1*θ i+z.2*r i
def gauge (s : Finset ι) (θ r : ι → ℝ) (c : ℝ) (z : ℝ × ℝ) :=
  (∑ i ∈ s, |phase θ r z i|)+c*|∑ i ∈ s, phase θ r z i|
theorem phase_neg (s : Finset ι) (θ r : ι → ℝ) (c : ℝ) (z : ℝ × ℝ) :
    gauge s θ r c (-z)=gauge s θ r c z := by
  have h : ∀ i, phase θ r (-z) i = -phase θ r z i := by
    intro i
    simp [phase]
    ring
  simp [gauge,h,Finset.sum_neg_distrib]
theorem phase_add (s : Finset ι) (θ r : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (z w : ℝ × ℝ) :
    gauge s θ r c (z+w) ≤ gauge s θ r c z+gauge s θ r c w := by
  have h : ∀ i, phase θ r (z+w) i=phase θ r z i+phase θ r w i := by
    intro i
    simp [phase]
    ring
  unfold gauge
  simp only [h,Finset.sum_add_distrib]
  have hs : (∑ i ∈ s, |phase θ r z i+phase θ r w i|) ≤
      ∑ i ∈ s, (|phase θ r z i|+|phase θ r w i|) :=
    Finset.sum_le_sum fun i _ => abs_add_le _ _
  rw [Finset.sum_add_distrib] at hs
  have ht := mul_le_mul_of_nonneg_left (abs_add_le (∑ i ∈ s,phase θ r z i) (∑ i ∈ s,phase θ r w i)) hc
  linarith
theorem phase_homogeneous (s : Finset ι) (θ r : ι → ℝ) (c a : ℝ) (z : ℝ × ℝ) :
    gauge s θ r c (a • z)=|a| * gauge s θ r c z := by
  have h : ∀ i, phase θ r (a • z) i=a*phase θ r z i := by
    intro i
    simp [phase]
    ring
  unfold gauge
  simp only [h,abs_mul,← Finset.mul_sum]
  ring
theorem domain_symmetric (s : Finset ι) (θ r : ι → ℝ) (c : ℝ) (z : ℝ × ℝ) :
    gauge s θ r c (-z)<Real.pi ↔ gauge s θ r c z<Real.pi := by rw [phase_neg]
theorem domain_convex (s : Finset ι) (θ r : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (z w : ℝ × ℝ) (hz : gauge s θ r c z<Real.pi) (hw : gauge s θ r c w<Real.pi)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    gauge s θ r c (a • z+b • w)<Real.pi := by
  have h := phase_add s θ r c hc (a • z) (b • w)
  rw [phase_homogeneous,phase_homogeneous,abs_of_nonneg ha,abs_of_nonneg hb] at h
  have h1 := mul_nonneg ha (sub_nonneg.mpr hz.le)
  have h2 := mul_nonneg hb (sub_nonneg.mpr hw.le)
  by_cases ha0 : a=0
  · have hb1 : b=1 := by linarith
    subst a
    subst b
    simpa using hw
  · have hp := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (sub_pos.mpr hz)
    nlinarith [congrArg (fun x : ℝ => x*Real.pi) hab]
end Manuscript15.ToroidalPowerDomain
#print axioms Manuscript15.ToroidalPowerDomain.phase_neg
#print axioms Manuscript15.ToroidalPowerDomain.phase_add
#print axioms Manuscript15.ToroidalPowerDomain.phase_homogeneous
#print axioms Manuscript15.ToroidalPowerDomain.domain_symmetric
#print axioms Manuscript15.ToroidalPowerDomain.domain_convex
