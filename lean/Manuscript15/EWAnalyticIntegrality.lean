import Mathlib
noncomputable section
open Set Finset
namespace Manuscript15.EWAnalyticIntegrality

-- Corollary ew-order-integrality: compare the actual derivatives of
-- E f' = j E' f at the simple zero, rather than assuming equality of
-- the leading Taylor coefficients.
theorem order_comparison (E f : ℂ → ℂ) (z j : ℂ) (k : ℕ)
    (hE : AnalyticAt ℂ E z) (hf : AnalyticAt ℂ f z)
    (hE0 : E z = 0) (hE1 : deriv E z ≠ 0)
    (hk : 0 < k) (hord : analyticOrderAt f z = (k : ℕ∞))
    (hode : ∀ w, E w * deriv f w = j * (deriv E w * f w)) :
    j = (k : ℂ) := by
  obtain ⟨hzero, hnz⟩ :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp hord
  have hfun : E * deriv f = fun w => j * (deriv E w * f w) := by
    funext w
    exact hode w
  have h := congrArg (fun g : ℂ → ℂ => iteratedDeriv k g z) hfun
  change iteratedDeriv k (E * deriv f) z =
    iteratedDeriv k (fun w => j * (deriv E w * f w)) z at h
  rw [iteratedDeriv_const_mul_field] at h
  change iteratedDeriv k (E * deriv f) z =
    j * iteratedDeriv k (deriv E * f) z at h
  rw [iteratedDeriv_mul hE.contDiffAt hf.deriv.contDiffAt,
      iteratedDeriv_mul hE.deriv.contDiffAt hf.contDiffAt] at h
  have hleft : (∑ i ∈ range (k+1),
      (k.choose i : ℂ) * iteratedDeriv i E z *
        iteratedDeriv (k-i) (deriv f) z) =
      (k:ℂ) * deriv E z * iteratedDeriv k f z := by
    rw [Finset.sum_eq_single 1]
    · have hk1 : k-1+1=k := by omega
      rw [← iteratedDeriv_succ',hk1,iteratedDeriv_one]
      simp
    · intro i hi hine
      by_cases hi0 : i=0
      · simp [hi0,hE0]
      · have hlt : k-i+1 < k := by
          have hmem := Finset.mem_range.mp hi
          omega
        rw [← iteratedDeriv_succ',hzero _ hlt]
        simp
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  have hright : (∑ i ∈ range (k+1),
      (k.choose i : ℂ) * iteratedDeriv i (deriv E) z *
        iteratedDeriv (k-i) f z) =
      deriv E z * iteratedDeriv k f z := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hine
      have hlt : k-i < k := by omega
      rw [hzero _ hlt]
      simp
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [hleft,hright] at h
  have he : ((k:ℂ)-j)*(deriv E z*iteratedDeriv k f z)=0 := by
    linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (mul_ne_zero hE1 hnz))).symm

-- The connected analytic domain is the exponential-moment strip;
-- its normalized characteristic function cannot have infinite order.
theorem positive_integral_order_on_connected_domain
    (U : Set ℂ) (E f : ℂ → ℂ) (z : ℂ) (j : ℝ)
    (hU : IsPreconnected U) (h0U : (0:ℂ) ∈ U) (hzU : z ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hf0 : f 0 = 1)
    (hE : AnalyticAt ℂ E z) (hE0 : E z=0) (hE1 : deriv E z ≠ 0)
    (hj : 0 < j)
    (hode : ∀ w, E w * deriv f w = (j:ℂ) * (deriv E w * f w)) :
    ∃ k : ℕ, 0 < k ∧ j = (k:ℝ) ∧ analyticOrderAt f z = (k:ℕ∞) := by
  have hfz : AnalyticAt ℂ f z := hf z hzU
  have hz : f z=0 := by
    have h := hode z
    rw [hE0,zero_mul] at h
    have hjc : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hjc)).resolve_left hE1
  have ho0 : analyticOrderAt f 0=0 :=
    (hf 0 h0U).analyticOrderAt_eq_zero.mpr (by simp [hf0])
  have hfin : analyticOrderAt f z ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected hU h0U hzU (by rw [ho0]; simp)
  let k := analyticOrderNatAt f z
  have hord : analyticOrderAt f z = (k:ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have hk : 0 < k := by
    by_contra! hn
    have hk0 : k=0 := by omega
    have hne := hfz.analyticOrderAt_ne_zero.mpr hz
    exact hne (by rw [hord,hk0]; simp)
  have he := order_comparison E f z (j:ℂ) k hE hfz hE0 hE1 hk hord hode
  exact ⟨k,hk,by exact_mod_cast he,hord⟩

end Manuscript15.EWAnalyticIntegrality
#print axioms Manuscript15.EWAnalyticIntegrality.order_comparison
#print axioms Manuscript15.EWAnalyticIntegrality.positive_integral_order_on_connected_domain
