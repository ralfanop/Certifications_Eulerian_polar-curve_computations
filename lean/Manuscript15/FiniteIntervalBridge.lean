import Mathlib

noncomputable section
open Finset

namespace Manuscript15.FiniteIntervalBridge

/-- The normalized slope is sqrt(r*pi), with r computed from the exact Eulerian row. -/
def radicand (n diff denom : ℕ) : ℚ :=
  ((n+1:ℕ):ℚ)^3*(diff:ℚ)^2/((n.factorial:ℚ)^2*(denom:ℚ))

def normalized (r : ℚ) : ℝ := Real.sqrt ((r:ℝ)*Real.pi)

theorem normalized_enclosure (r pl ph lo hi : ℚ)
    (hr : 0≤r) (hlo : 0≤lo) (hhi : 0≤hi)
    (hp : (pl:ℝ)≤Real.pi ∧ Real.pi≤(ph:ℝ))
    (hl : lo^2≤r*pl) (hh : r*ph≤hi^2) :
    (lo:ℝ)≤normalized r ∧ normalized r≤(hi:ℝ) := by
  have hr' : (0:ℝ)≤r := by exact_mod_cast hr
  have hl' : (lo:ℝ)^2≤(r:ℝ)*(pl:ℝ) := by exact_mod_cast hl
  have hh' : (r:ℝ)*(ph:ℝ)≤(hi:ℝ)^2 := by exact_mod_cast hh
  have hl0 : (0:ℝ)≤lo := by exact_mod_cast hlo
  have hh0 : (0:ℝ)≤hi := by exact_mod_cast hhi
  unfold normalized
  constructor
  · rw [← Real.sqrt_sq hl0]
    exact Real.sqrt_le_sqrt (hl'.trans (mul_le_mul_of_nonneg_left hp.1 hr'))
  · rw [← Real.sqrt_sq hh0]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hp.2 hr').trans hh')

def approx (a : ℕ → ℚ) (j N : ℕ) : ℚ :=
  ∑ k ∈ range j, a k/(N:ℚ)^k

def leftEnd (a : ℕ → ℚ) (j N : ℕ) (lo hi : ℚ) : ℚ :=
  min ((lo-approx a j N)*(N:ℚ)^j/a j)
      ((hi-approx a j N)*(N:ℚ)^j/a j)

def rightEnd (a : ℕ → ℚ) (j N : ℕ) (lo hi : ℚ) : ℚ :=
  max ((lo-approx a j N)*(N:ℚ)^j/a j)
      ((hi-approx a j N)*(N:ℚ)^j/a j)

def signedRatio (a : ℕ → ℚ) (j N : ℕ) (r : ℚ) : ℝ :=
  (normalized r-(approx a j N:ℝ))*(N:ℝ)^j/(a j:ℝ)

theorem signed_enclosure (a : ℕ → ℚ) (j N : ℕ) (r lo hi : ℚ)
    (ha : a j≠0) (hx : (lo:ℝ)≤normalized r ∧ normalized r≤(hi:ℝ)) :
    (leftEnd a j N lo hi:ℝ)≤ signedRatio a j N r ∧
      signedRatio a j N r≤(rightEnd a j N lo hi:ℝ) := by
  have ha' : (a j:ℝ)≠0 := by exact_mod_cast ha
  have hN : 0≤(N:ℝ)^j := by positivity
  have hL := mul_le_mul_of_nonneg_right
    (sub_le_sub_right hx.1 (approx a j N:ℝ)) hN
  have hH := mul_le_mul_of_nonneg_right
    (sub_le_sub_right hx.2 (approx a j N:ℝ)) hN
  unfold leftEnd rightEnd signedRatio
  push_cast
  rcases lt_or_gt_of_ne ha' with h|h
  · have h1 := mul_le_mul_of_nonpos_right hH (inv_nonpos.mpr h.le)
    have h2 := mul_le_mul_of_nonpos_right hL (inv_nonpos.mpr h.le)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h1 h2
    exact ⟨(min_le_right _ _).trans h1,h2.trans (le_max_left _ _)⟩
  · have h1 := div_le_div_of_nonneg_right hL h.le
    have h2 := div_le_div_of_nonneg_right hH h.le
    exact ⟨(min_le_left _ _).trans h1,h2.trans (le_max_right _ _)⟩

def absLower (l h : ℚ) : ℚ := max 0 (max l (-h))
def absUpper (l h : ℚ) : ℚ := max |l| |h|

theorem abs_enclosure (l h : ℚ) (x : ℝ)
    (hx : (l:ℝ)≤x ∧ x≤(h:ℝ)) :
    (absLower l h:ℝ)≤ |x| ∧ |x| ≤ (absUpper l h:ℝ) := by
  unfold absLower absUpper
  push_cast
  constructor
  · apply max_le (abs_nonneg _)
    exact max_le (hx.1.trans (le_abs_self _)) (by
      have hh := neg_le_neg hx.2
      exact hh.trans (neg_le_abs _))
  · apply abs_le.mpr
    constructor
    · have hl : -max |(l:ℝ)| |(h:ℝ)| ≤ (l:ℝ) := by
        have h1 := neg_le_neg (le_max_left |(l:ℝ)| |(h:ℝ)|)
        exact h1.trans (neg_abs_le _)
      exact hl.trans hx.1
    · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

/-- Transfer a strict rational comparison to the original real normalized remainder. -/
theorem finite_below_one (a : ℕ → ℚ) (j N : ℕ) (r lo hi : ℚ)
    (ha : a j≠0) (hx : (lo:ℝ)≤normalized r ∧ normalized r≤(hi:ℝ))
    (hc : absUpper (leftEnd a j N lo hi) (rightEnd a j N lo hi)<1) :
    |signedRatio a j N r| < 1 := by
  have h := (abs_enclosure _ _ _ (signed_enclosure a j N r lo hi ha hx)).2
  exact h.trans_lt (by exact_mod_cast hc)

/-- Strictly separated rational enclosures prove the actual finite maximizer. -/
theorem finite_separation (a : ℕ → ℚ) (j N Nstar : ℕ)
    (r rstar lo hi lostar histar : ℚ) (ha : a j≠0)
    (hx : (lo:ℝ)≤normalized r ∧ normalized r≤(hi:ℝ))
    (hy : (lostar:ℝ)≤normalized rstar ∧ normalized rstar≤(histar:ℝ))
    (hc : absUpper (leftEnd a j N lo hi) (rightEnd a j N lo hi) <
      absLower (leftEnd a j Nstar lostar histar) (rightEnd a j Nstar lostar histar)) :
    |signedRatio a j N r| < |signedRatio a j Nstar rstar| := by
  have h1 := (abs_enclosure _ _ _ (signed_enclosure a j N r lo hi ha hx)).2
  have h2 := (abs_enclosure _ _ _ (signed_enclosure a j Nstar rstar lostar histar ha hy)).1
  exact (h1.trans_lt (by exact_mod_cast hc)).trans_le h2

theorem finite_above_one (a : ℕ → ℚ) (j N : ℕ) (r lo hi : ℚ)
    (ha : a j≠0) (hx : (lo:ℝ)≤normalized r ∧ normalized r≤(hi:ℝ))
    (hc : 1<absLower (leftEnd a j N lo hi) (rightEnd a j N lo hi)) :
    1 < |signedRatio a j N r| := by
  exact (show (1:ℝ)<(absLower (leftEnd a j N lo hi) (rightEnd a j N lo hi):ℝ) by
    exact_mod_cast hc).trans_le
    (abs_enclosure _ _ _ (signed_enclosure a j N r lo hi ha hx)).1

/-- Exact conversion from integer square-root certificates at scale S. -/
theorem square_grid (r pl ph : ℚ) (L H S : ℕ) (hS : 0<S)
    (hl : (L:ℚ)^2≤r*pl*(S:ℚ)^2)
    (hh : r*ph*(S:ℚ)^2≤(H:ℚ)^2) :
    ((L:ℚ)/(S:ℚ))^2≤r*pl ∧ r*ph≤((H:ℚ)/(S:ℚ))^2 := by
  have hs : 0<(S:ℚ)^2 := by positivity
  rw [div_pow,div_pow]
  exact ⟨(div_le_iff₀ hs).2 hl,(le_div_iff₀ hs).2 hh⟩

end Manuscript15.FiniteIntervalBridge

#print axioms Manuscript15.FiniteIntervalBridge.normalized_enclosure
#print axioms Manuscript15.FiniteIntervalBridge.signed_enclosure
#print axioms Manuscript15.FiniteIntervalBridge.abs_enclosure
#print axioms Manuscript15.FiniteIntervalBridge.finite_below_one
#print axioms Manuscript15.FiniteIntervalBridge.finite_separation
#print axioms Manuscript15.FiniteIntervalBridge.finite_above_one
#print axioms Manuscript15.FiniteIntervalBridge.square_grid
