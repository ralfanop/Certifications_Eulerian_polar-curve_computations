import Mathlib

noncomputable section
open Filter Set
open scoped Topology

namespace Manuscript15.EBTwoThreshold

def logTerm (l : ℕ) (mu : ℝ) (j : ℕ) : ℝ :=
  Real.log (1+mu^2/((j:ℝ)+l+1)^2)

def logTail (l : ℕ) (mu : ℝ) : ℝ := ∑' j, logTerm l mu j

def spectralTail (l : ℕ) (mu : ℝ) : ℝ :=
  ∏' j : ℕ, (1+mu^2/((j:ℝ)+l+1)^2)⁻¹

theorem logTerm_nonneg (l : ℕ) (mu : ℝ) (j : ℕ) : 0 ≤ logTerm l mu j := by
  unfold logTerm
  apply Real.log_nonneg
  have h : 0 ≤ mu^2/((j:ℝ)+l+1)^2 := by positivity
  linarith

theorem logTerm_bound (l : ℕ) (mu : ℝ) (j : ℕ) :
    logTerm l mu j ≤ mu^2/((j:ℝ)+l+1)^2 := by
  unfold logTerm
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+mu^2/((j:ℝ)+l+1)^2 by positivity)
  linarith

theorem logTerm_summable (l : ℕ) (mu : ℝ) : Summable (logTerm l mu) := by
  have h := (Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)
  have hs := (summable_nat_add_iff (l+1)).2 h
  have hg : Summable (fun j : ℕ => mu^2/((j:ℝ)+l+1)^2) := by
    convert hs.mul_left (mu^2) using 1
    funext j
    push_cast
    ring
  exact Summable.of_nonneg_of_le (logTerm_nonneg l mu) (logTerm_bound l mu) hg

theorem spectralTail_exp (l : ℕ) (mu : ℝ) :
    spectralTail l mu = Real.exp (-logTail l mu) := by
  have hf : ∀ j : ℕ, 0 < (1+mu^2/((j:ℝ)+l+1)^2)⁻¹ := fun j => by positivity
  have hs := (logTerm_summable l mu).hasSum.neg
  have hsum : HasSum (fun j : ℕ => Real.log ((1+mu^2/((j:ℝ)+l+1)^2)⁻¹)) (-logTail l mu) := by
    simpa only [Real.log_inv,logTerm,logTail] using hs
  exact (Real.hasProd_of_hasSum_log hf hsum).tprod_eq

theorem spectralTail_pos (l : ℕ) (mu : ℝ) : 0 < spectralTail l mu := by
  rw [spectralTail_exp]
  positivity

theorem logTerm_strict (l : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (j : ℕ) :
    logTerm l x j < logTerm l y j := by
  have hsq : x^2 < y^2 := by nlinarith
  unfold logTerm
  apply Real.log_lt_log (by positivity)
  have hden : 0 < ((j:ℝ)+l+1)^2 := by positivity
  have h := div_lt_div_of_pos_right hsq hden
  linarith

theorem spectralTail_strict (l : ℕ) : StrictAntiOn (spectralTail l) (Ici 0) := by
  intro x hx y hy hxy
  have h := Summable.tsum_lt_tsum
    (fun j => (logTerm_strict l x y hx hxy j).le)
    (logTerm_strict l x y hx hxy 0)
    (logTerm_summable l x) (logTerm_summable l y)
  rw [spectralTail_exp,spectralTail_exp]
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg h

theorem spectralTail_le_one (l : ℕ) (mu : ℝ) : spectralTail l mu ≤ 1 := by
  rw [spectralTail_exp,← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  exact neg_nonpos.mpr (tsum_nonneg (logTerm_nonneg l mu))

def normalizedThreshold (l : ℕ) (C mu : ℝ) : ℝ :=
  C*spectralTail l mu/(1+mu^2/((l:ℝ)+1)^2)^((l:ℝ)+1/2)

theorem normalizedThreshold_strict (l : ℕ) (C : ℝ) (hC : 0<C) :
    StrictAntiOn (normalizedThreshold l C) (Ici 0) := by
  intro x hx y hy hxy
  have ht := spectralTail_strict l hx hy hxy
  have hp : 0 < 1+x^2/((l:ℝ)+1)^2 := by positivity
  have hp' : 0 < 1+y^2/((l:ℝ)+1)^2 := by positivity
  have hs : x^2 ≤ y^2 := by nlinarith [show 0≤x from hx,show 0≤y from hy]
  have hb : 1+x^2/((l:ℝ)+1)^2 ≤ 1+y^2/((l:ℝ)+1)^2 :=
    by
      have hden : 0 ≤ ((l:ℝ)+1)^2 := by positivity
      have h := div_le_div_of_nonneg_right hs hden
      linarith
  unfold normalizedThreshold
  refine (div_le_div_of_nonneg_left (mul_nonneg hC.le (spectralTail_pos l y).le)
    (by positivity : 0 < (1+x^2/((l:ℝ)+1)^2)^((l:ℝ)+1/2))
    (Real.rpow_le_rpow hp.le hb (by positivity))).trans_lt ?_
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht hC) (by positivity)

/-- Equation (eb-inverse-two): uniqueness of the actual normalized spectral tail. -/
theorem two_threshold_unique (l : ℕ) (C x y : ℝ) (hC : 0<C)
    (hx : 0≤x) (hy : 0≤y)
    (h : normalizedThreshold l C x=normalizedThreshold l C y) : x=y :=
  (normalizedThreshold_strict l C hC).injOn hx hy h

theorem recover_scale_mass (l : ℕ) (a b m n : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hmu : m/a=n/b)
    (hI : a^2+m^2/((l:ℝ)+1)^2=b^2+n^2/((l:ℝ)+1)^2) :
    a=b ∧ m=n := by
  have hmn : m*b=n*a := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hmu
  have he : m=a*(n/b) := by
    field_simp [ne_of_gt hb]
    nlinarith
  have hfac : 0<1+(n/b)^2/((l:ℝ)+1)^2 := by positivity
  have hh : a^2*(1+(n/b)^2/((l:ℝ)+1)^2)=b^2*(1+(n/b)^2/((l:ℝ)+1)^2) := by
    calc
      _ = a^2+m^2/((l:ℝ)+1)^2 := by rw [he]; ring
      _ = b^2+n^2/((l:ℝ)+1)^2 := hI
      _ = _ := by field_simp [ne_of_gt hb] <;> ring
  have hsq := mul_right_cancel₀ (ne_of_gt hfac) hh
  have hab : a=b := by nlinarith
  exact ⟨hab,by rw [hab] at hmn; exact mul_right_cancel₀ (ne_of_gt hb) hmn⟩

end Manuscript15.EBTwoThreshold

#print axioms Manuscript15.EBTwoThreshold.logTerm_nonneg
#print axioms Manuscript15.EBTwoThreshold.logTerm_bound
#print axioms Manuscript15.EBTwoThreshold.logTerm_summable
#print axioms Manuscript15.EBTwoThreshold.spectralTail_exp
#print axioms Manuscript15.EBTwoThreshold.spectralTail_pos
#print axioms Manuscript15.EBTwoThreshold.logTerm_strict
#print axioms Manuscript15.EBTwoThreshold.spectralTail_strict
#print axioms Manuscript15.EBTwoThreshold.spectralTail_le_one
#print axioms Manuscript15.EBTwoThreshold.normalizedThreshold_strict
#print axioms Manuscript15.EBTwoThreshold.two_threshold_unique
#print axioms Manuscript15.EBTwoThreshold.recover_scale_mass
