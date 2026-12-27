import M15_V607I_GlobalTransferAudit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The actual algebra of deck translation in inverse logarithmic and
iterated-logarithmic scales. All coefficients are explicit, independent
of frequency; the remainders are uniform whenever the relative
logarithmic displacement is bounded by one half. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Threshold

def chooseTailConstant (k N : ℕ) : ℝ :=
  ∑' m : ℕ, ((m+N+k).choose k:ℝ)*(1/2:ℝ)^m

theorem chooseTail_summable (k N : ℕ) :
    Summable (fun m : ℕ => ((m+N+k).choose k:ℝ)*(1/2:ℝ)^m) := by
  have h := (summable_nat_add_iff N).mpr
    (summable_choose_mul_geometric_of_norm_lt_one k (r:=(1/2:ℝ)) (by norm_num))
  have hh := h.mul_right ((1/2:ℝ)^N)⁻¹
  apply hh.congr
  intro m
  rw [pow_add]
  have he : (1/2:ℝ)^N≠0 := pow_ne_zero _ (by norm_num)
  field_simp [he] <;> ring

theorem chooseTailConstant_nonneg (k N : ℕ) : 0≤chooseTailConstant k N := by
  unfold chooseTailConstant
  exact tsum_nonneg (fun m => by positivity)

theorem inversePower_series_remainder (k N : ℕ) {z : ℂ} (hz : ‖z‖≤1/2) :
    ‖1/(1-z)^(k+1)-∑ m ∈ Finset.range N, ((m+k).choose k:ℂ)*z^m‖ ≤
      chooseTailConstant k N*‖z‖^N := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k (hz.trans_lt (by norm_num))
  let f := fun m : ℕ => ((m+k).choose k:ℂ)*z^m
  have hf : HasSum f (1/(1-z)^(k+1)) := h
  have ht := hf.summable.sum_add_tsum_nat_add N
  rw [hf.tsum_eq] at ht
  have he : 1/(1-z)^(k+1)-(∑ m ∈ Finset.range N,f m)=∑' m : ℕ, f (m+N) := by
    rw [← ht]; ring
  change ‖1/(1-z)^(k+1)-∑ m ∈ Finset.range N,f m‖≤_
  rw [he]
  have hnorm : Summable (fun m : ℕ => ‖f (m+N)‖) := by
    have hh := summable_choose_mul_geometric_of_norm_lt_one k (r:=‖z‖)
      (by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hz.trans_lt (by norm_num))
    apply ((summable_nat_add_iff N).mpr hh).congr
    intro m
    simp only [f,norm_mul,norm_pow,Complex.norm_natCast]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  have hcomp := (chooseTail_summable k N).mul_right (‖z‖^N)
  refine (Summable.tsum_le_tsum (fun m => ?_) hnorm hcomp).trans_eq ?_
  · simp only [f,norm_mul,norm_pow,Complex.norm_natCast,pow_add]
    have hm := pow_le_pow_left₀ (norm_nonneg _) hz m
    calc
      _ ≤ ((m+N+k).choose k:ℝ)*((1/2:ℝ)^m*‖z‖^N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
      _ = _ := by ring
  · rw [tsum_mul_right]
    rfl

def windingDisplacement (j : ℤ) : ℂ := (j:ℂ)*(2*Real.pi*I)
def shiftedLog (ell : ℝ) (j : ℤ) : ℂ := (ell:ℂ)-windingDisplacement j

def shiftedInversePolynomial (k N : ℕ) (ell : ℝ) (j : ℤ) : ℂ :=
  ∑ m ∈ Finset.range N, ((m+k).choose k:ℂ)*(windingDisplacement j)^m/(ell:ℂ)^(k+1+m)

theorem shiftedLog_factor {ell : ℝ} (he : 0<ell) (j : ℤ) :
    shiftedLog ell j=(ell:ℂ)*(1-windingDisplacement j/(ell:ℂ)) := by
  unfold shiftedLog
  field_simp [show (ell:ℂ)≠0 by exact_mod_cast he.ne']

theorem shiftedLog_nonzero {ell : ℝ} (he : 0<ell) (j : ℤ) :
    shiftedLog ell j≠0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [shiftedLog,windingDisplacement,Complex.mul_re,Complex.mul_im] at hre
  linarith

theorem shiftedInverse_hasSum (k : ℕ) {ell : ℝ} (he : 0<ell) (j : ℤ)
    (hj : ‖windingDisplacement j/(ell:ℂ)‖<1) :
    HasSum (fun m : ℕ => ((m+k).choose k:ℂ)*(windingDisplacement j)^m/(ell:ℂ)^(k+1+m))
      (1/(shiftedLog ell j)^(k+1)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hj).mul_left (1/(ell:ℂ)^(k+1))
  have he0 : (ell:ℂ)≠0 := by exact_mod_cast he.ne'
  have hz : 1-windingDisplacement j/(ell:ℂ)≠0 := by
    intro hh
    have h1 : windingDisplacement j/(ell:ℂ)=1 := by linear_combination -hh
    rw [h1,norm_one] at hj
    exact (lt_irrefl 1) hj
  rw [one_div_mul_one_div,← mul_pow,← shiftedLog_factor he] at h
  apply h.congr_fun
  intro m
  rw [div_pow,pow_add]
  field_simp [he0]

theorem shiftedInverse_remainder (k N : ℕ) {ell : ℝ} (he : 0<ell) (j : ℤ)
    (hj : ‖windingDisplacement j/(ell:ℂ)‖≤1/2) :
    ‖1/(shiftedLog ell j)^(k+1)-shiftedInversePolynomial k N ell j‖≤
      chooseTailConstant k N*‖windingDisplacement j‖^N/ell^(k+1+N) := by
  let z := windingDisplacement j/(ell:ℂ)
  let w := 1/(ell:ℂ)^(k+1)
  have he0 : (ell:ℂ)≠0 := by exact_mod_cast he.ne'
  have he1 : ‖(ell:ℂ)‖=ell := by rw [Complex.norm_real,Real.norm_of_nonneg he.le]
  have h := inversePower_series_remainder k N hj
  have hsum : shiftedInversePolynomial k N ell j =
      w*∑ m ∈ Finset.range N, ((m+k).choose k:ℂ)*z^m := by
    unfold shiftedInversePolynomial w z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [div_pow,pow_add]
    field_simp [he0]
  have hi : 1/(shiftedLog ell j)^(k+1)=w*(1/(1-z)^(k+1)) := by
    rw [shiftedLog_factor he j,mul_pow,one_div_mul_one_div]
  rw [hsum,hi,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  unfold w
  rw [norm_div,norm_div,norm_one,norm_pow,he1,div_pow,pow_add]
  ring

def shiftedIteratedPolynomial (N : ℕ) (ell : ℝ) (j : ℤ) : ℂ :=
  (Real.log ell:ℂ)-∑ m ∈ Finset.range N,(windingDisplacement j/(ell:ℂ))^m/(m:ℂ)

theorem shiftedIteratedLog_eq {ell : ℝ} (he : 0<ell) (j : ℤ) :
    Complex.log (shiftedLog ell j) =
      (Real.log ell:ℂ)+Complex.log (1-windingDisplacement j/(ell:ℂ)) := by
  have hne : 1-windingDisplacement j/(ell:ℂ)≠0 := by
    intro hh
    exact shiftedLog_nonzero he j (by rw [shiftedLog_factor he j,hh,mul_zero])
  rw [shiftedLog_factor he j,Complex.log_ofReal_mul he hne]

theorem neg_logTaylor_eq (N : ℕ) (z : ℂ) :
    Complex.logTaylor N (-z)=-(∑ m ∈ Finset.range N,z^m/(m:ℂ)) := by
  unfold Complex.logTaylor
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have he : (-1:ℂ)^(m+1)*(-z)^m=-(z^m) := by
    calc
      _ = (-1:ℂ)*((-1:ℂ)^m*(-z)^m) := by rw [pow_succ']; ring
      _ = _ := by simp [← mul_pow]
  rw [he,neg_div]

theorem shiftedIterated_remainder (N : ℕ) {ell : ℝ} (he : 0<ell) (j : ℤ)
    (hj : ‖windingDisplacement j/(ell:ℂ)‖≤1/2) :
    ‖Complex.log (shiftedLog ell j)-shiftedIteratedPolynomial (N+1) ell j‖ ≤
      2*‖windingDisplacement j‖^(N+1)/ell^(N+1) := by
  let z := windingDisplacement j/(ell:ℂ)
  have hz : ‖z‖<1 := hj.trans_lt (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le N (z:=-z) (by simpa using hz)
  rw [norm_neg,neg_logTaylor_eq,← sub_eq_add_neg] at h
  rw [sub_neg_eq_add] at h
  rw [shiftedIteratedLog_eq he j,shiftedIteratedPolynomial,add_sub_sub_cancel,sub_eq_add_neg]
  change ‖Complex.log (1-z)+∑ m ∈ Finset.range (N+1), z^m/(m:ℂ)‖≤_
  have h' : (1-‖z‖)⁻¹≤2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0<1-‖z‖)).mpr
    linarith
  refine h.trans ?_
  have hN : 1≤(N:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  calc
    _ ≤ (‖z‖^(N+1)*2)/((N:ℝ)+1) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity)) (by positivity)
    _ ≤ ‖z‖^(N+1)*2 := (div_le_self (by positivity) hN)
    _ = _ := by
      unfold z
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg he.le,div_pow]
      ring

end M15.Threshold
