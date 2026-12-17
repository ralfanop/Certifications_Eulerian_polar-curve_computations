import SpecialImaginaryPoint.M14PascalPicardFuchs

/-! Quantitative certified truncation estimates for the manuscript's
actual Gauss period, its first two analytic derivatives and the
lattice Green substitution, uniform on compact subdisks.
Classical geometric moment sums are imported from Mathlib. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.PascalTruncationBounds
open Manuscript14PascalComplexPeriod Manuscript14.PascalAnalyticDifferential
open Manuscript14.PascalPicardFuchs
open scoped BigOperators Topology

private theorem polynomial_geometric (r A B C : ℝ) (hr : 0≤r) (hr1 : r<1) :
    HasSum (fun n : ℕ=>(A+B*(n:ℝ)+C*(n:ℝ)^2)*r^n)
      (A/(1-r)+B*r/(1-r)^2+C*r*(1+r)/(1-r)^3) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h0 := (hasSum_geometric_of_lt_one hr hr1).mul_left A
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left B
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one hn).mul_left C
  convert (h0.add h1).add h2 using 1
  · funext n
    ring
  · rw [div_eq_mul_inv]
    ring

private theorem tail_estimate (a : ℕ → ℂ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) (N : ℕ) (A B C : ℝ)
    (ha : ∀ n : ℕ, ‖a (n+N)‖≤A+B*(n:ℝ)+C*(n:ℝ)^2) :
    ‖∑' n : ℕ,a (n+N)*z^(n+N)‖ ≤
      r^N*(A/(1-r)+B*r/(1-r)^2+C*r*(1+r)/(1-r)^3) := by
  have hb := (polynomial_geometric r A B C hr hr1).mul_left (r^N)
  have hle (n : ℕ) : ‖a (n+N)*z^(n+N)‖ ≤
      r^N*((A+B*(n:ℝ)+C*(n:ℝ)^2)*r^n) := by
    rw [norm_mul,norm_pow]
    have hnon := (norm_nonneg (a (n+N))).trans (ha n)
    calc
      _ ≤ (A+B*(n:ℝ)+C*(n:ℝ)^2)*r^(n+N) :=
        mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) hnon
      _ = _ := by rw [pow_add]; ring
  have hs : Summable (fun n : ℕ=>‖a (n+N)*z^(n+N)‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hle hb.summable
  exact (norm_tsum_le_tsum_norm hs).trans
    (hb.tsum_eq ▸ hs.tsum_le_tsum hle hb.summable)


def periodTrunc (N : ℕ) (z : ℂ) := ∑ n ∈ Finset.range N,coeff n*z^n
def periodTail (N : ℕ) (z : ℂ) := ∑' n : ℕ,coeff (n+N)*z^(n+N)

theorem period_split (N : ℕ) (z : ℂ) (hz : ‖z‖<1) :
    period z=periodTrunc N z+periodTail N z := by
  unfold period periodTrunc periodTail
  exact ((period_summable z hz).sum_add_tsum_nat_add N).symm

theorem period_tail_bound (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖periodTail N z‖≤r^N/(1-r) := by
  have he := tail_estimate coeff z r hr hr1 hz N 1 0 0 (by
    intro n
    simpa using coeff_norm_le_one (n+N))
  unfold periodTail
  convert he using 1 <;> simp [div_eq_mul_inv]

theorem period_approx (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖period z-periodTrunc N z‖≤r^N/(1-r) := by
  rw [period_split N z (hz.trans_lt hr1),add_sub_cancel_left]
  exact period_tail_bound N z r hr hr1 hz

def firstTrunc (N : ℕ) (z : ℂ) := ∑ n ∈ Finset.range N,firstCoeff n*z^n
def firstTail (N : ℕ) (z : ℂ) := ∑' n : ℕ,firstCoeff (n+N)*z^(n+N)

theorem first_split (N : ℕ) (z : ℂ) (hz : ‖z‖<1) :
    firstSeries z=firstTrunc N z+firstTail N z := by
  unfold firstSeries firstTrunc firstTail
  exact ((first_summable z hz).sum_add_tsum_nat_add N).symm

theorem first_tail_bound (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖firstTail N z‖≤r^N*(((N:ℝ)+1)/(1-r)+r/(1-r)^2) := by
  have he := tail_estimate firstCoeff z r hr hr1 hz N ((N:ℝ)+1) 1 0 (by
    intro n
    have h := first_coeff_bound (n+N)
    push_cast at h
    linarith)
  unfold firstTail
  convert he using 1 <;> ring

theorem first_approx (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖firstSeries z-firstTrunc N z‖≤r^N*(((N:ℝ)+1)/(1-r)+r/(1-r)^2) := by
  rw [first_split N z (hz.trans_lt hr1),add_sub_cancel_left]
  exact first_tail_bound N z r hr hr1 hz

def secondTrunc (N : ℕ) (z : ℂ) := ∑ n ∈ Finset.range N,secondCoeff n*z^n
def secondTail (N : ℕ) (z : ℂ) := ∑' n : ℕ,secondCoeff (n+N)*z^(n+N)

theorem second_split (N : ℕ) (z : ℂ) (hz : ‖z‖<1) :
    secondSeries z=secondTrunc N z+secondTail N z := by
  unfold secondSeries secondTrunc secondTail
  exact ((second_summable z hz).sum_add_tsum_nat_add N).symm

theorem second_tail_bound (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖secondTail N z‖≤r^N*(((N:ℝ)+1)*((N:ℝ)+2)/(1-r)+(2*(N:ℝ)+3)*r/(1-r)^2+r*(1+r)/(1-r)^3) := by
  have he := tail_estimate secondCoeff z r hr hr1 hz N (((N:ℝ)+1)*((N:ℝ)+2)) (2*(N:ℝ)+3) 1 (by
    intro n
    have h := second_coeff_bound (n+N)
    push_cast at h
    nlinarith only [h])
  unfold secondTail
  convert he using 1 <;> ring

theorem second_approx (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖secondSeries z-secondTrunc N z‖≤r^N*(((N:ℝ)+1)*((N:ℝ)+2)/(1-r)+(2*(N:ℝ)+3)*r/(1-r)^2+r*(1+r)/(1-r)^3) := by
  rw [second_split N z (hz.trans_lt hr1),add_sub_cancel_left]
  exact second_tail_bound N z r hr hr1 hz

theorem derivative_approx (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖deriv period z-firstTrunc N z‖≤
      r^N*(((N:ℝ)+1)/(1-r)+r/(1-r)^2) := by
  rw [period_derivative z (hz.trans_lt hr1)]
  exact first_approx N z r hr hr1 hz

theorem second_derivative_approx (N : ℕ) (z : ℂ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hz : ‖z‖≤r) :
    ‖deriv (deriv period) z-secondTrunc N z‖≤
      r^N*(((N:ℝ)+1)*((N:ℝ)+2)/(1-r)+(2*(N:ℝ)+3)*r/(1-r)^2+
        r*(1+r)/(1-r)^3) := by
  rw [period_second z (hz.trans_lt hr1)]
  exact second_approx N z r hr hr1 hz

def greenTrunc (N : ℕ) (q : ℂ) :=
  ∑ n ∈ Finset.range N,(Nat.centralBinom n:ℂ)^2*q^(2*n)

theorem greenTrunc_substitution (N : ℕ) (q : ℂ) :
    greenTrunc N q=periodTrunc N (16*q^2) := by
  unfold greenTrunc periodTrunc
  apply Finset.sum_congr rfl
  intro n _
  rw [coeff_complex_formula,mul_pow,← pow_mul]
  field_simp [pow_ne_zero n (by norm_num : (16:ℂ)≠0)] <;> ring

theorem green_norm_subdisk (q : ℂ) (rho : ℝ) (hr : 0≤rho) (hq : ‖q‖≤rho) :
    ‖16*q^2‖≤16*rho^2 := by
  rw [norm_mul,norm_pow,show ‖(16:ℂ)‖=16 by norm_num]
  gcongr

theorem green_approx (N : ℕ) (q : ℂ) (rho : ℝ)
    (hr : 0≤rho) (hr1 : rho<1/4) (hq : ‖q‖≤rho) :
    ‖green q-greenTrunc N q‖≤(16*rho^2)^N/(1-16*rho^2) := by
  rw [← green_substitution q,greenTrunc_substitution]
  have he : 16*rho^2<1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1/4+rho by positivity)]
  exact period_approx N (16*q^2) (16*rho^2) (by positivity) he
    (green_norm_subdisk q rho hr hq)

def greenFirstTrunc (N : ℕ) (q : ℂ) := 32*q*firstTrunc N (16*q^2)
def greenSecondTrunc (N : ℕ) (q : ℂ) :=
  32*firstTrunc N (16*q^2)+1024*q^2*secondTrunc N (16*q^2)

def firstError (N : ℕ) (r : ℝ) := r^N*(((N:ℝ)+1)/(1-r)+r/(1-r)^2)
def secondError (N : ℕ) (r : ℝ) :=
  r^N*(((N:ℝ)+1)*((N:ℝ)+2)/(1-r)+(2*(N:ℝ)+3)*r/(1-r)^2+r*(1+r)/(1-r)^3)

theorem green_first_approx (N : ℕ) (q : ℂ) (rho : ℝ)
    (hr : 0≤rho) (hr1 : rho<1/4) (hq : ‖q‖≤rho) :
    ‖deriv green q-greenFirstTrunc N q‖≤32*rho*firstError N (16*rho^2) := by
  rw [green_derivative q (hq.trans_lt hr1),greenFirstTrunc,← mul_sub,norm_mul,norm_mul,
    show ‖(32:ℂ)‖=32 by norm_num]
  have he : 16*rho^2<1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1/4+rho by positivity)]
  have h := first_approx N (16*q^2) (16*rho^2) (by positivity) he
    (green_norm_subdisk q rho hr hq)
  unfold firstError
  exact mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) h (by positivity)
    (by positivity)

theorem green_second_approx (N : ℕ) (q : ℂ) (rho : ℝ)
    (hr : 0≤rho) (hr1 : rho<1/4) (hq : ‖q‖≤rho) :
    ‖deriv (deriv green) q-greenSecondTrunc N q‖≤
      32*firstError N (16*rho^2)+1024*rho^2*secondError N (16*rho^2) := by
  rw [green_second_derivative q (hq.trans_lt hr1),greenSecondTrunc]
  have h0 : 16*rho^2<1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1/4+rho by positivity)]
  have h1 := first_approx N (16*q^2) (16*rho^2) (by positivity) h0
    (green_norm_subdisk q rho hr hq)
  have h2 := second_approx N (16*q^2) (16*rho^2) (by positivity) h0
    (green_norm_subdisk q rho hr hq)
  have he : 32*firstSeries (16*q^2)+1024*q^2*secondSeries (16*q^2)-
      (32*firstTrunc N (16*q^2)+1024*q^2*secondTrunc N (16*q^2)) =
    32*(firstSeries (16*q^2)-firstTrunc N (16*q^2))+
      1024*q^2*(secondSeries (16*q^2)-secondTrunc N (16*q^2)) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_pow,
    show ‖(32:ℂ)‖=32 by norm_num,show ‖(1024:ℂ)‖=1024 by norm_num]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · unfold secondError
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg q) hq 2) (by norm_num)) h2 (by positivity) (by positivity)

end Manuscript14.PascalTruncationBounds

#print axioms Manuscript14.PascalTruncationBounds.periodTrunc
#print axioms Manuscript14.PascalTruncationBounds.periodTail
#print axioms Manuscript14.PascalTruncationBounds.period_split
#print axioms Manuscript14.PascalTruncationBounds.period_tail_bound
#print axioms Manuscript14.PascalTruncationBounds.period_approx
#print axioms Manuscript14.PascalTruncationBounds.firstTrunc
#print axioms Manuscript14.PascalTruncationBounds.firstTail
#print axioms Manuscript14.PascalTruncationBounds.first_split
#print axioms Manuscript14.PascalTruncationBounds.first_tail_bound
#print axioms Manuscript14.PascalTruncationBounds.first_approx
#print axioms Manuscript14.PascalTruncationBounds.secondTrunc
#print axioms Manuscript14.PascalTruncationBounds.secondTail
#print axioms Manuscript14.PascalTruncationBounds.second_split
#print axioms Manuscript14.PascalTruncationBounds.second_tail_bound
#print axioms Manuscript14.PascalTruncationBounds.second_approx
#print axioms Manuscript14.PascalTruncationBounds.derivative_approx
#print axioms Manuscript14.PascalTruncationBounds.second_derivative_approx
#print axioms Manuscript14.PascalTruncationBounds.greenTrunc
#print axioms Manuscript14.PascalTruncationBounds.greenTrunc_substitution
#print axioms Manuscript14.PascalTruncationBounds.green_norm_subdisk
#print axioms Manuscript14.PascalTruncationBounds.green_approx
#print axioms Manuscript14.PascalTruncationBounds.greenFirstTrunc
#print axioms Manuscript14.PascalTruncationBounds.greenSecondTrunc
#print axioms Manuscript14.PascalTruncationBounds.firstError
#print axioms Manuscript14.PascalTruncationBounds.secondError
#print axioms Manuscript14.PascalTruncationBounds.green_first_approx
#print axioms Manuscript14.PascalTruncationBounds.green_second_approx
