import SpecialImaginaryPoint.EulerianPascalPadicCoefficients

/-! M14.130 (255), (264–266), (271–272).
The actual p-adic F in the z variable, its convergent tail and its
substitution into the lattice Green function. The final z valuation
lemma is explicitly conditional on the strict residual bound; that
bound is the separate arithmetic composition still to be proved. -/
open scoped BigOperators
open Filter Topology
namespace Manuscript14PascalPadic
variable {p : ℕ} [Fact p.Prime]
noncomputable section
set_option maxHeartbeats 2000000

def Fpadic (z : ℚ_[p]) : ℚ_[p] :=
  ∑' k : ℕ, cCoeff k*z^k

def aPoly (n : ℕ) (z : ℚ_[p]) : ℚ_[p] :=
  ∑ k ∈ Finset.range ((p^n-1)/2+1), aCoeff ((p:ℚ_[p])^n) k*z^k

def dPoly (n : ℕ) (z : ℚ_[p]) : ℚ_[p] :=
  ∑ k ∈ Finset.range ((p^n-1)/2+1), bCoeff ((p:ℚ_[p])^n) k*z^k

theorem norm_two_unit (hpodd : 2 < p) : ‖(2:ℚ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hc : p.Coprime 2 := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    exact (not_le_of_gt hpodd) (Nat.le_of_dvd (by decide) h)
  simpa using (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).2 hc

theorem norm_sixteen_unit (hpodd : 2 < p) : ‖(16:ℚ_[p])‖ = 1 := by
  rw [show (16:ℚ_[p])=(2:ℚ_[p])^4 by norm_num,norm_pow,norm_two_unit hpodd,one_pow]

theorem cCoeff_integral_norm (hpodd : 2 < p) (k : ℕ) :
    ‖cCoeff (p:=p) k‖ ≤ 1 := by
  unfold cCoeff
  rw [norm_div,norm_pow,norm_sixteen_unit hpodd,one_pow,div_one]
  exact greenCoeff_norm_le_one k

theorem Fpadic_summable (hpodd : 2 < p) (z : ℚ_[p]) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => cCoeff k*z^k) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro k
  rw [norm_mul,norm_pow]
  simpa using mul_le_mul_of_nonneg_right (cCoeff_integral_norm hpodd k)
    (pow_nonneg (norm_nonneg z) k)

theorem Fpadic_tail (hpodd : 2 < p) (z : ℚ_[p]) (hz : ‖z‖ < 1) (M : ℕ) :
    ‖∑' k : ℕ, cCoeff (k+M)*z^(k+M)‖ ≤ ‖z‖^M := by
  let f : ℕ → ℚ_[p] := fun k => cCoeff (k+M)*z^(k+M)
  have hs : Summable f := (summable_nat_add_iff M).2 (Fpadic_summable hpodd z hz)
  have hf : ∀ k, ‖f k‖ ≤ ‖z‖^M := by
    intro k
    dsimp [f]
    rw [norm_mul,norm_pow,pow_add]
    calc
      _ ≤ 1*(‖z‖^k*‖z‖^M) := mul_le_mul_of_nonneg_right
        (cCoeff_integral_norm hpodd _) (by positivity)
      _ ≤ ‖z‖^M := by
        rw [one_mul]
        simpa using mul_le_mul_of_nonneg_right
          (pow_le_one₀ (norm_nonneg z) hz.le : ‖z‖^k≤1)
          (pow_nonneg (norm_nonneg z) M)
  exact tail_limit_norm_le f _ (by positivity) hf hs.hasSum.tendsto_sum_nat

theorem Fpadic_remainder (hpodd : 2 < p) (z : ℚ_[p]) (hz : ‖z‖ < 1) (M : ℕ) :
    ‖Fpadic z - ∑ k ∈ Finset.range M, cCoeff k*z^k‖ ≤ ‖z‖^M := by
  have h := (Fpadic_summable hpodd z hz).sum_add_tsum_nat_add M
  change (∑ k ∈ Finset.range M, cCoeff k*z^k) +
    (∑' k : ℕ, cCoeff (k+M)*z^(k+M)) = Fpadic z at h
  rw [← h,add_sub_cancel_left]
  exact Fpadic_tail hpodd z hz M

theorem Fpadic_close_to_one (hpodd : 2 < p) (z : ℚ_[p]) (hz : ‖z‖ < 1) :
    ‖Fpadic z-1‖ ≤ ‖z‖ := by
  simpa [cCoeff,greenCoeff] using Fpadic_remainder hpodd z hz 1

theorem actual_green_substitution (q : ℚ_[p]) :
    Fpadic (16*q^2) = greenR q := by
  unfold Fpadic greenR
  apply tsum_congr
  intro k
  unfold cCoeff
  rw [mul_pow,← pow_mul]
  have hn : (16:ℚ_[p])^k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hn] <;> ring

theorem actual_casper_product (n : ℕ) (z : ℚ_[p]) :
    casperU n z = aPoly n z*dPoly n z := rfl

theorem leading_z_valuation (hpodd : 2 < p) (n : ℕ) (z : ℚ_[p]) (hz : z≠0) :
    ((-(p:ℚ_[p])^n*z)/2).valuation = (n:ℤ)+z.valuation := by
  have hp : p.Prime := Fact.out
  have hpne : (p:ℚ_[p])≠0 := by exact_mod_cast hp.ne_zero
  have h2 : (2:ℚ_[p])≠0 := by norm_num
  have h2v : (2:ℚ_[p]).valuation=0 := by
    rw [valuation_eq_of_norm_eq h2 one_ne_zero (by rw [norm_two_unit hpodd,norm_one]),
      Padic.valuation_one]
  have h : (-(p:ℚ_[p])^n*z)/2*2 = -(p:ℚ_[p])^n*z :=
    div_mul_cancel₀ _ h2
  have hnum : -(p:ℚ_[p])^n*z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hpne)) hz
  have hneg : (-(p:ℚ_[p])^n).valuation = ((p:ℚ_[p])^n).valuation :=
    valuation_eq_of_norm_eq (neg_ne_zero.mpr (pow_ne_zero _ hpne)) (pow_ne_zero _ hpne) (norm_neg _)
  have hv := congrArg Padic.valuation h
  rw [Padic.valuation_mul (div_ne_zero hnum h2) h2,h2v,
    Padic.valuation_mul (neg_ne_zero.mpr (pow_ne_zero _ hpne)) hz,
    hneg,Padic.valuation_pow,Padic.valuation_p,mul_one,add_zero] at hv
  exact hv

theorem actual_z_valuation_of_strict_remainder (hpodd : 2 < p)
    (n : ℕ) (z : ℚ_[p]) (hz : z≠0)
    (hrem : ‖casperU n z-Fpadic z^2- (-(p:ℚ_[p])^n*z/2)‖ <
       ‖-(p:ℚ_[p])^n*z/2‖) :
    (casperU n z-Fpadic z^2).valuation = (n:ℤ)+z.valuation := by
  have hp : p.Prime := Fact.out
  have hpne : (p:ℚ_[p])≠0 := by exact_mod_cast hp.ne_zero
  let a : ℚ_[p] := -(p:ℚ_[p])^n*z/2
  let e : ℚ_[p] := casperU n z-Fpadic z^2-a
  have ha : a≠0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hpne)) hz) (by norm_num)
  have h := valuation_add_small ha (show ‖e‖ < ‖a‖ from hrem)
  have he : a+e=casperU n z-Fpadic z^2 := by dsimp [a,e]; ring
  rw [he] at h
  exact h.trans (leading_z_valuation hpodd n z hz)

end
end Manuscript14PascalPadic

#print axioms Manuscript14PascalPadic.norm_two_unit
#print axioms Manuscript14PascalPadic.norm_sixteen_unit
#print axioms Manuscript14PascalPadic.cCoeff_integral_norm
#print axioms Manuscript14PascalPadic.Fpadic_summable
#print axioms Manuscript14PascalPadic.Fpadic_tail
#print axioms Manuscript14PascalPadic.Fpadic_remainder
#print axioms Manuscript14PascalPadic.Fpadic_close_to_one
#print axioms Manuscript14PascalPadic.actual_green_substitution
#print axioms Manuscript14PascalPadic.actual_casper_product
#print axioms Manuscript14PascalPadic.leading_z_valuation
#print axioms Manuscript14PascalPadic.actual_z_valuation_of_strict_remainder
