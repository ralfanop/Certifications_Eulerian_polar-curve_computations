import Mathlib

/-! Independent arithmetic input for the Hasse-Weil L-function of
the minimal model y²+y=x³-7 (conductor 27). The coefficients are
defined from residue-field point counts, without Gamma constants.
The analytic continuation and equality of the central value to
the real period are not asserted by this module. -/

namespace Manuscript15.Fermat432IndependentLSeries20261201

def affinePoints (p : ℕ) : Finset (Fin p × Fin p) :=
  Finset.univ.filter fun q =>
    (q.2.val ^ 2 + q.2.val + 7) % p = q.1.val ^ 3 % p

def frobeniusTrace (p : ℕ) : ℤ :=
  (p : ℤ) - ((affinePoints p).card : ℤ)

def primePowerCoeff (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => if p = 3 then 0 else frobeniusTrace p
  | n+2 => if p = 3 then 0 else
      frobeniusTrace p * primePowerCoeff p (n+1) -
        (p : ℤ) * primePowerCoeff p n

theorem trace_two : frobeniusTrace 2 = 0 := by decide
theorem trace_five : frobeniusTrace 5 = 0 := by decide
theorem trace_seven : frobeniusTrace 7 = -1 := by decide
theorem trace_eleven : frobeniusTrace 11 = 0 := by decide
theorem trace_thirteen : frobeniusTrace 13 = 5 := by decide
theorem local_two_squared : primePowerCoeff 2 2 = -2 := by
  simp [primePowerCoeff,trace_two]
theorem local_seven_squared : primePowerCoeff 7 2 = -6 := by
  norm_num [primePowerCoeff,trace_seven]
theorem local_bad_prime (n : ℕ) : primePowerCoeff 3 (n+1) = 0 := by
  cases n <;> simp [primePowerCoeff]

noncomputable def dirichletCoeff (n : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, primePowerCoeff p (n.factorization p)

noncomputable def dirichletSeries (s : ℂ) : ℂ :=
  ∑' n : ℕ, (dirichletCoeff (n+1) : ℂ) / ((n+1 : ℕ) : ℂ) ^ s

theorem coefficient_one : dirichletCoeff 1 = 1 := by
  simp [dirichletCoeff]

end Manuscript15.Fermat432IndependentLSeries20261201

#print axioms Manuscript15.Fermat432IndependentLSeries20261201.trace_two
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.trace_five
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.trace_seven
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.trace_eleven
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.trace_thirteen
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.local_two_squared
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.local_seven_squared
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.local_bad_prime
#print axioms Manuscript15.Fermat432IndependentLSeries20261201.coefficient_one
