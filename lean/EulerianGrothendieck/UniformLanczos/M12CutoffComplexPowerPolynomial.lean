import UniformLanczos.M12CutoffComplexOperator
noncomputable section
open Set Finset Complex
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffPolynomialPower
open UniformLanczos.M12CutoffComplexOperator

namespace UniformLanczos.M12CutoffComplexPowerPolynomial

/-- The actual complex cutoff uses precisely the evaluated real bond
polynomial; no independent complex bond sequence is introduced. -/
theorem complex_bond_eval (b : Profiles) (a : ℝ) (Q R : ℕ) (w : ℂ) (m : ℤ) :
    (cutBond b a Q R m).eval₂ Complex.ofRealHom w =
      ∑ k∈range (Q+1), w^k*((cutBond b a Q R m).coeff k:ℂ) := by
  let P := cutBond b a Q R m
  have hs : P.support ⊆ range (Q+1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)).trans
        (cutoff_bond_degree b a Q R m)))
  change P.eval₂ Complex.ofRealHom w = _
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_eq_of_subset
    (fun k a => Complex.ofRealHom a*w^k) (by intro k; simp) hs]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem complex_cutoff_apply (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w : ℂ) (x : H) (m : ℤ) :
    cutoffComplexOperator b a Q R w x m =
      (cutBond b a Q R m).eval₂ Complex.ofRealHom w*x (m-1)+
      (cutBond b a Q R (m+1)).eval₂ Complex.ofRealHom w*x (m+1) := by
  unfold cutoffComplexOperator
  simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,
    ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [complex_bond_eval,complex_bond_eval,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cutoff_coeff_op_apply b a Q R k (by have := Finset.mem_range.mp hk; omega)]
  ring

theorem complex_power_polynomial (b : Profiles) (a : ℝ) (Q R : ℕ)
    (w : ℂ) (n : ℕ) (i j : ℤ) :
    entry ((cutoffComplexOperator b a Q R w)^n) i j =
      (polynomialPowerEntry (cutBond b a Q R) n i j).eval₂ Complex.ofRealHom w := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=j
    · subst i; simp [entry,polynomialPowerEntry,lp.single_apply,Pi.single_apply]
    · simp [entry,polynomialPowerEntry,lp.single_apply,Pi.single_apply,h,Ne.symm h]
  | succ n ih =>
    rw [pow_succ']
    change cutoffComplexOperator b a Q R w
      (((cutoffComplexOperator b a Q R w)^n) (lp.single 2 j 1)) i = _
    rw [complex_cutoff_apply]
    change (cutBond b a Q R i).eval₂ Complex.ofRealHom w*
      entry ((cutoffComplexOperator b a Q R w)^n) (i-1) j+
      (cutBond b a Q R (i+1)).eval₂ Complex.ofRealHom w*
      entry ((cutoffComplexOperator b a Q R w)^n) (i+1) j = _
    rw [ih,ih,polynomialPowerEntry,Polynomial.eval₂_add,Polynomial.eval₂_mul,
      Polynomial.eval₂_mul]

end UniformLanczos.M12CutoffComplexPowerPolynomial
#print axioms UniformLanczos.M12CutoffComplexPowerPolynomial.complex_bond_eval
#print axioms UniformLanczos.M12CutoffComplexPowerPolynomial.complex_cutoff_apply
#print axioms UniformLanczos.M12CutoffComplexPowerPolynomial.complex_power_polynomial
