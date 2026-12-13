import UniformLanczos.M12CutoffBoundedCoefficientOperator
import UniformLanczos.M12CutoffRecursiveGrowth
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex
open M12BilateralJacobi
open Manuscript16.V166L2SpectralInverse
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedAffine20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.Theorem516ActualWalkAverages20261206 UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.M12CutoffOperatorPolynomial


def cutoffOperator (b : Profiles) (a : ℝ) (Q R : ℕ) (h : ℝ) : Op :=
  ∑ k∈range (Q+1), (h:ℂ)^k • cutoffCoeffOp b a Q R k

theorem cutoff_bond_eval_coeff (b : Profiles) (a h : ℝ) (Q R : ℕ) (m : ℤ) :
    (cutBond b a Q R m).eval h =
      ∑ k∈range (Q+1), h^k*(cutBond b a Q R m).coeff k := by
  by_cases hm : |(m:ℝ)|≤(R:ℝ)
  · simp only [cutBond,if_pos hm]
    unfold truncatedBond
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_monomial,mul_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r hr hne
      simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
    · exact fun hn => (hn hk).elim
  · simp only [cutBond,if_neg hm,Polynomial.eval_C]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      simp [Polynomial.coeff_C,hne,Ne.symm hne]
    · simp

theorem cutoff_operator_apply (b : Profiles) (a h : ℝ) (Q R : ℕ) (x : H) (m : ℤ) :
    cutoffOperator b a Q R h x m =
      ((cutBond b a Q R m).eval h:ℂ)*x (m-1)+
      ((cutBond b a Q R (m+1)).eval h:ℂ)*x (m+1) := by
  unfold cutoffOperator
  simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,
    ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [cutoff_bond_eval_coeff,cutoff_bond_eval_coeff]
  push_cast
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cutoff_coeff_op_apply b a Q R k (by have := Finset.mem_range.mp hk; omega)]
  ring

theorem cutoff_operator_zero (b : Profiles) (a : ℝ) (Q R : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) :
    cutoffOperator b a Q R 0=J (frozenBonds (b 0 a) h0 h1) := by
  unfold cutoffOperator
  rw [Finset.sum_eq_single 0]
  · simp [cutoff_zero_op b a Q R h0 h1]
  · intro k hk hne
    simp [zero_pow hne]
  · simp

end UniformLanczos.M12CutoffOperatorPolynomial
#print axioms UniformLanczos.M12CutoffOperatorPolynomial.cutoff_bond_eval_coeff
#print axioms UniformLanczos.M12CutoffOperatorPolynomial.cutoff_operator_apply
#print axioms UniformLanczos.M12CutoffOperatorPolynomial.cutoff_operator_zero
