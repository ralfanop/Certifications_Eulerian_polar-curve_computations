import UniformLanczos.M12CutoffActualResolventJet
import EulerianGrothendieck.M12NormalizedTaylorCore20261215

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter Complex
open scoped Topology
open M12BilateralJacobi M12AnalyticResolvent M12JacobiPropagation M12NormalizedCauchy
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12CutoffActualResolventJet
namespace UniformLanczos.M12CutoffActualTaylor

def factor (b : Profiles) (a : ℝ) (Q R : ℕ) (z w : ℂ) : Op :=
  z • (1:Op)-cutoffComplexOperator b a Q R w

def inverse (b : Profiles) (a : ℝ) (Q R : ℕ) (z w : ℂ) : Op :=
  resolvent (cutoffComplexOperator b a Q R w) z

theorem cutoff_derivative_succ (b : Profiles) (a : ℝ) (Q R n : ℕ) :
    iteratedDeriv (n+1) (cutoffComplexOperator b a Q R) (0:ℂ) =
      if n<Q then ((n+1).factorial:ℂ) • cutoffCoeffOp b a Q R (n+1) else 0 := by
  have he : cutoffComplexOperator b a Q R =
      fun w => cutoffCoeffOp b a Q R 0 +
        ∑ k∈range Q, w^(k+1) • cutoffCoeffOp b a Q R (k+1) := by
    funext w
    unfold cutoffComplexOperator
    rw [Finset.sum_range_succ']
    simp only [pow_zero,one_smul,add_comm]
  rw [he,iteratedDeriv_const_add (by omega : 0<n+1)]
  rw [iteratedDeriv_fun_sum (fun k _ => by fun_prop)]
  have ht (k : ℕ) :
      iteratedDeriv (n+1) (fun w : ℂ => w^(k+1) • cutoffCoeffOp b a Q R (k+1)) 0 =
        if k=n then ((n+1).factorial:ℂ) • cutoffCoeffOp b a Q R (n+1) else 0 := by
    rw [iteratedDeriv_smul_const (by fun_prop),iteratedDeriv_fun_pow_zero]
    by_cases h : k=n
    · subst k
      simp
    · have h' : n+1≠k+1 := by omega
      rw [if_neg h',if_neg h,Nat.cast_zero]
      exact zero_smul ℂ _
  simp_rw [ht]
  simp [Finset.sum_ite_eq']

theorem factor_taylor_zero (b : Profiles) (a : ℝ) (Q R : ℕ) (z : ℂ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) :
    taylor (factor b a Q R z) 0 = z • (1:Op)-J (frozenBonds (b 0 a) h0 h1) := by
  rw [taylor_zero,factor,cutoff_complex_zero b a Q R h0 h1]

theorem factor_taylor_succ (b : Profiles) (a : ℝ) (Q R n : ℕ)
    (z : ℂ) (hn : n<Q) :
    taylor (factor b a Q R z) (n+1) = -cutoffCoeffOp b a Q R (n+1) := by
  unfold taylor factor
  rw [iteratedDeriv_const_sub (by omega : 0<n+1),iteratedDeriv_neg,
    cutoff_derivative_succ,if_pos hn,smul_neg,smul_smul]
  have h : ((n+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  rw [inv_mul_cancel₀ h,one_smul]

theorem inverse_taylor_zero (b : Profiles) (a : ℝ) (Q R : ℕ) (z : ℂ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) :
    taylor (inverse b a Q R z) 0 =
      resolvent (J (frozenBonds (b 0 a) h0 h1)) z := by
  rw [taylor_zero,inverse,cutoff_complex_zero b a Q R h0 h1]

theorem inverse_product_coeff (b : Profiles) (a : ℝ) (Q R n : ℕ) (z : ℂ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (hz : z∈frozenDomain (b 0 a)) :
    (∑ k∈range (n+1), taylor (factor b a Q R z) k *
      taylor (inverse b a Q R z) (n-k)) = if n=0 then 1 else 0 := by
  have hf : AnalyticAt ℂ (factor b a Q R z) 0 :=
    analyticAt_const.sub (cutoff_operator_analytic b a Q R 0)
  have hg : AnalyticAt ℂ (inverse b a Q R z) 0 :=
    cutoff_resolvent_analytic b a Q R h0 h1 z hz
  rw [← M12NormalizedCauchy.taylor_product _ _ n hf hg]
  have he : (fun w => factor b a Q R z w * inverse b a Q R z w) =ᶠ[𝓝 (0:ℂ)]
      (fun _ => (1:Op)) := cutoff_inverse_near_zero b a Q R h0 h1 z hz
  rw [taylor_congr _ _ he,taylor_const]

/-- Actual normalized inverse derivatives satisfy the exact all-order
recursion everywhere on the exterior of the frozen spectral interval. -/
theorem inverse_taylor_recursion (b : Profiles) (a : ℝ) (Q R n : ℕ) (z : ℂ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (hz : z∈frozenDomain (b 0 a))
    (hn : n<Q) :
    taylor (inverse b a Q R z) (n+1) =
      ∑ k : Fin (n+1), resolvent (J (frozenBonds (b 0 a) h0 h1)) z *
        (cutoffCoeffOp b a Q R (k.val+1)*taylor (inverse b a Q R z) (n-k.val)) := by
  let F := factor b a Q R z
  let G := inverse b a Q R z
  let A := J (frozenBonds (b 0 a) h0 h1)
  let T := resolvent A z
  have h := inverse_product_coeff b a Q R (n+1) z h0 h1 hz
  change (∑ i∈range (n+1+1), taylor F i*taylor G (n+1-i)) = _ at h
  rw [if_neg (Nat.succ_ne_zero n),Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero] at h
  have hsum : (∑ i∈range (n+1), taylor F (i+1)*taylor G (n+1-(i+1))) =
      -(∑ i∈range (n+1), cutoffCoeffOp b a Q R (i+1)*taylor G (n-i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiQ : i<Q := by have := Finset.mem_range.mp hi; omega
    rw [show taylor F (i+1) = -cutoffCoeffOp b a Q R (i+1) from factor_taylor_succ b a Q R i z hiQ,
      show n+1-(i+1)=n-i by omega,neg_mul]
  rw [hsum,show taylor F 0 = z • (1:Op)-A from factor_taylor_zero b a Q R z h0 h1] at h
  have he : (z • (1:Op)-A)*taylor G (n+1) =
      ∑ i∈range (n+1), cutoffCoeffOp b a Q R (i+1)*taylor G (n-i) :=
    eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)
  have hinv : T*(z • (1:Op)-A)=1 :=
    (resolvent_inverse_equations A z (frozen_domain_resolvent (b 0 a) h0 h1 z hz)).2
  have hh := congrArg (fun U : Op => T*U) he
  rw [← mul_assoc,hinv,one_mul,Finset.mul_sum] at hh
  change taylor G (n+1) = ∑ k : Fin (n+1),
    T*(cutoffCoeffOp b a Q R (k.val+1)*taylor G (n-k.val))
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => T*(cutoffCoeffOp b a Q R (i+1)*taylor G (n-i)))]
  exact hh

theorem inverse_taylor_operator_jet (b : Profiles) (a : ℝ) (Q R n : ℕ)
    (z : ℂ) (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (hz : z∈frozenDomain (b 0 a)) (hn : n≤Q) :
    taylor (inverse b a Q R z) n =
      operatorJet (resolvent (J (frozenBonds (b 0 a) h0 h1)) z) (cutoffCoeffOp b a Q R) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [inverse_taylor_zero b a Q R z h0 h1,operatorJet]
    | succ n =>
      rw [inverse_taylor_recursion b a Q R n z h0 h1 hz (by omega),operatorJet]
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih (n-k.val) (by omega) (by omega)]

/-- The literal cutoff kernel in the acceptance contract is the entry
of the actual Taylor coefficient of the bounded resolvent. -/
theorem actual_taylor_cutoff_jet (b : Profiles) (a : ℝ) (Q R n : ℕ)
    (z : ℂ) (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (hz : z∈frozenDomain (b 0 a)) (hn : n≤Q) (i j : ℤ) :
    entry (taylor (inverse b a Q R z) n) i j = cutoffJet b a z Q R n i j := by
  rw [inverse_taylor_operator_jet b a Q R n z h0 h1 hz hn]
  exact cutoff_operator_jet_entry b a Q R n hn h0 h1 z hz i j

end UniformLanczos.M12CutoffActualTaylor
#print axioms UniformLanczos.M12CutoffActualTaylor.cutoff_derivative_succ
#print axioms UniformLanczos.M12CutoffActualTaylor.factor_taylor_zero
#print axioms UniformLanczos.M12CutoffActualTaylor.factor_taylor_succ
#print axioms UniformLanczos.M12CutoffActualTaylor.inverse_taylor_zero
#print axioms UniformLanczos.M12CutoffActualTaylor.inverse_product_coeff
#print axioms UniformLanczos.M12CutoffActualTaylor.inverse_taylor_recursion
#print axioms UniformLanczos.M12CutoffActualTaylor.inverse_taylor_operator_jet
#print axioms UniformLanczos.M12CutoffActualTaylor.actual_taylor_cutoff_jet
