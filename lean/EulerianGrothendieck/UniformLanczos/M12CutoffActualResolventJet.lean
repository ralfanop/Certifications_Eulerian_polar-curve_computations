import UniformLanczos.M12CutoffPerturbationNorm
import UniformLanczos.M12CutoffComplexExponentialPolynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter Complex
open scoped Topology
open M12BilateralJacobi M12AnalyticResolvent M12JacobiPropagation
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffBoundedCoefficientOperator
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.M12CutoffRecursiveGrowth
namespace UniformLanczos.M12CutoffActualResolventJet

/-- Actual bounded polynomial, analytic in the complex perturbation. -/
theorem cutoff_operator_analytic (b : Profiles) (a : ℝ) (Q R : ℕ) (w : ℂ) :
    AnalyticAt ℂ (cutoffComplexOperator b a Q R) w := by
  unfold cutoffComplexOperator
  have he : (fun t : ℂ => ∑ k ∈ range (Q+1), t^k • cutoffCoeffOp b a Q R k) =
      ∑ k ∈ range (Q+1), (fun t : ℂ => t^k • cutoffCoeffOp b a Q R k) := by
    funext t
    rw [Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ (fun k _ => (analyticAt_id.pow k).smul analyticAt_const)

/-- Analyticity is obtained on the actual frozen spectral exterior,
not merely outside a large circle. -/
theorem cutoff_resolvent_analytic (b : Profiles) (a : ℝ) (Q R : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (z : ℂ)
    (hz : z ∈ frozenDomain (b 0 a)) :
    AnalyticAt ℂ (fun w : ℂ => resolvent (cutoffComplexOperator b a Q R w) z) 0 := by
  let F : ℂ → Op := fun w => z • (1:Op)-cutoffComplexOperator b a Q R w
  have hF : AnalyticAt ℂ F 0 := analyticAt_const.sub (cutoff_operator_analytic b a Q R 0)
  have hu : IsUnit (F 0) := by
    unfold F
    rw [cutoff_complex_zero b a Q R h0 h1,← Algebra.algebraMap_eq_smul_one]
    exact frozen_domain_resolvent (b 0 a) h0 h1 z hz
  have hi : AnalyticAt ℂ Ring.inverse (F 0) :=
    analyticOnNhd_inverse (𝕜 := ℂ) (F 0) hu
  simpa only [Function.comp_def,F,resolvent,Algebra.algebraMap_eq_smul_one] using hi.comp hF

theorem cutoff_inverse_near_zero (b : Profiles) (a : ℝ) (Q R : ℕ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (z : ℂ)
    (hz : z ∈ frozenDomain (b 0 a)) :
    ∀ᶠ w : ℂ in 𝓝 0,
      (z • (1:Op)-cutoffComplexOperator b a Q R w) *
        resolvent (cutoffComplexOperator b a Q R w) z = 1 := by
  let F : ℂ → Op := fun w => z • (1:Op)-cutoffComplexOperator b a Q R w
  have hc : Continuous F := continuous_const.sub (cutoff_complex_continuous b a Q R)
  have hu : IsUnit (F 0) := by
    unfold F
    rw [cutoff_complex_zero b a Q R h0 h1,← Algebra.algebraMap_eq_smul_one]
    exact frozen_domain_resolvent (b 0 a) h0 h1 z hz
  have he : ∀ᶠ w in 𝓝 (0:ℂ), IsUnit (F w) :=
    (Units.isOpen.preimage hc).mem_nhds hu
  filter_upwards [he] with w hw
  have h' : z ∈ resolventSet ℂ (cutoffComplexOperator b a Q R w) := by
    rw [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one]
    exact hw
  exact (resolvent_inverse_equations _ _ h').1

/-- Ordered operator coefficients of the bounded-cutoff inverse. -/
def operatorJet (T : Op) (L : ℕ → Op) : ℕ → Op
  | 0 => T
  | n+1 => ∑ k : Fin (n+1), T*(L (k.val+1)*operatorJet T L (n-k.val))
termination_by n => n
decreasing_by omega

/-- Exact entry of one bounded insertion, in the manuscript's absolute
lattice coordinates. -/
theorem cutoff_insertion_entry (b : Profiles) (a : ℝ) (Q R k : ℕ)
    (hk : k≤Q) (T U : Op) (i j : ℤ) :
    entry (T*(cutoffCoeffOp b a Q R k*U)) i j =
      localAction (fun x y => entry T x y)
        (fun m => (cutBond b a Q R m).coeff k) (fun m => entry U m j) i := by
  change T (cutoffCoeffOp b a Q R k (U (lp.single 2 j 1))) i = _
  rw [absolute_kernel_apply]
  unfold localAction
  apply tsum_congr
  intro m
  rw [cutoff_coeff_op_apply b a Q R k hk]
  rfl

/-- The exact operator recursion and the literal recursive kernel are
identical at every coefficient through the cutoff order. -/
theorem cutoff_operator_jet_entry (b : Profiles) (a : ℝ) (Q R n : ℕ)
    (hn : n≤Q) (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2) (z : ℂ)
    (hz : z ∈ frozenDomain (b 0 a)) (i j : ℤ) :
    entry (operatorJet (resolvent (J (frozenBonds (b 0 a) h0 h1)) z)
      (cutoffCoeffOp b a Q R) n) i j = cutoffJet b a z Q R n i j := by
  let T := resolvent (J (frozenBonds (b 0 a) h0 h1)) z
  have hK (x y : ℤ) : entry T x y = frozenKernel (b 0 a) z x y :=
    (frozen_kernel_actual_inverse (b 0 a) h0 h1 z
      (frozen_domain_avoids_symbol (b 0 a) h0 z hz)
      (frozen_domain_resolvent (b 0 a) h0 h1 z hz) x y).symm
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases n with
    | zero =>
      rw [operatorJet,cutoffJet,cutoffRec]
      exact hK i j
    | succ n =>
      rw [operatorJet,cutoffJet,cutoffRec]
      rw [← entryMap_apply, map_sum]
      simp only [entryMap_apply]
      apply Finset.sum_congr rfl
      intro k hk
      rw [cutoff_insertion_entry b a Q R (k.val+1) (by omega)]
      have hprev (m : ℤ) :
          entry (operatorJet T (cutoffCoeffOp b a Q R) (n-k.val)) m j =
            cutoffJet b a z Q R (n-k.val) m j :=
        ih (n-k.val) (by omega) (by omega) m
      change localAction (fun x y => entry T x y)
          (fun m => (cutBond b a Q R m).coeff (k.val+1))
          (fun m => entry (operatorJet T (cutoffCoeffOp b a Q R) (n-k.val)) m j) i =
        localAction (frozenKernel (b 0 a) z)
          (fun m => (cutBond b a Q R m).coeff (k.val+1))
          (fun m => cutoffRec (frozenKernel (b 0 a) z)
            (fun l m => (cutBond b a Q R m).coeff l) (n-k.val) m j) i
      rw [show (fun x y => entry T x y) = frozenKernel (b 0 a) z from
        funext (fun x => funext (hK x))]
      congr 1
      funext m
      exact hprev m

end UniformLanczos.M12CutoffActualResolventJet
#print axioms UniformLanczos.M12CutoffActualResolventJet.cutoff_operator_analytic
#print axioms UniformLanczos.M12CutoffActualResolventJet.cutoff_resolvent_analytic
#print axioms UniformLanczos.M12CutoffActualResolventJet.cutoff_inverse_near_zero
#print axioms UniformLanczos.M12CutoffActualResolventJet.cutoff_insertion_entry
#print axioms UniformLanczos.M12CutoffActualResolventJet.cutoff_operator_jet_entry
