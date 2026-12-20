import Manuscript15.TableGeneratorData
noncomputable section
open Finset
open Manuscript15.CentralSlopeGenerators
open Manuscript15.RationalTail42

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Manuscript15.TableGeneratorBridge

/-- Use the classical Bernoulli sum identity, not a new proof of it. -/
theorem bernStep (n : ℕ) (hn : 0<n) :
    bernoulli n = -(∑ k ∈ range n, ((n+1).choose k:ℚ)*bernoulli k)/(n+1:ℚ) := by
  have h := sum_bernoulli (n+1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right,
    if_neg (by omega : n+1≠1)] at h
  push_cast at h
  apply (eq_div_iff (by positivity : (n:ℚ)+1≠0)).2
  linarith

theorem bernTable (n : ℕ) (hn : n≤60) : bernoulli n = bernTab n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      norm_num [bernTab]
    · rw [bernStep n (by omega)]
      have he : (∑ k ∈ range n, ((n+1).choose k:ℚ)*bernoulli k) =
          ∑ k ∈ range n, ((n+1).choose k:ℚ)*bernTab k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < n := Finset.mem_range.mp hk
        have hk60 : k ≤ 60 := le_trans (Nat.le_of_lt hklt) hn
        rw [ih k hklt hk60]
      rw [he]
      interval_cases n <;>
        norm_num [bernTab, Finset.sum_range_succ, Nat.choose] <;> omega

theorem lambdaTable (l : ℕ) (hl : 2≤l) (hL : l≤30) :
    lam l = lamTab l := by
  unfold lam
  rw [bernTable (2*l) (by omega)]
  interval_cases l <;> norm_num [lamTab,bernTab,Nat.factorial]


end Manuscript15.TableGeneratorBridge
