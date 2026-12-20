import Manuscript15.TableGeneratorRecurrence
noncomputable section
open Finset
open Manuscript15.CentralSlopeGenerators
open Manuscript15.RationalTail42

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Manuscript15.TableGeneratorBridge

theorem c_table (j : ℕ) (hj : j<30) : c j = cTab j := by
  unfold c
  rw [p_table j hj]
  have hs : (qPoly j).support ⊆ range (2*j+1) := by
    intro r hr
    apply Finset.mem_range.mpr
    by_contra! h
    have hz : (qPoly j).coeff r=0 := by rw [qPoly_coeff,if_neg (by omega)]
    exact (Polynomial.mem_support_iff.mp hr) hz
  rw [Finset.sum_subset (f := fun r => (qPoly j).coeff r * G r) hs (fun r _ hr => by
    rw [Polynomial.notMem_support_iff.mp hr,zero_mul])]
  have he : (∑ r ∈ range (2*j+1), (qPoly j).coeff r*G r) =
      ∑ r ∈ range (2*j+1), qTab j r*G r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [qPoly_coeff,if_pos (by have h := Finset.mem_range.mp hr; omega)]
  rw [he]
  interval_cases j <;> norm_num [qTab,G,cTab,Finset.sum_range_succ,Nat.factorial]


end Manuscript15.TableGeneratorBridge
