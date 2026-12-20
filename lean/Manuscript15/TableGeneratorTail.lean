import Manuscript15.TableGeneratorCTable
noncomputable section
open Finset
open Manuscript15.CentralSlopeGenerators
open Manuscript15.RationalTail42

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Manuscript15.TableGeneratorBridge

theorem binom_ident (a : ℚ) (n : ℕ) : binomQ a n = Ring.choose a n := by
  induction n with
  | zero => simp [binomQ]
  | succ n ih =>
    rw [binomQ,ih]
    have h := Ring.choose_smul_choose a (n:=n+1) (k:=n) (Nat.le_succ n)
    rw [Nat.choose_succ_self_right,show n+1-n=1 by omega,Ring.choose_one_right] at h
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    apply (div_eq_iff (by positivity : (n:ℚ)+1≠0)).2
    linarith

theorem shifted_table (a b : ℚ) (j : ℕ) (hj : j<30) :
    shiftedCoeff a b j = shiftQ a b j := by
  unfold shiftedCoeff shiftQ
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [c_table k (by omega),binom_ident]

theorem d_table (j : ℕ) (hj : j<30) : d j = dTab j := by
  rw [d,shifted_table _ _ j hj,← odd_shift_table j hj]

theorem e_table (j : ℕ) (hj : j<30) : e j = eTab j := by
  rw [e,shifted_table _ _ j hj,← even_shift_table j hj]

theorem tail_table (a aT : ℕ → ℚ) (h : ∀ j<30, a j=aT j) (j : ℕ) (hj : j≤21) :
    tailError a j = tailError aT j := by
  unfold tailError
  apply congrArg₂ (· + ·) _ rfl
  apply congrArg₂ (· + ·) _ rfl
  apply Finset.sum_congr rfl
  intro i hi
  rw [h (j+1+i) (by have hh:=Finset.mem_range.mp hi; omega)]

theorem odd_tail_actual (j : ℕ) (h1 : 1≤j) (h2 : j≤21) :
    tailError d j < |d j| ∧ d j*d (j-1)<0 := by
  rw [tail_table d dTab d_table j h2,d_table j (by omega),d_table (j-1) (by omega)]
  exact odd_tail42 j h1 h2

theorem even_tail_actual (j : ℕ) (h1 : 1≤j) (h2 : j≤21) :
    tailError e j < |e j| ∧ e j*e (j-1)<0 := by
  rw [tail_table e eTab e_table j h2,e_table j (by omega),e_table (j-1) (by omega)]
  exact even_tail42 j h1 h2

end Manuscript15.TableGeneratorBridge
