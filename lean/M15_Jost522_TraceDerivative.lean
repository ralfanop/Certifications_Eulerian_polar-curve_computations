import M15_Jost522_TraceCyclic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation of powers of an affine, noncommuting operator pencil.
Every trace derivative is reduced to an actual continuous trace pairing. -/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology
open scoped InnerProductSpace
namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

def powD (A H : Op) : ℕ → Op
  | 0 => 0
  | n+1 => powD A H n*A + A^n*H

theorem powD_nuclear (A H : Op) (hh : Nuclear H) (n : ℕ) :
    Nuclear (powD A H n) := by
  induction n with
  | zero => exact Nuclear.zero'
  | succ n ih => exact (ih.right A).add' (hh.left _)

theorem powD_deriv {T : ℂ → Op} {H : Op} {z : ℂ}
    (hd : HasDerivAt T H z) (n : ℕ) :
    HasDerivAt (fun w => T w^n) (powD (T z) H n) z := by
  induction n with
  | zero => simpa [powD] using (hasDerivAt_const z (1:Op))
  | succ n ih =>
    simpa only [pow_succ,powD] using ih.mul hd

theorem trace_powD_mul (A H : Op) (hh : Nuclear H) (n : ℕ) :
    ∀ k : ℕ, tr e (powD A H (n+1)*A^k) =
      ((n+1:ℕ):ℂ)*tr e (A^(n+k)*H) := by
  induction n with
  | zero =>
    intro k
    simp only [powD,zero_mul,pow_zero,one_mul,zero_add,Nat.zero_add,Nat.cast_one]
    exact trace_cycle e hh _
  | succ n ih =>
    intro k
    rw [powD,add_mul,trace_add e ((powD_nuclear A H hh (n+1)).right _ |>.right _) ((hh.left _).right _)]
    have hleft : powD A H (n+1)*A*A^k = powD A H (n+1)*A^(k+1) := by
      rw [pow_succ',mul_assoc]
    rw [hleft,ih (k+1)]
    rw [trace_cycle e (hh.left (A^(n+1))) (A^k),← mul_assoc,← pow_add]
    rw [show n+(k+1) = n+1+k by omega,show k+(n+1) = n+1+k by omega]
    push_cast
    ring

theorem trace_powD_one (A H : Op) (hh : Nuclear H) (n : ℕ) :
    tr e (powD A H n*A) = (n:ℂ)*tr e (A^n*H) := by
  cases n with
  | zero => simp [powD,tr]
  | succ n =>
    simpa only [pow_one,Nat.add_comm] using trace_powD_mul e A H hh n 1

def affineM (M0 M1 : Op) (z : ℂ) : Op := M0 + z • M1
def affineA (G M0 M1 : Op) (z : ℂ) : Op := G*affineM M0 M1 z

theorem affineM_deriv (M0 M1 : Op) (z : ℂ) :
    HasDerivAt (affineM M0 M1) M1 z := by
  change HasDerivAt (fun w => M0+w • M1) M1 z
  simpa only [id,one_smul] using ((hasDerivAt_id z).smul_const M1).const_add M0

theorem affineA_deriv (G M0 M1 : Op) (z : ℂ) :
    HasDerivAt (affineA G M0 M1) (G*M1) z := by
  simpa [affineA] using (hasDerivAt_const z G).mul (affineM_deriv M0 M1 z)

theorem trace_affine_power_deriv (G M0 M1 : Op) (hG : Nuclear G) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => tr e (affineA G M0 M1 w^(n+1)))
      (((n+1:ℕ):ℂ)*tr e (affineA G M0 M1 z^n*(G*M1))) z := by
  obtain ⟨L,hL⟩ := trace_pairing e hG
  let T := affineA G M0 M1
  let M := affineM M0 M1
  let H := G*M1
  have hh : Nuclear H := hG.right M1
  have hT : Nuclear (T z) := hG.right _
  have ht (w : ℂ) : L (M w*T w^n) = tr e (T w^(n+1)) := by
    rw [hL,← trace_cycle e hG (M w*T w^n),← mul_assoc]
    change tr e (T w*T w^n) = _
    rw [← pow_succ']
  -- The opposite orientation of trace_cycle is used for the left pairing.
  have htm (w : ℂ) : tr e (T w^(n+1)) = L (M w*T w^n) := (ht w).symm
  have hdM := affineM_deriv M0 M1 z
  have hdT := powD_deriv (affineA_deriv G M0 M1 z) n
  have hd := L.hasFDerivAt.comp_hasDerivAt z (hdM.mul hdT)
  have he : L (M1*T z^n+M z*powD (T z) H n) =
      ((n+1:ℕ):ℂ)*tr e (T z^n*H) := by
    rw [map_add,hL,hL]
    rw [← trace_cycle e hG (M1*T z^n),← trace_cycle e hG (M z*powD (T z) H n)]
    simp only [← mul_assoc]
    change tr e (H*T z^n)+tr e (T z*powD (T z) H n) = _
    rw [trace_cycle e hh,trace_cycle e hT,trace_powD_one e (T z) H hh n]
    push_cast
    ring
  change HasDerivAt (fun w => tr e (T w^(n+1))) _ z
  simp_rw [htm]
  rw [← he]
  exact hd

end M15.Fredholm
