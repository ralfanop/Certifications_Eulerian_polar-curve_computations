import UniformLanczos.KreinExactContract

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open M12BilateralJacobi
open UniformLanczos.KreinExactContract
open Set
namespace UniformLanczos.M12ActualPowerLocality

/-- An actual diagonal coefficient of a finite power uses only a
finite bond window. The equality concerns the literal operators,
not a separately defined walk model. -/
theorem power_locality (u v : Bonds) (n : ℕ) (j k : ℤ)
    (h : ∀ m : ℤ, k - (n : ℤ) ≤ m → m ≤ k + (n : ℤ) + 1 → u.1 m = v.1 m) :
    entry ((J u)^n) k j=entry ((J v)^n) k j := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    unfold entry
    rw [pow_succ',pow_succ']
    change J u (((J u)^n) (lp.single 2 j 1)) k =
      J v (((J v)^n) (lp.single 2 j 1)) k
    rw [J_apply,J_apply,h k (by omega) (by omega),h (k+1) (by omega) (by omega)]
    have hleft := ih (k-1) (fun m hm hn => h m (by omega) (by omega))
    have hright := ih (k+1) (fun m hm hn => h m (by omega) (by omega))
    unfold entry at hleft hright
    rw [hleft,hright]

theorem diagonal_power_locality (u v : Bonds) (n L : ℕ) (j : ℤ)
    (hn : n≤L) (h : ∀ m : ℤ, j - (L : ℤ) ≤ m → m ≤ j + (L : ℤ) + 1 → u.1 m = v.1 m) :
    entry ((J u)^n) j j=entry ((J v)^n) j j := by
  apply power_locality
  intro m hm hp
  exact h m (by omega) (by omega)

end UniformLanczos.M12ActualPowerLocality
#print axioms UniformLanczos.M12ActualPowerLocality.power_locality
#print axioms UniformLanczos.M12ActualPowerLocality.diagonal_power_locality
