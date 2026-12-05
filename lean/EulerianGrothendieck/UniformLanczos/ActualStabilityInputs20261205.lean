import UniformLanczos.ActualProfileRegularity20261205
import UniformLanczos.ActualParityMultiplication20261130
import UniformLanczos.ActualProfileWindow20261129

noncomputable section
open Set Finset Polynomial
open UniformLanczos.Rate514
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualParityMultiplication20261130
open UniformLanczos.ActualFreudTransfer20261201
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ActualStabilityInputs20261205

/-- The global bond bound follows from the literal normalized
polynomial core. No asymptotic or spectral-rate assumption. -/
theorem actual_adjacent_upper (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    actualBond M ((n:ℤ)+1) ≤ 1/2 := by
  let L := momentFunctional M hM
  let p := normalized M hM n
  let q := normalized M hM (n+1)
  let a := actualBond M ((n:ℤ)+1)
  let u : ℝ[X] := X*p
  have hpp : L (p*p)=1 := normalized_norm M hM n
  have hqq : L (q*q)=1 := normalized_norm M hM (n+1)
  have huq : L (u*q)=a := normalized_adjacent M hM n
  have huu : L (u*u) ≤ 1/4 := by
    have h := actual_multiplication_square_bound M hM p
    change L (u*u) ≤ (1/4:ℝ)*L (p*p) at h
    simpa only [hpp,mul_one] using h
  have hsq : 0 ≤ L ((u-a•q)*(u-a•q)) := by
    by_cases hz : u-a•q=0
    · simp [hz]
    · exact (moment_square_pos M hM _ hz).le
  have he : (u-a•q)*(u-a•q) =
      u*u-(2*a)•(u*q)+(a^2)•(q*q) := by
    have htwo : Polynomial.C (2:ℝ) = (2:ℝ[X]) := by
      rw [show (2:ℝ) = 1+1 by norm_num, map_add, map_one] <;> norm_num
    simp [Polynomial.smul_eq_C_mul, map_mul, map_pow] <;> ring_nf <;> rw [htwo]
  rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, huq,hqq] at hsq
  change a ≤ 1/2
  have ha : 0 < a := actual_bond_pos M hM n
  nlinarith

theorem actual_bond_global (M : ℕ) (hM : 4 ≤ M) (m : ℤ) :
    0 ≤ actualBond M m ∧ actualBond M m ≤ 1/2 := by
  by_cases hm : 0 < m
  · let n := m.toNat-1
    have he : m=(n:ℤ)+1 := by dsimp [n]; omega
    rw [he]
    exact ⟨(actual_bond_pos M hM n).le,actual_adjacent_upper M hM n⟩
  · simp [actualBond,hm]

theorem actual_bond_positive_in_window (M : ℕ) (hM : 4 ≤ M)
    (t : ℝ) (ht : 0 < t) (k : ℤ) (hk : t ≤ (k:ℝ)/(M:ℝ)) :
    0 < actualBond M k := by
  have hm : 0 < (M:ℝ) := by positivity
  have hkr : 0 < (k:ℝ) := by
    have h := (le_div_iff₀ hm).mp hk
    exact (mul_pos ht hm).trans_le h
  have hkp : 0 < k := by exact_mod_cast hkr
  let n := k.toNat-1
  have he : k=(n:ℤ)+1 := by dsimp [n]; omega
  rw [he]
  exact actual_bond_pos M hM n

/-- The small weight parameter is chosen once, before M and j. -/
theorem uniform_small_weight (n : ℕ) (Cf t : ℝ) (hCf : 0 ≤ Cf) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε^2*(((n+2:ℕ):ℝ)^2*Cf*Z2) ≤ 4*t := by
  let D : ℝ := ((n+2:ℕ):ℝ)^2*Cf*Z2
  have hZ : 0 ≤ Z2 := Z2_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let ε : ℝ := min 1 (4*t/(D+1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hratio : ε*(D+1) ≤ 4*t :=
    (le_div_iff₀ (by positivity : 0 < D+1)).mp (min_le_right _ _)
  have hs : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  refine ⟨ε,hε,hε1,?_⟩
  change ε^2*D ≤ 4*t
  nlinarith [mul_le_mul_of_nonneg_right hs hD]

/-- Summability of the exact hybrid difference; uses the already
certified shifted inverse-square envelope. -/
theorem hybrid_difference_summable (M : ℕ) (hM : 4 ≤ M)
    (j k : ℤ) (L n : ℕ) (c : ℤ → ℝ) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hB : ∀ m, 0 ≤ c m ∧ c m ≤ 1/2) :
    Summable (fun m : ℤ => |c m-higherHybrid M j L c m| *
      (Cf*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹)) := by
  have hs := (shifted_envelope_summable k).mul_left Cf
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
  intro m
  have hhy : 0 ≤ higherHybrid M j L c m ∧ higherHybrid M j L c m ≤ 1/2 := by
    unfold higherHybrid
    split_ifs
    · exact hB m
    · exact actual_bond_global M hM m
  have habs : |c m-higherHybrid M j L c m| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hB m).1,hhy.2],by linarith [(hB m).2,hhy.1]⟩
  have hpow : ((1+d k m)^(3*(n+1)+2))⁻¹ ≤ ((1+d k m)^2)⁻¹ :=
    inv_anti₀ (by have h := d_nonneg k m; positivity : 0 < (1+d k m)^2)
      (pow_le_pow_right₀ (by linarith [d_nonneg k m]) (by omega : 2 ≤ 3*(n+1)+2))
  change |c m-higherHybrid M j L c m| * (Cf*((1+d k m)^(3*(n+1)+2))⁻¹) ≤ _
  calc
    _ ≤ 1*(Cf*((1+d k m)^(3*(n+1)+2))⁻¹) :=
      mul_le_mul_of_nonneg_right habs (mul_nonneg hCf (inv_nonneg.mpr
        (pow_nonneg (by linarith [d_nonneg k m]) _)))
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow hCf

end UniformLanczos.ActualStabilityInputs20261205
#print axioms UniformLanczos.ActualStabilityInputs20261205.actual_adjacent_upper
#print axioms UniformLanczos.ActualStabilityInputs20261205.actual_bond_global
#print axioms UniformLanczos.ActualStabilityInputs20261205.actual_bond_positive_in_window
#print axioms UniformLanczos.ActualStabilityInputs20261205.uniform_small_weight
#print axioms UniformLanczos.ActualStabilityInputs20261205.hybrid_difference_summable
