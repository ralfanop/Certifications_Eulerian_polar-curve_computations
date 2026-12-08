import UniformLanczos.Theorem516ActualPairProducts20261206

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Finset Polynomial
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualPairProducts20261206
namespace UniformLanczos.Theorem516WalkCoefficientTransfer20261208

/-- The literal degree-q truncation of the bond Taylor jet. -/
def truncatedBond (b : Profiles) (a : ℝ) (q : ℕ) (m : ℤ) : Polynomial ℝ :=
  ∑ r ∈ range (q+1), Polynomial.monomial r (bondJet b a r m)

/-- The product appearing in the manuscript, with the actual integer
bond index at each step. -/
def truncatedWalk {n : ℕ} {d : ℝ} (b : Profiles) (a : ℝ)
    (start : ℤ) (q : ℕ) (w : Walk n d) : Polynomial ℝ :=
  ∏ k : Fin n, truncatedBond b a q (walkBondIndex start w k)

theorem truncation_two {n : ℕ} {d : ℝ} (b : Profiles) (a : ℝ)
    (start : ℤ) (w : Walk n d) :
    truncatedWalk b a start 2 w = actualJetWalkProduct b a start w := by
  unfold truncatedWalk actualJetWalkProduct
  apply Finset.prod_congr rfl
  intro k _
  norm_num [truncatedBond, Finset.sum_range_succ]

/-- Finite product coefficient extraction only uses coefficients in
the relevant prefix. This is a specialization of polynomial convolution. -/
theorem product_coeff_prefix {ι : Type*} (A : Finset ι)
    (P Q : ι → Polynomial ℝ) (q : ℕ) :
    (∀ i ∈ A, ∀ r ≤ q, (P i).coeff r = (Q i).coeff r) →
    ∀ r ≤ q, (∏ i ∈ A, P i).coeff r = (∏ i ∈ A, Q i).coeff r := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    intro h r hr
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs : ij.1 + ij.2 = r := Finset.mem_antidiagonal.mp hij
    have h1 : ij.1 ≤ q := by omega
    have h2 : ij.2 ≤ q := by omega
    rw [h i (Finset.mem_insert_self i A) ij.1 h1,
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) ij.2 h2]

/-- The first coefficient does not depend on including the second
Taylor coefficient. This identifies the actual q=1 truncation. -/
theorem truncation_one_coeff {n : ℕ} {d : ℝ} (b : Profiles) (a : ℝ)
    (start : ℤ) (w : Walk n d) :
    (truncatedWalk b a start 1 w).coeff 1 =
      (actualJetWalkProduct b a start w).coeff 1 := by
  rw [← truncation_two b a start w]
  unfold truncatedWalk
  refine product_coeff_prefix Finset.univ _ _ 1 ?_ 1 le_rfl
  intro k _ r hr
  have h : r=0 ∨ r=1 := by omega
  rcases h with rfl|rfl <;>
    norm_num [truncatedBond, Finset.sum_range_succ, Polynomial.coeff_monomial]

/-- The exact first coefficient for an open walk, using the product
truncated at the requested degree rather than a quadratic surrogate. -/
theorem open_first {n : ℕ} [Nonempty (Walk n 1)]
    (hn : 0<n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    average (fun w : Walk n 1 => (truncatedWalk b a (-1) 1 w).coeff 1) =
      (b 0 a)^n*((n:ℝ)*(b 1 a/(b 0 a))) := by
  simp_rw [truncation_one_coeff, actual_open_jet_product]
  exact literal_walk_first_average hn hb _ _ _ _ _

/-- The exact second coefficient for an open walk, with both spatial
terms that become the Euler derivatives in eq. ul-high-b2. -/
theorem open_second {n : ℕ} [Nonempty (Walk n 1)]
    (hn : 1<n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    average (fun w : Walk n 1 => (truncatedWalk b a (-1) 2 w).coeff 2) =
      (b 0 a)^n*((n:ℝ)*(b 2 a/(b 0 a))+
      (iteratedDeriv 2 (b 0) a/(b 0 a))/2*(((n:ℝ)^2-1)/6)+
      ((n:ℝ)*((n:ℝ)-1)/2*(b 1 a/(b 0 a))^2+
      (deriv (b 0) a/(b 0 a))^2*(((n:ℝ)-1)*((n:ℝ)^2-1)/24))) := by
  simp_rw [truncation_two, actual_open_jet_product]
  exact literal_open_second_average hn hb _ _ _ _ _

/-- The singleton open path, not covered by the n>1 moment identity. -/
theorem open_singleton (b : Profiles) (a : ℝ) (w : Walk 1 1) :
    (truncatedWalk b a (-1) 1 w).coeff 1 = b 1 a ∧
    (truncatedWalk b a (-1) 2 w).coeff 2 = b 2 a := by
  rw [truncation_one_coeff, truncation_two, actual_open_jet_product]
  exact literal_single_open_walk_coeff _ _ _ _ _ _ w

/-- The zero-length closed path supplies only the constant term. -/
theorem closed_empty (b : Profiles) (a : ℝ) (w : Walk 0 0) :
    (truncatedWalk b a 0 0 w).coeff 0 = 1 ∧
    (truncatedWalk b a 0 1 w).coeff 1 = 0 ∧
    (truncatedWalk b a 0 2 w).coeff 2 = 0 := by
  simp [truncatedWalk, Polynomial.coeff_one]

/-- Euler weighting of a single monomial, with the exact coefficients
of the two spatial terms. No convergence claim for the infinite sum. -/
theorem open_spatial_euler_weight (n : ℕ) (b p q : ℝ) (hb : b ≠ 0) :
    b * (b^n*((q/b)/2*(((n:ℝ)^2-1)/6) +
      (p/b)^2*(((n:ℝ)-1)*((n:ℝ)^2-1)/24))) =
    q/12*((n:ℝ)^2-1)*b^n +
      p^2/(24*b)*((n:ℝ)-1)*((n:ℝ)^2-1)*b^n := by
  field_simp [hb] <;> ring

end UniformLanczos.Theorem516WalkCoefficientTransfer20261208

#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncation_two
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.product_coeff_prefix
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncation_one_coeff
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_first
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_second
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_singleton
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.closed_empty
#print axioms UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_spatial_euler_weight
