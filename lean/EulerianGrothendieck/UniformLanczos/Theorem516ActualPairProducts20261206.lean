import UniformLanczos.Theorem516ActualBondMoments20261206
import UniformLanczos.ActualFormalJacobiJets20261204

noncomputable section
open Finset Polynomial
open scoped Polynomial
open UniformLanczos.Theorem516WalkMoments20261206
open UniformLanczos.Theorem516ActualWalkAverages20261206
open UniformLanczos.Theorem516ActualBondMoments20261206

open UniformLanczos.ActualFormalJacobiJets20261204

namespace UniformLanczos.Theorem516ActualPairProducts20261206

/-- Reversing the order of the increments exchanges the forward and
backward triangular bond weights. -/
def reverseIndex (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n-1-i.val, by omega⟩
  invFun i := ⟨n-1-i.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    change n-1-(n-1-i.val) = i.val
    omega
  right_inv i := by
    apply Fin.ext
    change n-1-(n-1-i.val) = i.val
    omega

theorem bondWeight_reverse {n : ℕ} (k i : Fin n) :
    bondWeight k i = bondWeight (reverseIndex n i) (reverseIndex n k) := by
  have hlt : reverseIndex n k < reverseIndex n i ↔ i < k := by
    change n-1-k.val < n-1-i.val ↔ i.val < k.val
    omega
  have heq : reverseIndex n k = reverseIndex n i ↔ i = k := by
    constructor
    · intro h
      exact ((reverseIndex n).injective h).symm
    · intro h
      rw [h]
  simp only [bondWeight, hlt, heq]

theorem total_bond_weight {n : ℕ} (i : Fin n) :
    (∑ k, bondWeight k i) = ((reverseIndex n i).val:ℝ)+1/2 := by
  calc
    _ = ∑ k : Fin n, bondWeight (reverseIndex n i) (reverseIndex n k) := by
      apply Finset.sum_congr rfl
      intro k _
      exact bondWeight_reverse k i
    _ = ∑ k : Fin n, bondWeight (reverseIndex n i) k :=
      Fintype.sum_equiv (reverseIndex n) _ _ (fun _ => rfl)
    _ = _ := bondWeight_sum (reverseIndex n i)

def totalWeight {n : ℕ} (i : Fin n) : ℝ :=
  ((reverseIndex n i).val:ℝ)+1/2

theorem totalWeight_sum (n : ℕ) :
    (∑ i : Fin n, totalWeight i) = (n:ℝ)^2/2 := by
  calc
    _ = ∑ i : Fin n, ((i.val:ℝ)+1/2) :=
      Fintype.sum_equiv (reverseIndex n) _ _ (fun _ => rfl)
    _ = ∑ k ∈ range n, ((k:ℝ)+1/2) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (k:ℝ)+1/2) n
    _ = _ := bond_weight_total n

theorem totalWeight_square_sum (n : ℕ) :
    (∑ i : Fin n, totalWeight i ^ 2) = (n:ℝ)*(4*(n:ℝ)^2-1)/12 := by
  calc
    _ = ∑ i : Fin n, ((i.val:ℝ)+1/2)^2 :=
      Fintype.sum_equiv (reverseIndex n) _ _ (fun _ => rfl)
    _ = ∑ k ∈ range n, ((k:ℝ)+1/2)^2 :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k:ℝ)+1/2)^2) n
    _ = _ := bond_weight_total_square n

theorem centered_total {n : ℕ} {d : ℝ} (w : Walk n d) :
    (∑ k, centeredCoordinate w k) =
      linearStatistic totalWeight w - (n:ℝ)*d/2 := by
  unfold centeredCoordinate linearStatistic
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, total_bond_weight]
  simp only [totalWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem actual_total_square {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) :
    average (fun w : Walk n d => (∑ k, centeredCoordinate w k)^2) =
      totalSquare n d := by
  simp_rw [centered_total]
  rw [shifted_square hn, totalWeight_sum, totalWeight_square_sum]
  unfold totalSquare
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn0] <;> ring

/-- Unordered pairs of distinct positions, each counted exactly once. -/
def pairSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then x i * x j else 0

private theorem pairSum_identity {n : ℕ} (x : Fin n → ℝ) :
    2*pairSum x = (∑ i, x i)^2 - ∑ i, x i^2 := by
  classical
  have hsplit (i j : Fin n) :
      x i*x j = (if i = j then x i^2 else 0) +
        (if i < j then x i*x j else 0) + (if j < i then x j*x i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j
      simp [pow_two]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le, mul_comm]
  have hdiag :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then x i^2 else 0) = ∑ i, x i^2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hsym :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then x j*x i else 0) = pairSum x := by
    unfold pairSum
    rw [Finset.sum_comm]
  have h : (∑ i, x i)^2 = (∑ i, x i^2) + pairSum x + pairSum x := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, x i*x j := by
        rw [pow_two, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ((if i = j then x i^2 else 0) +
          (if i < j then x i*x j else 0) + (if j < i then x j*x i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hsplit i j
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [hdiag, hsym]
        rfl
  linarith

theorem actual_pair_products {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) :
    average (fun w : Walk n d => pairSum (centeredCoordinate w)) =
      pairProducts n d := by
  have he :
      (fun w : Walk n d => pairSum (centeredCoordinate w)) =
      (fun w : Walk n d => (1/2)*((∑ k, centeredCoordinate w k)^2 -
        ∑ k, centeredCoordinate w k^2)) := by
    funext w
    linarith [pairSum_identity (centeredCoordinate w)]
  rw [he, average_mul_left, average_sub, actual_total_square hn,
    actual_sum_coordinate_squares hn]
  unfold pairProducts
  ring

theorem actual_open_pair_products {n : ℕ} [Nonempty (Walk n 1)]
    (hn : 1<n) :
    average (fun w : Walk n 1 => pairSum (centeredCoordinate w)) =
      ((n:ℝ)-1)*((n:ℝ)^2-1)/24 := by
  rw [actual_pair_products hn, (open_walk_second_moments n hn).2]

theorem actual_closed_pair_products {n : ℕ} [Nonempty (Walk n 0)]
    (hn : 1<n) :
    average (fun w : Walk n 0 => pairSum (centeredCoordinate w)) =
      (n:ℝ)*((n:ℝ)^2-(n:ℝ)+1)/24 := by
  rw [actual_pair_products hn, (closed_walk_second_moments n hn).2]

/-- Two first-order insertions into a walk product: the constant term,
mixed term and spatial pair term, with each unordered pair counted once. -/
theorem affine_pair_sum {n : ℕ} (x : Fin n → ℝ) (c p : ℝ) :
    pairSum (fun i => c+p*x i) =
      (n:ℝ)*((n:ℝ)-1)/2*c^2 +
        ((n:ℝ)-1)*c*p*(∑ i, x i) + p^2*pairSum x := by
  have hsum : (∑ i : Fin n, (c+p*x i)) = (n:ℝ)*c + p*(∑ i, x i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
  have hsq : (∑ i, (c+p*x i)^2) =
      (n:ℝ)*c^2 + (2*c*p)*(∑ i, x i) + p^2*(∑ i, x i^2) := by
    calc
      _ = ∑ i : Fin n, (c^2+(2*c*p)*x i+p^2*x i^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := pairSum_identity (fun i => c+p*x i)
  rw [hsum, hsq] at h1
  have h2 := congrArg (fun y : ℝ => p^2*y) (pairSum_identity x)
  nlinarith only [h1,h2]

theorem actual_affine_pair_average {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) (c p : ℝ) :
    average (fun w : Walk n d => pairSum (fun i => c+p*centeredCoordinate w i)) =
      (n:ℝ)*((n:ℝ)-1)/2*c^2 + p^2*pairProducts n d := by
  simp_rw [affine_pair_sum]
  have hz := actual_centered_mean_zero (d := d) (show 0<n by omega)
  simp_rw [average_add, average_mul_left, hz, average_const, actual_pair_products hn]
  ring

/-- A single second-order insertion, centered at the bond or site.
The constants c and p encode the shift of the profile. -/
theorem actual_second_insertion_average {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) (c p q : ℝ) :
    average (fun w : Walk n d => ∑ i : Fin n, (c+p*centeredCoordinate w i+
      q/2*centeredCoordinate w i^2)) =
      (n:ℝ)*c + q/2*coordinateSquares n d := by
  rw [average_sum]
  simp_rw [average_add, average_mul_left, average_const]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := actual_centered_mean_zero (d := d) (show 0<n by omega)
  rw [average_sum] at h1
  have h2 := actual_sum_coordinate_squares (d := d) hn
  rw [average_sum] at h2
  rw [h1,h2]
  simp [nsmul_eq_mul]

/-- Literal one- and two-insertion sums of the quadratic bond jets. -/
def secondInsertion {n : ℕ} {d : ℝ}
    (b c1 p c2 p1 p2 : ℝ) (w : Walk n d) : ℝ :=
  b^(n-1)*(∑ i : Fin n, (c2+p1*centeredCoordinate w i+p2/2*centeredCoordinate w i^2)) +
    b^(n-2)*pairSum (fun i => c1+p*centeredCoordinate w i)

theorem actual_second_insertion {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) (b c1 p c2 p1 p2 : ℝ) :
    average (secondInsertion (n := n) (d := d) b c1 p c2 p1 p2) =
      b^(n-1)*((n:ℝ)*c2+p2/2*coordinateSquares n d) +
      b^(n-2)*((n:ℝ)*((n:ℝ)-1)/2*c1^2+p^2*pairProducts n d) := by
  unfold secondInsertion
  rw [average_add, average_mul_left, average_mul_left,
    actual_second_insertion_average hn, actual_affine_pair_average hn]

theorem open_second_insertion {n : ℕ} [Nonempty (Walk n 1)] (hn : 1<n)
    (b c1 p c2 p1 p2 : ℝ) :
    average (secondInsertion (n := n) (d := 1) b c1 p c2 p1 p2) =
      b^(n-1)*((n:ℝ)*c2+p2/2*(((n:ℝ)^2-1)/6)) +
      b^(n-2)*((n:ℝ)*((n:ℝ)-1)/2*c1^2+p^2*(((n:ℝ)-1)*((n:ℝ)^2-1)/24)) := by
  rw [actual_second_insertion hn, (open_walk_second_moments n hn).1,
    (open_walk_second_moments n hn).2]

theorem closed_second_insertion {n : ℕ} [Nonempty (Walk n 0)] (hn : 1<n)
    (b c1 p c2 p1 p2 : ℝ) :
    average (secondInsertion (n := n) (d := 0) b c1 p c2 p1 p2) =
      b^(n-1)*((n:ℝ)*c2+p2/2*((n:ℝ)*(2*n-1)/12)) +
      b^(n-2)*((n:ℝ)*((n:ℝ)-1)/2*c1^2+p^2*((n:ℝ)*((n:ℝ)^2-(n:ℝ)+1)/24)) := by
  rw [actual_second_insertion hn, (closed_walk_second_moments n hn).1,
    (closed_walk_second_moments n hn).2]


/-- The literal normalized quadratic bond jet, rather than a definition
of its product coefficients in terms of insertion sums. -/
def normalizedBond (a q : ℝ) : ℝ[X] :=
  Polynomial.monomial 0 1 + Polynomial.monomial 1 a + Polynomial.monomial 2 q

/-- Extract the first three coefficients of the actual product by using
Mathlib's polynomial multiplication formula. The identity is valid
also for the empty product and a one-factor product. -/
theorem normalized_product_coefficients {n : ℕ} (s : Finset (Fin n))
    (a q : Fin n → ℝ) :
    (∏ i ∈ s, normalizedBond (a i) (q i)).coeff 0 = 1 ∧
    (∏ i ∈ s, normalizedBond (a i) (q i)).coeff 1 = (∑ i ∈ s, a i) ∧
    2*(∏ i ∈ s, normalizedBond (a i) (q i)).coeff 2 =
      2*(∑ i ∈ s, q i) + (∑ i ∈ s, a i)^2 - (∑ i ∈ s, a i^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rcases ih with ⟨h0,h1,h2⟩
    rw [Finset.prod_insert hi]
    refine ⟨?_,?_,?_⟩
    · rw [Polynomial.mul_coeff_zero,h0]
      simp [normalizedBond, Polynomial.coeff_monomial, Polynomial.coeff_one]
    · rw [Polynomial.mul_coeff_one,h0,h1,Finset.sum_insert hi]
      simp [normalizedBond, Polynomial.coeff_monomial, Polynomial.coeff_one]
      <;> ring
    · let P : ℝ[X] := ∏ j ∈ s, normalizedBond (a j) (q j)
      change 2*(normalizedBond (a i) (q i)*P).coeff 2 = _
      have hm : (normalizedBond (a i) (q i)*P).coeff 2 =
          P.coeff 2 + a i * P.coeff 1 + q i * P.coeff 0 := by
        rw [Polynomial.coeff_mul, Nat.antidiagonal_eq_map]
        simp [Finset.sum_range_succ,normalizedBond,Polynomial.coeff_monomial,Polynomial.coeff_one]
      change P.coeff 0 = 1 at h0
      change P.coeff 1 = _ at h1
      change 2*P.coeff 2 = _ at h2
      rw [hm,h0,h1]
      simp only [Finset.sum_insert hi]
      nlinarith only [h2]

/-- The polynomial belonging to an individual centered walk. -/
def normalizedWalkProduct {n : ℕ} {d : ℝ}
    (c p e v q : ℝ) (w : Walk n d) : ℝ[X] :=
  ∏ i : Fin n, normalizedBond (c+p*centeredCoordinate w i)
    (e+v*centeredCoordinate w i+q/2*centeredCoordinate w i^2)

theorem normalized_walk_coeff_two {n : ℕ} {d : ℝ}
    (c p e v q : ℝ) (w : Walk n d) :
    (normalizedWalkProduct c p e v q w).coeff 2 =
      (∑ i : Fin n, (e+v*centeredCoordinate w i+q/2*centeredCoordinate w i^2)) +
      pairSum (fun i => c+p*centeredCoordinate w i) := by
  have h := (normalized_product_coefficients (Finset.univ : Finset (Fin n))
    (fun i => c+p*centeredCoordinate w i)
    (fun i => e+v*centeredCoordinate w i+q/2*centeredCoordinate w i^2)).2.2
  have hp := pairSum_identity (fun i => c+p*centeredCoordinate w i)
  unfold normalizedWalkProduct
  linarith only [h,hp]

/-- Average the coefficient of the product itself, not the prescribed
insertion polynomial. The actual open and closed moments then supply
their explicit expressions. -/
theorem normalized_walk_coeff_two_average {n : ℕ} {d : ℝ}
    [Nonempty (Walk n d)] (hn : 1<n) (c p e v q : ℝ) :
    average (fun w : Walk n d => (normalizedWalkProduct c p e v q w).coeff 2) =
      (n:ℝ)*e + q/2*coordinateSquares n d +
      ((n:ℝ)*((n:ℝ)-1)/2*c^2 + p^2*pairProducts n d) := by
  simp_rw [normalized_walk_coeff_two]
  rw [average_add,actual_second_insertion_average hn,actual_affine_pair_average hn]


/-- The actual unnormalized Taylor-bond product of the manuscript.
Its constant term is the leading bond b at each step. -/
def literalWalkProduct {n : ℕ} {d : ℝ}
    (b c p e v q : ℝ) (w : Walk n d) : ℝ[X] :=
  ∏ i : Fin n, (Polynomial.monomial 0 b +
    Polynomial.monomial 1 (c+p*centeredCoordinate w i) +
    Polynomial.monomial 2 (e+v*centeredCoordinate w i+q/2*centeredCoordinate w i^2))

theorem literal_walk_normalization {n : ℕ} {d : ℝ}
    {b : ℝ} (hb : b ≠ 0) (c p e v q : ℝ) (w : Walk n d) :
    literalWalkProduct b c p e v q w =
      Polynomial.C (b^n) * normalizedWalkProduct (c/b) (p/b) (e/b) (v/b) (q/b) w := by
  unfold literalWalkProduct normalizedWalkProduct
  rw [Polynomial.C_pow]
  have hf (i : Fin n) :
      Polynomial.monomial 0 b +
      Polynomial.monomial 1 (c+p*centeredCoordinate w i) +
      Polynomial.monomial 2 (e+v*centeredCoordinate w i+q/2*centeredCoordinate w i^2) =
      Polynomial.C b * normalizedBond (c/b+p/b*centeredCoordinate w i)
        (e/b+v/b*centeredCoordinate w i+(q/b)/2*centeredCoordinate w i^2) := by
    unfold normalizedBond
    rw [mul_add,mul_add]
    simp only [Polynomial.C_mul_monomial,mul_one]
    congr 1 <;> try (congr 1) <;> field_simp [hb] <;> ring
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp

theorem normalized_walk_coeff_one {n : ℕ} {d : ℝ}
    (c p e v q : ℝ) (w : Walk n d) :
    (normalizedWalkProduct c p e v q w).coeff 1 =
      (n:ℝ)*c+p*(∑ i, centeredCoordinate w i) := by
  unfold normalizedWalkProduct
  rw [(normalized_product_coefficients (Finset.univ : Finset (Fin n))
    (fun i => c+p*centeredCoordinate w i)
    (fun i => e+v*centeredCoordinate w i+q/2*centeredCoordinate w i^2)).2.1]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [nsmul_eq_mul]

theorem literal_walk_first_average {n : ℕ} {d : ℝ}
    [Nonempty (Walk n d)] (hn : 0<n) {b : ℝ} (hb : b ≠ 0)
    (c p e v q : ℝ) :
    average (fun w : Walk n d => (literalWalkProduct b c p e v q w).coeff 1) =
      b^n*((n:ℝ)*(c/b)) := by
  simp_rw [literal_walk_normalization hb,Polynomial.coeff_C_mul,
    normalized_walk_coeff_one]
  rw [average_mul_left,average_add,average_const,average_mul_left,
    actual_centered_mean_zero hn]
  ring

/-- Open-walk coefficient underlying the Euler-derivative correction
in eq:ul-high-b2, before holomorphic contour transport. -/
theorem literal_open_second_average {n : ℕ} [Nonempty (Walk n 1)]
    (hn : 1<n) {b : ℝ} (hb : b ≠ 0) (c p e v q : ℝ) :
    average (fun w : Walk n 1 => (literalWalkProduct b c p e v q w).coeff 2) =
      b^n*((n:ℝ)*(e/b)+(q/b)/2*(((n:ℝ)^2-1)/6)+
      ((n:ℝ)*((n:ℝ)-1)/2*(c/b)^2+(p/b)^2*(((n:ℝ)-1)*((n:ℝ)^2-1)/24))) := by
  simp_rw [literal_walk_normalization hb,Polynomial.coeff_C_mul]
  rw [average_mul_left,normalized_walk_coeff_two_average hn,
    (open_walk_second_moments n hn).1,(open_walk_second_moments n hn).2]

/-- Closed-walk coefficient underlying eq:ul-krein-C2, prior to
summing the exponential series. -/
theorem literal_closed_second_average {n : ℕ} [Nonempty (Walk n 0)]
    (hn : 1<n) {b : ℝ} (hb : b ≠ 0) (c p e v q : ℝ) :
    average (fun w : Walk n 0 => (literalWalkProduct b c p e v q w).coeff 2) =
      b^n*((n:ℝ)*(e/b)+(q/b)/2*((n:ℝ)*(2*n-1)/12)+
      ((n:ℝ)*((n:ℝ)-1)/2*(c/b)^2+(p/b)^2*((n:ℝ)*((n:ℝ)^2-(n:ℝ)+1)/24))) := by
  simp_rw [literal_walk_normalization hb,Polynomial.coeff_C_mul]
  rw [average_mul_left,normalized_walk_coeff_two_average hn,
    (closed_walk_second_moments n hn).1,(closed_walk_second_moments n hn).2]

/-- Empty closed walk has no positive-degree coefficient. -/
theorem literal_empty_walk_coeff (b c p e v q : ℝ) (w : Walk 0 0) :
    (literalWalkProduct b c p e v q w).coeff 1 = 0 ∧
    (literalWalkProduct b c p e v q w).coeff 2 = 0 := by
  simp [literalWalkProduct,Polynomial.coeff_one]

/-- A single open step is centered exactly at its bond midpoint. -/
theorem singleton_open_coordinate (w : Walk 1 1) (i : Fin 1) :
    centeredCoordinate w i = 0 := by
  have hi : increment w (0 : Fin 1) = 1 := by
    simpa only [Fin.sum_univ_one] using increment_sum w
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  simp [centeredCoordinate,linearStatistic,bondWeight,Fin.sum_univ_one,hi]
  <;> norm_num

theorem literal_single_open_walk_coeff (b c p e v q : ℝ) (w : Walk 1 1) :
    (literalWalkProduct b c p e v q w).coeff 1 = c ∧
    (literalWalkProduct b c p e v q w).coeff 2 = e := by
  simp [literalWalkProduct,singleton_open_coordinate,Fin.prod_univ_one,
    Polynomial.coeff_monomial]


/-- The actual integer step of a nearest-neighbour walk. -/
def integerStep {n : ℕ} {d : ℝ} (w : Walk n d) (i : Fin n) : ℤ :=
  if w.val i then 1 else -1

/-- The right endpoint of the actual bond crossed at step k, for a
walk starting at a. This is the index m of the bond joining m-1 to m. -/
def walkBondIndex {n : ℕ} {d : ℝ} (a : ℤ) (w : Walk n d) (k : Fin n) : ℤ :=
  a + (∑ i : Fin n, if i < k then integerStep w i else 0) +
    (if w.val k then 1 else 0)

theorem integerStep_cast {n : ℕ} {d : ℝ} (w : Walk n d) (i : Fin n) :
    (integerStep w i : ℝ) = increment w i := by
  unfold integerStep increment step
  cases w.val i <;> norm_num

theorem centered_coordinate_prefix {n : ℕ} {d : ℝ}
    (w : Walk n d) (k : Fin n) :
    centeredCoordinate w k =
      (∑ i : Fin n, if i < k then increment w i else 0) +
        increment w k / 2 - d/2 := by
  have hsplit (i : Fin n) :
      bondWeight k i * increment w i =
        (if i < k then increment w i else 0) +
          (if i = k then increment w i / 2 else 0) := by
    by_cases hlt : i < k
    · simp [bondWeight,hlt,ne_of_lt hlt]
    · by_cases heq : i = k
      · simp [bondWeight,hlt,heq] <;> ring
      · simp [bondWeight,hlt,heq]
  unfold centeredCoordinate linearStatistic
  simp_rw [hsplit,Finset.sum_add_distrib]
  simp

/-- Bridge from the centered real statistic to the actual integer
Jacobi bond label. The open walk starts at -1, the closed walk at 0. -/
theorem walkBondIndex_cast {n : ℕ} {d : ℝ}
    (a : ℤ) (w : Walk n d) (k : Fin n) :
    (walkBondIndex a w k : ℝ) =
      centeredCoordinate w k + d/2 + (a:ℝ) + 1/2 := by
  have hprefix :
      ((∑ i : Fin n, if i < k then integerStep w i else 0 : ℤ):ℝ) =
        ∑ i : Fin n, if i < k then increment w i else 0 := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i < k <;> simp [hi,integerStep_cast]
  rw [centered_coordinate_prefix]
  unfold walkBondIndex
  push_cast at hprefix ⊢
  rw [hprefix]
  cases hk : w.val k <;> simp [hk,increment,step] <;> ring

theorem open_bond_index {n : ℕ} (w : Walk n 1) (k : Fin n) :
    (walkBondIndex (-1) w k : ℝ) = centeredCoordinate w k := by
  rw [walkBondIndex_cast]
  norm_num <;> ring

theorem closed_bond_index {n : ℕ} (w : Walk n 0) (k : Fin n) :
    (walkBondIndex 0 w k : ℝ) = centeredCoordinate w k + 1/2 := by
  rw [walkBondIndex_cast]
  norm_num

/-- The two low-order entries of the actual Taylor array (ul-high-L). -/
theorem actual_bond_jet_one (b : Profiles) (a : ℝ) (m : ℤ) :
    bondJet b a 1 m = b 1 a + (m:ℝ)*deriv (b 0) a := by
  norm_num [bondJet,Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one] <;> ring

theorem actual_bond_jet_two (b : Profiles) (a : ℝ) (m : ℤ) :
    bondJet b a 2 m =
      b 2 a + (m:ℝ)*deriv (b 1) a +
        (m:ℝ)^2/2*iteratedDeriv 2 (b 0) a := by
  norm_num [bondJet,Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one] <;> ring

/-- The actual degree-two truncation of the product of the bond jets
Q_r(m)=(L_r)_{m,m-1} in the manuscript's walk expansion. -/
def actualJetWalkProduct {n : ℕ} {d : ℝ} (b : Profiles) (a : ℝ)
    (start : ℤ) (w : Walk n d) : ℝ[X] :=
  ∏ k : Fin n, (Polynomial.monomial 0 (bondJet b a 0 (walkBondIndex start w k)) +
    Polynomial.monomial 1 (bondJet b a 1 (walkBondIndex start w k)) +
    Polynomial.monomial 2 (bondJet b a 2 (walkBondIndex start w k)))

theorem actual_open_jet_product {n : ℕ} (b : Profiles) (a : ℝ) (w : Walk n 1) :
    actualJetWalkProduct b a (-1) w =
      literalWalkProduct (b 0 a) (b 1 a) (deriv (b 0) a)
        (b 2 a) (deriv (b 1) a) (iteratedDeriv 2 (b 0) a) w := by
  unfold actualJetWalkProduct literalWalkProduct
  apply Finset.prod_congr rfl
  intro k _
  rw [bond_zero,actual_bond_jet_one,actual_bond_jet_two,open_bond_index]
  have h : centeredCoordinate w k ^ 2 / 2 * iteratedDeriv 2 (b 0) a =
      iteratedDeriv 2 (b 0) a / 2 * centeredCoordinate w k ^ 2 := by ring
  rw [h]
  congr 2 <;> ring

/-- Site-centered closed walks have exactly the half-step shift in
c1=b1+b0'/2 and c2=b2+b1'/2+b0''/8 of eq. ul-krein-C2. -/
theorem actual_closed_jet_product {n : ℕ} (b : Profiles) (a : ℝ) (w : Walk n 0) :
    actualJetWalkProduct b a 0 w =
      literalWalkProduct (b 0 a) (b 1 a + deriv (b 0) a/2) (deriv (b 0) a)
        (b 2 a + deriv (b 1) a/2 + iteratedDeriv 2 (b 0) a/8)
        (deriv (b 1) a + iteratedDeriv 2 (b 0) a/2)
        (iteratedDeriv 2 (b 0) a) w := by
  unfold actualJetWalkProduct literalWalkProduct
  apply Finset.prod_congr rfl
  intro k _
  rw [bond_zero,actual_bond_jet_one,actual_bond_jet_two,closed_bond_index]
  have h1 : b 1 a + (centeredCoordinate w k + 1/2)*deriv (b 0) a =
      b 1 a + deriv (b 0) a/2 + deriv (b 0) a*centeredCoordinate w k := by ring
  have h2 : b 2 a + (centeredCoordinate w k + 1/2)*deriv (b 1) a +
      (centeredCoordinate w k + 1/2)^2/2*iteratedDeriv 2 (b 0) a =
      (b 2 a + deriv (b 1) a/2 + iteratedDeriv 2 (b 0) a/8) +
        (deriv (b 1) a + iteratedDeriv 2 (b 0) a/2)*centeredCoordinate w k +
        iteratedDeriv 2 (b 0) a/2*centeredCoordinate w k^2 := by ring
  rw [h1,h2]

end UniformLanczos.Theorem516ActualPairProducts20261206

#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.bondWeight_reverse
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.total_bond_weight
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.totalWeight_sum
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.totalWeight_square_sum
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.centered_total
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_total_square
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_pair_products
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_open_pair_products
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_closed_pair_products
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.affine_pair_sum
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_affine_pair_average
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_second_insertion_average
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_second_insertion
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.open_second_insertion
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.closed_second_insertion

#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.normalized_product_coefficients
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.normalized_walk_coeff_two
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.normalized_walk_coeff_two_average

#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.literal_walk_normalization
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.normalized_walk_coeff_one
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.literal_walk_first_average
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.literal_open_second_average
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.literal_closed_second_average
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.literal_empty_walk_coeff
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.singleton_open_coordinate
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.literal_single_open_walk_coeff

#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.integerStep_cast
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.centered_coordinate_prefix
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.walkBondIndex_cast
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.open_bond_index
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.closed_bond_index
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_one
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_two
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_open_jet_product
#print axioms UniformLanczos.Theorem516ActualPairProducts20261206.actual_closed_jet_product
