import Mathlib

noncomputable section
open Finset
namespace UniformLanczos.Theorem516WalkMoments20261206

/-- Sum of the squared weights of the preceding increments and half
the current increment, for the n centered bond coordinates. -/
theorem bond_weight_square_sum (n : ℕ) :
    (∑ k ∈ range n,((k:ℝ)+1/4)) = (n:ℝ)*(2*n-1)/4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem bond_weight_total (n : ℕ) :
    (∑ k ∈ range n,((k:ℝ)+1/2)) = (n:ℝ)^2/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem bond_weight_total_square (n : ℕ) :
    (∑ k ∈ range n,((k:ℝ)+1/2)^2) = (n:ℝ)*(4*(n:ℝ)^2-1)/12 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

/-- For exchangeable increments of squared value one and total
displacement d, the common distinct-pair raw moment is c.
This uses the fixed-displacement identity, not independence. -/
def rawPair (n d : ℝ) : ℝ := (d^2-n)/(n*(n-1))

/-- The actual centered coordinate second moment as a function of its
step index, after inserting the exchangeable increment moments. -/
def coordinateSquare (n d k : ℝ) : ℝ :=
  (1-rawPair n d)*(k+1/4) + rawPair n d*(k+1/2)^2 -
    (d^2/n)*(k+1/2)+d^2/4

def coordinateSquares (n : ℕ) (d : ℝ) : ℝ :=
  ∑ k ∈ range n,coordinateSquare (n:ℝ) d (k:ℝ)

/-- The second moment of the sum of centered coordinates, expressed
in the reversed triangular increment weights. -/
def totalSquare (n : ℕ) (d : ℝ) : ℝ :=
  (1-rawPair (n:ℝ) d)*((n:ℝ)*(4*(n:ℝ)^2-1)/12) +
    rawPair (n:ℝ) d*((n:ℝ)^2/2)^2 - (n:ℝ)^2*d^2/4

def pairProducts (n : ℕ) (d : ℝ) : ℝ :=
  (totalSquare n d-coordinateSquares n d)/2

theorem coordinate_squares_formula (n : ℕ) (d : ℝ) :
    coordinateSquares n d =
      (1-rawPair (n:ℝ) d)*((n:ℝ)*(2*n-1)/4) +
      rawPair (n:ℝ) d*((n:ℝ)*(4*(n:ℝ)^2-1)/12) -
      (d^2/(n:ℝ))*((n:ℝ)^2/2)+(n:ℝ)*d^2/4 := by
  unfold coordinateSquares coordinateSquare
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  rw [bond_weight_square_sum,bond_weight_total_square,bond_weight_total]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Open central-bond walk, displacement one: the two exact
polynomials used in the explicit b₂ coefficient. The remaining
identification is with the finite conditional-walk expectation. -/
theorem open_walk_second_moments (n : ℕ) (hn : 1<n) :
    coordinateSquares n 1 = ((n:ℝ)^2-1)/6 ∧
    pairProducts n 1 = ((n:ℝ)-1)*((n:ℝ)^2-1)/24 := by
  have hnr : (1:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by linarith
  have h1 : (n:ℝ)-1≠0 := by linarith
  have hs : coordinateSquares n 1 = ((n:ℝ)^2-1)/6 := by
    rw [coordinate_squares_formula]
    unfold rawPair
    field_simp [h0,h1] <;> ring
  refine ⟨hs,?_⟩
  unfold pairProducts totalSquare rawPair
  rw [hs]
  field_simp [h0,h1] <;> ring

/-- Closed site-centered walk, displacement zero: the exact
polynomials used in the second metric coefficient. -/
theorem closed_walk_second_moments (n : ℕ) (hn : 1<n) :
    coordinateSquares n 0 = (n:ℝ)*(2*n-1)/12 ∧
    pairProducts n 0 = (n:ℝ)*((n:ℝ)^2-(n:ℝ)+1)/24 := by
  have hnr : (1:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by linarith
  have h1 : (n:ℝ)-1≠0 := by linarith
  have hs : coordinateSquares n 0 = (n:ℝ)*(2*n-1)/12 := by
    rw [coordinate_squares_formula]
    unfold rawPair
    field_simp [h0,h1] <;> ring
  refine ⟨hs,?_⟩
  unfold pairProducts totalSquare rawPair
  rw [hs]
  field_simp [h0,h1] <;> ring

/-- Mean of the sum of centered bond coordinates for fixed
displacement: the linear correction vanishes by the exact triangular
weight sum. -/
theorem centered_mean_zero (n : ℕ) (hn : 0<n) (d : ℝ) :
    (∑ k ∈ range n, ((d/(n:ℝ))*((k:ℝ)+1/2)-d/2)) = 0 := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,bond_weight_total]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [h] <;> ring

end UniformLanczos.Theorem516WalkMoments20261206
#print axioms UniformLanczos.Theorem516WalkMoments20261206.bond_weight_square_sum
#print axioms UniformLanczos.Theorem516WalkMoments20261206.bond_weight_total
#print axioms UniformLanczos.Theorem516WalkMoments20261206.bond_weight_total_square
#print axioms UniformLanczos.Theorem516WalkMoments20261206.coordinate_squares_formula
#print axioms UniformLanczos.Theorem516WalkMoments20261206.open_walk_second_moments
#print axioms UniformLanczos.Theorem516WalkMoments20261206.closed_walk_second_moments
#print axioms UniformLanczos.Theorem516WalkMoments20261206.centered_mean_zero
