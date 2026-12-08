import UniformLanczos.Theorem516ActualWalkAverages20261206

noncomputable section
open Finset
open UniformLanczos.Theorem516WalkMoments20261206
open UniformLanczos.Theorem516ActualWalkAverages20261206

namespace UniformLanczos.Theorem516ActualBondMoments20261206

theorem average_add {n : ℕ} {d : ℝ} (f g : Walk n d → ℝ) :
    average (fun w => f w + g w) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

theorem average_sub {n : ℕ} {d : ℝ} (f g : Walk n d → ℝ) :
    average (fun w => f w - g w) = average f - average g := by
  unfold average
  rw [Finset.sum_sub_distrib, sub_div]

/-- A literal linear statistic of the actual conditional increment words. -/
def linearStatistic {n : ℕ} {d : ℝ} (a : Fin n → ℝ) (w : Walk n d) : ℝ :=
  ∑ i, a i * increment w i

theorem weighted_mean {n : ℕ} {d : ℝ} [Nonempty (Walk n d)] (a : Fin n → ℝ) :
    average (linearStatistic (d := d) a) = (∑ i, a i) * (d / (n:ℝ)) := by
  unfold linearStatistic
  rw [average_sum]
  simp_rw [average_mul_left, actual_first_moment]
  rw [Finset.sum_mul]

/-- Exact quadratic statistic; the diagonal and distinct-pair terms are
computed from the already certified moments of the actual walk ensemble. -/
theorem weighted_square {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1 < n) (a : Fin n → ℝ) :
    average (fun w : Walk n d => linearStatistic a w ^ 2) =
      (1 - rawPair (n:ℝ) d) * (∑ i, a i ^ 2) +
        rawPair (n:ℝ) d * (∑ i, a i) ^ 2 := by
  classical
  let c := rawPair (n:ℝ) d
  have hentry (i j : Fin n) :
      average (fun w : Walk n d => (a i * a j) * (increment w i * increment w j)) =
        (if i = j then (1-c) * a i ^ 2 else 0) + c * (a i * a j) := by
    rw [average_mul_left]
    by_cases h : i = j
    · subst j
      simp_rw [increment_square]
      rw [average_const]
      try simp only [if_true]
      ring
    · rw [actual_pair_moment hn h, if_neg h]
      dsimp [c]
      ring
  have hexpand :
      (fun w : Walk n d => linearStatistic a w ^ 2) =
      (fun w : Walk n d => ∑ i : Fin n, ∑ j : Fin n,
        (a i * a j) * (increment w i * increment w j)) := by
    funext w
    unfold linearStatistic
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand, average_sum]
  simp_rw [average_sum, hentry, Finset.sum_add_distrib]
  have hdiag :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (1-c) * a i ^ 2 else 0) =
        (1-c) * (∑ i, a i ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hoff :
      (∑ i : Fin n, ∑ j : Fin n, c * (a i * a j)) =
        c * (∑ i, a i) ^ 2 := by
    calc
      _ = ∑ i : Fin n, (c * a i) * (∑ j : Fin n, a j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
        ring
  rw [hdiag, hoff]

theorem shifted_square {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1 < n) (a : Fin n → ℝ) (v : ℝ) :
    average (fun w : Walk n d => (linearStatistic a w - v)^2) =
      (1-rawPair (n:ℝ) d)*(∑ i, a i^2) +
      rawPair (n:ℝ) d*(∑ i, a i)^2 -
      2*v*((∑ i, a i)*(d/(n:ℝ))) + v^2 := by
  have he :
      (fun w : Walk n d => (linearStatistic a w-v)^2) =
      (fun w : Walk n d => linearStatistic a w^2 -
        (2*v)*linearStatistic a w + v^2) := by
    funext w
    ring
  rw [he, average_add, average_sub, average_mul_left, average_const,
    weighted_square hn, weighted_mean]

/-- Preceding increments have weight one, the current increment has
weight one half, and subsequent increments have weight zero. -/
def bondWeight {n : ℕ} (k i : Fin n) : ℝ :=
  if i < k then 1 else if i = k then 1/2 else 0

theorem prefix_weight_count {n : ℕ} (k : Fin n) :
    (∑ i : Fin n, if i < k then (1:ℝ) else 0) = (k.val:ℝ) := by
  classical
  have h : (Finset.univ : Finset (Fin n)).filter (fun i => i < k) = Finset.Iio k := by
    ext i
    simp
  rw [← Finset.sum_filter, h]
  simp

theorem bondWeight_sum {n : ℕ} (k : Fin n) :
    (∑ i, bondWeight k i) = (k.val:ℝ)+1/2 := by
  have h (i : Fin n) : bondWeight k i =
      (if i < k then (1:ℝ) else 0) + (if i = k then (1:ℝ)/2 else 0) := by
    by_cases hi : i < k
    · have hne : i ≠ k := ne_of_lt hi
      simp [bondWeight, hi, hne]
    · simp [bondWeight, hi]
  simp_rw [h]
  rw [Finset.sum_add_distrib, prefix_weight_count]
  simp

theorem bondWeight_square_sum {n : ℕ} (k : Fin n) :
    (∑ i, bondWeight k i ^ 2) = (k.val:ℝ)+1/4 := by
  have h (i : Fin n) : bondWeight k i ^ 2 =
      (if i < k then (1:ℝ) else 0) + (if i = k then (1:ℝ)/4 else 0) := by
    by_cases hi : i < k
    · have hne : i ≠ k := ne_of_lt hi
      simp [bondWeight, hi, hne]
    · by_cases he : i = k <;> norm_num [bondWeight, hi, he]
  simp_rw [h]
  rw [Finset.sum_add_distrib, prefix_weight_count]
  simp

/-- The actual centered coordinate of the bond at step k, exactly as
in the remark after Theorem 5.16. Also covers the closed walks in 5.21. -/
def centeredCoordinate {n : ℕ} {d : ℝ} (w : Walk n d) (k : Fin n) : ℝ :=
  linearStatistic (bondWeight k) w - d/2

theorem actual_coordinate_mean {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (k : Fin n) :
    average (fun w : Walk n d => centeredCoordinate w k) =
      (d/(n:ℝ))*((k.val:ℝ)+1/2)-d/2 := by
  unfold centeredCoordinate
  rw [average_sub, average_const, weighted_mean, bondWeight_sum]
  ring

theorem actual_coordinate_square {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) (k : Fin n) :
    average (fun w : Walk n d => centeredCoordinate w k ^ 2) =
      coordinateSquare (n:ℝ) d (k.val:ℝ) := by
  unfold centeredCoordinate
  rw [shifted_square hn, bondWeight_square_sum, bondWeight_sum]
  unfold coordinateSquare
  ring

theorem actual_centered_mean_zero {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 0<n) :
    average (fun w : Walk n d => ∑ k, centeredCoordinate w k) = 0 := by
  rw [average_sum]
  simp_rw [actual_coordinate_mean]
  calc
    _ = ∑ k ∈ range n, ((d/(n:ℝ))*((k:ℝ)+1/2)-d/2) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (d/(n:ℝ))*((k:ℝ)+1/2)-d/2) n
    _ = 0 := centered_mean_zero n hn d

theorem actual_sum_coordinate_squares {n : ℕ} {d : ℝ} [Nonempty (Walk n d)]
    (hn : 1<n) :
    average (fun w : Walk n d => ∑ k, centeredCoordinate w k ^ 2) =
      coordinateSquares n d := by
  rw [average_sum]
  simp_rw [actual_coordinate_square hn]
  unfold coordinateSquares
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => coordinateSquare (n:ℝ) d (k:ℝ)) n

theorem actual_open_coordinate_squares {n : ℕ} [Nonempty (Walk n 1)]
    (hn : 1<n) :
    average (fun w : Walk n 1 => ∑ k, centeredCoordinate w k ^ 2) =
      ((n:ℝ)^2-1)/6 := by
  rw [actual_sum_coordinate_squares hn, (open_walk_second_moments n hn).1]

theorem actual_closed_coordinate_squares {n : ℕ} [Nonempty (Walk n 0)]
    (hn : 1<n) :
    average (fun w : Walk n 0 => ∑ k, centeredCoordinate w k ^ 2) =
      (n:ℝ)*(2*n-1)/12 := by
  rw [actual_sum_coordinate_squares hn, (closed_walk_second_moments n hn).1]

end UniformLanczos.Theorem516ActualBondMoments20261206

#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.average_add
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.average_sub
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.weighted_mean
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.weighted_square
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.shifted_square
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.prefix_weight_count
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.bondWeight_sum
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.bondWeight_square_sum
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.actual_coordinate_mean
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.actual_coordinate_square
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.actual_centered_mean_zero
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.actual_sum_coordinate_squares
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.actual_open_coordinate_squares
#print axioms UniformLanczos.Theorem516ActualBondMoments20261206.actual_closed_coordinate_squares
