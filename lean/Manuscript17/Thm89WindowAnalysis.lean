import Mathlib
import Manuscript17.Dec16ResidualWindow

noncomputable section
namespace Manuscript17.Thm89WindowAnalysis
open Finset Filter Set
open Manuscript17.Dec16ResidualWindow
/-! thm:m17-res-window. Quantitative Schur form bound with actual
row/column sums, bounded-overlap IMS defect, rectangular plane-wave
overlaps for finite-range convolution, and the final two-stage
epsilon argument. The smooth Hilbert--Schmidt functional calculus
and local coefficient comparison remain separate dependencies. -/
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem weighted_row_column_bound (A : ι → ι → ℂ) (v : ι → ℂ) (R C : ℝ)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hc : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    (∑ i, ∑ j, ‖A i j‖*(‖v i‖*‖v j‖)) ≤
      (R+C)/2*(∑ i, ‖v i‖^2) := by
  calc
    _ ≤ ∑ i, ∑ j, ‖A i j‖*((‖v i‖^2+‖v j‖^2)/2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      nlinarith [sq_nonneg (‖v i‖-‖v j‖)]
    _ = ((∑ i, (∑ j, ‖A i j‖)*‖v i‖^2)+(∑ j, (∑ i, ‖A i j‖)*‖v j‖^2))/2 := by
      have he : ∀ i j, ‖A i j‖*((‖v i‖^2+‖v j‖^2)/2)=
          (‖A i j‖*‖v i‖^2+‖A i j‖*‖v j‖^2)/2 := by intros; ring
      have h1 : (∑ i, ∑ j, ‖A i j‖ * ‖v i‖^2) =
          ∑ i, (∑ j, ‖A i j‖)*‖v i‖^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
      have h2 : (∑ i, ∑ j, ‖A i j‖ * ‖v j‖^2) =
          ∑ j, (∑ i, ‖A i j‖)*‖v j‖^2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_mul]
      calc
        _ = (∑ i, ∑ j, (‖A i j‖*‖v i‖^2+‖A i j‖*‖v j‖^2))/2 := by
          simp only [he, Finset.sum_div]
        _ = _ := by rw [show (∑ i, ∑ j, (‖A i j‖*‖v i‖^2+‖A i j‖*‖v j‖^2)) =
            (∑ i, ∑ j, ‖A i j‖*‖v i‖^2)+(∑ i, ∑ j, ‖A i j‖*‖v j‖^2) by simp only [Finset.sum_add_distrib], h1,h2]
    _ ≤ _ := by
      have hR : (∑ i, (∑ j, ‖A i j‖)*‖v i‖^2) ≤ R*(∑ i, ‖v i‖^2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
      have hC : (∑ j, (∑ i, ‖A i j‖)*‖v j‖^2) ≤ C*(∑ j, ‖v j‖^2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
      linarith

theorem schur_quadratic_bound (A : ι → ι → ℂ) (v : ι → ℂ) (R C : ℝ)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hc : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    ‖form A v‖ ≤ (R+C)/2*(∑ i, ‖v i‖^2) := by
  unfold form
  calc
    _ ≤ ∑ i, ‖∑ j, star (v i)*A i j*v j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖star (v i)*A i j*v j‖ := by
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ i, ∑ j, ‖A i j‖*(‖v i‖*‖v j‖) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [norm_mul,norm_star]
      ring
    _ ≤ _ := weighted_row_column_bound A v R C hr hc

theorem overlap_defect_sparse (χ : κ → ι → ℝ) (i j : ι) (S : Finset κ) (B : ℝ)
    (hz : ∀ l ∉ S, χ l i=χ l j) (hb : ∀ l ∈ S, |χ l i-χ l j| ≤ B) :
    defect χ i j ≤ (S.card:ℝ)*B^2 := by
  classical
  unfold defect
  rw [← Finset.sum_subset (Finset.subset_univ S) (by intro l _ hl; rw [hz l hl,sub_self]; norm_num)]
  calc
    _ ≤ ∑ l ∈ S, B^2 := by
      apply Finset.sum_le_sum
      intro l hl
      have h := hb l hl
      have hB := (abs_nonneg _).trans h
      have hh := mul_le_mul h h (abs_nonneg _) hB
      simpa [← sq,sq_abs] using hh
    _ = _ := by simp

def imsMatrix (A : ι → ι → ℂ) (χ : κ → ι → ℝ) (i j : ι) : ℂ :=
  -((defect χ i j:ℝ):ℂ)/2*A i j

theorem ims_error_is_form (χ : κ → ι → ℝ) (hχ : ∀ i, ∑ l, (χ l i)^2=1)
    (A : ι → ι → ℂ) (v : ι → ℂ) :
    (∑ l, form A (cut χ l v))-form A v=form (imsMatrix A χ) v := by
  rw [ims_identity χ hχ]
  unfold form imsMatrix
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem ims_matrix_row_bound (A : ι → ι → ℂ) (χ : κ → ι → ℝ) (D R : ℝ)
    (hD : 0 ≤ D) (h : ∀ i j, A i j≠0 → defect χ i j ≤ D)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ R) (i : ι) :
    (∑ j, ‖imsMatrix A χ i j‖) ≤ D/2*R := by
  calc
    _ ≤ ∑ j, D/2*‖A i j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hz : A i j=0
      · simp [imsMatrix,hz]
      · unfold imsMatrix
        rw [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (defect_nonnegative χ i j)]
        norm_num
        exact mul_le_mul_of_nonneg_right (by linarith [h i j hz]) (norm_nonneg _)
    _ = D/2*(∑ j, ‖A i j‖) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr i) (by positivity)

theorem ims_matrix_column_bound (A : ι → ι → ℂ) (χ : κ → ι → ℝ) (D R : ℝ)
    (hD : 0 ≤ D) (h : ∀ i j, A i j≠0 → defect χ i j ≤ D)
    (hr : ∀ j, ∑ i, ‖A i j‖ ≤ R) (j : ι) :
    (∑ i, ‖imsMatrix A χ i j‖) ≤ D/2*R := by
  have hh := ims_matrix_row_bound (fun i j => A j i) χ D R hD
    (fun i j hz => by rw [defect_symmetric]; exact h j i hz) hr j
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [imsMatrix,imsMatrix,defect_symmetric χ i j]

theorem ims_quadratic_error (A : ι → ι → ℂ) (χ : κ → ι → ℝ) (v : ι → ℂ)
    (hχ : ∀ i, ∑ l, (χ l i)^2=1) (D R : ℝ)
    (hD : 0 ≤ D) (h : ∀ i j, A i j≠0 → defect χ i j ≤ D)
    (hr : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hc : ∀ j, ∑ i, ‖A i j‖ ≤ R) :
    ‖(∑ l, form A (cut χ l v))-form A v‖ ≤ D*R/2*(∑ i, ‖v i‖^2) := by
  rw [ims_error_is_form χ hχ A v]
  have hh := schur_quadratic_bound (imsMatrix A χ) v (D/2*R) (D/2*R)
    (ims_matrix_row_bound A χ D R hD h hr) (ims_matrix_column_bound A χ D R hD h hc)
  convert hh using 1 <;> ring

/-- The exact overlap for a rectangular plane wave restricted to N sites.
The truncation is a legitimate alternative to the smooth bump in 8.9. -/
def waveOverlap (q : ℂ) (N d : ℕ) : ℂ :=
  ∑ k ∈ range (N-d), star (q^k)*q^(k+d)

theorem unit_power_pair (q : ℂ) (h : star q*q=1) (k d : ℕ) :
    star (q^k)*q^(k+d)=q^d := by
  rw [pow_add,star_pow,← mul_assoc,← mul_pow,h,one_pow,one_mul]

theorem wave_overlap_exact (q : ℂ) (h : star q*q=1) (N d : ℕ) :
    waveOverlap q N d=((N-d:ℕ):ℂ)*q^d := by
  unfold waveOverlap
  simp_rw [unit_power_pair q h]
  simp [nsmul_eq_mul]

theorem rectangular_overlap_error (N d : ℕ) (hN : 0<N) (hd : d≤N) :
    |((N-d:ℕ):ℝ)/(N:ℝ)-1|=(d:ℝ)/(N:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  rw [Nat.cast_sub hd]
  have he : ((N:ℝ)-(d:ℝ))/(N:ℝ)-1= -(d:ℝ)/(N:ℝ) := by field_simp [hn.ne']; ring
  rw [he,neg_div,abs_neg,abs_of_nonneg (by positivity)]

theorem overlap_symbol_bound (N d : ℕ) (hN : 0<N) (hd : d≤N)
    (q c : ℂ) (hq : ‖q‖=1) (hs : star q*q=1) :
    ‖c*(waveOverlap q N d/(N:ℂ))-c*q^d‖=‖c‖*((d:ℝ)/(N:ℝ)) := by
  rw [wave_overlap_exact q hs]
  have hn : (N:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have he : c*(((N-d:ℕ):ℂ)*q^d/(N:ℂ))-c*q^d =
      c*q^d*(((N-d:ℕ):ℂ)/(N:ℂ)-1) := by ring
  rw [he,norm_mul,norm_mul,norm_pow,hq,one_pow,mul_one]
  have hh : (((N-d:ℕ):ℂ)/(N:ℂ)-1)=Complex.ofReal (((N-d:ℕ):ℝ)/(N:ℝ)-1) := by push_cast; rfl
  rw [hh]
  have hnrm : ‖Complex.ofReal (((N-d:ℕ):ℝ)/(N:ℝ)-1)‖ = |((N-d:ℕ):ℝ)/(N:ℝ)-1| := by
    exact Complex.norm_real _
  rw [hnrm,rectangular_overlap_error N d hN hd]

theorem finite_symbol_overlap_error (N R : ℕ) (hN : 0<N) (hR : R≤N)
    (q : ℂ) (hq : ‖q‖=1) (hs : star q*q=1) (c : ℕ→ℂ) :
    ‖(∑ d ∈ range (R+1),c d*(waveOverlap q N d/(N:ℂ)))-
      (∑ d ∈ range (R+1),c d*q^d)‖ ≤
      (∑ d ∈ range (R+1),‖c d‖*(d:ℝ))/(N:ℝ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ range (R+1), ‖c d*(waveOverlap q N d/(N:ℂ))-c d*q^d‖ := norm_sum_le _ _
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdN : d≤N := (Nat.le_of_lt_succ (mem_range.mp hd)).trans hR
      rw [overlap_symbol_bound N d hN hdN q (c d) hq hs]
      ring

theorem two_stage_edge_limit (actual frozen : ℕ→ℝ)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |actual n-frozen n| ≤ 3*ε) :
    Tendsto (fun n => actual n-frozen n) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/4) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  rw [Real.dist_eq,sub_zero]
  exact (hN n hn).trans_lt (by linarith)

theorem edge_approximation_limit (actual frozen : ℕ→ℝ)
    (A P : ℝ→ℕ→ℝ)
    (hA : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |actual n-A ε n| ≤ ε)
    (hP : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |A ε n-P ε n| ≤ ε)
    (hF : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |P ε n-frozen n| ≤ ε) :
    Tendsto (fun n => actual n-frozen n) atTop (nhds 0) := by
  apply two_stage_edge_limit actual frozen
  intro ε he
  obtain ⟨N1,h1⟩ := hA ε he
  obtain ⟨N2,h2⟩ := hP ε he
  obtain ⟨N3,h3⟩ := hF ε he
  refine ⟨max N1 (max N2 N3),?_⟩
  intro n hn
  have a := h1 n (le_trans (le_max_left _ _) hn)
  have b := h2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have c := h3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have heq : actual n-frozen n=(actual n-A ε n)+(A ε n-P ε n)+(P ε n-frozen n) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith [abs_add_le (actual n-A ε n) (A ε n-P ε n)])

theorem eventual_uniform_coercivity (actual frozen : ℕ→ℝ)
    (h : Tendsto (fun n => actual n-frozen n) atTop (nhds 0))
    (hf : ∀ n, 24 ≤ frozen n) : ∃ N : ℕ, ∀ n ≥ N, 12 < actual n := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 h 12 (by norm_num)
  refine ⟨N,?_⟩
  intro n hn
  have hh := hN n hn
  rw [Real.dist_eq,sub_zero] at hh
  linarith [(abs_lt.mp hh).1,hf n]
#print axioms weighted_row_column_bound
#print axioms schur_quadratic_bound
#print axioms overlap_defect_sparse
#print axioms ims_error_is_form
#print axioms ims_matrix_row_bound
#print axioms ims_matrix_column_bound
#print axioms ims_quadratic_error
#print axioms unit_power_pair
#print axioms wave_overlap_exact
#print axioms rectangular_overlap_error
#print axioms overlap_symbol_bound
#print axioms finite_symbol_overlap_error
#print axioms two_stage_edge_limit
#print axioms edge_approximation_limit
#print axioms eventual_uniform_coercivity
end Manuscript17.Thm89WindowAnalysis
