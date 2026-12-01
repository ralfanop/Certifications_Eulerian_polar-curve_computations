import Mathlib

/-! A concrete Fourier coefficient Hilbert space for the periodic
Sobolev step of M15 §11.10. Bounded diagonal multipliers, a norm
comparison and finite Fourier truncations. The subsequent Rellich
module will prove compactness and transfer to the circle. -/
noncomputable section
open scoped ENNReal
namespace Manuscript15.PeriodicFourierMultiplier20261201

abbrev Seq := lp (fun _ : ℤ => ℂ) 2

theorem sq_summable (f : Seq) : Summable (fun n : ℤ => ‖f n‖^2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  simpa using h

theorem sq_norm (f : Seq) : ‖f‖^2 = ∑' n : ℤ, ‖f n‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f

theorem bounded_product_mem (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (f : Seq) :
    Memℓp (fun n => a n*f n) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs := (sq_summable f).mul_left (C^2)
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ hs
  intro n
  rw [norm_mul, mul_pow]
  have h := (sq_le_sq₀ (norm_nonneg (a n)) hC).2 (ha n)
  exact mul_le_mul_of_nonneg_right h (sq_nonneg ‖f n‖)

def diagonalLinear (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : Seq →ₗ[ℂ] Seq where
  toFun f := ⟨fun n => a n*f n, bounded_product_mem a C hC ha f⟩
  map_add' f g := by
    ext n
    change a n*(f n+g n)=a n*f n+a n*g n
    ring
  map_smul' c f := by
    ext n
    change a n*(c*f n)=c*(a n*f n)
    ring

theorem diagonal_norm (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (f : Seq) :
    ‖diagonalLinear a C hC ha f‖ ≤ C*‖f‖ := by
  let g := diagonalLinear a C hC ha f
  have hg : ‖g‖^2 ≤ (C*‖f‖)^2 := by
    rw [sq_norm g, mul_pow, sq_norm f, ← tsum_mul_left]
    apply (sq_summable g).tsum_le_tsum _ ((sq_summable f).mul_left (C^2))
    intro n
    change ‖a n*f n‖^2 ≤ C^2*‖f n‖^2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).2 (ha n)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg g) (mul_nonneg hC (norm_nonneg f))).1 hg

def diagonal (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : Seq →L[ℂ] Seq :=
  (diagonalLinear a C hC ha).mkContinuous C (diagonal_norm a C hC ha)

theorem diagonal_apply (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (f : Seq) (n : ℤ) :
    diagonal a C hC ha f n = a n*f n := rfl

theorem diagonal_difference_bound (a b : ℤ → ℂ) (C D ε : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (he : 0 ≤ ε)
    (ha : ∀ n, ‖a n‖ ≤ C) (hb : ∀ n, ‖b n‖ ≤ D)
    (hab : ∀ n, ‖a n-b n‖ ≤ ε) :
    ‖diagonal a C hC ha-diagonal b D hD hb‖ ≤ ε := by
  have h : diagonal a C hC ha-diagonal b D hD hb =
      diagonal (fun n => a n-b n) ε he hab := by
    ext f n
    change a n*f n-b n*f n=(a n-b n)*f n
    ring
  rw [h]
  exact ContinuousLinearMap.opNorm_le_bound _ he (diagonal_norm (fun n => a n-b n) ε he hab)

def cutoff (a : ℤ → ℂ) (s : Finset ℤ) (n : ℤ) : ℂ :=
  if n ∈ s then a n else 0

theorem cutoff_bound (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (s : Finset ℤ) (n : ℤ) :
    ‖cutoff a s n‖ ≤ C := by
  by_cases h : n ∈ s <;> simp [cutoff,h,ha,hC]

theorem cutoff_compact (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (s : Finset ℤ) :
    IsCompactOperator (diagonal (cutoff a s) C hC (cutoff_bound a C hC ha s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : diagonal (cutoff a ∅) C hC (cutoff_bound a C hC ha ∅) = 0 := by
      ext f n
      simp [diagonal_apply,cutoff]
    rw [h]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    let ev : Seq →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 i
    let inc : ℂ →L[ℂ] Seq := lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i
    let R : Seq →L[ℂ] Seq := inc.comp (a i • ev)
    have hR : IsCompactOperator R := by
      change IsCompactOperator (inc ∘ (a i • ev))
      exact (isCompactOperator_of_locallyCompactSpace_rng inc).comp_clm (a i • ev)
    have he : diagonal (cutoff a (insert i s)) C hC (cutoff_bound a C hC ha (insert i s)) =
        R+diagonal (cutoff a s) C hC (cutoff_bound a C hC ha s) := by
      ext f n
      change cutoff a (insert i s) n*f n =
        (lp.single 2 i (a i*f i) : Seq) n+cutoff a s n*f n
      by_cases hn : n=i
      · subst n
        simp [cutoff,hi,lp.coeFn_single]
      · simp [cutoff,hn,lp.coeFn_single,Pi.single_eq_of_ne hn]
    rw [he]
    exact hR.add ih

theorem compact_diagonal (a : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C)
    (hvan : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℤ, ∀ n ∉ s, ‖a n‖ ≤ ε) :
    IsCompactOperator (diagonal a C hC ha) := by
  have hclosed : IsClosed {f : Seq →L[ℂ] Seq | IsCompactOperator f} :=
    isClosed_setOfPred_isCompactOperator
  have hmem : diagonal a C hC ha ∈ closure {f : Seq →L[ℂ] Seq | IsCompactOperator f} := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨s,hs⟩ := hvan (ε/2) (by linarith)
    refine ⟨diagonal (cutoff a s) C hC (cutoff_bound a C hC ha s),
      cutoff_compact a C hC ha s, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖diagonal a C hC ha-diagonal (cutoff a s) C hC
        (cutoff_bound a C hC ha s)‖ ≤ ε/2 := by
      apply diagonal_difference_bound a (cutoff a s) C C (ε/2) hC hC (by linarith) ha
        (cutoff_bound a C hC ha s)
      intro n
      by_cases hn : n ∈ s
      · simp [cutoff,hn] <;> linarith
      · simpa [cutoff,hn] using hs n hn
    linarith
  rwa [hclosed.closure_eq] at hmem

end Manuscript15.PeriodicFourierMultiplier20261201

#print axioms Manuscript15.PeriodicFourierMultiplier20261201.sq_summable
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.sq_norm
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.bounded_product_mem
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.diagonal_norm
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.diagonal_apply
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.diagonal_difference_bound
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.cutoff_bound
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.cutoff_compact
#print axioms Manuscript15.PeriodicFourierMultiplier20261201.compact_diagonal
