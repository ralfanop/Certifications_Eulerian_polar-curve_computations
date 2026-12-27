import M15_V607S_ZeroLogEquation

/-! Exact interchange of finite radial sums and the backward Laplace
integrals. Positive radial degree shifts the Laplace rate by that degree. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem logRadialPower_meas (ell : ℝ) (m : ℕ) :
    StronglyMeasurable (fun s => logRadialPower ell s m) :=
  (show Continuous (fun s => logRadialPower ell s m) by unfold logRadialPower; fun_prop).stronglyMeasurable

theorem logRadialPower_bound {ell s : ℝ} (hs : 1≤s) (m : ℕ) :
    ‖logRadialPower ell s m‖≤(Real.exp (-ell))^m := by
  rw [logRadialPower_norm]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) _

theorem sum_cond_shift {E : Type*} [AddCommMonoid E] (f : ℕ→E) (N p : ℕ) :
    (Finset.sum (Finset.range N) (fun i => ite (p ≤ i) (f (i-p)) 0))=∑ i ∈ Finset.range (N-p),f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : p≤N
    · rw [if_pos h,show N+1-p=(N-p)+1 by omega,Finset.sum_range_succ]
    · rw [if_neg h,add_zero,show N+1-p=0 by omega,show N-p=0 by omega]

def scalarRadialSum (ell : ℝ) (Z : ℕ→ℝ→ℂ) (N : ℕ) (s : ℝ) : ℂ :=
  ∑ m ∈ Finset.range N,logRadialPower ell s m*Z m s

theorem scalarRadialSum_meas (ell : ℝ) (Z : ℕ→ℝ→ℂ) (N : ℕ)
    (hm : ∀ m, StronglyMeasurable (Z m)) :
    StronglyMeasurable (scalarRadialSum ell Z N) :=
  Finset.stronglyMeasurable_sum _ fun m _ => (logRadialPower_meas ell m).mul (hm m)

theorem scalarRadialSum_bound {ell : ℝ} (he : 0≤ell) {Z : ℕ→ℝ→ℂ}
    (hb : ∀ m, ∃ C : ℝ, 0≤C ∧ ∀ s≥1, ‖Z m s‖≤C) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ s≥1, ‖scalarRadialSum ell Z N s‖≤C := by
  choose C hC hbound using hb
  refine ⟨∑ m ∈ Finset.range N,C m,Finset.sum_nonneg (fun m _ => hC m),fun s hs => ?_⟩
  unfold scalarRadialSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
  rw [norm_mul]
  exact (mul_le_mul (logRadialPower_norm_le_one he hs m) (hbound m s hs)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem scalarRadialSum_transfer {ell : ℝ} (he : 0≤ell) {F : ℝ→ℂ} {M : ℝ}
    (hM : 0≤M) (hF : StronglyMeasurable F) (hFb : ∀ s≥1, ‖F s‖≤M)
    {Z : ℕ→ℝ→ℂ} (hm : ∀ m, StronglyMeasurable (Z m))
    (hb : ∀ m, ∃ C : ℝ, 0≤C ∧ ∀ s≥1, ‖Z m s‖≤C)
    {p : ℕ} (hp : 0<p) (N : ℕ) {s : ℝ} (hs : 1≤s) :
    logRadialPower ell s p*backwardLaplace p (fun u => F u*scalarRadialSum ell Z N u) s=
      ∑ m ∈ Finset.range N,logRadialPower ell s (p+m)*
        backwardLaplace (p+m:ℕ) (fun u => F u*Z m u) s := by
  obtain ⟨C,hC,hb'⟩ := scalarRadialSum_bound he hb N
  have hmf : StronglyMeasurable (fun u => F u*scalarRadialSum ell Z N u) :=
    hF.mul (scalarRadialSum_meas ell Z N hm)
  have hbf : ∀ u≥1, ‖F u*scalarRadialSum ell Z N u‖≤M*C := fun u hu => by
    rw [norm_mul]
    exact mul_le_mul (hFb u hu) (hb' u hu) (norm_nonneg _) hM
  have hI := (logRadial_integral hmf (mul_nonneg hM hC) hbf ell hs hp).2
  rw [← hI]
  have hsum : (fun u => logRadialPower ell u p*(F u*scalarRadialSum ell Z N u))=
      fun u => ∑ m ∈ Finset.range N,logRadialPower ell u (p+m)*(F u*Z m u) := by
    funext u
    unfold scalarRadialSum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm'
    unfold logRadialPower
    rw [pow_add]
    ring
  rw [hsum,integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro m hm'
    obtain ⟨D,hD,hbD⟩ := hb m
    have hbound : ∀ u≥1, ‖F u*Z m u‖≤M*D := fun u hu => by
      rw [norm_mul]
      exact mul_le_mul (hFb u hu) (hbD u hu) (norm_nonneg _) hM
    exact (logRadial_integral (hF.mul (hm m)) (mul_nonneg hM hD) hbound ell hs (by omega : 0<p+m)).2
  · intro m hm'
    obtain ⟨D,hD,hbD⟩ := hb m
    have hbound : ∀ u≥1, ‖F u*Z m u‖≤M*D := fun u hu => by
      rw [norm_mul]
      exact mul_le_mul (hFb u hu) (hbD u hu) (norm_nonneg _) hM
    exact (logRadial_integral (hF.mul (hm m)) (mul_nonneg hM hD) hbound ell hs (by omega : 0<p+m)).1

theorem backwardLaplace_sub {a : ℝ} (ha : 1≤a) {f h : ℝ→ℂ}
    (hf : StronglyMeasurable f) (hh : StronglyMeasurable h)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hfb : ∀ s≥1, ‖f s‖≤A) (hhb : ∀ s≥1, ‖h s‖≤B) {s : ℝ} (hs : 1≤s) :
    backwardLaplace a f s-backwardLaplace a h s=backwardLaplace a (fun u => f u-h u) s := by
  rw [backwardLaplace_eq,backwardLaplace_eq,backwardLaplace_eq]
  have he : (fun v : ℝ => (Real.exp (a*(s-v)):ℂ)*(f v-h v))=
      fun v => (Real.exp (a*(s-v)):ℂ)*f v-(Real.exp (a*(s-v)):ℂ)*h v := by funext v; rw [mul_sub]
  rw [he]
  exact (integral_sub (backwardLaplace_integrable_bound ha hA hf hfb hs).1
    (backwardLaplace_integrable_bound ha hB hh hhb hs).1).symm

end M15.Normalized.ComplexGeometry
