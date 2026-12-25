import M15_V574B_BreakSeries

noncomputable section
open Filter
open scoped Topology BigOperators
namespace M15.BrokenStick

def madelungPartial (m : ℕ) : ℝ :=
  2*∑ k ∈ Finset.range m, (-1:ℝ)^(k+1)/((k:ℝ)+1)

theorem madelung_even_cutoffs (m : ℕ) :
    madelungPartial (2*m) = ∑ k ∈ Finset.range m, -2*harmonicPair k := by
  induction m with
  | zero => simp [madelungPartial]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,madelungPartial,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    unfold madelungPartial at ih
    rw [show (-1:ℝ)^(2*m+1+1)=1 by rw [show 2*m+1+1=2*(m+1) by omega,pow_mul]; norm_num,
      show (-1:ℝ)^(2*m+1) = -1 by rw [pow_succ,pow_mul]; norm_num]
    push_cast
    rw [← ih]
    unfold harmonicPair
    ring

theorem madelung_odd_cutoffs (m : ℕ) :
    madelungPartial (2*m+1) = madelungPartial (2*m)-2/(2*(m:ℝ)+1) := by
  unfold madelungPartial
  rw [Finset.sum_range_succ,show (-1:ℝ)^(2*m+1) = -1 by rw [pow_succ,pow_mul]; norm_num]
  push_cast
  ring

theorem madelung_even_limit :
    Tendsto (fun m => madelungPartial (2*m)) atTop (𝓝 (-Real.log 4)) := by
  simp_rw [madelung_even_cutoffs]
  exact madelung_symmetric_pairs.tendsto_sum_nat

theorem madelung_odd_limit :
    Tendsto (fun m => madelungPartial (2*m+1)) atTop (𝓝 (-Real.log 4)) := by
  have h : Tendsto (fun m : ℕ => 2*(m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m] : ∀ m : ℕ, (m:ℝ) ≤ 2*(m:ℝ)+1) tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun m : ℕ => (2:ℝ)/(2*(m:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul 2
  simpa [madelung_odd_cutoffs] using madelung_even_limit.sub h'

theorem madelung_symmetric_cutoff_limit :
    Tendsto madelungPartial atTop (𝓝 (-Real.log 4)) := by
  have he := Metric.tendsto_atTop.mp madelung_even_limit
  have ho := Metric.tendsto_atTop.mp madelung_odd_limit
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a,ha⟩ := he ε hε
  obtain ⟨b,hb⟩ := ho ε hε
  refine ⟨2*max a b, fun n hn => ?_⟩
  have hna : a ≤ n/2 := by omega
  have hnb : b ≤ n/2 := by omega
  have hpar : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases hpar with h|h
  · rw [h]
    exact ha _ hna
  · rw [h]
    exact hb _ hnb

end M15.BrokenStick
