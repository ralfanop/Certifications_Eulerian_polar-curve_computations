import Manuscript15.EllisSection20BirmanSchwinger

/-! M15 §19, (1811)–(1812). Countably many nonnegative modes with prescribed trace.
The spectral representation and the identification of the trace are hypotheses. -/
noncomputable section
namespace Manuscript15.EllisFredholmProduct
open Manuscript15.EllisSection20BirmanSchwinger
open Filter
open scoped Topology

variable {u : ℕ → ℝ} {T : ℝ}

theorem partial_lower (hu : ∀ i, 0 ≤ u i) (s : Finset ℕ) :
    1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j _ => hu j
    nlinarith [mul_le_mul_of_nonneg_left ih (hu i), mul_nonneg (hu i) hs]

theorem partial_upper (hu : ∀ i, 0 ≤ u i) (h : HasSum u T) (s : Finset ℕ) :
    ∏ i ∈ s, (1 + u i) ≤ Real.exp T := by
  calc
    _ ≤ ∏ i ∈ s, Real.exp (u i) := by
      apply Finset.prod_le_prod₀
      · exact fun i _ => add_nonneg zero_le_one (hu i)
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (u i)
    _ = Real.exp (∑ i ∈ s, u i) := (Real.exp_sum s u).symm
    _ ≤ Real.exp T := Real.exp_le_exp.mpr (sum_le_hasSum s (fun i _ => hu i) h)

theorem product_exists (hu : ∀ i, 0 ≤ u i) (h : HasSum u T) :
    Multipliable (fun i => 1 + u i) := by
  let P := fun s : Finset ℕ => ∏ i ∈ s, (1 + u i)
  have hm : Monotone P := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hst
      (fun i _ => add_nonneg zero_le_one (hu i)) (fun i _ _ => le_add_of_nonneg_right (hu i))
  have hb : BddAbove (Set.range P) := by
    refine ⟨Real.exp T, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact partial_upper hu h s
  exact ⟨⨆ s, P s, tendsto_atTop_ciSup hm hb⟩

theorem product_bounds (hu : ∀ i, 0 ≤ u i) (h : HasSum u T) :
    1 + T ≤ (∏' i, (1 + u i)) ∧ (∏' i, (1 + u i)) ≤ Real.exp T := by
  have hp : Tendsto (fun s : Finset ℕ => ∏ i ∈ s, (1 + u i)) atTop
      (𝓝 (∏' i, (1 + u i))) := (product_exists hu h).hasProd
  have hs : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, u i) atTop (𝓝 T) := h
  constructor
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.add hs) hp
      (Eventually.of_forall (partial_lower hu))
  · exact le_of_tendsto hp (Eventually.of_forall (partial_upper hu h))

theorem ellis_bounds (a eta : ℝ) (ha : 0 < a) (he : 0 < eta)
    (hu : ∀ i, 0 ≤ u i) (h : HasSum u (bsTrace a eta)) :
    1 < (∏' i, (1 + u i)) ∧ (∏' i, (1 + u i)) ≤ detUpper a eta := by
  obtain ⟨hl, hr⟩ := product_bounds hu h
  exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (bsTrace_positive a eta ha he)) hl, hr⟩

end Manuscript15.EllisFredholmProduct

#print axioms Manuscript15.EllisFredholmProduct.partial_lower
#print axioms Manuscript15.EllisFredholmProduct.partial_upper
#print axioms Manuscript15.EllisFredholmProduct.product_exists
#print axioms Manuscript15.EllisFredholmProduct.product_bounds
#print axioms Manuscript15.EllisFredholmProduct.ellis_bounds
