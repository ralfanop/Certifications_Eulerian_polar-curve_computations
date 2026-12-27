import M15_V607H_FiniteSheetDenominators

/-! A common, resonance-safe radius on an arbitrary finite collection
of sheets, including the exceptional coupling. Quantitative stability
of both reciprocals under approximations of the true denominators. -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem finite_sheet_A_lower (S : Finset ℤ) : ∃ δ : ℝ, 0<δ ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, δ*r ≤ ‖g.Aat c j r‖ := by
  by_cases h : g.zeroA c=0
  · have hb := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_left (fun h' => h' h)
    exact ⟨‖1/g.zeroB c‖/2,div_pos (norm_pos_iff.mpr (div_ne_zero one_ne_zero hb)) (by norm_num),
      g.finite_sheet_A_resonant c S h hb⟩
  · refine ⟨‖g.zeroA c‖/2,div_pos (norm_pos_iff.mpr h) (by norm_num),?_⟩
    have hr : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r≤1 :=
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
    filter_upwards [g.finite_sheet_A_regular c S h,hr] with r hA hR
    exact fun j hj => (mul_le_of_le_one_right (by positivity) hR).trans (hA j hj)

theorem finite_sheet_B_lower (S : Finset ℤ) : ∃ δ : ℝ, 0<δ ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, δ*r ≤ ‖g.Bat c j r‖ := by
  by_cases h : g.zeroB c=0
  · have ha := (laplace_center_nonzero_state g.generator.scatteringProfile 1 c).resolve_right (fun h' => h' h)
    exact ⟨‖-1/g.zeroA c‖/2,div_pos (norm_pos_iff.mpr (div_ne_zero (by norm_num) ha)) (by norm_num),
      g.finite_sheet_B_resonant c S ha h⟩
  · refine ⟨‖g.zeroB c‖/2,div_pos (norm_pos_iff.mpr h) (by norm_num),?_⟩
    have hr : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r≤1 :=
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
    filter_upwards [g.finite_sheet_B_regular c S h,hr] with r hA hR
    exact fun j hj => (mul_le_of_le_one_right (by positivity) hR).trans (hA j hj)

theorem finite_sheet_both_lower (S : Finset ℤ) : ∃ δ : ℝ, 0<δ ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, δ*r ≤ ‖g.Aat c j r‖ ∧ δ*r ≤ ‖g.Bat c j r‖ := by
  obtain ⟨A,hA,ha⟩ := g.finite_sheet_A_lower c S
  obtain ⟨D,hD,hb⟩ := g.finite_sheet_B_lower c S
  refine ⟨min A D,lt_min hA hD,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin] with r hr hs hr0
  have hp : 0<r := hr0
  exact fun j hj => ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans (hr j hj),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans (hs j hj)⟩

/-- The exact denominator product has a linear lower bound, even in
the resonant case. Both channels cannot be simultaneously resonant. -/
theorem finite_sheet_product_lower (S : Finset ℤ) : ∃ δ : ℝ, 0<δ ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, δ*r ≤ ‖g.Aat c j r*g.Bat c j r‖ := by
  have h := laplace_center_nonzero_state g.generator.scatteringProfile 1 c
  rcases h with ha | hb
  · obtain ⟨D,hD,hb⟩ := g.finite_sheet_B_lower c S
    refine ⟨(‖g.zeroA c‖/2)*D,mul_pos (div_pos (norm_pos_iff.mpr ha) (by norm_num)) hD,?_⟩
    filter_upwards [g.finite_sheet_A_regular c S ha,hb,self_mem_nhdsWithin] with r hr hs hr0
    intro j hj
    have hp : 0<r := hr0
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hr j hj) (hs j hj) (mul_nonneg hD.le hp.le) (norm_nonneg _)
  · obtain ⟨A,hA,ha⟩ := g.finite_sheet_A_lower c S
    refine ⟨A*(‖g.zeroB c‖/2),mul_pos hA (div_pos (norm_pos_iff.mpr hb) (by norm_num)),?_⟩
    filter_upwards [g.finite_sheet_B_regular c S hb,ha,self_mem_nhdsWithin] with r hr hs hr0
    intro j hj
    have hp : 0<r := hr0
    rw [norm_mul,show A*(‖g.zeroB c‖/2)*r=A*r*(‖g.zeroB c‖/2) by ring]
    exact mul_le_mul (hs j hj) (hr j hj) (by positivity) (norm_nonneg _)

theorem finite_sheet_approximate_denominators (S : Finset ℤ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ S, ∀ a b : ℂ,
      ‖a-g.Aat c j r‖ ≤ δ*r/2 → ‖b-g.Bat c j r‖ ≤ δ*r/2 →
      δ*r/2 ≤ ‖a‖ ∧ δ*r/2 ≤ ‖b‖ ∧ a≠0 ∧ b≠0 := by
  obtain ⟨δ,hδ,h⟩ := g.finite_sheet_both_lower c S
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with r hr hr0
  intro j hj a b ha hb
  have hp : 0<r := hr0
  have h1 := lower_bound_perturbation (mul_pos hδ hp) (hr j hj).1 ha
  have h2 := lower_bound_perturbation (mul_pos hδ hp) (hr j hj).2 hb
  exact ⟨h1.1,h2.1,h1.2,h2.2⟩

end M15.Normalized.ComplexGeometry.LogGeometry
