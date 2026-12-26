import M15_V590R_QuotientQuadratic

noncomputable section
set_option maxHeartbeats 500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology
namespace M15.Threshold

theorem reciprocal_constant_of_quadratic (f : ℝ → ℂ) (a b : ℂ) (ha : a ≠ 0)
    (h₁ : Tendsto (fun r : ℝ => f r/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 a))
    (h₂ : Tendsto (fun r : ℝ => (f r-a*(r:ℂ))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun r : ℝ => (f r)⁻¹-(a*(r:ℂ))⁻¹) (𝓝[>] (0:ℝ)) (𝓝 (-b/a^2)) := by
  have hden := h₁.const_mul a
  have h := h₂.neg.div hden (mul_ne_zero ha ha)
  rw [← pow_two] at h
  apply h.congr'
  filter_upwards [h₁.eventually_ne ha,self_mem_nhdsWithin] with r hr hn
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : f r ≠ 0 := fun h => hr (by simp [h])
  field_simp [ha,hr0,hf] <;> ring

theorem reciprocal_mutual (A B : ℂ) : (A/B)⁻¹=B/A := by rw [div_eq_mul_inv,mul_inv_rev,inv_inv,div_eq_mul_inv]

end M15.Threshold
