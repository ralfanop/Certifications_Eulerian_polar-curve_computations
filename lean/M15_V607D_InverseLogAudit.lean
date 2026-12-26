import M15_V607D_ProperExpansion
import M15_V607D_LogCoordinate

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Complex M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry

variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

/-- The concrete radial tail has arbitrarily accurate approximants in
the exact inverse logarithmic coordinate, measured in conventional log
units. This concerns the potential rather than the solution of the
Jost integral equation. -/
theorem radial_potential_inverse_log_orders (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ N : ℕ, Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^N *
        (((1/r:ℝ):ℂ)^4 * P k n c (g.generator.U (1/r):ℂ) -
          ∑ j ∈ Finset.range (N+1), ((g.generator.U (1/r):ℂ)⁻¹)^j*a j))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨a,ha,hb⟩ := proper4_P_all_inverse_orders g.hk g.hn (B:=0) le_rfl c
  have hU := g.generator.distanceIso.symm.tendsto_atTop.comp tendsto_inv_nhdsGT_zero
  have hp : Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) :=
    (tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall (fun _ => by simp))))
  refine ⟨a,ha,fun N => ?_⟩
  have h₁ := (hb N).comp (hp.comp hU)
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((log_distance_over_generator g.hk g.hn).comp hU)
  have h := (hh.pow N).mul h₁
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ))] with r hr
  have hr0 : (g.generator.U r⁻¹:ℂ) ≠ 0 := by exact_mod_cast (show 0 < g.generator.U r⁻¹ from hr).ne'
  change ((Real.log (g.generator.distance (g.generator.U r⁻¹))/
    g.generator.U r⁻¹:ℝ):ℂ)^N * ((shifted 0 (g.generator.U r⁻¹))^N *
      (continuedDistance k g.hk.le n (g.generator.U r⁻¹) 0 ^4 *
      P k n c (shifted 0 (g.generator.U r⁻¹)) -
        ∑ j ∈ Finset.range (N+1), (shifted 0 (g.generator.U r⁻¹))⁻¹^j*a j)) = _
  simp only [continuedDistance,shifted,Complex.ofReal_zero,zero_mul,add_zero,
    intervalIntegral.integral_same,mul_zero,Complex.ofReal_div]
  rw [g.generator.distance_U,← mul_assoc,← mul_pow,div_mul_cancel₀ _ hr0]
  have hd : (scaledGenerator k g.hk.le n).distance (g.generator.U r⁻¹)=r⁻¹ := g.generator.distance_U _
  rw [hd]
  simp [one_div]

end M15.Normalized.ComplexGeometry.LogGeometry
