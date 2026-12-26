import M15_V607E_QuadraticVolterra
import M15_V607E_MixedRemainder

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open MeasureTheory Set Filter Topology
namespace M15.VolterraRemainder

/-- All radial orders of the genuinely nonlinear Picard iteration,
with arbitrary finite inverse-log and iterated-log normalizers. The
mass hypothesis is quantitative, not a formal asymptotic assumption. -/
theorem mixed_quadratic_family (μ : ℝ → Measure ℝ) [∀ ell, SFinite (μ ell)]
    (K : ℝ → ℝ → ℝ → ℂ) (w b f : ℝ → ℝ → ℂ) (s : ℝ → Set ℝ) (t : ℝ → ℝ)
    (ps : List ℕ) {C R m : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (N : ℕ)
    (hN : m < 2*((N:ℝ)+1))
    (h : ∀ᶠ ell : ℝ in atTop,
      StronglyMeasurable (fun z : ℝ × ℝ => K ell z.1 z.2) ∧
      (∀ x u, ‖K ell x u‖ ≤ 1) ∧ StronglyMeasurable (w ell) ∧
      Integrable (w ell) (μ ell) ∧ StronglyMeasurable (b ell) ∧
      StronglyMeasurable (f ell) ∧ (∀ᵐ u ∂μ ell, u ∈ s ell) ∧ t ell ∈ s ell ∧
      (∀ u ∈ s ell, ‖b ell u‖ ≤ R/2) ∧ (∀ u ∈ s ell, ‖f ell u‖ ≤ R) ∧
      (∀ u ∈ s ell, f ell u=b ell u+
        applyKernel (μ ell) (K ell) (w ell) (fun v => f ell v^2) u) ∧
      (∫ u, ‖w ell u‖ ∂μ ell) ≤ C*Real.exp (-2*ell)) :
    Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*
      ‖f ell (t ell)-quadraticPicard (μ ell) (K ell) (w ell) (b ell) N (t ell)‖)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun ell : ℝ => (C*Real.exp (-2*ell))*R) atTop (𝓝 0) := by
    have he := radial_gap_dominates_logs [] (delta:=2) (by norm_num)
    simpa [logarithmicWeight] using (he.const_mul C).mul_const R
  apply mixed_error_of_radial_bound ps _ (C:=C*R^2*(2*R*C)^N) (by positivity) hN
  filter_upwards [h,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with ell h hs
  obtain ⟨hK,hk,hw,hwi,hb,hf,hμ,ht,hbase,hfb,he,hm⟩ := h
  rw [abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ (C*Real.exp (-2*ell))*R^2*(2*R*(C*Real.exp (-2*ell)))^N :=
      quadraticPicard_error (μ ell) (K ell) (w ell) (b ell) (f ell) (s ell)
        hK hk hw hwi hb hf hμ hR (by positivity) hs.le hm hbase hfb he N (t ell) ht
    _ = (C*R^2*(2*R*C)^N)*Real.exp (-(2*((N:ℝ)+1))*ell) := by
      have heq : 2*R*(C*Real.exp (-2*ell))=(2*R*C)*Real.exp (-2*ell) := by ring
      rw [heq,mul_pow,← Real.exp_nat_mul]
      rw [show -(2*((N:ℝ)+1))*ell = (-2*ell)+(N:ℝ)*(-2*ell) by ring,Real.exp_add]
      ring

end M15.VolterraRemainder
