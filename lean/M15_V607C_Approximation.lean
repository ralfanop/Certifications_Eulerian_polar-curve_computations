import M15_V607C_FreeFrame
import M15_V590Q_OperatorRadial
import M15_V590Q_FreeLaurent

/-! Finite-order scalar inversion and a quantitative norm transfer for
arbitrary logarithmic scalar approximants. No existence of the
concrete scalar expansions is assumed by the unconditional estimates. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric Asymptotics
open scoped Topology
namespace M15.Threshold

theorem geom_inverse_remainder (z : ℂ) (hz : z ≠ 1) (N : ℕ) :
    (1-z)⁻¹-(∑ j ∈ Finset.range N,z^j) = z^N/(1-z) := by
  have h := geom_sum_mul z N
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  field_simp [hn]
  linear_combination h

theorem geom_inverse_norm (z : ℂ) (hz : ‖z‖ ≤ 1/2) (N : ℕ) :
    ‖(1-z)⁻¹-(∑ j ∈ Finset.range N,z^j)‖ ≤ 2*‖z‖^N := by
  have h : 1/2 ≤ ‖1-z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at hh
    linarith
  have hn : z ≠ 1 := by intro he; rw [he,norm_one] at hz; norm_num at hz
  rw [geom_inverse_remainder z hn,norm_div,norm_pow]
  exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) N) (sub_nonneg.mpr h)])

theorem normalized_scalar_quotient_error (a b A B : ℂ) {δ : ℝ}
    (hB : B ≠ 0) (hb : ‖b-B‖ ≤ ‖B‖/2) (ha : ‖a-A‖ ≤ δ) :
    ‖a/b-A/B‖ ≤ 2*δ/‖B‖+2*‖A‖*‖b-B‖/‖B‖^2 := by
  have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hbn : ‖B‖/2 ≤ ‖b‖ := by
    have h := norm_sub_norm_le B b
    rw [norm_sub_rev] at h
    linarith
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show a/b-A/B = (a-A)/b-A*(b-B)/(b*B) by field_simp [hB,hb0]; ring]
  calc
    _ ≤ ‖(a-A)/b‖+‖A*(b-B)/(b*B)‖ := norm_sub_le _ _
    _ = ‖a-A‖/‖b‖+(‖A‖*‖b-B‖)/(‖b‖*‖B‖) := by simp only [norm_div,norm_mul]
    _ ≤ δ/(‖B‖/2)+(‖A‖*‖b-B‖)/((‖B‖/2)*‖B‖) :=
      add_le_add (div_le_div_of_nonneg_right ha (norm_nonneg _)|>.trans
        (div_le_div_of_nonneg_left ((norm_nonneg _).trans ha) (by positivity) hbn))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hbn hBn.le))
    _ = _ := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem projective_approximation_error (A B D a b d : E) (u v U V : ℂ) (C t : ℝ)
    (ha : ‖A-a‖ ≤ C*t) (hb : ‖B-b‖ ≤ C*t) (hd : ‖D-d‖ ≤ C*t) :
    ‖A+u • B+v • D-(a+U • b+V • d)‖ ≤
      C*t*(1+‖U‖+‖V‖)+‖u-U‖*‖B‖+‖v-V‖*‖D‖ := by
  have he : A+u • B+v • D-(a+U • b+V • d) =
      (A+U • B+V • D-(a+U • b+V • d))+(u-U) • B+(v-V) • D := by
    simp only [sub_smul]; abel
  rw [he]
  calc
    _ ≤ ‖A+U • B+V • D-(a+U • b+V • d)‖+‖(u-U) • B‖+‖(v-V) • D‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_smul,norm_smul]
      exact add_le_add_right (add_le_add_right (projective_norm_remainder _ _ _ _ _ _ _ _ _ _ ha hb hd) _) _

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem core_approximation_transfer (R : ℝ) (hR : 0 < R) :
    ∃ a b d : ℕ → g.CoreOp c R,
      ∀ N : ℕ, ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
        ∀ᶠ e in 𝓝 (0:ℂ), ∀ ζ : ℂ, energy ζ = e → ∀ U V : ℂ,
        ‖g.projectiveOp c R ζ -
          (∑ j ∈ Finset.range N, e^j • (a j+U • b j+V • d j))‖ ≤
            C*‖e‖^N*(1+‖U‖+‖V‖)+M*(‖g.admittance c ζ-U‖+‖g.impedance c ζ-V‖) := by
  obtain ⟨a,ha,hra⟩ := analytic_series_remainder (g.crossOp_analytic c R 0 (mem_ball_self hR))
  obtain ⟨b,hb,hrb⟩ := analytic_series_remainder (g.evenOp_analytic c R 0 (mem_ball_self hR))
  obtain ⟨d,hd,hrd⟩ := analytic_series_remainder (g.oddOp_analytic c R 0 (mem_ball_self hR))
  let M := max ‖g.evenOp c R 0‖ ‖g.oddOp c R 0‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hE := (g.evenOp_analytic c R 0 (mem_ball_self hR)).continuousAt.tendsto.norm.eventually_lt_const
    (show ‖g.evenOp c R 0‖ < M by dsimp [M]; linarith [le_max_left ‖g.evenOp c R 0‖ ‖g.oddOp c R 0‖])
  have hO := (g.oddOp_analytic c R 0 (mem_ball_self hR)).continuousAt.tendsto.norm.eventually_lt_const
    (show ‖g.oddOp c R 0‖ < M by dsimp [M]; linarith [le_max_right ‖g.evenOp c R 0‖ ‖g.oddOp c R 0‖])
  refine ⟨a,b,d,fun N => ?_⟩
  obtain ⟨A,hA,ha'⟩ := hra N
  obtain ⟨D,hD,hd'⟩ := hrd N
  obtain ⟨B',hB,hb'⟩ := hrb N
  let C := max A (max B' D)
  refine ⟨C,M,hA.trans_le (le_max_left _ _),hM,?_⟩
  filter_upwards [ha',hb',hd',hE,hO] with e ha'' hb'' hd'' hE' hO' ζ hζ U V
  rw [power_series_partial_distrib a b d U V e N,projectiveOp,hζ]
  have h := projective_approximation_error _ _ _ _ _ _ (g.admittance c ζ) (g.impedance c ζ) U V C (‖e‖^N)
    (ha''.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (hb''.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))
    (hd''.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)))
  exact h.trans (by rw [mul_add]; linarith [
    mul_le_mul_of_nonneg_left hE'.le (norm_nonneg (g.admittance c ζ-U)),
    mul_le_mul_of_nonneg_left hO'.le (norm_nonneg (g.impedance c ζ-V))])

/-- A scalar approximation of any requested precision transfers to
the continued resolvent in operator norm, on every fixed sheet.
The scalar errors remain explicit and are not hidden in a constant. -/
theorem radial_core_approximation_transfer (R : ℝ) (hR : 0 < R) :
    ∃ a b d : ℕ → g.CoreOp c R,
      ∀ N : ℕ, ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
        ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j : ℤ, ∀ U V : ℂ,
        ‖g.projectiveOp c R (deck j (thresholdChart r)) -
          (∑ m ∈ Finset.range N, (-(r:ℂ)^2)^m • (a m+U • b m+V • d m))‖ ≤
          C*r^(2*N)*(1+‖U‖+‖V‖)+
            M*(‖g.admittance c (deck j (thresholdChart r))-U‖+
               ‖g.impedance c (deck j (thresholdChart r))-V‖) := by
  obtain ⟨a,b,d,h⟩ := g.core_approximation_transfer c R hR
  refine ⟨a,b,d,fun N => ?_⟩
  obtain ⟨C,M,hC,hM,hN⟩ := h N
  refine ⟨C,M,hC,hM,?_⟩
  filter_upwards [radial_energy_tendsto.eventually hN,self_mem_nhdsWithin] with r hr hpos j U V
  have he : energy (deck j (thresholdChart r))=energy (thresholdChart r) := by simp [energy,deck_exp]
  have hh := hr (deck j (thresholdChart r)) he U V
  simpa [thresholdChart_energy hpos,norm_pow,Complex.norm_real,Real.norm_of_nonneg hpos.le,pow_mul] using hh

end M15.Normalized.ComplexGeometry.LogGeometry
