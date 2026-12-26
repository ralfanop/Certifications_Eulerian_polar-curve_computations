import M15_V590R_AnalyticObstruction

noncomputable section
set_option maxHeartbeats 600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem uncoupled_impedance_no_holomorphic_extension :
    ¬ ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), F ((r:ℂ)*I) = g.impedance 0 (thresholdChart r) := by
  rintro ⟨F,hF,hmatch⟩
  letI := moment2_finite _ g.profile_secondMoment
  let base := g.generator.scatteringProfile
  let A := laplaceA base 0 0
  let B := laplaceB base 0 0
  let f := laplaceImpedance base 0 0
  let d := solutionDerivative base 0 0 0
  let a₀ := f 0
  let a₁ := -1/(A 0)^2
  let a₂ := -(thresholdI base 0 0)/(A 0)^2+d/(A 0)^3
  have hAr : 1 ≤ (A 0).re := positive_laplaceA_one_le _ le_rfl
  have ha : A 0 ≠ 0 := by
    intro h; rw [h,Complex.zero_re] at hAr; norm_num at hAr
  have hreal : A 0 = ((A 0).re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa [A] using positive_laplaceA_real base le_rfl
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (A 0)) := (laplaceA_cont _ _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (B 0)) := (laplaceB_cont _ _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a₀) := hB.div hA ha
  have h₁ : Tendsto (fun r : ℝ => (f r-a₀)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 a₁) := laplaceImpedance_linear _ _ _ ha
  obtain ⟨C,hC,hv⟩ := g.actual_tail_upper 0
  rw [uncoupled_potential_sigma] at hv
  have h₂ : Tendsto (fun r : ℝ => (f r-a₀-a₁*(r:ℂ))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 a₂) := by
    have h := quotient_quadratic_of_cross A B d (thresholdI base 0 0) hA ha
      (laplaceA_derivative _ _ _) (laplaceCross_quadratic _ _ _ C hC hv)
    apply h.congr
    intro r
    dsimp [f,a₀,a₁,laplaceImpedance]
    congr 1
    ring
  have hF' : AnalyticAt ℂ (fun z : ℂ => F (z*I)) 0 := by
    have hc : AnalyticAt ℂ (fun z : ℂ => z*I) 0 := analyticAt_id.mul analyticAt_const
    exact (by simpa using hF : AnalyticAt ℂ F ((0:ℂ)*I)).comp (f:=fun z : ℂ => z*I) (x:=0) hc
  have hm : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), F ((r:ℂ)*I)=f r := by
    filter_upwards [hmatch,self_mem_nhdsWithin] with r hr hpos
    rw [hr,g.uncoupled_chart_impedance hpos]
  obtain ⟨M,hM,hrem⟩ := analytic_radial_remainder _ f _ _ _ hF' hm h₀ h₁ h₂
  obtain ⟨s,hs,hclose⟩ := (eventually_nhdsWithin_iff.mp hrem).exists_mem
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  apply actual_uncoupled_impedance_no_cubic_bound g.generator g.profile_secondMoment C hC hv
  refine ⟨M,δ,hδ,fun r hr hrδ => ?_⟩
  have hsmall := hclose r (hsub (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using hrδ)) hr
  apply (div_le_iff₀ (pow_pos hr 3)).mpr
  have hh := (Complex.re_le_norm _).trans hsmall
  have ha₁ : a₁.re = -1/(A 0).re^2 := by
    dsimp [a₁]; rw [hreal,← Complex.ofReal_pow,Complex.div_ofReal_re]; simp
  have ha₂ : a₂.re = -(thresholdI base 0 0).re/(A 0).re^2+d.re/(A 0).re^3 := by
    dsimp [a₂]; rw [hreal]
    simp only [← Complex.ofReal_pow,Complex.add_re,Complex.div_ofReal_re,Complex.neg_re,Complex.ofReal_re]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← Complex.ofReal_pow,ha₁,ha₂] at hh
  dsimp [A,B,f,a₀,d,base] at hh
  convert hh using 1 <;> simp only [Complex.sub_re] <;> ring

end M15.Normalized.ComplexGeometry.LogGeometry
