import M15_V590R_UncoupledChart
import M15_V590R_ConcreteScalar

noncomputable section
set_option maxHeartbeats 700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold

theorem radialPolynomial_coefficients (f : ℝ → ℂ) (p₀ p₁ p₂ a₀ a₁ a₂ : ℂ) (C : ℝ)
    (_hC : 0 ≤ C)
    (h : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ‖f r-(p₀+p₁*(r:ℂ)+p₂*(r:ℂ)^2)‖ ≤ C*r^3)
    (h₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a₀))
    (h₁ : Tendsto (fun r : ℝ => (f r-a₀)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 a₁))
    (h₂ : Tendsto (fun r : ℝ => (f r-a₀-a₁*(r:ℂ))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 a₂)) :
    p₀=a₀ ∧ p₁=a₁ ∧ p₂=a₂ := by
  let E (r : ℝ) := f r-(p₀+p₁*(r:ℂ)+p₂*(r:ℂ)^2)
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrc : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hE0 : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' h ?_
    simpa using (hr.pow 3).const_mul C
  have hE1 : Tendsto (fun r : ℝ => E r/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => C*r^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using (hr.pow 2).const_mul C
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [h,self_mem_nhdsWithin] with r h' hr'
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr'.le]
    apply (div_le_iff₀ hr').mpr
    simpa [E,pow_succ,mul_assoc] using h'
  have hE2 : Tendsto (fun r : ℝ => E r/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hr.const_mul C
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [h,self_mem_nhdsWithin] with r h' hr'
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr'.le]
    apply (div_le_iff₀ (pow_pos hr' 2)).mpr
    simpa [E,mul_assoc,mul_comm,pow_succ] using h'
  have hP0 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 p₀) := by
    have ht := hE0.add (((tendsto_const_nhds : Tendsto (fun _ : ℝ => p₀) (𝓝[>] 0) (𝓝 p₀)).add (hrc.const_mul p₁)).add ((hrc.pow 2).const_mul p₂))
    simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at ht
    apply ht.congr
    intro r
    dsimp [E]
    ring
  have hp0 := tendsto_nhds_unique hP0 h₀
  have hP1 : Tendsto (fun r : ℝ => (f r-a₀)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 p₁) := by
    have ht := hE1.add ((tendsto_const_nhds : Tendsto (fun _ : ℝ => p₁) (𝓝[>] 0) (𝓝 p₁)).add (hrc.const_mul p₂))
    simp only [mul_zero,add_zero,zero_add] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp [E]
    rw [hp0]
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
    ring
  have hp1 := tendsto_nhds_unique hP1 h₁
  have hP2 : Tendsto (fun r : ℝ => (f r-a₀-a₁*(r:ℂ))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 p₂) := by
    have ht := hE2.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => p₂) (𝓝[>] 0) (𝓝 p₂))
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp [E]
    rw [hp0,hp1]
    field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
    ring
  exact ⟨hp0,hp1,tendsto_nhds_unique hP2 h₂⟩

theorem analytic_radial_remainder (F : ℂ → ℂ) (f : ℝ → ℂ) (a₀ a₁ a₂ : ℂ)
    (hF : AnalyticAt ℂ F 0)
    (hmatch : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), F (r:ℂ)=f r)
    (h₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a₀))
    (h₁ : Tendsto (fun r : ℝ => (f r-a₀)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 a₁))
    (h₂ : Tendsto (fun r : ℝ => (f r-a₀-a₁*(r:ℂ))/(r:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 a₂)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      ‖f r-a₀-a₁*(r:ℂ)-a₂*(r:ℂ)^2‖ ≤ C*r^3 := by
  obtain ⟨p,_,hp⟩ := analytic_series_remainder hF
  obtain ⟨C,hC,hp⟩ := hp 3
  have hr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ‖f r-(p 0+p 1*(r:ℂ)+p 2*(r:ℂ)^2)‖ ≤ C*r^3 := by
    filter_upwards [hr.eventually hp,hmatch,self_mem_nhdsWithin] with r hpr hm hr'
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero] at hpr
    simpa [hm,zero_add,pow_zero,pow_one,smul_eq_mul,mul_comm,Complex.norm_real,Real.norm_of_nonneg hr'.le] using hpr
  obtain ⟨h0,h1,h2⟩ := radialPolynomial_coefficients f (p 0) (p 1) (p 2) a₀ a₁ a₂ C hC.le hh h₀ h₁ h₂
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with r hr
  rw [h0,h1,h2] at hr
  convert hr using 1
  ring

end M15.Threshold
