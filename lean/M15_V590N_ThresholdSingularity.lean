import M15_V590N_ThresholdResonance

noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.Jost522.Fredholm M15.SpatialContinuation

theorem common_mode_bounded (base : Profile) (σ : ℝ) (c : ℂ)
    (h : thresholdW base σ c zeroWave = 0) :
    ∃ u : ℝ → ℂ, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      solvesReal (Parametric.physicalPotential base σ c) u ∧
      Tendsto u atBot (𝓝 a) ∧ Tendsto u atTop (𝓝 b) ∧
      ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨u,a,b,ha,hb,hs,hl,hr⟩ := common_mode_has_nonzero_limits base σ c h
  have hl' := hl.norm.eventually_lt tendsto_const_nhds (show ‖a‖ < ‖a‖+1 by linarith)
  have hr' := hr.norm.eventually_lt tendsto_const_nhds (show ‖b‖ < ‖b‖+1 by linarith)
  obtain ⟨L,hL⟩ := eventually_atBot.mp hl'
  obtain ⟨R,hR⟩ := eventually_atTop.mp hr'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.1.continuous.continuousOn : ContinuousOn u (Icc L R))
  refine ⟨u,a,b,ha,hb,hs,hl,hr,max (max (‖a‖+1) (‖b‖+1)) B,fun x => ?_⟩
  by_cases hxl : x ≤ L
  · exact (hL x hxl).le.trans ((le_max_left _ _).trans (le_max_left _ _))
  by_cases hxr : R ≤ x
  · exact (hR x hxr).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hB x ⟨(lt_of_not_ge hxl).le,(lt_of_not_ge hxr).le⟩).trans (le_max_right _ _)

theorem threshold_resonant_numerator_nonzero (base : Profile) (σ : ℝ) (c : ℂ)
    (h : thresholdW base σ c zeroWave = 0) :
    ∃ x : ℝ, thresholdNumerator base σ c x x zeroWave ≠ 0 := by
  obtain ⟨u,hu,⟨a,ha⟩,⟨b,hb⟩⟩ := (threshold_resonance_iff base σ c).mp h
  obtain ⟨x,hx⟩ : ∃ x : ℝ, u x ≠ 0 := by
    by_contra! hh
    exact hu (funext hh)
  have hl : leftZero base σ c x ≠ 0 := by
    intro hz
    apply hx
    rw [ha]; simp [hz]
  have hr : rightZero base σ c x ≠ 0 := by
    intro hz
    apply hx
    rw [hb]; simp [hz]
  refine ⟨x,?_⟩
  unfold thresholdNumerator
  rw [min_self,max_self,rightData_zero _ _ _ _ (le_refl (-x)),rightData_zero _ _ _ _ (le_refl x)]
  exact neg_ne_zero.mpr (mul_ne_zero hl hr)

theorem threshold_resonant_growth (base : Profile) (σ : ℝ) (c : ℂ)
    (h : thresholdW base σ c zeroWave = 0) :
    ∃ x : ℝ, ∀ B : ℝ, ∀ᶠ q in 𝓝 zeroWave,
      thresholdW base σ c q ≠ 0 → B < ‖thresholdGreen base σ c x x q‖ := by
  obtain ⟨x,hx⟩ := threshold_resonant_numerator_nonzero base σ c h
  let a := ‖thresholdNumerator base σ c x x zeroWave‖/2
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hx) (by norm_num)
  refine ⟨x,fun B => ?_⟩
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1 := tendsto_const_nhds.eventually_lt
    (thresholdNumerator_cont base σ c x x).continuousAt.tendsto.norm
    (show a < ‖thresholdNumerator base σ c x x zeroWave‖ by dsimp [a]; linarith [norm_pos_iff.mpr hx])
  have h2 := (thresholdW_cont base σ c).continuousAt.tendsto.norm.eventually_lt
    tendsto_const_nhds (show ‖thresholdW base σ c zeroWave‖ < a/C by rw [h,norm_zero]; exact div_pos ha hC)
  filter_upwards [h1,h2] with q hn hd hW
  unfold thresholdGreen
  rw [norm_div]
  apply (le_max_left B 1).trans_lt
  apply (lt_div_iff₀ (norm_pos_iff.mpr hW)).mpr
  exact (by have hh := (lt_div_iff₀ hC).mp hd; nlinarith : C*‖thresholdW base σ c q‖ < a).trans hn

end M15.Threshold
