import M15_V590R_ConcreteLaurent

noncomputable section
set_option maxHeartbeats 550000
open Set Filter Topology Complex
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem period_impedance_eq {j : ℤ} (h : g.deckPeriod c j) {ζ : ℂ}
    (hA : g.centerA c ζ ≠ 0) (hAd : g.centerA c (deck j ζ) ≠ 0) :
    g.impedance c ζ=g.impedance c (deck j ζ) := by
  have he := h ζ
  unfold deckCross at he
  unfold impedance
  apply (div_eq_div_iff hA hAd).mpr
  linear_combination -he

/-- A common power-log coefficient on two sheets can be read off from
the normalized difference. Unlike a radial obstruction alone, this
certifies a nontrivial deck action once the hypotheses are proved. -/
theorem cubic_log_sheet_difference (j : ℤ) (P : ℝ → ℂ) (L : ℂ)
    (h₀ : Tendsto (fun r : ℝ => (g.impedance c (thresholdChart r)-P r-L*(r:ℂ)^3*thresholdChart r)/(r:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (hj : Tendsto (fun r : ℝ => (g.impedance c (deck j (thresholdChart r))-P r-L*(r:ℂ)^3*deck j (thresholdChart r))/(r:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun r : ℝ => (g.impedance c (deck j (thresholdChart r))-g.impedance c (thresholdChart r))/(r:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 (L*(j:ℂ)*(2*Real.pi*I))) := by
  have h := (hj.sub h₀).add (tendsto_const_nhds : Tendsto (fun _ : ℝ => L*(j:ℂ)*(2*Real.pi*I)) (𝓝[>] 0) (𝓝 (L*(j:ℂ)*(2*Real.pi*I))))
  simp only [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  unfold deck
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
  ring

theorem cubic_log_nonperiod (j : ℤ) (hj : j ≠ 0) (L : ℂ) (hL : L ≠ 0)
    (ha : ∀ᶠ r in 𝓝[>] (0:ℝ), g.centerA c (thresholdChart r) ≠ 0)
    (hd : ∀ᶠ r in 𝓝[>] (0:ℝ), g.centerA c (deck j (thresholdChart r)) ≠ 0)
    (hlim : Tendsto (fun r : ℝ => (g.impedance c (deck j (thresholdChart r))-g.impedance c (thresholdChart r))/(r:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 (L*(j:ℂ)*(2*Real.pi*I)))) :
    ¬ g.deckPeriod c j := by
  intro hp
  have hzero : Tendsto (fun r : ℝ => (g.impedance c (deck j (thresholdChart r))-g.impedance c (thresholdChart r))/(r:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ha,hd] with r ha hd
    rw [g.period_impedance_eq c hp ha hd,sub_self,zero_div]
  have h := tendsto_nhds_unique hlim hzero
  exact (mul_ne_zero (mul_ne_zero hL (by exact_mod_cast hj)) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)) h

/-- Conditional evaluation of the subgroup, not an assertion that
the actual potential has this common logarithmic expansion. -/
theorem period_subgroup_of_cubic_log (P : ℝ → ℂ) (L : ℂ) (hL : L ≠ 0)
    (ha : ∀ j : ℤ, ∀ᶠ r in 𝓝[>] (0:ℝ), g.centerA c (deck j (thresholdChart r)) ≠ 0)
    (h : ∀ j : ℤ, Tendsto (fun r : ℝ =>
      (g.impedance c (deck j (thresholdChart r))-P r-L*(r:ℂ)^3*deck j (thresholdChart r))/(r:ℂ)^3)
      (𝓝[>] (0:ℝ)) (𝓝 0)) :
    g.deckPeriodSubgroup c=⊥ := by
  ext j
  change g.deckPeriod c j ↔ j ∈ (⊥ : AddSubgroup ℤ)
  rw [AddSubgroup.mem_bot]
  constructor
  · intro hp
    by_contra hj
    have h₀ := h 0
    simp only [deck_zero] at h₀
    have ha₀ := ha 0
    simp only [deck_zero] at ha₀
    exact g.cubic_log_nonperiod c j hj L hL ha₀ (ha j)
      (g.cubic_log_sheet_difference c j P L h₀ (h j)) hp
  · rintro rfl
    exact g.deckPeriod_zero c

end M15.Normalized.ComplexGeometry.LogGeometry
