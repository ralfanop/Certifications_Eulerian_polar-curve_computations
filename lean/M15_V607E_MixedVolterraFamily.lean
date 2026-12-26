import M15_V607E_VolterraResidual
import M15_V607E_MixedRemainder

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Topology
namespace M15.VolterraRemainder

/-- A small weighted operator mass implies an explicit truncation bound
for the genuine solution of the integral equation, provided that solution
is bounded (the size of its initial bound does not enter the estimate). -/
theorem small_mass_picard_error (μ : Measure ℝ) [SFinite μ]
    (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hf : StronglyMeasurable f)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hne : s.Nonempty)
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hsmall : A ≤ 1/2)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hfb : ∀ t ∈ s, ‖f t‖ ≤ B)
    (he : ∀ t ∈ s, f t = 1 + applyKernel μ K w f t) (N : ℕ) :
    ∀ t ∈ s, ‖f t-picard μ K w N t‖ ≤ 2*A^(N+1) := by
  have hdef (t : ℝ) : ‖(1:ℂ)-(1+applyKernel μ K w (fun _ => 1) t)‖ ≤ A := by
    have hh := applyKernel_bound μ K w (fun _ => 1) hK hk hwi
      stronglyMeasurable_const (E:=1) (by norm_num) (by simp) t
    rw [one_mul] at hh
    rw [show (1:ℂ)-(1+applyKernel μ K w (fun _ => 1) t)=
      -applyKernel μ K w (fun _ => 1) t by ring,norm_neg]
    exact hh.trans hm
  have h₁ := solution_residual_bound μ K w f (fun _ => 1) s hK hk hwi hf
    stronglyMeasurable_const hs hne hB (D:=1) (by norm_num) hA
    (show A < 1 by linarith) hm hfb (by simp) he (fun t _ => hdef t)
  have h₂ (t : ℝ) (ht : t ∈ s) : ‖f t-1‖ ≤ 2*A := by
    apply (h₁ t ht).trans
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall hA]
  have h₃ (t : ℝ) (ht : t ∈ s) : ‖f t‖ ≤ 2 := by
    calc
      _ = ‖(f t-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖f t-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [h₂ t ht]
  have h := picard_error μ K w f s hK hk hw hwi hf hs he
    (B:=2) (E:=2*A) (A:=A) (by norm_num) (by positivity) hA h₃ h₂ hm N
  intro t ht
  calc
    _ ≤ (2*A)*A^N := h t ht
    _ = _ := by rw [pow_succ]; ring

/-- The actual solutions may vary with ell, as may the moving contour
measure and evaluation point. A single N suffices uniformly for every
prescribed finite hierarchy of logarithmic normalizers at radial order m. -/
theorem mixed_volterra_family (μ : ℝ → Measure ℝ) [∀ ell, SFinite (μ ell)]
    (K : ℝ → ℝ → ℝ → ℂ) (w f : ℝ → ℝ → ℂ) (s : ℝ → Set ℝ) (t : ℝ → ℝ)
    (ps : List ℕ) {C m : ℝ} (hC : 0 ≤ C) (N : ℕ) (hN : m < 2*((N:ℝ)+1))
    (h : ∀ᶠ ell : ℝ in atTop,
      StronglyMeasurable (fun z : ℝ × ℝ => K ell z.1 z.2) ∧
      (∀ x u, ‖K ell x u‖ ≤ 1) ∧ StronglyMeasurable (w ell) ∧
      Integrable (w ell) (μ ell) ∧ StronglyMeasurable (f ell) ∧
      (∀ᵐ u ∂μ ell, u ∈ s ell) ∧ t ell ∈ s ell ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ s ell, ‖f ell u‖ ≤ B) ∧
      (∀ u ∈ s ell, f ell u=1+applyKernel (μ ell) (K ell) (w ell) (f ell) u) ∧
      (∫ u, ‖w ell u‖ ∂μ ell) ≤ C*Real.exp (-2*ell)) :
    Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*
      ‖f ell (t ell)-picard (μ ell) (K ell) (w ell) N (t ell)‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun ell : ℝ => C*Real.exp (-2*ell)) atTop (𝓝 0) := by
    have he := radial_gap_dominates_logs [] (delta:=2) (by norm_num)
    simpa [logarithmicWeight] using he.const_mul C
  apply mixed_picard_envelope ps _ hC N hN
  filter_upwards [h,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with ell h hs
  obtain ⟨hK,hk,hw,hwi,hf,hμ,ht,⟨B,hB,hfb⟩,he,hm⟩ := h
  rw [abs_of_nonneg (norm_nonneg _)]
  exact small_mass_picard_error (μ ell) (K ell) (w ell) (f ell) (s ell)
    hK hk hw hwi hf hμ ⟨t ell,ht⟩ hB (by positivity) hs.le hm hfb he N (t ell) ht

end M15.VolterraRemainder
