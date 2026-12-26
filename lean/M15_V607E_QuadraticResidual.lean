import M15_V607E_QuadraticVolterra

noncomputable section
set_option maxHeartbeats 350000
set_option linter.unnecessarySeqFocus false
open MeasureTheory Set Filter Topology
namespace M15.VolterraRemainder
variable (μ : Measure ℝ) [SFinite μ]

/-- A residual estimate for the true nonlinear map, including both
kernel and weight defects. Unlike the linear estimate the stability
denominator is 1-2*R*A, and the source-error coefficient is R². -/
theorem quadratic_residual_bound (K L : ℝ → ℝ → ℂ)
    (w v b f p : ℝ → ℂ) (g : ℝ → ℝ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hL : StronglyMeasurable (fun z : ℝ × ℝ => L z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hl : ∀ t u, ‖L t u‖ ≤ 1)
    (hw : Integrable w μ) (hv : Integrable v μ)
    (hf : StronglyMeasurable f) (hp : StronglyMeasurable p)
    (hg : Integrable g μ) (hg0 : ∀ᵐ u ∂μ, 0 ≤ g u)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hne : s.Nonempty)
    {R epsilon eta A : ℝ} (hR : 0 ≤ R) (_heps : 0 ≤ epsilon)
    (_heta : 0 ≤ eta) (hsmall : 2*R*A < 1)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (hgError : (∫ u, g u ∂μ) ≤ eta)
    (hfb : ∀ t ∈ s, ‖f t‖ ≤ R) (hpb : ∀ t ∈ s, ‖p t‖ ≤ R)
    (he : ∀ t ∈ s, f t=b t+applyKernel μ K w (fun u => f u^2) t)
    (hr : ∀ t ∈ s, ‖p t-(b t+applyKernel μ L v (fun u => p u^2) t)‖ ≤ epsilon)
    (hdef : ∀ t ∈ s, ∀ᵐ u ∂μ, ‖K t u*w u-L t u*v u‖ ≤ g u) :
    ∀ t ∈ s, ‖f t-p t‖ ≤ (epsilon+R^2*eta)/(1-2*R*A) := by
  let S : Set ℝ := {a | ∃ t ∈ s, a = ‖f t-p t‖}
  obtain ⟨t₀,ht₀⟩ := hne
  have hS : S.Nonempty := ⟨_,t₀,ht₀,rfl⟩
  have hb : BddAbove S := ⟨R+R,by
    rintro a ⟨t,ht,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hfb t ht) (hpb t ht))⟩
  let M := sSup S
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_csSup hb ⟨t₀,ht₀,rfl⟩)
  have hsup : ∀ t ∈ s, ‖f t-p t‖ ≤ M := fun t ht => le_csSup hb ⟨t,ht,rfl⟩
  have hfp : ∀ᵐ u ∂μ, ‖f u^2‖ ≤ R^2 := by
    filter_upwards [hs] with u hu
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hfb u hu) _
  have hpp : ∀ᵐ u ∂μ, ‖p u^2‖ ≤ R^2 := by
    filter_upwards [hs] with u hu
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpb u hu) _
  have hdiff : ∀ᵐ u ∂μ, ‖f u^2-p u^2‖ ≤ 2*R*M := by
    filter_upwards [hs] with u hu
    exact (quadratic_diff_bound (hfb u hu) (hpb u hu)).trans
      (mul_le_mul_of_nonneg_left (hsup u hu) (by positivity))
  have heach (t : ℝ) (ht : t ∈ s) : ‖f t-p t‖ ≤ 2*R*A*M+(epsilon+R^2*eta) := by
    have h1 := applyKernel_bound μ K w (fun u => f u^2-p u^2) hK hk hw
      ((hf.pow 2).sub (hp.pow 2)) (E:=2*R*M) (by positivity) hdiff t
    have hsub := applyKernel_sub μ K w (fun u => f u^2) (fun u => p u^2)
      hK hk hw (hf.pow 2) (hp.pow 2) (F:=R^2) (G:=R^2) (by positivity) (by positivity) hfp hpp t
    have h2 := applyKernel_weighted_defect_bound μ K L w v (fun u => p u^2) g hK hL hk hl
      hw hv (hp.pow 2) hg hg0 (D:=R^2) (by positivity) hpp t (hdef t ht)
    let a := applyKernel μ K w (fun u => f u^2) t
    let b' := applyKernel μ K w (fun u => p u^2) t
    let c := applyKernel μ L v (fun u => p u^2) t
    have h₁ : ‖a-b'‖ ≤ 2*R*A*M := by
      change ‖applyKernel μ K w (fun u => f u^2) t-applyKernel μ K w (fun u => p u^2) t‖ ≤ _
      rw [hsub]
      exact (h1.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq (by ring)
    have h₂ : ‖b'-c‖ ≤ R^2*eta := h2.trans (mul_le_mul_of_nonneg_left hgError (sq_nonneg R))
    have hh : ‖a-c‖ ≤ 2*R*A*M+R^2*eta := by
      calc
        _ = ‖(a-b')+(b'-c)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    calc
      _ = ‖(a-c)-(p t-(b t+c))‖ := by rw [he t ht]; unfold a c; congr 1; ring
      _ ≤ ‖a-c‖+‖p t-(b t+c)‖ := norm_sub_le _ _
      _ ≤ (2*R*A*M+R^2*eta)+epsilon := add_le_add hh (hr t ht)
      _ = _ := by ring
  have hmain : M ≤ 2*R*A*M+(epsilon+R^2*eta) :=
    csSup_le hS (by rintro a ⟨t,ht,rfl⟩; exact heach t ht)
  have hfin : M ≤ (epsilon+R^2*eta)/(1-2*R*A) :=
    (le_div_iff₀ (sub_pos.mpr hsmall)).mpr (by linarith)
  exact fun t ht => (hsup t ht).trans hfin

end M15.VolterraRemainder
