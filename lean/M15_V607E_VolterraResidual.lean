import M15_V607E_VolterraIteration

/-! Stability under an integrable residual. This permits errors from
radial, inverse-logarithmic and iterated-logarithmic approximations to
be combined before solving the Volterra problem, rather than after. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Topology
namespace M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]

/-- The residual controls the solution error at every tail point. The
denominator is uniform as long as the true operator mass is < 1. -/
theorem solution_residual_bound (K : ℝ → ℝ → ℂ) (w f p : ℝ → ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : Integrable w μ)
    (hf : StronglyMeasurable f) (hp : StronglyMeasurable p)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hne : s.Nonempty)
    {B D epsilon A : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (_heps : 0 ≤ epsilon)
    (hA : A < 1) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hfb : ∀ t ∈ s, ‖f t‖ ≤ B) (hpb : ∀ t ∈ s, ‖p t‖ ≤ D)
    (he : ∀ t ∈ s, f t = 1 + applyKernel μ K w f t)
    (hr : ∀ t ∈ s, ‖p t - (1 + applyKernel μ K w p t)‖ ≤ epsilon) :
    ∀ t ∈ s, ‖f t-p t‖ ≤ epsilon/(1-A) := by
  let S : Set ℝ := {b | ∃ t ∈ s, b = ‖f t-p t‖}
  have hS : S.Nonempty := by
    obtain ⟨t,ht⟩ := hne
    exact ⟨_,t,ht,rfl⟩
  have hb : BddAbove S := ⟨B+D, by
    rintro b ⟨t,ht,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hfb t ht) (hpb t ht))⟩
  let M := sSup S
  have hM : 0 ≤ M := by
    obtain ⟨t,ht⟩ := hne
    exact (norm_nonneg _).trans (le_csSup hb ⟨t,ht,rfl⟩)
  have hbound : ∀ t ∈ s, ‖f t-p t‖ ≤ M :=
    fun t ht => le_csSup hb ⟨t,ht,rfl⟩
  have heach (t : ℝ) (ht : t ∈ s) : ‖f t-p t‖ ≤ M*A+epsilon := by
    have hd := applyKernel_bound μ K w (fun u => f u-p u)
      hK hk hw (hf.sub hp) hM (hs.mono hbound) t
    have hsub := applyKernel_sub μ K w f p hK hk hw hf hp hB hD
      (hs.mono hfb) (hs.mono hpb) t
    calc
      _ = ‖(applyKernel μ K w f t - applyKernel μ K w p t) -
        (p t-(1+applyKernel μ K w p t))‖ := by
        rw [he t ht]
        congr 1
        ring
      _ ≤ ‖applyKernel μ K w f t-applyKernel μ K w p t‖+
          ‖p t-(1+applyKernel μ K w p t)‖ := norm_sub_le _ _
      _ ≤ M*A+epsilon := by
        rw [hsub]
        exact add_le_add (hd.trans (mul_le_mul_of_nonneg_left hm hM)) (hr t ht)
  have hsup : M ≤ M*A+epsilon := csSup_le hS (by
    rintro b ⟨t,ht,rfl⟩
    exact heach t ht)
  have hmain : M ≤ epsilon/(1-A) := (le_div_iff₀ (sub_pos.mpr hA)).mpr (by linarith)
  intro t ht
  exact (hbound t ht).trans hmain

/-- Perturbing the weight produces a residual bounded by its L1 error
times a uniform bound for the candidate. This includes all products of
the potential germ and the approximating solution. -/
theorem applyKernel_weight_sub_bound (K : ℝ → ℝ → ℂ) (w v p : ℝ → ℂ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : Integrable w μ) (hv : Integrable v μ) (hp : StronglyMeasurable p)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ᵐ u ∂μ, ‖p u‖ ≤ D) (t : ℝ) :
    ‖applyKernel μ K w p t-applyKernel μ K v p t‖ ≤
      D*(∫ u, ‖w u-v u‖ ∂μ) := by
  have he : applyKernel μ K w p t-applyKernel μ K v p t =
    applyKernel μ K (fun u => w u-v u) p t := by
    unfold applyKernel
    rw [← integral_sub (kernel_integrable μ K w p hK hk hw hp hD hb t)
      (kernel_integrable μ K v p hK hk hv hp hD hb t)]
    congr 1
    funext u
    ring
  rw [he]
  exact applyKernel_bound μ K _ p hK hk (hw.sub hv) hp hD hb t

theorem solution_perturbed_weight_bound (K : ℝ → ℝ → ℂ) (w v f p : ℝ → ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1)
    (hw : Integrable w μ) (hv : Integrable v μ)
    (hf : StronglyMeasurable f) (hp : StronglyMeasurable p)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hne : s.Nonempty)
    {B D epsilon eta A : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (heps : 0 ≤ epsilon)
    (heta : 0 ≤ eta) (hA : A < 1)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (hvError : (∫ u, ‖w u-v u‖ ∂μ) ≤ eta)
    (hfb : ∀ t ∈ s, ‖f t‖ ≤ B) (hpb : ∀ t ∈ s, ‖p t‖ ≤ D)
    (he : ∀ t ∈ s, f t = 1 + applyKernel μ K w f t)
    (hr : ∀ t ∈ s, ‖p t - (1 + applyKernel μ K v p t)‖ ≤ epsilon) :
    ∀ t ∈ s, ‖f t-p t‖ ≤ (epsilon+D*eta)/(1-A) := by
  apply solution_residual_bound μ K w f p s hK hk hw hf hp hs hne hB hD
    (by positivity) hA hm hfb hpb he
  intro t ht
  calc
    _ = ‖(p t-(1+applyKernel μ K v p t)) -
        (applyKernel μ K w p t-applyKernel μ K v p t)‖ := by
      congr 1
      ring
    _ ≤ ‖p t-(1+applyKernel μ K v p t)‖+
        ‖applyKernel μ K w p t-applyKernel μ K v p t‖ := norm_sub_le _ _
    _ ≤ epsilon+D*eta :=
      add_le_add (hr t ht) ((applyKernel_weight_sub_bound μ K w v p hK hk hw hv hp hD
        (hs.mono hpb) t).trans (mul_le_mul_of_nonneg_left hvError hD))

/-- An error affecting the full weighted kernel, including phase
and weight mixed products. The integrated majorant can depend on q. -/
theorem applyKernel_weighted_defect_bound (K L : ℝ → ℝ → ℂ)
    (w v p : ℝ → ℂ) (g : ℝ → ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hL : StronglyMeasurable (fun z : ℝ × ℝ => L z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hl : ∀ t u, ‖L t u‖ ≤ 1)
    (hw : Integrable w μ) (hv : Integrable v μ) (hp : StronglyMeasurable p)
    (hg : Integrable g μ) (hg0 : ∀ᵐ u ∂μ, 0 ≤ g u)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ᵐ u ∂μ, ‖p u‖ ≤ D)
    (t : ℝ) (hdef : ∀ᵐ u ∂μ, ‖K t u*w u-L t u*v u‖ ≤ g u) :
    ‖applyKernel μ K w p t-applyKernel μ L v p t‖ ≤ D*(∫ u, g u ∂μ) := by
  unfold applyKernel
  have hi := (kernel_integrable μ K w p hK hk hw hp hD hb t).sub
    (kernel_integrable μ L v p hL hl hv hp hD hb t)
  rw [← integral_sub (kernel_integrable μ K w p hK hk hw hp hD hb t)
    (kernel_integrable μ L v p hL hl hv hp hD hb t)]
  calc
    _ ≤ ∫ u, ‖K t u*(w u*p u)-L t u*(v u*p u)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u, D*g u ∂μ := by
      apply integral_mono_ae hi.norm (hg.const_mul D)
      filter_upwards [hdef,hb,hg0] with u hu hpu hgu
      change ‖K t u*(w u*p u)-L t u*(v u*p u)‖ ≤ D*g u
      rw [show K t u*(w u*p u)-L t u*(v u*p u)=(K t u*w u-L t u*v u)*p u by ring,
        norm_mul]
      exact (mul_le_mul hu hpu (norm_nonneg _) hgu).trans_eq (mul_comm _ _)
    _ = _ := integral_const_mul _ _

theorem solution_weighted_defect_bound (K L : ℝ → ℝ → ℂ)
    (w v f p : ℝ → ℂ) (g : ℝ → ℝ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hL : StronglyMeasurable (fun z : ℝ × ℝ => L z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hl : ∀ t u, ‖L t u‖ ≤ 1)
    (hw : Integrable w μ) (hv : Integrable v μ)
    (hf : StronglyMeasurable f) (hp : StronglyMeasurable p)
    (hg : Integrable g μ) (hg0 : ∀ᵐ u ∂μ, 0 ≤ g u)
    (hs : ∀ᵐ u ∂μ, u ∈ s) (hne : s.Nonempty)
    {B D epsilon eta A : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (heps : 0 ≤ epsilon)
    (heta : 0 ≤ eta) (hA : A < 1)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (hgError : (∫ u, g u ∂μ) ≤ eta)
    (hfb : ∀ t ∈ s, ‖f t‖ ≤ B) (hpb : ∀ t ∈ s, ‖p t‖ ≤ D)
    (he : ∀ t ∈ s, f t = 1 + applyKernel μ K w f t)
    (hr : ∀ t ∈ s, ‖p t - (1 + applyKernel μ L v p t)‖ ≤ epsilon)
    (hdef : ∀ t ∈ s, ∀ᵐ u ∂μ, ‖K t u*w u-L t u*v u‖ ≤ g u) :
    ∀ t ∈ s, ‖f t-p t‖ ≤ (epsilon+D*eta)/(1-A) := by
  apply solution_residual_bound μ K w f p s hK hk hw hf hp hs hne hB hD
    (by positivity) hA hm hfb hpb he
  intro t ht
  calc
    _ = ‖(p t-(1+applyKernel μ L v p t)) -
        (applyKernel μ K w p t-applyKernel μ L v p t)‖ := by
      congr 1
      ring
    _ ≤ ‖p t-(1+applyKernel μ L v p t)‖+
        ‖applyKernel μ K w p t-applyKernel μ L v p t‖ := norm_sub_le _ _
    _ ≤ epsilon+D*eta :=
      add_le_add (hr t ht) ((applyKernel_weighted_defect_bound μ K L w v p g hK hL
        hk hl hw hv hp hg hg0 hD (hs.mono hpb) t (hdef t ht)).trans
        (mul_le_mul_of_nonneg_left hgError hD))

end M15.VolterraRemainder
