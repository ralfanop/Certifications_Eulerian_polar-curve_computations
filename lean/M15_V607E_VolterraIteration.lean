import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Quantitative all-order truncation for a weighted Volterra integral.
The weight is integrable on the actual tail, not merely bounded against
a fixed measure. Consequently the constants track the physical mass. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology
namespace M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]

def applyKernel (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u, K t u * (w u * f u) ∂μ

theorem applyKernel_meas (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ)
    (hK : StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hw : StronglyMeasurable w) (hf : StronglyMeasurable f) :
    StronglyMeasurable (applyKernel μ K w f) := by
  exact (hK.mul
    ((hw.comp_measurable measurable_snd).mul (hf.comp_measurable measurable_snd))).integral_prod_right'

theorem kernel_integrable (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ)
    (hK : StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : Integrable w μ)
    (hf : StronglyMeasurable f) {E : ℝ} (_hE : 0 ≤ E)
    (hb : ∀ᵐ u ∂μ, ‖f u‖ ≤ E) (t : ℝ) :
    Integrable (fun u => K t u * (w u * f u)) μ := by
  apply (hw.norm.const_mul E).mono'
  · exact (hK.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · filter_upwards [hb] with u hu
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 1*(‖w u‖*E) := mul_le_mul (hk t u)
        (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (by positivity) zero_le_one
      _ = E*‖w u‖ := by ring

theorem applyKernel_bound (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ)
    (hK : StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : Integrable w μ)
    (hf : StronglyMeasurable f) {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ᵐ u ∂μ, ‖f u‖ ≤ E) (t : ℝ) :
    ‖applyKernel μ K w f t‖ ≤ E * ∫ u, ‖w u‖ ∂μ := by
  unfold applyKernel
  calc
    _ ≤ ∫ u, ‖K t u * (w u * f u)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, E * ‖w u‖ ∂μ := by
      apply integral_mono_ae (kernel_integrable μ K w f hK hk hw hf hE hb t).norm
        (hw.norm.const_mul E)
      filter_upwards [hb] with u hu
      rw [norm_mul,norm_mul]
      calc
        _ ≤ 1*(‖w u‖*E) := mul_le_mul (hk t u)
          (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (by positivity) zero_le_one
        _ = E*‖w u‖ := by ring
    _ = _ := integral_const_mul _ _

theorem applyKernel_sub (K : ℝ → ℝ → ℂ) (w f g : ℝ → ℂ)
    (hK : StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : Integrable w μ)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hfB : ∀ᵐ u ∂μ, ‖f u‖ ≤ F) (hgB : ∀ᵐ u ∂μ, ‖g u‖ ≤ G) (t : ℝ) :
    applyKernel μ K w f t - applyKernel μ K w g t =
      applyKernel μ K w (fun u => f u-g u) t := by
  unfold applyKernel
  rw [← integral_sub (kernel_integrable μ K w f hK hk hw hf hF hfB t)
    (kernel_integrable μ K w g hK hk hw hg hG hgB t)]
  congr 1
  funext u
  ring

def picard (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | N+1 => fun t => 1 + applyKernel μ K w (picard K w N) t

theorem picard_meas (K : ℝ → ℝ → ℂ) (w : ℝ → ℂ)
    (hK : StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hw : StronglyMeasurable w) (N : ℕ) :
    StronglyMeasurable (picard μ K w N) := by
  induction N with
  | zero => exact stronglyMeasurable_const
  | succ N ih => exact stronglyMeasurable_const.add (applyKernel_meas μ K w _ hK hw ih)

/-- Exact truncation error from the equation itself. The q-dependent mass
is not replaced by a bound independent of q. -/
theorem picard_error (K : ℝ → ℝ → ℂ) (w f : ℝ → ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : StronglyMeasurable w)
    (hwi : Integrable w μ) (hf : StronglyMeasurable f)
    (hs : ∀ᵐ u ∂μ, u ∈ s)
    (he : ∀ t ∈ s, f t = 1 + applyKernel μ K w f t)
    {B E A : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hfb : ∀ t ∈ s, ‖f t‖ ≤ B) (he0 : ∀ t ∈ s, ‖f t-1‖ ≤ E)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (N : ℕ) :
    ∀ t ∈ s, ‖f t - picard μ K w N t‖ ≤ E*A^N := by
  induction N with
  | zero => simpa [picard] using he0
  | succ N ih =>
    intro t ht
    have hp : ∀ u ∈ s, ‖picard μ K w N u‖ ≤ B+E*A^N := by
      intro u hu
      calc
        _ = ‖f u-(f u-picard μ K w N u)‖ := by ring_nf
        _ ≤ ‖f u‖+‖f u-picard μ K w N u‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (hfb u hu) (ih u hu)
    have hfB : ∀ᵐ u ∂μ, ‖f u‖ ≤ B := hs.mono hfb
    have hpB : ∀ᵐ u ∂μ, ‖picard μ K w N u‖ ≤ B+E*A^N := hs.mono hp
    have hdB : ∀ᵐ u ∂μ, ‖f u-picard μ K w N u‖ ≤ E*A^N := hs.mono ih
    have hpm := picard_meas μ K w hK hw N
    rw [picard, he t ht, add_sub_add_left_eq_sub,
      applyKernel_sub μ K w f _ hK hk hwi hf hpm hB (by positivity) hfB hpB]
    calc
      _ ≤ (E*A^N)*(∫ u, ‖w u‖ ∂μ) :=
        applyKernel_bound μ K w _ hK hk hwi (hf.sub hpm) (by positivity) hdB t
      _ ≤ (E*A^N)*A := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = E*A^(N+1) := by rw [pow_succ]; ring

end M15.VolterraRemainder
