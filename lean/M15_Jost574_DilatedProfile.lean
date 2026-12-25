import M15_Jost540_ParamFrequencyProfile
import M15_Jost540_NormalizedPotential

/-! Positive-frequency dilation for every admissible geometric profile.
No order-two-specific estimates are used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace M15.Jost522.Fredholm.Parametric.General
variable (base : Profile)

def dilatedProfile (q : ℝ) (hq : 0 < q) : Profile where
  v s := base.v (s/q)/q^2
  W s := base.W (s/q)/q^2
  v_meas := ((base.v_cont.comp (continuous_id.div_const q)).div_const (q^2)).stronglyMeasurable
  W_meas := ((base.W_cont.comp (continuous_id.div_const q)).div_const (q^2)).stronglyMeasurable
  v_nonneg s := div_nonneg (base.v_nonneg _) (sq_nonneg _)
  W_nonneg s := div_nonneg (base.W_nonneg _) (sq_nonneg _)
  density_pos s := by rw [← add_div]; exact div_pos (base.density_pos _) (sq_pos_of_pos hq)
  density_integrable := by
    simpa only [← add_div] using
      ((integrable_comp_div_iff (fun x => base.v x+base.W x) hq.ne').2 base.density_integrable).div_const (q^2)
  firstMoment := by
    have hi := ((integrable_comp_div_iff (fun x => (base.v x+base.W x)*|x|) hq.ne').2 base.firstMoment).div_const q
    convert hi using 1
    funext s
    rw [← add_div,abs_div,abs_of_pos hq]
    field_simp [hq.ne']
    ring_nf; simp [hq.ne']
  v_cont := (base.v_cont.comp (continuous_id.div_const q)).div_const _
  W_cont := (base.W_cont.comp (continuous_id.div_const q)).div_const _
  v_even s := by rw [neg_div,base.v_even]
  W_even s := by rw [neg_div,base.W_even]

theorem dilated_density (q : ℝ) (hq : 0 < q) (s : ℝ) :
    (dilatedProfile base q hq).density s = (base.v (s/q)+base.W (s/q))/q^2 := by
  change base.v (s/q)/q^2+base.W (s/q)/q^2 = _
  rw [add_div]
theorem dilated_v_at (q : ℝ) (hq : 0 < q) (x : ℝ) :
    (dilatedProfile base q hq).v (q*x) = base.v x/q^2 := by
  change base.v (q*x/q)/q^2 = _
  rw [mul_comm q x,mul_div_cancel_right₀ _ hq.ne']
theorem dilated_W_at (q : ℝ) (hq : 0 < q) (x : ℝ) :
    (dilatedProfile base q hq).W (q*x) = base.W x/q^2 := by
  change base.W (q*x/q)/q^2 = _
  rw [mul_comm q x,mul_div_cancel_right₀ _ hq.ne']

end M15.Jost522.Fredholm.Parametric.General
