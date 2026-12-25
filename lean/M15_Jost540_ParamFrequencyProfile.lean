import M15_Jost540_ParamProfile

/-! Positive real wave-number dilation, with the actual Eulerian density.
All frequencies q > 0, including those where the uncoupled norm is large. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace M15.Jost522.Fredholm.Parametric
open Eulerian (v W v_cont W_cont v_pos W_pos density_integrable density_moment)

def frequencyProfile (q : ℝ) (hq : 0 < q) : Profile where
  v s := v (s/q)/q^2
  W s := W (s/q)/q^2
  v_meas := ((v_cont.comp (continuous_id.div_const q)).div_const (q^2)).stronglyMeasurable
  W_meas := ((W_cont.comp (continuous_id.div_const q)).div_const (q^2)).stronglyMeasurable
  v_nonneg s := div_nonneg (v_pos _).le (sq_nonneg _)
  W_nonneg s := div_nonneg (W_pos _).le (sq_nonneg _)
  density_pos s := by
    rw [← add_div]
    exact div_pos (add_pos (v_pos _) (W_pos _)) (sq_pos_of_pos hq)
  density_integrable := by
    simpa only [← add_div] using
      ((integrable_comp_div_iff (fun x => v x+W x) hq.ne').2 density_integrable).div_const (q^2)
  firstMoment := by
    have hi := ((integrable_comp_div_iff (fun x => (v x+W x)*|x|) hq.ne').2 density_moment).div_const q
    convert hi using 1
    funext s
    rw [← add_div,abs_div,abs_of_pos hq]
    field_simp [hq.ne']
    ring_nf; simp [hq.ne']
  v_cont := (v_cont.comp (continuous_id.div_const q)).div_const _
  W_cont := (W_cont.comp (continuous_id.div_const q)).div_const _
  v_even s := by
    rw [neg_div]
    have hv : v (-(s/q)) = v (s/q) := by simp [radialV,Eulerian.r_even,Eulerian.q_even]
    rw [hv]
  W_even s := by
    rw [neg_div]
    have hv : v (-(s/q)) = v (s/q) := by simp [radialV,Eulerian.r_even,Eulerian.q_even]
    have hk : Eulerian.kappa (-(s/q)) = Eulerian.kappa (s/q) := by
      simp [radialKappa,Eulerian.r_even,Eulerian.p_odd]
    have hw : W (-(s/q)) = W (s/q) := by simp only [radialW,hv,hk]
    rw [hw]

theorem frequencyProfile_density (q : ℝ) (hq : 0 < q) (s : ℝ) :
    (frequencyProfile q hq).density s = (v (s/q)+W (s/q))/q^2 := by
  change v (s/q)/q^2+W (s/q)/q^2 = _
  rw [add_div]

theorem frequencyProfile_v_at (q : ℝ) (hq : 0 < q) (x : ℝ) :
    (frequencyProfile q hq).v (q*x) = v x/q^2 := by
  change v (q*x/q)/q^2 = _
  rw [mul_comm q x,mul_div_cancel_right₀ _ hq.ne']

theorem frequencyProfile_W_at (q : ℝ) (hq : 0 < q) (x : ℝ) :
    (frequencyProfile q hq).W (q*x) = W x/q^2 := by
  change W (q*x/q)/q^2 = _
  rw [mul_comm q x,mul_div_cancel_right₀ _ hq.ne']

end M15.Jost522.Fredholm.Parametric
