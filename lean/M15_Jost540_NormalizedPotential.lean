import M15_Jost540_NormalizedRadius
import M15_Jost540_ParamProfile

/-! Actual geometric potentials have finite mass and first moment, and
admit a bounded continuous realization for all normalized orders. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace M15.Normalized.Generator
variable (g : Generator)

theorem U_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g.U x := by rw [← g.U_zero]; exact g.U_strictMono.monotone hx

theorem hp_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ g.hp u := by
  rcases eq_or_lt_of_le hu with he|he
  · rw [← he,g.hp_zero]
  · exact (g.hp_pos he).le

theorem D_le_add_slope {u : ℝ} (hu : 0 ≤ u) : g.D u ≤ 1+g.hp u := by
  have hn := g.hp_nonneg hu
  have hh : (g.D u)^2 ≤ (1+g.hp u)^2 := by rw [g.D_sq]; linarith [show 0 ≤ 2*g.hp u by linarith]
  exact (sq_le_sq₀ (g.D_pos u).le (by linarith)).mp hh

theorem distance_le {u : ℝ} (hu : 0 ≤ u) : g.distance u ≤ u+g.h u-1 := by
  have he : g.distance u ≤ ∫ t in (0:ℝ)..u, 1+g.hp t := by
    apply intervalIntegral.integral_mono_on hu (g.D_cont.intervalIntegrable _ _)
      ((continuous_const.add g.hp_cont).intervalIntegrable _ _)
    intro t ht
    exact g.D_le_add_slope ht.1
  have hder (t : ℝ) : HasDerivAt (fun t => t+g.h t) (1+g.hp t) t :=
    (hasDerivAt_id t).add (g.h_deriv t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((continuous_const.add g.hp_cont).intervalIntegrable _ _),g.h_zero] at he
  linarith

theorem abs_distance_le (u : ℝ) : |g.distance u| ≤ 2*g.h u := by
  have hh (z : ℝ) (hz : 0 ≤ z) : |g.distance z| ≤ 2*g.h z := by
    rw [abs_of_nonneg (hz.trans (g.distance_ge hz))]
    have h1 := g.distance_le hz
    have h2 := g.abs_le_h z
    rw [abs_of_nonneg hz] at h2
    linarith
  rcases le_total 0 u with hu|hu
  · exact hh u hu
  · simpa only [g.distance_odd,abs_neg,g.h_even] using hh (-u) (neg_nonneg.mpr hu)

theorem radius_controls_distance (x : ℝ) : |x| ≤ 2*g.r x := by
  have he := g.abs_distance_le (g.U x)
  rwa [g.distance_U] at he

def v (x : ℝ) : ℝ := g.q x/g.r x
def kappa (x : ℝ) : ℝ := (1-g.p x^2)/g.r x^2
def W (x : ℝ) : ℝ := 4*g.v x-2*g.kappa x
def A (x : ℝ) : ℝ := g.v x-g.kappa x
def potential (c x : ℝ) : ℝ := g.v x-c*g.W x

theorem v_geometry (x : ℝ) : g.v x = g.hpp (g.U x)/(g.h (g.U x)*g.D (g.U x)^4) := by
  unfold v q r
  ring

theorem kappa_geometry (x : ℝ) : g.kappa x = 1/(g.h (g.U x)^2*g.D (g.U x)^2) := by
  unfold kappa p r
  have hd := (g.D_pos (g.U x)).ne'
  have hh := (g.r_pos x).ne'
  change g.h (g.U x) ≠ 0 at hh
  field_simp [hd,hh]
  rw [g.D_sq]
  ring

theorem v_pos (x : ℝ) : 0 < g.v x := div_pos (g.q_pos x) (g.r_pos x)
theorem kappa_pos (x : ℝ) : 0 < g.kappa x := div_pos (sub_pos.mpr (g.p_sq_lt_one x)) (pow_pos (g.r_pos x) _)

theorem W_geometry (x : ℝ) : g.W x =
    2*(2*g.h (g.U x)*g.hpp (g.U x)-g.D (g.U x)^2)/
       (g.h (g.U x)^2*g.D (g.U x)^4) := by
  rw [W,g.v_geometry,g.kappa_geometry]
  have hd := (g.D_pos (g.U x)).ne'
  have hh := (g.r_pos x).ne'
  change g.h (g.U x) ≠ 0 at hh
  field_simp [hd,hh]
  ring

theorem W_pos (x : ℝ) : 0 < g.W x := by
  rw [g.W_geometry]
  have hh := g.r_pos x
  change 0 < g.h (g.U x) at hh
  apply div_pos _ (mul_pos (pow_pos hh _) (pow_pos (g.D_pos _) _))
  rw [g.D_sq]
  linarith [g.curvature_lower (g.U x)]

theorem W_le (x : ℝ) : g.W x ≤ 4*g.v x := by unfold W; linarith [g.kappa_pos x]

theorem potential_decomposition (c x : ℝ) :
    g.potential c x = (1-4*c)*g.A x+(1-2*c)*g.kappa x := by unfold potential A W; ring

theorem r_cont : Continuous g.r := g.h_cont.comp g.U_cont
theorem p_cont : Continuous g.p := g.hp_cont.comp g.U_cont |>.div (g.D_cont.comp g.U_cont) (fun _ => (g.D_pos _).ne')
theorem v_cont : Continuous g.v := g.q_cont.div g.r_cont (fun _ => (g.r_pos _).ne')
theorem kappa_cont : Continuous g.kappa :=
  (continuous_const.sub (g.p_cont.pow 2)).div (g.r_cont.pow 2) (fun _ => pow_ne_zero _ (g.r_pos _).ne')
theorem W_cont : Continuous g.W := (continuous_const.mul g.v_cont).sub (continuous_const.mul g.kappa_cont)
theorem potential_cont (c : ℝ) : Continuous (g.potential c) := g.v_cont.sub (continuous_const.mul g.W_cont)

theorem v_even (x : ℝ) : g.v (-x) = g.v x := by simp [v,g.q_even,g.r_even]
theorem kappa_even (x : ℝ) : g.kappa (-x) = g.kappa x := by simp [kappa,g.p_odd,g.r_even]
theorem W_even (x : ℝ) : g.W (-x) = g.W x := by simp [W,g.v_even,g.kappa_even]
theorem potential_even (c x : ℝ) : g.potential c (-x) = g.potential c x := by simp [potential,g.v_even,g.W_even]

theorem v_le_q (x : ℝ) : g.v x ≤ g.q x :=
  div_le_self (g.q_pos x).le (g.r_ge_one x)

theorem v_moment_le (x : ℝ) : g.v x*|x| ≤ 2*g.q x := by
  have hh := mul_le_mul_of_nonneg_left (g.radius_controls_distance x) (g.v_pos x).le
  have he : g.v x*g.r x = g.q x := div_mul_cancel₀ _ (g.r_pos x).ne'
  calc
    _ ≤ g.v x*(2*g.r x) := hh
    _ = _ := by rw [← mul_left_comm,he]

theorem v_integrable : Integrable g.v := by
  apply g.q_integrable.mono' g.v_cont.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (g.v_pos x).le]; exact g.v_le_q x

theorem v_moment : Integrable (fun x => g.v x*|x|) := by
  apply (g.q_integrable.const_mul 2).mono' (g.v_cont.mul continuous_abs).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (g.v_pos x).le (abs_nonneg x))]
    exact g.v_moment_le x

theorem W_integrable : Integrable g.W := by
  apply (g.v_integrable.const_mul 4).mono' g.W_cont.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (g.W_pos x).le]; exact g.W_le x

theorem W_moment : Integrable (fun x => g.W x*|x|) := by
  apply (g.v_moment.const_mul 4).mono' (g.W_cont.mul continuous_abs).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (g.W_pos x).le (abs_nonneg x))]
    exact (mul_le_mul_of_nonneg_right (g.W_le x) (abs_nonneg x)).trans_eq (by ring)

theorem v_bound_exists : ∃ C : ℝ, 0 < C ∧ ∀ x, g.v x ≤ C := by
  obtain ⟨C,hC,hb⟩ := g.relative_bound
  refine ⟨C,hC,fun x => ?_⟩
  rw [g.v_geometry]
  have hh := g.r_pos x
  change 0 < g.h (g.U x) at hh
  have hd : 1 ≤ g.D (g.U x)^4 := one_le_pow₀ (g.D_ge_one _) 
  apply (div_le_iff₀ (mul_pos hh (pow_pos (g.D_pos _) _))).mpr
  exact (hb _).trans (by
    calc
      C*g.h (g.U x) ≤ C*g.h (g.U x)*g.D (g.U x)^4 := le_mul_of_one_le_right (mul_nonneg hC.le hh.le) hd
      _ = _ := by ring)

def C : ℝ := Classical.choose g.v_bound_exists
theorem C_pos : 0 < g.C := (Classical.choose_spec g.v_bound_exists).1
theorem v_bound (x : ℝ) : g.v x ≤ g.C := (Classical.choose_spec g.v_bound_exists).2 x
theorem W_bound (x : ℝ) : g.W x ≤ 4*g.C := (g.W_le x).trans (mul_le_mul_of_nonneg_left (g.v_bound x) (by norm_num))
theorem potential_bound (c x : ℝ) : |g.potential c x| ≤ g.C*(1+4*|c|) := by
  unfold potential
  calc
    _ ≤ |g.v x|+|c*g.W x| := abs_sub _ _
    _ = g.v x+|c| * g.W x := by rw [abs_mul,abs_of_pos (g.v_pos x),abs_of_pos (g.W_pos x)]
    _ ≤ g.C+|c| * (4*g.C) := add_le_add (g.v_bound x) (mul_le_mul_of_nonneg_left (g.W_bound x) (abs_nonneg _))
    _ = _ := by ring

def scatteringProfile : M15.Jost522.Fredholm.Profile where
  v := g.v
  W := g.W
  v_meas := g.v_cont.stronglyMeasurable
  W_meas := g.W_cont.stronglyMeasurable
  v_nonneg := fun x => (g.v_pos x).le
  W_nonneg := fun x => (g.W_pos x).le
  density_pos := fun x => add_pos (g.v_pos x) (g.W_pos x)
  density_integrable := g.v_integrable.add g.W_integrable
  firstMoment := by
    simpa only [add_mul] using g.v_moment.add g.W_moment
  v_cont := g.v_cont
  W_cont := g.W_cont
  v_even := g.v_even
  W_even := g.W_even

end M15.Normalized.Generator
