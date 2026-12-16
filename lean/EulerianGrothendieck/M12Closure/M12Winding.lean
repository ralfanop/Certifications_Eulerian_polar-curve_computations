import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set MeasureTheory Complex
namespace M12Winding
set_option maxHeartbeats 800000
theorem pole_neighbourhood (γ : ℝ → ℂ) (hs : ContDiff ℝ 1 γ)
    (hc : γ 0 = γ 1) (x : ℂ) (hx : ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℂ, ‖y - x‖ < ε →
      (∀ v ∈ Icc (0:ℝ) 1, γ v ≠ y) ∧
      (∫ v in (0:ℝ)..1, (γ v-y)⁻¹*deriv γ v) =
      (∫ v in (0:ℝ)..1, (γ v-x)⁻¹*deriv γ v) := by
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (hs.continuous.sub (continuous_const (y := x))).norm.continuousOn
  refine ⟨‖γ w-x‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hx w hw)), ?_⟩
  intro y hy
  have hlt (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : ‖y-x‖ < ‖γ v-x‖ :=
    hy.trans_le (hm hv)
  have ha : ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ y := by
    intro v hv he
    exact (hlt v hv).ne (by rw [he])
  refine ⟨ha, sub_eq_zero.mp ?_⟩
  have hi (z : ℂ) (hz : ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ z) :
      IntervalIntegrable (fun v => (γ v-z)⁻¹*deriv γ v) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ((hs.continuous.sub continuous_const).continuousOn.inv₀
      (fun v hv => sub_ne_zero.mpr (hz v hv))).mul (hs.continuous_deriv le_rfl).continuousOn
  rw [← intervalIntegral.integral_sub (hi y ha) (hi x hx)]
  let F := fun v => Complex.log ((γ v-y)/(γ v-x))
  have hd : ∀ v ∈ uIcc (0:ℝ) 1, HasDerivAt F
      ((γ v-y)⁻¹*deriv γ v - (γ v-x)⁻¹*deriv γ v) v := by
    rw [uIcc_of_le zero_le_one]
    intro v hv
    have hx' := sub_ne_zero.mpr (hx v hv)
    have hy' := sub_ne_zero.mpr (ha v hv)
    have hg := (hs.differentiable le_rfl v).hasDerivAt
    have hp : (γ v-y)/(γ v-x) ∈ slitPlane := by
      apply ball_one_subset_slitPlane
      rw [Metric.mem_ball, dist_eq_norm, div_sub_one hx', sub_sub_sub_cancel_left,
        norm_div, div_lt_one (norm_pos_iff.mpr hx'), norm_sub_rev x y]
      exact hlt v hv
    have H := (((hg.sub_const y).div (hg.sub_const x) hx').clog_real hp)
    convert H using 1
    simp only [Pi.div_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi y ha).sub (hi x hx))]
  simp [F,hc]
#print axioms pole_neighbourhood

theorem enlarged_band (γ : ℝ → ℂ) (hs : ContDiff ℝ 1 γ) (hc : γ 0 = γ 1)
    (l r : ℝ) (hlr : l ≤ r) (C : ℂ)
    (ha : ∀ x ∈ Icc l r, ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ (x:ℂ))
    (hw : ∀ x ∈ Icc l r, C * (∫ v in (0:ℝ)..1, (γ v-(x:ℂ))⁻¹*deriv γ v) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Icc (l-ε) (r+ε),
      (∀ v ∈ Icc (0:ℝ) 1, γ v ≠ (y:ℂ)) ∧
      C * (∫ v in (0:ℝ)..1, (γ v-(y:ℂ))⁻¹*deriv γ v) = 1 := by
  have hl : l ∈ Icc l r := ⟨le_rfl,hlr⟩
  have hr : r ∈ Icc l r := ⟨hlr,le_rfl⟩
  obtain ⟨u,hu,hU⟩ := pole_neighbourhood γ hs hc l (ha l hl)
  obtain ⟨w,hw',hW⟩ := pole_neighbourhood γ hs hc r (ha r hr)
  refine ⟨min u w / 2, half_pos (lt_min hu hw'), ?_⟩
  intro y hy
  rcases hy with ⟨hyl,hyr⟩
  rcases lt_or_ge y l with h|h
  · have H := hU y (by
      rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs, abs_of_neg (sub_neg.mpr h)]
      linarith [min_le_left u w])
    exact ⟨H.1, by rw [H.2, hw l hl]⟩
  rcases le_or_gt y r with g|g
  · exact ⟨ha y ⟨h,g⟩,hw y ⟨h,g⟩⟩
  · have H := hW y (by
      rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs, abs_of_pos (sub_pos.mpr g)]
      linarith [min_le_right u w])
    exact ⟨H.1, by rw [H.2, hw r hr]⟩
#print axioms enlarged_band
end M12Winding

open Filter
open scoped Topology
namespace M12Winding
theorem spectral_transfer (γ : ℝ → ℂ) (hs : ContDiff ℝ 1 γ) (hc : γ 0 = γ 1)
    (l r : ℝ) (hlr : l ≤ r) (C : ℂ)
    (ha : ∀ x ∈ Icc l r, ∀ v ∈ Icc (0:ℝ) 1, γ v ≠ (x:ℂ))
    (hw : ∀ x ∈ Icc l r, C * (∫ v in (0:ℝ)..1, (γ v-(x:ℂ))⁻¹*deriv γ v) = 1)
    (S : ℝ → Set ℂ) (P : ℝ)
    (hS : ∀ h ε : ℝ, |h| ≤ 1 → |h| * P ≤ ε →
      S h ⊆ (fun x : ℝ => (x:ℂ)) '' Icc (l-ε) (r+ε)) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ S h, (∀ v ∈ Icc (0:ℝ) 1, γ v ≠ z) ∧
      C * (∫ v in (0:ℝ)..1, (γ v-z)⁻¹*deriv γ v) = 1 := by
  obtain ⟨ε,hε,h⟩ := enlarged_band γ hs hc l r hlr C ha hw
  have ht : Tendsto (fun x : ℝ => |x| * P) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.abs.mul (continuous_const (y := P))).tendsto (0:ℝ)
  have hu : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
    simpa using continuous_id.abs.tendsto (0:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds hε),hu.eventually (gt_mem_nhds zero_lt_one)] with x hp hx
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hS x ε (le_of_lt hx) (le_of_lt hp) hz
  exact h y hy
#print axioms spectral_transfer
end M12Winding
