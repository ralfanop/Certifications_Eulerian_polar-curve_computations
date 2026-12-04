import UniformLanczos.ActualRecursiveProfile20261204
import Bridge.Saddle.LogA
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
open EulerianBridge.Saddle
namespace UniformLanczos.ActualProfilePhiDerivative20261204

def G (x : ℝ) : ℝ := x*UniformLanczos.Ip x

def D (x : ℝ) : ℝ := UniformLanczos.Ip x+
  x*(κ 2 (UniformLanczos.Ip x))⁻¹

theorem phi_integrand_derivative {x : ℝ} (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt G (D x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_Ip hx)
  change HasDerivAt (fun y : ℝ => y*UL.Ip y)
    (1*UL.Ip x+x*(κ 2 (UL.Ip x))⁻¹) x at h
  simpa only [one_mul,G,D] using h

/-- Differentiation under the literal finite MRS integral. The
clamping is used only to supply globally measurable integrands;
it agrees with the original functions on the entire integration
interval in a neighborhood of a. -/
theorem phi_hasDerivAt {a : ℝ} (ha : 0<a) (ha2 : a<1/2) :
    HasDerivAt UniformLanczos.Profile.H
      ((1/Real.pi)*∫ θ in (0:ℝ)..(Real.pi/2),
        D (a*Real.sin θ)*Real.sin θ) a := by
  let b := (a+1/2)/2
  have hb0 : 0≤b := by dsimp [b]; linarith
  have hb2 : b<1/2 := by dsimp [b]; linarith
  let ε := min (a/2) ((b-a)/2)
  have hε : 0<ε := lt_min (by positivity) (by dsimp [b]; linarith)
  have hball : ∀ u∈ball a ε,u∈Icc (0:ℝ) b := by
    intro u hu
    rw [mem_ball,Real.dist_eq,abs_lt] at hu
    have e1 : ε≤a/2 := min_le_left _ _
    have e2 : ε≤(b-a)/2 := min_le_right _ _
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hg : ContinuousOn G (Icc 0 b) := UniformLanczos.Ip_G_continuousOn hb2
  have hi : ContinuousOn UniformLanczos.Ip (Icc 0 b) :=
    UniformLanczos.Ip_continuousOn.mono (fun x hx =>
      UniformLanczos.Ip_mem hx.1 (hx.2.trans_lt hb2))
  have hk : ContinuousOn (fun x => κ 2 (UniformLanczos.Ip x)) (Icc 0 b) :=
    (continuous_κ 2).comp_continuousOn hi
  have hd : ContinuousOn D (Icc 0 b) :=
    hi.add (continuous_id.continuousOn.mul (hk.inv₀ (fun x hx => (κ_two_pos _).ne')))
  let Gc := UniformLanczos.clamp G hb0
  let Dc := UniformLanczos.clamp D hb0
  have hGc : Continuous Gc := UniformLanczos.clamp_continuous hb0 hg
  have hDc : Continuous Dc := UniformLanczos.clamp_continuous hb0 hd
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=b)).exists_bound_of_continuousOn hd
  let S : Set ℝ := Ioc 0 (Real.pi/2)
  let μ := volume.restrict S
  let F : ℝ → ℝ → ℝ := fun u θ => Gc (u*Real.sin θ)
  let F' : ℝ → ℝ → ℝ := fun u θ => Dc (u*Real.sin θ)*Real.sin θ
  have hπ : (0:ℝ)≤Real.pi/2 := by positivity
  have hFc (u : ℝ) : Continuous (F u) := hGc.comp (continuous_const.mul continuous_sin)
  have hF'c (u : ℝ) : Continuous (F' u) :=
    (hDc.comp (continuous_const.mul continuous_sin)).mul continuous_sin
  have hmeas : ∀ᶠ u in 𝓝 a,AEStronglyMeasurable (F u) μ :=
    Eventually.of_forall (fun u => (hFc u).aestronglyMeasurable)
  have hint : Integrable (F a) μ := ((hFc a).intervalIntegrable 0 (Real.pi/2)).1
  have hmem : ∀ᵐ θ ∂μ,θ∈S := ae_restrict_mem measurableSet_Ioc
  have hbound : ∀ᵐ θ ∂μ,∀ u∈ball a ε,‖F' u θ‖≤|K| := by
    filter_upwards [hmem] with θ hθ
    intro u hu
    have hθ' : θ∈Icc 0 (Real.pi/2) := ⟨hθ.1.le,hθ.2⟩
    have hx := UniformLanczos.mul_sin_mem (hball u hu) hθ'
    have hs := UniformLanczos.sin_mem_Icc hθ'
    dsimp [F',Dc]
    rw [UniformLanczos.clamp_eq hb0 hx,norm_mul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hs.1]
    have hh := hK (u*Real.sin θ) hx
    rw [Real.norm_eq_abs] at hh
    calc
      _ ≤ |D (u*Real.sin θ)|*1 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hh.trans (le_abs_self _)
  have hKint : Integrable (fun _ : ℝ => |K|) μ :=
    (continuous_const.intervalIntegrable 0 (Real.pi/2)).1
  have hdiff : ∀ᵐ θ ∂μ,∀ u∈ball a ε,HasDerivAt (fun v => F v θ) (F' u θ) u := by
    filter_upwards [hmem] with θ hθ
    intro u hu
    have hθ' : θ∈Icc 0 (Real.pi/2) := ⟨hθ.1.le,hθ.2⟩
    have hx := UniformLanczos.mul_sin_mem (hball u hu) hθ'
    have hxo := UniformLanczos.Ip_mem hx.1 (hx.2.trans_lt hb2)
    have hlin : HasDerivAt (fun v : ℝ => v*Real.sin θ) (Real.sin θ) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.sin θ)
    have h := (phi_integrand_derivative hxo).comp u hlin
    have he : (fun v => F v θ)=ᶠ[𝓝 u] fun v => G (v*Real.sin θ) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      exact UniformLanczos.clamp_eq hb0 (UniformLanczos.mul_sin_mem (hball v hv) hθ')
    have heq : F' u θ=D (u*Real.sin θ)*Real.sin θ := by
      dsimp [F',Dc]
      rw [UniformLanczos.clamp_eq hb0 hx]
    rw [heq]
    exact h.congr_of_eventuallyEq he
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε hmeas hint
    (hF'c a).aestronglyMeasurable hbound hKint hdiff).2.const_mul (1/Real.pi)
  have hfun : (fun u : ℝ => (1/Real.pi)*∫ θ,F u θ ∂μ)=ᶠ[𝓝 a]
      UniformLanczos.Profile.H := by
    filter_upwards [ball_mem_nhds a hε] with u hu
    unfold UniformLanczos.Profile.H UniformLanczos.Hint
    rw [intervalIntegral.integral_of_le hπ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hmem] with θ hθ
    exact UniformLanczos.clamp_eq hb0
      (UniformLanczos.mul_sin_mem (hball u hu) ⟨hθ.1.le,hθ.2⟩)
  have hval : (∫ θ,F' a θ ∂μ)=
      ∫ θ in (0:ℝ)..(Real.pi/2),D (a*Real.sin θ)*Real.sin θ := by
    rw [intervalIntegral.integral_of_le hπ]
    apply integral_congr_ae
    filter_upwards [hmem] with θ hθ
    dsimp [F',Dc]
    rw [UniformLanczos.clamp_eq hb0 (UniformLanczos.mul_sin_mem
      (hball a (mem_ball_self hε)) ⟨hθ.1.le,hθ.2⟩)]
  rw [hval] at hder
  exact hder.congr_of_eventuallyEq hfun.symm

theorem phi_derivative_positive {a : ℝ} (ha : 0<a) (ha2 : a<1/2) :
    0<deriv UniformLanczos.Profile.H a := by
  rw [(phi_hasDerivAt ha ha2).deriv]
  have hπ : (0:ℝ)≤Real.pi/2 := by positivity
  have hi : ContinuousOn UniformLanczos.Ip (Icc 0 a) :=
    UniformLanczos.Ip_continuousOn.mono (fun x hx =>
      UniformLanczos.Ip_mem hx.1 (hx.2.trans_lt ha2))
  have hk : ContinuousOn (fun x => κ 2 (UniformLanczos.Ip x)) (Icc 0 a) :=
    (continuous_κ 2).comp_continuousOn hi
  have hd : ContinuousOn D (Icc 0 a) :=
    hi.add (continuous_id.continuousOn.mul (hk.inv₀ (fun x hx => (κ_two_pos _).ne')))
  have hcont : ContinuousOn (fun θ => D (a*Real.sin θ)*Real.sin θ)
      (Icc 0 (Real.pi/2)) :=
    (hd.comp (continuous_const.mul continuous_sin).continuousOn
      (fun θ hθ => UniformLanczos.mul_sin_mem ⟨ha.le,le_rfl⟩ hθ)).mul continuous_sin.continuousOn
  have hint : IntervalIntegrable (fun θ => D (a*Real.sin θ)*Real.sin θ)
      volume 0 (Real.pi/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hπ]
    exact hcont
  have hlow : ∫ θ in (0:ℝ)..(Real.pi/2),4*a*Real.sin θ^2 ≤
      ∫ θ in (0:ℝ)..(Real.pi/2),D (a*Real.sin θ)*Real.sin θ := by
    apply intervalIntegral.integral_mono_on hπ
    · exact (continuous_const.mul (continuous_sin.pow 2)).intervalIntegrable _ _
    · exact hint
    intro θ hθ
    have hs := UniformLanczos.sin_mem_Icc hθ
    have hx := UniformLanczos.mul_sin_mem ⟨ha.le,le_rfl⟩ hθ
    have h := UniformLanczos.Ip_slope (y:=0) (y':=a*Real.sin θ)
      le_rfl hx.1 (hx.2.trans_lt ha2)
    rw [UniformLanczos.Ip_zero,sub_zero,sub_zero] at h
    unfold D
    have hp : 0≤(a*Real.sin θ)*(κ 2 (UniformLanczos.Ip (a*Real.sin θ)))⁻¹ :=
      mul_nonneg hx.1 (inv_nonneg.mpr (κ_two_pos _).le)
    nlinarith [mul_le_mul_of_nonneg_right h hs.1,mul_nonneg hp hs.1]
  rw [intervalIntegral.integral_const_mul,UniformLanczos.integral_sin_sq_half_pi] at hlow
  have hpos : 0<4*a*(Real.pi/4) := by positivity
  exact mul_pos (by positivity) (hpos.trans_le hlow)

theorem recursive_denominator_positive {α : ℝ} (hα : 0<α) :
    0<2*deriv UniformLanczos.Profile.H
      (2*UniformLanczos.ActualRecursiveProfile20261204.leading α) := by
  have h := (UniformLanczos.Profile.ξ_spec hα).1
  have he : 2*UniformLanczos.ActualRecursiveProfile20261204.leading α=
      UniformLanczos.Profile.ξ α := by
    unfold UniformLanczos.ActualRecursiveProfile20261204.leading
    ring
  rw [he]
  exact mul_pos (by norm_num) (phi_derivative_positive h.1 h.2)

end UniformLanczos.ActualProfilePhiDerivative20261204
#print axioms UniformLanczos.ActualProfilePhiDerivative20261204.phi_integrand_derivative
#print axioms UniformLanczos.ActualProfilePhiDerivative20261204.phi_hasDerivAt
#print axioms UniformLanczos.ActualProfilePhiDerivative20261204.phi_derivative_positive
#print axioms UniformLanczos.ActualProfilePhiDerivative20261204.recursive_denominator_positive
