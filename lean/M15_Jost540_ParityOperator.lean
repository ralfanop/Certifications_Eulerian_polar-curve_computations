import M15_Jost540_ComplexGraphBounds
import M15_Jost540_FullLineODE

/-! Reflection and even/odd sectors of the concrete Hamiltonian on the
true complex Sobolev domain. Reflection is an actual L² isometry. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace M15.ClosedForm

def reflection : HC →ₗᵢ[ℂ] HC :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x)
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem reflection_ae (f : HC) : reflection f =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem reflection_involutive (f : HC) : reflection (reflection f) = f := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (reflection_ae f)
  filter_upwards [reflection_ae (reflection f),h] with x hx hy
  rw [hx]
  simpa [Function.comp_def] using hy

theorem reflection_norm (f : HC) : ‖reflection f‖ = ‖f‖ := reflection.norm_map f

theorem reflection_inner (f g : HC) : ⟪reflection f,reflection g⟫_ℂ = ⟪f,g⟫_ℂ :=
  reflection.inner_map_map f g

theorem reflection_inner_swap (f g : HC) : ⟪reflection f,g⟫_ℂ = ⟪f,reflection g⟫_ℂ := by
  rw [← reflection_inner f (reflection g),reflection_involutive]

theorem reflect_integral (g : ℝ → ℂ) (f : HC) :
    (∫ x, g x*reflection f x) = ∫ x, g (-x)*f x := by
  calc
    _ = ∫ x, g x*f (-x) := integral_congr_ae ((reflection_ae f).mono fun x hx => by rw [hx])
    _ = ∫ x, g (-x)*f x := by
      simpa using integral_neg_eq_self (fun x => g (-x)*f x) volume

theorem weakC_reflection {f df : HC} (h : WeakDerivativeC f df) :
    WeakDerivativeC (reflection f) (-reflection df) := by
  rw [weakDerivativeC_iff_distribution] at h ⊢
  intro g hg hs
  let G := fun x => g (-x)
  have hG : ContDiff ℝ ∞ G := hg.comp contDiff_id.neg
  have hGs : HasCompactSupport G := hs.comp_homeomorph (Homeomorph.neg ℝ)
  have hd (x : ℝ) : deriv G x = -deriv g (-x) := by
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1:ℝ) x := (hasDerivAt_id x).neg
    have hh := ((hg.differentiable (by simp) (-x)).hasDerivAt).scomp x hneg
    simpa [G,Function.comp_def] using hh.deriv
  have he := h G hG hGs
  simp only [hd,G] at he
  have h1 : (∫ x, g x * (-reflection df) x) = -(∫ x, g (-x)*df x) := by
    rw [← reflect_integral,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (reflection df)] with x hx
    rw [Pi.neg_apply] at hx
    rw [hx,mul_neg]
  rw [h1,reflect_integral]
  have h2 : (∫ x, -deriv g (-x)*f x) = -(∫ x, deriv g (-x)*f x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => neg_mul _ _
  rw [h2] at he
  linear_combination -he

theorem weakC_neg {f df : HC} (h : WeakDerivativeC f df) :
    WeakDerivativeC (-f) (-df) := by
  simpa using weakDerivativeC_smul (-1) h

theorem weakC_reflection_second {f df ddf : HC} (hfd : WeakDerivativeC f df)
    (hdd : WeakDerivativeC df ddf) :
    WeakDerivativeC (reflection f) (-reflection df) ∧
      WeakDerivativeC (-reflection df) (reflection ddf) := by
  exact ⟨weakC_reflection hfd,by simpa using weakC_neg (weakC_reflection hdd)⟩

theorem reflection_H2 {f : HC} (hf : f ∈ SobolevH2C) : reflection f ∈ SobolevH2C := by
  obtain ⟨df,ddf,hfd,hdd⟩ := hf
  exact ⟨-reflection df,reflection ddf,weakC_reflection_second hfd hdd⟩

theorem reflection_H2_iff (f : HC) : reflection f ∈ SobolevH2C ↔ f ∈ SobolevH2C := by
  exact ⟨fun h => reflection_involutive f ▸ reflection_H2 h, reflection_H2⟩

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

theorem reflection_multiplier (he : (∀ x : ℝ, V (-x) = V x)) (f : HC) :
    reflection (multiplierC V C hV hC f) = multiplierC V C hV hC (reflection f) := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (multiplierC_ae V C hV hC f)
  filter_upwards [reflection_ae (multiplierC V C hV hC f),h,
    multiplierC_ae V C hV hC (reflection f),reflection_ae f] with x hx hy hz hw
  simp only [Function.comp_def] at hy
  rw [hx,hy,hz,hw,he]

def reflectDomain (u : (schrodingerC V C hV hC).domain) : (schrodingerC V C hV hC).domain :=
  ⟨reflection u.val,by
    change reflection u.val ∈ ((schrodingerC V C hV hC).domain : Set HC)
    rw [schrodingerC_domain_H2,reflection_H2_iff,← schrodingerC_domain_H2 V C hV hC]
    exact u.property⟩

theorem reflectDomain_val (u : (schrodingerC V C hV hC).domain) :
    (reflectDomain V C hV hC u).val = reflection u.val := rfl

theorem reflection_schrodingerC (he : (∀ x : ℝ, V (-x) = V x)) (u : (schrodingerC V C hV hC).domain) :
    schrodingerC V C hV hC (reflectDomain V C hV hC u) =
      reflection (schrodingerC V C hV hC u) := by
  obtain ⟨df,ddf,hfd,hdd⟩ : u.val ∈ SobolevH2C := by
    rw [← schrodingerC_domain_H2 V C hV hC]
    exact u.property
  obtain ⟨hr,hrr⟩ := weakC_reflection_second hfd hdd
  rw [schrodingerC_weak_action V C hV hC u df ddf hfd hdd,
    schrodingerC_weak_action V C hV hC (reflectDomain V C hV hC u) (-reflection df)
      (reflection ddf) hr hrr,reflectDomain_val,map_add,map_neg,reflection_multiplier V C hV hC he]

def evenPart (f : HC) : HC := (1/2:ℂ) • (f+reflection f)
def oddPart (f : HC) : HC := (1/2:ℂ) • (f-reflection f)

theorem reflection_evenPart (f : HC) : reflection (evenPart f) = evenPart f := by
  simp [evenPart,map_add,reflection_involutive,add_comm]

theorem reflection_oddPart (f : HC) : reflection (oddPart f) = -oddPart f := by
  rw [oddPart,map_smul,map_sub,reflection_involutive,← smul_neg,neg_sub]

theorem even_odd_sum (f : HC) : evenPart f+oddPart f = f := by
  unfold evenPart oddPart
  rw [← smul_add]
  have h : f+reflection f+(f-reflection f) = (2:ℂ) • f := by
    rw [two_smul]
    abel
  rw [h,smul_smul]
  norm_num

theorem even_odd_orthogonal (f g : HC) : ⟪evenPart f,oddPart g⟫_ℂ = 0 := by
  have hh := reflection_inner (evenPart f) (oddPart g)
  rw [reflection_evenPart,reflection_oddPart,inner_neg_right] at hh
  linear_combination -hh/2

theorem even_odd_norm (f : HC) : ‖f‖^2 = ‖evenPart f‖^2 + ‖oddPart f‖^2 := by
  conv_lhs => rw [← even_odd_sum f]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (𝕜 := ℂ) (evenPart f) (oddPart f) (even_odd_orthogonal f f)

theorem evenPart_domain (u : (schrodingerC V C hV hC).domain) :
    evenPart u.val ∈ (schrodingerC V C hV hC).domain :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ u.property (reflectDomain V C hV hC u).property)

theorem oddPart_domain (u : (schrodingerC V C hV hC).domain) :
    oddPart u.val ∈ (schrodingerC V C hV hC).domain :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ u.property (reflectDomain V C hV hC u).property)

theorem schrodingerC_evenPart (he : (∀ x : ℝ, V (-x) = V x)) (u : (schrodingerC V C hV hC).domain) :
    schrodingerC V C hV hC ⟨evenPart u.val,evenPart_domain V C hV hC u⟩ =
      evenPart (schrodingerC V C hV hC u) := by
  have hs : (⟨evenPart u.val,evenPart_domain V C hV hC u⟩ : (schrodingerC V C hV hC).domain) =
    (1/2:ℂ) • (u+reflectDomain V C hV hC u) := rfl
  rw [hs,LinearPMap.map_smul,LinearPMap.map_add,reflection_schrodingerC V C hV hC he]
  rfl

theorem schrodingerC_oddPart (he : (∀ x : ℝ, V (-x) = V x)) (u : (schrodingerC V C hV hC).domain) :
    schrodingerC V C hV hC ⟨oddPart u.val,oddPart_domain V C hV hC u⟩ =
      oddPart (schrodingerC V C hV hC u) := by
  have hs : (⟨oddPart u.val,oddPart_domain V C hV hC u⟩ : (schrodingerC V C hV hC).domain) =
    (1/2:ℂ) • (u-reflectDomain V C hV hC u) := rfl
  rw [hs,LinearPMap.map_smul,LinearPMap.map_sub,reflection_schrodingerC V C hV hC he]
  rfl

end M15.ClosedForm

namespace M15.Jost522.Fredholm.Eulerian
open M15.ClosedForm

theorem boundedPotential_even (c : ℝ) : ∀ x : ℝ, boundedPotential c (-x) = boundedPotential c x := by
  intro x
  simp [boundedPotential,W_even,v,radialV,r_even,q_even]

theorem eulerianSchrodingerC_reflection (c : ℝ) (u : (eulerianSchrodingerC c).domain) :
  ∃ z : (eulerianSchrodingerC c).domain, z.val = reflection u.val ∧
      eulerianSchrodingerC c z = reflection (eulerianSchrodingerC c u) :=
  ⟨reflectDomain _ _ _ _ u,rfl,reflection_schrodingerC _ _ _ _ (boundedPotential_even c) u⟩

end M15.Jost522.Fredholm.Eulerian
