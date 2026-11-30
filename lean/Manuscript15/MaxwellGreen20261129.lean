import Manuscript15.ContinuousMaxwellGraph20261128
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff ComplexConjugate
namespace Manuscript15.MaxwellGreen20261129
open Manuscript15.ContinuousMaxwellGraph20261128

def component (j : Fin 3) : Vec →L[ℝ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℂ) j : Vec →L[ℂ] ℂ).restrictScalars ℝ

def conjComponent (j : Fin 3) : Vec →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (component j)

def basis (i : Fin 3) : Point := PiLp.single 2 i (1:ℝ)

def partialComponent (f : Point → Vec) (i j : Fin 3) (x : Point) : ℂ :=
  (fderiv ℝ f x (basis i)) j

theorem partial_cont (f : Point → Vec) (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    Continuous (partialComponent f i j) := by
  have h := hf.continuous_fderiv (by simp)
  unfold partialComponent
  fun_prop

theorem partial_compact (f : Point → Vec) (hc : HasCompactSupport f) (i j : Fin 3) :
    HasCompactSupport (partialComponent f i j) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  exact (support_fderiv_subset ℝ (f := f)) (show x ∈ Function.support (fderiv ℝ f) from by
    intro he
    exact hx (by simp [partialComponent,he]))

theorem component_integrable_product (f g : Point → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (i j k : Fin 3) :
    Integrable (fun x => conj (partialComponent f i j x) * g x k) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (Complex.conjCLE.continuous.comp (partial_cont f hf i j)).mul
      ((component k).continuous.comp hg.continuous)
  · exact HasCompactSupport.mul_left (hc.comp_left (show component k 0 = 0 by simp))

theorem component_integrable_product_right (f g : Point → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport f) (i j k : Fin 3) :
    Integrable (fun x => conj (f x j) * partialComponent g i k x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((conjComponent j).continuous.comp hf.continuous).mul (partial_cont g hg i k)
  · exact HasCompactSupport.mul_right (hc.comp_left (show conjComponent j 0 = 0 by simp))

set_option maxHeartbeats 4000000 in
theorem component_ibp (f g : Point → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (i j k : Fin 3) :
    (∫ x, conj (f x j)*partialComponent g i k x) =
      -(∫ x, conj (partialComponent f i j x)*g x k) := by
  let F : Point → ℂ := fun x => conjComponent j (f x)
  let G : Point → ℂ := fun x => component k (g x)
  have hF (x : Point) : HasFDerivAt F ((conjComponent j).comp (fderiv ℝ f x)) x :=
    (conjComponent j).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
  have hG (x : Point) : HasFDerivAt G ((component k).comp (fderiv ℝ g x)) x :=
    (component k).hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
  have hFG : Integrable (fun x => F x * G x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((conjComponent j).continuous.comp hf.continuous).mul
        ((component k).continuous.comp hg.continuous)
    · exact HasCompactSupport.mul_left (hgc.comp_left (show component k 0 = 0 by simp))
  have h := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Point)) (v := basis i) (B := ContinuousLinearMap.mul ℝ ℂ)
    (component_integrable_product f g hf hg hgc i j k)
    (component_integrable_product_right f g hf hg hfc i j k) hFG
    (fun x _ => hF x) (fun x _ => hG x)
  exact h

private theorem integral_three_differences
    (a b c d e f : Point → ℂ) (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) (he : Integrable e) (hf : Integrable f) :
    (∫ x, (a x - b x) + (c x - d x) + (e x - f x)) =
      ((∫ x, a x) - (∫ x, b x)) + ((∫ x, c x) - (∫ x, d x)) +
        ((∫ x, e x) - (∫ x, f x)) := by
  have h₁ := integral_add ((ha.sub hb).add (hc.sub hd)) (he.sub hf)
  have h₂ := integral_add (ha.sub hb) (hc.sub hd)
  have h₃ := integral_sub ha hb
  have h₄ := integral_sub hc hd
  have h₅ := integral_sub he hf
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ h₃ h₄ h₅
  rw [h₂, h₃, h₄, h₅] at h₁
  exact h₁

theorem curl_inner_integral (f g : Point → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, inner ℂ (curl f x) (g x)) =
      ((∫ x, conj (partialComponent f 1 2 x)*g x 0) - (∫ x, conj (partialComponent f 2 1 x)*g x 0)) +
      ((∫ x, conj (partialComponent f 2 0 x)*g x 1) - (∫ x, conj (partialComponent f 0 2 x)*g x 1)) +
      ((∫ x, conj (partialComponent f 0 1 x)*g x 2) - (∫ x, conj (partialComponent f 1 0 x)*g x 2)) := by
  have h := component_integrable_product f g hf hg hc
  have hfun (x : Point) : inner ℂ (curl f x) (g x) =
      (conj (partialComponent f 1 2 x)*g x 0 - conj (partialComponent f 2 1 x)*g x 0) +
      (conj (partialComponent f 2 0 x)*g x 1 - conj (partialComponent f 0 2 x)*g x 1) +
      (conj (partialComponent f 0 1 x)*g x 2 - conj (partialComponent f 1 0 x)*g x 2) := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,curl,partialComponent,basis,map_sub]
    <;> ring
  simp_rw [hfun]
  exact integral_three_differences _ _ _ _ _ _ (h 1 2 0) (h 2 1 0)
    (h 2 0 1) (h 0 2 1) (h 0 1 2) (h 1 0 2)

theorem inner_curl_integral (f g : Point → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport f) :
    (∫ x, inner ℂ (f x) (curl g x)) =
      ((∫ x, conj (f x 0)*partialComponent g 1 2 x) - (∫ x, conj (f x 0)*partialComponent g 2 1 x)) +
      ((∫ x, conj (f x 1)*partialComponent g 2 0 x) - (∫ x, conj (f x 1)*partialComponent g 0 2 x)) +
      ((∫ x, conj (f x 2)*partialComponent g 0 1 x) - (∫ x, conj (f x 2)*partialComponent g 1 0 x)) := by
  have h := component_integrable_product_right f g hf hg hc
  have hfun (x : Point) : inner ℂ (f x) (curl g x) =
      (conj (f x 0)*partialComponent g 1 2 x - conj (f x 0)*partialComponent g 2 1 x) +
      (conj (f x 1)*partialComponent g 2 0 x - conj (f x 1)*partialComponent g 0 2 x) +
      (conj (f x 2)*partialComponent g 0 1 x - conj (f x 2)*partialComponent g 1 0 x) := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,curl,partialComponent,basis]
    <;> ring
  simp_rw [hfun]
  exact integral_three_differences _ _ _ _ _ _ (h 1 0 2) (h 2 0 1)
    (h 2 1 0) (h 0 1 2) (h 0 2 1) (h 1 2 0)

theorem smooth_curl_green (f g : Point → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ x, inner ℂ (curl f x) (g x)) = ∫ x, inner ℂ (f x) (curl g x) := by
  rw [curl_inner_integral f g hf hg hgc,inner_curl_integral f g hf hg hfc]
  simp_rw [component_ibp f g hf hg hfc hgc]
  ring

theorem restrict_integral_of_support (Ω : Set Point) (hΩ : MeasurableSet Ω)
    (f : Point → ℂ) (hf : Function.support f ⊆ Ω) :
    (∫ x, f x ∂((volume : Measure Point).restrict Ω)) = ∫ x, f x := by
  rw [← integral_indicator hΩ,Set.indicator_eq_self.2 hf]

theorem test_green (Ω : Set Point) (hΩ : MeasurableSet Ω) (φ ψ : CurlTest Ω) :
    inner ℂ (testCurl ψ) (testField φ) = inner ℂ (testField ψ) (testCurl φ) := by
  let μ : Measure Point := volume.restrict Ω
  have hleft : (∫ x, inner ℂ (testCurl ψ x) (testField φ x) ∂μ) =
      ∫ x, inner ℂ (curl ψ.f x) (φ.f x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ψ.curl_mem.coeFn_toLp,φ.field_mem.coeFn_toLp] with x hx hy
    change testCurl ψ x = curl ψ.f x at hx
    change testField φ x = φ.f x at hy
    rw [hx,hy]
  have hright : (∫ x, inner ℂ (testField ψ x) (testCurl φ x) ∂μ) =
      ∫ x, inner ℂ (ψ.f x) (curl φ.f x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ψ.field_mem.coeFn_toLp,φ.curl_mem.coeFn_toLp] with x hx hy
    change testField ψ x = ψ.f x at hx
    change testCurl φ x = curl φ.f x at hy
    rw [hx,hy]
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,hleft,hright]
  rw [restrict_integral_of_support Ω hΩ,restrict_integral_of_support Ω hΩ]
  · exact smooth_curl_green ψ.f φ.f ψ.smooth φ.smooth ψ.compact φ.compact
  · intro x hx
    apply ψ.support_inside
    apply subset_tsupport
    intro h
    exact hx (by simp [h])
  · intro x hx
    apply φ.support_inside
    apply subset_tsupport
    intro h
    exact hx (by simp [h])

theorem pec_le_weak (Ω : Set Point) (hΩ : MeasurableSet Ω) :
    pecGraph Ω ≤ weakCurlGraph Ω :=
  pec_le_weak_of_green Ω (test_green Ω hΩ)

theorem pec_curl_unique (Ω : Set Point) (hΩ : IsOpen Ω)
    (u v : pecGraph Ω) (h : graphField Ω u=graphField Ω v) :
    graphCurl Ω u=graphCurl Ω v := by
  let u' : weakCurlGraph Ω := ⟨u,pec_le_weak Ω hΩ.measurableSet u.property⟩
  let v' : weakCurlGraph Ω := ⟨v,pec_le_weak Ω hΩ.measurableSet v.property⟩
  exact weak_graph_curl_unique_on_open Ω hΩ u' v' h

end Manuscript15.MaxwellGreen20261129
#print axioms Manuscript15.MaxwellGreen20261129.partial_cont
#print axioms Manuscript15.MaxwellGreen20261129.partial_compact
#print axioms Manuscript15.MaxwellGreen20261129.component_integrable_product
#print axioms Manuscript15.MaxwellGreen20261129.component_integrable_product_right
#print axioms Manuscript15.MaxwellGreen20261129.component_ibp
#print axioms Manuscript15.MaxwellGreen20261129.curl_inner_integral
#print axioms Manuscript15.MaxwellGreen20261129.inner_curl_integral
#print axioms Manuscript15.MaxwellGreen20261129.smooth_curl_green
#print axioms Manuscript15.MaxwellGreen20261129.restrict_integral_of_support
#print axioms Manuscript15.MaxwellGreen20261129.test_green
#print axioms Manuscript15.MaxwellGreen20261129.pec_le_weak
#print axioms Manuscript15.MaxwellGreen20261129.pec_curl_unique
