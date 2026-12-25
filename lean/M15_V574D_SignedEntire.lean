import M15_V574D_SignedTrace
import M15_V574D_SignedBoundary

noncomputable section
set_option maxHeartbeats 1300000
open Filter Topology MeasureTheory ContinuousLinearMap Set
open scoped ComplexConjugate InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm

theorem holomorphic_reflection_deriv {F : ℂ → ℂ} {d x : ℂ}
    (h : HasDerivAt F d (conj x)) :
    HasDerivAt (fun y => conj (F (conj y))) (conj d) x := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] x) (𝓝[≠] conj x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (a := x) (s := ({x}ᶜ : Set ℂ))] with y hy
    simp only [mem_compl_iff,mem_singleton_iff] at hy ⊢
    intro he
    exact hy ((starRingEnd ℂ).injective he)
  have ht := Complex.continuous_conj.continuousAt.tendsto.comp (h.comp hc)
  convert ht using 1
  funext y
  simp [slope,Function.comp_def,smul_eq_mul]

theorem holomorphic_reflection {F : ℂ → ℂ} (h : Differentiable ℂ F) :
    Differentiable ℂ (fun z => conj (F (conj z))) :=
  fun z => (holomorphic_reflection_deriv (h (conj z)).hasDerivAt).differentiableAt

variable (base : Profile) (q : ℝ) (hq : q ≠ 0)
local notation "H" => Ltwo base.measure

def signedScaledDet (σ : ℝ) (z t : ℂ) : ℂ :=
  if hp : 0 < q then scaledMinorDet (dilatedProfile base q hp) σ z t
  else conj (scaledMinorDet (dilatedProfile base (-q) (neg_frequency_pos q hq hp)) σ (conj z) (conj t))

theorem signedScaledDet_entire (σ : ℝ) (z : ℂ) :
    Differentiable ℂ (signedScaledDet base q hq σ z) := by
  by_cases hp : 0 < q
  · rw [show signedScaledDet base q hq σ z = scaledMinorDet (dilatedProfile base q hp) σ z from
      funext fun t => by simp only [signedScaledDet,dif_pos hp]]
    exact scaledMinorDet_entire (dilatedProfile base q hp) σ z
  · rw [show signedScaledDet base q hq σ z = fun t => conj (scaledMinorDet (dilatedProfile base (-q) (neg_frequency_pos q hq hp)) σ (conj z) (conj t)) from
      funext fun t => by simp only [signedScaledDet,dif_neg hp]]
    exact holomorphic_reflection (scaledMinorDet_entire (dilatedProfile base (-q) (neg_frequency_pos q hq hp)) σ (conj z))

theorem signedDet_entire (σ : ℝ) :
    Differentiable ℂ (signedDet base q hq σ) := by
  by_cases hp : 0 < q
  · rw [show signedDet base q hq σ = generalFrequencyDet base q hp σ from funext fun z => by simp only [signedDet,dif_pos hp]]
    exact generalFrequencyDet_entire base q hp σ
  · rw [show signedDet base q hq σ = fun z => conj (generalFrequencyDet base (-q) (neg_frequency_pos q hq hp) σ (conj z)) from
      funext fun t => by simp only [signedDet,dif_neg hp]]
    exact holomorphic_reflection (generalFrequencyDet_entire base (-q) (neg_frequency_pos q hq hp) σ)

theorem signedScaledDet_one (σ : ℝ) (z : ℂ) : signedScaledDet base q hq σ z 1 = signedDet base q hq σ z := by
  by_cases hp : 0 < q
  · simp only [signedScaledDet,signedDet,dif_pos hp,scaledMinorDet_one,generalFrequencyDet]
  · simp only [signedScaledDet,signedDet,dif_neg hp,map_one,scaledMinorDet_one,generalFrequencyDet]

theorem signedPhysicalDet_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    (fun t => absoluteDet e (-(t • signedPhysicalOperator base q hq σ z))) =ᶠ[𝓝 0]
      signedScaledDet base q hq σ z := by
  by_cases hp : 0 < q
  · filter_upwards [generalPhysicalDet_germ base q hp e σ z] with t ht
    simpa only [signedPhysicalOperator_pos base q hp,signedScaledDet,dif_pos hp] using ht
  · have hn := neg_frequency_pos q hq hp
    have hh := generalPhysicalDet_germ base (-q) hn e σ (conj z)
    have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using Complex.continuous_conj.continuousAt.tendsto (x := (0:ℂ))
    filter_upwards [hh.comp_tendsto hconj] with t ht
    have h := signedPhysical_trace_log_neg base e (-q) hn.ne' σ z t
    have he : absoluteDet e (-(t • signedPhysicalOperator base q hq σ z)) =
        conj (absoluteDet e (-((conj t) • generalPhysicalOperator base (-q) hn σ (conj z)))) := by
      simpa only [neg_neg,signedPhysicalOperator_pos base (-q) hn] using h
    rw [he]
    simpa only [Function.comp_apply,signedScaledDet,dif_neg hp] using congrArg conj ht

theorem signedPhysicalDet_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t => absoluteDet e (-(t • signedPhysicalOperator base q hq σ z))) :
    F = signedScaledDet base q hq σ z := by
  exact (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    ((signedScaledDet_entire base q hq σ z).differentiableOn.analyticOnNhd isOpen_univ)
    (hg.trans (signedPhysicalDet_germ base q hq e σ z))

theorem signedPhysicalDet_wronskian {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] fun t => absoluteDet e (-(t • signedPhysicalOperator base q hq σ z))) (x : ℝ) :
    signedWronskian base q hq σ z x = 2*Complex.I*(q:ℂ)*F 1 := by
  rw [signedPhysicalDet_unique_entire base q hq e σ z F hF hg,signedScaledDet_one,signedWronskian_identity]

theorem signed_relative_wronskian (σ : ℝ) (z : ℂ) (x : ℝ) :
    signedWronskian base q hq σ z x / signedWronskian base q hq σ 0 x =
      signedDet base q hq σ z / signedDet base q hq σ 0 := by
  rw [signedWronskian_identity,signedWronskian_identity]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  exact mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn)

end M15.Jost522.Fredholm.Parametric.General

namespace M15.Normalized
open M15.Jost522.Fredholm M15.Jost522.Fredholm.Parametric M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm
local notation "P" n => Generator.scatteringProfile (normalizedGenerator n)

theorem normalized_signed_wronskian (n : ℕ) (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) (x : ℝ) :
    signedWronskian (P n) q hq σ z x = 2*Complex.I*(q:ℂ)*
      (1+∑' j : ℕ, signedMinorTerm (P n) q σ z j) :=
  signedWronskian_full_minors (P n) q hq σ z x

theorem normalized_signed_nuclear (n : ℕ) (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    Nuclear (signedPhysicalOperator (P n) q hq σ z) :=
  signedPhysicalOperator_nuclear (P n) q hq σ z

theorem normalized_signed_pencil_regular (n : ℕ) (q : ℝ) (hq : q ≠ 0) (σ d : ℝ) :
    IsUnit (1+signedPhysicalOperator (P n) q hq σ (d:ℂ)) :=
  signedPhysicalPencil_real_unit (P n) q hq σ d

theorem normalized_signed_transmission (n : ℕ) (q : ℝ) (hq : q ≠ 0) (σ d x : ℝ) :
    signedTransmission (P n) q hq σ d = 2*Complex.I*(q:ℂ)/signedWronskian (P n) q hq σ (d:ℂ) x :=
  signedTransmission_wronskian (P n) q hq σ d x

end M15.Normalized
