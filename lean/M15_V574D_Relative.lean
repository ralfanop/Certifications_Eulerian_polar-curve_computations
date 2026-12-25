import M15_V574D_SignedEntire

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace
namespace M15.Jost522.Fredholm.Parametric.General
open M15.Fredholm

variable (base : Profile) (q : ℝ) (hq : 0 < q)
local notation "H" => Ltwo base.measure
local notation "P" => dilatedProfile base q hq
local notation "U" => generalFrequencyUnitary base q hq
local notation "A" => generalPhysicalOperator base q hq
local notation "D" => generalFrequencyDet base q hq

def generalPhysicalRadial : H →L[ℂ] H := physicalPullback base q hq (outgoingRadial P)

theorem generalPhysicalRadial_intertwines (f : H) :
    outgoingRadial P (U f) = U (generalPhysicalRadial base q hq f) := by
  rw [generalPhysicalRadial,physicalPullback_apply,(U).apply_symm_apply]

theorem generalPhysicalRadial_nuclear : Nuclear (generalPhysicalRadial base q hq) :=
  nuclear_unitary_pullback U _ _ (outgoingRadial_nuclear P) (generalPhysicalRadial_intertwines base q hq)

theorem generalFrequencyOperator_difference :
    generalFrequencyOperator base q hq 1 0 - generalFrequencyOperator base q hq 1 1 = (P).G*(P).Wop := by
  unfold generalFrequencyOperator
  simp only [couplingOp_eq,Complex.ofReal_one,one_mul,zero_mul,mul_one,zero_smul,sub_zero,one_smul]
  rw [mul_sub]
  abel

theorem generalPhysicalRadial_equation :
    (1+A 1 0)*generalPhysicalRadial base q hq = A 1 0-A 1 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply (U).injective
  rw [mul_apply,sub_apply,map_sub,← generalFrequencyUnitary_intertwines,← generalFrequencyUnitary_intertwines,
    ← sub_apply,generalFrequencyOperator_difference]
  change U (generalPhysicalPencil base q hq 1 0 (generalPhysicalRadial base q hq f)) = _
  rw [← generalPhysicalPencil_intertwines,← generalPhysicalRadial_intertwines,← mul_apply,outgoingPencil_zero,outgoingRadial_eq]

theorem generalPhysicalRadial_det {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    M15.Fredholm.det (generalFrequencyBasis base q hq e) (outgoingRadial P) σ z =
      M15.Fredholm.det e (generalPhysicalRadial base q hq) σ z := by
  unfold M15.Fredholm.det logDet
  congr 1
  apply tsum_congr
  intro n
  unfold ell
  rw [show tr (generalFrequencyBasis base q hq e) ((outgoingRadial P)^n) =
      tr e ((generalPhysicalRadial base q hq)^n) from
    unitary_trace_power U e _ _ (generalPhysicalRadial_intertwines base q hq) n]

theorem generalPhysicalRadial_relative_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) :
    (fun z => D σ z / D σ 0) =ᶠ[𝓝 0] M15.Fredholm.det e (generalPhysicalRadial base q hq) σ := by
  filter_upwards [concrete_det_relative_germ P (generalFrequencyBasis base q hq e) σ] with z hz
  exact hz.trans (generalPhysicalRadial_det base q hq e σ z)

variable (r : ℝ) (hr : r ≠ 0)

def signedPhysicalRadial : H →L[ℂ] H :=
  if hp : 0 < r then generalPhysicalRadial base r hp
  else lpConjugateOp base (generalPhysicalRadial base (-r) (neg_frequency_pos r hr hp))

theorem lpConjugateOp_sub (B C : H →L[ℂ] H) :
    lpConjugateOp base (B-C) = lpConjugateOp base B - lpConjugateOp base C := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [lpConjugateOp_apply,sub_apply,map_sub]

theorem lpConjugateOp_nuclear (B : H →L[ℂ] H) (hB : Nuclear B) :
    Nuclear (lpConjugateOp base B) := by
  obtain ⟨u,v,hu,hv,hs⟩ := hB
  refine ⟨fun j => lpConjugation base (u j),fun j => lpConjugation base (v j),?_,?_,?_⟩
  · simpa only [lpConjugation_norm] using hu
  · simpa only [lpConjugation_norm] using hv
  · exact lpConjugateOp_presentation base B u v hs

theorem signedPhysicalRadial_nuclear : Nuclear (signedPhysicalRadial base r hr) := by
  unfold signedPhysicalRadial
  split
  · exact generalPhysicalRadial_nuclear base _ _
  · exact lpConjugateOp_nuclear base _ (generalPhysicalRadial_nuclear base _ _)

theorem signedPhysicalRadial_equation :
    (1+signedPhysicalOperator base r hr 1 0)*signedPhysicalRadial base r hr =
      signedPhysicalOperator base r hr 1 0-signedPhysicalOperator base r hr 1 1 := by
  by_cases hp : 0 < r
  · simpa only [signedPhysicalRadial,dif_pos hp,signedPhysicalOperator_pos base r hp] using
      generalPhysicalRadial_equation base r hp
  · have hn := neg_frequency_pos r hr hp
    have h0 : signedPhysicalOperator base r hr 1 0 =
        lpConjugateOp base (generalPhysicalOperator base (-r) hn 1 0) := by
      simpa only [neg_neg,map_zero,signedPhysicalOperator_pos base (-r) hn] using
        signedPhysicalOperator_neg_eq base (-r) hn.ne' 1 0
    have h1 : signedPhysicalOperator base r hr 1 1 =
        lpConjugateOp base (generalPhysicalOperator base (-r) hn 1 1) := by
      simpa only [neg_neg,map_one,signedPhysicalOperator_pos base (-r) hn] using
        signedPhysicalOperator_neg_eq base (-r) hn.ne' 1 1
    rw [h0,h1,signedPhysicalRadial,dif_neg hp,← lpConjugateOp_one base,← lpConjugateOp_add,
      ← lpConjugateOp_mul,← lpConjugateOp_sub,generalPhysicalRadial_equation]

theorem lpConjugateOp_relative_det {ι : Type*} (e : HilbertBasis ι ℂ H) (B : H →L[ℂ] H)
    (hB : Nuclear B) (σ : ℝ) (z : ℂ) :
    M15.Fredholm.det e (lpConjugateOp base B) σ z = conj (M15.Fredholm.det e B σ (conj z)) := by
  unfold M15.Fredholm.det logDet
  rw [← Complex.exp_conj,Complex.conj_tsum]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [ell,hn]
  · unfold ell
    simp only [if_neg hn,map_mul,map_div₀,map_neg,map_pow,map_natCast,Complex.conj_ofReal,starRingEnd_apply,star_star]
    rw [← lpConjugateOp_power]
    have h : Nuclear (B^n) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hB.power m
    rw [lpConjugateOp_trace base e _ h]
    simp [Complex.star_def]

theorem signedPhysicalRadial_relative_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) :
    (fun z => signedDet base r hr σ z / signedDet base r hr σ 0) =ᶠ[𝓝 0]
      M15.Fredholm.det e (signedPhysicalRadial base r hr) σ := by
  by_cases hp : 0 < r
  · filter_upwards [generalPhysicalRadial_relative_germ base r hp e σ] with z hz
    simpa only [signedPhysicalRadial,signedDet,dif_pos hp] using hz
  · have hn := neg_frequency_pos r hr hp
    have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using Complex.continuous_conj.continuousAt.tendsto (x := (0:ℂ))
    filter_upwards [(generalPhysicalRadial_relative_germ base (-r) hn e σ).comp_tendsto hc] with z hz
    simp only [signedDet,signedPhysicalRadial,dif_neg hp,map_zero,
      lpConjugateOp_relative_det base e _ (generalPhysicalRadial_nuclear base (-r) hn),← map_div₀]
    exact congrArg conj hz

theorem signedRelative_wronskian_germ {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (x : ℝ) :
    (fun z => signedWronskian base r hr σ z x / signedWronskian base r hr σ 0 x) =ᶠ[𝓝 0]
      M15.Fredholm.det e (signedPhysicalRadial base r hr) σ := by
  filter_upwards [signedPhysicalRadial_relative_germ base r hr e σ] with z hz
  rw [signed_relative_wronskian]
  exact hz

theorem signedRelative_wronskian_unique_entire {ι : Type*} (e : HilbertBasis ι ℂ H)
    (σ : ℝ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hg : F =ᶠ[𝓝 0] M15.Fredholm.det e (signedPhysicalRadial base r hr) σ) (z : ℂ) (x : ℝ) :
    F z = signedWronskian base r hr σ z x / signedWronskian base r hr σ 0 x := by
  have hD : Differentiable ℂ (fun w => signedDet base r hr σ w / signedDet base r hr σ 0) :=
    (signedDet_entire base r hr σ).div_const _
  have h := (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hD.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.trans (signedPhysicalRadial_relative_germ base r hr e σ).symm)
  rw [signed_relative_wronskian]
  exact congrFun h z

end M15.Jost522.Fredholm.Parametric.General
