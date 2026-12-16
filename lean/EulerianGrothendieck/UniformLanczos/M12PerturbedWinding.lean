import UniformLanczos.M12CutoffCFCTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option maxHeartbeats 16000000
noncomputable section
open Set MeasureTheory Complex
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.M12PerturbedWinding

/-- Transport the actual normalized winding using the principal logarithm
of the ratio of the two denominators. No new winding axiom is used. -/
theorem nearby_pole_winding (γ : ℝ → ℂ) (x y : ℂ)
    (hγ : ContDiff ℝ 1 γ) (hclose : γ 0 = γ 1)
    (hnear : ∀ v ∈ Icc (0:ℝ) 1, ‖x-y‖ < ‖γ v-x‖) :
    contourNorm * (∫ v in (0:ℝ)..1, (γ v-y)⁻¹*deriv γ v) =
    contourNorm * (∫ v in (0:ℝ)..1, (γ v-x)⁻¹*deriv γ v) := by
  have hx (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : γ v-x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact ne_of_gt ((norm_nonneg (x-y)).trans_lt (hnear v hv))
  have hy (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : γ v-y ≠ 0 := by
    intro he
    have e : γ v = y := sub_eq_zero.mp he
    have h := hnear v hv
    rw [e,norm_sub_rev] at h
    exact (lt_irrefl _) h
  let F : ℝ → ℂ := fun v => Complex.log ((γ v-y)/(γ v-x))
  have hdiff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hder (v : ℝ) (hv : v ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F (((γ v-y)⁻¹-(γ v-x)⁻¹)*deriv γ v) v := by
    have hv' : v ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv
    have hratio : (γ v-y)/(γ v-x) ∈ Complex.slitPlane := by
      have hn : ‖(x-y)/(γ v-x)‖ < 1 := by
        rw [norm_div]
        exact (div_lt_iff₀ (norm_pos_iff.mpr (hx v hv'))).2 (by simpa using hnear v hv')
      have he : (γ v-y)/(γ v-x) = 1+(x-y)/(γ v-x) := by
        field_simp [hx v hv'] <;> ring
      rw [he]
      exact Complex.mem_slitPlane_of_norm_lt_one hn
    have hd := (((hdiff v).hasDerivAt.sub_const y).fun_div
      ((hdiff v).hasDerivAt.sub_const x) (hx v hv')).clog_real hratio
    convert hd using 1
    field_simp [hx v hv',hy v hv'] <;> ring
  have hi (w : ℂ) (hw : ∀ v∈Icc (0:ℝ) 1, γ v-w ≠ 0) :
      IntervalIntegrable (fun v => (γ v-w)⁻¹*deriv γ v) volume 0 1 :=
    (((hγ.continuous.sub continuous_const).continuousOn.inv₀ hw).mul
      hγ.continuous_deriv_one.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hEq : (fun v => ((γ v-y)⁻¹-(γ v-x)⁻¹)*deriv γ v) =
      (fun v => (γ v-y)⁻¹*deriv γ v-(γ v-x)⁻¹*deriv γ v) := by
    funext v
    ring
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (by rw [hEq]; exact (hi y hy).sub (hi x hx))
  have hF : F 1 = F 0 := by dsimp [F]; rw [hclose]
  rw [hF,sub_self,hEq,intervalIntegral.integral_sub (hi y hy) (hi x hx)] at hz
  rw [eq_of_sub_eq_zero hz]

/-- One uniform positive distance works for every point of the frozen band
and every point of the actual compact contour. -/
theorem compact_band_gap (γ : ℝ → ℂ) (β : ℝ) (hβ : 0≤β)
    (hγ : Continuous γ)
    (ha : ∀ v∈Icc (0:ℝ) 1, ∀ x∈Icc (-2*β) (2*β), γ v ≠ (x:ℂ)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ v∈Icc (0:ℝ) 1, ∀ x∈Icc (-2*β) (2*β),
      ε ≤ ‖γ v-(x:ℂ)‖ := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-2*β) (2*β)
  let g : ℝ × ℝ → ℝ := fun p => ‖γ p.1-(p.2:ℂ)‖
  have hc : Continuous g := ((hγ.comp continuous_fst).sub
    (Complex.continuous_ofReal.comp continuous_snd)).norm
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(0,0),⟨⟨by norm_num,by norm_num⟩,
    ⟨by linarith,by linarith⟩⟩⟩
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hn hc.continuousOn
  refine ⟨g p, norm_pos_iff.mpr (sub_ne_zero.mpr (ha p.1 hp.1 p.2 hp.2)), ?_⟩
  intro v hv x hx
  exact hmin (show (v,x) ∈ K from ⟨hv,hx⟩)

/-- Extend the winding on the original real interval to a single enlarged
interval, using the nearest point in the original interval. -/
theorem enlarged_band_winding (γ : ℝ → ℂ) (β : ℝ) (hβ : 0≤β)
    (hγ : ContDiff ℝ 1 γ) (hclose : γ 0=γ 1)
    (ha : ∀ v∈Icc (0:ℝ) 1, ∀ x∈Icc (-2*β) (2*β), γ v≠(x:ℂ))
    (hw : ∀ x∈Icc (-2*β) (2*β),
      contourNorm*(∫ v in (0:ℝ)..1,(γ v-(x:ℂ))⁻¹*deriv γ v)=1) :
    ∃ ε : ℝ, 0<ε ∧ ∀ y∈Icc (-2*β-ε) (2*β+ε),
      (∀ v∈Icc (0:ℝ) 1, γ v≠(y:ℂ)) ∧
      contourNorm*(∫ v in (0:ℝ)..1,(γ v-(y:ℂ))⁻¹*deriv γ v)=1 := by
  obtain ⟨d,hd,hgap⟩ := compact_band_gap γ β hβ hγ.continuous ha
  refine ⟨d/2,by positivity,?_⟩
  intro y hy
  let x : ℝ := max (-2*β) (min (2*β) y)
  have hx : x ∈ Icc (-2*β) (2*β) := ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩
  have hxy : |x-y|≤d/2 := by
    dsimp [x]
    rcases le_total y (2*β) with h|h
    · rw [min_eq_right h]
      rcases le_total (-2*β) y with h'|h'
      · rw [max_eq_right h',sub_self,abs_zero]; positivity
      · rw [max_eq_left h',abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [hy.1]
    · rw [min_eq_left h,max_eq_right (by linarith : -2*β≤2*β),
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hy.2]
  have hnear (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      ‖(x:ℂ)-(y:ℂ)‖ < ‖γ v-(x:ℂ)‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hxy.trans_lt ((by linarith : d/2<d).trans_le (hgap v hv x hx))
  refine ⟨?_,(nearby_pole_winding γ (x:ℂ) (y:ℂ) hγ hclose hnear).trans (hw x hx)⟩
  intro v hv he
  have hh := hnear v hv
  rw [he,norm_sub_rev] at hh
  exact (lt_irrefl _) hh

end UniformLanczos.M12PerturbedWinding
#print axioms UniformLanczos.M12PerturbedWinding.nearby_pole_winding
#print axioms UniformLanczos.M12PerturbedWinding.compact_band_gap
#print axioms UniformLanczos.M12PerturbedWinding.enlarged_band_winding
