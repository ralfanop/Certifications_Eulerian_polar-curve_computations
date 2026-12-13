import UniformLanczos.M12WeightedInteriorMass
import UniformLanczos.M12WeightedOutsideResolvent
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate complex_coordinate_ae)
open UniformLanczos.M12AllOrderWeightedMeasure UniformLanczos.M12WeightedInteriorMass UniformLanczos.KreinExactContract
namespace UniformLanczos.M12WeightedApproximateSpectrum

/-- Interior spectral points are tested with localized nonzero L²
vectors. The inverse would contradict the arbitrarily small residual. -/
theorem coordinate_interior_spectrum (M : ℕ) (hM : 0<M) (x : ℝ)
    (hx : x ∈ Ioo (-(1/2:ℝ)) (1/2)) :
    (x:ℂ) ∈ spectrum ℂ (complexCoordinate M) := by
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one]
  rintro ⟨U,hU⟩
  let B : ComplexH M →L[ℂ] ComplexH M := ↑(U⁻¹)
  let A : ComplexH M →L[ℂ] ComplexH M := (x:ℂ) • 1-complexCoordinate M
  have hBA : B*A=1 := by
    change B*((x:ℂ) • 1-complexCoordinate M)=1
    rw [← hU]; exact U.inv_val
  let e : ℝ := min ((x+1/2)/2) (min ((1/2-x)/2) (1/(2*(‖B‖+1))))
  have he : 0<e := lt_min (by linarith [hx.1]) (lt_min (by linarith [hx.2]) (by positivity))
  let S : Set supportInterval := {y | (y:ℝ)∈Ioo (x-e) (x+e)}
  have hS : MeasurableSet S := measurableSet_Ioo.preimage continuous_subtype_val.measurable
  have hmass : 0<weightedMeasure M S := by
    apply weighted_interior_mass M hM
    · have hh := min_le_left ((x+1/2)/2) (min ((1/2-x)/2) (1/(2*(‖B‖+1))))
      dsimp [e] at *; linarith [hx.1]
    · have hh : e≤(1/2-x)/2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hx.2]
    · linarith
  let v : ComplexH M := indicatorConstLp 2 hS (measure_ne_top _ _) (1:ℂ)
  have hv : 0<‖v‖ := by
    dsimp [v]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have ht : 0<(weightedMeasure M S).toReal :=
      ENNReal.toReal_pos hmass.ne' (measure_ne_top _ _)
    first | exact Real.rpow_pos_of_pos ht _ | simpa only [norm_one,mul_one,one_mul] using (Real.rpow_pos_of_pos ht (1 / (2:ℝ))) | positivity
  have hAv : ‖A v‖≤e*‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ y ∂weightedMeasure M, ‖((x:ℂ) • v-complexCoordinate M v : ComplexH M) y‖≤e*‖v y‖
    filter_upwards [Lp.coeFn_sub ((x:ℂ) • v) (complexCoordinate M v),
      Lp.coeFn_smul (x:ℂ) v,complex_coordinate_ae M v,
      (indicatorConstLp_coeFn (p:=2) (hs:=hS) (hμs:=measure_ne_top _ _) (c:=(1:ℂ)))] with y h1 h2 h3 h4
    change (complexCoordinate M v) y=((y:ℝ):ℂ)*v y at h3
    change v y=S.indicator (fun _=> (1:ℂ)) y at h4
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h1 h2
    rw [h1,h2,h3,← sub_mul,norm_mul]
    by_cases hy : y∈S
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      change (y:ℝ) ∈ Ioo (x-e) (x+e) at hy
      constructor <;> linarith [hy.1,hy.2]
    · rw [h4,indicator_of_notMem hy,norm_zero,mul_zero,mul_zero]
  have hvA : B (A v)=v := congrArg (fun T : ComplexH M →L[ℂ] ComplexH M => T v) hBA
  have hle : ‖v‖≤‖B‖*(e*‖v‖) := by
    calc
      ‖v‖ = ‖B (A v)‖ := congrArg norm hvA.symm
      _ ≤ ‖B‖ * ‖A v‖ := B.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hAv (norm_nonneg _)
  have heb : e≤1/(2*(‖B‖+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hBe : ‖B‖*e≤1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*(‖B‖+1))).mp heb
    nlinarith [norm_nonneg B]
  have hcontra := mul_le_mul_of_nonneg_right hBe hv.le
  rw [← mul_assoc] at hle
  linarith

end UniformLanczos.M12WeightedApproximateSpectrum
#print axioms UniformLanczos.M12WeightedApproximateSpectrum.coordinate_interior_spectrum
