import UniformLanczos.M12FollowupE3

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set
open scoped ENNReal
open M12BilateralJacobi
open UniformLanczos.KreinExactContract UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
open scoped Pointwise ContinuousFunctionalCalculus
open UniformLanczos.M12FollowupE3
namespace UniformLanczos.M12TransvectionFromInterval

local instance : Nontrivial Op := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  let v : H := lp.single 2 (0:ℤ) (1:ℂ)
  have he := congrArg (fun A : Op => A v (0:ℤ)) h
  change (0:ℂ) = v 0 at he
  norm_num [v,lp.single_apply,Pi.single_apply] at he

theorem actual_real_spectrum (u : Bonds)
    (h : spectrum ℂ (J u) = realInterval (-1/2) (1/2)) :
    spectrum ℝ (J u) = Icc (-1/2) (1/2) := by
  have he := (J_selfAdjoint u).spectrumRestricts.algebraMap_image
  change Complex.ofReal '' spectrum ℝ (J u) = spectrum ℂ (J u) at he
  rw [h,realInterval] at he
  ext x
  constructor
  · intro hx
    have hm : (x:ℂ) ∈ Complex.ofReal '' spectrum ℝ (J u) := ⟨x,hx,rfl⟩
    rw [he] at hm
    obtain ⟨y,hy,hxy⟩ := hm
    exact (Complex.ofReal_injective hxy) ▸ hy
  · intro hx
    have hm : (x:ℂ) ∈ Complex.ofReal '' Icc (-1/2:ℝ) (1/2) := ⟨x,hx,rfl⟩
    rw [← he] at hm
    obtain ⟨y,hy,hxy⟩ := hm
    exact (Complex.ofReal_injective hxy) ▸ hy

theorem scaled_symmetric_interval (d : ℝ) :
    (2*d) • Icc (-1/2:ℝ) (1/2) = Icc (-|d|) |d| := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply abs_le.mp
    have hx' : |x| ≤ 1/2 := by
      apply abs_le.mpr
      constructor <;> linarith [hx.1,hx.2]
    change |(2*d)*x| ≤ |d|
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith [mul_le_mul_of_nonneg_left hx' (abs_nonneg d)]
  · intro hy
    by_cases hd : d=0
    · subst d
      have hy0 : y=0 := by simpa using hy
      subst y
      exact ⟨0,by norm_num,by simp⟩
    · refine ⟨y/(2*d),?_,?_⟩
      · change (-1:ℝ)/2 ≤ y/(2*d) ∧ y/(2*d) ≤ 1/2
        have hh : |y/(2*d)| ≤ 1/2 := by
          rw [abs_div,div_le_iff₀ (abs_pos.mpr (mul_ne_zero (by norm_num) hd)),
          abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
          nlinarith [abs_le.mpr hy]
        exact ⟨by linarith [(abs_le.mp hh).1],(abs_le.mp hh).2⟩
      · change (2*d)*(y/(2*d))=y
        field_simp [hd]

theorem transvection_from_actual_spectrum (u : Bonds) (t v : ℝ)
    (h : spectrum ℂ (J u) = realInterval (-1/2) (1/2)) :
    spectrum ℂ (symmetry u t*symmetry u v) =
      realInterval (Real.exp (-|t-v|)) (Real.exp |t-v|) := by
  have hr := actual_real_spectrum u h
  have hne : (spectrum ℝ (J u)).Nonempty := by
    rw [hr]; exact ⟨0,by norm_num⟩
  apply transvection_spectral_image
  rw [spectrum.smul_eq_smul (2*(t-v)) (J u) hne,hr,scaled_symmetric_interval]

end UniformLanczos.M12TransvectionFromInterval
#print axioms UniformLanczos.M12TransvectionFromInterval.actual_real_spectrum
#print axioms UniformLanczos.M12TransvectionFromInterval.scaled_symmetric_interval
#print axioms UniformLanczos.M12TransvectionFromInterval.transvection_from_actual_spectrum
