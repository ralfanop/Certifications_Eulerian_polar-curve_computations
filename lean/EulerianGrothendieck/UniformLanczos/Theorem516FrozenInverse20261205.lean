import UniformLanczos.ActualResolventAssembly20261205
import EulerianGrothendieck.JacobiGeneralContourComposition20261201
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section
open Complex Set MeasureTheory AddCircle
open scoped ENNReal
open M12BilateralJacobi M12AnalyticResolvent M12JacobiPropagation
open M12GeneralContourComposition M12GeneralContourJets
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.Theorem516FrozenInverse20261205

local instance : Fact (0 < 2*Real.pi) := ⟨by linarith [Real.pi_pos]⟩
abbrev TCircle := AddCircle (2*Real.pi)

def frozenBonds (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2) : Bonds :=
  ⟨fun _ => a,fun _ => ⟨ha,ha2⟩⟩

/-- The published Fourier monomials at period 2π, with the
normalization used in the actual manuscript. -/
theorem mode_at_real (n : ℤ) (t : ℝ) :
    fourier n (t:TCircle) = Complex.exp ((n:ℂ)*(t:ℂ)*I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

def circleDen (a : ℝ) (z : ℂ) (t : TCircle) : ℂ :=
  z-(a:ℂ)*(fourier 1 t+fourier (-1) t)

theorem circle_den_at_real (a : ℝ) (z : ℂ) (t : ℝ) :
    circleDen a z (t:TCircle) = z-((2*a*Real.cos t:ℝ):ℂ) := by
  unfold circleDen
  rw [mode_at_real,mode_at_real]
  simp only [Int.cast_one,Int.cast_neg,one_mul,neg_mul]
  rw [show -(t:ℂ)*I = ((-t:ℝ):ℂ)*I by push_cast; ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

theorem circle_den_ne (a : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) (x : TCircle) :
    circleDen a z x ≠ 0 := by
  induction x using QuotientAddGroup.induction_on
  rename_i t
  rw [circle_den_at_real]
  exact sub_ne_zero.mpr (hz t)

def multiplierColumn (a : ℝ) (z : ℂ) (j : ℤ)
    (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) : C(TCircle,ℂ) where
  toFun t := fourier (-j) t/circleDen a z t
  continuous_toFun :=
    (fourier (-j)).continuous.div
      (continuous_const.sub (continuous_const.mul
        ((fourier 1).continuous.add (fourier (-1)).continuous)))
      (circle_den_ne a z hz)

def reflectIndex : ℤ ≃ ℤ :=
  ⟨fun i => -i,fun i => -i,by intro i; simp,by intro i; simp⟩

/-- Plancherel is used through Mathlib's Hilbert basis, rather than
assuming that the scalar Fourier integral defines an l² vector. -/
def inverseColumn (a : ℝ) (z : ℂ) (j : ℤ)
    (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) : H :=
  reindexVector reflectIndex
    ((@fourierBasis (2*Real.pi) _).repr
      (ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ (multiplierColumn a z j hz)))

theorem inverse_column_coeff (a : ℝ) (z : ℂ) (j i : ℤ)
    (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) :
    inverseColumn a z j hz i = fourierCoeff (multiplierColumn a z j hz) (-i) := by
  change (@fourierBasis (2*Real.pi) _).repr
      (ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ (multiplierColumn a z j hz)) (-i) = _
  rw [fourierBasis_repr,fourierCoeff_toLp]

theorem inverse_column_literal (a : ℝ) (z : ℂ) (j i : ℤ)
    (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) :
    inverseColumn a z j hz i = frozenKernel a z i j := by
  rw [inverse_column_coeff,fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)]
  rw [show -Real.pi+2*Real.pi=Real.pi by ring]
  unfold frozenKernel
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change fourier (-(-i)) (t:TCircle) *
    (fourier (-j) (t:TCircle)/circleDen a z (t:TCircle)) = _
  rw [neg_neg,circle_den_at_real,← mul_div_assoc,← fourier_add]
  rw [mode_at_real,show i + -j = i-j by ring]

/-- The discrete recurrence is the scalar multiplier identity on the
circle. This is an application of Fourier calculus to the actual bonds,
not another proof of Fourier or Plancherel. -/
theorem inverse_column_equation (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
    (z : ℂ) (j : ℤ) (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) :
    (z • (1:Op)-J (frozenBonds a ha ha2)) (inverseColumn a z j hz) =
      lp.single 2 j 1 := by
  let f := multiplierColumn a z j hz
  let μ : Measure TCircle := haarAddCircle
  let y := inverseColumn a z j hz
  have hcoef (i : ℤ) : y i = ∫ t : TCircle, fourier i t*f t ∂μ := by
    dsimp [y]
    rw [inverse_column_coeff,fourierCoeff]
    simp only [neg_neg,smul_eq_mul]
  have hInt (i : ℤ) : Integrable (fun t : TCircle => fourier i t*f t) μ := by
    have hcont : Continuous (fun t : TCircle => fourier i t*f t) :=
      (fourier i).continuous.mul f.continuous
    simpa only [integrableOn_univ] using
      (hcont.continuousOn.integrableOn_compact (μ:=μ) isCompact_univ)
  have hmono (i : ℤ) :
      (∫ t : TCircle, fourier i t*fourier (-j) t ∂μ) =
        (lp.single 2 j (1:ℂ) : H) i := by
    have h := (@fourierBasis (2*Real.pi) _).repr_self (-j)
    have hh := congrArg (fun v : H => v (-i)) h
    rw [show (@fourierBasis (2*Real.pi) _) (-j) =
        ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ (fourier (-j)) by
          change (@fourierBasis (2*Real.pi) _) (-j) = fourierLp 2 (-j)
          exact congrFun coe_fourierBasis (-j)] at hh
    rw [fourierBasis_repr,fourierCoeff_toLp,fourierCoeff] at hh
    simp only [neg_neg,smul_eq_mul] at hh
    change (∫ t : TCircle, fourier i t*fourier (-j) t ∂μ) = _
    rw [hh]
    by_cases hij : i=j
    · subst i; simp [lp.single_apply]
    · have hn : -i ≠ -j := by omega
      simp [lp.single_apply,hij,Ne.symm hij,hn,Ne.symm hn]
  apply lp.ext
  funext i
  change z*y i-J (frozenBonds a ha ha2) y i = _
  rw [J_apply]
  change z*y i-((a:ℂ)*y (i-1)+(a:ℂ)*y (i+1)) = _
  rw [hcoef i,hcoef (i-1),hcoef (i+1),← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  rw [← integral_add ((hInt (i-1)).const_mul _) ((hInt (i+1)).const_mul _)]
  rw [← integral_sub ((hInt i).const_mul _)
    (((hInt (i-1)).const_mul _).add ((hInt (i+1)).const_mul _))]
  rw [← hmono i]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show i-1=i+(-1) by ring, fourier_add, fourier_add]
  have he : circleDen a z t*f t = fourier (-j) t := by
    change circleDen a z t*(fourier (-j) t/circleDen a z t) = _
    field_simp [circle_den_ne a z hz t]
  calc
    _ = fourier i t*(circleDen a z t*f t) := by unfold circleDen; ring
    _ = _ := by rw [he]

/-- The literal kernel in the manuscript is the matrix entry of
the actual inverse on the full resolvent set, away from the band. -/
theorem frozen_kernel_actual_inverse (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
    (z : ℂ) (hz : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ))
    (hres : z ∈ resolventSet ℂ (J (frozenBonds a ha ha2))) (i j : ℤ) :
    frozenKernel a z i j = entry (resolvent (J (frozenBonds a ha ha2)) z) i j := by
  let A := J (frozenBonds a ha ha2)
  let R := resolvent A z
  let y := inverseColumn a z j hz
  have he := inverse_column_equation a ha ha2 z j hz
  have h := congrArg (fun x : H => R x) he
  change (R*(z • (1:Op)-A)) y = R (lp.single 2 j 1) at h
  rw [(resolvent_inverse_equations A z hres).2] at h
  change y = R (lp.single 2 j 1) at h
  rw [← inverse_column_literal a z j i hz]
  exact congrArg (fun x : H => x i) h

end UniformLanczos.Theorem516FrozenInverse20261205
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.mode_at_real
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.circle_den_at_real
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.circle_den_ne
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.inverse_column_coeff
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.inverse_column_literal
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.inverse_column_equation
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.frozen_kernel_actual_inverse
