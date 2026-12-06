import UniformLanczos.ActualResolventAssembly20261205
import EulerianGrothendieck.M12FrozenKernelPrerequisites20261206
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section
open Complex Set MeasureTheory AddCircle
open scoped ENNReal
open M12BilateralJacobi M12AnalyticResolvent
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
  rw [show -((t:ℂ)*I) = ((-t:ℝ):ℂ)*I by push_cast; ring]
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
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
    rfl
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
    change (@fourierBasis (2*Real.pi) _).repr
      (ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ (fourier (-j))) (-i) =
        (lp.single 2 (-j) (1:ℂ) : H) (-i) at hh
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
  have hsub := integral_sub ((hInt i).const_mul z)
    (((hInt (i-1)).const_mul (a:ℂ)).add ((hInt (i+1)).const_mul (a:ℂ)))
  change (∫ t : TCircle, z*(fourier i t*f t) -
    ((a:ℂ)*(fourier (i-1) t*f t)+(a:ℂ)*(fourier (i+1) t*f t)) ∂μ) =
    (∫ t : TCircle, z*(fourier i t*f t) ∂μ) -
    (∫ t : TCircle, (a:ℂ)*(fourier (i-1) t*f t)+(a:ℂ)*(fourier (i+1) t*f t) ∂μ) at hsub
  rw [← hsub]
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


/-- Uniform decay of the *literal* Fourier kernel now follows from
the certified bounded Jacobi localization theorem. -/
theorem literal_frozen_uniform_decay (C : ℝ) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2)
      (z : ℂ), (∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ)) →
      z ∈ resolventSet ℂ (J (frozenBonds a ha ha2)) →
      ‖resolvent (J (frozenBonds a ha ha2)) z‖ ≤ C →
      ∀ i j : ℤ, ‖frozenKernel a z i j‖ ≤ 2*C*Real.exp (-c*d i j) := by
  obtain ⟨c,hc,hdec⟩ := uniform_resolvent_entry_decay C hC
  refine ⟨c,hc,?_⟩
  intro a ha ha2 z hsym hres hn i j
  rw [frozen_kernel_actual_inverse a ha ha2 z hsym hres]
  have hi := resolvent_inverse_equations (J (frozenBonds a ha ha2)) z hres
  exact hdec _ _ z hn hi.1 hi.2 i j

/-- Reindex the already certified operator matrix representation into
the absolute lattice coordinate of the manuscript's insertion. -/
theorem absolute_kernel_apply (T : Op) (x : H) (i : ℤ) :
    T x i = ∑' m : ℤ, entry T i m*x m := by
  rw [operator_apply_kernel T x i]
  let e : ℤ ≃ ℤ :=
    ⟨fun m => i+m,fun m => m-i,by intro m; change i+m-i=m; omega,by intro m; change i+(m-i)=m; omega⟩
  exact e.tsum_eq (fun m => entry T i m*x m)

/-- Actual resolvent identity in the literal Fourier coordinates.
The right-hand side is the exact nearest-neighbor insertion, not a
formal operator product or an assumed equation for the remainder. -/
theorem actual_resolvent_column_identity
    (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2) (v : Bonds)
    (z : ℂ) (hsym : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ))
    (h0 : z ∈ resolventSet ℂ (J (frozenBonds a ha ha2)))
    (h1 : z ∈ resolventSet ℂ (J v)) (i j : ℤ) :
    entry (resolvent (J v) z) i j =
      frozenKernel a z i j +
        localAction (frozenKernel a z) (fun m => v.1 m-a)
          (fun m => entry (resolvent (J v) z) m j) i := by
  let u := frozenBonds a ha ha2
  let R0 := resolvent (J u) z
  let R1 := resolvent (J v) z
  let V := J v-J u
  have hi := resolvent_inverse_equations (J u) z h0
  have hj := resolvent_inverse_equations (J v) z h1
  have hV : (z • (1:Op)-(J u+(1:ℂ) • V))*R1=1 := by
    rw [one_smul,show J u+V=J v by unfold V; abel]
    exact hj.1
  have h := M12CauchyResolventCoefficients.resolvent_perturbation
    (J u) V R0 R1 z 1 hi.2 hV
  rw [one_smul] at h
  have hh := congrArg (fun T : Op => entry T i j) h
  change entry R1 i j = entry R0 i j +
    R0 (V (R1 (lp.single 2 j 1))) i at hh
  have hK (k l : ℤ) : entry R0 k l = frozenKernel a z k l :=
    (frozen_kernel_actual_inverse a ha ha2 z hsym h0 k l).symm
  rw [hh,hK i j,absolute_kernel_apply]
  congr 1
  unfold localAction
  apply tsum_congr
  intro m
  rw [hK i m]
  congr 1
  change J v (R1 (lp.single 2 j 1)) m -
    J u (R1 (lp.single 2 j 1)) m = _
  rw [J_apply,J_apply]
  change (v.1 m:ℂ)*entry R1 (m-1) j+(v.1 (m+1):ℂ)*entry R1 (m+1) j -
    ((a:ℂ)*entry R1 (m-1) j+(a:ℂ)*entry R1 (m+1) j) = _
  push_cast
  ring

end UniformLanczos.Theorem516FrozenInverse20261205
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.mode_at_real
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.circle_den_at_real
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.circle_den_ne
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.inverse_column_coeff
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.inverse_column_literal
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.inverse_column_equation
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.frozen_kernel_actual_inverse
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.literal_frozen_uniform_decay
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.absolute_kernel_apply
#print axioms UniformLanczos.Theorem516FrozenInverse20261205.actual_resolvent_column_identity
