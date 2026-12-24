import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500

/- Historical source: EWGeometricRigidity.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic504Batch8.EWGeometricRigidity

theorem angular_curvature_rigidity (K : ℝ) (R p Q : ℝ → ℝ)
    (h : ∀ x, R x^2*Q x=K-(p x)^2)
    (hp : Tendsto p atTop (𝓝 1))
    (hQ : Tendsto (fun x => R x^2*Q x) atTop (𝓝 0)) :
    K=1 := by
  have hh : Tendsto (fun x => R x^2*Q x+(p x)^2) atTop (𝓝 1) := by
    simpa using hQ.add (hp.pow 2)
  have he : (fun x => R x^2*Q x+(p x)^2) = fun _ : ℝ => K := by
    funext x
    rw [h]
    ring
  rw [he] at hh
  exact tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K)) hh

theorem coordinate_speed_bound (N Nmax t v : ℝ)
    (hN : 0 < N) (hmax : N ≤ Nmax) (ht : t ≥ 0)
    (hv : 0 ≤ v) (hc : v^2 ≤ N^2*t^2) :
    v ≤ Nmax*t := by
  have hn : 0 ≤ N*t := by positivity
  have h1 : v ≤ N*t := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < v+N*t by linarith)]
  exact h1.trans (mul_le_mul_of_nonneg_right hmax ht)

theorem affine_time_velocity_bound (N Nmin E T : ℝ)
    (hN : 0 < Nmin) (hmin : Nmin ≤ N) (hE : E=N^2*T) :
    |T| ≤ |E|/Nmin^2 := by
  have hn : 0 < N := hN.trans_le hmin
  have hs : Nmin^2 ≤ N^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ N+Nmin by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < Nmin^2)).2
  rw [hE, abs_mul, abs_of_nonneg (sq_nonneg N)]
  simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hs (abs_nonneg T))

theorem affine_spatial_speed_bound (N Nmin E T W k : ℝ)
    (hN : 0 < Nmin) (hmin : Nmin ≤ N)
    (hE : E=N^2*T) (hk : W-N^2*T^2=k) :
    W ≤ k+E^2/Nmin^2 := by
  have hn : 0 < N := hN.trans_le hmin
  have hs : Nmin^2 ≤ N^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ N+Nmin by positivity)]
  have he : N^2*T^2=E^2/N^2 := by
    rw [hE]
    field_simp [hn.ne'] <;> ring
  have hle : E^2/N^2 ≤ E^2/Nmin^2 :=
    div_le_div_of_nonneg_left (sq_nonneg E) (by positivity) hs
  linarith

end M15.Semantic504Batch8.EWGeometricRigidity


#print axioms M15.Semantic504Batch8.EWGeometricRigidity.angular_curvature_rigidity
#print axioms M15.Semantic504Batch8.EWGeometricRigidity.coordinate_speed_bound
#print axioms M15.Semantic504Batch8.EWGeometricRigidity.affine_time_velocity_bound
#print axioms M15.Semantic504Batch8.EWGeometricRigidity.affine_spatial_speed_bound
