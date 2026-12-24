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

/- Historical replay, pinned toolchain adaptation: LipschitzExtensionsBridges20261116.lean -/

/-! Algebraic and domain-aware bridge lemmas for the new §8.
No claim of a constructed Dirichlet Laplacian or metric asymptotic. -/
open scoped BigOperators
namespace M15.Semantic502Batch6.LipschitzExtensionsBridges20261116

theorem cusp_power_inequality (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^2+y^2)^3 ≤ 2*(x^3+y^3)^2 := by
  have h : 0 ≤ (x-y)^2*(x^4+2*x^3*y+2*x*y^3+y^4) := by positivity
  calc
    (x^2+y^2)^3 ≤ (x^2+y^2)^3 +
        (x-y)^2*(x^4+2*x^3*y+2*x*y^3+y^4) := le_add_of_nonneg_right h
    _ = _ := by ring

/-- Cubed version of the cross-branch Hölder estimate, avoiding fractional
powers and exposing precisely the metric bounds that must be proved. -/
theorem cusp_cross_bound (x y C c dIn dOut : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C) (hc : 0 < c)
    (hi : 0 ≤ dIn) (ho : 0 ≤ dOut)
    (hI : dIn ≤ C/2*(x^2+y^2))
    (hO : c*(x^3+y^3) ≤ dOut) :
    c^2*dIn^3 ≤ C^3/4*dOut^2 := by
  have hp := cusp_power_inequality x y hx hy
  have h1 : dIn^3 ≤ (C/2*(x^2+y^2))^3 := by gcongr
  have h2 : (c*(x^3+y^3))^2 ≤ dOut^2 := by gcongr
  calc
    c^2*dIn^3 ≤ c^2*(C/2*(x^2+y^2))^3 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    _ = c^2*C^3/8*(x^2+y^2)^3 := by ring
    _ ≤ c^2*C^3/8*(2*(x^3+y^3)^2) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = C^3/4*(c*(x^3+y^3))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

noncomputable def grid (R : ℝ) (N j : ℕ) : ℝ := -R+(j:ℝ)*(2*R/N)

theorem grid_step (R : ℝ) (N j : ℕ) :
    grid R N (j+1)-grid R N j = 2*R/N := by
  unfold grid
  push_cast
  ring

theorem grid_separation (R : ℝ) (N j k : ℕ)
    (hR : 0 ≤ R) (h : j ≠ k) :
    2*R/N ≤ |grid R N j-grid R N k| := by
  have hh : 0 ≤ 2*R/(N:ℝ) := by positivity
  have hs : (1:ℝ) ≤ |(j:ℝ)-(k:ℝ)| := by
    rcases lt_or_gt_of_ne h with hj | hk
    · have hnat : j+1 ≤ k := hj
      have hr : (j:ℝ)+1 ≤ k := by exact_mod_cast hnat
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hnat : k+1 ≤ j := hk
      have hr : (k:ℝ)+1 ≤ j := by exact_mod_cast hnat
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [show grid R N j-grid R N k = ((j:ℝ)-(k:ℝ))*(2*R/N) by unfold grid; ring,
      abs_mul, abs_of_nonneg hh]
  simpa using mul_le_mul_of_nonneg_right hs hh

/-- The two neighboring binomial edge weights give the internal vertex
weight, before normalization. Boundary weights follow from choose_zero
and choose_self. -/
theorem adjacent_pascal (N j : ℕ) :
    (N.choose j : ℝ) + (N.choose (j+1) : ℝ) = ((N+1).choose (j+1) : ℝ) := by
  rw [Nat.choose_succ_succ, Nat.cast_add]

/-- Binomial Fourier polynomial, valid for every N, not finite testing. -/
theorem signed_binomial_polynomial (N : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (N+1), (-z)^j * (N.choose j : ℂ)) = (1-z)^N := by
  have h := add_pow (-z) (1:ℂ) N
  simpa [sub_eq_add_neg, add_comm] using h.symm

/-- Domain-aware resolvent reduction: Adom/Hdom describe the genuine
operator domains once supplied. The intertwining and inverse relations
are explicit hypotheses, not a construction of the PDE operators. -/
theorem channel_resolvent_bridge
    {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F]
    (Adom : Set E) (Hdom : Set F) (A : E → E) (H : F → F)
    (U : E →ₗ[ℝ] F) (V : F → E) (R : F → F) (S : E → E)
    (l s : ℝ)
    (hU : ∀ x ∈ Adom, U x ∈ Hdom)
    (hinter : ∀ x ∈ Adom, H (U x) = U (A x + l • x))
    (hSdom : ∀ x, S x ∈ Adom)
    (hS : ∀ x, A (S x)+(l+s) • S x=x)
    (hR : ∀ y ∈ Hdom, R (H y+s • y)=y)
    (hV : ∀ x, V (U x)=x) (x : E) :
    V (R (U x)) = S x := by
  have hD := hSdom x
  have he : H (U (S x))+s • U (S x)=U x := by
    rw [hinter _ hD, ← U.map_smul, ← U.map_add]
    rw [add_assoc, ← add_smul, hS]
  have h := hR _ (hU _ hD)
  rw [he] at h
  rw [h, hV]

end M15.Semantic502Batch6.LipschitzExtensionsBridges20261116

/- Historical replay, pinned toolchain adaptation: LipschitzDisk20261116.lean -/

/-! M15 §8.1, Figure 2: sharp disk norm and scalar derivative bound.
The branch derivative formula for H₀ and the complex segment integration
theorem remain independent analytic obligations. -/
namespace M15.Semantic502Batch6.LipschitzDisk20261116

theorem disk_quadratic_bound (u v : ℝ)
    (h : u^2 + (v-1)^2 ≤ 1/4) :
    5/4 + 2*(v-1/2)^2 ≤ 1-u^2+v^2 := by
  nlinarith

theorem disk_complex_bound (z : ℂ)
    (h : z.re^2 + (z.im-1)^2 ≤ 1/4) :
    (5:ℝ)/4 ≤ ‖1-z^2‖ := by
  have hq := disk_quadratic_bound z.re z.im h
  have hr : (1-z^2).re = 1-z.re^2+z.im^2 := by
    simp [pow_two, Complex.mul_re]
    <;> ring
  have hn := Complex.abs_re_le_norm (1-z^2)
  rw [hr] at hn
  exact (show (5:ℝ)/4 ≤ 1-z.re^2+z.im^2 by
    nlinarith [sq_nonneg (z.im-1/2)]).trans ((le_abs_self _).trans hn)

theorem boundary_norm : ‖(1:ℂ)-(Complex.I/2)^2‖ = (5:ℝ)/4 := by
  have h : (1:ℂ)-(Complex.I/2)^2 = ((5/4:ℝ):ℂ) := by
    rw [div_pow, Complex.I_sq]
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem reciprocal_sqrt_bound (z : ℂ)
    (h : z.re^2 + (z.im-1)^2 ≤ 1/4) :
    1 / Real.sqrt ‖1-z^2‖ ≤ 2 / Real.sqrt 5 := by
  have hn := disk_complex_bound z h
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h5sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hs := Real.sq_sqrt (norm_nonneg (1-z^2))
  have hp : 0 < Real.sqrt ‖1-z^2‖ := Real.sqrt_pos.2 (by linarith)
  apply (div_le_div_iff₀ hp h5).2
  nlinarith [sq_nonneg (2*Real.sqrt ‖1-z^2‖-Real.sqrt 5),
             mul_pos hp h5]

theorem catalan_scalar_resolvent (x t : ℝ) (h : 1-x*t ≠ 0) :
    x*t/(1-x*t)^2 + 2*x^2*t^2/(1-x*t)^3 =
      x*t*(1+x*t)/(1-x*t)^3 := by
  field_simp [h]
  <;> ring

end M15.Semantic502Batch6.LipschitzDisk20261116


#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.cusp_power_inequality
#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.cusp_cross_bound
#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.grid_step
#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.grid_separation
#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.adjacent_pascal
#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.signed_binomial_polynomial
#print axioms M15.Semantic502Batch6.LipschitzExtensionsBridges20261116.channel_resolvent_bridge
#print axioms M15.Semantic502Batch6.LipschitzDisk20261116.disk_quadratic_bound
#print axioms M15.Semantic502Batch6.LipschitzDisk20261116.disk_complex_bound
#print axioms M15.Semantic502Batch6.LipschitzDisk20261116.boundary_norm
#print axioms M15.Semantic502Batch6.LipschitzDisk20261116.reciprocal_sqrt_bound
#print axioms M15.Semantic502Batch6.LipschitzDisk20261116.catalan_scalar_resolvent

noncomputable section
namespace M15.Semantic502Batch6.Direct5

theorem schwarzian_scalar (z : ℂ) (hz : 1-z^2 ≠ 0) :
    (1+z^2)/(1-z^2)^2 - (z/(1-z^2))^2/2 =
    (2+z^2)/(2*(1-z^2)^2) := by
  field_simp [hz] <;> ring
theorem qc_constant (k : ℝ) (hk : 0 ≤ k) (h : k ≤ 17/100) :
    (1+k)/(1-k) ≤ 117/83 := by
  apply (div_le_iff₀ (show 0 < 1-k by linarith)).2
  linarith

end M15.Semantic502Batch6.Direct5
#print axioms M15.Semantic502Batch6.Direct5.schwarzian_scalar
#print axioms M15.Semantic502Batch6.Direct5.qc_constant
