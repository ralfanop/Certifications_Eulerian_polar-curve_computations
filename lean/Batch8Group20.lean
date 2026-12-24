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

/- Historical source: EWSourceReconstruction.lean; manually checked semantic scope recorded in ledger. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic504Batch8.EWSourceReconstruction
def fieldInvariant (q R : ℝ) := q^2/(2*R^4)
def N (M V K : ℝ) := M^2*(K-V)
def kinetic (M V K X : ℝ) := -N M V K/(2*X)
theorem magnetic_pos (q R : ℝ) (hq : q ≠ 0) (hR : 0 < R) :
    0 < fieldInvariant q R := by unfold fieldInvariant; positivity
theorem stress_reconstruction (M V K L X : ℝ) (hX : X ≠ 0) :
    let phisq := 2*M^2*V
    let U := N M V K+L
    let LX := kinetic M V K X
    (-phisq/2+U-L=M^2*(K-2*V)) ∧
    (-phisq/2-U+L= -M^2*K) ∧
    (phisq/2-U+L-2*X*LX=M^2*V) := by
  dsimp [N,kinetic]
  constructor
  · ring
  constructor
  · ring
  · field_simp [hX]
    <;> ring
theorem opposite_kinetic_sign (M V K X : ℝ) (hM : 0 < M) (h : K<V) (hX : 0 < X) :
    0 < kinetic M V K X := by
  unfold kinetic N
  apply div_pos _ (by positivity)
  nlinarith [mul_pos (sq_pos_of_pos hM) (sub_pos.mpr h)]
theorem throat_kinetic (M V X : ℝ) : kinetic M V V X=0 := by simp [kinetic,N]
theorem coefficient_positive (M a j q : ℝ) (hM : 0 < M) (ha : 0 < a) (hj : 1 < j) (hq : q ≠ 0) :
    0 < 16*(2*j-2)*M^2*a^2/(q^2*j^2) := by
  have h : 0 < 2*j-2 := by linarith
  have hj0 : 0 < j := by linarith
  positivity
theorem fixed_scale_unique (a b q r : ℝ) (ha : 0 < a) (hb : 0 < b) (hq : q ≠ 0) (hr : r ≠ 0)
    (h1 : a^2/q^2=b^2/r^2) (h2 : fieldInvariant q a=fieldInvariant r b) :
    a=b ∧ q^2=r^2 := by
  have he : a^2*r^2=b^2*q^2 := by
    field_simp [hq,hr] at h1
    linarith
  have hf : q^2*b^4=r^2*a^4 := by
    unfold fieldInvariant at h2
    field_simp [ha.ne',hb.ne'] at h2
    linarith
  have hc : (b^2*q^2)*(b^2-a^2)=0 := by
    linear_combination hf+a^2*he
  have hh := (mul_eq_zero.mp hc).resolve_left (by positivity : b^2*q^2 ≠ 0)
  have hab : a=b := by nlinarith
  subst b
  have hh' : a^2*(r^2-q^2)=0 := by linear_combination he
  have hz := (mul_eq_zero.mp hh').resolve_left (pow_ne_zero _ ha.ne')
  exact ⟨rfl, (sub_eq_zero.mp hz).symm⟩
theorem dilation_iterate (D : ℝ → ℝ) (lam y : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hy : 0 ≤ y) (h : ∀ x ∈ Set.Icc 0 y, D x=D (lam*x)) (n : ℕ) :
    D y=D (lam^n*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : lam^n*y ∈ Set.Icc 0 y := ⟨by positivity,by
      have hh := pow_le_one₀ hlam hlam1 (n:=n)
      nlinarith [mul_le_mul_of_nonneg_right hh hy]⟩
    rw [ih,h _ hn]
    congr 1
    ring
theorem dilation_obstruction (D : ℝ → ℝ) (lam y : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam < 1)
    (hy : 0 ≤ y) (h : ∀ x ∈ Set.Icc 0 y, D x=D (lam*x))
    (ht : ContinuousAt D 0) : D y=D 0 := by
  have hh : Tendsto (fun n : ℕ => lam^n*y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam hlam1).mul_const y
  have hlim := ht.tendsto.comp hh
  have hc : (fun n : ℕ => D (lam^n*y)) = fun _ => D y := by
    funext n
    exact (dilation_iterate D lam y hlam hlam1.le hy h n).symm
  change Tendsto (fun n : ℕ => D (lam^n*y)) atTop (𝓝 (D 0)) at hlim
  rw [hc] at hlim
  exact tendsto_nhds_unique (show Tendsto (fun _ : ℕ => D y) atTop (𝓝 (D y)) from tendsto_const_nhds) hlim
theorem maxwell_obstruction (L : ℝ → ℝ) (h : Tendsto L atTop (𝓝 0)) :
    ¬ Tendsto L atTop (𝓝 (-1)) := by
  intro h'
  have hh := tendsto_nhds_unique h h'
  norm_num at hh
end M15.Semantic504Batch8.EWSourceReconstruction

#print axioms M15.Semantic504Batch8.EWSourceReconstruction.magnetic_pos
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.stress_reconstruction
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.opposite_kinetic_sign
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.throat_kinetic
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.coefficient_positive
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.fixed_scale_unique
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.dilation_iterate
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.dilation_obstruction
#print axioms M15.Semantic504Batch8.EWSourceReconstruction.maxwell_obstruction
