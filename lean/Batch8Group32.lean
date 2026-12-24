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

/- Historical source: KSMaxwellPhase.lean; manually checked semantic scope recorded in ledger. -/

noncomputable section
open Finset Set

namespace M15.Semantic504Batch8.KSMaxwellPhase

def gap (a b c d : ℝ) : ℝ := d+c-b-a
def phaseSum (a b c d t : ℝ) : ℝ := |a+t|+|b+t|+|c+t|+|d+t|

theorem median_lower (a b c d t : ℝ) :
    gap a b c d ≤ phaseSum a b c d t := by
  unfold gap phaseSum
  linarith [neg_le_abs (a+t),neg_le_abs (b+t),le_abs_self (c+t),le_abs_self (d+t)]

theorem median_attains (a b c d t : ℝ) (hab : a≤b) (hbc : b≤c)
    (hcd : c≤d) (htb : b≤ -t) (htc : -t≤c) :
    phaseSum a b c d t=gap a b c d := by
  unfold phaseSum gap
  rw [abs_of_nonpos (by linarith : a+t≤0),
      abs_of_nonpos (by linarith : b+t≤0),
      abs_of_nonneg (by linarith : 0≤c+t),
      abs_of_nonneg (by linarith : 0≤d+t)]
  ring

theorem median_minimum (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    IsLeast (Set.range (phaseSum a b c d)) (gap a b c d) := by
  refine ⟨⟨-b, median_attains a b c d (-b) hab hbc hcd (by linarith) (by linarith)⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact median_lower a b c d t

theorem shift_allowable_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∃ t : ℝ, phaseSum a b c d t<Real.pi) ↔ gap a b c d<Real.pi := by
  constructor
  · rintro ⟨t,ht⟩
    exact (median_lower a b c d t).trans_lt ht
  · intro h
    refine ⟨-b, ?_⟩
    rw [median_attains a b c d (-b) hab hbc hcd (by linarith) (by linarith)]
    exact h

def pairPhase (a b c d u v : ℝ) : ℝ := (a+b+c+d)/2-u-v
def phases (a b c d : ℝ) : List ℝ :=
  [pairPhase a b c d a b,pairPhase a b c d a c,pairPhase a b c d a d,
   pairPhase a b c d b c,pairPhase a b c d b d,pairPhase a b c d c d]

theorem pair_shift (a b c d u v t : ℝ) :
    pairPhase (a+t) (b+t) (c+t) (d+t) (u+t) (v+t) =
      pairPhase a b c d u v := by unfold pairPhase; ring

theorem pair_abs_bound (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (q : ℝ) (hq : q ∈ phases a b c d) :
    |q|≤gap a b c d/2 := by
  simp only [phases,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply abs_le.mpr <;> unfold gap pairPhase <;> constructor <;> linarith

theorem maxwell_lift_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) :
    (∀ q ∈ phases a b c d, |q|<Real.pi/2) ↔ gap a b c d<Real.pi := by
  constructor
  · intro h
    have hq := h (pairPhase a b c d a b) (by simp [phases])
    have h1 := (abs_lt.mp hq).2
    unfold pairPhase gap at *
    linarith
  · intro h q hq
    have hb := pair_abs_bound a b c d hab hbc hcd q hq
    linarith

theorem cos_iff_in_chamber (q : ℝ) (hq : |q|≤Real.pi) :
    0<Real.cos q ↔ |q|<Real.pi/2 := by
  constructor
  · intro h
    by_contra! hn
    by_cases hp : 0≤q
    · rw [abs_of_nonneg hp] at hq hn
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hn
        (show q≤Real.pi+Real.pi/2 by linarith [Real.pi_pos])
      linarith
    · have hp' : q≤0 := le_of_not_ge hp
      rw [abs_of_nonpos hp'] at hq hn
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hn
        (show -q≤Real.pi+Real.pi/2 by linarith [Real.pi_pos])
      rw [Real.cos_neg] at hc
      linarith
  · intro h
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp h)

theorem maxwell_cos_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hch : ∀ q ∈ phases a b c d, |q|≤Real.pi) :
    (∀ q ∈ phases a b c d, 0<Real.cos q) ↔ gap a b c d<Real.pi := by
  rw [← maxwell_lift_iff a b c d hab hbc hcd]
  exact ⟨fun h q hq => (cos_iff_in_chamber q (hch q hq)).mp (h q hq),
    fun h q hq => (cos_iff_in_chamber q (hch q hq)).mpr (h q hq)⟩

theorem maxwell_conformal_iff (a b c d : ℝ) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (hch : ∀ q ∈ phases a b c d, |q|≤Real.pi) :
    (∀ q ∈ phases a b c d, 0<Real.cos q) ↔
      ∃ t : ℝ, phaseSum a b c d t<Real.pi :=
  (maxwell_cos_iff a b c d hab hbc hcd hch).trans
    (shift_allowable_iff a b c d hab hbc hcd).symm

theorem eulerian_angle (alpha : ℝ) (ha : alpha∈Icc 0 Real.pi)
    (hc : Real.cos alpha=3/5) :
    Real.pi/4<alpha ∧ alpha<Real.pi/2 := by
  have h4 : Real.pi/4∈Icc (0:ℝ) Real.pi := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have h2 : Real.pi/2∈Icc (0:ℝ) Real.pi := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 := Real.sqrt_nonneg 2
  have hroot : 3/5 < Real.sqrt 2/2 := by nlinarith
  constructor
  · by_contra! h
    have hh := Real.strictAntiOn_cos.antitoneOn ha h4 h
    rw [hc,Real.cos_pi_div_four] at hh
    linarith
  · by_contra! h
    have hh := Real.strictAntiOn_cos.antitoneOn h2 ha h
    rw [hc,Real.cos_pi_div_two] at hh
    linarith

theorem uniform_phase_example (alpha : ℝ) (ha : alpha∈Icc 0 Real.pi)
    (hc : Real.cos alpha=3/5) :
    (∀ q ∈ phases alpha alpha alpha alpha, 0<Real.cos q) ∧
      Real.pi<phaseSum alpha alpha alpha alpha 0 := by
  have h := eulerian_angle alpha ha hc
  constructor
  · intro q hq
    simp only [phases,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [show pairPhase alpha alpha alpha alpha alpha alpha=0 by unfold pairPhase; ring, Real.cos_zero] <;> norm_num
  · unfold phaseSum
    simp only [add_zero,abs_of_nonneg ha.1]
    linarith [h.1]

end M15.Semantic504Batch8.KSMaxwellPhase


#print axioms M15.Semantic504Batch8.KSMaxwellPhase.median_lower
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.median_attains
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.median_minimum
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.shift_allowable_iff
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.pair_shift
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.pair_abs_bound
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.maxwell_lift_iff
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.cos_iff_in_chamber
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.maxwell_cos_iff
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.maxwell_conformal_iff
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.eulerian_angle
#print axioms M15.Semantic504Batch8.KSMaxwellPhase.uniform_phase_example
