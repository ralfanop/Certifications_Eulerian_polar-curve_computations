import M15_Jost540_StaticMinors
import M15_Jost540_ParamProfile
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact trace of the concrete positive static operator, strictly
positive on the nontrivial physical weighted space. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Eulerian

local notation "θ" => staticBaseMeasure
local notation "ω" => staticMassMeasure
local notation "H" => Ltwo ω
local notation "G" => Ltwo θ

theorem staticMassDensity_pos (x : ℝ) : 0 < staticMassDensity x :=
  mul_pos (pow_pos (r_pos x) _) (W_pos x)

theorem staticMass_interval_eq (a b : ℝ) (ha : 0 ≤ a) :
    ω (Icc a b) = ENNReal.ofReal (∫ x in Icc a b, staticMassDensity x) := by
  rw [staticMassMeasure,withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (show Icc a b ⊆ Ici 0 from fun x hx => ha.trans hx.1)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (staticMassDensity_cont.continuousOn.integrableOn_compact isCompact_Icc) (ae_of_all _ staticMassDensity_nonneg)]

theorem staticMass_interval_finite (a b : ℝ) (ha : 0 ≤ a) :
    ω (Icc a b) ≠ ∞ := by rw [staticMass_interval_eq a b ha]; exact ENNReal.ofReal_ne_top

theorem staticMass_interval_nonzero (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ω (Icc a b) ≠ 0 := by
  rw [staticMass_interval_eq a b ha, ENNReal.ofReal_ne_zero_iff]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ staticMassDensity_nonneg)
    (staticMassDensity_cont.continuousOn.integrableOn_compact isCompact_Icc)).2
  have he : Function.support staticMassDensity = univ :=
    Set.eq_univ_of_forall fun x => (staticMassDensity_pos x).ne'
  rw [he,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

instance staticMass_nontrivial : Nontrivial H := by
  let f := indicatorConstLp 2 (measurableSet_Icc (a := (0:ℝ)) (b := 1))
    (staticMass_interval_finite 0 1 le_rfl) (1:ℂ)
  have hn : ‖f‖ ≠ 0 := by
    unfold f
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have hp : 0 < Measure.real ω (Icc 0 1) := ENNReal.toReal_pos
      (staticMass_interval_nonzero 0 1 le_rfl zero_lt_one) (staticMass_interval_finite 0 1 le_rfl)
    exact (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)).ne'
  exact ⟨⟨f,0,fun he => hn (by rw [he,norm_zero])⟩⟩

theorem staticOp_trace {ι : Type*} (e : HilbertBasis ι ℂ H) :
    M15.Fredholm.tr e staticOp = (∫ x, staticJ x ∂ω : ℝ) := by
  letI : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨κ,b,hb⟩ := exists_hilbertBasis ℂ G
  letI : Countable κ := countable_orthonormal_index b b.orthonormal
  unfold M15.Fredholm.tr staticOp
  rw [L2Kernel.trace_adjoint_product b e staticFactorKernel staticFactorKernel]
  -- Both factors have the same real-valued indicator.
  have he (x : ℝ) : (∫ y, staticFactorKernel.k x y * conj (staticFactorKernel.k x y) ∂θ) =
      (staticJ x:ℂ) := by
    change (∫ y, staticFactor x y*conj (staticFactor x y) ∂θ) = _
    rw [staticFactor_pair,max_self]
  simp_rw [he]
  exact integral_ofReal

theorem staticOp_trace_basis_independent {ι κ : Type*}
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ H) :
    M15.Fredholm.tr e staticOp = M15.Fredholm.tr b staticOp := by rw [staticOp_trace,staticOp_trace]

end M15.Jost522.Fredholm.Eulerian
