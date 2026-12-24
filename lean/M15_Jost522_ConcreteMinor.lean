import M15_Jost522_MinorSeries
import M15_Jost522_AbsoluteConvergence

/-! Integral-minor and incoming-chain series for the exact Eulerian
outgoing kernel and its actual coupling multiplier. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology
namespace M15.Jost522.Fredholm.Eulerian

def couplingWeight (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (potential.mv x : ℂ) - (σ : ℂ)*z*(potential.mw x : ℂ)

theorem couplingWeight_cont (σ : ℝ) (z : ℂ) : Continuous (couplingWeight σ z) := by
  have hd : Continuous (fun x => v x + W x) := v_cont.add W_cont
  have hv : Continuous potential.mv := v_cont.div hd (fun x => (potential.density_pos x).ne')
  have hw : Continuous potential.mw := W_cont.div hd (fun x => (potential.density_pos x).ne')
  exact (Complex.continuous_ofReal.comp hv).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp hw))

theorem couplingWeight_norm (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖couplingWeight σ z x‖ ≤ 1 + ‖(σ:ℂ)*z‖ := by
  unfold couplingWeight
  calc
    _ ≤ ‖(potential.mv x : ℂ)‖ + ‖(σ:ℂ)*z*(potential.mw x:ℂ)‖ := norm_sub_le _ _
    _ = potential.mv x + ‖(σ:ℂ)*z‖*potential.mw x := by
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (potential.mv_nonneg x),
        Real.norm_of_nonneg (potential.mw_nonneg x)]
    _ ≤ _ := by
      nlinarith [potential.mv_le_one x,
        mul_le_mul_of_nonneg_left (potential.mw_le_one x) (norm_nonneg ((σ:ℂ)*z))]

theorem couplingWeight_density (σ : ℝ) (z : ℂ) (x : ℝ) :
    couplingWeight σ z x * (potential.density x : ℂ) = (v x : ℂ) - (σ:ℂ)*z*(W x : ℂ) := by
  unfold couplingWeight PotentialData.mv PotentialData.mw
  push_cast
  have hd : (potential.density x : ℂ) ≠ 0 := by exact_mod_cast (potential.density_pos x).ne'
  field_simp
  change (v x : ℂ) - (σ:ℂ)*z*(W x : ℂ) = _
  ring

local notation "Op" => Ltwo potential.measure →L[ℂ] Ltwo potential.measure

def couplingOp (σ : ℝ) (z : ℂ) : Op :=
  weightedMul (couplingWeight σ z) (couplingWeight_cont σ z).stronglyMeasurable
    (1+‖(σ:ℂ)*z‖) (couplingWeight_norm σ z)

theorem couplingOp_eq (σ : ℝ) (z : ℂ) : couplingOp σ z =
    potential.V - (z*(σ:ℂ)) • potential.Wop := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [weightedMul_ae (couplingWeight σ z) (couplingWeight_cont σ z).stronglyMeasurable
      (1+‖(σ:ℂ)*z‖) (couplingWeight_norm σ z) f,
    weightedMul_ae (realWeight potential.mv) (realWeight_meas potential.mv potential.mv_meas)
      1 (realWeight_bound potential.mv potential.mv_nonneg potential.mv_le_one) f,
    weightedMul_ae (realWeight potential.mw) (realWeight_meas potential.mw potential.mw_meas)
      1 (realWeight_bound potential.mw potential.mw_nonneg potential.mw_le_one) f,
    Lp.coeFn_sub (potential.V f) ((z*(σ:ℂ)) • potential.Wop f),
    Lp.coeFn_smul (z*(σ:ℂ)) (potential.Wop f)] with x h1 h2 h3 h4 h5
  change couplingOp σ z f x = (potential.V f - (z*(σ:ℂ)) • potential.Wop f) x
  change couplingOp σ z f x = _ at h1
  change potential.V f x = _ at h2
  change potential.Wop f x = _ at h3
  rw [h1,h4]
  simp only [Pi.sub_apply] 
  rw [h5]
  simp only [Pi.smul_apply,smul_eq_mul,h2,h3,couplingWeight,realWeight]
  ring

theorem concrete_pencil_kernel (σ : ℝ) (z : ℂ) (f : Ltwo potential.measure) :
    (fun x => (potential.G * couplingOp σ z) f x) =ᵐ[potential.measure]
      fun x => ∫ y, freeGreen x y * couplingWeight σ z y * f y ∂potential.measure :=
  relative_outgoing_ae potential.measure potential.measure_firstMoment
    (couplingWeight σ z) (couplingWeight_cont σ z).stronglyMeasurable
    (1+‖(σ:ℂ)*z‖) (couplingWeight_norm σ z) f

def concreteMinorDet (σ : ℝ) (z : ℂ) : ℂ :=
  minorDet potential.measure (couplingWeight σ z)

def concreteIncomingChain (σ : ℝ) (z : ℂ) : ℂ :=
  incomingChain potential.measure (couplingWeight σ z)

theorem concreteMinor_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖fullFredholmTerm n potential.measure (couplingWeight σ z)‖) :=
  fullFredholm_norm_summable _ _ (couplingWeight_cont σ z) _ (couplingWeight_norm σ z)

theorem concreteChain_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖volterraOrderedTerm n (couplingWeight σ z)
      (productMeasure (n+1) potential.measure)‖) :=
  incomingChain_norm_summable _ _ _ (couplingWeight_norm σ z)

theorem concreteMinor_eq_chain (σ : ℝ) (z : ℂ) :
    concreteMinorDet σ z = concreteIncomingChain σ z :=
  minorDet_eq_incomingChain _ _ (couplingWeight_cont σ z) _ (couplingWeight_norm σ z)

end M15.Jost522.Fredholm.Eulerian
