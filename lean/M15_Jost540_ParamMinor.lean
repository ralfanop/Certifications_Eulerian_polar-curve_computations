import M15_Jost540_ParamProfile

noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.Parametric

variable (potential : Profile)


def couplingWeight (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (potential.mv x : ℂ) - (σ : ℂ)*z*(potential.mw x : ℂ)

theorem couplingWeight_cont (σ : ℝ) (z : ℂ) : Continuous ((couplingWeight potential) σ z) := by
  have hd : Continuous (fun x => potential.v x + potential.W x) := potential.v_cont.add potential.W_cont
  have hv : Continuous potential.mv := potential.v_cont.div hd (fun x => (potential.density_pos x).ne')
  have hw : Continuous potential.mw := potential.W_cont.div hd (fun x => (potential.density_pos x).ne')
  exact (Complex.continuous_ofReal.comp hv).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp hw))

theorem couplingWeight_norm (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖(couplingWeight potential) σ z x‖ ≤ 1 + ‖(σ:ℂ)*z‖ := by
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
    (couplingWeight potential) σ z x * (potential.density x : ℂ) = (potential.v x : ℂ) - (σ:ℂ)*z*(potential.W x : ℂ) := by
  unfold couplingWeight Profile.mv Profile.mw
  push_cast
  have hd : (potential.density x : ℂ) ≠ 0 := by exact_mod_cast (potential.density_pos x).ne'
  field_simp

local notation "Op" => Ltwo potential.measure →L[ℂ] Ltwo potential.measure

def couplingOp (σ : ℝ) (z : ℂ) : Op :=
  weightedMul ((couplingWeight potential) σ z) ((couplingWeight_cont potential) σ z).stronglyMeasurable
    (1+‖(σ:ℂ)*z‖) ((couplingWeight_norm potential) σ z)

theorem couplingOp_eq (σ : ℝ) (z : ℂ) : (couplingOp potential) σ z =
    potential.V - (z*(σ:ℂ)) • potential.Wop := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [weightedMul_ae ((couplingWeight potential) σ z) ((couplingWeight_cont potential) σ z).stronglyMeasurable
      (1+‖(σ:ℂ)*z‖) ((couplingWeight_norm potential) σ z) f,
    weightedMul_ae (realWeight potential.mv) (realWeight_meas potential.mv potential.mv_meas)
      1 (realWeight_bound potential.mv potential.mv_nonneg potential.mv_le_one) f,
    weightedMul_ae (realWeight potential.mw) (realWeight_meas potential.mw potential.mw_meas)
      1 (realWeight_bound potential.mw potential.mw_nonneg potential.mw_le_one) f,
    Lp.coeFn_sub (potential.V f) ((z*(σ:ℂ)) • potential.Wop f),
    Lp.coeFn_smul (z*(σ:ℂ)) (potential.Wop f)] with x h1 h2 h3 h4 h5
  change (couplingOp potential) σ z f x = (potential.V f - (z*(σ:ℂ)) • potential.Wop f) x
  change (couplingOp potential) σ z f x = _ at h1
  change potential.V f x = _ at h2
  change potential.Wop f x = _ at h3
  rw [h1,h4]
  simp only [Pi.sub_apply] 
  rw [h5]
  simp only [Pi.smul_apply,smul_eq_mul,h2,h3,couplingWeight,realWeight]
  ring

theorem concrete_pencil_kernel (σ : ℝ) (z : ℂ) (f : Ltwo potential.measure) :
    (fun x => (potential.G * (couplingOp potential) σ z) f x) =ᵐ[potential.measure]
      fun x => ∫ y, freeGreen x y * (couplingWeight potential) σ z y * f y ∂potential.measure :=
  relative_outgoing_ae potential.measure potential.measure_firstMoment
    ((couplingWeight potential) σ z) ((couplingWeight_cont potential) σ z).stronglyMeasurable
    (1+‖(σ:ℂ)*z‖) ((couplingWeight_norm potential) σ z) f

def concreteMinorDet (σ : ℝ) (z : ℂ) : ℂ :=
  minorDet potential.measure ((couplingWeight potential) σ z)

def concreteIncomingChain (σ : ℝ) (z : ℂ) : ℂ :=
  incomingChain potential.measure ((couplingWeight potential) σ z)

theorem concreteMinor_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖fullFredholmTerm n potential.measure ((couplingWeight potential) σ z)‖) :=
  fullFredholm_norm_summable _ _ ((couplingWeight_cont potential) σ z) _ ((couplingWeight_norm potential) σ z)

theorem concreteChain_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖volterraOrderedTerm n ((couplingWeight potential) σ z)
      (productMeasure (n+1) potential.measure)‖) :=
  incomingChain_norm_summable _ _ _ ((couplingWeight_norm potential) σ z)

theorem concreteMinor_eq_chain (σ : ℝ) (z : ℂ) :
    (concreteMinorDet potential) σ z = (concreteIncomingChain potential) σ z :=
  minorDet_eq_incomingChain _ _ ((couplingWeight_cont potential) σ z) _ ((couplingWeight_norm potential) σ z)


end M15.Jost522.Fredholm.Parametric
