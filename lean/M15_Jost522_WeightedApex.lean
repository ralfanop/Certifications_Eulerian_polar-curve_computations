import M15_Jost522_Sandwich

/-! The relative integral operator with the manuscript's precise density.
The geometric input is explicitly exposed: positivity, a finite weighted
first moment and the small L¹ norm of the uncoupled potential. No
Fredholm/Jost determinant identification is asserted in this module. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

structure PotentialData where
  v : ℝ → ℝ
  W : ℝ → ℝ
  v_meas : StronglyMeasurable v
  W_meas : StronglyMeasurable W
  v_nonneg : ∀ x, 0 ≤ v x
  W_nonneg : ∀ x, 0 ≤ W x
  density_pos : ∀ x, 0 < v x + W x
  density_integrable : Integrable (fun x => v x+W x)
  firstMoment : Integrable (fun x => (v x+W x)*|x|)
  mass_small : (∫ x, v x) < 2

namespace PotentialData
variable (d : PotentialData)

def density (x : ℝ) := d.v x+d.W x
def measure : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (d.density x))
def mv (x : ℝ) := d.v x/d.density x
def mw (x : ℝ) := d.W x/d.density x

theorem density_meas : Measurable d.density := (d.v_meas.add d.W_meas).measurable

instance : IsFiniteMeasure d.measure :=
  isFiniteMeasure_withDensity_ofReal d.density_integrable.hasFiniteIntegral

theorem measure_firstMoment : Integrable (fun x : ℝ => |x|) d.measure := by
  apply (integrable_withDensity_iff_integrable_smul'
    d.density_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  convert d.firstMoment using 1
  funext x
  change (ENNReal.ofReal (d.density x)).toReal * |x| = _
  rw [ENNReal.toReal_ofReal (show 0 ≤ d.density x from (d.density_pos x).le)]
  rfl

theorem mv_meas : StronglyMeasurable d.mv :=
  (d.v_meas.measurable.div d.density_meas).stronglyMeasurable

theorem mw_meas : StronglyMeasurable d.mw :=
  (d.W_meas.measurable.div d.density_meas).stronglyMeasurable

theorem mv_nonneg (x : ℝ) : 0 ≤ d.mv x := div_nonneg (d.v_nonneg x) (d.density_pos x).le
theorem mw_nonneg (x : ℝ) : 0 ≤ d.mw x := div_nonneg (d.W_nonneg x) (d.density_pos x).le

theorem mv_le_one (x : ℝ) : d.mv x ≤ 1 := by
  apply (div_le_one (d.density_pos x)).2
  exact le_add_of_nonneg_right (d.W_nonneg x)

theorem mw_le_one (x : ℝ) : d.mw x ≤ 1 := by
  apply (div_le_one (d.density_pos x)).2
  exact le_add_of_nonneg_left (d.v_nonneg x)

theorem mv_mass : (∫ x, d.mv x ∂d.measure) = ∫ x, d.v x := by
  rw [measure,integral_withDensity_eq_integral_toReal_smul d.density_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (ENNReal.ofReal (d.density x)).toReal * d.mv x = d.v x
    rw [ENNReal.toReal_ofReal (show 0 ≤ d.density x from (d.density_pos x).le),mv]
    field_simp [show d.density x ≠ 0 from (d.density_pos x).ne']

def G : Ltwo d.measure →L[ℂ] Ltwo d.measure := outgoingGreen d.measure d.measure_firstMoment
def V : Ltwo d.measure →L[ℂ] Ltwo d.measure :=
  weightedMul (realWeight d.mv) (realWeight_meas d.mv d.mv_meas) 1
    (realWeight_bound d.mv d.mv_nonneg d.mv_le_one)
def Wop : Ltwo d.measure →L[ℂ] Ltwo d.measure :=
  weightedMul (realWeight d.mw) (realWeight_meas d.mw d.mw_meas) 1
    (realWeight_bound d.mw d.mw_nonneg d.mw_le_one)

theorem inverse_exists :
    ∃ Q : Ltwo d.measure →L[ℂ] Ltwo d.measure,
      (1+d.G*d.V)*Q = 1 ∧ Q*(1+d.G*d.V) = 1 :=
  actual_outgoing_inverse d.measure d.mv d.mv_meas d.mv_nonneg d.mv_le_one d.measure_firstMoment
    (d.mv_mass.trans_lt d.mass_small)

def Q : Ltwo d.measure →L[ℂ] Ltwo d.measure := Classical.choose d.inverse_exists

theorem inv_left : (1+d.G*d.V)*d.Q = 1 := (Classical.choose_spec d.inverse_exists).1
theorem inv_right : d.Q*(1+d.G*d.V) = 1 := (Classical.choose_spec d.inverse_exists).2

def B : Ltwo d.measure →L[ℂ] Ltwo d.measure := d.Q*(d.G*d.Wop)

theorem B_equation : (1+d.G*d.V)*d.B = d.G*d.Wop := by
  rw [B,← mul_assoc,d.inv_left,one_mul]

theorem B_unique (T : Ltwo d.measure →L[ℂ] Ltwo d.measure)
    (h : (1+d.G*d.V)*T = d.G*d.Wop) : T = d.B := by
  calc
    T = d.Q*((1+d.G*d.V)*T) := by rw [← mul_assoc,d.inv_right,one_mul]
    _ = d.B := by rw [h,B]

theorem B_nuclear [nd : Nontrivial (Ltwo d.measure)] :
    ∃ P : NuclearPresentation (Ltwo d.measure), P.operator = d.B := by
  letI := nd
  obtain ⟨P,hP⟩ := relative_outgoing_nuclear d.measure d.measure_firstMoment
    (realWeight d.mw) (realWeight_meas d.mw d.mw_meas) 1
      (realWeight_bound d.mw d.mw_nonneg d.mw_le_one)
  refine ⟨P.leftMultiply d.Q,?_⟩
  rw [P.leftMultiply_operator,hP]
  rfl

theorem weighted_pencil [Nontrivial (Ltwo d.measure)] (σ z : ℂ) :
    (1+d.G*d.V)*(1-(σ*z) • d.B) = 1+d.G*d.V-(σ*z) • (d.G*d.Wop) :=
  by rw [mul_sub,mul_one,mul_smul_comm,B,← mul_assoc,d.inv_left,one_mul]

theorem B_apex [nd : Nontrivial (Ltwo d.measure)] {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo d.measure)) :
    let a := fun n : ℕ => 2*(∑' i, ⟪b i,(d.B^(n+1)) (b i)⟫_ℂ).re
    logD0 a 0 = -(deriv (F0 a) 0 / F0 a 0) ∧
    HasDerivAt (logD0 a) (logD1 a 0) 0 ∧
    HasDerivAt (logD1 a) (logD2 a 0) 0 ∧
    logD0 a 0 = 5/3*a 0 ∧
    logD1 a 0 - a 1 = Real.tan M15.Apex.alpha3 ^ 2*a 0^2 ∧
    Real.tan M15.Apex.alpha3 ^ 2*a 0^2 = 16/9*a 0^2 ∧
    logD2 a 0 / 2 = 5/3*a 2 + 80/27*a 0^3 := by
  letI := nd
  obtain ⟨P,hP⟩ := d.B_nuclear
  let r := 1/(1+2*‖P.operator‖)
  have hp : 0 ≤ ‖P.operator‖ := norm_nonneg _
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr : (2*‖P.operator‖)*r < 1 := by
    dsimp [r]
    rw [mul_one_div,(div_lt_one (by positivity))]
    linarith
  simpa only [hP] using P.nuclear_apex_basis b hr hrr

end PotentialData
end M15.Jost522.Fredholm
