import M15_Jost540_AnalyticClosure

/-! Even continuous nonnegative density profiles with finite mass and first moment.
No assumption of a small uncoupled mass is required. -/
noncomputable section
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm
structure Profile where
  v : ℝ → ℝ
  W : ℝ → ℝ
  v_meas : StronglyMeasurable v
  W_meas : StronglyMeasurable W
  v_nonneg : ∀ x, 0 ≤ v x
  W_nonneg : ∀ x, 0 ≤ W x
  density_pos : ∀ x, 0 < v x + W x
  density_integrable : Integrable (fun x => v x+W x)
  firstMoment : Integrable (fun x => (v x+W x)*|x|)
  v_cont : Continuous v
  W_cont : Continuous W
  v_even : ∀ x, v (-x) = v x
  W_even : ∀ x, W (-x) = W x

namespace Profile
variable (d : Profile)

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

theorem measure_univ_ne_zero : d.measure Set.univ ≠ 0 := by
  intro hz
  rw [Profile.measure,withDensity_apply_eq_zero d.density_meas.ennreal_ofReal] at hz
  have he : {x : ℝ | ENNReal.ofReal (d.density x) ≠ 0} = Set.univ := by
    ext x
    simp [ENNReal.ofReal_ne_zero_iff,show 0 < d.density x from d.density_pos x]
  rw [he,Set.univ_inter] at hz
  simp at hz

instance nontrivial : Nontrivial (Ltwo d.measure) := by
  let hf : MemLp (fun _ : ℝ => (1:ℂ)) 2 d.measure := memLp_const 1
  refine ⟨⟨hf.toLp _,0,?_⟩⟩
  intro he
  have h1 := hf.coeFn_toLp
  rw [he] at h1
  have h2 := (Lp.coeFn_zero ℂ 2 d.measure).symm.trans h1
  have h3 : ∀ᵐ _ : ℝ ∂d.measure, False := by
    filter_upwards [h2] with x hx
    exact zero_ne_one (show (0:ℂ) = 1 from hx)
  apply measure_univ_ne_zero
  simpa [ae_iff] using h3

theorem G_astra_nuclear : M15.Fredholm.Nuclear d.G := by
  obtain ⟨P,hP⟩ := outgoingGreen_nuclear d.measure d.measure_firstMoment
  rw [G,← hP]
  exact P.astra_nuclear


end Profile
end M15.Jost522.Fredholm
