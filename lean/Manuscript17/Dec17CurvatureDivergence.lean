import Mathlib
noncomputable section
namespace Manuscript17.Dec17CurvatureDivergence
open Real Set MeasureTheory intervalIntegral Filter
/-! M17 thm:m17-curvature-area. Quantitative singular-end curvature
and truncated curvature integrals for the already identified altitude
density. The conformal curvature computation and area evaluation are
not repeated. The classical integral comparison is taken from Mathlib. -/
def K (u : ℝ) := 3+4/u^4
def A (u : ℝ) := u^2/(2-u^2)^2
def density (u : ℝ) := K u*A u
def rhoSq (u : ℝ) := u^2/(2-u^2)
def renorm (u : ℝ) := (3*u^4+4)/(2-u^2)^2

theorem denominator_range (u : ℝ) (h : 0≤u) (h' : u≤1) :
    1≤2-u^2 ∧ 2-u^2≤2 := by constructor <;> nlinarith [mul_nonneg h (sub_nonneg.mpr h')]
theorem denominator_square_range (u : ℝ) (h : 0≤u) (h' : u≤1) :
    1≤(2-u^2)^2 ∧ (2-u^2)^2≤4 := by
  obtain ⟨h1,h2⟩ := denominator_range u h h'
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤3-u^2 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤4-u^2 by linarith)]
theorem area_density_sandwich (u : ℝ) (h : 0≤u) (h' : u≤1) :
    u^2/4≤A u ∧ A u≤u^2 := by
  obtain ⟨h1,h2⟩ := denominator_square_range u h h'
  unfold A
  constructor
  · exact div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) h2
  · apply (div_le_iff₀ (by linarith : 0<(2-u^2)^2)).2
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)]
theorem curvature_density_formula (u : ℝ) (hu : 0<u) (hu' : u≤1) :
    density u=(3*u^4+4)/(u^2*(2-u^2)^2) := by
  have hd : 2-u^2≠0 := by linarith [(denominator_range u hu.le hu').1]
  unfold density K A
  field_simp [hu.ne',hd] <;> ring
theorem renorm_identity (u : ℝ) (hu : 0<u) (hu' : u≤1) : u^2*density u=renorm u := by
  rw [curvature_density_formula u hu hu']
  unfold renorm
  have hd : 2-u^2≠0 := by linarith [(denominator_range u hu.le hu').1]
  field_simp [hu.ne',hd] <;> ring
theorem renorm_deficit (u : ℝ) (hu : 0≤u) (hu' : u≤1) :
    renorm u-1=2*u^2*(u^2+2)/(2-u^2)^2 := by
  have hd : 2-u^2≠0 := by linarith [(denominator_range u hu hu').1]
  unfold renorm
  field_simp [hd] <;> ring
theorem renorm_lower (u : ℝ) (hu : 0≤u) (hu' : u≤1) : 1≤renorm u := by
  have h := renorm_deficit u hu hu'
  have hp : 0≤2*u^2*(u^2+2)/(2-u^2)^2 := by positivity
  linarith
theorem renorm_error_bound (u : ℝ) (hu : 0≤u) (hu' : u≤1) :
    renorm u-1≤6*u^2 := by
  rw [renorm_deficit u hu hu']
  have h1 := (denominator_square_range u hu hu').1
  have hs : u^2≤1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  apply (div_le_iff₀ (by linarith : 0<(2-u^2)^2)).2
  nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hs),
    mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)]
theorem renorm_continuous_zero : ContinuousAt renorm 0 := by
  unfold renorm
  fun_prop (disch := norm_num)
theorem renorm_zero : renorm 0=1 := by norm_num [renorm]
theorem singular_asymptotic (X : ℕ→ℝ) (hX : Tendsto X atTop (nhds 0))
    (h : ∀ n, 0<X n ∧ X n≤1) :
    Tendsto (fun n => (X n)^2*density (X n)) atTop (nhds 1) := by
  have he : (fun n => (X n)^2*density (X n)) = (fun n => renorm (X n)) :=
    funext fun n => renorm_identity _ (h n).1 (h n).2
  rw [he]
  simpa [Function.comp_def,renorm_zero] using renorm_continuous_zero.tendsto.comp hX
theorem density_lower (u : ℝ) (hu : 0<u) (hu' : u≤1) : 1/u^2≤density u := by
  have h := renorm_lower u hu.le hu'
  rw [← renorm_identity u hu hu'] at h
  exact (div_le_iff₀ (sq_pos_of_ne_zero hu.ne')).2 (by linarith)
theorem density_upper (u : ℝ) (hu : 0<u) (hu' : u≤1) : density u≤1/u^2+6 := by
  have h := renorm_error_bound u hu.le hu'
  rw [← renorm_identity u hu hu'] at h
  have hp := sq_pos_of_ne_zero hu.ne'
  have hh : density u-6≤1/u^2 := (le_div_iff₀ hp).2 (by nlinarith only [h])
  linarith
theorem density_error (u : ℝ) (hu : 0<u) (hu' : u≤1) :
    0≤density u-1/u^2 ∧ density u-1/u^2≤6 := by
  constructor <;> linarith [density_lower u hu hu',density_upper u hu hu']
theorem density_continuous (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    ContinuousOn density (Icc a 1) := by
  intro u hu
  have hp : 0<u := ha.trans_le hu.1
  have hd : 2-u^2≠0 := by linarith [(denominator_range u hp.le hu.2).1]
  unfold density K A
  exact (by fun_prop (disch := positivity) : ContinuousAt (fun u : ℝ => (3+4/u^4)*(u^2/(2-u^2)^2)) u).continuousWithinAt
theorem density_integrable (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    IntervalIntegrable density volume a 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha']
  exact density_continuous a ha ha'
theorem reciprocal_integrable (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    IntervalIntegrable (fun u : ℝ => 1/u^2) volume a 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha']
  intro u hu
  have hp : 0<u := ha.trans_le hu.1
  exact (by fun_prop (disch := positivity) : ContinuousAt (fun u : ℝ => 1/u^2) u).continuousWithinAt
theorem reciprocal_primitive (u : ℝ) (hu : 0<u) :
    HasDerivAt (fun x : ℝ => -1/x) (1/u^2) u := by
  convert (hasDerivAt_const u (-1:ℝ)).div (hasDerivAt_id u) hu.ne' using 1
  · funext x
    simp [Pi.div_apply,id_eq,div_eq_mul_inv]
  · simp [id_eq] <;> ring
theorem reciprocal_integral (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    (∫ u in a..(1:ℝ),1/u^2)=1/a-1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => -1/x) (fun u hu => reciprocal_primitive u (ha.trans_le ((uIcc_of_le ha' ▸ hu).1)))
    (reciprocal_integrable a ha ha')]
  norm_num
  ring
theorem truncated_curvature_lower (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    1/a-1≤∫ u in a..(1:ℝ),density u := by
  rw [← reciprocal_integral a ha ha']
  apply intervalIntegral.integral_mono_on ha' (reciprocal_integrable a ha ha') (density_integrable a ha ha')
  intro u hu
  exact density_lower u (ha.trans_le hu.1) hu.2
theorem truncated_curvature_upper (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    (∫ u in a..(1:ℝ),density u)≤1/a-1+6*(1-a) := by
  calc
    _ ≤ ∫ u in a..(1:ℝ), (1/u^2+6) := by
      apply intervalIntegral.integral_mono_on ha' (density_integrable a ha ha')
        ((reciprocal_integrable a ha ha').add (continuous_const.intervalIntegrable _ _))
      intro u hu
      exact density_upper u (ha.trans_le hu.1) hu.2
    _ = _ := by
      rw [intervalIntegral.integral_add (reciprocal_integrable a ha ha') (continuous_const.intervalIntegrable _ _),
        reciprocal_integral a ha ha',intervalIntegral.integral_const,smul_eq_mul]
      ring
theorem curvature_unbounded (B : ℝ) : ∃ a ∈ Ioc (0:ℝ) 1, B < ∫ u in a..(1:ℝ),density u := by
  let a := 1/(|B| + 2)
  have hp : 0 < |B| + 2 := by positivity
  have ha : 0<a := by dsimp [a]; positivity
  have ha' : a≤1 := by dsimp [a]; apply (div_le_iff₀ hp).2; linarith [abs_nonneg B]
  refine ⟨a,⟨ha,ha'⟩,?_⟩
  have h := truncated_curvature_lower a ha ha'
  have he : 1/a=|B| + 2 := by dsimp [a]; field_simp [hp.ne']
  rw [he] at h
  linarith [le_abs_self B]
theorem total_curvature_unbounded (B : ℝ) :
    ∃ a ∈ Ioc (0:ℝ) 1, B < 2*Real.pi*(∫ u in a..(1:ℝ),density u) := by
  obtain ⟨a,ha,h⟩ := curvature_unbounded (B/(2*Real.pi))
  refine ⟨a,ha,?_⟩
  have hp : 0<2*Real.pi := by positivity
  have he := (div_lt_iff₀ hp).mp h
  nlinarith only [he]
theorem radial_curvature_identity (u : ℝ) (hu : 0<u) (hu' : u≤1) :
    K u=4+2/rhoSq u+1/(rhoSq u)^2 := by
  have hd : 2-u^2≠0 := by linarith [(denominator_range u hu.le hu').1]
  unfold K rhoSq
  field_simp [hu.ne',hd] <;> ring
theorem spectral_half_angle (r θ : ℝ) (hr : 0≤r) (h : Real.cos θ=2*r^2-1) :
    r=|Real.cos (θ/2)| := by
  have hh := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring,h] at hh
  have he : r^2=(Real.cos (θ/2))^2 := by nlinarith only [hh]
  have hs := congrArg Real.sqrt he
  rwa [Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg hr] at hs
#print axioms denominator_range
#print axioms denominator_square_range
#print axioms area_density_sandwich
#print axioms curvature_density_formula
#print axioms renorm_identity
#print axioms renorm_deficit
#print axioms renorm_lower
#print axioms renorm_error_bound
#print axioms renorm_continuous_zero
#print axioms renorm_zero
#print axioms singular_asymptotic
#print axioms density_lower
#print axioms density_upper
#print axioms density_error
#print axioms density_continuous
#print axioms density_integrable
#print axioms reciprocal_integrable
#print axioms reciprocal_primitive
#print axioms reciprocal_integral
#print axioms truncated_curvature_lower
#print axioms truncated_curvature_upper
#print axioms curvature_unbounded
#print axioms total_curvature_unbounded
#print axioms radial_curvature_identity
#print axioms spectral_half_angle
end Manuscript17.Dec17CurvatureDivergence
