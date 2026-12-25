import M15_Jost540_CompactCutoff

/-! A general variational threshold theorem for a bounded positive
zero-energy solution and a strictly positive coupling weight. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.FormThreshold
open M15.CompactCutoff
variable (u du V W : ℝ → ℝ)
def potential (s : ℝ) (x : ℝ) := V x-s*W x
def formIntegrand (s : ℝ) (g dg : ℝ → ℝ) (x : ℝ) :=
  dg x^2+potential V W s x*g x^2

theorem potential_cont (hV : Continuous V) (hW : Continuous W) (s : ℝ) :
    Continuous (potential V W s) := hV.sub (continuous_const.mul hW)

theorem formIntegrand_cont (hV : Continuous V) (hW : Continuous W) (s : ℝ)
    {g dg : ℝ → ℝ} (hg : Continuous g) (hdg : Continuous dg) :
    Continuous (formIntegrand V W s g dg) :=
  (hdg.pow 2).add ((potential_cont V W hV hW s).mul (hg.pow 2))

theorem interval_form_difference (hV : Continuous V) (hW : Continuous W)
    (s t : ℝ) {g dg : ℝ → ℝ} (hg : Continuous g) (hdg : Continuous dg) (a b : ℝ) :
    (∫ x in a..b, formIntegrand V W s g dg x) =
      (∫ x in a..b, formIntegrand V W t g dg x) -
      (s-t)*(∫ x in a..b, W x*g x^2) := by
  have he (x : ℝ) : formIntegrand V W s g dg x =
      formIntegrand V W t g dg x-(s-t)*(W x*g x^2) := by
    simp [formIntegrand,potential]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub
    ((formIntegrand_cont V W hV hW t hg hdg).intervalIntegrable _ _)
    ((continuous_const.mul (hW.mul (hg.pow 2))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

theorem subcritical_interval_nonnegative (hV : Continuous V) (hW : Continuous W)
    (hW0 : ∀ x, 0 ≤ W x) (s t : ℝ) (hst : s ≤ t)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    (hu0 : ∀ x, 0 < u x)
    {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (a b : ℝ) (hab : a ≤ b) (hga : g a=0) (hgb : g b=0) :
    0 ≤ ∫ x in a..b, formIntegrand V W s g dg x := by
  rw [interval_form_difference V W hV hW s t
    (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt) hdg a b]
  have hc := M15.GroundState.energy_nonnegative_for_test u du (potential V W t) g dg a b hab
    hu hdu hg (potential_cont V W hV hW t) hdg hu0 hga hgb
  have hw : 0 ≤ ∫ x in a..b, W x*g x^2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => mul_nonneg (hW0 x) (sq_nonneg _))
  change 0 ≤ ∫ x in a..b, formIntegrand V W t g dg x at hc
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) hw).trans hc)

def cutoffTest (R : ℝ) (x : ℝ) := u x*cutoff R x
def cutoffTestSlope (R : ℝ) (x : ℝ) := du x*cutoff R x+u x*cutoffSlope R x

theorem cutoffTest_deriv (hu : ∀ x, HasDerivAt u (du x) x) (R x : ℝ) :
    HasDerivAt (cutoffTest u R) (cutoffTestSlope u du R x) x :=
  (hu x).mul (cutoff_deriv R x)

theorem cutoffTest_cont (hu : Continuous u) (R : ℝ) : Continuous (cutoffTest u R) :=
  hu.mul (cutoff_cont R)

theorem cutoffTestSlope_cont (hu : Continuous u) (hdu : Continuous du) (R : ℝ) :
    Continuous (cutoffTestSlope u du R) :=
  (hdu.mul (cutoff_cont R)).add (hu.mul (cutoffSlope_cont R))

theorem cutoffTest_zero {R x : ℝ} (hR : 0 < R) (hx : R ≤ |x|) :
    cutoffTest u R x = 0 := by simp [cutoffTest,cutoff_zero_outside hR hx]

theorem cutoffTestSlope_zero {R x : ℝ} (hR : 0 < R) (hx : R ≤ |x|) :
    cutoffTestSlope u du R x = 0 := by
  simp [cutoffTestSlope,cutoff_zero_outside hR hx,cutoffSlope_zero_outside hR hx]

theorem cutoffTest_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffTest u R) :=
  (cutoff_compact hR).mul_left

theorem cutoffTestSlope_compact {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffTestSlope u du R) := by
  apply HasCompactSupport.intro' (K := Icc (-R) R) isCompact_Icc isClosed_Icc
  intro x hx
  apply cutoffTestSlope_zero u du hR
  by_contra! h
  exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩

theorem critical_cutoff_energy (hV : Continuous V) (hW : Continuous W) (t : ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    {R : ℝ} (hR : 0 < R) :
    (∫ x in -R..R, formIntegrand V W t (cutoffTest u R) (cutoffTestSlope u du R) x) =
      ∫ x in -R..R, u x^2*cutoffSlope R x^2 := by
  exact M15.GroundState.zero_boundary_identity u du (potential V W t)
    (cutoff R) (cutoffSlope R) (-R) R hu hdu (cutoff_deriv R)
    (potential_cont V W hV hW t) (cutoffSlope_cont R)
    (cutoff_zero_outside hR (by simp [abs_of_pos hR]))
    (cutoff_zero_outside hR (by simp [abs_of_pos hR]))

theorem cutoff_energy_upper (hu : Continuous u) (hu0 : ∀ x, 0 < u x)
    {B R : ℝ} (hB : 0 < B) (hub : ∀ x, u x ≤ B) (hR : 0 < R) :
    (∫ x in -R..R, u x^2*cutoffSlope R x^2) ≤ 32*B^2/R := by
  have hab : -R ≤ R := by linarith
  have hint := intervalIntegral.integral_mono_on hab
    ((hu.pow 2).mul ((cutoffSlope_cont R).pow 2) |>.intervalIntegrable (-R) R)
    (continuous_const.intervalIntegrable (-R) R :
      IntervalIntegrable (fun _ : ℝ => B^2*(4/R)^2) volume (-R) R)
    (fun x hx => by
      have h1 : u x^2 ≤ B^2 := by nlinarith [hu0 x,hub x]
      have h2 := cutoffSlope_bound hR (abs_le.mpr hx)
      have h3 : cutoffSlope R x^2 ≤ (4/R)^2 := by
        nlinarith [sq_abs (cutoffSlope R x),abs_nonneg (cutoffSlope R x)]
      exact mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∫ _ in -R..R, B^2*(4/R)^2 := hint
    _ = 32*B^2/R := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      field_simp [hR.ne']; ring

def coreMass := ∫ x in (-1:ℝ)..1, W x*u x^2

theorem coreMass_pos (hu : Continuous u) (hW : Continuous W)
    (hu0 : ∀ x, 0 < u x) (hW0 : ∀ x, 0 < W x) :
    0 < coreMass u W :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hW.mul (hu.pow 2)).intervalIntegrable (-1) 1)
    (fun x _ => mul_pos (hW0 x) (sq_pos_of_pos (hu0 x))) (by norm_num)

theorem cutoff_mass_lower (hu : Continuous u) (hW : Continuous W) (hW0 : ∀ x, 0 ≤ W x)
    {R : ℝ} (hR : 2 ≤ R) :
    coreMass u W/4 ≤ ∫ x in -R..R, W x*(cutoffTest u R x)^2 := by
  let f := fun x => W x*(cutoffTest u R x)^2
  let g := fun x => (1/4:ℝ)*(W x*u x^2)
  have hf : Continuous f := hW.mul ((cutoffTest_cont u hu R).pow 2)
  have hg : Continuous g := continuous_const.mul (hW.mul (hu.pow 2))
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1:ℝ)≤1)
    (hg.intervalIntegrable (-1) 1) (hf.intervalIntegrable (-1) 1) (fun x hx => by
      have hb := cutoff_lower_core hR (abs_le.mpr hx)
      dsimp [f,g,cutoffTest]
      rw [mul_pow,← mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg (hW0 x) (sq_nonneg (u x)))])
  have h2 := intervalIntegral.integral_mono_interval (μ:=volume) (f:=f)
    (by linarith : -R≤(-1:ℝ)) (by norm_num : (-1:ℝ)≤1) (by linarith : (1:ℝ)≤R)
    (ae_of_all _ fun x => mul_nonneg (hW0 x) (sq_nonneg _)) (hf.intervalIntegrable (-R) R)
  calc
    coreMass u W/4 = ∫ x in (-1:ℝ)..1, g x := by
      unfold g coreMass
      rw [intervalIntegral.integral_const_mul]
      ring
    _ ≤ ∫ x in (-1:ℝ)..1, f x := h1
    _ ≤ ∫ x in -R..R, f x := h2

theorem supercritical_cutoff_negative (hV : Continuous V) (hW : Continuous W)
    (hW0 : ∀ x, 0 < W x) (s t : ℝ) (hst : t < s)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    (hu0 : ∀ x, 0 < u x)
    (hub : ∃ B : ℝ, 0 < B ∧ ∀ x, u x ≤ B) :
    ∃ R : ℝ, 2 ≤ R ∧
      (∫ x in -R..R, formIntegrand V W s (cutoffTest u R) (cutoffTestSlope u du R) x) < 0 := by
  obtain ⟨B,hB,hbound⟩ := hub
  have huC : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hduC : Continuous du := continuous_iff_continuousAt.mpr fun x => (hdu x).continuousAt
  have hA := coreMass_pos u W huC hW hu0 hW0
  let A := (s-t)*coreMass u W/4
  have hA0 : 0 < A := div_pos (mul_pos (sub_pos.mpr hst) hA) (by norm_num)
  let R := 2+ (32*B^2/A)
  have hR : 2 ≤ R := by
    dsimp [R]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) (sq_nonneg B)) hA0.le]
  have hR0 : 0 < R := by linarith
  refine ⟨R,hR,?_⟩
  rw [interval_form_difference V W hV hW s t (cutoffTest_cont u huC R)
    (cutoffTestSlope_cont u du huC hduC R)]
  rw [critical_cutoff_energy u du V W hV hW t hu hdu hR0]
  have hE := cutoff_energy_upper u huC hu0 hB hbound hR0
  have hM := cutoff_mass_lower u W huC hW (fun x => (hW0 x).le) hR
  have hM' := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hst.le)
  have hsmall : 32*B^2/R < A := by
    rw [div_lt_iff₀ hR0]
    dsimp [R]
    rw [mul_add, mul_comm A (32*B^2/A), div_mul_cancel₀ _ hA0.ne']
    linarith
  dsimp [A] at hsmall
  linarith

theorem supercritical_full_negative (hV : Continuous V) (hW : Continuous W)
    (hW0 : ∀ x, 0 < W x) (s t : ℝ) (hst : t < s)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (potential V W t x*u x) x)
    (hu0 : ∀ x, 0 < u x)
    (hub : ∃ B : ℝ, 0 < B ∧ ∀ x, u x ≤ B) :
    ∃ g dg : ℝ → ℝ, (∀ x, HasDerivAt g (dg x) x) ∧ Continuous dg ∧
      HasCompactSupport g ∧ HasCompactSupport dg ∧
      (∫ x, formIntegrand V W s g dg x) < 0 := by
  obtain ⟨R,hR,hneg⟩ := supercritical_cutoff_negative u du V W hV hW hW0 s t hst hu hdu hu0 hub
  have hR0 : 0 < R := by linarith
  have huC := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hduC := continuous_iff_continuousAt.mpr fun x => (hdu x).continuousAt
  refine ⟨cutoffTest u R,cutoffTestSlope u du R,cutoffTest_deriv u du hu R,
    cutoffTestSlope_cont u du huC hduC R,cutoffTest_compact u hR0,
    cutoffTestSlope_compact u du hR0,?_⟩
  have hs : Function.support (formIntegrand V W s (cutoffTest u R) (cutoffTestSlope u du R)) ⊆
      Ioc (-R) R := by
    intro x hx
    by_contra hn
    have hz : R ≤ |x| := by
      by_contra! hh
      exact hn ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
    exact hx (by simp [formIntegrand,cutoffTest_zero u hR0 hz,cutoffTestSlope_zero u du hR0 hz])
  rwa [← intervalIntegral.integral_eq_integral_of_support_subset hs]

end M15.FormThreshold
