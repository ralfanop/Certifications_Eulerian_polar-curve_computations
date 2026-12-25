import M15_Jost540_FullLineODE

/-! A C¹ cutoff with exact compact support and a uniform derivative estimate. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.CompactCutoff

def clipSquare (x : ℝ) := (max 0 x)^2

theorem clipSquare_deriv (x : ℝ) :
    HasDerivAt clipSquare (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have h : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x := hasDerivAt_const x 0
    rw [max_eq_left hx.le,mul_zero]
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [clipSquare,max_eq_left (le_of_lt (show y < 0 from hy))]
  · subst x
    simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ => t⁻¹ • (clipSquare (0+t)-clipSquare 0)) = fun t => max 0 t := by
      funext y
      rcases le_or_gt y 0 with hy|hy
      · simp [clipSquare,max_eq_left hy]
      · simp only [zero_add,clipSquare,max_eq_right hy.le,max_self,zero_pow (by decide : 2≠0),sub_zero,
          smul_eq_mul]
        field_simp [hy.ne']
        ring
    rw [he]
    simpa only [max_self] using
      ((continuous_const.max continuous_id : Continuous (fun y : ℝ => max 0 y)).continuousAt
        (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · have h := (hasDerivAt_id x).pow 2
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using h
    rw [max_eq_right hx.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [clipSquare,max_eq_right (le_of_lt (show 0 < y from hy))]

def cutoff (R x : ℝ) := clipSquare (1-(x/R)^2)
def cutoffSlope (R x : ℝ) := 2 * max 0 (1-(x/R)^2) * (-2*x/R^2)

theorem cutoff_deriv (R x : ℝ) :
    HasDerivAt (cutoff R) (cutoffSlope R x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).div_const R).pow 2)
  have hd : HasDerivAt (fun y => 1-(y/R)^2) (-2*x/R^2) x := by
    convert h using 1
    simp only [id_eq,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
    by_cases hR : R=0
    · subst R; simp
    · field_simp [hR]
      exact Or.inl (by ring)
  exact (clipSquare_deriv (1-(x/R)^2)).comp x hd

theorem cutoff_cont (R : ℝ) : Continuous (cutoff R) :=
  continuous_iff_continuousAt.mpr fun x => (cutoff_deriv R x).continuousAt

theorem cutoffSlope_cont (R : ℝ) : Continuous (cutoffSlope R) := by
  unfold cutoffSlope
  fun_prop

theorem cutoff_nonneg (R x : ℝ) : 0 ≤ cutoff R x := sq_nonneg _

theorem cutoff_zero_outside {R x : ℝ} (hR : 0 < R) (hx : R ≤ |x|) :
    cutoff R x = 0 := by
  have h : R^2 ≤ x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have h' : 1 ≤ (x/R)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hR),one_mul]; exact h
  simp [cutoff,clipSquare,max_eq_left (sub_nonpos.mpr h')]

theorem cutoffSlope_zero_outside {R x : ℝ} (hR : 0 < R) (hx : R ≤ |x|) :
    cutoffSlope R x = 0 := by
  have h : R^2 ≤ x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have h' : 1 ≤ (x/R)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hR),one_mul]; exact h
  simp [cutoffSlope,max_eq_left (sub_nonpos.mpr h')]

theorem cutoff_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  apply HasCompactSupport.intro' (K := Icc (-R) R) isCompact_Icc isClosed_Icc
  intro x hx
  have hx' : R ≤ |x| := by
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
  exact cutoff_zero_outside hR hx'

theorem cutoff_eq_inside {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    cutoff R x = (1-(x/R)^2)^2 := by
  have h : x^2 ≤ R^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have h' : (x/R)^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hR),one_mul]; exact h
  simp [cutoff,clipSquare,max_eq_right (sub_nonneg.mpr h')]

theorem cutoffSlope_bound {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    |cutoffSlope R x| ≤ 4/R := by
  have hm : max 0 (1-(x/R)^2) ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg (x/R)])
  have hn : 0 ≤ max 0 (1-(x/R)^2) := le_max_left _ _
  rw [cutoffSlope,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg hn,abs_div,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0),
    abs_of_pos (sq_pos_of_pos hR),neg_neg]
  have h1 : 2*max 0 (1-(x/R)^2) ≤ 2 := by linarith
  have h2 : 2*|x|/R^2 ≤ 2/R := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    rw [show 2/R*R^2 = 2*R by field_simp [hR.ne']; ring]
    linarith
  calc
    2*max 0 (1-(x/R)^2)*(2*|x|/R^2) ≤ 2*(2/R) :=
      mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 4/R := by ring

theorem cutoff_lower_core {R x : ℝ} (hR : 2 ≤ R) (hx : |x| ≤ 1) :
    1/4 ≤ cutoff R x^2 := by
  have hR0 : 0 < R := by linarith
  have h : |x/R| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hR0,div_le_iff₀ hR0]
    linarith
  have hx2 : (x/R)^2 ≤ 1/4 := by nlinarith [sq_abs (x/R),abs_nonneg (x/R)]
  rw [cutoff_eq_inside hR0 (hx.trans (by linarith : (1:ℝ)≤R))]
  have hn : 3/4 ≤ 1-(x/R)^2 := by linarith
  have hq : (3/4:ℝ)^2 ≤ (1-(x/R)^2)^2 := by nlinarith
  nlinarith [sq_nonneg ((1-(x/R)^2)^2-9/16)]

end M15.CompactCutoff
