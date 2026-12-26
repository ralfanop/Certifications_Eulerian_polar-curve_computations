import M15_V590J_ShiftAsymptotics
import M15_V590J_ContourBoundary

/-! A genuine Eulerian proper-distance contour obtained by shifting
the complex generator, not by imposing an affine coordinate ansatz.
The projected distance is monotone on a sufficiently far right ray. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval ENNReal
namespace M15.Normalized.ComplexGeometry

def phase (k : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  Complex.exp ((2*(n:ℂ)*(k:ℂ))*(y:ℂ)*I)

theorem shifted_J_projected_positive {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (y : ℝ) {q : ℂ} (hq : 0 < (q*phase k n y).im) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, 0 ≤ (q*Jplus k n (shifted y x)).im := by
  have ht := (Jplus_shift_ratio hk hn y).const_mul q
  have hp := Complex.continuous_im.continuousAt.tendsto.comp ht
  have hhalf : (q*phase k n y).im/2 < (q*phase k n y).im := by linarith
  obtain ⟨S,hS⟩ := eventually_atTop.mp (tendsto_const_nhds.eventually_lt hp hhalf)
  obtain ⟨T,hT,htail⟩ := strip_regular_right_estimates hk hn |y|
  let g := scaledGenerator k hk.le n
  refine ⟨max S T,hT.trans_le (le_max_right _ _),fun x hx => ?_⟩
  have hxT := (le_max_right S T).trans hx
  have hxS := (le_max_left S T).trans hx
  have houter : (x:ℂ) ∈ outer k n :=
    lt_of_lt_of_le (by norm_num) (htail x (by simpa using hxT) (by simp)).2.1
  have hj := Jplus_real k hk.le n (hT.trans_le hxT) houter
  -- Positive real denominator does not change the sign of the imaginary part.
  have hj' : Jplus k n x = (g.D x:ℂ) := hj
  have hh := hS x hxS
  change (q*phase k n y).im/2 < (q*(Jplus k n (shifted y x)/Jplus k n x)).im at hh
  rw [hj',← mul_div_assoc,Complex.div_ofReal_im] at hh
  have hd := g.D_pos x
  have hh' := (lt_div_iff₀ hd).mp hh
  exact (mul_nonneg (by linarith : 0 ≤ (q*phase k n y).im/2) hd.le).trans hh'.le

theorem phase_contains_lower {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : 0 < y) (hangle : 2*(n:ℝ)*k*y < Real.pi) :
    ∃ q : ℂ, 0 < q.re ∧ q.im < 0 ∧ 0 < (q*phase k n y).im := by
  let θ := 2*(n:ℝ)*k*y
  have hθ : 0 < θ := by positivity
  let t := Real.sin θ/2
  have ht : 0 < t := div_pos (Real.sin_pos_of_pos_of_lt_pi hθ hangle) two_pos
  let q : ℂ := 1-(t:ℂ)*I
  have hph : phase k n y = Complex.exp ((θ:ℂ)*I) := by
    unfold phase θ; push_cast; ring
  have hre : (phase k n y).re = Real.cos θ := by rw [hph,Complex.exp_re]; simp [Complex.mul_re,Complex.mul_im]
  have him : (phase k n y).im = Real.sin θ := by rw [hph,Complex.exp_im]; simp [Complex.mul_re,Complex.mul_im]
  refine ⟨q,by simp [q,Complex.mul_re],by simpa [q,Complex.mul_im] using ht,?_⟩
  rw [Complex.mul_im,hre,him]
  simp only [q,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero,sub_self,zero_sub,one_mul]
  have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) ht.le
  dsimp [t] at hh ⊢
  linarith [Real.sin_pos_of_pos_of_lt_pi hθ hangle]

def rayJac (k : ℝ) (n : ℕ) (y R x : ℝ) : ℂ :=
  Jplus k n (shifted y (max R x))

theorem rayJac_cont (k : ℝ) (n : ℕ) (y R : ℝ)
    (hreg : ∀ x ≥ R, shifted y x ∈ outer k n) :
    Continuous (rayJac k n y R) := by
  have hc : Continuous (fun x : ℝ => shifted y (max R x)) :=
    (shifted_cont y).comp (continuous_const.max continuous_id)
  exact (show ContinuousOn (Jplus k n) (outer k n) from fun z hz =>
    (Jplus_analytic k n hz).continuousAt.continuousWithinAt).comp_continuous hc
      (fun x => hreg _ (le_max_left _ _))

def rayDistance (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (y R x : ℝ) : ℂ :=
  continuedDistance k hk n R y + ∫ u in R..max R x, rayJac k n y R u

theorem rayDistance_exact (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (y R B : ℝ) (hR : 0 < R)
    (hEnd : ∀ z ∈ stripEnd R B, z ∈ outer k n) (hy : |y| ≤ B)
    {x : ℝ} (hx : R ≤ x) :
    rayDistance k hk n y R x = continuedDistance k hk n x y := by
  rw [rayDistance,max_eq_right hx]
  have h := continuedDistance_horizontal k hk n R B hR hEnd le_rfl hx hy
  have he : (∫ u in R..x, rayJac k n y R u) = ∫ u in R..x, Jplus k n (shifted y u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [rayJac,max_eq_right (by rw [uIcc_of_le hx] at hu; exact hu.1)]
  rw [he,← h]
  ring

theorem rayDistance_cont (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (y R : ℝ)
    (hreg : ∀ x ≥ R, shifted y x ∈ outer k n) : Continuous (rayDistance k hk n y R) := by
  have hc := rayJac_cont k n y R hreg
  have hI : Continuous (fun b : ℝ => ∫ u in R..b, rayJac k n y R u) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable R b)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  exact continuous_const.add (hI.comp (continuous_const.max continuous_id))

theorem rayDistance_deriv (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (y R : ℝ)
    (hreg : ∀ x ≥ R, shifted y x ∈ outer k n) {x : ℝ} (hx : R < x) :
    HasDerivAt (rayDistance k hk n y R) (Jplus k n (shifted y x)) x := by
  have hc := rayJac_cont k n y R hreg
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable R x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (continuedDistance k hk n R y)
  rw [rayJac,max_eq_right hx.le] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with u hu
  rw [rayDistance,max_eq_right hu.le]

theorem rayDistance_gap (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (y R : ℝ)
    (hreg : ∀ x ≥ R, shifted y x ∈ outer k n) (q : ℂ)
    (hproj : ∀ x ≥ R, 0 ≤ (q*Jplus k n (shifted y x)).im)
    {x t : ℝ} (hxt : x ≤ t) :
    0 ≤ (q*(rayDistance k hk n y R t-rayDistance k hk n y R x)).im := by
  have hc := rayJac_cont k n y R hreg
  have he : rayDistance k hk n y R t-rayDistance k hk n y R x =
      ∫ u in max R x..max R t, rayJac k n y R u := by
    unfold rayDistance
    rw [add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [he,← intervalIntegral.integral_const_mul]
  change 0 ≤ Complex.imCLM (∫ u in max R x..max R t, q*rayJac k n y R u)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ ((continuous_const.mul hc).intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg (max_le_max_left _ hxt)
  intro u _
  exact hproj _ (le_max_left _ _)

end M15.Normalized.ComplexGeometry
