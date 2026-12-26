import M15_V590K_Primitive

/-! A holomorphic primitive of the actual Eulerian proper-distance
Jacobian, agreeing with the previously constructed rectangular contour. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra

def halfStrip (R a b : ℝ) : Set ℂ := {z | R < z.re ∧ a < z.im ∧ z.im < b}

theorem halfStrip_open (R a b : ℝ) : IsOpen (halfStrip R a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

theorem halfStrip_convex (R a b : ℝ) : Convex ℝ (halfStrip R a b) := by
  intro z hz w hw u v hu hv huv
  change R < z.re ∧ a < z.im ∧ z.im < b at hz
  change R < w.re ∧ a < w.im ∧ w.im < b at hw
  change R < (u • z+v • w).re ∧ a < (u • z+v • w).im ∧ (u • z+v • w).im < b
  simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
  rcases eq_or_lt_of_le hu with h|h
  · have hv1 : v=1 := by linarith
    rw [← h,hv1]; simpa using hw
  · have h1 := mul_lt_mul_of_pos_left hz.1 h
    have h2 := mul_le_mul_of_nonneg_left hw.1.le hv
    have h3 := mul_lt_mul_of_pos_left hz.2.1 h
    have h4 := mul_le_mul_of_nonneg_left hw.2.1.le hv
    have h5 := mul_lt_mul_of_pos_left hz.2.2 h
    have h6 := mul_le_mul_of_nonneg_left hw.2.2.le hv
    constructor
    · calc
        R = u*R+v*R := by rw [← add_mul,huv,one_mul]
        _ < _ := add_lt_add_of_lt_of_le h1 h2
    constructor
    · calc
        a = u*a+v*a := by rw [← add_mul,huv,one_mul]
        _ < _ := add_lt_add_of_lt_of_le h3 h4
    · calc
        _ < u*b+v*b := add_lt_add_of_lt_of_le h5 h6
        _ = b := by rw [← add_mul,huv,one_mul]

theorem halfStrip_shift {R a b : ℝ} {z : ℂ} (hz : z ∈ halfStrip R a b)
    {t : ℝ} (ht : 0 ≤ t) : z+(t:ℂ) ∈ halfStrip R a b := by
  change R < z.re ∧ a < z.im ∧ z.im < b at hz
  change R < (z+(t:ℂ)).re ∧ a < (z+(t:ℂ)).im ∧ (z+(t:ℂ)).im < b
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  exact ⟨hz.1.trans_le (le_add_of_nonneg_right ht),hz.2⟩

theorem halfStrip_subset {R B : ℝ} :
    halfStrip R (-B) B ⊆ stripEnd R B := by
  intro z hz
  exact ⟨hz.1.le,abs_le.mpr ⟨hz.2.1.le,hz.2.2.le⟩⟩

theorem shifted_mem_halfStrip {R a b x y : ℝ} (hx : R < x) (hy : a < y) (hy' : y < b) :
    shifted y x ∈ halfStrip R a b := by
  simpa [halfStrip,shifted_re,shifted_im] using And.intro hx (And.intro hy hy')

def complexDistance (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (R : ℝ) (z : ℂ) :=
    ((scaledGenerator k hk n).distance (R+1):ℂ) + primitive ((R+1:ℝ):ℂ) (Jplus k n) z

theorem complexDistance_deriv {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {R B : ℝ}
    (hB : 0 < B) (hreg : ∀ z ∈ stripEnd R B, z ∈ outer k n)
    {z : ℂ} (hz : z ∈ halfStrip R (-B) B) :
    HasDerivAt (complexDistance k hk n R) (Jplus k n z) z := by
  have ha : ((R+1:ℝ):ℂ) ∈ halfStrip R (-B) B := by
    change R < (R+1:ℝ) ∧ -B < 0 ∧ 0 < B
    exact ⟨by linarith,by linarith,hB⟩
  have hf : AnalyticOnNhd ℂ (Jplus k n) (halfStrip R (-B) B) :=
    fun w hw => Jplus_analytic k n (hreg w (halfStrip_subset hw))
  exact (primitive_hasDeriv (halfStrip_convex _ _ _) (halfStrip_open _ _ _) ha hz hf).const_add _

theorem complexDistance_analytic {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {R B : ℝ}
    (hB : 0 < B) (hreg : ∀ z ∈ stripEnd R B, z ∈ outer k n) :
    AnalyticOnNhd ℂ (complexDistance k hk n R) (halfStrip R (-B) B) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn (halfStrip_open _ _ _)]
  exact fun z hz => (complexDistance_deriv hk hB hreg hz).differentiableAt.differentiableWithinAt

theorem complexDistance_anchor (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (R : ℝ) :
    complexDistance k hk n R ((R+1:ℝ):ℂ) = ((scaledGenerator k hk n).distance (R+1):ℂ) := by
  simp [complexDistance,primitive_anchor]

theorem complexDistance_real {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {R B x : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hreg : ∀ z ∈ stripEnd R B, z ∈ outer k n) (hx : R < x) :
    complexDistance k hk n R x = ((scaledGenerator k hk n).distance x:ℂ) := by
  let g := scaledGenerator k hk n
  have hm (t : ℝ) (ht : t ∈ [[R+1,x]]) : (t:ℂ) ∈ halfStrip R (-B) B := by
    change R < t ∧ -B < 0 ∧ 0 < B
    exact ⟨(lt_min (by linarith : R < R+1) hx).trans_le ht.1,by linarith,hB⟩
  have hd (t : ℝ) (ht : t ∈ [[R+1,x]]) :
      HasDerivAt (fun t : ℝ => complexDistance k hk n R t) (g.D t:ℂ) t := by
    have h := (complexDistance_deriv hk hB hreg (hm t ht)).scomp t Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have ht' : R < t := by simpa using (hm t ht).1
    rw [Jplus_real k hk n (hR.trans ht') (hreg _ (halfStrip_subset (hm t ht)))] at h
    simpa using h
  have hc : IntervalIntegrable (fun t : ℝ => (g.D t:ℂ)) volume (R+1) x :=
    (Complex.continuous_ofReal.comp g.D_cont).intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc
  rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => g.distance_deriv t) (g.D_cont.intervalIntegrable _ _),Complex.ofReal_sub,complexDistance_anchor] at hh
  change (g.distance x:ℂ)-(g.distance (R+1):ℂ) = _ at hh
  linear_combination -hh

theorem complexDistance_vertical {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {R B x y : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hreg : ∀ z ∈ stripEnd R B, z ∈ outer k n)
    (hx : R < x) (hy : |y| < B) :
    complexDistance k hk n R (shifted y x) = continuedDistance k hk n x y := by
  have hm (t : ℝ) (ht : t ∈ [[(0:ℝ),y]]) : shifted t x ∈ halfStrip R (-B) B := by
    have hy' := abs_lt.mp hy
    exact shifted_mem_halfStrip hx ((lt_min (by linarith : -B < 0) hy'.1).trans_le ht.1)
      (ht.2.trans_lt (max_lt (by linarith : 0 < B) hy'.2))
  have hd (t : ℝ) (ht : t ∈ [[(0:ℝ),y]]) :
      HasDerivAt (fun t : ℝ => complexDistance k hk n R (shifted t x)) (I*Jplus k n (shifted t x)) t := by
    have hs : HasDerivAt (fun t : ℝ => shifted t x) I t := by
      unfold shifted
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const I).const_add (x:ℂ)
    convert (complexDistance_deriv hk hB hreg (hm t ht)).scomp t hs using 1
  have hc : ContinuousOn (fun t : ℝ => Jplus k n (shifted t x)) [[(0:ℝ),y]] := by
    intro t ht
    have hs : Continuous (fun t : ℝ => shifted t x) := by unfold shifted; fun_prop
    have hJ : ContinuousAt (Jplus k n) (shifted t x) :=
      (Jplus_analytic k n (hreg _ (halfStrip_subset (hm t ht)))).continuousAt
    exact (hJ.comp (f:=fun t : ℝ => shifted t x) (x:=t) hs.continuousAt).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => I*Jplus k n (shifted t x)) volume 0 y :=
    (continuousOn_const.mul hc).intervalIntegrable
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at hh
  have h0 : shifted 0 x = (x:ℂ) := by simp [shifted]
  rw [h0,complexDistance_real hk hR hB hreg hx] at hh
  unfold continuedDistance
  linear_combination -hh

theorem complexDistance_horizontal {k : ℝ} (hk : 0 ≤ k) {n : ℕ} {R B : ℝ}
    (hB : 0 < B) (hreg : ∀ z ∈ stripEnd R B, z ∈ outer k n)
    {z : ℂ} (hz : z ∈ halfStrip R (-B) B) {t : ℝ} (ht : 0 ≤ t) :
    complexDistance k hk n R (z+(t:ℂ))-complexDistance k hk n R z =
      ∫ v in (0:ℝ)..t, Jplus k n (z+(v:ℂ)) := by
  have hm (v : ℝ) (hv : v ∈ [[(0:ℝ),t]]) : z+(v:ℂ) ∈ halfStrip R (-B) B := by
    rw [uIcc_of_le ht] at hv
    exact halfStrip_shift hz hv.1
  have hd (v : ℝ) (hv : v ∈ [[(0:ℝ),t]]) :
      HasDerivAt (fun v : ℝ => complexDistance k hk n R (z+(v:ℂ))) (Jplus k n (z+(v:ℂ))) v := by
    simpa using (complexDistance_deriv hk hB hreg (hm v hv)).scomp v
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_add z)
  have hc : ContinuousOn (fun v : ℝ => Jplus k n (z+(v:ℂ))) [[(0:ℝ),t]] := by
    intro v hv
    have hh : ContinuousAt (Jplus k n) (z+(v:ℂ)) :=
      (Jplus_analytic k n (hreg _ (halfStrip_subset (hm v hv)))).continuousAt
    exact (hh.comp (f:=fun v : ℝ => z+(v:ℂ)) (x:=v)
      (continuous_const.add Complex.continuous_ofReal).continuousAt).continuousWithinAt
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm

end M15.Normalized.ComplexGeometry
