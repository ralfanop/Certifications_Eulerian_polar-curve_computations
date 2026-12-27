import M15_V607F_ConcreteInverseSource
import M15_V590S_RayRescaling

/-! Exact real-ray normalization. The proper-distance dilation removes
all frequency dependence from the nonlinear Volterra kernel and weight. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

def scaledCoordinate (g : Generator) (x t : ℝ) : ℝ := g.distance t/g.distance x

theorem scaledCoordinate_strictMono (g : Generator) {x : ℝ} (hx : 0 < x) :
    StrictMono (scaledCoordinate g x) :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (hx.trans_le (g.distance_ge hx.le))).mpr (g.distance_strictMono h)

theorem scaledCoordinate_eq_one (g : Generator) {x : ℝ} (hx : 0 < x) :
    scaledCoordinate g x x=1 :=
  div_self (hx.trans_le (g.distance_ge hx.le)).ne'

theorem scaledCoordinate_point (g : Generator) {x : ℝ} (hx : 0 < x) (s : ℝ) :
    scaledCoordinate g x (rayScaledPoint g x s)=s := by
  unfold scaledCoordinate rayScaledPoint
  rw [g.distance_U,mul_comm,mul_div_cancel_right₀ _ (hx.trans_le (g.distance_ge hx.le)).ne']

theorem scaledPoint_coordinate (g : Generator) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    rayScaledPoint g x (scaledCoordinate g x t)=t := by
  unfold rayScaledPoint scaledCoordinate
  rw [mul_comm (g.distance x),div_mul_cancel₀ _ (hx.trans_le (g.distance_ge hx.le)).ne',g.U_distance]

theorem scaledCoordinate_image (g : Generator) {x : ℝ} (hx : 0 < x) :
    scaledCoordinate g x '' Ioi x=Ioi 1 := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [mem_Ioi,← scaledCoordinate_eq_one g hx]
    exact scaledCoordinate_strictMono g hx ht
  · intro hs
    refine ⟨rayScaledPoint g x s,?_ ,scaledCoordinate_point g hx s⟩
    apply (scaledCoordinate_strictMono g hx).lt_iff_lt.mp
    rw [scaledCoordinate_point g hx,scaledCoordinate_eq_one g hx]
    exact hs

theorem scaledIntegral_change (g : Generator) {x : ℝ} (hx : 0 < x) (F : ℝ → ℂ) :
    (∫ s in Ioi (1:ℝ), F s) =
      ∫ t in Ioi x, (g.D t/g.distance x:ℝ) • F (scaledCoordinate g x t) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s:=Ioi x) (f:=scaledCoordinate g x)
    (f':=fun t => g.D t/g.distance x) measurableSet_Ioi
    (fun t _ => ((g.distance_deriv t).div_const (g.distance x)).hasDerivWithinAt)
    (scaledCoordinate_strictMono g hx).injective.injOn F
  rw [scaledCoordinate_image g hx] at h
  refine h.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_of_nonneg (div_nonneg (g.D_pos t).le (hx.trans_le (g.distance_ge hx.le)).le)]

def fixedPhase (s v : ℝ) : ℂ :=
  if s < v then Complex.exp ((-2*(v-s):ℝ):ℂ) else 0

def fixedScale (s : ℝ) : ℝ := max 1 s

def fixedKernel (s v : ℝ) : ℂ :=
  fixedPhase s v * ((fixedScale s:ℂ)/(fixedScale v:ℂ))^3

def fixedWeight (v : ℝ) : ℂ := -1/(fixedScale v:ℂ)^3

def fixedDensity (v : ℝ) : ℂ := 1/(fixedScale v:ℂ)^4

def fixedSource (p : ℝ → ℂ) (s : ℝ) : ℂ :=
  (fixedScale s:ℂ)^3*applyKernel (volume.restrict (Ioi (1:ℝ))) fixedPhase fixedDensity p s

def fixedRadialCoefficient (p : ℝ → ℂ) (j : ℕ) (s : ℝ) : ℂ :=
  radialCoefficient (volume.restrict (Ioi (1:ℝ))) fixedKernel fixedWeight (fixedSource p) j s

theorem fixedScale_pos (s : ℝ) : 0 < fixedScale s := zero_lt_one.trans_le (le_max_left _ _)

theorem fixedScale_eq {s : ℝ} (hs : 1 ≤ s) : fixedScale s=s := max_eq_right hs

theorem fixedPhase_norm (s v : ℝ) : ‖fixedPhase s v‖ ≤ 1 := by
  by_cases h : s<v
  · rw [fixedPhase,if_pos h,Complex.norm_exp,Complex.ofReal_re,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  · simp [fixedPhase,h]

theorem fixedPhase_meas : StronglyMeasurable (fun p : ℝ × ℝ => fixedPhase p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => Complex.exp ((-2*(p.2-p.1):ℝ):ℂ)) := by fun_prop
  exact h.stronglyMeasurable.indicator (measurableSet_lt measurable_fst measurable_snd)

theorem fixedKernel_norm (s v : ℝ) : ‖fixedKernel s v‖ ≤ 1 := by
  by_cases h : s<v
  · rw [fixedKernel,norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (fixedScale_pos s).le,Real.norm_of_nonneg (fixedScale_pos v).le]
    exact (mul_le_mul (fixedPhase_norm s v)
      (pow_le_one₀ (div_nonneg (fixedScale_pos s).le (fixedScale_pos v).le)
      ((div_le_one (fixedScale_pos v)).mpr (max_le_max_left _ h.le))) (pow_nonneg (div_nonneg (fixedScale_pos s).le (fixedScale_pos v).le) _) zero_le_one).trans_eq (by norm_num)
  · simp [fixedKernel,fixedPhase,h]

theorem fixedScale_cont : Continuous fixedScale := continuous_const.max continuous_id

theorem fixedKernel_meas : StronglyMeasurable (fun p : ℝ × ℝ => fixedKernel p.1 p.2) := by
  exact fixedPhase_meas.mul (((Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_fst)).measurable.div
      (Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_snd)).measurable).stronglyMeasurable.pow 3)

theorem fixedWeight_meas : StronglyMeasurable fixedWeight :=
  (measurable_const.div ((Complex.continuous_ofReal.comp fixedScale_cont).measurable.pow_const 3)).stronglyMeasurable

theorem fixedDensity_meas : StronglyMeasurable fixedDensity :=
  (measurable_const.div ((Complex.continuous_ofReal.comp fixedScale_cont).measurable.pow_const 4)).stronglyMeasurable

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {x : ℝ} {hk : 0 < k}
variable (d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)))

def rescaledPotential (s : ℝ) : ℂ :=
  d.normalizedPotential x (rayScaledPoint (scaledGenerator k hk.le n) x s)

theorem realCoordinate {t : ℝ} (ht : d.R ≤ t) :
    d.coordinate t=((scaledGenerator k hk.le n).distance t:ℂ) := by
  rw [d.coordinate_exact ht,continuedDistance_real]

theorem realJac {t : ℝ} (ht : d.R ≤ t) :
    d.jac t=((scaledGenerator k hk.le n).D t:ℂ) := by
  unfold jac rayJac
  rw [max_eq_right ht]
  simpa [shifted] using Jplus_real k hk.le n (d.Rpos.trans_le ht) (by simpa [shifted] using d.ray_outer ht)

theorem rescaledPhase_eq (hx : 0 < x) (hd : d.R ≤ x) {t u : ℝ} (ht : x ≤ t) (hu : x ≤ u) :
    d.causalPhase t u = fixedPhase (scaledCoordinate (scaledGenerator k hk.le n) x t)
      (scaledCoordinate (scaledGenerator k hk.le n) x u) := by
  let g := scaledGenerator k hk.le n
  have he := (scaledCoordinate_strictMono g hx).lt_iff_lt (a:=t) (b:=u)
  by_cases h : t<u
  · rw [causalPhase,if_pos h,fixedPhase,if_pos (he.mpr h),riccatiPhase,d.realCoordinate (hd.trans ht),d.realCoordinate (hd.trans hu)]
    congr 1
    unfold scaledCoordinate
    push_cast
    have hp : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast (hx.trans_le (g.distance_ge hx.le)).ne'
    change 2*I*(I/(g.distance x:ℂ))*((g.distance u:ℂ)-(g.distance t:ℂ)) = -2*((g.distance u:ℂ)/(g.distance x:ℂ)-(g.distance t:ℂ)/(g.distance x:ℂ))
    rw [mul_assoc (2:ℂ) I,← mul_div_assoc I I,I_mul_I]
    field_simp [hp]
    all_goals exact hk
  · rw [causalPhase,if_neg h,fixedPhase,if_neg (fun hh => h (he.mp hh))]

theorem rescaledKernel_eq (hx : 0 < x) (hd : d.R ≤ x) {t u : ℝ} (ht : x ≤ t) (hu : x ≤ u) :
    d.riccatiKernel (rayScale (scaledGenerator k hk.le n) x) t u =
      fixedKernel (scaledCoordinate (scaledGenerator k hk.le n) x t) (scaledCoordinate (scaledGenerator k hk.le n) x u) := by
  let g := scaledGenerator k hk.le n
  have hp : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have ht' : 1 ≤ scaledCoordinate g x t := (scaledCoordinate_eq_one g hx).ge.trans ((scaledCoordinate_strictMono g hx).monotone ht)
  have hu' : 1 ≤ scaledCoordinate g x u := (scaledCoordinate_eq_one g hx).ge.trans ((scaledCoordinate_strictMono g hx).monotone hu)
  rw [riccatiKernel,fixedKernel,d.rescaledPhase_eq hx hd ht hu,rayScale_eq _ ht,rayScale_eq _ hu,fixedScale_eq ht',fixedScale_eq hu']
  congr 1
  apply congrArg (fun z : ℂ => z^3)
  unfold scaledCoordinate
  push_cast
  have hxne : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hune : (g.distance u:ℂ) ≠ 0 := by exact_mod_cast (hp.trans_le (g.distance_strictMono.monotone hu)).ne'
  change (g.distance t:ℂ)/(g.distance u:ℂ) = ((g.distance t:ℂ)/(g.distance x:ℂ))/((g.distance u:ℂ)/(g.distance x:ℂ))
  field_simp [hxne,hune]
  all_goals exact hk

theorem rescaledWeight_eq (hx : 0 < x) (hd : d.R ≤ x) {u : ℝ} (hu : x ≤ u) :
    d.radialWeight x u = ((scaledGenerator k hk.le n).D u/(scaledGenerator k hk.le n).distance x:ℝ) •
      fixedWeight (scaledCoordinate (scaledGenerator k hk.le n) x u) := by
  let g := scaledGenerator k hk.le n
  have hp : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hu' : 1 ≤ scaledCoordinate g x u := (scaledCoordinate_eq_one g hx).ge.trans ((scaledCoordinate_strictMono g hx).monotone hu)
  unfold radialWeight riccatiWeight fixedWeight
  rw [d.realJac (hd.trans hu),rayScale_eq _ hu,fixedScale_eq hu',Complex.real_smul]
  unfold scaledCoordinate
  push_cast
  have hxne : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hune : (g.distance u:ℂ) ≠ 0 := by exact_mod_cast (hp.trans_le (g.distance_strictMono.monotone hu)).ne'
  change (g.distance x:ℂ)^2*(-(g.D u:ℂ)/(g.distance u:ℂ)^3) = ((g.D u:ℂ)/(g.distance x:ℂ))*(-1/((g.distance u:ℂ)/(g.distance x:ℂ))^3)
  field_simp [hxne,hune] <;> first | exact hk | ring
  all_goals exact hk

end RayData
end M15.Normalized.ComplexGeometry
