import M15_Jost522_ExplicitProfile
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Interval
namespace M15.Jost522.Fredholm.Eulerian

def D (u : ℝ) := Real.sqrt (1+hp u^2)
theorem D_sq (u : ℝ) : D u^2 = 1+hp u^2 :=
  Real.sq_sqrt (by positivity)
theorem D_pos (u : ℝ) : 0 < D u := Real.sqrt_pos.2 (by positivity)
theorem D_ge_one (u : ℝ) : 1 ≤ D u := by
  nlinarith [D_sq u,D_pos u,sq_nonneg (hp u)]
theorem D_even (u : ℝ) : D (-u) = D u := by simp [D,hp_odd]
theorem hp_cont : Continuous hp := continuous_iff_continuousAt.mpr fun u => (hp_deriv u).continuousAt
theorem h_cont : Continuous h := continuous_iff_continuousAt.mpr fun u => (h_deriv u).continuousAt
theorem hpp_cont : Continuous hpp := (continuous_const.mul (f1_cont.pow 2)).add ((continuous_const.mul f_cont).mul f2_cont)
theorem D_cont : Continuous D := by unfold D; exact Real.continuous_sqrt.comp (continuous_const.add (hp_cont.pow 2))

def distance (u : ℝ) := ∫ t in (0:ℝ)..u, D t
theorem distance_deriv (u : ℝ) : HasDerivAt distance (D u) u :=
  intervalIntegral.integral_hasDerivAt_right (D_cont.intervalIntegrable _ _) D_cont.stronglyMeasurable.stronglyMeasurableAtFilter D_cont.continuousAt
theorem distance_cont : Continuous distance :=
  continuous_iff_continuousAt.mpr fun u => (distance_deriv u).continuousAt
theorem distance_strictMono : StrictMono distance :=
  strictMono_of_deriv_pos fun u => by rw [(distance_deriv u).deriv]; exact D_pos u
theorem distance_zero : distance 0 = 0 := by simp [distance]
theorem distance_ge {u : ℝ} (hu : 0 ≤ u) : u ≤ distance u := by
  have hd := intervalIntegral.integral_mono_on (μ := volume) hu (continuous_const.intervalIntegrable 0 u)
    (D_cont.intervalIntegrable 0 u) (fun t _ => D_ge_one t)
  simpa [distance] using hd
theorem distance_odd (u : ℝ) : distance (-u) = -distance u := by
  unfold distance
  have he := intervalIntegral.integral_comp_neg (f := D) (a := u) (b := 0)
  rw [neg_zero] at he
  simp only [D_even] at he
  rw [← he,intervalIntegral.integral_symm]
theorem distance_surjective : Function.Surjective distance := by
  intro x
  let a := |x|
  have ha : 0 ≤ a := abs_nonneg x
  have hupper := distance_ge ha
  have hlower : distance (-a) ≤ x := by rw [distance_odd]; linarith [neg_abs_le x]
  have hright : x ≤ distance a := (le_abs_self x).trans hupper
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (by linarith : -a ≤ a) distance_cont.continuousOn ⟨hlower,hright⟩
  exact ⟨y,hy⟩

def distanceIso : ℝ ≃o ℝ := distance_strictMono.orderIsoOfSurjective distance distance_surjective
def U (x : ℝ) := distanceIso.symm x
theorem distance_U (x : ℝ) : distance (U x) = x := distanceIso.apply_symm_apply x
theorem U_distance (u : ℝ) : U (distance u) = u := distanceIso.symm_apply_apply u
theorem U_cont : Continuous U := distanceIso.symm.continuous
theorem U_strictMono : StrictMono U := distanceIso.symm.strictMono
theorem U_zero : U 0 = 0 := by simpa only [distance_zero] using U_distance 0
theorem U_pos {x : ℝ} (hx : 0 < x) : 0 < U x := by rw [← U_zero]; exact U_strictMono hx
theorem U_odd (x : ℝ) : U (-x) = -U x := by
  apply distance_strictMono.injective
  rw [distance_U,distance_odd,distance_U]
theorem U_deriv (x : ℝ) : HasDerivAt U (D (U x))⁻¹ x :=
  (distance_deriv (U x)).of_local_left_inverse U_cont.continuousAt (D_pos _).ne'
    (Eventually.of_forall distance_U)

def r (x : ℝ) := h (U x)
def p (x : ℝ) := hp (U x)/D (U x)
def q (x : ℝ) := hpp (U x)/(D (U x))^4

theorem r_ge_one (x : ℝ) : 1 ≤ r x := h_ge_one _
theorem r_pos (x : ℝ) : 0 < r x := zero_lt_one.trans_le (r_ge_one x)
theorem r_zero : r 0 = 1 := by simp [r,U_zero,h_zero]
theorem p_zero : p 0 = 0 := by simp [p,U_zero,hp_zero]
theorem r_even (x : ℝ) : r (-x) = r x := by simp [r,U_odd,h_even]
theorem p_odd (x : ℝ) : p (-x) = -p x := by simp [p,U_odd,hp_odd,D_even,neg_div]
theorem q_even (x : ℝ) : q (-x) = q x := by simp [q,U_odd,hpp_even,D_even]
theorem q_pos (x : ℝ) : 0 < q x :=
  div_pos (zero_lt_one.trans_le (hpp_ge_one _)) (pow_pos (D_pos _) _)
theorem p_sq_lt_one (x : ℝ) : p x^2 < 1 := by
  unfold p
  rw [div_pow,div_lt_one (pow_pos (D_pos _) _),D_sq]
  linarith
theorem p_abs_lt_one (x : ℝ) : |p x| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith [p_sq_lt_one x]
theorem p_range (x : ℝ) (hx : 0 < x) : 0 < p x ∧ p x < 1 :=
  ⟨div_pos (hp_pos (U_pos hx)) (D_pos _), (abs_lt.mp (p_abs_lt_one x)).2⟩
theorem r_deriv (x : ℝ) : HasDerivAt r (p x) x := by
  convert (h_deriv (U x)).comp x (U_deriv x) using 1

theorem D_deriv (u : ℝ) : HasDerivAt D (hp u*hpp u/D u) u := by
  have hh : HasDerivAt (fun t => 1+hp t^2) (2*hp u*hpp u) u := by
    convert ((hp_deriv u).pow 2).const_add 1 using 1
    ring
  convert (Real.hasDerivAt_sqrt (by positivity : 1+hp u^2 ≠ 0)).comp u hh using 1
  unfold D
  field_simp [show Real.sqrt (1+hp u^2) ≠ 0 from (D_pos u).ne']
  ring

theorem p_deriv (x : ℝ) : HasDerivAt p (q x) x := by
  have hd := ((hp_deriv (U x)).div (D_deriv (U x)) (D_pos _).ne').comp x (U_deriv x)
  convert hd using 1
  unfold q
  generalize hD : D (U x) = d
  have hd' : d ≠ 0 := hD ▸ (D_pos (U x)).ne'
  have hs := D_sq (U x)
  rw [hD] at hs
  field_simp [hd']
  ring_nf
  rw [show d^6 = d^4*d^2 by ring,hs]
  ring

theorem q_cont : Continuous q := (hpp_cont.comp U_cont).div ((D_cont.comp U_cont).pow 4)
  (fun _ => pow_ne_zero _ (D_pos _).ne')

theorem p_strictMono : StrictMono p :=
  strictMono_of_deriv_pos fun x => by rw [(p_deriv x).deriv]; exact q_pos x

theorem q_integrable : Integrable q := by
  apply integrable_of_intervalIntegral_norm_bounded (a := fun n : ℝ => -n) (b := id) (l := atTop) 2
  · intro n
    exact (q_cont.intervalIntegrable (-n) n).1
  · exact tendsto_neg_atTop_atBot
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
    have he : (∫ t in -n..n, ‖q t‖) = p n-p (-n) := by
      rw [show (fun t => ‖q t‖) = q by funext t; exact Real.norm_of_nonneg (q_pos t).le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p_deriv t) (q_cont.intervalIntegrable _ _)
    change (∫ t in -n..n, ‖q t‖) ≤ 2
    rw [he]
    linarith [(abs_lt.mp (p_abs_lt_one n)).2,(abs_lt.mp (p_abs_lt_one (-n))).1]

theorem r_prime : deriv r = p := funext fun x => (r_deriv x).deriv
theorem r_second : deriv (deriv r) = q := by rw [r_prime]; exact funext fun x => (p_deriv x).deriv

theorem r_exact (u : ℝ) (hu : u ≠ 0) :
    r (distance u) = 1+4*Real.sinh (u/(2*s))^4/(u/(2*s))^2 := by
  rw [r,U_distance,h_formula u hu]

end M15.Jost522.Fredholm.Eulerian
