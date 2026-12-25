import M15_Jost540_NormalizedProfile
import M15_Jost522_ExplicitRadius

/-! General proper-distance realization for convex even generators,
instantiated for every normalized integer Eulerian order. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Interval
namespace M15.Normalized

structure Generator where
  h : ℝ → ℝ
  hp : ℝ → ℝ
  hpp : ℝ → ℝ
  h_deriv : ∀ u, HasDerivAt h (hp u) u
  hp_deriv : ∀ u, HasDerivAt hp (hpp u) u
  h_cont : Continuous h
  hp_cont : Continuous hp
  hpp_cont : Continuous hpp
  h_ge_one : ∀ u, 1 ≤ h u
  h_zero : h 0 = 1
  hp_zero : hp 0 = 0
  h_even : ∀ u, h (-u) = h u
  hp_odd : ∀ u, hp (-u) = -hp u
  hpp_even : ∀ u, hpp (-u) = hpp u
  hpp_ge_one : ∀ u, 1 ≤ hpp u
  hp_pos : ∀ {u}, 0 < u → 0 < hp u
  abs_le_h : ∀ u, |u| ≤ h u
  curvature_lower : ∀ u, 1 ≤ 2*h u*hpp u-(1+hp u^2)
  relative_bound : ∃ C : ℝ, 0 < C ∧ ∀ u, hpp u ≤ C*h u

def normalizedGenerator (n : ℕ) : Generator where
  h := h (scale n) n
  hp := hp (scale n) n
  hpp := hpp (scale n) n
  h_deriv := h_deriv _ _
  hp_deriv := hp_deriv _ _
  h_cont := h_cont _ _
  hp_cont := hp_cont _ _
  hpp_cont := hpp_cont _ _
  h_ge_one := h_ge_one _ _
  h_zero := h_zero _ _
  hp_zero := hp_zero _ _
  h_even := h_even _ _
  hp_odd := hp_odd _ _
  hpp_even := hpp_even _ _
  hpp_ge_one := hpp_ge_one (scale_nonneg n) n
  hp_pos := fun hu => hp_pos (scale_nonneg n) hu n
  abs_le_h := abs_le_h _ _
  curvature_lower := curvature_lower (scale_nonneg n) n
  relative_bound := hpp_relative_bound (scale_nonneg n) n

namespace Generator
variable (g : Generator)
def D (u : ℝ) := Real.sqrt (1+g.hp u^2)
theorem D_sq (u : ℝ) : (D g) u^2 = 1+g.hp u^2 :=
  Real.sq_sqrt (by positivity)
theorem D_pos (u : ℝ) : 0 < (D g) u := Real.sqrt_pos.2 (by positivity)
theorem D_ge_one (u : ℝ) : 1 ≤ (D g) u := by
  nlinarith [(D_sq g) u,(D_pos g) u,sq_nonneg (g.hp u)]
theorem D_even (u : ℝ) : (D g) (-u) = (D g) u := by simp [D,g.hp_odd]
theorem D_cont : Continuous (D g) := by unfold D; exact Real.continuous_sqrt.comp (continuous_const.add (g.hp_cont.pow 2))

def distance (u : ℝ) := ∫ t in (0:ℝ)..u, (D g) t
theorem distance_deriv (u : ℝ) : HasDerivAt (distance g) ((D g) u) u :=
  intervalIntegral.integral_hasDerivAt_right ((D_cont g).intervalIntegrable _ _) (D_cont g).stronglyMeasurable.stronglyMeasurableAtFilter (D_cont g).continuousAt
theorem distance_cont : Continuous (distance g) :=
  continuous_iff_continuousAt.mpr fun u => ((distance_deriv g) u).continuousAt
theorem distance_strictMono : StrictMono (distance g) :=
  strictMono_of_deriv_pos fun u => by rw [((distance_deriv g) u).deriv]; exact (D_pos g) u
theorem distance_zero : (distance g) 0 = 0 := by simp [distance]
theorem distance_ge {u : ℝ} (hu : 0 ≤ u) : u ≤ (distance g) u := by
  have hd := intervalIntegral.integral_mono_on (μ := volume) hu (continuous_const.intervalIntegrable 0 u)
    ((D_cont g).intervalIntegrable 0 u) (fun t _ => (D_ge_one g) t)
  simpa [distance] using hd
theorem distance_odd (u : ℝ) : (distance g) (-u) = -(distance g) u := by
  unfold distance
  have he := intervalIntegral.integral_comp_neg (f := (D g)) (a := u) (b := 0)
  rw [neg_zero] at he
  simp only [(D_even g)] at he
  rw [← he,intervalIntegral.integral_symm]
theorem distance_surjective : Function.Surjective (distance g) := by
  intro x
  let a := |x|
  have ha : 0 ≤ a := abs_nonneg x
  have hupper := (distance_ge g) ha
  have hlower : (distance g) (-a) ≤ x := by rw [(distance_odd g)]; linarith [neg_abs_le x]
  have hright : x ≤ (distance g) a := (le_abs_self x).trans hupper
  obtain ⟨y,_,hy⟩ := intermediate_value_Icc (by linarith : -a ≤ a) (distance_cont g).continuousOn ⟨hlower,hright⟩
  exact ⟨y,hy⟩

def distanceIso : ℝ ≃o ℝ := (distance_strictMono g).orderIsoOfSurjective (distance g) (distance_surjective g)
def U (x : ℝ) := (distanceIso g).symm x
theorem distance_U (x : ℝ) : (distance g) ((U g) x) = x := (distanceIso g).apply_symm_apply x
theorem U_distance (u : ℝ) : (U g) ((distance g) u) = u := (distanceIso g).symm_apply_apply u
theorem U_cont : Continuous (U g) := (distanceIso g).symm.continuous
theorem U_strictMono : StrictMono (U g) := (distanceIso g).symm.strictMono
theorem U_zero : (U g) 0 = 0 := by simpa only [(distance_zero g)] using (U_distance g) 0
theorem U_pos {x : ℝ} (hx : 0 < x) : 0 < (U g) x := by rw [← (U_zero g)]; exact (U_strictMono g) hx
theorem U_odd (x : ℝ) : (U g) (-x) = -(U g) x := by
  apply (distance_strictMono g).injective
  rw [(distance_U g),(distance_odd g),(distance_U g)]
theorem U_deriv (x : ℝ) : HasDerivAt (U g) ((D g) ((U g) x))⁻¹ x :=
  ((distance_deriv g) ((U g) x)).of_local_left_inverse (U_cont g).continuousAt ((D_pos g) _).ne'
    (Eventually.of_forall (distance_U g))

def r (x : ℝ) := g.h ((U g) x)
def p (x : ℝ) := g.hp ((U g) x)/(D g) ((U g) x)
def q (x : ℝ) := g.hpp ((U g) x)/((D g) ((U g) x))^4

theorem r_ge_one (x : ℝ) : 1 ≤ (r g) x := g.h_ge_one _
theorem r_pos (x : ℝ) : 0 < (r g) x := zero_lt_one.trans_le ((r_ge_one g) x)
theorem r_zero : (r g) 0 = 1 := by simp [r,(U_zero g),g.h_zero]
theorem p_zero : (p g) 0 = 0 := by simp [p,(U_zero g),g.hp_zero]
theorem r_even (x : ℝ) : (r g) (-x) = (r g) x := by simp [r,(U_odd g),g.h_even]
theorem p_odd (x : ℝ) : (p g) (-x) = -(p g) x := by simp [p,(U_odd g),g.hp_odd,(D_even g),neg_div]
theorem q_even (x : ℝ) : (q g) (-x) = (q g) x := by simp [q,(U_odd g),g.hpp_even,(D_even g)]
theorem q_pos (x : ℝ) : 0 < (q g) x :=
  div_pos (zero_lt_one.trans_le (g.hpp_ge_one _)) (pow_pos ((D_pos g) _) _)
theorem p_sq_lt_one (x : ℝ) : (p g) x^2 < 1 := by
  unfold p
  rw [div_pow,div_lt_one (pow_pos ((D_pos g) _) _),(D_sq g)]
  linarith
theorem p_abs_lt_one (x : ℝ) : |(p g) x| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith [(p_sq_lt_one g) x]
theorem p_range (x : ℝ) (hx : 0 < x) : 0 < (p g) x ∧ (p g) x < 1 :=
  ⟨div_pos (g.hp_pos ((U_pos g) hx)) ((D_pos g) _), (abs_lt.mp ((p_abs_lt_one g) x)).2⟩
theorem r_deriv (x : ℝ) : HasDerivAt (r g) ((p g) x) x := by
  convert (g.h_deriv ((U g) x)).comp x ((U_deriv g) x) using 1

theorem D_deriv (u : ℝ) : HasDerivAt (D g) (g.hp u*g.hpp u/(D g) u) u := by
  have hh : HasDerivAt (fun t => 1+g.hp t^2) (2*g.hp u*g.hpp u) u := by
    convert ((g.hp_deriv u).pow 2).const_add 1 using 1
    ring
  convert (Real.hasDerivAt_sqrt (by positivity : 1+g.hp u^2 ≠ 0)).comp u hh using 1
  unfold D
  field_simp [show Real.sqrt (1+g.hp u^2) ≠ 0 from ((D_pos g) u).ne']
  ring

theorem p_deriv (x : ℝ) : HasDerivAt (p g) ((q g) x) x := by
  have hd := ((g.hp_deriv ((U g) x)).div ((D_deriv g) ((U g) x)) ((D_pos g) _).ne').comp x ((U_deriv g) x)
  convert hd using 1
  unfold q
  generalize hD : (D g) ((U g) x) = d
  have hd' : d ≠ 0 := hD ▸ ((D_pos g) ((U g) x)).ne'
  have hs := (D_sq g) ((U g) x)
  rw [hD] at hs
  field_simp [hd']
  ring_nf
  rw [show d^6 = d^4*d^2 by ring,hs]
  ring

theorem q_cont : Continuous (q g) := (g.hpp_cont.comp (U_cont g)).div (((D_cont g).comp (U_cont g)).pow 4)
  (fun _ => pow_ne_zero _ ((D_pos g) _).ne')

theorem p_strictMono : StrictMono (p g) :=
  strictMono_of_deriv_pos fun x => by rw [((p_deriv g) x).deriv]; exact (q_pos g) x

theorem q_integrable : Integrable (q g) := by
  apply integrable_of_intervalIntegral_norm_bounded (a := fun n : ℝ => -n) (b := id) (l := atTop) 2
  · intro n
    exact ((q_cont g).intervalIntegrable (-n) n).1
  · exact tendsto_neg_atTop_atBot
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with n hn
    have he : (∫ t in -n..n, ‖(q g) t‖) = (p g) n-(p g) (-n) := by
      rw [show (fun t => ‖(q g) t‖) = (q g) by funext t; exact Real.norm_of_nonneg ((q_pos g) t).le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (p_deriv g) t) ((q_cont g).intervalIntegrable _ _)
    change (∫ t in -n..n, ‖(q g) t‖) ≤ 2
    rw [he]
    linarith [(abs_lt.mp ((p_abs_lt_one g) n)).2,(abs_lt.mp ((p_abs_lt_one g) (-n))).1]

theorem r_prime : deriv (r g) = (p g) := funext fun x => ((r_deriv g) x).deriv
theorem r_second : deriv (deriv (r g)) = (q g) := by rw [(r_prime g)]; exact funext fun x => ((p_deriv g) x).deriv

end Generator
end M15.Normalized
