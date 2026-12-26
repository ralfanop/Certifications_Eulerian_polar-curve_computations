import M15_V574H_TailMass
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy-Goursat for rectangles on the actual pole-free Eulerian end.
The path integral of the continued Jacobian is independent of the two
rectangular routes, and agrees with the original proper distance on
the real end. -/
noncomputable section
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry

def stripEnd (R B : ℝ) : Set ℂ := {z | R ≤ z.re ∧ |z.im| ≤ B}

theorem stripEnd_rectangle {R B : ℝ} {z w : ℂ}
    (hz : z ∈ stripEnd R B) (hw : w ∈ stripEnd R B) :
    ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) ⊆ stripEnd R B := by
  intro v hv
  change R ≤ z.re ∧ |z.im| ≤ B at hz
  change R ≤ w.re ∧ |w.im| ≤ B at hw
  rw [Complex.mem_reProdIm,Set.uIcc,Set.uIcc] at hv
  refine ⟨(le_min hz.1 hw.1).trans hv.1.1,?_⟩
  rw [abs_le] at hz hw ⊢
  exact ⟨(le_min hz.2.1 hw.2.1).trans hv.2.1,hv.2.2.trans (max_le hz.2.2 hw.2.2)⟩

theorem end_rect_integral_zero (k : ℝ) (n : ℕ) (R B : ℝ)
    (hEnd : ∀ z ∈ stripEnd R B, z ∈ outer k n) {z w : ℂ}
    (hz : z ∈ stripEnd R B) (hw : w ∈ stripEnd R B) :
    (∫ x : ℝ in z.re..w.re, Jplus k n (x + z.im * I)) -
    (∫ x : ℝ in z.re..w.re, Jplus k n (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, Jplus k n (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, Jplus k n (z.re + y * I)) = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z w
    (fun v hv => (Jplus_analytic k n (hEnd v (stripEnd_rectangle hz hw hv))).differentiableAt.differentiableWithinAt)

theorem shifted_rect_routes (k : ℝ) (n : ℕ) (R B : ℝ)
    (hEnd : ∀ z ∈ stripEnd R B, z ∈ outer k n)
    {a b y : ℝ} (ha : R ≤ a) (hb : R ≤ b) (hy : |y| ≤ B) :
    (∫ x : ℝ in a..b, Jplus k n x) + I*(∫ t : ℝ in (0:ℝ)..y, Jplus k n (shifted t b)) =
      I*(∫ t : ℝ in (0:ℝ)..y, Jplus k n (shifted t a)) + (∫ x : ℝ in a..b, Jplus k n (shifted y x)) := by
  have hB : 0 ≤ B := (abs_nonneg y).trans hy
  have hz : (a:ℂ) ∈ stripEnd R B := by simpa [stripEnd] using And.intro ha hB
  have hw : shifted y b ∈ stripEnd R B := by simpa [stripEnd,shifted_re,shifted_im] using And.intro hb hy
  have hh := end_rect_integral_zero k n R B hEnd hz hw
  simp only [Complex.ofReal_re,Complex.ofReal_im,shifted_re,shifted_im,Complex.ofReal_zero,zero_mul,add_zero,
    smul_eq_mul] at hh
  unfold shifted
  linear_combination hh

def continuedDistance (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (x y : ℝ) : ℂ :=
  ((scaledGenerator k hk n).distance x : ℂ) +
      I*(∫ t : ℝ in (0:ℝ)..y, Jplus k n (shifted t x))

theorem continuedDistance_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (x : ℝ) :
    continuedDistance k hk n x 0 = ((scaledGenerator k hk n).distance x:ℂ) := by
  simp [continuedDistance]

theorem continuedDistance_horizontal (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (R B : ℝ)
    (hR : 0 < R) (hEnd : ∀ z ∈ stripEnd R B, z ∈ outer k n)
    {a b y : ℝ} (ha : R ≤ a) (hb : R ≤ b) (hy : |y| ≤ B) :
    continuedDistance k hk n b y - continuedDistance k hk n a y =
      ∫ x : ℝ in a..b, Jplus k n (shifted y x) := by
  let g := scaledGenerator k hk n
  have hB : 0 ≤ B := (abs_nonneg y).trans hy
  have hreal (u : ℝ) (hu : u ∈ [[a,b]]) : Jplus k n u = (g.D u:ℂ) := by
    have hRu : R ≤ u := (le_min ha hb).trans hu.1
    exact Jplus_real k hk n (hR.trans_le hRu) (hEnd u (by simpa [stripEnd] using And.intro hRu hB))
  have hi : (∫ x : ℝ in a..b, Jplus k n x) = ((g.distance b - g.distance a:ℝ):ℂ) := by
    rw [intervalIntegral.integral_congr hreal,intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => g.distance_deriv x)
      (g.D_cont.intervalIntegrable a b)]
  have hr := shifted_rect_routes k n R B hEnd ha hb hy
  rw [hi,Complex.ofReal_sub] at hr
  unfold continuedDistance
  change (g.distance b:ℂ)+_ - ((g.distance a:ℂ)+_) = _
  linear_combination hr

theorem eulerian_end_coordinate {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ a b y : ℝ, R ≤ a → R ≤ b → |y| ≤ B →
      continuedDistance k hk.le n b y - continuedDistance k hk.le n a y =
        ∫ x : ℝ in a..b, Jplus k n (shifted y x) := by
  obtain ⟨R,hR,h⟩ := strip_regular_right hk hn B
  exact ⟨R,hR,fun a b y ha hb hy =>
    continuedDistance_horizontal k hk.le n R B hR (fun z hz => (h z hz.1 hz.2).2.1) ha hb hy⟩

end M15.Normalized.ComplexGeometry
