import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Reflection across a regular throat, including the derivative at the
reflection point. No differential equation at zero is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace M15.EvenODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def evenExtension (f : ℝ → E) (x : ℝ) : E := f |x|
def primitive (f : ℝ → E) (x : ℝ) : E := ∫ t in (0:ℝ)..x, f t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in theorem evenExtension_even (f : ℝ → E) (x : ℝ) :
    evenExtension f (-x) = evenExtension f x := by simp [evenExtension]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in theorem evenExtension_positive (f : ℝ → E) {x : ℝ} (hx : 0 ≤ x) :
    evenExtension f x = f x := by simp [evenExtension, abs_of_nonneg hx]
omit [NormedSpace ℝ E] [CompleteSpace E] in theorem evenExtension_cont {f : ℝ → E} (hf : Continuous f) :
    Continuous (evenExtension f) := hf.comp continuous_abs

theorem primitive_deriv {f : ℝ → E} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem primitive_cont {f : ℝ → E} (hf : Continuous f) :
    Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv hf x).continuousAt

omit [CompleteSpace E] in theorem primitive_of_even {f : ℝ → E} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    primitive f (-x) = -primitive f x := by
  have h := intervalIntegral.integral_comp_neg (f := f) (a := (0:ℝ)) (b := x)
  simp only [neg_zero] at h
  simp_rw [hf] at h
  unfold primitive
  rw [h, intervalIntegral.integral_symm]

omit [CompleteSpace E] in theorem primitive_of_odd {f : ℝ → E} (hf : ∀ x, f (-x) = -f x) (x : ℝ) :
    primitive f (-x) = primitive f x := by
  have h := intervalIntegral.integral_comp_neg (f := f) (a := (0:ℝ)) (b := x)
  simp only [neg_zero] at h
  simp_rw [hf, intervalIntegral.integral_neg] at h
  unfold primitive
  rw [← neg_neg (∫ t in (0:ℝ)..-x, f t), ← intervalIntegral.integral_symm, ← h, neg_neg]

theorem primitive_agrees_positive {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x > 0, HasDerivAt f (g x) x) {x : ℝ} (hx : 0 ≤ x) :
    primitive g x = f x - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hf.continuousOn
    (fun t ht => hd t ht.1) (hg.intervalIntegrable 0 x)

def reflectedSlope (h : ℝ → E) := primitive (evenExtension h)

theorem reflectedSlope_deriv {h : ℝ → E} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (reflectedSlope h) (evenExtension h x) x :=
  primitive_deriv (evenExtension_cont hh) x

theorem reflectedSlope_cont {h : ℝ → E} (hh : Continuous h) :
    Continuous (reflectedSlope h) := primitive_cont (evenExtension_cont hh)

omit [CompleteSpace E] in theorem reflectedSlope_odd (h : ℝ → E) (x : ℝ) :
    reflectedSlope h (-x) = -reflectedSlope h x :=
  primitive_of_even (evenExtension_even h) x

omit [CompleteSpace E] in theorem reflectedSlope_zero (h : ℝ → E) : reflectedSlope h 0 = 0 := by
  simp [reflectedSlope,primitive]

theorem reflectedSlope_positive {g h : ℝ → E} (hg : Continuous g) (hh : Continuous h)
    (hd : ∀ x > 0, HasDerivAt g (h x) x) (hg0 : g 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : reflectedSlope h x = g x := by
  unfold reflectedSlope primitive
  calc
    (∫ t in (0:ℝ)..x, evenExtension h t) = ∫ t in (0:ℝ)..x, h t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact evenExtension_positive h ht.1
    _ = g x - g 0 := primitive_agrees_positive hg hh hd hx
    _ = g x := by rw [hg0,sub_zero]

theorem evenExtension_eq_primitive {f g h : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ x > 0, HasDerivAt f (g x) x)
    (hgh : ∀ x > 0, HasDerivAt g (h x) x) (hg0 : g 0 = 0) (x : ℝ) :
    evenExtension f x = f 0 + primitive (reflectedSlope h) x := by
  have hpos (y : ℝ) (hy : 0 ≤ y) :
      primitive (reflectedSlope h) y = f y - f 0 := by
    unfold primitive
    calc
      (∫ t in (0:ℝ)..y, reflectedSlope h t) = ∫ t in (0:ℝ)..y, g t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hy] at ht
        exact reflectedSlope_positive hg hh hgh hg0 ht.1
      _ = f y - f 0 := primitive_agrees_positive hf hg hfg hy
  rcases le_total 0 x with hx|hx
  · rw [evenExtension_positive f hx, hpos x hx, add_sub_cancel]
  · rw [← evenExtension_even f x, evenExtension_positive f (neg_nonneg.mpr hx)]
    rw [← primitive_of_odd (reflectedSlope_odd h) x, hpos (-x) (neg_nonneg.mpr hx), add_sub_cancel]

theorem evenExtension_deriv {f g h : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ x > 0, HasDerivAt f (g x) x)
    (hgh : ∀ x > 0, HasDerivAt g (h x) x) (hg0 : g 0 = 0) (x : ℝ) :
    HasDerivAt (evenExtension f) (reflectedSlope h x) x := by
  have he : evenExtension f = fun x => f 0 + primitive (reflectedSlope h) x :=
    funext (evenExtension_eq_primitive hf hg hh hfg hgh hg0)
  rw [he]
  exact (primitive_deriv (reflectedSlope_cont hh) x).const_add _

theorem evenExtension_second_deriv {f g h : ℝ → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ x > 0, HasDerivAt f (g x) x)
    (hgh : ∀ x > 0, HasDerivAt g (h x) x) (hg0 : g 0 = 0) (x : ℝ) :
    deriv (deriv (evenExtension f)) x = evenExtension h x := by
  have he : deriv (evenExtension f) = reflectedSlope h :=
    funext fun y => (evenExtension_deriv hf hg hh hfg hgh hg0 y).deriv
  rw [he]
  exact (reflectedSlope_deriv hh x).deriv
end M15.EvenODE
