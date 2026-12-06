import Mathlib
noncomputable section
open MeasureTheory Set
namespace Manuscript15.EWThinShellActualForm

theorem test_product_difference (u v u0 v0 : ℂ) (B C e : ℝ)
    (hu : ‖u‖ ≤ B) (hv0 : ‖v0‖ ≤ C)
    (hdu : ‖u-u0‖ ≤ e) (hdv : ‖v-v0‖ ≤ e) :
    ‖u*v-u0*v0‖ ≤ (B+C)*e := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hu
  have he : 0 ≤ e := (norm_nonneg _).trans hdu
  calc
    ‖u*v-u0*v0‖=‖u*(v-v0)+(u-u0)*v0‖ := by congr 1; ring
    _ ≤ ‖u*(v-v0)‖+‖(u-u0)*v0‖ := norm_add_le _ _
    _ ≤ B*e+e*C := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hu hdv (norm_nonneg _) hB)
        (mul_le_mul hdu hv0 (norm_nonneg _) he)
    _ = (B+C)*e := by ring

theorem actual_form_error (V : ℝ → ℝ) (hV : ∀ x, 0 ≤ V x)
    (hVi : Integrable V) (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfb : ∀ x, ‖f x‖ ≤ B) (g : ℝ → ℝ)
    (hg : Integrable g)
    (hdom : ∀ x, V x*‖f x-f 0‖ ≤ g x) :
    ‖(∫ x, (V x:ℂ)*f x) - (M:ℂ)*f 0‖ ≤
      (∫ x, g x)+|(∫ x,V x)-M| * B := by
  have hVc : AEStronglyMeasurable (fun x => (V x:ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hVi.aestronglyMeasurable
  have hI : Integrable (fun x => (V x:ℂ)*f x) := by
    apply (hVi.mul_const B).mono' (hVc.mul hf)
    filter_upwards [] with x
    change ‖(V x:ℂ)*f x‖ ≤ V x * B
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hV x)]
    exact mul_le_mul_of_nonneg_left (hfb x) (hV x)
  have hIc : Integrable (fun x => (V x:ℂ)) := by
    apply hVi.mono' hVc
    filter_upwards [] with x
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hV x)]
  have hI0 := hIc.mul_const (f 0)
  have heq : (∫ x, (V x:ℂ)*f x) - (∫ x, (V x:ℂ)*f 0) =
      ∫ x, (V x:ℂ)*(f x-f 0) := by
    rw [← integral_sub hI hI0]
    congr 1
    funext x
    ring
  have hfirst : ‖(∫ x, (V x:ℂ)*f x) - (∫ x, (V x:ℂ)*f 0)‖ ≤ ∫ x,g x := by
    rw [heq]
    apply norm_integral_le_of_norm_le hg
    filter_upwards [] with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hV x)]
    exact hdom x
  have hcast : (∫ x : ℝ, (V x:ℂ) ∂volume) = Complex.ofReal (∫ x : ℝ, V x ∂volume) := by
    exact integral_complex_ofReal (μ := volume) (f := V)
  have hsecond : ‖(∫ x, (V x:ℂ)*f 0)-(M:ℂ)*f 0‖ ≤
      |(∫ x,V x)-M| * B := by
    rw [integral_mul_const,hcast,← sub_mul,norm_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfb 0) (abs_nonneg _)
  calc
    _ = ‖((∫ x, (V x:ℂ)*f x)-(∫ x, (V x:ℂ)*f 0))+
      ((∫ x, (V x:ℂ)*f 0)-(M:ℂ)*f 0)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hfirst hsecond)

end Manuscript15.EWThinShellActualForm

#print axioms Manuscript15.EWThinShellActualForm.test_product_difference
#print axioms Manuscript15.EWThinShellActualForm.actual_form_error
