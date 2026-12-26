import M15_V590R_QuotientQuadratic

noncomputable section
set_option maxHeartbeats 800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm

theorem iterC_real (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ) :
    (iterC A base s hs n x).im = 0 := by
  induction n generalizing x with
  | zero => simp [iterC,GeneralContour.volterraIter]
  | succ n ih =>
    change (∫ y, gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y*
      Parametric.couplingWeight base 0 0 y*iterC A base s hs n y ∂momentMeasure A base).im=0
    change RCLike.im (∫ y, gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y*
      Parametric.couplingWeight base 0 0 y*iterC A base s hs n y ∂momentMeasure A base)=0
    rw [← integral_im (iterC_integrable A base s hs n x)]
    have h : (fun y => RCLike.im (gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y*
        Parametric.couplingWeight base 0 0 y*iterC A base s hs n y)) = fun _ => (0:ℝ) := by
      funext y
      rw [factor_eq A base hs]
      change ((factor A base s x y:ℂ)*iterC A base s hs n y).im=0
      simp [Complex.mul_im,ih]
    rw [h,integral_zero]

theorem sol_im_zero (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
    (sol A base 0 0 (imaginaryWave s) (imaginaryWave_nonneg hs) x).im=0 := by
  have hb (y : ℝ) : ‖Parametric.couplingWeight base 0 0 y‖ ≤ 1 := by simpa using Parametric.couplingWeight_norm base 0 0 y
  have hi := volterraIter_norm_summable (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs))
    (momentMeasure A base) (Parametric.couplingWeight base 0 0) (Parametric.couplingWeight_cont base 0 0) 1 hb x
  rw [sol,GeneralContour.volterraSolution,Complex.im_tsum hi.of_norm]
  change (∑' j, (iterC A base s hs j x).im)=0
  simp [iterC_real]

theorem laplaceSol_eq_sol (base : Profile) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    laplaceSol base 0 0 r x = sol 0 base 0 0 (imaginaryWave (2*r)) (imaginaryWave_nonneg (by positivity)) x := by
  have h : (laplaceWave r).val=imaginaryWave (2*r) := by simp [laplaceWave,imaginaryWave,max_eq_left hr]; ring
  unfold laplaceSol
  congr 1

theorem positive_laplaceSol_real (base : Profile) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (laplaceSol base 0 0 r x).im=0 := by
  rw [laplaceSol_eq_sol base hr]
  exact sol_im_zero _ _ _ (by positivity) _

theorem positive_laplaceSol_one_le (base : Profile) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    1 ≤ (laplaceSol base 0 0 r x).re := by
  rw [laplaceSol_eq_sol base hr,sol_re_tsum]
  have h : ∀ j : ℕ, 0 ≤ iterR 0 base (2*r) (by positivity) j x := fun j => by
    have ht := iterR_triple 0 base (show 0 ≤ 2*r by positivity) j x
    exact ht.nonneg.trans ht.down
  have hh := (iterR_summable 0 base (2*r) (by positivity) x).le_tsum 0 (fun j _ => h j)
  simpa [iterR,iterC,GeneralContour.volterraIter] using hh
  all_goals positivity

theorem positive_laplaceSol_le_zero (base : Profile) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (laplaceSol base 0 0 r x).re ≤ (laplaceSol base 0 0 0 x).re := by
  rw [laplaceSol_eq_sol base hr,laplaceSol_eq_sol base le_rfl,sol_re_tsum,sol_re_tsum]
  apply Summable.tsum_le_tsum _ (iterR_summable 0 base (2*r) (by positivity) x) (iterR_summable 0 base (2*0) (by positivity) x)
  intro j
  simpa only [mul_zero] using (iterR_triple 0 base (show 0 ≤ 2*r by positivity) j x).up

theorem positive_laplaceA_real (base : Profile) {r : ℝ} (hr : 0 ≤ r) :
    (laplaceA base 0 0 r).im=0 := by
  simpa [laplaceA,rightData,laplaceSol] using positive_laplaceSol_real base hr 0

theorem positive_laplaceA_one_le (base : Profile) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ (laplaceA base 0 0 r).re := by
  simpa [laplaceA,rightData,laplaceSol] using positive_laplaceSol_one_le base hr 0

theorem positive_laplaceA_le_zero (base : Profile) {r : ℝ} (hr : 0 ≤ r) :
    (laplaceA base 0 0 r).re ≤ (laplaceA base 0 0 0).re := by
  simpa [laplaceA,rightData,laplaceSol] using positive_laplaceSol_le_zero base hr 0

theorem reducedProduct_positive_le (base : Profile) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    (reducedProduct base 0 0 r x).re ≤ (laplaceSol base 0 0 0 x^2-1).re := by
  have h₀ := positive_laplaceSol_one_le base le_rfl x
  have h₁ := positive_laplaceSol_one_le base hr x
  have h₂ := positive_laplaceSol_le_zero base hr x
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hx)
  simp only [reducedProduct,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,positive_laplaceSol_real base hr,
    positive_laplaceSol_real base le_rfl,Complex.sub_re,Complex.one_re,mul_zero,zero_mul,sub_zero,pow_two]
  calc
    _ ≤ 1*((laplaceSol base 0 0 r x).re*(laplaceSol base 0 0 0 x).re-1) :=
      mul_le_mul_of_nonneg_right he (by nlinarith)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ (laplaceSol base 0 0 0 x).re)]

theorem reducedProduct_integral_positive_le (base : Profile) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ x : ℝ, ‖Parametric.physicalPotential base 0 0 x‖ ≤ C/(1+|x|)^4) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Ioi (0:ℝ), reducedProduct base 0 0 r x).re ≤ (thresholdI base 0 0).re := by
  have hi (s : ℝ) (hs : 0 ≤ s) : IntegrableOn (reducedProduct base 0 0 s) (Ioi 0) := by
    apply (tailMajor_integrable (∑' j,major 0 base 0 0 j) C).mono'
      (reducedProduct_cont base 0 0 s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact reducedProduct_bound base 0 0 C hC hv hs hx.le
  have h0 : reducedProduct base 0 0 0 = fun x => laplaceSol base 0 0 0 x^2-1 := by
    funext x; simp [reducedProduct,pow_two]
  have h0i : IntegrableOn (fun x => laplaceSol base 0 0 0 x^2-1) (Ioi 0) := h0 ▸ hi 0 le_rfl
  unfold thresholdI
  change RCLike.re (∫ x in Ioi (0:ℝ), reducedProduct base 0 0 r x) ≤ RCLike.re (∫ x in Ioi (0:ℝ), laplaceSol base 0 0 0 x^2-1)
  rw [← integral_re (hi r hr),← integral_re h0i]
  apply integral_mono_ae (hi r hr).re h0i.re
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact reducedProduct_positive_le base hr hx.le

end M15.Threshold
