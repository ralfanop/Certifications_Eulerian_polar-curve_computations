import M15_V590O_PositiveLaplace

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm M15.Jost522.Fredholm.Parametric

structure ConvexTriple (a b c : ℝ) : Prop where
  nonneg : 0 ≤ c
  down : c ≤ b
  up : b ≤ a
  convex : 0 ≤ a-2*b+c

namespace ConvexTriple
theorem mul {a b c u v w : ℝ} (h : ConvexTriple a b c) (j : ConvexTriple u v w) :
    ConvexTriple (a*u) (b*v) (c*w) := by
  have hb := h.nonneg.trans h.down
  have hv := j.nonneg.trans j.down
  refine ⟨mul_nonneg h.nonneg j.nonneg,mul_le_mul h.down j.down j.nonneg hb,
    mul_le_mul h.up j.up hv (hb.trans h.up),?_⟩
  nlinarith [mul_nonneg h.convex hv,mul_nonneg j.convex hb,
    mul_nonneg (sub_nonneg.mpr h.up) (sub_nonneg.mpr j.up),
    mul_nonneg (sub_nonneg.mpr h.down) (sub_nonneg.mpr j.down)]

theorem integral {μ : Measure ℝ} {a b c : ℝ → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (h : ∀ x, ConvexTriple (a x) (b x) (c x)) :
    ConvexTriple (∫ x, a x ∂μ) (∫ x, b x ∂μ) (∫ x, c x ∂μ) := by
  refine ⟨integral_nonneg (fun x => (h x).nonneg),integral_mono hc hb (fun x => (h x).down),
    integral_mono hb ha (fun x => (h x).up),?_⟩
  have hh : 0 ≤ ∫ x, a x-2*b x+c x ∂μ := integral_nonneg (fun x => (h x).convex)
  have hab : Integrable (fun x => a x-2*b x) μ := ha.sub (hb.const_mul 2)
  rw [integral_add hab hc,integral_sub ha (hb.const_mul 2),integral_const_mul] at hh
  exact hh
end ConvexTriple

theorem laplaceGap_triple {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    ConvexTriple (laplaceGap 0 d) (laplaceGap s d) (laplaceGap (2*s) d) :=
  ⟨laplaceGap_nonneg _ hd,laplaceGap_antitone (by linarith) hd,laplaceGap_antitone hs hd,
    laplaceGap_convex_difference _ hd⟩

def factor (A : ℝ) (base : Profile) (s x y : ℝ) :=
  laplaceGap s (gapDistance A x y)/burden A y*base.mv y

theorem factor_eq (A : ℝ) (base : Profile) {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y*couplingWeight base 0 0 y =
    (factor A base s x y:ℂ) := by
  change kernelFun A (imaginaryWave s) x y*couplingWeight base 0 0 y = _
  rw [kernelFun,gap_imaginary]
  simp [factor,couplingWeight]

theorem factor_triple (A : ℝ) (base : Profile) {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    ConvexTriple (factor A base 0 x y) (factor A base s x y) (factor A base (2*s) x y) := by
  have hf : 0 ≤ (burden A y)⁻¹*base.mv y := by
    exact mul_nonneg (inv_nonneg.mpr (burden_pos A y).le) (base.mv_nonneg y)
  have hh : ConvexTriple ((burden A y)⁻¹*base.mv y) ((burden A y)⁻¹*base.mv y) ((burden A y)⁻¹*base.mv y) :=
    ⟨hf,le_rfl,le_rfl,by ring_nf; rfl⟩
  have h := (laplaceGap_triple hs (show 0 ≤ gapDistance A x y from le_max_right _ _)).mul hh
  simpa [factor,div_eq_mul_inv,mul_assoc] using h

def iterC (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ) :=
  volterraIter (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) (momentMeasure A base) (couplingWeight base 0 0) n x

def iterR (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ) := (iterC A base s hs n x).re

theorem iterC_integrable (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ) :
    Integrable (fun y => gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y *
      couplingWeight base 0 0 y*iterC A base s hs n y) (momentMeasure A base) := by
  let K := kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)
  let ν := momentMeasure A base
  let U := couplingWeight base 0 0
  have hb (y : ℝ) : ‖U y‖ ≤ 1 := by simpa using couplingWeight_norm base 0 0 y
  apply (integrable_const ((ν.real univ)^n/(n.factorial:ℝ))).mono'
  · exact ((((K.cont.comp (continuous_const.prodMk continuous_id)).mul (couplingWeight_cont base 0 0)).stronglyMeasurable).mul
      (volterraIter_meas K ν U (couplingWeight_cont base 0 0) 1 hb n)).aestronglyMeasurable
  · exact ae_of_all _ fun y => by
      rw [norm_mul,norm_mul]
      have hk : ‖gapKernel K x y‖ ≤ 1 := K.bound x y
      have hi := volterraIter_bound K ν U (couplingWeight_cont base 0 0) 1 hb n y
      calc
        _ ≤ 1*1*‖iterC A base s hs n y‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul hk (hb y) (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ ≤ _ := by simpa [iterC,K,ν,U] using hi

theorem iterR_succ (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ) :
    iterR A base s hs (n+1) x =
      ∫ y, factor A base s x y*iterR A base s hs n y ∂momentMeasure A base := by
  change (∫ y, gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y * couplingWeight base 0 0 y * iterC A base s hs n y ∂momentMeasure A base).re = _
  change RCLike.re (∫ y, gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y * couplingWeight base 0 0 y * iterC A base s hs n y ∂momentMeasure A base) = _
  rw [← integral_re (iterC_integrable A base s hs n x)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [factor_eq A base hs]; simp [iterR,Complex.mul_re]

theorem iterR_factor_integrable (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (x : ℝ) :
    Integrable (fun y => factor A base s x y*iterR A base s hs n y) (momentMeasure A base) := by
  have hi := (iterC_integrable A base s hs n x).re
  apply hi.congr
  exact ae_of_all _ fun y => by dsimp only; change (gapKernel (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs)) x y * couplingWeight base 0 0 y * iterC A base s hs n y).re = _; rw [factor_eq A base hs]; simp [iterR,Complex.mul_re]

theorem iterR_triple (A : ℝ) (base : Profile) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (x : ℝ) :
    ConvexTriple (iterR A base 0 (by simp) n x) (iterR A base s hs n x) (iterR A base (2*s) (by positivity) n x) := by
  induction n generalizing x with
  | zero => norm_num [iterR,iterC,GeneralContour.volterraIter]; constructor <;> norm_num
  | succ n ih =>
    rw [iterR_succ,iterR_succ,iterR_succ]
    apply ConvexTriple.integral (iterR_factor_integrable A base 0 (by simp) n x)
      (iterR_factor_integrable A base s hs n x) (iterR_factor_integrable A base (2*s) (by positivity) n x)
    exact fun y => (factor_triple A base hs x y).mul (ih y)

theorem iterR_summable (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
    Summable (fun n => iterR A base s hs n x) := by
  have hb (y : ℝ) : ‖couplingWeight base 0 0 y‖ ≤ 1 := by simpa using couplingWeight_norm base 0 0 y
  have hi := volterraIter_norm_summable (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs))
    (momentMeasure A base) (couplingWeight base 0 0) (couplingWeight_cont base 0 0) 1 hb x
  exact Complex.reCLM.summable (hi.of_norm)

theorem sol_re_tsum (A : ℝ) (base : Profile) (s : ℝ) (hs : 0 ≤ s) (x : ℝ) :
    (sol A base 0 0 (imaginaryWave s) (imaginaryWave_nonneg hs) x).re =
      ∑' n, iterR A base s hs n x := by
  have hb (y : ℝ) : ‖couplingWeight base 0 0 y‖ ≤ 1 := by simpa using couplingWeight_norm base 0 0 y
  have hi := volterraIter_norm_summable (kernel A (imaginaryWave s) (imaginaryWave_nonneg hs))
    (momentMeasure A base) (couplingWeight base 0 0) (couplingWeight_cont base 0 0) 1 hb x
  exact Complex.re_tsum hi.of_norm

theorem full_second_difference_ge_first (A : ℝ) (base : Profile) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    iterR A base 0 (by simp) 1 x-2*iterR A base s hs 1 x+iterR A base (2*s) (by positivity) 1 x ≤
    (sol A base 0 0 (imaginaryWave 0) (imaginaryWave_nonneg (by simp)) x).re-
      2*(sol A base 0 0 (imaginaryWave s) (imaginaryWave_nonneg hs) x).re+
      (sol A base 0 0 (imaginaryWave (2*s)) (imaginaryWave_nonneg (by positivity)) x).re := by
  let f := fun n => iterR A base 0 (by simp) n x-2*iterR A base s hs n x+iterR A base (2*s) (by positivity) n x
  have h : Summable f := ((iterR_summable A base 0 (by simp) x).sub ((iterR_summable A base s hs x).mul_left 2)).add
    (iterR_summable A base (2*s) (by positivity) x)
  have h0 (n : ℕ) : 0 ≤ f n := (iterR_triple A base hs n x).convex
  have hh : f 1 ≤ ∑' n, f n := h.le_tsum 1 (fun n _ => h0 n)
  rw [sol_re_tsum,sol_re_tsum,sol_re_tsum]
  have he : ∑' n, f n = (∑' n, iterR A base 0 (by simp) n x)-
      2*(∑' n, iterR A base s hs n x)+(∑' n, iterR A base (2*s) (by positivity) n x) := by
    unfold f
    rw [((iterR_summable A base 0 (by simp) x).sub ((iterR_summable A base s hs x).mul_left 2)).tsum_add
      (iterR_summable A base (2*s) (by positivity) x), (iterR_summable A base 0 (by simp) x).tsum_sub
      ((iterR_summable A base s hs x).mul_left 2),tsum_mul_left]
  exact hh.trans_eq he

end M15.Threshold
