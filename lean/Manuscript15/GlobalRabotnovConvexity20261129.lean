import Manuscript15.ModularRabotnov20261129
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section
open Set MeasureTheory
open scoped Topology Interval ComplexConjugate
namespace Manuscript15.GlobalRabotnovConvexity20261129
open Manuscript15.ModularRabotnov20261129

def A : ℝ := ∑' n, m1 n
def M : ℝ := (∑' n, m2 n)/4

theorem A_nonneg : 0 ≤ A := tsum_nonneg (fun n => by unfold m1; positivity)
theorem M_nonneg : 0 ≤ M := by
  unfold M
  exact div_nonneg (tsum_nonneg (fun n => by unfold m2; positivity)) (by norm_num)

theorem majorants_total : A+4*M ≤ 160/213 := by
  have hs := majorant1_summable.tsum_add majorant2_summable
  simp only [majorant_split] at hs
  unfold A M
  linarith [u_sum_bound]

theorem first_bound (z : ℂ) (hz : ‖z‖ < 4) : ‖deriv FE z-1‖ ≤ A := by
  rw [(FE_deriv z hz).deriv,add_sub_cancel_left]
  exact tsum_of_norm_bounded majorant1_summable.hasSum (fun n => dtail_bound n z hz.le)

theorem second_bound (z : ℂ) (hz : ‖z‖ < 4) : ‖deriv (deriv FE) z‖ ≤ M := by
  rw [(FE_second z hz).deriv, M, ← tsum_div_const]
  exact tsum_of_norm_bounded (majorant2_summable.div_const 4).hasSum
    (fun n => ddtail_bound n z hz.le)

theorem derivative_lower (z : ℂ) (hz : ‖z‖ < 4) :
    1-A ≤ ‖deriv FE z‖ := by
  have h := norm_sub_le (deriv FE z) (deriv FE z-1)
  rw [show deriv FE z-(deriv FE z-1)=1 by ring,norm_one] at h
  linarith [first_bound z hz]

theorem derivative_lipschitz (z w : ℂ) (hz : ‖z‖ < 4) (hw : ‖w‖ < 4) :
    ‖deriv FE w-deriv FE z‖ ≤ M*‖w-z‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Metric.ball (0:ℂ) 4)
    (f' := deriv (deriv FE))
    (fun x hx => ?_) (fun x hx => ?_) (convex_ball _ _) ?_ ?_
  · have h : ‖x‖ < 4 := by simpa [Metric.mem_ball,dist_zero_right] using hx
    exact ((FE_second x h).deriv ▸ FE_second x h).hasDerivWithinAt
  · exact second_bound x (by simpa [Metric.mem_ball,dist_zero_right] using hx)
  · simpa [Metric.mem_ball,dist_zero_right] using hz
  · simpa [Metric.mem_ball,dist_zero_right] using hw

theorem chord_error (z w : ℂ) (hz : ‖z‖ < 4) (hw : ‖w‖ < 4) :
    ‖FE w-FE z-(w-z)‖ ≤ A*‖w-z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Metric.ball (0:ℂ) 4) (f := fun x : ℂ => FE x-x)
    (f' := fun x => deriv FE x-1)
    (fun x hx => by
      have hx' : ‖x‖ < 4 := by simpa [Metric.mem_ball,dist_zero_right] using hx
      have hd : HasDerivAt FE (deriv FE x) x := (FE_deriv x hx').deriv ▸ FE_deriv x hx'
      exact (hd.sub (hasDerivAt_id x)).hasDerivWithinAt)
    (fun x hx => first_bound x (by simpa [Metric.mem_ball,dist_zero_right] using hx))
    (convex_ball _ _)
    (show z ∈ Metric.ball (0:ℂ) 4 by simpa [Metric.mem_ball,dist_zero_right] using hz)
    (show w ∈ Metric.ball (0:ℂ) 4 by simpa [Metric.mem_ball,dist_zero_right] using hw)
  -- FE_deriv gives its sum, definitionally identify it using its derivative theorem.
  convert h using 1 <;> ring

theorem univalent_disk : Set.InjOn FE (Metric.ball (0:ℂ) 4) := by
  intro z hz w hw he
  have h := chord_error z w
    (by simpa [Metric.mem_ball,dist_zero_right] using hz)
    (by simpa [Metric.mem_ball,dist_zero_right] using hw)
  rw [he,sub_self,zero_sub,norm_neg] at h
  have ha : A < 1 := by linarith [majorants_total,M_nonneg]
  by_contra hne
  have hp : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  nlinarith [mul_pos (sub_pos.mpr ha) hp]

theorem FE_open_image (r : ℝ) (hr : 0 < r) (hr4 : r < 4) :
    IsOpen (FE '' Metric.ball (0:ℂ) r) := by
  have hd : DifferentiableOn ℂ FE (Metric.ball (0:ℂ) 4) := by
    intro z hz
    exact (FE_deriv z (by simpa [Metric.mem_ball,dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  have ha := hd.analyticOnNhd Metric.isOpen_ball
  rcases ha.is_constant_or_isOpen (convex_ball (0:ℂ) 4).isPreconnected with ⟨c,hc⟩ | ho
  · exfalso
    have h := univalent_disk (show (0:ℂ) ∈ Metric.ball 0 4 by simp)
      (show (1:ℂ) ∈ Metric.ball 0 4 by norm_num [Metric.mem_ball,dist_zero_right])
      ((hc 0 (by simp)).trans (hc 1 (by norm_num [Metric.mem_ball,dist_zero_right])).symm)
    norm_num at h
  · exact ho _ (Metric.ball_subset_ball hr4.le) Metric.isOpen_ball

-- Taylor estimate along the actual complex chord. The factor 1/2 comes
-- from integrating the derivative difference, not from a uniform bound.
theorem second_order_chord (z w : ℂ) (hz : ‖z‖ < 4) (hw : ‖w‖ < 4) :
    ‖FE w-FE z-deriv FE z*(w-z)‖ ≤ M/2*‖w-z‖^2 := by
  let q := w-z
  let p : ℝ → ℂ := fun t => z+t • q
  have hp : ∀ t ∈ Icc (0:ℝ) 1, ‖p t‖ < 4 := by
    intro t ht
    have hmem : p t ∈ Metric.ball (0:ℂ) 4 := by
      have h := (convex_ball (0:ℂ) 4)
        (show z ∈ Metric.ball (0:ℂ) 4 by simpa [Metric.mem_ball,dist_zero_right] using hz)
        (show w ∈ Metric.ball (0:ℂ) 4 by simpa [Metric.mem_ball,dist_zero_right] using hw)
        (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
      convert h using 1
      unfold p q
      module
    simpa [Metric.mem_ball,dist_zero_right] using hmem
  let G : ℝ → ℂ := fun t => q*(deriv FE (p t)-deriv FE z)
  let H : ℝ → ℂ := fun t => FE (p t)-FE z-(t:ℂ)*(deriv FE z*q)
  have hH : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (G t) t := by
    intro t ht
    have hpath : HasDerivAt p q t := by
      convert ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const q).const_add z using 1
      · funext x
        simp [p,Complex.real_smul]
      · simp
    have hF : HasDerivAt FE (deriv FE (p t)) (p t) :=
      (FE_deriv _ (hp t ht)).deriv ▸ FE_deriv _ (hp t ht)
    have h := ((hF.scomp t hpath).sub_const (FE z)).sub
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv FE z*q))
    convert h using 1
    · rfl
    · simp [G,smul_eq_mul]
      ring
  have hcont : ContinuousOn G (Icc (0:ℝ) 1) := by
    intro t ht
    have hc : ContinuousAt (deriv FE) (p t) := (FE_second _ (hp t ht)).continuousAt
    have hpcont : Continuous p := by unfold p; fun_prop
    exact (continuousAt_const.mul ((hc.comp hpcont.continuousAt).sub continuousAt_const)).continuousWithinAt
  have hGi : IntervalIntegrable G volume 0 1 := ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont
  have hFTC : (∫ t in (0:ℝ)..1, G t) = H 1-H 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hGi
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact hH t ht
  have h0 : H 0=0 := by simp [H,p]
  have h1 : H 1=FE w-FE z-deriv FE z*q := by simp [H,p,q]
  rw [h0,sub_zero,h1] at hFTC
  have hmajor : ∀ t ∈ Icc (0:ℝ) 1, ‖G t‖ ≤ t*(M*‖q‖^2) := by
    intro t ht
    have h := derivative_lipschitz z (p t) hz (hp t ht)
    rw [show p t-z=t • q by simp [p],norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    rw [show G t=q*(deriv FE (p t)-deriv FE z) by rfl,norm_mul]
    calc
      _ ≤ ‖q‖*(M*(t*‖q‖)) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  change ‖FE w-FE z-deriv FE z*q‖ ≤ M/2*‖q‖^2
  rw [← hFTC]
  calc
    ‖∫ t in (0:ℝ)..1, G t‖ ≤ ∫ t in (0:ℝ)..1, ‖G t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, t*(M*‖q‖^2) :=
      intervalIntegral.integral_mono_on (by norm_num) hGi.norm
        ((by fun_prop : Continuous (fun t : ℝ => t*(M*‖q‖^2))).intervalIntegrable _ _) hmajor
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id]; norm_num <;> ring

def support (z y : ℂ) : ℝ := (conj (z*deriv FE z)*(y-FE z)).re

theorem support_self (z : ℂ) : support z (FE z)=0 := by simp [support]

theorem support_affine (z x y : ℂ) (a b : ℝ) (hab : a+b=1) :
    support z (a • x+b • y)=a*support z x+b*support z y := by
  unfold support
  simp only [Complex.real_smul,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im]
  linear_combination (-(conj (z*deriv FE z)).re*(FE z).re+
    (conj (z*deriv FE z)).im*(FE z).im)*hab.symm

theorem strict_support (z w : ℂ) (hz : ‖z‖ < 4) (hw : ‖w‖ < ‖z‖) :
    support z (FE w)<0 := by
  let d := deriv FE z
  let q := w-z
  let e := FE w-FE z-d*q
  have hd : ‖z‖*M < ‖d‖ := by
    have hh := derivative_lower z hz
    have hm := mul_le_mul_of_nonneg_right hz.le M_nonneg
    unfold d
    linarith [majorants_total]
  have hdpos : 0 < ‖d‖ := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) M_nonneg) hd
  have hq : 0 < ‖q‖ := by
    apply norm_pos_iff.mpr
    intro he
    have heq : w=z := sub_eq_zero.mp he
    rw [heq] at hw
    exact (lt_irrefl _) hw
  have he : ‖e‖ ≤ M/2*‖q‖^2 := second_order_chord z w hz (hw.trans hz)
  have hbase : (conj z*q).re ≤ -(‖q‖^2)/2 := by
    have hnorm : ‖w‖^2 < ‖z‖^2 := by nlinarith [norm_nonneg w,norm_nonneg z]
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq] at hnorm
    rw [← Complex.normSq_eq_norm_sq]
    simp [q,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.sub_re,Complex.sub_im] at *
    nlinarith
  have hmain : (conj (z*d)*(d*q)).re=‖d‖^2*(conj z*q).re := by
    rw [map_mul,show conj z*conj d*(d*q)= (conj d*d)*(conj z*q) by ring,
      Complex.conj_mul']
    rw [← Complex.ofReal_pow]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have herr : (conj (z*d)*e).re ≤ ‖z‖*‖d‖*(M/2*‖q‖^2) := by
    calc
      _ ≤ ‖conj (z*d)*e‖ := Complex.re_le_norm _
      _ = ‖z‖*‖d‖*‖e‖ := by simp [norm_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdecomp : FE w-FE z=d*q+e := by unfold e; ring
  unfold support
  change (conj (z*d)*(FE w-FE z)).re<0
  rw [hdecomp,mul_add,Complex.add_re,hmain]
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg ‖d‖)
  have hstrict := mul_pos (sub_pos.mpr hd) (mul_pos hdpos (sq_pos_of_pos hq))
  nlinarith

theorem convex_small_image (r : ℝ) (hr : 0 < r) (hr4 : r < 4) :
    Convex ℝ (FE '' Metric.ball (0:ℂ) r) := by
  let U := FE '' Metric.ball (0:ℂ) r
  have hU : IsOpen U := FE_open_image r hr hr4
  have hC : IsClosed (FE '' Metric.closedBall (0:ℂ) r) := by
    apply IsCompact.isClosed
    apply (isCompact_closedBall _ _).image_of_continuousOn
    intro z hz
    have hh : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    exact (FE_deriv z (hh.trans_lt hr4)).continuousAt.continuousWithinAt
  have hcl : closure U ⊆ FE '' Metric.closedBall (0:ℂ) r :=
    closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hC
  apply convex_iff_segment_subset.2
  intro x hx y hy
  change x ∈ U at hx
  change y ∈ U at hy
  have hs : IsPreconnected (segment ℝ x y) := (convex_segment (𝕜 := ℝ) x y).isPreconnected
  apply hs.subset_of_closure_inter_subset hU
  · exact ⟨x,left_mem_segment ℝ x y,hx⟩
  · intro v hv
    obtain ⟨z,hz,hze⟩ := hcl hv.1
    by_contra hnot
    have hznot : z ∉ Metric.ball (0:ℂ) r := fun h => hnot ⟨z,h,hze⟩
    have hzle : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    have hzge : r ≤ ‖z‖ := le_of_not_gt (by simpa [Metric.mem_ball,dist_zero_right] using hznot)
    have hzr : ‖z‖=r := le_antisymm hzle hzge
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    have hu' : ‖u‖ < ‖z‖ := by rw [hzr]; simpa [Metric.mem_ball,dist_zero_right] using hu
    have hw' : ‖w‖ < ‖z‖ := by rw [hzr]; simpa [Metric.mem_ball,dist_zero_right] using hw
    have hxneg := strict_support z u (hzle.trans_lt hr4) hu'
    have hyneg := strict_support z w (hzle.trans_lt hr4) hw'
    obtain ⟨a,b,ha,hb,hab,he⟩ := hv.2
    have hv0 : support z v=0 := by rw [← hze,support_self]
    rw [← he,support_affine z _ _ a b hab] at hv0
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b=1 := by linarith
      rw [← h,hb1,zero_mul,one_mul,zero_add] at hv0
      linarith
    · nlinarith [mul_neg_of_pos_of_neg h hxneg,mul_nonpos_of_nonneg_of_nonpos hb hyneg.le]

theorem convex_global_image : Convex ℝ (FE '' Metric.ball (0:ℂ) 4) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have hw4 : ‖w‖ < 4 := by simpa [Metric.mem_ball,dist_zero_right] using hw
  let r := (max ‖z‖ ‖w‖+4)/2
  have hr4 : r < 4 := by unfold r; linarith [max_lt hz4 hw4]
  have hr : 0 < r := by unfold r; linarith [le_max_left ‖z‖ ‖w‖,norm_nonneg z]
  have hzr : ‖z‖ < r := by unfold r; linarith [le_max_left ‖z‖ ‖w‖,max_lt hz4 hw4]
  have hwr : ‖w‖ < r := by unfold r; linarith [le_max_right ‖z‖ ‖w‖,max_lt hz4 hw4]
  have h := convex_small_image r hr hr4
    (show FE z ∈ FE '' Metric.ball (0:ℂ) r from ⟨z,by simpa [Metric.mem_ball,dist_zero_right] using hzr,rfl⟩)
    (show FE w ∈ FE '' Metric.ball (0:ℂ) r from ⟨w,by simpa [Metric.mem_ball,dist_zero_right] using hwr,rfl⟩)
    ha hb hab
  exact Set.image_mono (Metric.ball_subset_ball hr4.le) h

theorem starlike_global_image : StarConvex ℝ (0:ℂ) (FE '' Metric.ball (0:ℂ) 4) := by
  apply convex_global_image.starConvex
  exact ⟨0,by simp,FE_zero⟩

end Manuscript15.GlobalRabotnovConvexity20261129

#print axioms Manuscript15.GlobalRabotnovConvexity20261129.A_nonneg
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.M_nonneg
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.majorants_total
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.first_bound
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.second_bound
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.derivative_lower
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.derivative_lipschitz
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.chord_error
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.univalent_disk
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.FE_open_image
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.second_order_chord
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.support_self
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.support_affine
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.strict_support
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.convex_small_image
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.convex_global_image
#print axioms Manuscript15.GlobalRabotnovConvexity20261129.starlike_global_image
