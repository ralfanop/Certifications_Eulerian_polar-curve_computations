import Mathlib
import SpecialImaginaryPoint.M14RelativeZeta

/-! The actual complex relative spectral series, with uniform summable
derivative bounds on bounded subsets of Re(s)>-1/8. The difference is
formed before summation. No zeta determinant is defined through a product. -/
noncomputable section
namespace Manuscript14.RelativeZetaInfinite
open Filter Topology Set
open Manuscript14.RelativeZeta

def cpower (a : ℝ) (s : ℂ) := Complex.exp (-s*(Real.log a:ℂ))
def term (a t : ℝ) (s : ℂ) := cpower (a+t) s-cpower a s
def dterm (a t : ℝ) (s : ℂ) :=
  -(Real.log (a+t):ℂ)*cpower (a+t) s+(Real.log a:ℂ)*cpower a s
def relative (a : ℕ → ℝ) (t : ℝ) (s : ℂ) := ∑' n, term (a n) t s

theorem term_hasDerivAt (a t : ℝ) (s : ℂ) :
    HasDerivAt (term a t) (dterm a t s) s := by
  have hp (u : ℝ) : HasDerivAt (cpower u) (-(Real.log u:ℂ)*cpower u s) s := by
    have h := ((hasDerivAt_id s).neg.mul_const (Real.log u:ℂ)).cexp
    convert h using 1
    · rfl
    · simp [cpower] <;> ring
  have h := (hp (a+t)).sub (hp a)
  convert h using 1
  · rfl
  · unfold dterm
    ring

theorem term_zero (a t : ℝ) : term a t 0=0 := by simp [term,cpower]

def jet (s : ℂ) (u : ℝ) := (u:ℂ)*Complex.exp (-s*(u:ℂ))

theorem jet_hasDerivAt (s : ℂ) (u : ℝ) :
    HasDerivAt (jet s) ((1-s*(u:ℂ))*Complex.exp (-s*(u:ℂ))) u := by
  have hi := (hasDerivAt_id u).ofReal_comp
  have h := hi.mul (hi.const_mul (-s)).cexp
  convert h using 1
  · rfl
  · simp [jet] <;> ring

theorem jet_bound (s : ℂ) (u R : ℝ) (hu : 0 ≤ u)
    (hs : -(1/8:ℝ) ≤ s.re) (hR : ‖s‖ ≤ R) (hR0 : 0 ≤ R) :
    ‖(1-s*(u:ℂ))*Complex.exp (-s*(u:ℂ))‖ ≤
      (1+8*R)*Real.exp (u/4) := by
  have he : ‖Complex.exp (-s*(u:ℂ))‖ ≤ Real.exp (u/8) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp [Complex.mul_re]
    nlinarith [mul_nonneg hu (show 0 ≤ s.re+1/8 by linarith)]
  have hn : ‖1-s*(u:ℂ)‖ ≤ 1+R*u := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖s*(u:ℂ)‖ := norm_sub_le _ _
      _ = 1+‖s‖*u := by simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
      _ ≤ _ := by gcongr
  have hsmall : u/8 ≤ Real.exp (u/8) := by
    linarith [Real.add_one_le_exp (u/8)]
  have hone : 1 ≤ Real.exp (u/8) := Real.one_le_exp (by positivity)
  have hlin : 1+R*u ≤ (1+8*R)*Real.exp (u/8) := by
    nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hsmall)]
  rw [norm_mul]
  calc
    _ ≤ (1+R*u)*Real.exp (u/8) := mul_le_mul hn he (norm_nonneg _) (by positivity)
    _ ≤ ((1+8*R)*Real.exp (u/8))*Real.exp (u/8) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; ring_nf

theorem log_shift_bound (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    0 ≤ Real.log (a+t)-Real.log a ∧
    Real.log (a+t)-Real.log a ≤ t/a := by
  have hp : 0 < a+t := by linarith
  have hl := Real.strictMonoOn_log.monotoneOn ha hp (by linarith : a ≤ a+t)
  constructor
  · linarith
  · rw [← Real.log_div hp.ne' ha.ne']
    have he : (a+t)/a-1=t/a := by field_simp [ha.ne'] <;> ring
    rw [← he]
    exact Real.log_le_sub_one_of_pos (div_pos hp ha)

theorem dterm_bound (a t R : ℝ) (ha : 1 ≤ a) (ht : 0 ≤ t) (hR0 : 0 ≤ R)
    (s : ℂ) (hs : -(1/8:ℝ) ≤ s.re) (hR : ‖s‖ ≤ R) :
    ‖dterm a t s‖ ≤
      ((1+8*R)*t*((1+t)^((1:ℝ)/4)))/a^((3:ℝ)/4) := by
  have ha0 : 0 < a := by linarith
  have hat : 0 < a+t := by linarith
  let l := Real.log a
  let m := Real.log (a+t)
  have hlm : l ≤ m := by
    dsimp [l,m]
    linarith [(log_shift_bound a t ha0 ht).1]
  have hl : 0 ≤ l := Real.log_nonneg ha
  have hbound (u : ℝ) (hu : u ∈ Icc l m) :
      ‖(1-s*(u:ℂ))*Complex.exp (-s*(u:ℂ))‖ ≤
        (1+8*R)*Real.exp (m/4) := by
    refine (jet_bound s u R (hl.trans hu.1) hs hR hR0).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith [hu.2])
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (jet_hasDerivAt s u).hasDerivWithinAt) hbound
    (convex_Icc l m) (left_mem_Icc.mpr hlm) (right_mem_Icc.mpr hlm)
  have hrepr : dterm a t s=-(jet s m-jet s l) := by
    unfold dterm jet cpower l m
    ring
  rw [hrepr,norm_neg]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hlm)] at hm
  have hlog : m-l ≤ t/a := (log_shift_bound a t ha0 ht).2
  have hpow : Real.exp (m/4) ≤ (a*((1+t)))^((1:ℝ)/4) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < a*(1+t))]
    apply Real.exp_le_exp.mpr
    dsimp [m]
    have hle : a+t ≤ a*(1+t) := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) ht]
    have hh := Real.strictMonoOn_log.monotoneOn hat (by positivity : 0 < a*(1+t)) hle
    linarith
  calc
    _ ≤ (1+8*R)*Real.exp (m/4)*(m-l) := hm
    _ ≤ (1+8*R)*((a*(1+t))^((1:ℝ)/4))*(t/a) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow ha0.le (by positivity : 0 ≤ 1+t)]
      have he : a^((1:ℝ)/4)*a^((3:ℝ)/4)=a := by
        rw [← Real.rpow_add ha0]
        norm_num
      field_simp [ha0.ne',Real.rpow_ne_zero _ ha0.ne']
      linear_combination t*he

def region (R : ℝ) : Set ℂ := {s | -(1/8:ℝ) < s.re} ∩ Metric.ball 0 R

theorem region_open (R : ℝ) : IsOpen (region R) := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

theorem region_convex (R : ℝ) : Convex ℝ (region R) := by
  apply Convex.inter
  · intro x hx y hy a b ha hb hab
    change -(1/8:ℝ) < (a • x+b • y).re
    change -(1/8:ℝ) < x.re at hx
    change -(1/8:ℝ) < y.re at hy
    simp [Complex.add_re,Complex.smul_re]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.le),
      mul_nonneg hb (sub_nonneg.mpr hy.le),
      mul_pos (show 0 < x.re+1/8 by linarith) (show 0 < y.re+1/8 by linarith)]
  · exact convex_ball _ _

theorem spectral_bound (n : ℕ) :
    ((n:ℝ)+1)^2 ≤ dirichletLambda n ∧
    ((n:ℝ)+1)^2 ≤ mixedLambda n := by
  have hp : 3 < Real.pi := Real.pi_gt_three
  unfold dirichletLambda mixedLambda
  constructor <;> nlinarith [sq_nonneg (n:ℝ),
    mul_nonneg (show 0 ≤ Real.pi-3 by linarith) (show 0 ≤ (n:ℝ)+1/2 by positivity),
    mul_nonneg (show 0 ≤ Real.pi-3 by linarith) (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem relative_hasDerivAt (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, ((n:ℝ)+1)^2 ≤ a n) (t : ℝ) (ht : 0 ≤ t)
    (s : ℂ) (hs : -(1/8:ℝ) < s.re) :
    HasDerivAt (relative a t) (∑' n, dterm (a n) t s) s := by
  let R := ‖s‖+1
  let C := (1+8*R)*t*(1+t)^((1:ℝ)/4)
  let u (n : ℕ) := C*(1/|(n:ℝ)+1|^((3:ℝ)/2))
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : Summable u :=
    ((Real.summable_one_div_nat_add_rpow 1 (3/2)).2 (by norm_num)).mul_left C
  have h0 : (0:ℂ) ∈ region R := by simp [region,hR]
  have hS : s ∈ region R := by
    refine ⟨hs,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [R]
    linarith
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ region R) :
      ‖dterm (a n) t z‖ ≤ u n := by
    have hn : 1 ≤ a n := by
      have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      exact le_trans (by nlinarith [sq_nonneg (n:ℝ)] : (1:ℝ) ≤ ((n:ℝ)+1)^2) (ha n)
    have hz1 : -(1/8:ℝ) ≤ z.re := hz.1.le
    have hz2 : ‖z‖ ≤ R := by
      have h := hz.2
      rw [Metric.mem_ball,dist_zero_right] at h
      exact h.le
    refine (dterm_bound (a n) t R hn ht hR.le z hz1 hz2).trans ?_
    change C/(a n)^((3:ℝ)/4) ≤ u n
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ ((n:ℝ)+1)^2) (ha n) (by norm_num : 0 ≤ (3:ℝ)/4)
    have he : (((n:ℝ)+1)^2)^((3:ℝ)/4)=((n:ℝ)+1)^((3:ℝ)/2) := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)+1)]
      norm_num
    rw [he] at hpow
    have hp : 0 < ((n:ℝ)+1)^((3:ℝ)/2) := Real.rpow_pos_of_pos (by positivity) _
    have hC : 0 ≤ C := by dsimp [C,R]; positivity
    unfold u
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left hC hp hpow
  have hzero : Summable (fun n => term (a n) t (0:ℂ)) := by
    simp [term_zero]
  exact hasDerivAt_tsum_of_isPreconnected hu (region_open R) (region_convex R).isPreconnected
    (fun n z _ => term_hasDerivAt (a n) t z) hb h0 hzero hS

theorem relative_holomorphic (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, ((n:ℝ)+1)^2 ≤ a n) (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (relative a t) {s : ℂ | -(1/8:ℝ) < s.re} := by
  intro s hs
  exact (relative_hasDerivAt a ha t ht s hs).differentiableAt.differentiableWithinAt

/-- At zero the actual complex spectral difference has the logarithmic
derivative, with no determinant or product definition. -/
theorem dterm_at_zero (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    dterm a t 0 = -(Real.log (1+t/a):ℂ) := by
  have hp : 0 < a+t := by linarith
  have he : 1+t/a=(a+t)/a := by field_simp [ha.ne'] <;> ring
  rw [he,Real.log_div hp.ne' ha.ne']
  simp only [dterm,cpower,neg_zero,zero_mul,Complex.exp_zero,mul_one,Complex.ofReal_sub]
  ring

theorem relative_zero_derivative (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, ((n:ℝ)+1)^2 ≤ a n) (t : ℝ) (ht : 0 ≤ t)
    (p : ℝ) (hp : 0 < p) (hprod : HasProd (fun n => 1+t/a n) p) :
    deriv (relative a t) 0 = -(Real.log p:ℂ) := by
  have ha0 (n : ℕ) : 0 < a n :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<((n:ℝ)+1)^2) (ha n)
  have hs : Summable (fun n : ℕ => t/a n) := by
    have hbase : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
      have h := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
      refine h.congr (fun n => ?_)
      rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),Real.rpow_two]
    have hm : Summable (fun n : ℕ => t/((n:ℝ)+1)^2) := by
      refine (hbase.mul_left t).congr (fun n => ?_)
      exact mul_one_div _ _
    exact Summable.of_nonneg_of_le (fun n => div_nonneg ht (ha0 n).le)
      (fun n => div_le_div_of_nonneg_left ht (by positivity) (ha n)) hm
  have hlog : Summable (fun n : ℕ => Real.log (1+t/a n)) :=
    Real.summable_log_one_add_of_summable hs
  have hpos (n : ℕ) : 0 < 1+t/a n := by
    have h := div_nonneg ht (ha0 n).le
    linarith
  have hsum : (∑' n, Real.log (1+t/a n)) = Real.log p :=
    tendsto_nhds_unique hlog.hasSum.tendsto_sum_nat (log_sum_limit _ hpos p hp hprod)
  rw [(relative_hasDerivAt a ha t ht 0 (by norm_num)).deriv]
  simp_rw [dterm_at_zero _ _ (ha0 _) ht]
  rw [tsum_neg,← Complex.ofReal_tsum,hsum]

/-- Relative determinant is defined by the derivative of the actual
holomorphic series, and only then identified with the Euler products. -/
def relativeDet (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-deriv (relative a t) 0)

theorem dirichlet_relativeDet (x : ℝ) (hx : 0 < x) :
    relativeDet dirichletLambda (x^2) = (Real.sinh x/x:ℝ) := by
  unfold relativeDet
  rw [relative_zero_derivative dirichletLambda (fun n => (spectral_bound n).1)
    (x^2) (sq_nonneg x) (Real.sinh x/x)
    (div_pos (Real.sinh_pos_iff.mpr hx) hx)
    (Manuscript14Section67.hasProd_sinh x hx.ne'),neg_neg,← Complex.ofReal_exp,
    Real.exp_log (div_pos (Real.sinh_pos_iff.mpr hx) hx)]

theorem mixed_relativeDet (x : ℝ) (hx : 0 < x) :
    relativeDet mixedLambda (x^2) = (Real.cosh x:ℂ) := by
  unfold relativeDet
  rw [relative_zero_derivative mixedLambda (fun n => (spectral_bound n).2)
    (x^2) (sq_nonneg x) (Real.cosh x) (Real.cosh_pos x)
    (Manuscript14Section67.hasProd_cosh x hx.ne'),neg_neg,← Complex.ofReal_exp,
    Real.exp_log (Real.cosh_pos x)]

#print axioms term_hasDerivAt
#print axioms term_zero
#print axioms jet_hasDerivAt
#print axioms jet_bound
#print axioms log_shift_bound
#print axioms dterm_bound
#print axioms region_open
#print axioms region_convex
#print axioms spectral_bound
#print axioms relative_hasDerivAt
#print axioms relative_holomorphic
#print axioms dterm_at_zero
#print axioms relative_zero_derivative
#print axioms dirichlet_relativeDet
#print axioms mixed_relativeDet
end Manuscript14.RelativeZetaInfinite
