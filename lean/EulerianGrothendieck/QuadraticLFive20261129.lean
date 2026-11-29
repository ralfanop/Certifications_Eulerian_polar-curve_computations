import EulerianGrothendieck.QuarticStieltjesLerchReflection20261129
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace M12.QuadraticLFive
noncomputable section
open Set Filter MeasureTheory HurwitzZeta
open M12.QuarticStieltjesLerchReflection
open scoped Topology

def golden : ℝ := (1+Real.sqrt 5)/2

theorem golden_sq : golden^2 = golden+1 := by
  unfold golden
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem golden_bounds : 1 < golden ∧ golden < 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  unfold golden
  constructor <;> nlinarith

def chi5Int (j : ZMod 5) : ℤ :=
  if j = 0 then 0 else if j = 1 ∨ j = 4 then 1 else -1

def chi5 (j : ZMod 5) : ℂ := (chi5Int j : ℂ)

theorem chi5_mul (j k : ZMod 5) : chi5 (j*k) = chi5 j * chi5 k := by
  have h : chi5Int (j*k) = chi5Int j * chi5Int k := by
    fin_cases j <;> fin_cases k <;> decide
  unfold chi5
  exact_mod_cast h

theorem chi5_sum : ∑ j : ZMod 5, chi5 j = 0 := by
  have h : (∑ j : ZMod 5, chi5Int j) = 0 := by decide
  unfold chi5
  exact_mod_cast h

/-- The actual analytic L-function of the quadratic character modulo five. -/
def Lfive (s : ℂ) : ℂ := ZMod.LFunction chi5 s

def block (n : ℕ) (s : ℂ) : ℂ :=
  ((5*(n:ℝ)+1:ℝ):ℂ)^(-s) - ((5*(n:ℝ)+2:ℝ):ℂ)^(-s) -
  ((5*(n:ℝ)+3:ℝ):ℂ)^(-s) + ((5*(n:ℝ)+4:ℝ):ℂ)^(-s)

theorem block_entire (n : ℕ) : Differentiable ℂ (block n) := by
  have h (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun s : ℂ => (x:ℂ)^(-s)) := by
    have he : (fun s : ℂ => (x:ℂ)^(-s)) =
        fun s => Complex.exp (-s*(Real.log x:ℂ)) := by
      funext s
      exact (exp_log_eq_cpow s x hx).symm
    rw [he]
    fun_prop
  exact (((h _ (by positivity)).sub (h _ (by positivity))).sub
    (h _ (by positivity))).add (h _ (by positivity))

theorem block_bound (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖block n s‖ ≤ 2*‖s‖*(5*(n:ℝ)+1)^(-s.re-1) := by
  let a : ℝ := 5*n+1
  let f : ℝ → ℂ := fun x => (x:ℂ)^(-s)
  let C : ℝ := ‖s‖ * a^(-s.re-1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : ∀ x ∈ Icc a (a+3),
      HasDerivWithinAt f ((-s)*(x:ℂ)^(-s-1)) (Icc a (a+3)) x :=
    fun x hx => (complex_power_derivative (-s) x (ha.trans_le hx.1)).hasDerivWithinAt
  have hB : ∀ x ∈ Icc a (a+3), ‖(-s)*(x:ℂ)^(-s-1)‖ ≤ C := by
    intro x hx
    unfold C
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg s)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_Icc a (a+3)) (show a+1 ∈ Icc a (a+3) by constructor <;> linarith)
    (show a ∈ Icc a (a+3) by constructor <;> linarith)
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_Icc a (a+3)) (show a+2 ∈ Icc a (a+3) by constructor <;> linarith)
    (show a+3 ∈ Icc a (a+3) by constructor <;> linarith)
  rw [show a-(a+1) = -1 by ring, norm_neg, norm_one, mul_one] at h1
  rw [show a+3-(a+2) = 1 by ring, norm_one, mul_one] at h2
  have he : block n s = (f a-f (a+1))+(f (a+3)-f (a+2)) := by
    unfold block f a
    rw [show 5*(n:ℝ)+1+1=5*n+2 by ring,
      show 5*(n:ℝ)+1+2=5*n+3 by ring,
      show 5*(n:ℝ)+1+3=5*n+4 by ring]
    ring
  rw [he]
  have h := (norm_add_le (f a-f (a+1)) (f (a+3)-f (a+2))).trans (add_le_add h1 h2)
  unfold C a at h
  convert h using 1 <;> ring

def V : Set ℂ := {s | 1/2 < s.re ∧ ‖s‖ < 2}

theorem V_open : IsOpen V :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)

theorem V_convex : Convex ℝ V := by
  intro x hx y hy a b ha hb hab
  change 1/2 < x.re ∧ ‖x‖ < 2 at hx
  change 1/2 < y.re ∧ ‖y‖ < 2 at hy
  change 1/2 < (a • x+b • y).re ∧ ‖a • x+b • y‖ < 2
  have hlin (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    by_cases ha0 : a = 0
    · have hb1 : b=1 := by linarith
      simpa [ha0,hb1] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hu)
        (mul_nonneg hb hv.le)
  constructor
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hlin (x.re-1/2) (y.re-1/2) (by linarith [hx.1]) (by linarith [hy.1])]
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    nlinarith [hlin (2-‖x‖) (2-‖y‖) (by linarith [hx.2]) (by linarith [hy.2])]

theorem block_majorant_summable :
    Summable (fun n : ℕ => 4 / ((n:ℝ)+1)^(3/2:ℝ)) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)
  convert h.mul_left (4:ℝ) using 1
  funext n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  ring

theorem block_majorant (n : ℕ) (s : ℂ) (hs : s ∈ V) :
    ‖block n s‖ ≤ 4 / ((n:ℝ)+1)^(3/2:ℝ) := by
  change 1/2 < s.re ∧ ‖s‖ < 2 at hs
  have ha : 1 ≤ 5*(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : (0:ℝ) < (n:ℝ)+1 := by positivity
  have h := block_bound n s (by linarith [hs.1])
  rw [div_eq_mul_inv, ← Real.rpow_neg hb.le]
  refine h.trans ?_
  calc
    _ ≤ 4*(5*(n:ℝ)+1)^(-(3/2:ℝ)) := by
      exact mul_le_mul (by linarith [hs.2])
        (Real.rpow_le_rpow_of_exponent_le ha (by linarith [hs.1]))
        (Real.rpow_nonneg (by positivity) _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb (by linarith) (by norm_num)) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem Lfive_right (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n => block n s) (Lfive s) := by
  let c : ℂ := (5:ℂ)^(-s)
  have h (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      HasSum (fun n : ℕ => ((5*(n:ℝ)+k:ℝ):ℂ)^(-s))
        (c * hurwitzZeta ((k:ℝ)/5:ℝ) s) := by
    have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkR' : (k:ℝ) ≤ 4 := by exact_mod_cast hk'
    have hq := (hasSum_hurwitzZeta_of_one_lt_re (a := (k:ℝ)/5)
      (by constructor <;> linarith) hs).mul_left c
    convert hq using 1
    funext n
    rw [show 5*(n:ℝ)+k = 5*((n:ℝ)+(k:ℝ)/5) by ring,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 5) (by positivity)]
    push_cast
    simp only [c, Complex.cpow_neg, one_div]
  have hsum := (((h 1 (by omega) (by omega)).sub (h 2 (by omega) (by omega))).sub
    (h 3 (by omega) (by omega))).add (h 4 (by omega) (by omega))
  convert hsum using 1
  · funext n
    norm_num [block]
  · unfold Lfive ZMod.LFunction c
    have hsum5 (F : ZMod 5 → ℂ) : (∑ j : ZMod 5, F j) = F 0 + F 1 + F 2 + F 3 + F 4 := by
      have hu : (Finset.univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
      rw [hu]
      rw [Finset.sum_insert (show (0:ZMod 5) ∉ ({1,2,3,4}:Finset (ZMod 5)) by decide),
        Finset.sum_insert (show (1:ZMod 5) ∉ ({2,3,4}:Finset (ZMod 5)) by decide),
        Finset.sum_insert (show (2:ZMod 5) ∉ ({3,4}:Finset (ZMod 5)) by decide),
        Finset.sum_insert (show (3:ZMod 5) ∉ ({4}:Finset (ZMod 5)) by decide), Finset.sum_singleton]
      ring
    rw [hsum5]
    have h0 : chi5Int 0 = 0 := by decide
    have h1 : chi5Int 1 = 1 := by decide
    have h2 : chi5Int 2 = -1 := by decide
    have h3 : chi5Int 3 = -1 := by decide
    have h4 : chi5Int 4 = 1 := by decide
    have v1 : (1 : ZMod 5).val = 1 := by decide
    have v2 : (2 : ZMod 5).val = 2 := by decide
    have v3 : (3 : ZMod 5).val = 3 := by decide
    have v4 : (4 : ZMod 5).val = 4 := by decide
    norm_num [chi5,h0,h1,h2,h3,h4,ZMod.toAddCircle_apply,v1,v2,v3,v4] <;> ring

theorem Lfive_one_series :
    Lfive 1 = ∑' n : ℕ, block n 1 := by
  have hf : AnalyticOnNhd ℂ (fun s : ℂ => ∑' n, block n s) V :=
    (Complex.differentiableOn_tsum_of_summable_norm block_majorant_summable
      (fun n => (block_entire n).differentiableOn) V_open block_majorant).analyticOnNhd V_open
  have hg : AnalyticOnNhd ℂ Lfive V :=
    (ZMod.differentiable_LFunction_of_sum_zero chi5_sum).differentiableOn.analyticOnNhd V_open
  have he : (fun s : ℂ => ∑' n, block n s) =ᶠ[𝓝 (3/2:ℂ)] Lfive := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (3/2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact (Lfive_right z hz).tsum_eq
  have h := hf.eqOn_of_preconnected_of_eventuallyEq hg V_convex.isPreconnected
    (show (3/2:ℂ) ∈ V by norm_num [V,Complex.norm_div]) he
  exact (h (show (1:ℂ) ∈ V by norm_num [V])).symm

def A (x : ℝ) : ℝ := x^2+golden*x+1
def Q (x : ℝ) : ℝ := x^2+(1-golden)*x+1
def denom (x : ℝ) : ℝ := 1+x+x^2+x^3+x^4
def kernel (x : ℝ) : ℝ := (1-x^2)/denom x

theorem denom_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < denom x := by
  unfold denom
  have := hx.1
  positivity

theorem factor_denom (x : ℝ) : A x * Q x = denom x := by
  unfold A Q denom
  linear_combination -x^2*golden_sq

theorem A_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < A x := by
  have := hx.1
  have := golden_bounds.1
  unfold A
  positivity

theorem Q_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < Q x := by
  have := factor_denom x
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos (A_pos x hx).le hh
  linarith [denom_pos x hx]

theorem kernel_bounds (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ kernel x ∧ kernel x ≤ 1 := by
  have h0 := hx.1
  have h1 := hx.2
  have hx2 : x^2 ≤ 1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  unfold kernel
  constructor
  · exact div_nonneg (by linarith) (denom_pos x hx).le
  · rw [div_le_iff₀ (denom_pos x hx)]
    unfold denom
    nlinarith [pow_nonneg h0 3,pow_nonneg h0 4]

theorem kernel_continuous : ContinuousOn kernel (Icc 0 1) := by
  unfold kernel
  exact (by fun_prop : Continuous (fun x : ℝ => 1-x^2)).continuousOn.div
    (by unfold denom; fun_prop) (fun x hx => (denom_pos x hx).ne')

theorem kernel_primitive (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => (Real.log (A t)-Real.log (Q t))/Real.sqrt 5) (kernel x) x := by
  have hA : HasDerivAt A (2*x+golden) x := by
    unfold A
    convert (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul golden)).add_const 1 using 1 <;> simp [id, Pi.add_apply, Pi.pow_apply] <;> ring
  have hQ : HasDerivAt Q (2*x+1-golden) x := by
    unfold Q
    convert (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul (1-golden))).add_const 1 using 1 <;> simp [id, Pi.add_apply, Pi.pow_apply] <;> ring
  have h := (((Real.hasDerivAt_log (A_pos x hx).ne').comp x hA).sub
    ((Real.hasDerivAt_log (Q_pos x hx).ne').comp x hQ)).div_const (Real.sqrt 5)
  convert h using 1
  · rfl
  · rw [kernel, ← factor_denom]
    have h5 : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [(A_pos x hx).ne',(Q_pos x hx).ne',h5]
    unfold A Q golden
    ring

theorem kernel_integral :
    (∫ x in (0:ℝ)..1, kernel x) = 2*Real.log golden/Real.sqrt 5 := by
  have hc : IntervalIntegrable kernel volume 0 1 :=
    kernel_continuous.intervalIntegrable_of_Icc (by norm_num)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (Real.log (A t)-Real.log (Q t))/Real.sqrt 5)
    (fun x hx => kernel_primitive x (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx)) hc
  rw [h]
  have hA : A 1 = 2+golden := by unfold A; ring
  have hQ : Q 1 = 3-golden := by unfold Q; ring
  have hratio : (2+golden)/(3-golden) = golden^2 := by
    apply (div_eq_iff (by linarith [golden_bounds.2])).2
    nlinarith [golden_sq, congrArg (fun y : ℝ => y*golden) golden_sq]
  rw [hA,hQ, ← Real.log_div (by linarith [golden_bounds.1]) (by linarith [golden_bounds.2]),
    hratio,Real.log_pow]
  norm_num [A,Q] <;> ring

def polyTerm (n : ℕ) (x : ℝ) : ℝ :=
  x^(5*n)-x^(5*n+1)-x^(5*n+2)+x^(5*n+3)

theorem kernel_geometric_finite (N : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∑ n ∈ Finset.range N, polyTerm n x = kernel x*(1-x^(5*N)) := by
  have hk : kernel x*(1-x^5) = 1-x-x^2+x^3 := by
    unfold kernel
    field_simp [(denom_pos x hx).ne']
    unfold denom
    ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold polyTerm
    rw [show 5*(N+1)=5*N+5 by omega]
    simp only [pow_add]
    linear_combination x^(5*N)*(-hk)

theorem polyTerm_integral (n : ℕ) :
    (∫ x in (0:ℝ)..1, polyTerm n x) =
      1/(5*(n:ℝ)+1)-1/(5*n+2)-1/(5*n+3)+1/(5*n+4) := by
  unfold polyTerm
  have h (m : ℕ) : IntervalIntegrable (fun x : ℝ => x^m) volume 0 1 :=
    (continuous_id.pow m).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((h _).sub (h _) |>.sub (h _)) (h _),
    intervalIntegral.integral_sub ((h _).sub (h _)) (h _),
    intervalIntegral.integral_sub (h _) (h _)]
  simp only [integral_pow,one_pow,zero_pow, Nat.succ_ne_zero, if_false,sub_zero]
  push_cast
  ring

theorem block_one_real (n : ℕ) :
    block n 1 = ((∫ x in (0:ℝ)..1, polyTerm n x):ℝ) := by
  rw [polyTerm_integral,block]
  push_cast
  simp only [Complex.cpow_neg_one,one_div]

theorem partial_integral (N : ℕ) :
    (∑ n ∈ Finset.range N, ∫ x in (0:ℝ)..1, polyTerm n x) =
      (∫ x in (0:ℝ)..1, kernel x) -
        ∫ x in (0:ℝ)..1, kernel x*x^(5*N) := by
  have h : IntervalIntegrable kernel volume 0 1 :=
    kernel_continuous.intervalIntegrable_of_Icc (by norm_num)
  have h' : IntervalIntegrable (fun x => kernel x*x^(5*N)) volume 0 1 :=
    (kernel_continuous.mul (continuous_id.pow _).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_finset_sum (fun n _ =>
      (by unfold polyTerm; fun_prop : Continuous (polyTerm n)).intervalIntegrable 0 1),
    ← intervalIntegral.integral_sub h h']
  apply intervalIntegral.integral_congr
  intro x hx
  have hh := kernel_geometric_finite N x (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx)
  change (∑ n ∈ Finset.range N, polyTerm n x) = kernel x - kernel x*x^(5*N)
  rw [hh]
  ring

theorem integral_tail_bound (N : ℕ) :
    0 ≤ (∫ x in (0:ℝ)..1, kernel x*x^(5*N)) ∧
    (∫ x in (0:ℝ)..1, kernel x*x^(5*N)) ≤ 1/(5*(N:ℝ)+1) := by
  have h' : IntervalIntegrable (fun x => kernel x*x^(5*N)) volume 0 1 :=
    (kernel_continuous.mul (continuous_id.pow _).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  constructor
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    exact mul_nonneg (kernel_bounds x hx).1 (pow_nonneg hx.1 _)
  · have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      h' ((continuous_id.pow (5*N)).intervalIntegrable 0 1)
      (fun x hx => mul_le_of_le_one_left (pow_nonneg hx.1 _) (kernel_bounds x hx).2)
    change (∫ u in (0:ℝ)..1, kernel u*u^(5*N)) ≤ ∫ u in (0:ℝ)..1, u^(5*N) at h
    rw [integral_pow] at h
    simpa [Nat.cast_add,Nat.cast_mul] using h

theorem kernel_tail_zero :
    Tendsto (fun N : ℕ => ∫ x in (0:ℝ)..1, kernel x*x^(5*N)) atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => (5:ℝ)*N+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 5))
  have h := tendsto_inv_atTop_zero.comp hN
  apply squeeze_zero (fun n => (integral_tail_bound n).1) (fun n => (integral_tail_bound n).2)
  simpa [one_div, Function.comp_def] using h

theorem Lfive_one :
    Lfive 1 = ((2*Real.log golden/Real.sqrt 5:ℝ):ℂ) := by
  have hs : Summable (fun n : ℕ => block n 1) :=
    Summable.of_norm_bounded block_majorant_summable
      (fun n => block_majorant n 1 (by norm_num [V]))
  have hsum := hs.hasSum.tendsto_sum_nat
  have hr : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ∫ x in (0:ℝ)..1, polyTerm n x) atTop (𝓝 (∫ x in (0:ℝ)..1, kernel x)) := by
    have h := (tendsto_const_nhds (x := ∫ x in (0:ℝ)..1, kernel x)).sub kernel_tail_zero
    rw [sub_zero] at h
    exact h.congr' (Eventually.of_forall (fun n => (partial_integral n).symm))
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have he : (fun N : ℕ => ∑ n ∈ Finset.range N, block n 1) =
      fun N => (↑((∑ n ∈ Finset.range N, ∫ x in (0:ℝ)..1, polyTerm n x):ℝ):ℂ) := by
    funext N
    push_cast
    exact Finset.sum_congr rfl (fun n _ => block_one_real n)
  rw [he] at hsum
  have hu := tendsto_nhds_unique hsum (show Tendsto (fun N : ℕ =>
      (↑((∑ n ∈ Finset.range N, ∫ x in (0:ℝ)..1, polyTerm n x):ℝ):ℂ)) atTop
      (𝓝 (↑(∫ x in (0:ℝ)..1, kernel x):ℂ)) by simpa [Function.comp_def] using hc)
  rw [Lfive_one_series,hu,kernel_integral]

theorem eq403 :
    (5/8:ℝ) = (1/2:ℝ)*(Real.log golden/(Lfive 1).re)^2 := by
  rw [Lfive_one,Complex.ofReal_re]
  have hp : 0 < Real.log golden := Real.log_pos golden_bounds.1
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  field_simp [hp.ne',hs]
  nlinarith

#print axioms golden_sq
#print axioms golden_bounds
#print axioms chi5_mul
#print axioms chi5_sum
#print axioms block_entire
#print axioms block_bound
#print axioms V_open
#print axioms V_convex
#print axioms block_majorant_summable
#print axioms block_majorant
#print axioms Lfive_right
#print axioms Lfive_one_series
#print axioms denom_pos
#print axioms factor_denom
#print axioms A_pos
#print axioms Q_pos
#print axioms kernel_bounds
#print axioms kernel_continuous
#print axioms kernel_primitive
#print axioms kernel_integral
#print axioms kernel_geometric_finite
#print axioms polyTerm_integral
#print axioms block_one_real
#print axioms partial_integral
#print axioms integral_tail_bound
#print axioms kernel_tail_zero
#print axioms Lfive_one
#print axioms eq403
end
end M12.QuadraticLFive
