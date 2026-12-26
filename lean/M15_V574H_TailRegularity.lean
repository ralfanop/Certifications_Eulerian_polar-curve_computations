import M15_V574H_ComplexJacobian
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Explicit zero-free complex ends of the full normalized geometry.
The width of the horizontal strip in the generator coordinate is arbitrary
but fixed. No entire continuation in the proper-distance variable is assumed. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def F (k : ℝ) (n : ℕ) (z : ℂ) := z * sinhc ((k:ℂ)*z)^n

theorem F_entire (k : ℝ) (n : ℕ) : Differentiable ℂ (F k n) :=
  differentiable_id.mul ((sinhc_entire.comp (differentiable_id.const_mul (k:ℂ))).pow n)

theorem F_analytic (k : ℝ) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (F k n) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall (F_entire k n))

theorem H_eq_F (k : ℝ) (n : ℕ) (z : ℂ) : H k n z = 1 + F k n z ^ 2 / 2 := rfl

theorem H1_eq_F (k : ℝ) (n : ℕ) (z : ℂ) :
    H1 k n z = F k n z * deriv (F k n) z := by
  have h := (((F_entire k n z).hasDerivAt.pow 2).div_const 2).const_add 1
  unfold H1
  rw [show H k n = fun z => 1+F k n z^2/2 from rfl, h.deriv]
  ring

theorem sinh_norm_lower (z : ℂ) :
    (Real.exp z.re - Real.exp (-z.re))/2 ≤ ‖Complex.sinh z‖ := by
  unfold Complex.sinh
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hh := norm_sub_norm_le (Complex.exp z) (Complex.exp (-z))
  simpa [Complex.norm_exp] using hh

theorem cosh_sub_sinh (z : ℂ) : Complex.cosh z - Complex.sinh z = Complex.exp (-z) := by
  unfold Complex.cosh Complex.sinh
  ring

theorem cosh_ratio_error {z : ℂ} (hz : Complex.sinh z ≠ 0) :
    ‖Complex.cosh z / Complex.sinh z - 1‖ =
      Real.exp (-z.re) / ‖Complex.sinh z‖ := by
  rw [show Complex.cosh z / Complex.sinh z - 1 = (Complex.cosh z-Complex.sinh z)/Complex.sinh z by field_simp [hz], cosh_sub_sinh, norm_div, Complex.norm_exp, Complex.neg_re]

def Bc (k : ℝ) (z : ℂ) := sinhc ((k:ℂ)*z)

theorem Bc_formula {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    Bc k z = Complex.sinh ((k:ℂ)*z)/((k:ℂ)*z) :=
  sinhc_formula (mul_ne_zero (by exact_mod_cast hk) hz)

theorem Bc_deriv {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    HasDerivAt (Bc k)
      (Bc k z * ((k:ℂ)*Complex.cosh ((k:ℂ)*z)/Complex.sinh ((k:ℂ)*z) - 1/z)) z := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hd0 : HasDerivAt (fun w : ℂ => (k:ℂ)*w) (k:ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (k:ℂ)
  have hd := hd0.csinh.div hd0 (show (k:ℂ)*z ≠ 0 from mul_ne_zero hn hz)
  have he : (fun w : ℂ => Bc k w) =ᶠ[𝓝 z]
      (fun w : ℂ => Complex.sinh ((k:ℂ)*w)/((k:ℂ)*w)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact Bc_formula hk hw
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [Bc_formula hk hz]
  field_simp [hn,hz,hs]
  ring

def L (k : ℝ) (n : ℕ) (z : ℂ) :=
    (1-(n:ℂ))/z + (n:ℂ)*(k:ℂ)*Complex.cosh ((k:ℂ)*z)/Complex.sinh ((k:ℂ)*z)

theorem F_deriv_log {k : ℝ} (hk : k ≠ 0) (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    HasDerivAt (F k n) (F k n z * L k n z) z := by
  cases n with
  | zero =>
    have hF : F k 0 = id := by funext w; simp [F]
    rw [hF]
    simpa [L,hz] using (hasDerivAt_id z : HasDerivAt id 1 z)
  | succ n =>
    have hd := (hasDerivAt_id z).mul ((Bc_deriv hk hz hs).pow (n+1))
    apply hd.congr_deriv
    change _ = F k (n+1) z * L k (n+1) z
    simp only [F,L,Bc,id_eq,Nat.cast_succ,pow_succ,Nat.add_sub_cancel]
    field_simp [hz,hs]
    ring

theorem H1_eq_log {k : ℝ} (hk : k ≠ 0) (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    H1 k n z = F k n z ^ 2 * L k n z := by
  rw [H1_eq_F, (F_deriv_log hk n hz hs).deriv]
  ring

theorem norm_F_lower {k : ℝ} (hk : k ≠ 0) (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : ‖(k:ℂ)*z‖ ≤ ‖Complex.sinh ((k:ℂ)*z)‖) :
    ‖z‖ ≤ ‖F k n z‖ := by
  unfold F
  rw [norm_mul,norm_pow,sinhc_formula (mul_ne_zero (by exact_mod_cast hk) hz),norm_div]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀
    ((one_le_div (norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast hk) hz))).mpr hs))

theorem L_error_bound {k : ℝ} (hk : 0 < k) (n : ℕ) {z : ℂ} (_hz : z ≠ 0)
    (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    ‖L k n z - ((n:ℝ)*k:ℝ)‖ ≤ ‖(1:ℂ)-(n:ℂ)‖/‖z‖ +
      ((n:ℝ)*k)*(Real.exp (-k*z.re)/‖Complex.sinh ((k:ℂ)*z)‖) := by
  have he : L k n z - (((n:ℝ)*k:ℝ):ℂ) =
      (1-(n:ℂ))/z + (n:ℂ)*(k:ℂ)*(Complex.cosh ((k:ℂ)*z)/Complex.sinh ((k:ℂ)*z)-1) := by
    unfold L
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,norm_mul,cosh_ratio_error hs,Complex.mul_re]
  simp [Real.norm_of_nonneg hk.le]

theorem eventually_exp_large {k : ℝ} (hk : 0 < k) (C : ℝ) :
    ∃ R : ℝ, ∀ x ≥ R, C*(k*x) ≤ Real.exp (k*x) := by
  have ht : Tendsto (fun y : ℝ => Real.exp y / y) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop C))
  refine ⟨max T 1/k,fun x hx => ?_⟩
  have hy : max T 1 ≤ k*x := by
    have hh := (div_le_iff₀ hk).mp hx
    nlinarith
  exact (le_div_iff₀ (by linarith [le_max_right T (1:ℝ)] : 0 < k*x)).mp
    (hT _ ((le_max_left _ _).trans hy))

theorem strip_sinh_lower {k : ℝ} (hk : 0 < k) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
      1 ≤ ‖Complex.sinh ((k:ℂ)*z)‖ ∧ ‖(k:ℂ)*z‖ ≤ ‖Complex.sinh ((k:ℂ)*z)‖ := by
  obtain ⟨T,hT⟩ := eventually_exp_large hk 8
  refine ⟨max (max T (1/k)) (max B 1),by positivity,fun z hz hb => ?_⟩
  have hx : 0 < z.re := lt_of_lt_of_le (by positivity : 0 < max (max T (1/k)) (max B 1)) hz
  have hxB : B ≤ z.re := (le_max_left B 1).trans ((le_max_right _ _).trans hz)
  have hxT : T ≤ z.re := (le_max_left T _).trans ((le_max_left _ _).trans hz)
  have hkx : 1 ≤ k*z.re := by
    have hh := (div_le_iff₀ hk).mp ((le_max_right T (1/k)).trans ((le_max_left _ _).trans hz))
    nlinarith
  have he : Real.exp (-(k*z.re)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlo := sinh_norm_lower ((k:ℂ)*z)
  have hre : ((k:ℂ)*z).re = k*z.re := by simp [Complex.mul_re]
  rw [hre] at hlo
  have h8 := hT z.re hxT
  have hn : ‖(k:ℂ)*z‖ ≤ 2*(k*z.re) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
    have hh := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hx] at hh
    nlinarith [mul_le_mul_of_nonneg_left (hb.trans hxB) hk.le, mul_le_mul_of_nonneg_left hh hk.le]
  constructor <;> linarith

theorem strip_regular_right_estimates {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
        z ∈ regular k n ∧ 4 ≤ ‖H1 k n z‖ ∧ ‖z‖ ≤ ‖F k n z‖ ∧
        4 ≤ z.re ∧ 1 ≤ ‖Complex.sinh ((k:ℂ)*z)‖ ∧
        ((n:ℝ)*k)/2 ≤ ‖L k n z‖ ∧ ‖L k n z‖ ≤ 3*((n:ℝ)*k)/2 := by
  obtain ⟨T,hT,hstrip⟩ := strip_sinh_lower hk B
  let A : ℝ := (n:ℝ)*k
  have hA : 0 < A := mul_pos (by exact_mod_cast hn) hk
  obtain ⟨T',hT'⟩ := eventually_exp_large hk 4
  let R := max (max T T') (max (max 4 (4*‖(1:ℂ)-(n:ℂ)‖/A)) (max (1/k) (4/A)))
  have hR : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ)<4)
    ((le_max_left 4 _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨R,hR,fun z hz hb => ?_⟩
  have hx : 0 < z.re := hR.trans_le hz
  have hz0 : z ≠ 0 := by intro he; simp [he] at hx
  have hnorm : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  obtain ⟨hs1,hs2⟩ := hstrip z ((le_max_left T T').trans ((le_max_left _ _).trans hz)) hb
  have hs : Complex.sinh ((k:ℂ)*z) ≠ 0 := by
    intro he
    rw [he,norm_zero] at hs1
    linarith
  have hf : ‖z‖ ≤ ‖F k n z‖ := norm_F_lower hk.ne' n hz0 hs2
  have h4 : 4 ≤ z.re := ((le_max_left 4 _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hz
  have hr1 : 4*‖(1:ℂ)-(n:ℂ)‖/A ≤ z.re := ((le_max_right 4 _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hz
  have hr2 : 1/k ≤ z.re := ((le_max_left (1/k) _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hr3 : 4/A ≤ z.re := ((le_max_right (1/k) _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hz
  have hA1 : ‖(1:ℂ)-(n:ℂ)‖/‖z‖ ≤ A/4 := by
    apply (div_le_iff₀ (norm_pos_iff.mpr hz0)).mpr
    have hh := (div_le_iff₀ hA).mp (hr1.trans hnorm)
    linarith
  have h4A : 4 ≤ A*‖F k n z‖ := by
    have hh := (div_le_iff₀ hA).mp ((hr3.trans hnorm).trans hf)
    nlinarith
  have hkx : 1 ≤ k*z.re := by
    have hh := (div_le_iff₀ hk).mp hr2
    nlinarith
  have he := hT' z.re ((le_max_right T T').trans ((le_max_left _ _).trans hz))
  have he4 : 4 ≤ Real.exp (k*z.re) := by linarith
  have hexp : Real.exp (-k*z.re) ≤ 1/4 := by
    rw [show -k*z.re = -(k*z.re) by ring,Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by norm_num at he4 ⊢; exact he4)
  have hratio : Real.exp (-k*z.re)/‖Complex.sinh ((k:ℂ)*z)‖ ≤ 1/4 :=
    (div_le_self (Real.exp_nonneg _) hs1).trans hexp
  have hL := L_error_bound hk n hz0 hs
  change ‖L k n z - (A:ℂ)‖ ≤ ‖(1:ℂ)-(n:ℂ)‖/‖z‖ + A*(Real.exp (-k*z.re)/‖Complex.sinh ((k:ℂ)*z)‖) at hL
  have hL' : ‖L k n z-(A:ℂ)‖ ≤ A/2 := by
    have hh := mul_le_mul_of_nonneg_left hratio hA.le
    change A * _ ≤ _ at hh
    linarith
  have hLn : A/2 ≤ ‖L k n z‖ := by
    have hh := norm_sub_norm_le (A:ℂ) (L k n z)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg hA.le] at hh
    linarith
  have hF4 : 4 ≤ ‖F k n z‖ := (h4.trans hnorm).trans hf
  have hH1 : 4 ≤ ‖H1 k n z‖ := by
    rw [H1_eq_log hk.ne' n hz0 hs,norm_mul,norm_pow]
    have h := mul_le_mul_of_nonneg_left hLn (sq_nonneg ‖F k n z‖)
    have hh := mul_le_mul_of_nonneg_right h4A (norm_nonneg (F k n z))
    nlinarith
  have hLupper : ‖L k n z‖ ≤ 3*A/2 := by
    have hh := norm_sub_norm_le (L k n z) (A:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg hA.le] at hh
    linarith
  refine ⟨⟨?_,?_⟩,hH1,hf,h4,hs1,hLn,hLupper⟩
  · intro hzero
    rw [H_eq_F] at hzero
    have h' : F k n z^2/2 = -(1:ℂ) := by linear_combination hzero
    have hh := congrArg norm h'
    rw [norm_div,norm_pow,norm_neg,norm_one,show ‖(2:ℂ)‖=2 by norm_num] at hh
    nlinarith
  · intro hzero
    unfold S at hzero
    have h' : H1 k n z^2 = -(1:ℂ) := by linear_combination hzero
    have hh := congrArg norm h'
    rw [norm_pow,norm_neg,norm_one] at hh
    nlinarith

theorem strip_regular_right {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
        z ∈ regular k n ∧ 1 < ‖H1 k n z‖ ∧ ‖z‖ ≤ ‖F k n z‖ := by
  obtain ⟨R,hR,h⟩ := strip_regular_right_estimates hk hn B
  refine ⟨R,hR,fun z hz hb => ?_⟩
  obtain ⟨hr,h1,hf,_,_,_,_⟩ := h z hz hb
  exact ⟨hr,lt_of_lt_of_le (by norm_num) h1,hf⟩

end M15.Normalized.ComplexGeometry
