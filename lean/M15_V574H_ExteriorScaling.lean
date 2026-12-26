import M15_V574H_ContourMinors

/-! Exterior scaling with an undeformed core and bounded displacement
from the straight complex line. Exact exponential and differentiated-gap
bounds hold on the tilted frequency half-plane, including lower frequencies. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave.Contour

def clamp (R x : ℝ) := max (-R) (min R x)
def exterior (a : ℂ) (R x : ℝ) : ℂ := a*(x:ℂ)+(1-a)*(clamp R x:ℂ)

theorem clamp_core {R x : ℝ} (h : -R ≤ x ∧ x ≤ R) : clamp R x = x := by
  simp [clamp,min_eq_right h.2,max_eq_right h.1]
theorem clamp_right {R x : ℝ} (hR : 0 ≤ R) (hx : R ≤ x) : clamp R x = R := by
  simp [clamp,min_eq_left hx,max_eq_right (by linarith : -R ≤ R)]
theorem clamp_left {R x : ℝ} (hR : 0 ≤ R) (hx : x ≤ -R) : clamp R x = -R := by
  simp [clamp,min_eq_right (by linarith : x ≤ R),max_eq_left hx]
theorem clamp_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clamp R x| ≤ R := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
theorem exterior_core (a : ℂ) {R x : ℝ} (h : -R ≤ x ∧ x ≤ R) :
    exterior a R x = (x:ℂ) := by
  rw [exterior,clamp_core h]; ring
theorem exterior_right (a : ℂ) {R x : ℝ} (hR : 0 ≤ R) (hx : R ≤ x) :
    exterior a R x = (R:ℂ)+a*((x-R:ℝ):ℂ) := by
  rw [exterior,clamp_right hR hx]
  push_cast; ring
theorem exterior_left (a : ℂ) {R x : ℝ} (hR : 0 ≤ R) (hx : x ≤ -R) :
    exterior a R x = -(R:ℂ)+a*((x+R:ℝ):ℂ) := by
  rw [exterior,clamp_left hR hx]
  push_cast; ring
theorem exterior_cont (a : ℂ) (R : ℝ) : Continuous (exterior a R) := by
  unfold exterior clamp
  fun_prop
theorem exterior_one (R : ℝ) : exterior 1 R = Complex.ofReal := by
  funext x
  simp [exterior]
theorem exterior_error_bound (a : ℂ) {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    ‖(1-a)*(clamp R x:ℂ)‖ ≤ ‖1-a‖*R := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (clamp_abs hR x) (norm_nonneg _)

def tilted (a : ℂ) : Set ℂ := {q | 0 < (q*a).im}
theorem tilted_open (a : ℂ) : IsOpen (tilted a) :=
  isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.mul (continuous_const (y:=a))))
theorem tilted_ne (a : ℂ) {q : ℂ} (hq : q ∈ tilted a) : q ≠ 0 := by
  intro he
  simp [tilted,he] at hq
theorem tilted_one : tilted 1 = upperHalf := by
  ext q
  simp [tilted,upperHalf]
theorem tilted_contains_lower {t : ℝ} {q : ℂ} (hq : 0 < q.re) (ht : -q.im/q.re < t) :
    q ∈ tilted (1+(t:ℂ)*Complex.I) := by
  change 0 < (q*(1+(t:ℂ)*Complex.I)).im
  simp [Complex.mul_im,Complex.mul_re]
  have hh := (div_lt_iff₀ hq).mp ht
  linarith

def affine (a : ℂ) (E : ℝ → ℂ) (x : ℝ) := a*(x:ℂ)+E x

theorem affine_displacement (a : ℂ) (E : ℝ → ℂ) (x y : ℝ) :
    displacement (affine a E) x y =
    a*(|x-y|:ℝ)+ (E (max x y)-E (min x y)) := by
  unfold displacement affine
  rw [← show (max x y - min x y) = |x-y| by
    rcases le_total x y with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]]
  push_cast; ring

theorem affine_displacement_bound (a : ℂ) (E : ℝ → ℂ) (M : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (x y : ℝ) :
    ‖displacement (affine a E) x y‖ ≤ ‖a‖*|x-y|+2*M := by
  rw [affine_displacement]
  have h := norm_add_le (a*(|x-y|:ℝ)) (E (max x y)-E (min x y))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs] at h
  have he := norm_sub_le (E (max x y)) (E (min x y))
  linarith [hE (max x y),hE (min x y)]

theorem affine_exp_bound (a : ℂ) (E : ℝ → ℂ) (M Q δ : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (q : ℂ) (hq : ‖q‖ ≤ Q)
    (hδ : δ ≤ (q*a).im) (x y : ℝ) :
    ‖Complex.exp (2*Complex.I*q*displacement (affine a E) x y)‖ ≤
      Real.exp (4*Q*M)*Real.exp (-2*δ*|x-y|) := by
  rw [Complex.norm_exp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [affine_displacement,mul_add,Complex.add_re]
  have hmain : (2*Complex.I*q*(a*(|x-y|:ℝ))).re = -2*(q*a).im*|x-y| := by
    simp [Complex.mul_re,Complex.mul_im]; ring
  rw [hmain]
  have he := Complex.re_le_norm (2*Complex.I*q*(E (max x y)-E (min x y)))
  rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_I,mul_one] at he
  have hm : ‖E (max x y)-E (min x y)‖ ≤ 2*M := by
    linarith [norm_sub_le (E (max x y)) (E (min x y)),hE (max x y),hE (min x y)]
  have hM : 0 ≤ M := (norm_nonneg (E 0)).trans (hE 0)
  have hQ : 0 ≤ Q := (norm_nonneg q).trans hq
  have hmul := mul_le_mul hq hm (norm_nonneg _) hQ
  nlinarith [mul_le_mul_of_nonneg_right hδ (abs_nonneg (x-y))]

def gap (F : ℝ → ℂ) (q : ℂ) (x y : ℝ) :=
    1-Complex.exp (2*Complex.I*q*displacement F x y)
def gapD (F : ℝ → ℂ) (q : ℂ) (x y : ℝ) :=
    -(2*Complex.I*displacement F x y)*Complex.exp (2*Complex.I*q*displacement F x y)

theorem gap_deriv (F : ℝ → ℂ) (q : ℂ) (x y : ℝ) :
    HasDerivAt (fun w => gap F w x y) (gapD F q x y) q := by
  unfold gap gapD
  have h := (((hasDerivAt_id q).const_mul (2*Complex.I)).mul_const (displacement F x y)).cexp
  convert (hasDerivAt_const q (1:ℂ)).sub h using 1
  simp only [id_eq]; ring

theorem affine_gap_bound (a : ℂ) (E : ℝ → ℂ) (M Q : ℝ)
    (hE : ∀ x, ‖E x‖ ≤ M) (q : ℂ) (hq : ‖q‖ ≤ Q)
    (hδ : 0 ≤ (q*a).im) (x y : ℝ) :
    ‖gap (affine a E) q x y‖ ≤ 1+Real.exp (4*Q*M) := by
  unfold gap
  have he := affine_exp_bound a E M Q 0 hE q hq hδ x y
  simp at he
  have hh := norm_sub_le (1:ℂ) (Complex.exp (2*Complex.I*q*displacement (affine a E) x y))
  rw [norm_one] at hh
  linarith

theorem decay_linear_bound (δ : ℝ) (hδ : 0 < δ) (s : ℝ) (_hs : 0 ≤ s) :
    2*s*Real.exp (-2*δ*s) ≤ 1/δ := by
  have hu : 2*δ*s ≤ Real.exp (2*δ*s) := by linarith [Real.add_one_le_exp (2*δ*s)]
  have h2 := mul_le_mul_of_nonneg_right hu (Real.exp_nonneg (-2*δ*s))
  rw [← Real.exp_add,show 2*δ*s + -2*δ*s=0 by ring,Real.exp_zero] at h2
  apply (le_div_iff₀ hδ).mpr
  nlinarith

theorem affine_gapD_bound (a : ℂ) (E : ℝ → ℂ) (M Q δ : ℝ) (hδ : 0 < δ)
    (hE : ∀ x, ‖E x‖ ≤ M) (q : ℂ) (hq : ‖q‖ ≤ Q)
    (hδq : δ ≤ (q*a).im) (x y : ℝ) :
    ‖gapD (affine a E) q x y‖ ≤
      Real.exp (4*Q*M)*(‖a‖/δ+4*M) := by
  let s := |x-y|
  have hs : 0 ≤ s := abs_nonneg _
  have hM : 0 ≤ M := (norm_nonneg (E 0)).trans (hE 0)
  have h1 := affine_exp_bound a E M Q δ hE q hq hδq x y
  have h2 := affine_displacement_bound a E M hE x y
  unfold gapD
  rw [norm_mul,norm_neg,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_I,mul_one]
  calc
    _ ≤ (2*(‖a‖*s+2*M)) * (Real.exp (4*Q*M)*Real.exp (-2*δ*s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 (norm_nonneg _) (by positivity)
    _ = Real.exp (4*Q*M)*(‖a‖*(2*s*Real.exp (-2*δ*s)) + 4*M*Real.exp (-2*δ*s)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply add_le_add
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using decay_linear_bound δ hδ s hs) (norm_nonneg _)
      · simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith : -2*δ*s ≤ 0)) (by positivity : 0 ≤ 4*M)

end M15.Jost522.Fredholm.ComplexWave.Contour
