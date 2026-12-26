import M15_V574H_TailRegularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Quantitative control of the full potential along shifted generator
tails. This is a bound in the generator coordinate, not a claimed
proper-distance sector inverse theorem. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry

def L1 (k : ℝ) (n : ℕ) (z : ℂ) :=
    ((n:ℂ)-1)/z^2 - (n:ℂ)*(k:ℂ)^2/Complex.sinh ((k:ℂ)*z)^2

theorem L_deriv {k : ℝ} (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    HasDerivAt (L k n) (L1 k n z) z := by
  have h1 := (hasDerivAt_const z ((1:ℂ)-(n:ℂ))).div (hasDerivAt_id z) hz
  have hd : HasDerivAt (fun w : ℂ => (k:ℂ)*w) (k:ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (k:ℂ)
  have h2 := hd.ccosh.div hd.csinh hs
  have hh := h1.add (h2.const_mul ((n:ℂ)*(k:ℂ)))
  have he : L k n =
      fun w => ((1:ℂ)-(n:ℂ))/id w + (n:ℂ)*(k:ℂ)*(Complex.cosh ((k:ℂ)*w)/Complex.sinh ((k:ℂ)*w)) := by
    funext w; unfold L; simp only [id_eq]; ring
  rw [he]
  apply hh.congr_deriv
  unfold L1
  simp only [id_eq]
  field_simp [hz,hs]
  linear_combination -((n:ℂ)*(k:ℂ)^2*z^2) * Complex.cosh_sq_sub_sinh_sq ((k:ℂ)*z)

theorem H2_eq_log {k : ℝ} (hk : k ≠ 0) (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hs : Complex.sinh ((k:ℂ)*z) ≠ 0) :
    H2 k n z = F k n z^2*(2*(L k n z)^2+L1 k n z) := by
  have hc : Continuous (fun w : ℂ => Complex.sinh ((k:ℂ)*w)) :=
    Complex.differentiable_sinh.continuous.comp (continuous_const.mul continuous_id)
  have he : (H1 k n) =ᶠ[𝓝 z] (fun w => F k n w^2*L k n w) := by
    filter_upwards [isOpen_ne.mem_nhds hz, hc.continuousAt.eventually_ne hs] with w hw hw'
    exact H1_eq_log hk n hw hw'
  have hd := ((F_deriv_log hk n hz hs).pow 2).mul (L_deriv n hz hs)
  rw [H2,(hd.congr_of_eventuallyEq he).deriv]
  ring

theorem L1_bound (k : ℝ) (n : ℕ) {z : ℂ}
    (hz : 1 ≤ ‖z‖) (hs : 1 ≤ ‖Complex.sinh ((k:ℂ)*z)‖) :
    ‖L1 k n z‖ ≤ ‖(n:ℂ)-1‖ + (n:ℝ)*k^2 := by
  unfold L1
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_div,norm_pow,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact add_le_add (div_le_self (norm_nonneg _) (one_le_pow₀ hz)) (div_le_self (by positivity) (one_le_pow₀ hs))

theorem H_norm_lower (k : ℝ) (n : ℕ) {z : ℂ} (hf : 4 ≤ ‖F k n z‖) :
    ‖F k n z‖^2/4 ≤ ‖H k n z‖ := by
  rw [H_eq_F]
  have hh := norm_sub_norm_le (F k n z^2/2) (-(1:ℂ))
  rw [norm_div,norm_pow,norm_neg,norm_one,show ‖(2:ℂ)‖=2 by norm_num,sub_neg_eq_add,add_comm] at hh
  nlinarith

theorem S_norm_lower (k : ℝ) (n : ℕ) {z : ℂ} (hf : 4 ≤ ‖H1 k n z‖) :
    ‖H1 k n z‖^2/2 ≤ ‖S k n z‖ := by
  unfold S
  have hh := norm_sub_norm_le (H1 k n z^2) (-(1:ℂ))
  rw [norm_pow,norm_neg,norm_one,sub_neg_eq_add,add_comm] at hh
  nlinarith

theorem strip_potential_decay_param {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
        ‖P k n c z‖ ≤ C / ‖F k n z‖^8 ∧ ‖P k n c z‖ ≤ C / z.re^8 := by
  obtain ⟨R,hR,ht⟩ := strip_regular_right_estimates hk hn B
  let A : ℝ := (n:ℝ)*k
  let D := 2*(3*A/2)^2+‖(n:ℂ)-1‖+(n:ℝ)*k^2
  let CV := 256*D/A^4
  let CK := 128/A^2
  have hA : 0 < A := mul_pos (by exact_mod_cast hn) hk
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCV : 0 ≤ CV := by dsimp [CV]; positivity
  have hCK : 0 ≤ CK := by dsimp [CK]; positivity
  refine ⟨R,(1+4*‖c‖)*CV+2*‖c‖*CK,hR,by positivity,fun z hz hb => ?_⟩
  obtain ⟨hreg,hH1,hF,h4,hs1,hL,hL'⟩ := ht z hz hb
  let f := ‖F k n z‖
  have hzf : z.re ≤ f := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hF)
  have hf : 4 ≤ f := h4.trans hzf
  have hf0 : 0 < f := by linarith
  have hz1 : 1 ≤ ‖z‖ := (by linarith : 1 ≤ z.re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hz0 : z ≠ 0 := by intro he; rw [he,norm_zero] at hz1; linarith
  have hs0 : Complex.sinh ((k:ℂ)*z) ≠ 0 := by intro he; rw [he,norm_zero] at hs1; linarith
  have hL1 := L1_bound k n hz1 hs1
  have hnormL2 : ‖L k n z‖^2 ≤ (3*A/2)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact hL'
  have h2 : ‖H2 k n z‖ ≤ f^2*D := by
    rw [H2_eq_log hk.ne' n hz0 hs0,norm_mul,norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := norm_add_le (2*L k n z^2) (L1 k n z)
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,norm_pow] at hh
    dsimp [D]; linarith
  have h1 : f^2*(A/2) ≤ ‖H1 k n z‖ := by
    rw [H1_eq_log hk.ne' n hz0 hs0,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  have hh : f^2/4 ≤ ‖H k n z‖ := H_norm_lower k n hf
  have hs : A^2*f^4/8 ≤ ‖S k n z‖ := by
    have hh' := S_norm_lower k n hH1
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ f^2*(A/2)) h1 2
    nlinarith
  have hdenV : (f^2/4)*(A^2*f^4/8)^2 ≤ ‖H k n z‖*‖S k n z‖^2 :=
    mul_le_mul hh (pow_le_pow_left₀ (by positivity) hs 2) (by positivity) (norm_nonneg _)
  have hdenK : (f^2/4)^2*(A^2*f^4/8) ≤ ‖H k n z‖^2*‖S k n z‖ :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) hs (by positivity) (by positivity)
  have hv : ‖V k n z‖ ≤ CV/f^8 := by
    unfold V
    rw [norm_div,norm_mul,norm_pow]
    calc
      _ ≤ (f^2*D)/((f^2/4)*(A^2*f^4/8)^2) :=
        div_le_div_of_nonneg_right h2 (by positivity) |>.trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenV)
      _ = _ := by dsimp [CV]; field_simp [hA.ne',hf0.ne']; ring
  have hkap : ‖K k n z‖ ≤ CK/f^8 := by
    unfold K
    rw [norm_div,norm_one,norm_mul,norm_pow]
    calc
      _ ≤ 1/((f^2/4)^2*(A^2*f^4/8)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenK
      _ = _ := by dsimp [CK]; field_simp [hA.ne',hf0.ne']; ring
  have hP : P k n c z = (1-4*c)*V k n z + 2*c*K k n z := by unfold P W; ring
  have hp : ‖P k n c z‖ ≤ ((1+4*‖c‖)*CV+2*‖c‖*CK)/f^8 := by
    rw [hP]
    have hcc : ‖(1:ℂ)-4*c‖ ≤ 1+4*‖c‖ := by
      simpa [norm_mul] using norm_sub_le (1:ℂ) (4*c)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,add_div]
    exact add_le_add (mul_le_mul hcc hv (norm_nonneg _) (by positivity) |>.trans_eq (by ring))
      (mul_le_mul_of_nonneg_left hkap (by positivity) |>.trans_eq (by ring))
  exact ⟨hp,hp.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < z.re^8) (pow_le_pow_left₀ (by linarith) hzf 8))⟩

theorem strip_potential_decay {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
        ‖P k n c z‖ ≤ C / z.re^8 := by
  obtain ⟨R,C,hR,hC,h⟩ := strip_potential_decay_param hk hn B c
  exact ⟨R,C,hR,hC,fun z hz hb => (h z hz hb).2⟩

end M15.Normalized.ComplexGeometry
