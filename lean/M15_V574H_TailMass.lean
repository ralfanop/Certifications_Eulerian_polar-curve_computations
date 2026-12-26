import M15_V574H_TailDecay
import M15_V574H_TailJacobian

/-! Finite absolute potential mass on the horizontal generator ends,
including the correct complex arc-length Jacobian. -/
noncomputable section
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry

theorem Jplus_bound (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n) :
    ‖Jplus k n z‖ ≤ 2*‖H1 k n z‖ := by
  have h1 : 1 < ‖H1 k n z‖ := hz
  have he := congrArg norm (Jplus_sq k n hz)
  rw [norm_pow] at he
  have hs := norm_add_le (1:ℂ) (H1 k n z^2)
  rw [norm_one,norm_pow] at hs
  change ‖S k n z‖ ≤ 1+‖H1 k n z‖^2 at hs
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith

theorem strip_weighted_tail {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ z : ℂ, R ≤ z.re → |z.im| ≤ B →
        z ∈ regular k n ∧ z ∈ outer k n ∧
        ‖P k n c z * Jplus k n z‖ ≤ C/z.re^6 := by
  obtain ⟨R,C,hR,hC,hp⟩ := strip_potential_decay_param hk hn B c
  obtain ⟨S,hS,hs⟩ := strip_regular_right_estimates hk hn B
  let A := (n:ℝ)*k
  have hA : 0 < A := mul_pos (by exact_mod_cast hn) hk
  refine ⟨max R S, C*(3*A), hR.trans_le (le_max_left _ _),by positivity,fun z hz hb => ?_⟩
  have hRz := (le_max_left R S).trans hz
  have hSz := (le_max_right R S).trans hz
  obtain ⟨hreg,hH1,hF,h4,hs1,hL,hL'⟩ := hs z hSz hb
  have houter : z ∈ outer k n := lt_of_lt_of_le (by norm_num) hH1
  refine ⟨hreg,houter,?_⟩
  have hzf : z.re ≤ ‖F k n z‖ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hF)
  have hf0 : 0 < ‖F k n z‖ := (by linarith : 0 < z.re).trans_le hzf
  have hz1 : 1 ≤ ‖z‖ := (by linarith : 1 ≤ z.re).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hz0 : z ≠ 0 := by intro he; rw [he,norm_zero] at hz1; linarith
  have hs0 : Complex.sinh ((k:ℂ)*z) ≠ 0 := by intro he; rw [he,norm_zero] at hs1; linarith
  have hJ := Jplus_bound k n houter
  rw [H1_eq_log hk.ne' n hz0 hs0,norm_mul,norm_pow] at hJ
  have hJ' : ‖Jplus k n z‖ ≤ 3*A*‖F k n z‖^2 := by
    have h := mul_le_mul_of_nonneg_left hL' (sq_nonneg ‖F k n z‖)
    change ‖L k n z‖ ≤ 3*A/2 at hL'
    nlinarith
  rw [norm_mul]
  calc
    _ ≤ (C/‖F k n z‖^8)*(3*A*‖F k n z‖^2) :=
      mul_le_mul (hp z hRz hb).1 hJ' (norm_nonneg _) (by positivity)
    _ = C*(3*A)/‖F k n z‖^6 := by field_simp [hf0.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by linarith) hzf 6)

theorem reflected_weighted_tail {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) (c : ℂ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ z : ℂ, R ≤ -z.re → |z.im| ≤ B →
        z ∈ regular k n ∧ z ∈ outer k n ∧
        ‖P k n c z * Jminus k n z‖ ≤ C/(-z.re)^6 := by
  obtain ⟨R,C,hR,hC,h⟩ := strip_weighted_tail hk hn B c
  refine ⟨R,C,hR,hC,fun z hz hb => ?_⟩
  obtain ⟨hh,ho,hm⟩ := h (-z) (by simpa using hz) (by simpa using hb)
  refine ⟨(regular_reflection k n z).mp hh,by simpa [outer,H1_odd] using ho,?_⟩
  simpa only [P_even,Jplus_odd,Jminus,Complex.neg_re] using hm

def shifted (y x : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I

theorem shifted_re (y x : ℝ) : (shifted y x).re = x := by simp [shifted,Complex.mul_re]
theorem shifted_im (y x : ℝ) : (shifted y x).im = y := by simp [shifted,Complex.mul_im]
theorem shifted_cont (y : ℝ) : Continuous (shifted y) := Complex.continuous_ofReal.add continuous_const

theorem shifted_tail_integrable {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) (c : ℂ) :
    ∃ R : ℝ, 0 < R ∧ IntegrableOn (fun x => P k n c (shifted y x)*Jplus k n (shifted y x)) (Ioi R) := by
  obtain ⟨R,C,hR,hC,ht⟩ := strip_weighted_tail hk hn |y| c
  refine ⟨R,hR,?_⟩
  have hbase : IntegrableOn (fun x : ℝ => x^(-6:ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hcont : ContinuousOn (fun x => P k n c (shifted y x)*Jplus k n (shifted y x)) (Ioi R) := by
    intro x hx
    obtain ⟨hreg,hout,_⟩ := ht (shifted y x) (by rw [shifted_re]; exact le_of_lt hx) (by rw [shifted_im])
    exact ((P_analytic k n c hreg).continuousAt.comp (shifted_cont y).continuousAt |>.mul
      ((Jplus_analytic k n hout).continuousAt.comp (shifted_cont y).continuousAt)).continuousWithinAt
  apply (hbase.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h := (ht (shifted y x) (by rw [shifted_re]; exact le_of_lt hx) (by rw [shifted_im])).2.2
  rw [shifted_re] at h
  rw [show (-6:ℝ) = -(6:ℝ) by norm_num, Real.rpow_neg (hR.trans hx).le,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simpa [div_eq_mul_inv] using h

end M15.Normalized.ComplexGeometry
