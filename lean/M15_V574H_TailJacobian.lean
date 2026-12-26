import M15_V574H_TailRegularity
import M15_V574H_OriginalGeometry

/-! The complex square-root branch on each end is selected without
requiring S itself to stay in the principal slit plane. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def outer (k : ℝ) (n : ℕ) : Set ℂ := {z | 1 < ‖H1 k n z‖}
def T (k : ℝ) (n : ℕ) (z : ℂ) := 1 + (H1 k n z)⁻¹ ^ 2
def Jplus (k : ℝ) (n : ℕ) (z : ℂ) := H1 k n z * T k n z ^ (1/2:ℂ)
def Jminus (k : ℝ) (n : ℕ) (z : ℂ) := - Jplus k n z

theorem outer_open (k : ℝ) (n : ℕ) : IsOpen (outer k n) :=
  isOpen_lt continuous_const ((H1_entire k n).continuous.norm)

theorem outer_H1_ne {k : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ outer k n) : H1 k n z ≠ 0 := by
  intro h
  change 1 < ‖H1 k n z‖ at hz
  rw [h,norm_zero] at hz
  linarith

theorem T_slit {k : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ outer k n) : T k n z ∈ slitPlane := by
  have h1 : 1 < ‖H1 k n z‖ := hz
  have h : ‖(H1 k n z)⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow,norm_inv]
    have hh : ‖H1 k n z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    nlinarith [inv_nonneg.mpr (norm_nonneg (H1 k n z))]
  apply Complex.mem_slitPlane_iff.mpr
  left
  unfold T
  rw [Complex.add_re,Complex.one_re]
  have hh := Complex.abs_re_le_norm ((H1 k n z)⁻¹ ^ 2)
  linarith [neg_abs_le ((H1 k n z)⁻¹ ^ 2).re]

theorem Jplus_sq (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n) :
    Jplus k n z ^ 2 = S k n z := by
  rw [Jplus,mul_pow,← Complex.cpow_nat_mul]
  norm_num [T,S]
  field_simp [outer_H1_ne hz]
  ring

theorem Jminus_sq (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n) :
    Jminus k n z ^ 2 = S k n z := by simp [Jminus,Jplus_sq k n hz]

theorem Jplus_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n) :
    AnalyticAt ℂ (Jplus k n) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [outer_open k n |>.mem_nhds hz] with w hw
  have ht : DifferentiableAt ℂ (T k n) w := by
    unfold T
    exact (differentiableAt_const _).add (((H1_entire k n w).inv (outer_H1_ne hw)).pow 2)
  unfold Jplus
  exact (H1_entire k n w).mul (ht.cpow_const (T_slit hw))

theorem Jminus_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n) :
    AnalyticAt ℂ (Jminus k n) z := (Jplus_analytic k n hz).neg

theorem Jplus_ne (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ outer k n)
    (hr : z ∈ regular k n) : Jplus k n z ≠ 0 := by
  intro h
  have hh := Jplus_sq k n hz
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
  exact hr.2 hh.symm

theorem Jplus_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) {u : ℝ}
    (hu : 0 < u) (hz : (u:ℂ) ∈ outer k n) :
    Jplus k n u = ((scaledGenerator k hk n).D u : ℂ) := by
  have hp0 := hp_pos hk hu n
  have hT : 0 ≤ (1+(hp k n u)⁻¹^2 : ℝ) := by positivity
  have hroot : ((1+(hp k n u)⁻¹^2:ℝ):ℂ) ^ (1/2:ℂ) = (Real.sqrt (1+(hp k n u)⁻¹^2):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hT]
    congr 1
    push_cast
    norm_num
  have hform : Jplus k n u = ((hp k n u * Real.sqrt (1+(hp k n u)⁻¹^2):ℝ):ℂ) := by
    rw [Jplus,T,H1_real,← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_add]
    change (hp k n u:ℂ) * ((1+(hp k n u)⁻¹^2:ℝ):ℂ)^(1/2:ℂ) = _
    rw [hroot,← Complex.ofReal_mul]
  rw [hform]
  apply congrArg Complex.ofReal
  have he := Jplus_sq k n hz
  rw [hform,← Complex.ofReal_pow,S_real,Complex.ofReal_inj] at he
  have hD := (scaledGenerator k hk n).D_sq u
  change (scaledGenerator k hk n).D u ^ 2 = 1+hp k n u^2 at hD
  have hpos := mul_nonneg hp0.le (Real.sqrt_nonneg (1+(hp k n u)⁻¹^2))
  have hpos2 := (scaledGenerator k hk n).D_pos u
  exact (sq_eq_sq₀ hpos hpos2.le).mp (he.trans hD.symm)

theorem Jplus_odd (k : ℝ) (n : ℕ) (z : ℂ) :
    Jplus k n (-z) = -Jplus k n z := by
  rw [Jplus,Jplus,H1_odd]
  have ht : T k n (-z) = T k n z := by unfold T; rw [H1_odd,inv_neg,neg_sq]
  rw [ht,neg_mul]

theorem Jminus_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) {u : ℝ}
    (hu : u < 0) (hz : (u:ℂ) ∈ outer k n) :
    Jminus k n u = ((scaledGenerator k hk n).D u : ℂ) := by
  have ho : ((-u:ℝ):ℂ) ∈ outer k n := by
    change 1 < ‖H1 k n ((-u:ℝ):ℂ)‖
    rw [Complex.ofReal_neg,H1_odd,norm_neg]
    exact hz
  have hh := Jplus_real k hk n (neg_pos.mpr hu) ho
  rw [Complex.ofReal_neg,Jplus_odd,(scaledGenerator k hk n).D_even u] at hh
  exact hh

theorem strip_regular_ends {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ B →
      z ∈ regular k n ∧ z ∈ outer k n := by
  obtain ⟨R,hR,hr⟩ := strip_regular_right hk hn B
  refine ⟨R,hR,fun z hz hb => ?_⟩
  rcases le_total 0 z.re with h|h
  · rw [abs_of_nonneg h] at hz
    exact ⟨(hr z hz hb).1,(hr z hz hb).2.1⟩
  · rw [abs_of_nonpos h] at hz
    have hh := hr (-z) (by simpa using hz) (by simpa using hb)
    exact ⟨(regular_reflection k n z).mp hh.1,by simpa [outer,H1_odd] using hh.2.1⟩

theorem normalized_strip_regular_ends {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ B →
      z ∈ regular (scale n) n ∧ z ∈ outer (scale n) n :=
  strip_regular_ends (scale_pos hn) hn B

theorem original_strip_regular_ends {n : ℕ} (hn : 0 < n) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ B →
      z ∈ regular (1/2) n ∧ z ∈ outer (1/2) n :=
  strip_regular_ends (by norm_num) hn B

end M15.Normalized.ComplexGeometry
