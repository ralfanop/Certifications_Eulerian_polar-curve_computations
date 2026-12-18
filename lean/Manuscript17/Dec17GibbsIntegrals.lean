import Mathlib
noncomputable section
namespace Manuscript17.Dec17GibbsIntegrals
open MeasureTheory intervalIntegral Real
/-! M17 prop:m17-res-gibbs. Exact integral transfers from the cited
M15 energy-law identities; no new proof of the Wasserstein theorem. -/
def W (L u : ℝ) := 1-2*L/u
def V (d : ℝ) := d
def h (L u : ℝ) := 4*u/L
def fp (d : ℝ) := 4/d
def I (f : ℝ → ℝ) := ∫ x in (0:ℝ)..(Real.pi/2), f x
def low (L u : ℝ → ℝ) := 4/Real.pi*I (fun x => h (L x) (u x))
def high (d : ℝ → ℝ) := 4/Real.pi*I (fun x => fp (d x))
theorem W_gap (L u : ℝ) : 1-W L u=2*L/u := by unfold W; ring
theorem W_gap_pos (L u : ℝ) (hl : 0 < L) (hu : 0 < u) : 0 < 1-W L u := by rw [W_gap]; positivity
theorem W_nonneg (L u : ℝ) (hu : 0 < u) (hl : 2*L ≤ u) : 0 ≤ W L u := by
  unfold W
  have hh := (div_le_iff₀ hu).2 (by simpa using hl : 2*L ≤ 1*u)
  linarith
theorem W_lt_one (L u : ℝ) (hl : 0 < L) (hu : 0 < u) : W L u < 1 := by linarith [W_gap_pos L u hl hu]
theorem h_identity (L u : ℝ) (hl : L ≠ 0) (hu : u ≠ 0) : h L u=8/(1-W L u) := by
  rw [W_gap]; unfold h; field_simp [hl,hu] <;> ring
theorem fp_identity (d : ℝ) : fp d=4/V d := rfl
theorem h_pos (L u : ℝ) (hl : 0 < L) (hu : 0 < u) : 0 < h L u := by unfold h; positivity
theorem fp_pos (d : ℝ) (hd : 0 < d) : 0 < fp d := by unfold fp; positivity
theorem h_lower_from_transport (L u : ℝ) (hl : 0 < L) (hu : 0 < u) (hw : 1/3 ≤ W L u) :
    12 ≤ h L u := by
  rw [h_identity L u hl.ne' hu.ne']
  apply (le_div_iff₀ (W_gap_pos L u hl hu)).2
  linarith
theorem fp_lower_from_variance (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/3) : 12 ≤ fp d := by
  unfold fp
  exact (le_div_iff₀ hd).2 (by linarith)
theorem h_monotone_W (L u M v : ℝ) (hl : 0 < L) (hu : 0 < u) (hm : 0 < M) (hv : 0 < v)
    (hw : W L u ≤ W M v) : h L u ≤ h M v := by
  rw [h_identity L u hl.ne' hu.ne',h_identity M v hm.ne' hv.ne']
  exact div_le_div_of_nonneg_left (by norm_num) (W_gap_pos M v hm hv) (by linarith)
theorem fp_antitone (d e : ℝ) (hd : 0 < d) (h : d ≤ e) : fp e ≤ fp d :=
  div_le_div_of_nonneg_left (by norm_num) hd h
theorem I_const (c : ℝ) : I (fun _ => c)=Real.pi/2*c := by simp [I,intervalIntegral.integral_const,smul_eq_mul]
theorem I_scale (c : ℝ) (f : ℝ → ℝ) : I (fun x => c*f x)=c*I f := by
  unfold I; rw [intervalIntegral.integral_const_mul]
theorem low_integral (L u : ℝ → ℝ) (hl : ∀ x, L x ≠ 0) (hu : ∀ x, u x ≠ 0) :
    low L u=32/Real.pi*I (fun x => 1/(1-W (L x) (u x))) := by
  unfold low
  simp_rw [fun x => h_identity (L x) (u x) (hl x) (hu x)]
  have he : (fun x => 8/(1-W (L x) (u x)))=(fun x => 8*(1/(1-W (L x) (u x)))) := by funext x; ring
  rw [he,I_scale]; ring
theorem high_integral (d : ℝ → ℝ) : high d=16/Real.pi*I (fun x => 1/V (d x)) := by
  unfold high fp V
  have he : (fun x => 4/d x)=(fun x => 4*(1/d x)) := by funext x; ring
  rw [he,I_scale]; ring
theorem modular_integral_criterion (L u d : ℝ → ℝ) (hl : ∀ x, L x ≠ 0) (hu : ∀ x, u x ≠ 0)
    (hp : 0 < low L u) :
    high d/low L u=2 ↔ I (fun x => 1/V (d x))=4*I (fun x => 1/(1-W (L x) (u x))) := by
  rw [div_eq_iff hp.ne',high_integral,low_integral L u hl hu]
  constructor <;> intro h <;> field_simp [Real.pi_ne_zero] at * <;> linarith
theorem lower_integral_bound (L u : ℝ → ℝ)
    (hi : IntervalIntegrable (fun x => h (L x) (u x)) volume 0 (Real.pi/2))
    (hh : ∀ x ∈ Set.Icc (0:ℝ) (Real.pi/2), 12 ≤ h (L x) (u x)) : 24 ≤ low L u := by
  have hb := intervalIntegral.integral_mono_on (by positivity : 0 ≤ Real.pi/2)
    (continuous_const.intervalIntegrable (μ := volume) _ _) hi hh
  change I (fun _ => 12) ≤ I (fun x => h (L x) (u x)) at hb
  rw [I_const] at hb
  unfold low
  have he := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4/Real.pi)
  have hn : 4/Real.pi*(Real.pi/2*12)=24 := by field_simp [Real.pi_ne_zero]; ring
  linarith
theorem upper_integral_bound (d : ℝ → ℝ)
    (hi : IntervalIntegrable (fun x => fp (d x)) volume 0 (Real.pi/2))
    (hh : ∀ x ∈ Set.Icc (0:ℝ) (Real.pi/2), 12 ≤ fp (d x)) : 24 ≤ high d := by
  have hb := intervalIntegral.integral_mono_on (by positivity : 0 ≤ Real.pi/2)
    (continuous_const.intervalIntegrable (μ := volume) _ _) hi hh
  change I (fun _ => 12) ≤ I (fun x => fp (d x)) at hb
  rw [I_const] at hb
  unfold high
  have he := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4/Real.pi)
  have hn : 4/Real.pi*(Real.pi/2*12)=24 := by field_simp [Real.pi_ne_zero]; ring
  linarith
theorem zero_extension_W : W (1/3) 1=1/3 := by norm_num [W]
theorem zero_extension_h : h (1/3) 1=12 := by norm_num [h]
theorem zero_extension_fp : fp (1/3)=12 := by norm_num [fp]
theorem integrand_difference (L u d : ℝ) (hl : L ≠ 0) (hu : u ≠ 0) (hd : d ≠ 0) :
    fp d-2*h L u=4*(L-2*u*d)/(d*L) := by unfold fp h; field_simp [hl,hd] <;> ring
theorem integrand_positive_test (L u d : ℝ) (hl : 0 < L) (hu : 0 < u) (hd : 0 < d) :
    0 < fp d-2*h L u ↔ 2*u*d < L := by
  rw [integrand_difference L u d hl.ne' hu.ne' hd.ne']
  constructor
  · intro hp
    have he := (lt_div_iff₀ (mul_pos hd hl)).mp hp
    linarith
  · intro hp; exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) (mul_pos hd hl)
theorem constant_modular_regime (L u d : ℝ) (hl : 0 < L) (hu : 0 < u) (hd : 0 < d) :
    fp d=2*h L u ↔ L=2*u*d := by
  have h := integrand_difference L u d hl.ne' hu.ne' hd.ne'
  constructor <;> intro he
  · rw [he,sub_self] at h
    have hh := (eq_div_iff (mul_ne_zero hd.ne' hl.ne')).mp h
    linarith
  · rw [he,sub_self, mul_zero,zero_div] at h
    rw [he]
    linarith
#print axioms W_gap
#print axioms W_gap_pos
#print axioms W_nonneg
#print axioms W_lt_one
#print axioms h_identity
#print axioms fp_identity
#print axioms h_pos
#print axioms fp_pos
#print axioms h_lower_from_transport
#print axioms fp_lower_from_variance
#print axioms h_monotone_W
#print axioms fp_antitone
#print axioms I_const
#print axioms I_scale
#print axioms low_integral
#print axioms high_integral
#print axioms modular_integral_criterion
#print axioms lower_integral_bound
#print axioms upper_integral_bound
#print axioms zero_extension_W
#print axioms zero_extension_h
#print axioms zero_extension_fp
#print axioms integrand_difference
#print axioms integrand_positive_test
#print axioms constant_modular_regime
end Manuscript17.Dec17GibbsIntegrals
