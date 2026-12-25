import M15_V574_BrokenStick

/-! The piecewise-linear envelope and its rotated volume. This module proves
the scalar formulas for arbitrary admissible B,d, and specializes the
uniform error to the Eulerian factorial contact locations. -/
set_option linter.unnecessarySeqFocus false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace M15.LensEnvelope
open M15.BrokenStick

def tent (u : ℝ) : ℝ := 1-|u|
def slope (B d : ℝ) : ℝ := B/(1-d)
def envelope (B d u : ℝ) : ℝ := min B (slope B d*tent u)
def chart (r : ℝ) : ℝ := 2*r^2/(1+r^2)
def cutoff (d : ℝ) : ℝ := Real.sqrt (d/(2-d))
def volumeIntegrand (B d r : ℝ) : ℝ := 2*r*envelope B d (chart r)
def volume (B d : ℝ) : ℝ := Real.pi * (∫ r in (0:ℝ)..1, volumeIntegrand B d r)

theorem tent_nonneg {u : ℝ} (hu : |u| ≤ 1) : 0 ≤ tent u := sub_nonneg.mpr hu
theorem tent_le_one (u : ℝ) : tent u ≤ 1 := by unfold tent; linarith [abs_nonneg u]
theorem tent_even (u : ℝ) : tent (-u) = tent u := by simp [tent,abs_neg]
theorem tent_cont : Continuous tent := continuous_const.sub continuous_abs
theorem slope_nonneg {B d : ℝ} (hB : 0 ≤ B) (hd : d < 1) : 0 ≤ slope B d :=
  div_nonneg hB (by linarith)
theorem slope_le_one {B d : ℝ} (h : B+d ≤ 1) (hd : d < 1) : slope B d ≤ 1 :=
  (div_le_one (by linarith)).mpr (by linarith)
theorem envelope_even (B d u : ℝ) : envelope B d (-u) = envelope B d u := by simp [envelope,tent_even]
theorem envelope_cont (B d : ℝ) : Continuous (envelope B d) :=
  continuous_const.min (continuous_const.mul tent_cont)
theorem envelope_nonneg {B d u : ℝ} (hB : 0 ≤ B) (hd : d < 1) (hu : |u| ≤ 1) :
    0 ≤ envelope B d u :=
  le_min hB (mul_nonneg (slope_nonneg hB hd) (tent_nonneg hu))
theorem envelope_le_tent {B d u : ℝ} (hB : B+d ≤ 1) (hd : d < 1) (hu : |u| ≤ 1) :
    envelope B d u ≤ tent u := by
  exact (min_le_right _ _).trans (by
    simpa using (mul_le_mul_of_nonneg_right (slope_le_one hB hd) (tent_nonneg hu)))
theorem envelope_inner {B d u : ℝ} (hB : 0 ≤ B) (hd : d < 1) (hu : |u| ≤ d) :
    envelope B d u = B := by
  unfold envelope slope tent
  apply min_eq_left
  have he : B * (1-d) ≤ B*(1-|u|) := mul_le_mul_of_nonneg_left (by linarith) hB
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by linarith)).mpr he
theorem envelope_outer {B d u : ℝ} (hB : 0 ≤ B) (hd : d < 1) (hu : d ≤ |u|) :
    envelope B d u = slope B d*tent u := by
  unfold envelope slope tent
  apply min_eq_right
  have he : B * (1-|u|) ≤ B*(1-d) := mul_le_mul_of_nonneg_left (by linarith) hB
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by linarith)).mpr he
theorem envelope_at_zero {B d : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hd : d < 1) :
    envelope B d 0 = B := envelope_inner hB hd (by simpa)
theorem envelope_gap_bound {B d u : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hBd : B+d ≤ 1)
    (hd : d < 1) (hu : |u| ≤ 1) : tent u-envelope B d u ≤ 1-B := by
  by_cases h : |u| ≤ d
  · rw [envelope_inner hB hd h]
    linarith [tent_le_one u]
  · have hs : B ≤ slope B d := by
      unfold slope
      apply (le_div_iff₀ (by linarith)).mpr
      nlinarith
    have ht := mul_le_mul_of_nonneg_right hs (tent_nonneg hu)
    have hb := mul_le_mul_of_nonneg_left (tent_le_one u) (sub_nonneg.mpr (show B ≤ 1 by linarith))
    rw [envelope_outer hB hd (le_of_not_ge h)]
    nlinarith [ht,hb]
theorem envelope_exact_max_error {B d : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hBd : B+d ≤ 1)
    (hd : d < 1) :
    IsGreatest ((fun u : ℝ => |tent u-envelope B d u|) '' Icc (-1:ℝ) 1) (1-B) := by
  constructor
  · refine ⟨0,by norm_num,?_⟩
    change |tent 0-envelope B d 0| = 1-B
    rw [envelope_at_zero hB hd0 hd,tent,abs_zero,sub_zero,abs_of_nonneg (by linarith)]
  · rintro z ⟨u,hu,rfl⟩
    have hau := abs_le.mpr hu
    change |tent u-envelope B d u| ≤ 1-B
    rw [abs_of_nonneg (sub_nonneg.mpr (envelope_le_tent hBd hd hau))]
    exact envelope_gap_bound hB hd0 hBd hd hau

theorem chart_nonneg (r : ℝ) : 0 ≤ chart r := by unfold chart; positivity
theorem chart_le_one {r : ℝ} (hr : |r| ≤ 1) : chart r ≤ 1 := by
  unfold chart
  apply (div_le_one (by positivity)).mpr
  have h := abs_le.mp hr
  nlinarith
theorem chart_tent (r : ℝ) : tent (chart r) = thickness r := by
  rw [tent,abs_of_nonneg (chart_nonneg _)]
  unfold chart thickness
  field_simp
  <;> ring
theorem chart_cont : Continuous chart :=
  (continuous_const.mul (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2))
    (fun _ => by positivity)
theorem cutoff_nonneg (d : ℝ) : 0 ≤ cutoff d := Real.sqrt_nonneg _
theorem cutoff_sq {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) : cutoff d^2 = d/(2-d) :=
  Real.sq_sqrt (div_nonneg hd0 (by linarith))
theorem cutoff_le_one {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) : cutoff d ≤ 1 := by
  have h : d/(2-d) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  nlinarith [cutoff_sq hd0 hd,cutoff_nonneg d]
theorem chart_le_contact_iff {d r : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) (hr : 0 ≤ r) :
    chart r ≤ d ↔ r ≤ cutoff d := by
  rw [chart,div_le_iff₀ (by positivity)]
  have ht : 0 < 2-d := by linarith
  have hsq := cutoff_sq hd0 hd
  have he : cutoff d^2 * (2-d) = d := (eq_div_iff ht.ne').mp hsq
  constructor
  · intro h
    have hh : r^2*(2-d) ≤ cutoff d^2*(2-d) := by rw [he]; nlinarith
    have h' := le_of_mul_le_mul_right hh ht
    nlinarith [cutoff_nonneg d]
  · intro h
    have hh := mul_le_mul_of_nonneg_right (show r^2 ≤ cutoff d^2 by nlinarith [cutoff_nonneg d]) ht.le
    rw [he] at hh
    nlinarith
theorem chart_ge_contact_iff {d r : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) (hr : 0 ≤ r) :
    d ≤ chart r ↔ cutoff d ≤ r := by
  rw [chart,le_div_iff₀ (by positivity)]
  have ht : 0 < 2-d := by linarith
  have hsq := cutoff_sq hd0 hd
  have he : cutoff d^2*(2-d) = d := (eq_div_iff ht.ne').mp hsq
  constructor
  · intro h
    have hh : cutoff d^2*(2-d) ≤ r^2*(2-d) := by rw [he]; nlinarith
    have h' := le_of_mul_le_mul_right hh ht
    nlinarith [cutoff_nonneg d]
  · intro h
    have hh := mul_le_mul_of_nonneg_right (show cutoff d^2 ≤ r^2 by nlinarith [cutoff_nonneg d]) ht.le
    rw [he] at hh
    nlinarith
theorem chart_cutoff {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) : chart (cutoff d) = d :=
  le_antisymm ((chart_le_contact_iff hd0 hd (cutoff_nonneg d)).mpr le_rfl)
    ((chart_ge_contact_iff hd0 hd (cutoff_nonneg d)).mpr le_rfl)
theorem integrand_cont (B d : ℝ) : Continuous (volumeIntegrand B d) :=
  (continuous_const.mul continuous_id).mul ((envelope_cont B d).comp chart_cont)
theorem volume_inner {B d r : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hd : d < 1)
    (hr : 0 ≤ r) (hr' : r ≤ cutoff d) : volumeIntegrand B d r = 2*r*B := by
  unfold volumeIntegrand
  rw [envelope_inner hB hd (by rw [abs_of_nonneg (chart_nonneg _)]; exact (chart_le_contact_iff hd0 hd hr).mpr hr')]
theorem volume_outer {B d r : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hd : d < 1)
    (hr : cutoff d ≤ r) : volumeIntegrand B d r = slope B d * radialIntegrand r := by
  unfold volumeIntegrand radialIntegrand
  rw [envelope_outer hB hd (by rw [abs_of_nonneg (chart_nonneg _)]; exact (chart_ge_contact_iff hd0 hd ((cutoff_nonneg d).trans hr)).mpr hr),
    chart_tent]
  ring
theorem inner_integral {B d : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hd : d < 1) :
    (∫ r in (0:ℝ)..cutoff d, volumeIntegrand B d r) = B*cutoff d^2 := by
  rw [intervalIntegral.integral_congr (g:=fun r => 2*r*B) (fun r hr => by
    rw [uIcc_of_le (cutoff_nonneg d)] at hr
    exact volume_inner hB hd0 hd hr.1 hr.2)]
  have hder : ∀ r : ℝ, HasDerivAt (fun x : ℝ => B*x^2) (2*r*B) r := by
    intro r
    convert ((hasDerivAt_id r).pow 2).const_mul B using 1 <;> simp [id_eq] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r)
    (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _)]
  ring
theorem outer_integral {B d : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hd : d < 1) :
    (∫ r in cutoff d..1, volumeIntegrand B d r) =
      slope B d*(radialPrimitive 1-radialPrimitive (cutoff d)) := by
  rw [intervalIntegral.integral_congr (g:=fun r => slope B d*radialIntegrand r) (fun r hr => by
    rw [uIcc_of_le (cutoff_le_one hd0 hd)] at hr
    exact volume_outer hB hd0 hd hr.1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => radial_primitive_deriv r)
      (radialIntegrand_cont.intervalIntegrable _ _)]
theorem volume_formula {B d : ℝ} (hB : 0 ≤ B) (hd0 : 0 ≤ d) (hd : d < 1) :
    volume B d = 2*Real.pi*B*(Real.log (2-d)/(1-d)-1/2) := by
  unfold volume
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((integrand_cont B d).intervalIntegrable 0 (cutoff d))
    ((integrand_cont B d).intervalIntegrable (cutoff d) 1),inner_integral hB hd0 hd,outer_integral hB hd0 hd]
  unfold radialPrimitive slope
  rw [cutoff_sq hd0 hd]
  norm_num
  have h1 : 1+d/(2-d) = 2/(2-d) := by field_simp [show (2-d) ≠ 0 by linarith]
  rw [h1,Real.log_div (by norm_num) (by linarith)]
  field_simp [show (1-d) ≠ 0 by linarith,show (2-d) ≠ 0 by linarith]
  <;> ring
theorem contact_zero_volume {B : ℝ} (hB : 0 ≤ B) :
    volume B 0 = B*lensVolume := by
  rw [volume_formula hB (by norm_num) (by norm_num),lens_volume]
  ring

def Bn (N : ℕ) : ℝ := 1-2/((N:ℝ)+1)
def dn (N : ℕ) : ℝ := 3/(2*(N.factorial:ℝ))

theorem dn_positive (N : ℕ) : 0 < dn N := by unfold dn; positivity
theorem Bn_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ Bn N := by
  unfold Bn
  have h : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity)).mpr (by linarith)
theorem factorial_ge_succ {N : ℕ} (hN : 3 ≤ N) : N+1 ≤ N.factorial :=
  Nat.succ_le_of_lt (Nat.lt_factorial_self hN)
theorem dn_le_missing {N : ℕ} (hN : 3 ≤ N) : dn N ≤ 1-Bn N := by
  have h : (N:ℝ)+1 ≤ (N.factorial:ℝ) := by exact_mod_cast factorial_ge_succ hN
  unfold dn Bn
  have h1 : 0 < (2*(N.factorial:ℝ)) := by positivity
  have h2 : 0 < (N:ℝ)+1 := by positivity
  rw [show (1:ℝ)-(1-2/((N:ℝ)+1)) = 2/((N:ℝ)+1) by ring,div_le_div_iff₀ h1 h2]
  linarith
theorem dn_lt_one {N : ℕ} (hN : 3 ≤ N) : dn N < 1 := by
  have h : (N:ℝ) ≥ 3 := by exact_mod_cast hN
  have he := dn_le_missing hN
  apply lt_of_le_of_lt he
  unfold Bn
  rw [show (1:ℝ)-(1-2/((N:ℝ)+1)) = 2/((N:ℝ)+1) by ring]
  exact (div_lt_one (by positivity)).mpr (by linarith)
theorem eulerian_volume {N : ℕ} (hN : 3 ≤ N) :
    volume (Bn N) (dn N) =
      2*Real.pi*Bn N*(Real.log (2-dn N)/(1-dn N)-1/2) :=
  volume_formula (Bn_nonneg (by omega)) (dn_positive N).le (dn_lt_one hN)
theorem eulerian_exact_max_gap {N : ℕ} (hN : 3 ≤ N) :
    IsGreatest ((fun u : ℝ => |tent u-envelope (Bn N) (dn N) u|) '' Icc (-1:ℝ) 1)
      (2/((N:ℝ)+1)) := by
  have h := envelope_exact_max_error (Bn_nonneg (by omega : 1 ≤ N)) (dn_positive N).le
    (by linarith [dn_le_missing hN]) (dn_lt_one hN)
  convert h using 1
  unfold Bn
  ring

theorem eulerian_half_profile_error {N : ℕ} (hN : 3 ≤ N) :
    IsGreatest ((fun r : ℝ => |envelope (Bn N) (dn N) (chart r)/2 - thickness r/2|) '' Icc (-1:ℝ) 1)
      (1/((N:ℝ)+1)) := by
  have hb := Bn_nonneg (by omega : 1 ≤ N)
  have hd := (dn_positive N).le
  have hbd : Bn N+dn N ≤ 1 := by linarith [dn_le_missing hN]
  have hlt := dn_lt_one hN
  constructor
  · refine ⟨0,by norm_num,?_⟩
    change |envelope (Bn N) (dn N) (chart 0)/2-thickness 0/2| = _
    simp only [show chart 0=0 by norm_num [chart],show thickness 0=1 by norm_num [thickness],
      envelope_at_zero hb hd hlt]
    rw [abs_of_nonpos (by linarith)]
    unfold Bn
    ring
  · rintro z ⟨r,hr,rfl⟩
    have hc : |chart r| ≤ 1 := by rw [abs_of_nonneg (chart_nonneg r)]; exact chart_le_one (abs_le.mpr hr)
    change |envelope (Bn N) (dn N) (chart r)/2-thickness r/2| ≤ _
    rw [← chart_tent r,abs_of_nonpos (by linarith [envelope_le_tent hbd hlt hc])]
    have h := envelope_gap_bound hb hd hbd hlt hc
    have hh : 1-Bn N=2/((N:ℝ)+1) := by unfold Bn; ring
    rw [hh] at h
    have hhalf := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ = (tent (chart r)-envelope (Bn N) (dn N) (chart r))/2 := by ring
      _ ≤ (2/((N:ℝ)+1))/2 := hhalf
      _ = _ := by ring

end M15.LensEnvelope
