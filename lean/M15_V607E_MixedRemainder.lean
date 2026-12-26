import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A radial power gap dominates every prescribed finite hierarchy of
inverse logarithmic scales, including iterated logarithms. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Filter Topology
namespace M15.VolterraRemainder

/-- Clipping to 1 avoids irrelevant small-argument singularities. For
each fixed depth the clipping is eventually inactive at infinity. -/
def nextLog (ell : ℝ) : ℝ := max 1 (Real.log ell)

def logarithmicWeight : List ℕ → ℝ → ℝ
  | [], _ => 1
  | p :: ps, ell => (max 1 ell)^p * logarithmicWeight ps (nextLog ell)

theorem nextLog_ge_one (ell : ℝ) : 1 ≤ nextLog ell := le_max_left _ _

theorem nextLog_le {ell : ℝ} (h : 1 ≤ ell) : nextLog ell ≤ ell := by
  apply max_le h
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < ell)
  linarith

theorem nextLog_tendsto : Tendsto nextLog atTop atTop := by
  apply tendsto_atTop_mono (fun x => le_max_right _ _) Real.tendsto_log_atTop

theorem logarithmicWeight_nonneg (ps : List ℕ) (ell : ℝ) :
    0 ≤ logarithmicWeight ps ell := by
  induction ps generalizing ell with
  | nil => simp [logarithmicWeight]
  | cons p ps ih =>
    rw [logarithmicWeight]
    exact mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (ih _)

theorem logarithmicWeight_le (ps : List ℕ) {ell : ℝ} (h : 1 ≤ ell) :
    logarithmicWeight ps ell ≤ ell^ps.sum := by
  induction ps generalizing ell with
  | nil => simp [logarithmicWeight]
  | cons p ps ih =>
    rw [logarithmicWeight,List.sum_cons,max_eq_right h,pow_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    exact (ih (nextLog_ge_one ell)).trans
      (pow_le_pow_left₀ (by linarith [nextLog_ge_one ell]) (nextLog_le h) _)

/-- The mixed scale r^(-m) times arbitrary inverse-log normalizers is
negligible against a strictly higher radial order. ell=log(1/r). -/
theorem radial_gap_dominates_logs (ps : List ℕ) {delta : ℝ} (hd : 0 < delta) :
    Tendsto (fun ell : ℝ => logarithmicWeight ps ell * Real.exp (-delta*ell))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun ell : ℝ => ell^ps.sum * Real.exp (-delta*ell)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ps.sum : ℝ) delta hd
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall fun ell =>
      mul_nonneg (logarithmicWeight_nonneg _ _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ell he
    exact mul_le_mul_of_nonneg_right (logarithmicWeight_le ps he) (Real.exp_pos _).le

/-- The bound may hold only eventually; no regularity of e is needed. -/
theorem mixed_error_of_radial_bound (ps : List ℕ) (e : ℝ → ℝ)
    {C m p : ℝ} (_hC : 0 ≤ C) (hmp : m < p)
    (he : ∀ᶠ ell in atTop, |e ell| ≤ C*Real.exp (-p*ell)) :
    Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*e ell)
      atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=C)).mul (radial_gap_dominates_logs ps (sub_pos.mpr hmp))
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [he] with ell h
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (logarithmicWeight_nonneg _ _)]
  calc
     _ ≤ (Real.exp (m*ell)*logarithmicWeight ps ell)*(C*Real.exp (-p*ell)) :=
       mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos _).le (logarithmicWeight_nonneg _ _))
     _ = C*(logarithmicWeight ps ell*Real.exp (-(p-m)*ell)) := by
       rw [show Real.exp (-(p-m)*ell)=Real.exp (m*ell)*Real.exp (-p*ell) by
         rw [← Real.exp_add]; congr 1 <;> ring]
       ring

/-- Explicit error envelopes for every radial exponent and every finite
iterated-log depth. N is chosen by 2(N+1)>m. -/
theorem mixed_picard_envelope (ps : List ℕ) (e : ℝ → ℝ)
    {C m : ℝ} (hC : 0 ≤ C) (N : ℕ) (hN : m < 2*((N:ℝ)+1))
    (he : ∀ᶠ ell in atTop, |e ell| ≤ 2*(C*Real.exp (-2*ell))^(N+1)) :
    Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*e ell)
      atTop (𝓝 0) := by
  apply mixed_error_of_radial_bound ps e (C:=2*C^(N+1)) (by positivity) hN
  filter_upwards [he] with ell h
  calc
    _ ≤ 2*(C*Real.exp (-2*ell))^(N+1) := h
    _ = (2*C^(N+1))*Real.exp (-(2*((N:ℝ)+1))*ell) := by
      rw [mul_pow,← Real.exp_nat_mul]
      rw [show ((↑(N + 1) : ℝ) * (-2 * ell)) = -(2*((N:ℝ)+1))*ell by push_cast; ring]
      ring

/-- The unclipped product uses the genuine iterated logarithms. -/
def rawLogarithmicWeight : List ℕ → ℝ → ℝ
  | [], _ => 1
  | p :: ps, ell => ell^p * rawLogarithmicWeight ps (Real.log ell)

theorem logarithmicWeight_eventually_raw (ps : List ℕ) :
    logarithmicWeight ps =ᶠ[atTop] rawLogarithmicWeight ps := by
  induction ps with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons p ps ih =>
    filter_upwards [eventually_ge_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
      nextLog_tendsto.eventually ih] with ell he hl hih
    rw [logarithmicWeight,rawLogarithmicWeight,max_eq_right he,hih]
    rw [nextLog,max_eq_right hl]

/-- Real powers permit generalized (including fractional or negative)
logarithmic weights. Every such finite weight is dominated by a natural
power weight; this is not a restriction on the radial exponent. -/
def realLogarithmicWeight : List ℝ → ℝ → ℝ
  | [], _ => 1
  | p :: ps, ell => (max 1 ell)^p * realLogarithmicWeight ps (nextLog ell)

theorem realLogarithmicWeight_nonneg (ps : List ℝ) (ell : ℝ) :
    0 ≤ realLogarithmicWeight ps ell := by
  induction ps generalizing ell with
  | nil => simp [realLogarithmicWeight]
  | cons p ps ih =>
    rw [realLogarithmicWeight]
    exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (ih _)

theorem realLogarithmicWeight_le_nat (ps : List ℝ) (ell : ℝ) :
    realLogarithmicWeight ps ell ≤ logarithmicWeight (ps.map Nat.ceil) ell := by
  induction ps generalizing ell with
  | nil => simp [realLogarithmicWeight,logarithmicWeight]
  | cons p ps ih =>
    rw [realLogarithmicWeight,List.map_cons,logarithmicWeight]
    have h := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 ell) (Nat.le_ceil p)
    rw [Real.rpow_natCast] at h
    exact mul_le_mul h (ih _) (realLogarithmicWeight_nonneg _ _)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

theorem radial_gap_dominates_real_logs (ps : List ℝ) {delta : ℝ} (hd : 0 < delta) :
    Tendsto (fun ell : ℝ => realLogarithmicWeight ps ell*Real.exp (-delta*ell))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (radial_gap_dominates_logs (ps.map Nat.ceil) hd)
  · exact Eventually.of_forall fun ell =>
      mul_nonneg (realLogarithmicWeight_nonneg _ _) (Real.exp_pos _).le
  · exact Eventually.of_forall fun ell =>
      mul_le_mul_of_nonneg_right (realLogarithmicWeight_le_nat ps ell) (Real.exp_pos _).le

/-- No radial gap is necessary when the two genuine residuals have
already been controlled at a common mixed scale. The normalizer may
contain any combination of radial, inverse-log or iterated-log powers. -/
theorem residual_transfer_at_scale {ι : Type*} {F : Filter ι}
    (scale epsilon eta err : ι → ℝ) {D : ℝ}
    (hs : ∀ᶠ r in F, 0 ≤ scale r)
    (he : Tendsto (fun r => scale r*epsilon r) F (𝓝 0))
    (hη : Tendsto (fun r => scale r*eta r) F (𝓝 0))
    (hb : ∀ᶠ r in F, |err r| ≤ 2*(epsilon r+D*eta r)) :
    Tendsto (fun r => scale r*err r) F (𝓝 0) := by
  have ht := (he.add (hη.const_mul D)).const_mul 2
  simp only [mul_zero, add_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [hs,hb] with r hsr hbr
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hsr]
  calc
    _ ≤ scale r*(2*(epsilon r+D*eta r)) := mul_le_mul_of_nonneg_left hbr hsr
    _ = 2*(scale r*epsilon r+D*(scale r*eta r)) := by ring

end M15.VolterraRemainder
