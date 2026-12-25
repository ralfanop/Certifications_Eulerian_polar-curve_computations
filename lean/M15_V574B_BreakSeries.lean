import M15_V574_BrokenStick
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Central

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators Interval
namespace M15.BrokenStick
set_option linter.unnecessarySeqFocus false

def fragmentLeft (u x : ℝ) := (Icc 0 u).indicator (fun _ => (1:ℝ)) x
def fragmentRight (u x : ℝ) := (Icc u 1).indicator (fun _ => (1:ℝ)) x

theorem fragmentLeft_left {u : ℝ} (hu : 0 < u) :
    Tendsto (fragmentLeft u) (𝓝[<] u) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu),self_mem_nhdsWithin] with x hx hx'
  simp [fragmentLeft,indicator_of_mem (show x ∈ Icc 0 u from ⟨hx.le,(show x < u from hx').le⟩)]
theorem fragmentLeft_right {u : ℝ} :
    Tendsto (fragmentLeft u) (𝓝[>] u) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (indicator_of_not_mem (show x ∉ Icc 0 u from fun h => not_lt_of_ge h.2 hx) _).symm
theorem fragmentRight_left {u : ℝ} :
    Tendsto (fragmentRight u) (𝓝[<] u) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (indicator_of_not_mem (show x ∉ Icc u 1 from fun h => not_lt_of_ge h.1 hx) _).symm
theorem fragmentRight_right {u : ℝ} (hu : u < 1) :
    Tendsto (fragmentRight u) (𝓝[>] u) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu),self_mem_nhdsWithin] with x hx hx'
  simp [fragmentRight,indicator_of_mem (show x ∈ Icc u 1 from ⟨hx'.le,hx.le⟩)]

-- Pair the conditionally convergent alternating harmonic series before
-- invoking an unordered real HasSum.
def harmonicPair (n : ℕ) : ℝ := 1/(2*(n:ℝ)+1)-1/(2*(n:ℝ)+2)
def pairIntegrand (n : ℕ) (x : ℝ) : ℝ := x^(2*n)*(1-x)

theorem pair_integral (n : ℕ) :
    (∫ x in (0:ℝ)..1, pairIntegrand n x) = harmonicPair n := by
  have he : pairIntegrand n = fun x => x^(2*n)-x^(2*n+1) := by
    funext x; simp [pairIntegrand,pow_succ]; ring
  rw [he]
  change (∫ x in (0:ℝ)..1, id x^(2*n)-id x^(2*n+1)) = _
  rw [intervalIntegral.integral_sub ((continuous_id.pow _).intervalIntegrable _ _) ((continuous_id.pow _).intervalIntegrable _ _)]
  simp only [id_eq]
  rw [integral_pow,integral_pow]
  simp [harmonicPair]
  ring

theorem pair_pointwise {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n => pairIntegrand n x) (1/(1+x)) := by
  have h := (hasSum_geometric_of_lt_one (sq_nonneg x) (show x^2 < 1 by nlinarith [hx.1,hx.2])).mul_right (1-x)
  convert h using 1
  · funext n; simp [pairIntegrand,pow_mul]
  · have h1 : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
    field_simp [h1,show 1+x ≠ 0 by linarith [hx.1] ]
    <;> ring
theorem pair_nonneg {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    0 ≤ pairIntegrand n x := mul_nonneg (pow_nonneg hx.1.le _) (sub_nonneg.mpr hx.2.le)

theorem alternating_harmonic_pairs : HasSum harmonicPair (Real.log 2) := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have hp : ∀ᵐ x ∂μ, HasSum (fun n => pairIntegrand n x) (1/(1+x)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => pair_pointwise hx
  have hi : Integrable (fun x : ℝ => 1/(1+x)) μ := by
    have hc : ContinuousOn (fun x : ℝ => 1/(1+x)) (Icc 0 1) :=
      continuousOn_const.div (continuous_const.add continuous_id).continuousOn (fun x hx => by linarith [hx.1])
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence pairIntegrand
    (fun n => ((continuous_id.pow (2*n)).mul (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      le_of_eq (Real.norm_of_nonneg (pair_nonneg hx n)))
    (hp.mono fun _ hx => hx.summable)
    (hi.congr (hp.mono fun _ hx => hx.tsum_eq.symm)) hp
  have he (n : ℕ) : (∫ x, pairIntegrand n x ∂μ) = harmonicPair n := by
    rw [← pair_integral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  change HasSum (fun n => ∫ x, pairIntegrand n x ∂μ) _ at h
  simp_rw [he] at h
  have hlog : (∫ x, (1:ℝ)/(1+x) ∂μ) = Real.log 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    have hd (x : ℝ) (hx : x ∈ Icc 0 1) :
        HasDerivAt (fun y : ℝ => Real.log (1+y)) (1/(1+x)) x := by
      convert ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log (by simp only [id_eq]; linarith [hx.1]) using 1 <;> simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (by simpa [uIcc_of_le zero_le_one] using hx))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi)]
    norm_num
  rwa [hlog] at h

theorem madelung_symmetric_pairs : HasSum (fun n => -2*harmonicPair n) (-Real.log 4) := by
  convert alternating_harmonic_pairs.mul_left (-2) using 1
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

local notation "halfPi" => (Real.pi/2)
def logSin (x : ℝ) := Real.log (Real.sin x)
def logCos (x : ℝ) := Real.log (Real.cos x)

theorem logSin_integrable_half : IntervalIntegrable logSin volume 0 halfPi := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
  have hi : IntegrableOn (fun x : ℝ => Real.log (2/Real.pi)+Real.log x) (Ioo 0 halfPi) :=
    (integrableOn_const.2 (Or.inr measure_Ioo_lt_top)).add
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).1 (intervalIntegral.intervalIntegrable_log' (a := 0) (b := halfPi)))
  apply hi.neg.mono' ((Real.measurable_log.comp Real.continuous_sin.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have hh := Real.log_le_log (mul_pos (by positivity : 0 < 2/Real.pi) hx.1) (Real.mul_le_sin hx.1.le hx.2.le)
  rw [Real.log_mul (by positivity) hx.1.ne'] at hh
  have hn := Real.log_nonpos hs.le (Real.sin_le_one x)
  change ‖Real.log (Real.sin x)‖ ≤ -(Real.log (2/Real.pi)+Real.log x)
  rw [Real.norm_eq_abs,abs_of_nonpos hn]
  exact neg_le_neg hh

theorem logCos_integrable_half : IntervalIntegrable logCos volume 0 halfPi := by
  have he : logCos = fun x => logSin (halfPi-x) := by
    funext x; simp [logSin,logCos,Real.sin_pi_div_two_sub]
  rw [he]
  have h := logSin_integrable_half.comp_sub_left halfPi
  simpa using h.symm

theorem logCos_integral_eq_sin :
    (∫ x in (0:ℝ)..halfPi, logCos x) = ∫ x in (0:ℝ)..halfPi, logSin x := by
  have he : logCos = fun x => logSin (halfPi-x) := by
    funext x; simp [logSin,logCos,Real.sin_pi_div_two_sub]
  rw [he,intervalIntegral.integral_comp_sub_left]
  simp

theorem logSin_reflection (x : ℝ) : logSin (Real.pi-x) = logSin x := by
  simp [logSin,Real.sin_pi_sub]

theorem double_angle_log {x : ℝ} (hx : x ∈ Ioo (0:ℝ) halfPi) :
    logSin (2*x) = Real.log 2+logSin x+logCos x := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  unfold logSin logCos
  rw [Real.sin_two_mul,Real.log_mul (mul_ne_zero (by norm_num) hs.ne') hc.ne',
    Real.log_mul (by norm_num) hs.ne']

theorem logSin_integral_half : (∫ x in (0:ℝ)..halfPi, logSin x) = -halfPi*Real.log 2 := by
  have hright : IntervalIntegrable logSin volume halfPi Real.pi := by
    have he : (fun x => logSin (Real.pi-x)) = logSin := funext logSin_reflection
    have h := logSin_integrable_half.comp_sub_left Real.pi
    rw [he,sub_zero,show Real.pi-halfPi=halfPi by ring] at h
    exact h.symm
  have hreflect : (∫ x in halfPi..Real.pi, logSin x) = ∫ x in (0:ℝ)..halfPi, logSin x := by
    conv_lhs => rw [show logSin = (fun x => logSin (Real.pi-x)) from (funext logSin_reflection).symm]
    rw [intervalIntegral.integral_comp_sub_left,sub_self,show Real.pi-halfPi=halfPi by ring]
  have hscale := intervalIntegral.integral_comp_mul_left (a := 0) (b := halfPi) logSin (c := 2) (by norm_num)
  rw [show (2:ℝ)*0=0 by ring,show (2:ℝ)*halfPi=Real.pi by ring,
    ← intervalIntegral.integral_add_adjacent_intervals logSin_integrable_half hright,hreflect] at hscale
  have he : (∫ x in (0:ℝ)..halfPi, logSin (2*x)) =
      ∫ x in (0:ℝ)..halfPi, Real.log 2+logSin x+logCos x := by
    rw [intervalIntegral.integral_of_le (by positivity),intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => double_angle_log hx)
  rw [he,intervalIntegral.integral_add (intervalIntegrable_const.add logSin_integrable_half) logCos_integrable_half,
    intervalIntegral.integral_add intervalIntegrable_const logSin_integrable_half,logCos_integral_eq_sin,
    intervalIntegral.integral_const,sub_zero] at hscale
  simp only [smul_eq_mul] at hscale
  linarith
theorem logCos_integral_half : (∫ x in (0:ℝ)..halfPi, logCos x) = -halfPi*Real.log 2 := by
  rw [logCos_integral_eq_sin,logSin_integral_half]

end M15.BrokenStick
