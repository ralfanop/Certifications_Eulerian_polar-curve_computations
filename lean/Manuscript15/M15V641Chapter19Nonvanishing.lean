import M15V641Chapter19AnalyticBatch2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.NormedSpace.Connected

/-! M15 v641, Chapter 19: a strict disk bound obtained by two integrations
by parts. In contrast to half-period pairing, this proof does not require
a separate Fourier sine-series interchange. It proves precisely the same
nonvanishing assertion for complex s with positive real part. -/
open Complex Set Filter MeasureTheory
open scoped Topology
namespace M15V641.Chapter19.Nonvanishing
noncomputable section
open M15V641.Chapter19.Analysis

set_option maxHeartbeats 1000000

theorem pow_ibp (s : ℂ) (hs : 0 < s.re) (f f' : ℝ → ℂ)
    (hf : ContinuousOn f (Icc 0 1))
    (hf' : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' u) u)
    (hi : IntervalIntegrable f' volume 0 1) :
    s * (∫ u in (0:ℝ)..1, (u:ℂ)^(s-1) * f u) =
      f 1 - ∫ u in (0:ℝ)..1, (u:ℂ)^s * f' u := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hc : ContinuousOn (fun u : ℝ => (u:ℂ)^s) (Icc 0 1) :=
    (continuous_ofReal_cpow_const hs).continuousOn
  have hd : ∀ u ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => (u:ℂ)^s) (s * (u:ℂ)^(s-1)) u :=
    fun u hu => hasDerivAt_ofReal_cpow_const hu.1.ne' hs0
  have hp : IntervalIntegrable (fun u : ℝ => (u:ℂ)^(s-1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hpd : IntervalIntegrable (fun u : ℝ => s * (u:ℂ)^(s-1)) volume 0 1 :=
    hp.const_mul s
  have he := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u := fun u : ℝ => (u:ℂ)^s) (v := f)
    (u' := fun u : ℝ => s * (u:ℂ)^(s-1)) (v' := f') (a := 0) (b := 1)
    (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hc)
    (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hf)
    (by simpa using hd) (by simpa using hf') hpd hi
  have h1 : IntervalIntegrable (fun u : ℝ => s * (u:ℂ)^(s-1) * f u) volume 0 1 :=
    hpd.mul_continuousOn (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hf)
  have h2 : IntervalIntegrable (fun u : ℝ => (u:ℂ)^s * f' u) volume 0 1 :=
    hi.continuousOn_mul (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hc)
  rw [intervalIntegral.integral_add h1 h2] at he
  simp only [ofReal_one, ofReal_zero, one_cpow, zero_cpow hs0, one_mul, zero_mul, sub_zero] at he
  simp_rw [mul_assoc] at he
  rw [intervalIntegral.integral_const_mul] at he
  exact eq_sub_of_add_eq he

def fLens (u : ℝ) : ℂ := (1-(u:ℂ))/(1+(u:ℂ))
def g (u : ℝ) : ℂ := 2*(u:ℂ)/(1+(u:ℂ))^2
def q (u : ℝ) : ℝ := 2*(1-u)/(1+u)^3

theorem fLens_deriv (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt fLens (-2/(1+(u:ℂ))^2) u := by
  have he : (1:ℂ)+(u:ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith
  have h := ((hasDerivAt_const u (1:ℂ)).sub (Complex.ofRealCLM.hasDerivAt)).div
    ((hasDerivAt_const u (1:ℂ)).add (Complex.ofRealCLM.hasDerivAt)) he
  convert h using 1
  simp [Complex.ofRealCLM_apply]; ring

theorem g_real_deriv (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => 2*t/(1+t)^2) (q u) u := by
  have h0 : 1+u ≠ 0 := by linarith
  have h := ((hasDerivAt_id u).const_mul 2).div
    (((hasDerivAt_id u).const_add 1).pow 2) (pow_ne_zero _ h0)
  convert h using 1
  unfold q
  simp [id]
  field_simp
  ring

theorem g_deriv (u : ℝ) (hu : 0 ≤ u) : HasDerivAt g (q u : ℂ) u := by
  convert (g_real_deriv u hu).ofReal_comp using 1
  funext t
  simp [g]

theorem q_cont : ContinuousOn q (Icc 0 1) := by
  unfold q
  apply (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.div
    (((continuous_const.add continuous_id).pow 3).continuousOn)
  intro u hu
  exact pow_ne_zero _ (by change 1+u ≠ 0; linarith [hu.1])

theorem q_integral : (∫ u in (0:ℝ)..1, q u) = 1/2 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f := fun t : ℝ => 2*t/(1+t)^2) (f' := q)
    (fun u hu => g_real_deriv u (by simpa [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hu.1))
    (q_cont.intervalIntegrable_of_Icc zero_le_one)
  norm_num at he ⊢
  exact he

theorem H_interval (s : ℂ) : H s = ∫ u in (0:ℝ)..1, (u:ℂ)^(s-1)*fLens u := by
  unfold H mellin
  simp only [smul_eq_mul]
  have he : (fun u : ℝ => (u:ℂ)^(s-1)*lens u) =
      (Ioc (0:ℝ) 1).indicator (fun u => (u:ℂ)^(s-1)*fLens u) := by
    funext u
    by_cases hu : u ∈ Ioc (0:ℝ) 1 <;> simp [lens, fLens, indicator_of_mem, indicator_of_not_mem, hu]
  rw [he, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one]

theorem lens_ibp (s : ℂ) (hs : 0 < s.re) :
    s * H s = ∫ u in (0:ℝ)..1, 2*(u:ℂ)^s/(1+(u:ℂ))^2 := by
  have hf : ContinuousOn fLens (Icc 0 1) := fun u hu =>
    (fLens_deriv u hu.1).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun u : ℝ => -2/(1+(u:ℂ))^2) (Icc 0 1) := by
    apply continuous_const.continuousOn.div
       (((continuous_const.add Complex.continuous_ofReal).pow 2).continuousOn)
    intro u hu
    apply pow_ne_zero
    rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]; linarith [hu.1]
  have he := pow_ibp s hs fLens (fun u => -2/(1+(u:ℂ))^2) hf
    (fun u hu => fLens_deriv u hu.1.le) (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [H_interval]
  have hz : fLens 1 = 0 := by norm_num [fLens]
  rw [hz, zero_sub, ← intervalIntegral.integral_neg] at he
  rw [he]
  apply intervalIntegral.integral_congr
  intro u hu
  ring

theorem lens_second (s : ℂ) (hs : 0 < s.re) :
    s^2 * H s = (1/2:ℂ) - ∫ u in (0:ℝ)..1, (u:ℂ)^s*(q u:ℂ) := by
  have hg : ContinuousOn g (Icc 0 1) := fun u hu =>
    (g_deriv u hu.1).continuousAt.continuousWithinAt
  have hq : ContinuousOn (fun u => (q u:ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn q_cont
  have he := pow_ibp s hs g (fun u => (q u:ℂ)) hg
    (fun u hu => g_deriv u hu.1.le) (hq.intervalIntegrable_of_Icc zero_le_one)
  have hg1 : g 1 = 1/2 := by norm_num [g]
  rw [hg1] at he
  have hf : (∫ u in (0:ℝ)..1, (u:ℂ)^(s-1)*g u) =
      ∫ u in (0:ℝ)..1, 2*(u:ℂ)^s/(1+(u:ℂ))^2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hn : (u:ℂ) ≠ 0 := ofReal_ne_zero.2 hu.1.ne'
    have h : (u:ℂ)^(s-1)*(u:ℂ) = (u:ℂ)^s := by
      nth_rw 2 [← cpow_one (u:ℂ)]
      rw [← cpow_add _ _ hn]; congr 1; ring
    change (u:ℂ)^(s-1)*(2*(u:ℂ)/(1+(u:ℂ))^2) = 2*(u:ℂ)^s/(1+(u:ℂ))^2
    rw [← mul_div_assoc, mul_left_comm, h]
  rw [hf, ← lens_ibp s hs] at he
  rw [pow_two, mul_assoc, he]

theorem strict_integral_disk (s : ℂ) (hs : 0 < s.re) :
    ‖∫ u in (0:ℝ)..1, (u:ℂ)^s * (q u:ℂ)‖ < 1/2 := by
  have hc : ContinuousOn (fun u : ℝ => (u:ℂ)^s*(q u:ℂ)) (Icc 0 1) :=
    (continuous_ofReal_cpow_const hs).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn q_cont)
  have hle : ∀ u ∈ Ioc (0:ℝ) 1, ‖(u:ℂ)^s * (q u:ℂ)‖ ≤ q u := by
    intro u hu
    have hq : 0 ≤ q u := by
      unfold q
      exact div_nonneg (by linarith [hu.2]) (pow_nonneg (by linarith [hu.1]) _)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hq,
      norm_cpow_eq_rpow_re_of_pos hu.1]
    exact mul_le_of_le_one_left hq (Real.rpow_le_one hu.1.le hu.2 hs.le)
  have hlt : ∃ u ∈ Icc (0:ℝ) 1, ‖(u:ℂ)^s * (q u:ℂ)‖ < q u := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hs0 : s ≠ 0 := by intro h; simp [h] at hs
    simp [zero_cpow hs0, q]
  have hd := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (zero_lt_one : (0:ℝ) < 1) hc.norm q_cont hle hlt
  rw [q_integral] at hd
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_lt hd

theorem H_nonzero (s : ℂ) (hs : 0 < s.re) : H s ≠ 0 := by
  intro hz
  have he := lens_second s hs
  rw [hz, mul_zero, eq_comm, sub_eq_zero] at he
  have h := strict_integral_disk s hs
  rw [← he] at h
  norm_num at h

theorem radial_mellin_nonzero (b : ℝ) (hb : 0 ≤ b) (s : ℂ) (hs : 0 < s.re) :
    mellin (radialVolume b) s ≠ 0 := by
  rw [(radialVolume_mellin b hb s hs).2]
  apply div_ne_zero (H_nonzero _ ?_)
  · intro h; simp [h] at hs
  · simp only [add_re, ofReal_re, one_re]; linarith

end
end M15V641.Chapter19.Nonvanishing

/-! All three actual integral kernels, and their meromorphic continuation. -/
namespace M15V641.Chapter19.Continuation
noncomputable section
open M15V641.Chapter19.Analysis M15V641.Chapter19.Agnesi
open M15V641.Chapter19.Nonvanishing M15V641.Chapter19.Laurent

inductive Kernel where
  | agnesi | lens | volume
  deriving DecidableEq

def kernel : Kernel → ℝ → ℂ
  | .agnesi => Agnesi.agnesi
  | .lens => Analysis.lens
  | .volume => radialVolume 0

def numerator (k : Kernel) (z : ℂ) := mellin (kernel k) (1-z)
def transform (k : Kernel) := quotient (numerator k)

theorem sin_pi_nonzero (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    Complex.sin (Real.pi*s) ≠ 0 := by
  intro he
  have hh := agnesi_mellin_nonzero hs hs'
  rw [(agnesi_mellin hs hs').2, he, div_zero] at hh
  exact hh rfl

theorem agnesi_analytic (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    AnalyticAt ℂ (mellin Agnesi.agnesi) s := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi:ℂ)*z) s := by fun_prop
  have hsin : AnalyticAt ℂ (fun z : ℂ => Complex.sin (Real.pi*z)) s :=
    (Complex.differentiable_sin.analyticAt ((Real.pi:ℂ)*s)).comp (f := fun z : ℂ => (Real.pi:ℂ)*z) hlin
  have ha := analyticAt_const (v := (Real.pi:ℂ)) (𝕜 := ℂ) (x := s) |>.div hsin
    (sin_pi_nonzero s hs hs')
  apply ha.congr
  filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
      (show s ∈ {w : ℂ | 0 < w.re} from hs),
    IsOpen.mem_nhds (isOpen_lt Complex.continuous_re continuous_const)
      (show s ∈ {w : ℂ | w.re < 1} from hs')] with w hw hw'
  exact (agnesi_mellin hw hw').2.symm

theorem volume_analytic (b : ℝ) (hb : 0 ≤ b) (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (mellin (radialVolume b)) s := by
  have h1 : 0 < (s+(b:ℂ)+1).re := by simp; linarith
  have h2 : AnalyticAt ℂ (fun w : ℂ => w+(b:ℂ)+1) s := by fun_prop
  have h3 : AnalyticAt ℂ (fun w : ℂ => H (w+(b:ℂ)+1)) s :=
    (H_analytic h1).comp (f := fun w : ℂ => w+(b:ℂ)+1) h2
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  apply (h3.div analyticAt_id hs0).congr
  filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
      (show s ∈ {w : ℂ | 0 < w.re} from hs)] with w hw
  exact (radialVolume_mellin b hb w hw).2.symm

theorem kernel_convergent (k : Kernel) (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    MellinConvergent (kernel k) s := by
  cases k
  · exact (agnesi_mellin hs hs').1
  · exact lens_convergent hs
  · exact (radialVolume_mellin 0 (by norm_num) s hs).1

theorem kernel_nonzero (k : Kernel) (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    mellin (kernel k) s ≠ 0 := by
  cases k
  · exact agnesi_mellin_nonzero hs hs'
  · exact H_nonzero s hs
  · exact radial_mellin_nonzero 0 (by norm_num) s hs

theorem kernel_analytic (k : Kernel) (s : ℂ) (hs : 0 < s.re) (hs' : s.re < 1) :
    AnalyticAt ℂ (mellin (kernel k)) s := by
  cases k
  · exact agnesi_analytic s hs hs'
  · exact H_analytic hs
  · exact volume_analytic 0 (by norm_num) s hs

theorem numerator_nonzero (k : Kernel) (z : ℂ) (hz : 0 < z.re) (hz' : z.re < 1) :
    numerator k z ≠ 0 := by
  apply kernel_nonzero <;> simp <;> linarith

theorem numerator_analytic (k : Kernel) (z : ℂ) (hz : 0 < z.re) (hz' : z.re < 1) :
    AnalyticAt ℂ (numerator k) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  exact (kernel_analytic k (1-z) (by simp; linarith) (by simp; linarith)).comp h

theorem geometric_factor (k : Kernel) (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(-z-1) * Riesz.riesz (kernel k) x) = transform k z := by
  have hh := Riesz.riesz_mellin_factor hz (kernel_convergent k (1-z) (by simp; linarith) (by simp; linarith))
  exact hh

theorem zeta_finite_order (ρ : ℂ) (hρ : ρ ≠ 1) :
    (zeta_analytic hρ).order ≠ ⊤ := by
  intro he
  have ha : AnalyticOnNhd ℂ riemannZeta ({1}:Set ℂ)ᶜ :=
    fun w hw => zeta_analytic hw
  have hpre : IsPreconnected ({1}:Set ℂ)ᶜ :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) (1:ℂ)).isPreconnected
  have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre
    (show ρ ∈ ({1}:Set ℂ)ᶜ from hρ) ((zeta_analytic hρ).order_eq_top_iff.1 he)
  have h2 : (2:ℂ) ∈ ({1}:Set ℂ)ᶜ := by norm_num
  have hn := riemannZeta_ne_zero_of_one_lt_re (s := 2) (by norm_num)
  exact hn (hzero h2)

theorem zeta_order_exists (ρ : ℂ) (hρ : ρ ≠ 1) :
    ∃ m : ℕ, (zeta_analytic hρ).order = m ∧ (0 < m ↔ riemannZeta ρ = 0) := by
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.1 (zeta_finite_order ρ hρ)
  refine ⟨m, hm.symm, ?_⟩
  have hz := (zeta_analytic hρ).order_eq_zero_iff
  rw [← hm] at hz
  rw [← ENat.coe_zero, ENat.coe_inj] at hz
  constructor
  · intro h
    by_contra hne
    exact (Nat.ne_of_gt h) (hz.mpr hne)
  · intro h
    apply Nat.pos_of_ne_zero
    intro hz0
    exact (hz.mp hz0) h

/-- The analytic coefficient of the simple pole of zeta at 1. -/
def zetaRegular (w : ℂ) : ℂ :=
  ((w-1)*(completedRiemannZeta₀ w - 1/w)+1)*(Gammaℝ w)⁻¹

theorem zetaRegular_one : zetaRegular 1 = 1 := by simp [zetaRegular, Gammaℝ_one]

theorem zetaRegular_analytic : AnalyticAt ℂ zetaRegular 1 := by
  have ha := differentiable_completedZeta₀.analyticAt (1:ℂ)
  have hb := differentiable_Gammaℝ_inv.analyticAt (1:ℂ)
  have hc : AnalyticAt ℂ (fun w : ℂ => 1/w) 1 :=
    analyticAt_const.div analyticAt_id (by norm_num)
  have hd : AnalyticAt ℂ (fun w : ℂ => w-1) 1 := analyticAt_id.sub analyticAt_const
  exact ((hd.mul (ha.sub hc)).add analyticAt_const).mul hb

theorem zetaRegular_factor (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    zetaRegular w = (w-1)*riemannZeta w := by
  unfold zetaRegular
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq]
  have hn : 1-w ≠ 0 := sub_ne_zero.2 h1.symm
  rw [show (w-1)*((completedRiemannZeta₀ w - 1/w - 1/(1-w))/Gammaℝ w) =
      ((w-1)*(completedRiemannZeta₀ w - 1/w - 1/(1-w)))*(Gammaℝ w)⁻¹ by ring]
  rw [show (w-1)*(completedRiemannZeta₀ w - 1/w - 1/(1-w)) =
      (w-1)*(completedRiemannZeta₀ w - 1/w)+1 by field_simp; ring]

theorem quotient_half_order {N : ℂ → ℂ} (hN : AnalyticAt ℂ N (1/2))
    (hN0 : N (1/2) ≠ 0) :
    ∃ hq : MeromorphicAt (quotient N) (1/2), hq.order = 1 := by
  let D : ℂ → ℂ := fun z => zetaRegular (2*z)
  have hlin : AnalyticAt ℂ (fun z : ℂ => 2*z) (1/2) := by fun_prop
  have hD : AnalyticAt ℂ D (1/2) := by
    have h : AnalyticAt ℂ zetaRegular ((fun z : ℂ => 2*z) (1/2)) := by
      convert zetaRegular_analytic using 1 <;> norm_num
    exact h.comp (f := fun z : ℂ => 2*z) hlin
  have hD1 : D (1/2) = 1 := by simp [D, show (2:ℂ)*(1/2)=1 by ring, zetaRegular_one]
  let F : ℂ → ℂ := fun z => 2*N z / D z
  have hF : AnalyticAt ℂ F (1/2) := (analyticAt_const.mul hN).div hD (by rw [hD1]; norm_num)
  have hF0 : F (1/2) ≠ 0 := by
    change 2*N (1/2)/D (1/2) ≠ 0
    rw [hD1, div_one]
    exact mul_ne_zero (by norm_num) hN0
  have hloc : ∀ᶠ z in 𝓝[≠] (1/2:ℂ), quotient N z = (z-1/2)^ (1:ℤ) • F z := by
    have hz0 : (0:ℂ) ≠ 1/2 := by norm_num
    filter_upwards [(eventually_ne_nhds hz0.symm).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := (1/2:ℂ)) (s := ({1/2}:Set ℂ)ᶜ)] with z hz hz'
    have hz1 : 2*z ≠ 1 := by
      intro h
      apply hz'
      change z = 1/2
      linear_combination h/2
    have hz2 : 2*z ≠ 0 := mul_ne_zero (by norm_num) hz
    have he := zetaRegular_factor (2*z) hz2 hz1
    have hne : 2*z-1 ≠ 0 := sub_ne_zero.2 hz1
    simp only [quotient, zpow_one, smul_eq_mul, F,D, he]
    by_cases hzeta : riemannZeta (2*z) = 0
    · simp [hzeta]
    · field_simp
      ring
  have hq := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.2 ⟨1,F,hF,hloc⟩
  exact ⟨hq,hq.order_eq_int_iff.2 ⟨F,hF,hF0,hloc⟩⟩

/-- The actual quotient has a meromorphic germ everywhere in the open strip,
including the removable value at the reciprocal of the zeta pole. -/
def strip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

theorem transform_meromorphic (k : Kernel) : MeromorphicOn (transform k) strip := by
  intro z hz
  have hN := numerator_analytic k z hz.1 hz.2
  have hN0 := numerator_nonzero k z hz.1 hz.2
  by_cases he : z = 1/2
  · subst z
    exact (quotient_half_order hN hN0).choose
  · have hza : AnalyticAt ℂ (fun w : ℂ => riemannZeta (2*w)) z := by
      have hlin : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
      apply AnalyticAt.comp (f := fun w : ℂ => 2*w)
      · exact zeta_analytic (by intro h; apply he; linear_combination h/2)
      · exact hlin
    exact hN.meromorphicAt.div hza.meromorphicAt

def pole (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ h : MeromorphicAt f z, h.order < 0

theorem kernel_zero_transfer (k : Kernel) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 2) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) :
    ∃ hq : MeromorphicAt (transform k) (ρ/2), hq.order = (-(m:ℤ) : ℤ) := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h0 : 0 < (ρ/2).re := by rw [he]; linarith
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  exact quotient_order hρ m hm (numerator_analytic k _ h0 h1) (numerator_nonzero k _ h0 h1)

theorem half_simple_zero (k : Kernel) :
    ∃ hq : MeromorphicAt (transform k) (1/2), hq.order = 1 := by
  exact quotient_half_order (numerator_analytic k _ (by norm_num [div_re]) (by norm_num [div_re]))
    (numerator_nonzero k _ (by norm_num [div_re]) (by norm_num [div_re]))

theorem poles_iff_zeta_zero (k : Kernel) (z : ℂ) (hz : z ∈ strip) :
    pole (transform k) z ↔ riemannZeta (2*z) = 0 := by
  by_cases he : z = 1/2
  · subst z
    obtain ⟨hq, hq1⟩ := half_simple_zero k
    have hn := riemannZeta_one_ne_zero
    rw [show (2:ℂ)*(1/2)=1 by ring]
    constructor
    · rintro ⟨h, hh⟩
      have he : h.order = hq.order := rfl
      rw [he,hq1] at hh
      exact (not_lt_of_ge (show (0:WithTop ℤ) ≤ 1 by norm_num) hh).elim
    · intro h; exact (hn h).elim
  · have hρ : 2*z ≠ 1 := by intro h; apply he; linear_combination h/2
    obtain ⟨m,hm,hmpos⟩ := zeta_order_exists (2*z) hρ
    have hr : (2*z).re = 2*z.re := by simp [mul_re]
    have h0 : 0 < (2*z).re := by rw [hr]; linarith [hz.1]
    have h1 : (2*z).re < 2 := by rw [hr]; linarith [hz.2]
    obtain ⟨hq,hqo⟩ := kernel_zero_transfer k (2*z) hρ h0 h1 m hm
    have hz' : 2*z/2 = z := by ring
    have hq' : ∃ h : MeromorphicAt (transform k) z, h.order = (-(m:ℤ):ℤ) := by
      simpa only [hz'] using (show ∃ h : MeromorphicAt (transform k) (2*z/2), h.order = (-(m:ℤ):ℤ) from ⟨hq,hqo⟩)
    obtain ⟨h,hord⟩ := hq'
    constructor
    · rintro ⟨h',hh⟩
      have hh' : h'.order = h.order := rfl
      rw [hh',hord] at hh
      have hhZ : -(m:ℤ) < 0 := WithTop.coe_lt_coe.mp hh
      have hmZ : 0 < (m:ℤ) := by linarith
      exact hmpos.mp (by exact_mod_cast hmZ)
    · intro hzero
      refine ⟨h, ?_⟩
      rw [hord, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact neg_neg_of_pos (by exact_mod_cast hmpos.mpr hzero)

theorem poles_only_nontrivial (k : Kernel) (z : ℂ) (hz : z ∈ strip)
    (hp : pole (transform k) z) : 0 < (2*z).re ∧ (2*z).re < 1 := by
  have he : (2*z).re = 2*z.re := by simp [mul_re]
  refine ⟨by rw [he]; linarith [hz.1], ?_⟩
  by_contra! h
  exact (riemannZeta_ne_zero_of_one_le_re h) ((poles_iff_zeta_zero k z hz).mp hp)

/-- Actual simple residue limit for all three kernels (no separate
nonvanishing or regularity hypotheses on the numerator). -/
theorem kernel_simple_residue (k : Kernel) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 1) (hm : (zeta_analytic hρ).order = 1) :
    deriv riemannZeta ρ ≠ 0 ∧
      Tendsto (fun z => (z-ρ/2)*transform k z) (𝓝[≠] (ρ/2))
        (𝓝 (mellin (kernel k) (1-ρ/2)/(2*deriv riemannZeta ρ))) := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h0 : 0 < (ρ/2).re := by rw [he]; linarith
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  exact quotient_simple_residue hρ hm (numerator_analytic k _ h0 h1).continuousAt

/-- The continuation with the value at the half point restored.  The raw
Mathlib zeta uses a junk value at 1, so the raw quotient is not in general
the holomorphic pointwise extension there. -/
def continuation (k : Kernel) : ℂ → ℂ := Function.update (transform k) (1/2) 0

theorem continuation_at_half (k : Kernel) : continuation k (1/2) = 0 := by
  simp [continuation]

theorem continuation_meromorphic (k : Kernel) : MeromorphicOn (continuation k) strip := by
  intro z hz
  apply (transform_meromorphic k z hz).congr
  by_cases he : z = 1/2
  · subst z
    filter_upwards [self_mem_nhdsWithin (a := (1/2:ℂ)) (s := ({1/2}:Set ℂ)ᶜ)] with w hw
    exact (Function.update_of_ne hw _ _).symm
  · filter_upwards [(eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds] with w hw
    exact (Function.update_of_ne hw _ _).symm


theorem continuation_eventually_eq (k : Kernel) (z : ℂ) :
    transform k =ᶠ[𝓝[≠] z] continuation k := by
  by_cases he : z = 1/2
  · subst z
    filter_upwards [self_mem_nhdsWithin (a := (1/2:ℂ)) (s := ({1/2}:Set ℂ)ᶜ)] with w hw
    exact (Function.update_of_ne hw _ _).symm
  · filter_upwards [(eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds] with w hw
    exact (Function.update_of_ne hw _ _).symm

theorem continuation_half_analytic (k : Kernel) :
    ∃ h : AnalyticAt ℂ (continuation k) (1/2), h.meromorphicAt.order = 1 := by
  have hs : (1/2:ℂ) ∈ strip := by norm_num [strip,div_re]
  have ha := continuation_meromorphic k (1/2) hs
  obtain ⟨hq, hq1⟩ := half_simple_zero k
  have ht := hq.tendsto_zero_of_order_pos (by rw [hq1]; norm_num)
  have hcont : ContinuousAt (continuation k) (1/2) :=
    continuousAt_update_same.2 ht
  refine ⟨ha.analyticAt hcont, ?_⟩
  have ho := hq.order_congr (continuation_eventually_eq k (1/2))
  rw [hq1] at ho
  exact ho.symm

theorem continuation_poles (k : Kernel) (z : ℂ) (hz : z ∈ strip) :
    pole (continuation k) z ↔ riemannZeta (2*z) = 0 := by
  rw [← poles_iff_zeta_zero k z hz]
  constructor
  · rintro ⟨h,hh⟩
    have he := continuation_eventually_eq k z
    exact ⟨h.congr he.symm, h.order_congr he.symm ▸ hh⟩
  · rintro ⟨h,hh⟩
    have he := continuation_eventually_eq k z
    exact ⟨h.congr he, h.order_congr he ▸ hh⟩

theorem continuation_agrees (k : Kernel) (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(-z-1) * Riesz.riesz (kernel k) x) = continuation k z := by
  have hn : z ≠ 1/2 := by intro h; rw [h] at hz; norm_num [div_re] at hz
  rw [continuation,Function.update_of_ne hn,geometric_factor k z hz hz']

/-- All nontrivial zeros lie in the open critical strip, from Mathlib's
nonvanishing on Re ≥ 1 and the actual functional equation. -/
theorem nontrivial_zero_strip (ρ : ℂ) (hr : riemannZeta ρ = 0)
    (ht : ¬∃ n : ℕ, ρ = -2*(n+1)) (h1 : ρ ≠ 1) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hlt : ρ.re < 1 := by
    by_contra! h
    exact (riemannZeta_ne_zero_of_one_le_re h) hr
  refine ⟨?_, hlt⟩
  by_contra! hle
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h,riemannZeta_zero] at hr; norm_num at hr
  let w : ℂ := 1-ρ
  have hw : 1 ≤ w.re := by simp [w]; linarith
  have hw1 : w ≠ 1 := by intro h; apply hρ0; dsimp [w] at h; linear_combination -h
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have he := riemannZeta_one_sub hwn hw1
  have hback : 1-w=ρ := by dsimp [w]; ring
  rw [hback,hr] at he
  have hpow : (2*Real.pi:ℂ)^(-w) ≠ 0 := by
    intro h
    have hn : (2*Real.pi:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.2 Real.pi_ne_zero)
    exact hn (((cpow_eq_zero_iff _ _).1 h).1)
  have hg := Gamma_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hw)
  have hz := riemannZeta_ne_zero_of_one_le_re hw
  have hcos : Complex.cos (Real.pi*w/2) = 0 := by
    rcases mul_eq_zero.mp he.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ((mul_ne_zero (mul_ne_zero (by norm_num) hpow) hg) h).elim
      · exact h
    · exact (hz h).elim
  obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hwk : w = 2*(k:ℂ)+1 := by
    apply (mul_left_cancel₀ hp)
    linear_combination 2*hk
  have hρk : ρ = -2*(k:ℂ) := by dsimp [w] at hwk; linear_combination -hwk
  have hre := congrArg Complex.re hρk
  simp [mul_re] at hre
  have hk0 : 0 ≤ k := by
    have : 0 ≤ (k:ℝ) := by linarith
    exact_mod_cast this
  have hkne : k ≠ 0 := by intro h; rw [h] at hρk; simp at hρk; exact hρ0 hρk
  have hkpos : 0 < k := lt_of_le_of_ne hk0 (Ne.symm hkne)
  have htN : 0 < k.toNat := by omega
  have hkc : (k:ℂ) = ((k.toNat-1:ℕ):ℂ)+1 := by
    have hh : k.toNat-1+1 = k.toNat := Nat.sub_add_cancel htN
    have hh' : (k:ℂ) = (k.toNat:ℂ) := by exact_mod_cast (Int.toNat_of_nonneg hk0).symm
    rw [hh', ← hh, Nat.cast_add, Nat.cast_one, hh]
  exact ht ⟨k.toNat-1, by rw [hρk,hkc]⟩

/-- The pole-line criterion is equivalent to Mathlib's actual
RiemannHypothesis proposition. It proves neither direction unconditionally
as a claim that RH is true. -/
theorem rh_iff_pole_line (k : Kernel) :
    RiemannHypothesis ↔ ∀ z ∈ strip, pole (continuation k) z → z.re = 1/4 := by
  constructor
  · intro hRH z hz hp
    have hzero := (continuation_poles k z hz).mp hp
    have hre : (2*z).re = 2*z.re := by simp [mul_re]
    have h0 : 0 < (2*z).re := by rw [hre]; linarith [hz.1]
    have ht : ¬∃ n : ℕ, 2*z = -2*(n+1) := by
      rintro ⟨n,hn⟩
      have he := congrArg Complex.re hn
      simp [mul_re] at he
      linarith
    have h1 : 2*z ≠ 1 := by intro h; rw [h] at hzero; exact riemannZeta_one_ne_zero hzero
    have he := hRH (2*z) hzero ht h1
    rw [hre] at he
    linarith
  · intro h ρ hzero ht h1
    obtain ⟨h0,hlt⟩ := nontrivial_zero_strip ρ hzero ht h1
    have hre : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
    have hs : ρ/2 ∈ strip := by
      constructor <;> rw [hre] <;> linarith
    have hp := (continuation_poles k (ρ/2) hs).mpr (by convert hzero using 1 <;> ring)
    have he := h (ρ/2) hs hp
    rw [hre] at he
    linarith


end
end M15V641.Chapter19.Continuation

namespace M15V641.Chapter19.RadialCompletion
noncomputable section
open M15V641.Chapter19.Analysis M15V641.Chapter19.Nonvanishing
open M15V641.Chapter19.Continuation M15V641.Chapter19.Laurent M15V641.Chapter19.MomentBridge

theorem radial_argument (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : z.re < 1) :
    0 < ((b:ℂ)+2-z).re := by simp; linarith

theorem radial_num_nonzero (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : z.re < 1) :
    radialNumerator b z ≠ 0 := by
  rw [radialNumerator_eq_mellin b hb z hz]
  exact radial_mellin_nonzero b hb _ (by simp; linarith)

theorem radial_num_analytic (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : z.re < 1) :
    AnalyticAt ℂ (radialNumerator b) z := by
  have h : z ≠ 1 := by intro he; simp [he] at hz
  have hlin : AnalyticAt ℂ (fun w : ℂ => (b:ℂ)+2-w) z := by fun_prop
  have hN : AnalyticAt ℂ (fun w : ℂ => H ((b:ℂ)+2-w)) z :=
    (H_analytic (radial_argument b hb z hz)).comp (f := fun w : ℂ => (b:ℂ)+2-w) hlin
  have hd : AnalyticAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  exact hN.div hd (sub_ne_zero.2 h.symm)

theorem radial_factor (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(-z-1) * Riesz.riesz (radialVolume b) x) =
      radialQuotient b z := by
  rw [Riesz.riesz_mellin_factor hz (radialVolume_mellin b hb (1-z) (by simp; linarith)).1,
    ← radialNumerator_eq_mellin b hb z hz']
  rfl

theorem radial_meromorphic (b : ℝ) (hb : 0 ≤ b) :
    MeromorphicOn (radialQuotient b) strip := by
  intro z hz
  have hN := radial_num_analytic b hb z hz.2
  have hN0 := radial_num_nonzero b hb z hz.2
  by_cases he : z = 1/2
  · subst z
    exact (quotient_half_order hN hN0).choose
  · have hza : AnalyticAt ℂ (fun w : ℂ => riemannZeta (2*w)) z := by
      have hlin : AnalyticAt ℂ (fun w : ℂ => 2*w) z := by fun_prop
      exact (zeta_analytic (show 2*z ≠ 1 by intro h; apply he; linear_combination h/2)).comp
        (f := fun w : ℂ => 2*w) hlin
    exact hN.meromorphicAt.div hza.meromorphicAt

theorem radial_pole_order (b : ℝ) (hb : 0 ≤ b) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 2) (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    ∃ hq : MeromorphicAt (radialQuotient b) (ρ/2), hq.order = (-(m:ℤ):ℤ) := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  exact quotient_order hρ m hm (radial_num_analytic b hb _ h1) (radial_num_nonzero b hb _ h1)

theorem radial_half_order (b : ℝ) (hb : 0 ≤ b) :
    ∃ hq : MeromorphicAt (radialQuotient b) (1/2), hq.order = 1 :=
  quotient_half_order (radial_num_analytic b hb _ (by norm_num [div_re]))
    (radial_num_nonzero b hb _ (by norm_num [div_re]))

theorem radial_leading_nonzero (b : ℝ) (hb : 0 ≤ b) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 1) (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    leading b ρ m ≠ 0 := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  have hd := (quotient_leading_derivative hρ m hm
    (radial_num_analytic b hb _ h1).continuousAt).1
  exact div_ne_zero (radial_num_nonzero b hb _ h1)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero hd (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))

theorem adjacent_nonzero (b : ℝ) (hb : 0 ≤ b) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 1) (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    adjacent b ρ m ≠ 0 := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  have hz : ρ/2 ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have h2 := radial_argument b hb _ h1
  have h3 : ((b:ℂ)+3-ρ/2) ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp [sub_re,add_re] at hh h2; linarith
  have hd := (quotient_leading_derivative hρ m hm
    (radial_num_analytic b hb _ h1).continuousAt).1
  rw [adjacent_explicit b ρ m h2 hz]
  exact div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd)
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hz.symm) (by intro h; simp [h] at h2)) h3))

theorem ratio_regular (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : z ∈ strip)
    (hζ : riemannZeta (2*z) ≠ 0) :
    (radialQuotient b z + radialQuotient (b+1) z)/
      (radialQuotient (b+1) z + radialQuotient (b+2) z) =
        ((b:ℂ)+4-z)/((b:ℂ)+2-z) := by
  have h2 := radial_argument b hb z hz.2
  have h3 := radial_argument (b+1) (by linarith) z hz.2
  have h4 := radial_argument (b+2) (by linarith) z hz.2
  have h1 : z ≠ 1 := by intro h; have ht := hz.2; simp [h] at ht
  have h2' : ((b:ℂ)+2-z) ≠ 0 := by intro h; simp [h] at h2
  have h3' : ((b:ℂ)+3-z) ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp at hh h3; linarith
  have h4' : ((b:ℂ)+4-z) ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp at hh h4; linarith
  rw [show (b:ℝ)+2=(b+1)+1 by ring, radialQuotient_adjacent b z h2 h1,
    radialQuotient_adjacent (b+1) z h3 h1]
  push_cast
  rw [show (b:ℂ)+1+2-z=(b:ℂ)+3-z by ring,
    show (b:ℂ)+1+3-z=(b:ℂ)+4-z by ring]
  field_simp [sub_ne_zero.2 h1.symm,h2',h3',h4',hζ]
  <;> ring

theorem radial_reconstruct (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 1) (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    let L := adjacent 0 ρ m / adjacent 1 ρ m
    L = (8-ρ)/(4-ρ) ∧ L ≠ 1 ∧ ρ = 4-4/(L-1) := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  have hz : ρ/2 ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hd := (quotient_leading_derivative hρ m hm
    (radial_num_analytic 0 (by norm_num) _ h1).continuousAt).1
  have h := adjacent_ratio 0 ρ m (radial_argument 0 (by norm_num) _ h1) hz hd
  simp only [zero_add, ofReal_zero] at h
  have hn : 4-ρ ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp at hh; linarith
  have hn2 : 2-ρ/2 ≠ 0 := by
    intro h; apply hn; linear_combination 2*h
  have hr : (4-ρ/2)/(2-ρ/2) = (8-ρ)/(4-ρ) := by
    apply (div_eq_div_iff hn2 hn).2
    ring
  have h' : adjacent 0 ρ m / adjacent 1 ρ m = (8-ρ)/(4-ρ) := by simpa using h.trans hr
  dsimp
  rw [h']
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hh := congrArg Complex.re ((div_eq_iff hn).1 h)
    simp at hh
  · have hL : (8-ρ)/(4-ρ)-1 = 4/(4-ρ) := by field_simp; ring
    rw [hL]
    field_simp
    <;> ring

end
end M15V641.Chapter19.RadialCompletion

/-! Strict kernel-axiom audit of every explicit new declaration. -/
#print axioms M15V641.Chapter19.Nonvanishing.pow_ibp
#print axioms M15V641.Chapter19.Nonvanishing.fLens
#print axioms M15V641.Chapter19.Nonvanishing.g
#print axioms M15V641.Chapter19.Nonvanishing.q
#print axioms M15V641.Chapter19.Nonvanishing.fLens_deriv
#print axioms M15V641.Chapter19.Nonvanishing.g_real_deriv
#print axioms M15V641.Chapter19.Nonvanishing.g_deriv
#print axioms M15V641.Chapter19.Nonvanishing.q_cont
#print axioms M15V641.Chapter19.Nonvanishing.q_integral
#print axioms M15V641.Chapter19.Nonvanishing.H_interval
#print axioms M15V641.Chapter19.Nonvanishing.lens_ibp
#print axioms M15V641.Chapter19.Nonvanishing.lens_second
#print axioms M15V641.Chapter19.Nonvanishing.strict_integral_disk
#print axioms M15V641.Chapter19.Nonvanishing.H_nonzero
#print axioms M15V641.Chapter19.Nonvanishing.radial_mellin_nonzero
#print axioms M15V641.Chapter19.Continuation.Kernel
#print axioms M15V641.Chapter19.Continuation.kernel
#print axioms M15V641.Chapter19.Continuation.numerator
#print axioms M15V641.Chapter19.Continuation.transform
#print axioms M15V641.Chapter19.Continuation.sin_pi_nonzero
#print axioms M15V641.Chapter19.Continuation.agnesi_analytic
#print axioms M15V641.Chapter19.Continuation.volume_analytic
#print axioms M15V641.Chapter19.Continuation.kernel_convergent
#print axioms M15V641.Chapter19.Continuation.kernel_nonzero
#print axioms M15V641.Chapter19.Continuation.kernel_analytic
#print axioms M15V641.Chapter19.Continuation.numerator_nonzero
#print axioms M15V641.Chapter19.Continuation.numerator_analytic
#print axioms M15V641.Chapter19.Continuation.geometric_factor
#print axioms M15V641.Chapter19.Continuation.zeta_finite_order
#print axioms M15V641.Chapter19.Continuation.zeta_order_exists
#print axioms M15V641.Chapter19.Continuation.zetaRegular
#print axioms M15V641.Chapter19.Continuation.zetaRegular_one
#print axioms M15V641.Chapter19.Continuation.zetaRegular_analytic
#print axioms M15V641.Chapter19.Continuation.zetaRegular_factor
#print axioms M15V641.Chapter19.Continuation.quotient_half_order
#print axioms M15V641.Chapter19.Continuation.strip
#print axioms M15V641.Chapter19.Continuation.transform_meromorphic
#print axioms M15V641.Chapter19.Continuation.pole
#print axioms M15V641.Chapter19.Continuation.kernel_zero_transfer
#print axioms M15V641.Chapter19.Continuation.half_simple_zero
#print axioms M15V641.Chapter19.Continuation.poles_iff_zeta_zero
#print axioms M15V641.Chapter19.Continuation.poles_only_nontrivial
#print axioms M15V641.Chapter19.Continuation.kernel_simple_residue
#print axioms M15V641.Chapter19.Continuation.continuation
#print axioms M15V641.Chapter19.Continuation.continuation_at_half
#print axioms M15V641.Chapter19.Continuation.continuation_meromorphic
#print axioms M15V641.Chapter19.Continuation.continuation_eventually_eq
#print axioms M15V641.Chapter19.Continuation.continuation_half_analytic
#print axioms M15V641.Chapter19.Continuation.continuation_poles
#print axioms M15V641.Chapter19.Continuation.continuation_agrees
#print axioms M15V641.Chapter19.Continuation.nontrivial_zero_strip
#print axioms M15V641.Chapter19.Continuation.rh_iff_pole_line
#print axioms M15V641.Chapter19.RadialCompletion.radial_argument
#print axioms M15V641.Chapter19.RadialCompletion.radial_num_nonzero
#print axioms M15V641.Chapter19.RadialCompletion.radial_num_analytic
#print axioms M15V641.Chapter19.RadialCompletion.radial_factor
#print axioms M15V641.Chapter19.RadialCompletion.radial_meromorphic
#print axioms M15V641.Chapter19.RadialCompletion.radial_pole_order
#print axioms M15V641.Chapter19.RadialCompletion.radial_half_order
#print axioms M15V641.Chapter19.RadialCompletion.radial_leading_nonzero
#print axioms M15V641.Chapter19.RadialCompletion.adjacent_nonzero
#print axioms M15V641.Chapter19.RadialCompletion.ratio_regular
#print axioms M15V641.Chapter19.RadialCompletion.radial_reconstruct
