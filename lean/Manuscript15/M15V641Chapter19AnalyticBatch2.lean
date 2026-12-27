import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic

/-! M15 v641, Chapter 19: analytic certification batch 2. -/


/-! M15 v641, Chapter 19: actual Mathlib Mellin integrals and Dirichlet series.
The value at the endpoint zero is immaterial to these integrals. -/
open Complex Set MeasureTheory Filter
open scoped Topology ArithmeticFunction
namespace M15V641.Chapter19.Analysis
noncomputable section
set_option maxHeartbeats 500000

def lens (u : ℝ) : ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun t => (1-(t:ℂ))/(1+(t:ℂ))) u

def H (s : ℂ) : ℂ := mellin lens s

theorem lens_norm_le (u : ℝ) : ‖lens u‖ ≤ 1 := by
  by_cases hu : u ∈ Ioc (0:ℝ) 1
  · rw [lens, indicator_of_mem hu]
    rw [norm_div, ← ofReal_one, ← ofReal_sub, ← ofReal_add, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.2]),
      abs_of_pos (by linarith [hu.1])]
    exact (div_le_iff₀ (by linarith [hu.1] : 0 < 1+u)).2 (by linarith [hu.1])
  · simp [lens, indicator_of_not_mem hu]

theorem lens_measurable : Measurable lens := by
  unfold lens
  exact (measurable_const.sub Complex.continuous_ofReal.measurable |>.div
    (measurable_const.add Complex.continuous_ofReal.measurable)).indicator measurableSet_Ioc

theorem lens_convergent {s : ℂ} (hs : 0 < s.re) : MellinConvergent lens s := by
  have h := (hasMellin_one_Ioc hs).1
  unfold MellinConvergent at h ⊢
  apply Integrable.mono h (by
    exact ((Complex.continuous_ofReal.measurable.pow_const _).mul lens_measurable).aestronglyMeasurable)
  filter_upwards with u
  change ‖(u:ℂ)^(s-1) * lens u‖ ≤ ‖(u:ℂ)^(s-1) • (Ioc (0:ℝ) 1).indicator (fun _ : ℝ => (1:ℂ)) u‖
  by_cases hu : u ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem hu, smul_eq_mul, mul_one, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (lens_norm_le u)
  · simp [lens, indicator_of_not_mem hu]

theorem lens_integrable : Integrable lens := by
  have hi : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const.2 (Or.inr (by simp [Real.volume_Ioc]))
  refine hi.mono lens_measurable.aestronglyMeasurable ?_
  filter_upwards with u
  by_cases hu : u ∈ Ioc (0:ℝ) 1
  · simpa [indicator_of_mem hu] using lens_norm_le u
  · simp [lens, indicator_of_not_mem hu]

theorem H_differentiable {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ H s := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := s.re+1) (b := 0)
    lens_integrable.integrableOn.locallyIntegrableOn
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop (1:ℝ)] with u hu
    have h : u ∉ Ioc (0:ℝ) 1 := fun hm => (not_le_of_gt hu) hm.2
    simp [lens, indicator_of_not_mem h]
  · linarith
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with u
    simpa using lens_norm_le u
  · exact hs

theorem H_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ H s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
    (show s ∈ {w : ℂ | 0 < w.re} from hs)] with w hw
  exact H_differentiable hw

theorem lens_adjacent_pointwise (u : ℝ) :
    lens u + (u:ℂ)^(1:ℂ) • lens u =
      (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) u -
      (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^(1:ℂ)) u := by
  by_cases hu : u ∈ Ioc (0:ℝ) 1
  · simp only [lens, indicator_of_mem hu, cpow_one, smul_eq_mul]
    have hd : (1:ℂ)+(u:ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]
      linarith [hu.1]
    field_simp
    ring
  · simp [lens, indicator_of_not_mem hu]

/-- The adjacent radial identity is an equality of actual Mellin integrals. -/
theorem lens_adjacent {s : ℂ} (hs : 0 < s.re) :
    H s + H (s+1) = 1/(s*(s+1)) := by
  have h1 : 0 < (s+1).re := by simp only [add_re, one_re]; linarith
  have h2 : MellinConvergent (fun u => (u:ℂ)^(1:ℂ) • lens u) s :=
    MellinConvergent.cpow_smul.2 (lens_convergent h1)
  have ha := (hasMellin_add (lens_convergent hs) h2).2
  rw [mellin_cpow_smul] at ha
  have hb := (hasMellin_sub (hasMellin_one_Ioc hs).1
    (hasMellin_cpow_Ioc 1 (by simpa using h1)).1).2
  rw [(hasMellin_one_Ioc hs).2, (hasMellin_cpow_Ioc 1 (by simpa using h1)).2] at hb
  have he : (fun u => lens u + (u:ℂ)^(1:ℂ) • lens u) =
    (fun u => (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) u -
      (Ioc (0:ℝ) 1).indicator (fun t => (t:ℂ)^(1:ℂ)) u) := funext lens_adjacent_pointwise
  rw [he, hb] at ha
  unfold H
  rw [← ha]
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have h3 : s+1 ≠ 0 := by intro h; simp [h] at h1
  field_simp

/-- The radial antiderivative is defined by an actual bounded-interval integral. -/
def volumeKernel (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun x => ∫ v in Icc x 1, g v) u

theorem power_integral (s : ℂ) (hs : 0 < s.re) (v : ℝ) (hv : 0 < v) :
    (∫ u in Ioc (0:ℝ) v, (u:ℂ)^(s-1)) = (v:ℂ)^s/s := by
  have h₀ : s ≠ 0 := by intro h; simp [h] at hs
  rw [← intervalIntegral.integral_of_le hv.le, integral_cpow (Or.inl (by simp; linarith)),
      sub_add_cancel, ofReal_zero, zero_cpow h₀, sub_zero]

/-- Fubini on the triangle 0 < u ≤ v ≤ 1, including absolute integrability. -/
theorem volume_mellin (g : ℝ → ℂ) (hg : IntegrableOn g (Ioc (0:ℝ) 1))
    (s : ℂ) (hs : 0 < s.re) :
    HasMellin (volumeKernel g) s
      ((∫ v in Ioc (0:ℝ) 1, (v:ℂ)^s * g v)/s) := by
  let J := Ioc (0:ℝ) 1
  let ν : Measure ℝ := MeasureTheory.volume.restrict J
  let P : ℝ × ℝ → ℂ := fun p => (p.1:ℂ)^(s-1) * g p.2
  let T : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hT : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
  have hpow : Integrable (fun u : ℝ => (u:ℂ)^(s-1)) ν := by
    have hi : IntervalIntegrable (fun u : ℝ => (u:ℂ)^(s-1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi
  have hP : Integrable P (ν.prod ν) := hpow.mul_prod hg
  have hF : Integrable (T.indicator P) (ν.prod ν) := hP.indicator hT
  have hleft (u : ℝ) (hu : u ∈ J) :
      (∫ v, T.indicator P (u,v) ∂ν) = (u:ℂ)^(s-1) * volumeKernel g u := by
    have he : (fun v => T.indicator P (u,v)) =
        (fun v => (u:ℂ)^(s-1) * (Ici u).indicator g v) := by
      funext v
      by_cases hv : u ≤ v <;> simp [T,P,hv]
    rw [he, integral_const_mul]
    change _ = _
    rw [show (∫ v, (Ici u).indicator g v ∂ν) = ∫ v in J ∩ Ici u, g v from
      setIntegral_indicator measurableSet_Ici]
    rw [show J ∩ Ici u = Icc u 1 by
      ext v
      constructor
      · rintro ⟨hv, huv⟩; exact ⟨huv,hv.2⟩
      · intro hv; exact ⟨⟨lt_of_lt_of_le hu.1 hv.1,hv.2⟩,hv.1⟩]
    simp [volumeKernel, J, hu, indicator_of_mem]
  have hright (v : ℝ) (hv : v ∈ J) :
      (∫ u, T.indicator P (u,v) ∂ν) = (v:ℂ)^s/s * g v := by
    have he : (fun u => T.indicator P (u,v)) =
        (fun u => (Iic v).indicator (fun x : ℝ => (x:ℂ)^(s-1)) u * g v) := by
      funext u
      by_cases hu : u ≤ v <;> simp [T,P,hu]
    rw [he, integral_mul_const]
    rw [show (∫ u, (Iic v).indicator (fun x : ℝ => (x:ℂ)^(s-1)) u ∂ν) =
      ∫ u in J ∩ Iic v, (u:ℂ)^(s-1) from setIntegral_indicator measurableSet_Iic]
    rw [show J ∩ Iic v = Ioc 0 v by
      ext u
      constructor
      · rintro ⟨hu, huv⟩; exact ⟨hu.1,huv⟩
      · intro hu; exact ⟨⟨hu.1,hu.2.trans hv.2⟩,hu.2⟩,
      power_integral s hs v hv.1]
  have hi : Integrable (fun u : ℝ => (u:ℂ)^(s-1) * volumeKernel g u) ν := by
    apply hF.integral_prod_left.congr
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc)] with u hu
    exact hleft u hu
  have hfub := integral_integral_swap (f := fun u v => T.indicator P (u,v)) hF
  have hJ : Ioi (0:ℝ) ∩ J = J := inter_eq_right.mpr Ioc_subset_Ioi_self
  have he : (fun u : ℝ => (u:ℂ)^(s-1) * volumeKernel g u) =
      J.indicator (fun u => (u:ℂ)^(s-1) * ∫ v in Icc u 1, g v) := by
    funext u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · simp only [volumeKernel, J, indicator_of_mem hu]
    · simp only [volumeKernel, J, indicator_of_not_mem hu, mul_zero]
  have hm : (∫ u in Ioi (0:ℝ), (u:ℂ)^(s-1) * volumeKernel g u) =
      ∫ u, (u:ℂ)^(s-1) * volumeKernel g u ∂ν := by
    change _ = ∫ u in J, (u:ℂ)^(s-1) * volumeKernel g u
    rw [he, setIntegral_indicator (show MeasurableSet J from measurableSet_Ioc),
      setIntegral_indicator (show MeasurableSet J from measurableSet_Ioc), hJ, inter_self]
  constructor
  · have hbase : IntegrableOn (fun u : ℝ => (u:ℂ)^(s-1) * ∫ v in Icc u 1, g v) J := by
      apply hi.congr
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc)] with u hu
      change u ∈ Ioc (0:ℝ) 1 at hu
      rw [volumeKernel, indicator_of_mem hu]
    have hglob : Integrable (J.indicator (fun u : ℝ => (u:ℂ)^(s-1) * ∫ v in Icc u 1, g v)) :=
      (integrable_indicator_iff (show MeasurableSet J from measurableSet_Ioc)).2 hbase
    rw [← he] at hglob
    exact hglob.integrableOn
  · unfold mellin
    simp only [smul_eq_mul]
    rw [hm]
    calc
      _ = ∫ u, ∫ v, T.indicator P (u,v) ∂ν ∂ν :=
        setIntegral_congr_fun measurableSet_Ioc (fun u hu => (hleft u hu).symm)
      _ = ∫ v, ∫ u, T.indicator P (u,v) ∂ν ∂ν := hfub
      _ = ∫ v, (v:ℂ)^s/s * g v ∂ν :=
        setIntegral_congr_fun measurableSet_Ioc hright
      _ = _ := by simp_rw [div_mul_eq_mul_div, integral_div]; rfl


def weightedLens (b : ℝ) (u : ℝ) : ℂ := (u:ℂ)^(b:ℂ) * lens u

def radialVolume (b : ℝ) : ℝ → ℂ := volumeKernel (weightedLens b)

theorem weightedLens_integrable (b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (weightedLens b) (Ioc (0:ℝ) 1) := by
  have h : IntegrableOn lens (Ioc (0:ℝ) 1) := lens_integrable.integrableOn
  apply Integrable.mono h
    (((Complex.continuous_ofReal.measurable.pow_const _).mul lens_measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with u hu
  change ‖(u:ℂ)^(b:ℂ)*lens u‖ ≤ ‖lens u‖
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu.1, ofReal_re]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hu.1.le hu.2 hb)

theorem radialVolume_mellin (b : ℝ) (hb : 0 ≤ b) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (radialVolume b) s (H (s+(b:ℂ)+1)/s) := by
  have h := volume_mellin (weightedLens b) (weightedLens_integrable b hb) s hs
  have he : (∫ v in Ioc (0:ℝ) 1, (v:ℂ)^s * weightedLens b v) = H (s+(b:ℂ)+1) := by
    unfold H mellin
    rw [show s+(b:ℂ)+1-1=s+(b:ℂ) by ring]
    simp only [smul_eq_mul]
    have hh : (fun v : ℝ => (v:ℂ)^(s+(b:ℂ))*lens v) =
        (Ioc (0:ℝ) 1).indicator (fun v => (v:ℂ)^(s+(b:ℂ))*((1-(v:ℂ))/(1+(v:ℂ)))) := by
      funext v; by_cases hv : v ∈ Ioc (0:ℝ) 1 <;> simp [lens,indicator_of_mem,indicator_of_not_mem,hv]
    rw [hh, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    change (v:ℂ)^s * ((v:ℂ)^(b:ℂ)*lens v) = (v:ℂ)^(s+(b:ℂ))*((1-(v:ℂ))/(1+(v:ℂ)))
    rw [cpow_add _ _ (ofReal_ne_zero.2 hv.1.ne'), lens, indicator_of_mem hv]
    ring
  rw [he] at h
  exact h

/-- The Dirichlet factor is the actual Möbius L-series. -/
theorem moebius_reciprocal {z : ℂ} (hz : 1/2 < z.re) :
    LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (2*z) =
      1 / riemannZeta (2*z) := by
  have h : 1 < (2*z).re := by simp [mul_re]; linarith
  have hm := LSeries_one_mul_Lseries_moebius h
  rw [LSeries_one_eq_riemannZeta h] at hm
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h)).2
  simpa [mul_comm] using hm

def radialNumerator (b : ℝ) (z : ℂ) : ℂ :=
  H ((b:ℂ)+2-z)/(1-z)

def radialQuotient (b : ℝ) (z : ℂ) : ℂ :=
  radialNumerator b z / riemannZeta (2*z)

theorem radialNumerator_eq_mellin (b : ℝ) (hb : 0 ≤ b) (z : ℂ) (hz : z.re < 1) :
    radialNumerator b z = mellin (radialVolume b) (1-z) := by
  have h : 0 < (1-z).re := by simp; linarith
  rw [(radialVolume_mellin b hb (1-z) h).2]
  unfold radialNumerator
  congr 2
  ring

/-- Adjacent numerator sum, with no assumed Mellin recurrence. -/
theorem radialNumerator_adjacent (b : ℝ) (z : ℂ)
    (hs : 0 < ((b:ℂ)+2-z).re) (hz : z ≠ 1) :
    radialNumerator b z + radialNumerator (b+1) z =
      1 / ((1-z)*((b:ℂ)+2-z)*((b:ℂ)+3-z)) := by
  have h := lens_adjacent hs
  unfold radialNumerator
  push_cast
  rw [show (b:ℂ)+1+2-z = (b:ℂ)+2-z+1 by ring, ← add_div, h]
  rw [div_div]
  congr 1
  ring

theorem radialQuotient_adjacent (b : ℝ) (z : ℂ)
    (hs : 0 < ((b:ℂ)+2-z).re) (hz : z ≠ 1) :
    radialQuotient b z + radialQuotient (b+1) z =
      1 / ((1-z)*((b:ℂ)+2-z)*((b:ℂ)+3-z)*riemannZeta (2*z)) := by
  unfold radialQuotient
  rw [← add_div, radialNumerator_adjacent b z hs hz, div_div]

end
end M15V641.Chapter19.Analysis


/-! M15 v641, Chapter 19: the Agnesi transform, using the actual change of
variables in the beta integral, not a closed-form definition. -/
open Complex Set MeasureTheory
namespace M15V641.Chapter19.Agnesi
noncomputable section
set_option maxHeartbeats 1000000

def agnesi (u : ℝ) : ℂ := 1/(1+(u:ℂ))

def subst (t : ℝ) : ℝ := t/(1-t)

theorem subst_image : subst '' Ioo (0:ℝ) 1 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact div_pos ht.1 (by linarith [ht.2])
  · intro hu
    change 0 < u at hu
    refine ⟨u/(1+u), ⟨div_pos hu (by linarith), (div_lt_one (by linarith : 0 < 1+u)).2 (by linarith)⟩, ?_⟩
    unfold subst
    have h : 1+u ≠ 0 := by linarith
    have h' : 1-u/(1+u) = 1/(1+u) := by field_simp
    rw [h']
    field_simp

theorem subst_inj : InjOn subst (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  unfold subst at h
  have hx' : 1-x ≠ 0 := by linarith [hx.2]
  have hy' : 1-y ≠ 0 := by linarith [hy.2]
  have he := (div_eq_div_iff hx' hy').1 h
  nlinarith

theorem subst_deriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt subst (1/(1-t)^2) (Ioo (0:ℝ) 1) t := by
  have h : 1-t ≠ 0 := by linarith [ht.2]
  have hd := (hasDerivAt_id t).div ((hasDerivAt_const t 1).sub (hasDerivAt_id t)) h
  convert hd.hasDerivWithinAt using 1
  simp [id]

theorem beta_pointwise (s : ℂ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    |1/(1-t)^2| • ((subst t:ℂ)^(s-1) • agnesi (subst t)) =
      (t:ℂ)^(s-1) * (1-(t:ℂ))^((1-s)-1) := by
  have ht0 : 0 < t := ht.1
  have hd : 0 < 1-t := by linarith [ht.2]
  have hn : (1-(t:ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; exact ne_of_gt hd
  have harg : ((1-(t:ℂ))).arg ≠ Real.pi := by
    rw [← ofReal_one, ← ofReal_sub, arg_ofReal_of_nonneg hd.le]
    exact ne_of_lt Real.pi_pos
  rw [abs_of_pos (by positivity : 0 < 1/(1-t)^2), Complex.real_smul, smul_eq_mul,
    agnesi, subst]
  push_cast
  rw [show (t:ℂ)/(1-(t:ℂ)) = (t:ℂ)*((1-t:ℝ)⁻¹:ℝ) by push_cast; rfl,
    mul_cpow_ofReal_nonneg ht0.le (inv_nonneg.mpr hd.le), ofReal_inv, ofReal_sub, ofReal_one,
    inv_cpow _ _ harg, ← cpow_neg,
    show (1:ℂ)+(t:ℂ)*(1-(t:ℂ))⁻¹ = 1/(1-(t:ℂ)) by field_simp,
    one_div_one_div]
  rw [show - (s-1) = (1-s) by ring, show (1-s)-1 = -s by ring]
  have hc : (1-(t:ℂ))^(1-s) = (1-(t:ℂ)) * (1-(t:ℂ))^(-s) := by
    rw [show (1-s) = 1+(-s) by ring, cpow_add _ _ hn, cpow_one]
  rw [hc]
  field_simp <;> ring

/-- Full equality with convergence, via the beta integral and reflection. -/
theorem agnesi_mellin {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin agnesi s (Real.pi / Complex.sin (Real.pi*s)) := by
  have h1 : 0 < (1-s).re := by simp; linarith
  have hb := betaIntegral_convergent hs h1
  have hb' : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1)*(1-(t:ℂ))^((1-s)-1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hb |>.mono_set Ioo_subset_Ioc_self
  constructor
  · unfold MellinConvergent
    rw [← subst_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo subst_deriv subst_inj]
    exact (integrableOn_congr_fun (fun t ht => beta_pointwise s t ht) measurableSet_Ioo).2 hb'
  · unfold mellin
    rw [← subst_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo subst_deriv subst_inj]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => beta_pointwise s t ht),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    change betaIntegral s (1-s) = _
    have h := Gamma_mul_Gamma_eq_betaIntegral hs h1
    rw [show s+(1-s) = 1 by ring, Gamma_one, one_mul, Gamma_mul_Gamma_one_sub] at h
    exact h.symm

theorem agnesi_mellin_nonzero {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    mellin agnesi s ≠ 0 := by
  rw [(agnesi_mellin hs hs').2]
  apply div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  intro hz
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.1 hz
  have hh := congrArg Complex.re hk
  simp [mul_re] at hh
  have hpi := Real.pi_pos
  have hk0 : 0 < (k:ℝ) := by nlinarith
  have hk1 : (k:ℝ) < 1 := by nlinarith
  have h0 : 0 < k := by exact_mod_cast hk0
  have h1 : k < 1 := by exact_mod_cast hk1
  omega

end
end M15V641.Chapter19.Agnesi


/-! Absolute Fubini theorem for positive dilations, then specialization to the
Möbius Dirichlet coefficients at 2z. -/
open Complex Set MeasureTheory
open scoped ArithmeticFunction
namespace M15V641.Chapter19.Riesz
noncomputable section
set_option maxHeartbeats 500000

def coeff (z : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun k => ((ArithmeticFunction.moebius k : ℤ):ℂ)) (2*z) n

def scale (n : ℕ) : ℝ := (((max 1 n:ℕ):ℝ)^2)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

/-- Each positive dilation is normalized by its Jacobian. -/
def scaled (g : ℝ → ℂ) (a : ℝ) (x : ℝ) : ℂ :=
  (a:ℂ) * g (a*x)

theorem scaled_integrable {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0))
    {a : ℝ} (ha : 0 < a) : IntegrableOn (scaled g a) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff g 0 ha).2 (by simpa using hg)
  exact hi.const_mul (a:ℂ)

theorem scaled_integral (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), scaled g a x) = ∫ x in Ioi (0:ℝ), g x := by
  unfold scaled
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 ha, mul_zero,
    Complex.real_smul, ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (ofReal_ne_zero.2 ha.ne'), one_mul]

theorem scaled_norm_integral (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), ‖scaled g a x‖) = ∫ x in Ioi (0:ℝ), ‖g x‖ := by
  simp only [scaled, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => ‖g x‖) 0 ha, mul_zero,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Absolute convergence justifies exchanging an arbitrary summable weighted
family of normalized positive dilations with its integral. -/
theorem dilation_fubini (g : ℝ → ℂ) (hg : IntegrableOn g (Ioi 0))
    (c : ℕ → ℂ) (hc : Summable c) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    (∫ x in Ioi (0:ℝ), ∑' n, c n * scaled g (a n) x) =
      (∑' n, c n) * (∫ x in Ioi (0:ℝ), g x) := by
  have hI (n : ℕ) : IntegrableOn (fun x => c n * scaled g (a n) x) (Ioi 0) :=
    (scaled_integrable hg (ha n)).const_mul (c n)
  have hS : Summable (fun n => ∫ x in Ioi (0:ℝ), ‖c n * scaled g (a n) x‖) := by
    have h := (summable_norm_iff.2 hc).mul_right (∫ x in Ioi (0:ℝ), ‖g x‖)
    apply h.congr
    intro n
    simp only [norm_mul, integral_const_mul, scaled_norm_integral g (ha n)]
  rw [← integral_tsum_of_summable_integral_norm hI hS]
  simp_rw [integral_const_mul, scaled_integral g (ha _)]
  rw [tsum_mul_right]

theorem coeff_summable {z : ℂ} (hz : 1/2 < z.re) : Summable (coeff z) := by
  have h : 1 < (2*z).re := by simp [mul_re]; linarith
  exact ArithmeticFunction.LSeriesSummable_moebius_iff.2 h

theorem coeff_tsum {z : ℂ} (hz : 1/2 < z.re) :
    (∑' n, coeff z n) = 1/riemannZeta (2*z) := by
  have h : 1 < (2*z).re := by simp [mul_re]; linarith
  have hm := LSeries_one_mul_Lseries_moebius h
  rw [LSeries_one_eq_riemannZeta h] at hm
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h)).2
  simpa [coeff, LSeries, mul_comm] using hm

/-- The integrated Möbius dilation sum is exactly the Mellin factor divided by
zeta. Here the integrand is already in normalized-Jacobian form. -/
theorem riesz_normalized {h : ℝ → ℂ} {z : ℂ} (hz : 1/2 < z.re)
    (hh : MellinConvergent h (1-z)) :
    (∫ x in Ioi (0:ℝ), ∑' n, coeff z n *
      scaled (fun u => (u:ℂ)^(-z) * h u) (scale n) x) =
    mellin h (1-z) / riemannZeta (2*z) := by
  have h₁ : IntegrableOn (fun u : ℝ => (u:ℂ)^(-z) * h u) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul, show 1-z-1 = -z by ring] using hh
  rw [dilation_fubini _ h₁ (coeff z) (coeff_summable hz) scale scale_pos, coeff_tsum hz]
  simp only [mellin, smul_eq_mul, show 1-z-1 = -z by ring]
  ring

/-- The actual unnormalized Riesz series in the manuscript. -/
def riesz (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x:ℂ) * ∑' n : ℕ, if n = 0 then 0 else
    ((ArithmeticFunction.moebius n : ℤ):ℂ)/(n:ℂ)^2 * h (x/(n:ℝ)^2)

theorem riesz_integrand_term (h : ℝ → ℂ) (z : ℂ) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    coeff z n * scaled (fun u => (u:ℂ)^(-z) * h u) (scale n) x =
      (x:ℂ)^(-z) * (if n = 0 then 0 else
        ((ArithmeticFunction.moebius n : ℤ):ℂ)/(n:ℂ)^2 * h (x/(n:ℝ)^2)) := by
  by_cases hn : n = 0
  · simp [hn, coeff]
  · rw [if_neg hn]
    have hnr : 0 < (n:ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hN : (max 1 n:ℕ) = n := max_eq_right (Nat.pos_of_ne_zero hn)
    have hs : scale n = ((n:ℝ)^2)⁻¹ := by simp [scale,hN]
    have hxa : (scale n)*x = x/(n:ℝ)^2 := by rw [hs,div_eq_mul_inv,mul_comm]
    unfold scaled
    dsimp only
    have hp : ((scale n * x:ℝ):ℂ)^(-z) =
        (scale n:ℂ)^(-z) * (x:ℂ)^(-z) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg (scale_pos n).le hx.le]
    rw [hp, hxa, hs, ofReal_inv, ofReal_pow, ofReal_natCast, coeff, LSeries.term_of_ne_zero hn]
    have harg : ((n:ℂ)^2).arg ≠ Real.pi := by
      rw [← ofReal_natCast, ← ofReal_pow, arg_ofReal_of_nonneg (by positivity)]
      exact ne_of_lt Real.pi_pos
    rw [inv_cpow _ _ harg, cpow_neg, inv_inv,
      show (n:ℂ)^(2*z) = ((n:ℂ)^2)^z by
        simpa using (Complex.natCast_cpow_natCast_mul n 2 z)]
    field_simp [hnc, show ((n:ℂ)^2)^z ≠ 0 from fun h => (pow_ne_zero 2 hnc) (((cpow_eq_zero_iff _ _).1 h).1)]
    <;> ring

/-- The pointwise change from the normalized series is valid on the positive ray. -/
theorem riesz_integrand (h : ℝ → ℂ) (z : ℂ) (x : ℝ) (hx : 0 < x) :
    (∑' n, coeff z n * scaled (fun u => (u:ℂ)^(-z) * h u) (scale n) x) =
      (x:ℂ)^(-z-1) * riesz h x := by
  simp_rw [riesz_integrand_term h z x hx, tsum_mul_left]
  unfold riesz
  rw [show -z-1 = -z+(-1) by ring, cpow_add _ _ (ofReal_ne_zero.2 hx.ne'), cpow_neg_one]
  field_simp [ofReal_ne_zero.2 hx.ne'] <;> ring

theorem riesz_mellin_factor {h : ℝ → ℂ} {z : ℂ} (hz : 1/2 < z.re)
    (hh : MellinConvergent h (1-z)) :
    (∫ x in Ioi (0:ℝ), (x:ℂ)^(-z-1) * riesz h x) =
      mellin h (1-z)/riemannZeta (2*z) := by
  rw [← riesz_normalized hz hh]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => (riesz_integrand h z x hx).symm)


end
end M15V641.Chapter19.Riesz


/-! M15 v641, Chapter 19: transfer of zeta zero orders and Laurent leading
coefficients for analytic Mellin numerators. Analyticity/nonvanishing of the
particular numerators are separate obligations. -/
open Complex Set Filter
open scoped Topology
namespace M15V641.Chapter19.Laurent
noncomputable section

theorem zeta_analytic {ρ : ℂ} (hρ : ρ ≠ 1) : AnalyticAt ℂ riemannZeta ρ := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton (show ρ ∈ ({1}:Set ℂ)ᶜ from hρ)] with w hw
  exact differentiableAt_riemannZeta hw

def quotient (N : ℂ → ℂ) (z : ℂ) : ℂ := N z / riemannZeta (2*z)

/-- Pull back the actual zeta germ by the doubling map. -/
theorem zeta_doubling_factor {ρ : ℂ} (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B ρ ∧ B ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝 (ρ/2), riemannZeta (2*z) = (z-ρ/2)^m * (2^m * B (2*z)) := by
  obtain ⟨B, hB, hB0, he⟩ := (zeta_analytic hρ).order_eq_nat_iff.1 hm
  refine ⟨B, hB, hB0, ?_⟩
  have hc : Tendsto (fun z : ℂ => 2*z) (𝓝 (ρ/2)) (𝓝 ρ) := by
    have h : ContinuousAt (fun z : ℂ => 2*z) (ρ/2) := by fun_prop
    change Tendsto _ _ (𝓝 ((fun z : ℂ => 2*z) (ρ/2))) at h
    simpa only [show (2:ℂ)*(ρ/2)=ρ by ring] using h
  filter_upwards [hc.eventually he] with z hz
  rw [hz, smul_eq_mul, show 2*z-ρ = 2*(z-ρ/2) by ring, mul_pow]
  ring

/-- Exact local order of the reciprocal-zeta quotient, for any nonzero analytic numerator. -/
theorem quotient_order {ρ : ℂ} (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) {N : ℂ → ℂ}
    (hN : AnalyticAt ℂ N (ρ/2)) (hN0 : N (ρ/2) ≠ 0) :
    ∃ hq : MeromorphicAt (quotient N) (ρ/2), hq.order = (-(m:ℤ) : ℤ) := by
  obtain ⟨B, hB, hB0, he⟩ := zeta_doubling_factor hρ m hm
  have hlin : AnalyticAt ℂ (fun z : ℂ => 2*z) (ρ/2) := by fun_prop
  have hza : AnalyticAt ℂ (fun z : ℂ => riemannZeta (2*z)) (ρ/2) := by
    apply AnalyticAt.comp (f := fun z : ℂ => 2*z)
    · convert zeta_analytic hρ using 1 <;> ring
    · exact hlin
  have hB' : AnalyticAt ℂ (fun z : ℂ => B (2*z)) (ρ/2) := by
    apply AnalyticAt.comp (f := fun z : ℂ => 2*z)
    · convert hB using 1 <;> ring
    · exact hlin
  let D : ℂ → ℂ := fun z => 2^m * B (2*z)
  have hD : AnalyticAt ℂ D (ρ/2) := analyticAt_const.mul hB'
  have hD0 : D (ρ/2) ≠ 0 := by
    dsimp [D]
    rw [show (2:ℂ)*(ρ/2) = ρ by ring]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hB0
  have hq : MeromorphicAt (quotient N) (ρ/2) := hN.meromorphicAt.div hza.meromorphicAt
  refine ⟨hq, hq.order_eq_int_iff.2 ⟨fun z => N z / D z, hN.div hD hD0, div_ne_zero hN0 hD0, ?_⟩⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  simp only [quotient, hz, D, zpow_neg, zpow_natCast, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Taylor coefficient at a zero of arbitrary finite order, identified with the
actual iterated derivative of the Riemann zeta function. -/
theorem zeta_taylor_factor {ρ : ℂ} (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B ρ ∧ B ρ ≠ 0 ∧
      B ρ = iteratedDeriv m riemannZeta ρ / (m.factorial:ℂ) ∧
      ∀ᶠ w in 𝓝 ρ, riemannZeta w = (w-ρ)^m * B w := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n riemannZeta ρ / (n.factorial:ℂ))
  have hp : HasFPowerSeriesAt riemannZeta p ρ := (zeta_analytic hρ).hasFPowerSeriesAt
  have hp0 : p ≠ 0 := by
    intro he
    have ht := (zeta_analytic hρ).order_eq_top_iff.2 (hp.locally_zero_iff.2 he)
    rw [hm] at ht
    exact WithTop.coe_ne_top ht
  have he : (zeta_analytic hρ).order = p.order :=
    (zeta_analytic hρ).order_eq_nat_iff.2
      ⟨_, (hp.has_fpower_series_iterate_dslope_fslope p.order).analyticAt,
        hp.iterate_dslope_fslope_ne_zero hp0, hp.eq_pow_order_mul_iterate_dslope⟩
  have hpm : p.order = m := by exact_mod_cast he.symm.trans hm
  let B := (Function.swap dslope ρ)^[p.order] riemannZeta
  have hB := hp.has_fpower_series_iterate_dslope_fslope p.order
  refine ⟨B, hB.analyticAt, hp.iterate_dslope_fslope_ne_zero hp0, ?_, ?_⟩
  · change (Function.swap dslope ρ)^[p.order] riemannZeta ρ = _
    rw [← hB.coeff_zero 1]
    change ((FormalMultilinearSeries.fslope^[p.order]) p).coeff 0 = _
    rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add, hpm]
    simp [p]
  · simpa only [B, hpm, smul_eq_mul] using hp.eq_pow_order_mul_iterate_dslope

/-- The leading Laurent coefficient, represented by its punctured-neighborhood limit. -/
theorem quotient_leading {ρ : ℂ} (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) {N : ℂ → ℂ}
    (hN : ContinuousAt N (ρ/2)) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B ρ ∧ B ρ ≠ 0 ∧
      (∀ᶠ w in 𝓝 ρ, riemannZeta w = (w-ρ)^m * B w) ∧
      B ρ = iteratedDeriv m riemannZeta ρ / (m.factorial:ℂ) ∧
      Tendsto (fun z => (z-ρ/2)^m * quotient N z) (𝓝[≠] (ρ/2))
        (𝓝 (N (ρ/2)/(2^m * B ρ))) := by
  obtain ⟨B, hB, hB0, hcoeff, he⟩ := zeta_taylor_factor hρ m hm
  have hc : Tendsto (fun z : ℂ => 2*z) (𝓝 (ρ/2)) (𝓝 ρ) := by
    have h : ContinuousAt (fun z : ℂ => 2*z) (ρ/2) := by fun_prop
    change Tendsto _ _ (𝓝 ((fun z : ℂ => 2*z) (ρ/2))) at h
    simpa only [show (2:ℂ)*(ρ/2)=ρ by ring] using h
  have hD : Tendsto (fun z : ℂ => (2:ℂ)^m * B (2*z)) (𝓝 (ρ/2)) (𝓝 (2^m*B ρ)) :=
    tendsto_const_nhds.mul (hB.continuousAt.tendsto.comp hc)
  have ht := (hN.tendsto.div hD (mul_ne_zero (pow_ne_zero _ (by norm_num)) hB0)).mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (ρ/2) ≤ 𝓝 (ρ/2))
  refine ⟨B, hB, hB0, he, hcoeff, ht.congr' ?_⟩
  · filter_upwards [(hc.eventually he).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (a := ρ/2) (s := ({ρ/2}:Set ℂ)ᶜ)] with z hz hz0
    have hz1 : z-ρ/2 ≠ 0 := sub_ne_zero.mpr hz0
    simp only [quotient, hz, smul_eq_mul, show 2*z-ρ = 2*(z-ρ/2) by ring, mul_pow]
    rw [show (2:ℂ)^m*(z-ρ/2)^m*B (2*z) = (z-ρ/2)^m*(2^m*B (2*z)) by ring]
    change N z / (2^m * B (2*z)) =
      (z-ρ/2)^m * (N z / ((z-ρ/2)^m*(2^m * B (2*z))))
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero m hz1)]


theorem quotient_leading_derivative {ρ : ℂ} (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) {N : ℂ → ℂ} (hN : ContinuousAt N (ρ/2)) :
    iteratedDeriv m riemannZeta ρ ≠ 0 ∧
    Tendsto (fun z => (z-ρ/2)^m * quotient N z) (𝓝[≠] (ρ/2))
      (𝓝 (N (ρ/2)/(2^m * (iteratedDeriv m riemannZeta ρ / (m.factorial:ℂ))))) := by
  obtain ⟨B, _, hB0, _, hcoeff, ht⟩ := quotient_leading hρ m hm hN
  rw [hcoeff] at hB0 ht
  exact ⟨fun h => hB0 (by simp [h]), ht⟩

/-- For a simple zero the Laurent numerator is divided by the actual zeta derivative. -/
theorem quotient_simple_residue {ρ : ℂ} (hρ : ρ ≠ 1)
    (hm : (zeta_analytic hρ).order = 1) {N : ℂ → ℂ}
    (hN : ContinuousAt N (ρ/2)) :
    deriv riemannZeta ρ ≠ 0 ∧
    Tendsto (fun z => (z-ρ/2) * quotient N z) (𝓝[≠] (ρ/2))
      (𝓝 (N (ρ/2)/(2*deriv riemannZeta ρ))) := by
  obtain ⟨B, hB, hB0, he, _, ht⟩ := quotient_leading hρ 1 hm hN
  have hd : HasDerivAt (fun w => (w-ρ)*B w) (B ρ) ρ := by
    have h := ((hasDerivAt_id ρ).sub_const ρ).mul hB.differentiableAt.hasDerivAt
    simpa using h
  have hd' : HasDerivAt riemannZeta (B ρ) ρ :=
    hd.congr_of_eventuallyEq (by simpa only [pow_one] using he)
  rw [hd'.deriv]
  exact ⟨hB0, by simpa only [pow_one] using ht⟩

/-- Leading coefficients of adjacent quotients add to the coefficient of their sum.
    This uses actual Laurent limits, not an assumed symbolic coefficient relation. -/
theorem adjacent_leading {ρ : ℂ} (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) (N₀ N₁ : ℂ → ℂ)
    (h₀ : ContinuousAt N₀ (ρ/2)) (h₁ : ContinuousAt N₁ (ρ/2)) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun z => (z-ρ/2)^m * (quotient N₀ z + quotient N₁ z))
        (𝓝[≠] (ρ/2)) (𝓝 ((N₀ (ρ/2)+N₁ (ρ/2))/c)) := by
  have hN : ContinuousAt (fun z => N₀ z+N₁ z) (ρ/2) := h₀.add h₁
  obtain ⟨B, _, hB0, _, _, ht⟩ := quotient_leading hρ m hm hN
  refine ⟨2^m*B ρ, mul_ne_zero (pow_ne_zero _ (by norm_num)) hB0, ?_⟩
  simpa only [quotient, add_div] using ht


end
end M15V641.Chapter19.Laurent


/-! Chapter 19: theta duplication via the two parity cosets of the square lattice. -/
open Complex
namespace M15V641.Chapter19.Modular
noncomputable section
set_option maxHeartbeats 1000000

def thetaTerm (a τ : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (Real.pi * I * ((n:ℂ)+a)^2 * τ)

def theta (a τ : ℂ) : ℂ := ∑' n : ℤ, thetaTerm a τ n

theorem theta_zero (τ : ℂ) : theta 0 τ = jacobiTheta τ := by
  simp [theta, thetaTerm, jacobiTheta]

theorem theta_summable (a τ : ℂ) (hτ : 0 < τ.im) :
    Summable (thetaTerm a τ) := by
  have h := (hasSum_jacobiTheta₂_term (a*τ) hτ).summable
  convert h.mul_left (Complex.exp (Real.pi*I*a^2*τ)) using 1
  funext n
  rw [thetaTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

/-- The parity splitting is a bijection of the entire integer lattice. -/
def parityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1+p.2,p.1-p.2))
                    (fun p => (p.1+p.2+1,p.1-p.2))
  invFun := fun p => if (p.1+p.2)%2 = 0
    then Sum.inl ((p.1+p.2)/2,(p.1-p.2)/2)
    else Sum.inr ((p.1+p.2)/2,(p.1-p.2)/2)
  left_inv := by
    rintro (⟨a,b⟩|⟨a,b⟩)
    · change (if (a+b+(a-b))%2 = 0 then Sum.inl ((a+b+(a-b))/2,(a+b-(a-b))/2)
        else Sum.inr ((a+b+(a-b))/2,(a+b-(a-b))/2)) = Sum.inl (a,b)
      have h : (a+b+(a-b))%2 = 0 := by omega
      simp only [h, if_true, Sum.inl.injEq, Prod.mk.injEq]
      omega
    · change (if (a+b+1+(a-b))%2 = 0 then Sum.inl ((a+b+1+(a-b))/2,(a+b+1-(a-b))/2)
        else Sum.inr ((a+b+1+(a-b))/2,(a+b+1-(a-b))/2)) = Sum.inr (a,b)
      have h : (a+b+1+(a-b))%2 ≠ 0 := by omega
      simp only [h, if_false, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv := by
    rintro ⟨a,b⟩
    change Sum.elim _ _ (if (a+b)%2 = 0 then Sum.inl _ else Sum.inr _) = (a,b)
    split <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] <;> omega

theorem theta_square (a τ : ℂ) (hτ : 0 < τ.im) :
    theta a τ ^ 2 = ∑' p : ℤ × ℤ, thetaTerm a τ p.1 * thetaTerm a τ p.2 := by
  rw [theta, pow_two]
  exact tsum_mul_tsum_of_summable_norm
    (summable_norm_iff.2 (theta_summable a τ hτ))
    (summable_norm_iff.2 (theta_summable a τ hτ))

/-- Actual Jacobi theta constants: the first half-argument identity. -/
theorem theta3_duplication (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta (τ/2)^2 = jacobiTheta τ^2 + theta (1/2) τ^2 := by
  have hhalf : 0 < (τ/2).im := by
    rw [div_im]; norm_num; linarith
  rw [← theta_zero, ← theta_zero, theta_square 0 (τ/2) hhalf,
    theta_square 0 τ hτ, theta_square (1/2) τ hτ]
  let f : ℤ × ℤ → ℂ := fun p => thetaTerm 0 (τ/2) p.1 * thetaTerm 0 (τ/2) p.2
  have he : ∀ p : ℤ × ℤ, f (parityEquiv (Sum.inl p)) =
      thetaTerm 0 τ p.1 * thetaTerm 0 τ p.2 := by
    rintro ⟨a,b⟩
    change thetaTerm 0 (τ/2) (a+b) * thetaTerm 0 (τ/2) (a-b) = _
    simp only [thetaTerm, Int.cast_add, Int.cast_sub, ← Complex.exp_add]
    congr 1
    ring
  have ho : ∀ p : ℤ × ℤ, f (parityEquiv (Sum.inr p)) =
      thetaTerm (1/2) τ p.1 * thetaTerm (1/2) τ p.2 := by
    rintro ⟨a,b⟩
    change thetaTerm 0 (τ/2) (a+b+1) * thetaTerm 0 (τ/2) (a-b) = _
    simp only [thetaTerm, Int.cast_add, Int.cast_sub, Int.cast_one, ← Complex.exp_add]
    congr 1
    ring
  have hE : Summable (fun p : ℤ × ℤ => thetaTerm 0 τ p.1 * thetaTerm 0 τ p.2) :=
    summable_mul_of_summable_norm (summable_norm_iff.2 (theta_summable 0 τ hτ))
      (summable_norm_iff.2 (theta_summable 0 τ hτ))
  have hO : Summable (fun p : ℤ × ℤ => thetaTerm (1/2) τ p.1 * thetaTerm (1/2) τ p.2) :=
    summable_mul_of_summable_norm (summable_norm_iff.2 (theta_summable (1/2) τ hτ))
      (summable_norm_iff.2 (theta_summable (1/2) τ hτ))
  change ∑' p, f p = _
  rw [← parityEquiv.tsum_eq f]
  have hE' : Summable ((f ∘ parityEquiv) ∘ Sum.inl) := by
    exact hE.congr (fun p => (he p).symm)
  have hO' : Summable ((f ∘ parityEquiv) ∘ Sum.inr) := by
    exact hO.congr (fun p => (ho p).symm)
  exact (Summable.tsum_sum hE' hO').trans (congrArg₂ (· + ·) (tsum_congr he) (tsum_congr ho))

/-- Theta2 expressed using Mathlib's two-variable theta function. -/
theorem theta_shift (a τ : ℂ) :
    theta a τ = Complex.exp (Real.pi * I * a^2 * τ) * jacobiTheta₂ (a*τ) τ := by
  rw [theta, jacobiTheta₂, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [thetaTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

theorem theta2_two_add (τ : ℂ) :
    theta (1/2) (τ+2) = Complex.exp (Real.pi * I / 2) * theta (1/2) τ := by
  rw [theta, theta, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have h := Complex.exp_int_mul_two_pi_mul_I (n^2+n)
  simp only [Int.cast_add, Int.cast_pow] at h
  rw [thetaTerm, thetaTerm, show (Real.pi:ℂ)*I*((n:ℂ)+1/2)^2*(τ+2) =
    (Real.pi:ℂ)*I/2 + ((n:ℂ)^2+n)*(2*Real.pi*I) + Real.pi*I*((n:ℂ)+1/2)^2*τ by ring,
    Complex.exp_add, Complex.exp_add, h, mul_one]

theorem theta2_two_add_square (τ : ℂ) :
    theta (1/2) (τ+2)^2 = -(theta (1/2) τ)^2 := by
  rw [theta2_two_add, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, show (2:ℂ)*(Real.pi*I/2) = Real.pi*I by ring,
    Complex.exp_pi_mul_I]
  ring

def theta4 (τ : ℂ) : ℂ := jacobiTheta (τ+1)

/-- The second half-argument identity, with theta4 represented by theta3(τ+1). -/
theorem theta4_duplication (τ : ℂ) (hτ : 0 < τ.im) :
    theta4 (τ/2)^2 = jacobiTheta τ^2 - theta (1/2) τ^2 := by
  have hh : 0 < (τ+2).im := by simpa using hτ
  have h := theta3_duplication (τ+2) hh
  rw [show (τ+2)/2 = τ/2+1 by ring, add_comm τ 2, jacobiTheta_two_add,
    add_comm 2 τ, theta2_two_add_square, ← sub_eq_add_neg] at h
  exact h

/-- The alternating theta constant as Mathlib's theta function at z=1/2. -/
theorem theta4_as_two_variable (τ : ℂ) :
    theta4 τ = jacobiTheta₂ (1/2) τ := by
  unfold theta4 jacobiTheta jacobiTheta₂
  apply tsum_congr
  intro n
  have hpar : (n*(n-1))%2 = 0 := by
    rw [Int.mul_emod, Int.sub_emod]
    have h : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases h with h|h <;> simp [h]
  have h : n*(n-1) = 2*(n*(n-1)/2) := by omega
  have hh : (n:ℂ)*((n:ℂ)-1) = 2*((n*(n-1)/2:ℤ):ℂ) := by exact_mod_cast h
  rw [jacobiTheta₂_term,
    show (Real.pi:ℂ)*I*(n:ℂ)^2*(τ+1) =
      (2*Real.pi*I*(n:ℂ)*(1/2)+Real.pi*I*(n:ℂ)^2*τ) +
        (Real.pi*I*((n:ℂ)*((n:ℂ)-1))) by ring,
    Complex.exp_add, hh, show (Real.pi:ℂ)*I*(2*((n*(n-1)/2:ℤ):ℂ)) =
      ((n*(n-1)/2:ℤ):ℂ)*(2*Real.pi*I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The two theta constants transform with a common multiplier under inversion. -/
theorem theta2_inversion (τ : ℂ) (hτ : τ ≠ 0) :
    theta (1/2) (-1/τ) = (-I*τ)^(1/2:ℂ) * theta4 τ := by
  have hfac : (-I*τ)^(1/2:ℂ) ≠ 0 := by
    exact fun h => (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ) (((cpow_eq_zero_iff _ _).1 h).1)
  rw [theta_shift, theta4_as_two_variable,
    jacobiTheta₂_functional_equation (1/2) τ,
    show (1/2:ℂ)*(-1/τ) = -(1/2/τ) by ring,
    jacobiTheta₂_neg_left]
  rw [show (Real.pi:ℂ)*I*(1/2)^2*(-1/τ) =
      -Real.pi*I*(1/2)^2/τ by ring]
  field_simp

theorem theta3_inversion (τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta (-1/τ) = (-I*τ)^(1/2:ℂ) * jacobiTheta τ := by
  let t : UpperHalfPlane := ⟨τ,hτ⟩
  have h := jacobiTheta_S_smul t
  rw [UpperHalfPlane.modular_S_smul] at h
  simpa [t, one_div, neg_div] using h

def lambda (τ : ℂ) : ℂ := theta (1/2) τ^4 / jacobiTheta τ^4

/-- The actual Fricke theta-quotient formula; nonzero denominators are explicit. -/
theorem fricke_lambda (τ : ℂ) (hτ : 0 < τ.im) (h3 : jacobiTheta τ ≠ 0)
    (hhalf : jacobiTheta (τ/2) ≠ 0) :
    lambda (-2/τ) = ((1-theta (1/2) τ^2/jacobiTheta τ^2)/
      (1+theta (1/2) τ^2/jacobiTheta τ^2))^2 := by
  have ht : τ ≠ 0 := by intro h; simp [h] at hτ
  have hh : τ/2 ≠ 0 := div_ne_zero ht (by norm_num)
  have hi : 0 < (τ/2).im := by rw [div_im]; norm_num; linarith
  have hfac : (-I*(τ/2))^(1/2:ℂ) ≠ 0 := by
    exact fun h => (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hh) (((cpow_eq_zero_iff _ _).1 h).1)
  have hden : jacobiTheta τ^2 + theta (1/2) τ^2 ≠ 0 := by
    rw [← theta3_duplication τ hτ]
    exact pow_ne_zero 2 hhalf
  unfold lambda
  rw [show -2/τ = -1/(τ/2) by field_simp,
    theta2_inversion (τ/2) hh, theta3_inversion (τ/2) hi, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 4 hfac),
    show theta4 (τ/2)^4 = (theta4 (τ/2)^2)^2 by ring,
    show jacobiTheta (τ/2)^4 = (jacobiTheta (τ/2)^2)^2 by ring,
    theta4_duplication τ hτ, theta3_duplication τ hτ]
  have hplus : 1 + theta (1/2) τ^2/jacobiTheta τ^2 ≠ 0 := by
    rw [show (1:ℂ)+theta (1/2) τ^2/jacobiTheta τ^2 =
      (jacobiTheta τ^2 + theta (1/2) τ^2)/jacobiTheta τ^2 by field_simp [h3]]
    exact div_ne_zero hden (pow_ne_zero 2 h3)
  field_simp [h3,hden,hplus]

/-- Fricke map is an involution, including the actual fixed point on the imaginary axis. -/
theorem fricke_involution (τ : ℂ) : -2/(-2/τ) = τ := by
  by_cases h : τ = 0
  · simp [h]
  · field_simp

theorem fricke_fixed :
    -2/(I*(Real.sqrt 2:ℂ)) = I*(Real.sqrt 2:ℂ) := by
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h : I*(Real.sqrt 2:ℂ) ≠ 0 := by
    apply mul_ne_zero I_ne_zero
    exact ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
  apply (div_eq_iff h).2
  rw [← sq, mul_pow, Complex.I_sq, hs]
  norm_num

/-- Strict positivity of the actual shifted theta series on the imaginary ray. -/
theorem theta_imaginary_positive (a y : ℝ) (hy : 0 < y) :
    ∃ r : ℝ, 0 < r ∧ theta (a:ℂ) (I*(y:ℂ)) = (r:ℂ) := by
  let f : ℤ → ℝ := fun n => Real.exp (-Real.pi*((n:ℝ)+a)^2*y)
  have hEq (n : ℤ) : thetaTerm (a:ℂ) (I*(y:ℂ)) n = (f n:ℂ) := by
    rw [thetaTerm]
    simp only [f, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_intCast]
    congr 1
    linear_combination (Real.pi:ℂ)*((n:ℂ)+a)^2*y*Complex.I_sq
  have hs := theta_summable (a:ℂ) (I*(y:ℂ)) (by simpa [mul_im] using hy)
  have hs' : Summable f := by
    have h := summable_norm_iff.2 hs
    have hn : ∀ n, 0 ≤ f n := fun n => (Real.exp_pos _).le
    simpa only [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _)] using h
  refine ⟨∑' n, f n, ?_, ?_⟩
  · exact lt_of_lt_of_le (Real.exp_pos _) (hs'.le_tsum (0:ℤ) (fun n _ => (Real.exp_pos _).le))
  · rw [theta, Complex.ofReal_tsum]
    exact tsum_congr hEq

theorem lambda_fixed_value :
    lambda (I*(Real.sqrt 2:ℂ)) = (3-2*(Real.sqrt 2:ℂ)) := by
  let y := Real.sqrt 2
  have hy : 0 < y := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨a,ha,hae⟩ := theta_imaginary_positive 0 y hy
  obtain ⟨b,hb,hbe⟩ := theta_imaginary_positive (1/2) y hy
  obtain ⟨c,hc,hce⟩ := theta_imaginary_positive 0 (y/2) (by positivity)
  simp only [Complex.ofReal_zero, theta_zero] at hae hce
  push_cast at hbe hce
  have hhalf : jacobiTheta ((I*(y:ℂ))/2) ≠ 0 := by
    rw [show I*(y:ℂ)/2=I*((y:ℂ)/2) by ring, hce]
    exact ofReal_ne_zero.2 hc.ne'
  have h3 : jacobiTheta (I*(y:ℂ)) ≠ 0 := by rw [hae]; exact ofReal_ne_zero.2 ha.ne'
  have he := fricke_lambda (I*(y:ℂ)) (by simpa [mul_im] using hy) h3 hhalf
  rw [show -2/(I*(y:ℂ)) = I*(y:ℂ) from fricke_fixed, lambda, hae, hbe] at he
  let x : ℝ := b^2/a^2
  have hx : 0 < x := div_pos (pow_pos hb _) (pow_pos ha _)
  have hEq : x^2 = ((1-x)/(1+x))^2 := by
    have hh : (x:ℂ)^2 = ((1-(x:ℂ))/(1+(x:ℂ)))^2 := by
      dsimp [x]; push_cast; convert he using 1 <;> ring
    exact_mod_cast hh
  have hplus : 1+x ≠ 0 := by linarith
  field_simp at hEq
  have hpoly : (x^2+2*x-1)*(x^2+1) = 0 := by nlinarith
  have hxpoly := (mul_eq_zero.1 hpoly).resolve_right (by positivity : x^2+1 ≠ 0)
  have hy2 : y^2 = 2 := Real.sq_sqrt (by norm_num)
  have hxy : x = y-1 := by
    have h : (x+1-y)*(x+1+y) = 0 := by nlinarith
    have h' := (mul_eq_zero.1 h).resolve_right (by positivity : x+1+y ≠ 0)
    linarith
  rw [lambda, hae, hbe]
  have hLambda : ((b:ℂ)^4/(a:ℂ)^4) = (x:ℂ)^2 := by dsimp [x]; push_cast; ring
  rw [hLambda,hxy]
  push_cast
  have hyc : (y:ℂ)^2 = 2 := by exact_mod_cast hy2
  change ((y:ℂ)-1)^2 = 3-2*(y:ℂ)
  linear_combination hyc


def modularJ (τ : ℂ) : ℂ :=
  let l := lambda τ
  256*(1-l+l^2)^3/(l^2*(1-l)^2)

/-- The exact singular value of the modular invariant defined via theta constants. -/
theorem modularJ_fixed : modularJ (I*(Real.sqrt 2:ℂ)) = 8000 := by
  unfold modularJ
  rw [lambda_fixed_value]
  let x := Real.sqrt 2
  have hx : 0 < x := Real.sqrt_pos.2 (by norm_num)
  have hsq : x^2=2 := Real.sq_sqrt (by norm_num)
  have hx1 : 1 < x := by nlinarith
  have hx2 : x < 3/2 := by nlinarith
  have h₀ : (3-2*(x:ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [mul_re] at this
    linarith
  have h₁ : 1-(3-2*(x:ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [mul_re] at this
    linarith
  have hs : (x:ℂ)^2=2 := by exact_mod_cast hsq
  change 256*(1-(3-2*(x:ℂ))+(3-2*(x:ℂ))^2)^3/
    ((3-2*(x:ℂ))^2*(1-(3-2*(x:ℂ)))^2)=8000
  field_simp [h₀,h₁]
  ring_nf
  rw [show (x:ℂ)^3 = 2*(x:ℂ) by linear_combination (x:ℂ)*hs,
      show (x:ℂ)^4=4 by linear_combination ((x:ℂ)^2+2)*hs,
      show (x:ℂ)^5=4*(x:ℂ) by linear_combination ((x:ℂ)^3+2*(x:ℂ))*hs,
      show (x:ℂ)^6=8 by linear_combination ((x:ℂ)^4+2*(x:ℂ)^2+4)*hs,hs]
  ring


end
end M15V641.Chapter19.Modular

namespace M15V641.Chapter19.MomentBridge
open Complex Filter Set
open scoped Topology
open M15V641.Chapter19.Analysis M15V641.Chapter19.Laurent
noncomputable section

theorem radialNumerator_continuous (b : ℝ) (z : ℂ)
    (hs : 0 < ((b:ℂ)+2-z).re) (hz : z ≠ 1) :
    ContinuousAt (radialNumerator b) z := by
  have h := (H_analytic hs).continuousAt
  have h₁ : ContinuousAt (fun w : ℂ => (b:ℂ)+2-w) z := by fun_prop
  have h₂ : ContinuousAt (fun w : ℂ => 1-w) z := by fun_prop
  exact (h.comp h₁).div h₂ (sub_ne_zero.2 hz.symm)

def leading (b : ℝ) (ρ : ℂ) (m : ℕ) : ℂ :=
  radialNumerator b (ρ/2) / (2^m*(iteratedDeriv m riemannZeta ρ/(m.factorial:ℂ)))

def adjacent (b : ℝ) (ρ : ℂ) (m : ℕ) : ℂ :=
  leading b ρ m + leading (b+1) ρ m

theorem radial_leading_actual (b : ℝ) (ρ : ℂ) (m : ℕ)
    (hρ : ρ ≠ 1) (hm : (zeta_analytic hρ).order = m)
    (hs : 0 < ((b:ℂ)+2-ρ/2).re) (hz : ρ/2 ≠ 1) :
    Tendsto (fun z => (z-ρ/2)^m * radialQuotient b z) (𝓝[≠] (ρ/2))
      (𝓝 (leading b ρ m)) :=
  (quotient_leading_derivative hρ m hm (radialNumerator_continuous b (ρ/2) hs hz)).2

theorem adjacent_explicit (b : ℝ) (ρ : ℂ) (m : ℕ)
    (hs : 0 < ((b:ℂ)+2-ρ/2).re) (hz : ρ/2 ≠ 1) :
    adjacent b ρ m =
      (m.factorial:ℂ) / (2^m * iteratedDeriv m riemannZeta ρ *
        ((1-ρ/2)*((b:ℂ)+2-ρ/2)*((b:ℂ)+3-ρ/2))) := by
  unfold adjacent leading
  rw [← add_div, radialNumerator_adjacent b (ρ/2) hs hz]
  have hfact : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem adjacent_ratio (b : ℝ) (ρ : ℂ) (m : ℕ)
    (hs : 0 < ((b:ℂ)+2-ρ/2).re) (hz : ρ/2 ≠ 1)
    (hd : iteratedDeriv m riemannZeta ρ ≠ 0) :
    adjacent b ρ m / adjacent (b+1) ρ m =
      ((b:ℂ)+4-ρ/2)/((b:ℂ)+2-ρ/2) := by
  have hs1 : 0 < (((b+1:ℝ):ℂ)+2-ρ/2).re := by push_cast; simp only [sub_re,add_re,ofReal_re,one_re] at *; linarith
  rw [adjacent_explicit b ρ m hs hz, adjacent_explicit (b+1) ρ m hs1 hz]
  push_cast
  have h0 : (1-ρ/2:ℂ) ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : ((b:ℂ)+2-ρ/2) ≠ 0 := by intro h; simp [h] at hs
  have h3 : ((b:ℂ)+3-ρ/2) ≠ 0 := by
    intro h; have h' := congrArg Complex.re h; simp [sub_re,add_re] at h' hs; linarith
  have h4 : ((b:ℂ)+4-ρ/2) ≠ 0 := by
    intro h; have h' := congrArg Complex.re h; simp [sub_re,add_re] at h' hs; linarith
  rw [show (b:ℂ)+1+2-ρ/2=(b:ℂ)+3-ρ/2 by ring,
    show (b:ℂ)+1+3-ρ/2=(b:ℂ)+4-ρ/2 by ring]
  have helper (a b c d k f : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
      (hd : d ≠ 0) (hk : k ≠ 0) (hf : f ≠ 0) :
      (f/(k*(a*b*c)))/(f/(k*(a*c*d))) = d/b := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hk (mul_ne_zero (mul_ne_zero ha hb) hc)) hf) hb).2
    ring
  exact helper _ _ _ _ _ _ h0 h2 h3 h4
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd)
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))

end
end M15V641.Chapter19.MomentBridge

/-! Kernel axiom audit: every local declaration. -/
#print axioms M15V641.Chapter19.Analysis.lens
#print axioms M15V641.Chapter19.Analysis.H
#print axioms M15V641.Chapter19.Analysis.lens_norm_le
#print axioms M15V641.Chapter19.Analysis.lens_measurable
#print axioms M15V641.Chapter19.Analysis.lens_convergent
#print axioms M15V641.Chapter19.Analysis.lens_integrable
#print axioms M15V641.Chapter19.Analysis.H_differentiable
#print axioms M15V641.Chapter19.Analysis.H_analytic
#print axioms M15V641.Chapter19.Analysis.lens_adjacent_pointwise
#print axioms M15V641.Chapter19.Analysis.lens_adjacent
#print axioms M15V641.Chapter19.Analysis.volumeKernel
#print axioms M15V641.Chapter19.Analysis.power_integral
#print axioms M15V641.Chapter19.Analysis.volume_mellin
#print axioms M15V641.Chapter19.Analysis.weightedLens
#print axioms M15V641.Chapter19.Analysis.radialVolume
#print axioms M15V641.Chapter19.Analysis.weightedLens_integrable
#print axioms M15V641.Chapter19.Analysis.radialVolume_mellin
#print axioms M15V641.Chapter19.Analysis.moebius_reciprocal
#print axioms M15V641.Chapter19.Analysis.radialNumerator
#print axioms M15V641.Chapter19.Analysis.radialQuotient
#print axioms M15V641.Chapter19.Analysis.radialNumerator_eq_mellin
#print axioms M15V641.Chapter19.Analysis.radialNumerator_adjacent
#print axioms M15V641.Chapter19.Analysis.radialQuotient_adjacent
#print axioms M15V641.Chapter19.Agnesi.agnesi
#print axioms M15V641.Chapter19.Agnesi.subst
#print axioms M15V641.Chapter19.Agnesi.subst_image
#print axioms M15V641.Chapter19.Agnesi.subst_inj
#print axioms M15V641.Chapter19.Agnesi.subst_deriv
#print axioms M15V641.Chapter19.Agnesi.beta_pointwise
#print axioms M15V641.Chapter19.Agnesi.agnesi_mellin
#print axioms M15V641.Chapter19.Agnesi.agnesi_mellin_nonzero
#print axioms M15V641.Chapter19.Riesz.coeff
#print axioms M15V641.Chapter19.Riesz.scale
#print axioms M15V641.Chapter19.Riesz.scale_pos
#print axioms M15V641.Chapter19.Riesz.scaled
#print axioms M15V641.Chapter19.Riesz.scaled_integrable
#print axioms M15V641.Chapter19.Riesz.scaled_integral
#print axioms M15V641.Chapter19.Riesz.scaled_norm_integral
#print axioms M15V641.Chapter19.Riesz.dilation_fubini
#print axioms M15V641.Chapter19.Riesz.coeff_summable
#print axioms M15V641.Chapter19.Riesz.coeff_tsum
#print axioms M15V641.Chapter19.Riesz.riesz_normalized
#print axioms M15V641.Chapter19.Riesz.riesz
#print axioms M15V641.Chapter19.Riesz.riesz_integrand_term
#print axioms M15V641.Chapter19.Riesz.riesz_integrand
#print axioms M15V641.Chapter19.Riesz.riesz_mellin_factor
#print axioms M15V641.Chapter19.Laurent.zeta_analytic
#print axioms M15V641.Chapter19.Laurent.quotient
#print axioms M15V641.Chapter19.Laurent.zeta_doubling_factor
#print axioms M15V641.Chapter19.Laurent.quotient_order
#print axioms M15V641.Chapter19.Laurent.zeta_taylor_factor
#print axioms M15V641.Chapter19.Laurent.quotient_leading
#print axioms M15V641.Chapter19.Laurent.quotient_leading_derivative
#print axioms M15V641.Chapter19.Laurent.quotient_simple_residue
#print axioms M15V641.Chapter19.Laurent.adjacent_leading
#print axioms M15V641.Chapter19.Modular.thetaTerm
#print axioms M15V641.Chapter19.Modular.theta
#print axioms M15V641.Chapter19.Modular.theta_zero
#print axioms M15V641.Chapter19.Modular.theta_summable
#print axioms M15V641.Chapter19.Modular.parityEquiv
#print axioms M15V641.Chapter19.Modular.theta_square
#print axioms M15V641.Chapter19.Modular.theta3_duplication
#print axioms M15V641.Chapter19.Modular.theta_shift
#print axioms M15V641.Chapter19.Modular.theta2_two_add
#print axioms M15V641.Chapter19.Modular.theta2_two_add_square
#print axioms M15V641.Chapter19.Modular.theta4
#print axioms M15V641.Chapter19.Modular.theta4_duplication
#print axioms M15V641.Chapter19.Modular.theta4_as_two_variable
#print axioms M15V641.Chapter19.Modular.theta2_inversion
#print axioms M15V641.Chapter19.Modular.theta3_inversion
#print axioms M15V641.Chapter19.Modular.lambda
#print axioms M15V641.Chapter19.Modular.fricke_lambda
#print axioms M15V641.Chapter19.Modular.fricke_involution
#print axioms M15V641.Chapter19.Modular.fricke_fixed
#print axioms M15V641.Chapter19.Modular.theta_imaginary_positive
#print axioms M15V641.Chapter19.Modular.lambda_fixed_value
#print axioms M15V641.Chapter19.Modular.modularJ
#print axioms M15V641.Chapter19.Modular.modularJ_fixed
#print axioms M15V641.Chapter19.MomentBridge.radialNumerator_continuous
#print axioms M15V641.Chapter19.MomentBridge.leading
#print axioms M15V641.Chapter19.MomentBridge.adjacent
#print axioms M15V641.Chapter19.MomentBridge.radial_leading_actual
#print axioms M15V641.Chapter19.MomentBridge.adjacent_explicit
#print axioms M15V641.Chapter19.MomentBridge.adjacent_ratio
