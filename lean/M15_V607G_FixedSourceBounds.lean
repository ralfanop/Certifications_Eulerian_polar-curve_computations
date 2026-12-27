import M15_V607G_RescaledRay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Bounded fixed source operator even on inputs of at most linear
growth. This permits a uniform comparison at a moving proper distance. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.VolterraCoefficients M15.VolterraRemainder

def fixedSourceIntegrand (s : ℝ) (p : ℝ → ℂ) (v : ℝ) : ℂ :=
  (s:ℂ)^3*Complex.exp ((-2*(v-s):ℝ):ℂ)*(p v/(v:ℂ)^4)

theorem fixedSource_integral {s : ℝ} (hs : 1 ≤ s) (p : ℝ → ℂ) :
    fixedSource p s = ∫ v in Ioi s, fixedSourceIntegrand s p v := by
  unfold fixedSource applyKernel
  have he : (fun v => fixedPhase s v*(fixedDensity v*p v)) =
    (Ioi s).indicator (fun v => Complex.exp ((-2*(v-s):ℝ):ℂ)*(fixedDensity v*p v)) := by
    funext v
    by_cases h : s < v
    · simp [fixedPhase,h,show v ∈ Ioi s from h]
    · simp [fixedPhase,h,show v ∉ Ioi s from h]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi hs),fixedScale_eq hs,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [fixedDensity,fixedScale_eq (hs.trans (show s<v from hv).le)]
  unfold fixedSourceIntegrand
  ring

theorem fixedSource_meas (p : ℝ → ℂ) (hp : StronglyMeasurable p) :
    StronglyMeasurable (fixedSource p) :=
  ((Complex.continuous_ofReal.comp fixedScale_cont).pow 3).stronglyMeasurable.mul
    (applyKernel_meas _ _ _ _ fixedPhase_meas fixedDensity_meas hp)

theorem fixedWeight_norm {v : ℝ} (hv : 1 ≤ v) :
    ‖fixedWeight v‖=v^(-3:ℝ) := by
  have hp := zero_lt_one.trans_le hv
  rw [fixedWeight,fixedScale_eq hv,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  norm_num [Real.rpow_neg hp.le] <;> simpa only [Nat.cast_ofNat] using (Real.rpow_natCast v 3).symm

theorem fixedWeight_mass :
    IntegrableOn fixedWeight (Ioi (1:ℝ)) ∧ (∫ v in Ioi (1:ℝ), ‖fixedWeight v‖)=1/2 := by
  have he : (fun v => ‖fixedWeight v‖) =ᵐ[volume.restrict (Ioi (1:ℝ))]
      fun v => v^(-3:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact fixedWeight_norm (show 1<v from hv).le
  refine ⟨(integrableOn_Ioi_rpow_of_lt (a:=(-3:ℝ)) (by norm_num) zero_lt_one).mono'
    fixedWeight_meas.aestronglyMeasurable (he.mono fun _ h => h.le),?_⟩
  rw [integral_congr_ae he,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem fixedExp_integrable (s : ℝ) : IntegrableOn (fun v => Real.exp (-2*(v-s))) (Ioi s) := by
  have he (v : ℝ) : Real.exp (-2*(v-s)) = Real.exp (2*s)*Real.exp (-2*v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [he] using
    (integrableOn_exp_mul_Ioi (a:=(-2:ℝ)) (by norm_num) s).const_mul (Real.exp (2*s))

theorem fixedExp_mass (s : ℝ) : (∫ v in Ioi s, Real.exp (-2*(v-s)))=1/2 := by
  have he (v : ℝ) : Real.exp (-2*(v-s)) = Real.exp (2*s)*Real.exp (-2*v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he,integral_const_mul,integral_exp_mul_Ioi (a:=(-2:ℝ)) (by norm_num)]
  rw [show -Real.exp (-2*s)/(-2)=Real.exp (-2*s)/2 by ring,← mul_div_assoc,← Real.exp_add,show 2*s + -2*s=0 by ring,Real.exp_zero]

theorem fixedSourceIntegrand_bound {p : ℝ → ℂ} {C s v : ℝ}
    (hC : 0 ≤ C) (hs : 1 ≤ s) (hv : s < v) (hb : ‖p v‖ ≤ C*v) :
    ‖fixedSourceIntegrand s p v‖ ≤ C*Real.exp (-2*(v-s)) := by
  have hs0 := zero_lt_one.trans_le hs
  have hv0 := hs0.trans hv
  rw [fixedSourceIntegrand,norm_mul,norm_mul,norm_pow,norm_div,norm_pow,Complex.norm_exp,
    Complex.ofReal_re,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hs0.le,Real.norm_of_nonneg hv0.le]
  have hpow : s^3 ≤ v^3 := pow_le_pow_left₀ hs0.le hv.le _
  have hdiv : ‖p v‖/v^4 ≤ C*v/v^4 := div_le_div_of_nonneg_right hb (by positivity)
  refine (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans ?_
  -- Remove the positive fourth power before comparison.
  have hE : 0 ≤ Real.exp (-2*(v-s)) := (Real.exp_pos _).le
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < v^4)).mpr
  calc
    _ = (C*(v*Real.exp (-2*(v-s))))*s^3 := by ring
    _ ≤ (C*(v*Real.exp (-2*(v-s))))*v^3 :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (mul_nonneg hv0.le hE))
    _ = _ := by ring

theorem fixedSourceIntegrand_integrable {p : ℝ → ℂ} {C s : ℝ}
    (hp : StronglyMeasurable p) (hC : 0 ≤ C) (hs : 1 ≤ s)
    (hb : ∀ v ≥ 1, ‖p v‖ ≤ C*v) :
    IntegrableOn (fixedSourceIntegrand s p) (Ioi s) := by
  have hm : StronglyMeasurable (fixedSourceIntegrand s p) := by
    unfold fixedSourceIntegrand
    exact (stronglyMeasurable_const.mul
      (show Continuous (fun v : ℝ => Complex.exp ((-2*(v-s):ℝ):ℂ)) by fun_prop).stronglyMeasurable).mul
      (hp.measurable.div ((Complex.continuous_ofReal.pow 4).measurable)).stronglyMeasurable
  refine ((fixedExp_integrable s).const_mul C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact fixedSourceIntegrand_bound hC hs hv (hb v (hs.trans hv.le))

theorem fixedSource_bound {p : ℝ → ℂ} {C : ℝ} (hp : StronglyMeasurable p) (hC : 0 ≤ C)
    (hb : ∀ v ≥ 1, ‖p v‖ ≤ C*v) {s : ℝ} (hs : 1 ≤ s) :
    ‖fixedSource p s‖ ≤ C/2 := by
  rw [fixedSource_integral hs]
  have hi := fixedSourceIntegrand_integrable hp hC hs hb
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ v in Ioi s, C*Real.exp (-2*(v-s)) := by
      apply integral_mono_ae hi.norm ((fixedExp_integrable s).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact fixedSourceIntegrand_bound hC hs hv (hb v (hs.trans hv.le))
    _ = C/2 := by rw [integral_const_mul, fixedExp_mass]; ring

theorem fixedSource_const_mul (p : ℝ → ℂ) (a : ℂ) {s : ℝ} (hs : 1 ≤ s) :
    fixedSource (fun v => a*p v) s = a*fixedSource p s := by
  rw [fixedSource_integral hs,fixedSource_integral hs,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  unfold fixedSourceIntegrand
  ring

theorem fixedSource_difference {p p' : ℝ → ℂ} {C C' ε : ℝ}
    (hp : StronglyMeasurable p) (hp' : StronglyMeasurable p')
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hε : 0 ≤ ε)
    (hb : ∀ v ≥ 1, ‖p v‖ ≤ C*v) (hb' : ∀ v ≥ 1, ‖p' v‖ ≤ C'*v)
    (he : ∀ v ≥ 1, ‖p v-p' v‖ ≤ ε*v) {s : ℝ} (hs : 1 ≤ s) :
    ‖fixedSource p s-fixedSource p' s‖ ≤ ε/2 := by
  have hi := fixedSourceIntegrand_integrable hp hC hs hb
  have hi' := fixedSourceIntegrand_integrable hp' hC' hs hb'
  rw [fixedSource_integral hs,fixedSource_integral hs,← integral_sub hi hi']
  have he' : (fun v => fixedSourceIntegrand s p v-fixedSourceIntegrand s p' v) =
      fixedSourceIntegrand s (fun v => p v-p' v) := by
    funext v
    unfold fixedSourceIntegrand
    ring
  rw [he',← fixedSource_integral hs]
  exact fixedSource_bound (hp.sub hp') hε he hs

end M15.Normalized.ComplexGeometry
