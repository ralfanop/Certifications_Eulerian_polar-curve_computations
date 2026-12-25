import M15_V574B_BreakSeries
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace M15.BrokenStick
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
local notation "halfPi" => (Real.pi/2)

def angleDomain := Ioo (0:ℝ) halfPi
def angleToLine (θ : ℝ) := 2/Real.pi*Real.log (Real.tan θ)
def angleJac (θ : ℝ) := 2/Real.pi/(Real.sin θ*Real.cos θ)
def sechDensity (x : ℝ) := 1/(2*Real.cosh (Real.pi*x/2))

theorem angle_trig_pos {θ : ℝ} (hθ : θ ∈ angleDomain) :
    0 < Real.sin θ ∧ 0 < Real.cos θ := by
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩⟩

theorem angle_deriv (θ : ℝ) (hθ : θ ∈ angleDomain) :
    HasDerivAt angleToLine (angleJac θ) θ := by
  obtain ⟨hs,hc⟩ := angle_trig_pos hθ
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have h := ((Real.hasDerivAt_tan hc.ne').log ht.ne').const_mul (2/Real.pi)
  convert h using 1
  unfold angleJac
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hs.ne',hc.ne',Real.pi_ne_zero]
  <;> ring

theorem angle_inj : InjOn angleToLine angleDomain := by
  intro x hx y hy hxy
  have h := mul_left_cancel₀ (show (2:ℝ)/Real.pi ≠ 0 by positivity) hxy
  apply Real.strictMonoOn_tan.injOn ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
    ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩
  exact (Real.log_injOn_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)
    (Real.tan_pos_of_pos_of_lt_pi_div_two hy.1 hy.2) h)

theorem angle_image : angleToLine '' angleDomain = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨Real.arctan (Real.exp (Real.pi*x/2)),?_,?_⟩
  · constructor
    · rw [← Real.arctan_zero]
      exact Real.arctan_strictMono (Real.exp_pos _)
    · exact (Real.arctan_mem_Ioo _).2
  · unfold angleToLine
    rw [Real.tan_arctan,Real.log_exp]
    field_simp [Real.pi_ne_zero]
    <;> ring

theorem sech_density_angle (θ : ℝ) (hθ : θ ∈ angleDomain) :
    sechDensity (angleToLine θ) = Real.sin θ*Real.cos θ := by
  obtain ⟨hs,hc⟩ := angle_trig_pos hθ
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  unfold sechDensity angleToLine
  rw [show Real.pi*(2/Real.pi*Real.log (Real.tan θ))/2 = Real.log (Real.tan θ) by field_simp [Real.pi_ne_zero],
    Real.cosh_eq,Real.exp_neg,Real.exp_log ht,Real.tan_eq_sin_div_cos]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hn : Real.sin θ/Real.cos θ+(Real.sin θ/Real.cos θ)⁻¹ ≠ 0 := by positivity
  field_simp [hs.ne',hc.ne',hn]
  nlinarith [congrArg (fun z : ℝ => 2*Real.sin θ*Real.cos θ*z) hsc]

theorem angle_jac_density (θ : ℝ) (hθ : θ ∈ angleDomain) :
    |angleJac θ| * sechDensity (angleToLine θ) = 2/Real.pi := by
  obtain ⟨hs,hc⟩ := angle_trig_pos hθ
  rw [sech_density_angle θ hθ,abs_of_nonneg (by unfold angleJac; positivity)]
  unfold angleJac
  field_simp [hs.ne',hc.ne']
  <;> ring

theorem sech_normalization : (∫ x : ℝ, sechDensity x) = 1 := by
  have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioo (a := (0:ℝ)) (b := halfPi))
    (fun x hx => (angle_deriv x hx).hasDerivWithinAt) angle_inj sechDensity
  change (∫ x in angleToLine '' angleDomain, sechDensity x) =
    ∫ x in angleDomain, |angleJac x| • sechDensity (angleToLine x) at h
  rw [angle_image,setIntegral_univ] at h
  rw [h]
  have he : (∫ x in angleDomain, |angleJac x| • sechDensity (angleToLine x)) =
      ∫ _x in angleDomain, (2/Real.pi:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx => angle_jac_density x hx
  rw [he,angleDomain,integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem sech_integrable : Integrable sechDensity := by
  by_contra h
  have ht := integral_undef h
  rw [sech_normalization] at ht
  norm_num at ht

def entropyIntegrand (x : ℝ) : ℝ := -sechDensity x*Real.log (sechDensity x)

theorem entropy_pullback (θ : ℝ) (hθ : θ ∈ angleDomain) :
    |angleJac θ| • entropyIntegrand (angleToLine θ) =
      -(2/Real.pi)*(logSin θ+logCos θ) := by
  obtain ⟨hs,hc⟩ := angle_trig_pos hθ
  unfold entropyIntegrand
  rw [smul_eq_mul,show ∀ a d l : ℝ, a*(-d*l) = -(a*d)*l by intros; ring,
    angle_jac_density θ hθ,sech_density_angle θ hθ,Real.log_mul hs.ne' hc.ne']
  rfl

theorem sech_entropy : (∫ x : ℝ, entropyIntegrand x) = Real.log 4 := by
  have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioo (a := (0:ℝ)) (b := halfPi))
    (fun x hx => (angle_deriv x hx).hasDerivWithinAt) angle_inj entropyIntegrand
  change (∫ x in angleToLine '' angleDomain, entropyIntegrand x) =
    ∫ x in angleDomain, |angleJac x| • entropyIntegrand (angleToLine x) at h
  rw [angle_image,setIntegral_univ] at h
  rw [h]
  have he : (∫ θ in angleDomain, |angleJac θ| • entropyIntegrand (angleToLine θ)) =
      ∫ θ in angleDomain, -(2/Real.pi)*(logSin θ+logCos θ) :=
    setIntegral_congr_fun measurableSet_Ioo fun θ hx => entropy_pullback θ hx
  rw [he,angleDomain,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add logSin_integrable_half logCos_integrable_half,
    logSin_integral_half,logCos_integral_half,
    show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem sech_entropy_integrable : Integrable entropyIntegrand := by
  by_contra h
  have ht := integral_undef h
  rw [sech_entropy] at ht
  exact (Real.log_pos (by norm_num : (1:ℝ)<4)).ne' ht

-- Integrating the logarithmic series using exact Wallis moments.
def binomialWeight (n : ℕ) : ℝ := (n.centralBinom:ℝ)/4^n

theorem binomialWeight_recurrence (n : ℕ) :
    binomialWeight (n+1) = ((2*(n:ℝ)+1)/(2*(n:ℝ)+2))*binomialWeight n := by
  have h : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
      2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold binomialWeight
  rw [pow_succ]
  field_simp
  linear_combination (2*4^n)*h

theorem wallis_product (n : ℕ) :
    (∏ j ∈ Finset.range n, (2*(j:ℝ)+1)/(2*(j:ℝ)+2)) = binomialWeight n := by
  induction n with
  | zero => simp [binomialWeight]
  | succ n ih => rw [Finset.prod_range_succ,ih,binomialWeight_recurrence,mul_comm]

theorem sin_even_moment (n : ℕ) :
    (∫ x in (0:ℝ)..halfPi, Real.sin x^(2*n)) = halfPi*binomialWeight n := by
  let f := fun x => Real.sin x^(2*n)
  have href : (∫ x in halfPi..Real.pi, f x) = ∫ x in (0:ℝ)..halfPi, f x := by
    have he : f = fun x => f (Real.pi-x) := by funext x; simp [f,Real.sin_pi_sub]
    conv_lhs => rw [he]
    rw [intervalIntegral.integral_comp_sub_left,sub_self,show Real.pi-halfPi=halfPi by ring]
  have hi : Continuous f := Real.continuous_sin.pow _
  have h := intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (μ := MeasureTheory.volume) 0 halfPi)
    (hi.intervalIntegrable halfPi Real.pi)
  rw [href] at h
  change _ = ∫ x in (0:ℝ)..Real.pi, Real.sin x^(2*n) at h
  rw [integral_sin_pow_even,wallis_product] at h
  change (∫ x in (0:ℝ)..halfPi, f x) = _
  linarith

def catalanTerm (n : ℕ) : ℝ :=
  ((2*(n+1)).choose (n+1):ℝ)/(((n:ℝ)+1)*4^(n+1))
def catalanIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin x^(2*(n+1))/((n:ℝ)+1)

theorem catalan_pointwise (x : ℝ) (hx : x ∈ angleDomain) :
    HasSum (fun n => catalanIntegrand n x) (-2*logCos x) := by
  obtain ⟨hs,hc⟩ := angle_trig_pos hx
  have hsc := Real.sin_sq_add_cos_sq x
  have hlt : |Real.sin x^2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hlt
  convert h using 1
  · funext n; simp [catalanIntegrand,pow_mul]
  · unfold logCos
    rw [show 1-Real.sin x^2=Real.cos x^2 by linarith,Real.log_pow]
    ring

theorem catalan_series_log_four : HasSum catalanTerm (Real.log 4) := by
  let μ := MeasureTheory.volume.restrict angleDomain
  have hp : ∀ᵐ x ∂μ, HasSum (fun n => catalanIntegrand n x) (-2*logCos x) :=
    (ae_restrict_mem (measurableSet_Ioo : MeasurableSet angleDomain)).mono fun x hx => catalan_pointwise x hx
  have hi : Integrable (fun x => -2*logCos x) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).1 logCos_integrable_half).const_mul _
  have hh := MeasureTheory.hasSum_integral_of_dominated_convergence catalanIntegrand
    (fun n => ((Real.continuous_sin.pow (2*(n+1))).div_const ((n:ℝ)+1)).aestronglyMeasurable)
    (fun n => (ae_restrict_mem (measurableSet_Ioo : MeasurableSet angleDomain)).mono
      fun x hx => le_of_eq (Real.norm_of_nonneg (div_nonneg
        (pow_nonneg (angle_trig_pos hx).1.le _) (by positivity))))
    (hp.mono fun _ h => h.summable) (hi.congr (hp.mono fun _ h => h.tsum_eq.symm)) hp
  have he (n : ℕ) : (∫ x, catalanIntegrand n x ∂μ) = halfPi*catalanTerm n := by
    change (∫ x in angleDomain, catalanIntegrand n x) = _
    rw [angleDomain,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by positivity)]
    change (∫ x in (0:ℝ)..halfPi, Real.sin x^(2*(n+1))*((n:ℝ)+1)⁻¹) = _
    rw [intervalIntegral.integral_mul_const,sin_even_moment]
    unfold binomialWeight catalanTerm Nat.centralBinom
    field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
    <;> ring <;> simp
  change HasSum (fun n => ∫ x, catalanIntegrand n x ∂μ) (∫ x, -2*logCos x ∂μ) at hh
  simp_rw [he] at hh
  have htotal : (∫ x, -2*logCos x ∂μ) = halfPi*Real.log 4 := by
    change (∫ x in angleDomain, -2*logCos x) = _
    rw [angleDomain,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_const_mul,logCos_integral_half,show (4:ℝ)=2*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [htotal] at hh
  have h := hh.mul_left (halfPi)⁻¹
  convert h using 1
  · funext i; field_simp [Real.pi_ne_zero]; ring
  · field_simp [Real.pi_ne_zero]; ring

end M15.BrokenStick
