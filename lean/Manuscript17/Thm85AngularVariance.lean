import Mathlib
import Manuscript17.Dec17AngularEndpoints

noncomputable section
namespace Manuscript17.Thm85AngularVariance
open Real Set Filter MeasureTheory intervalIntegral
open Manuscript17.Dec17AngularEndpoints
/-! thm:m17-res-modular, eq:m17-res-var-angular.
Actual continuum angular variance, derivative of the normalized density,
and strict conditioning. The inverse Langevin derivative data and
analyticity of the integrals must be supplied from Lemma 8.3 and the
MRS inverse, rather than asserted as new classical results. -/
def I (f : ℝ → ℝ) := ∫ t in (0:ℝ)..(Real.pi/2), f t
def weight (h : ℝ → ℝ) (a t : ℝ) := h (a*Real.sin t)
def X (E : ℝ → ℝ) (a t : ℝ) := E (a*Real.sin t)
def density (h : ℝ → ℝ) (a t : ℝ) := weight h a t/P h a
def mean (h E : ℝ → ℝ) (a : ℝ) := I (fun t => density h a t*X E a t)
def variance (h E : ℝ → ℝ) (a : ℝ) :=
  I (fun t => density h a t*(X E a t-mean h E a)^2)
def conditioning (h E : ℝ → ℝ) (a : ℝ) := 1+mean h E a

theorem density_mass_one (h : ℝ → ℝ) (a : ℝ) (hp : P h a ≠ 0) :
    I (density h a)=1 := by
  unfold I density weight P at *
  rw [intervalIntegral.integral_div,div_self hp]

theorem mean_integral_quotient (h E : ℝ → ℝ) (a : ℝ) :
    mean h E a=I (fun t => weight h a t*X E a t)/P h a := by
  unfold mean I density
  have he : (fun t => weight h a t/P h a*X E a t) =
      (fun t => (weight h a t*X E a t)/P h a) := by funext t; ring
  rw [he,intervalIntegral.integral_div]

theorem density_nonnegative (h : ℝ → ℝ) (a t : ℝ) (hp : 0 < P h a)
    (hh : 0 ≤ weight h a t) : 0 ≤ density h a t :=
  div_nonneg hh hp.le

theorem mean_eq_log_derivative (h g E : ℝ → ℝ) (a : ℝ)
    (he : ∀ t, weight h a t*X E a t=a*Real.sin t*g (a*Real.sin t)) :
    mean h E a=a*P1 g a/P h a := by
  rw [mean_integral_quotient]
  simp_rw [he]
  unfold I P1
  have hf : (fun t => a*Real.sin t*g (a*Real.sin t)) =
    (fun t => a*(Real.sin t*g (a*Real.sin t))) := by funext t; ring
  rw [hf,intervalIntegral.integral_const_mul]

theorem normalized_density_derivative (h g E : ℝ → ℝ) (a t : ℝ)
    (ha : a ≠ 0) (hp : P h a ≠ 0)
    (hd : HasDerivAt h (g (a*Real.sin t)) (a*Real.sin t))
    (hP : HasDerivAt (P h) (P1 g a) a)
    (he : ∀ u, weight h a u*X E a u=a*Real.sin u*g (a*Real.sin u)) :
    HasDerivAt (fun b => density h b t)
      (density h a t*(X E a t-mean h E a)/a) a := by
  have hh := hd.comp a ((hasDerivAt_id a).mul_const (Real.sin t))
  have hquot := hh.div hP hp
  convert hquot using 1
  · rfl
  · rw [mean_eq_log_derivative h g E a he]
    unfold density
    have hx := he t
    unfold weight X at hx ⊢
    simp [id_eq,Function.comp_def]
    field_simp [hp,ha]
    linear_combination P h a*hx

theorem variance_nonnegative (h E : ℝ → ℝ) (a : ℝ)
    (hp : 0 < P h a) (hh : ∀ t ∈ Icc (0:ℝ) (Real.pi/2), 0 ≤ weight h a t) :
    0 ≤ variance h E a := by
  unfold variance I
  apply intervalIntegral.integral_nonneg (by positivity)
  intro t ht
  exact mul_nonneg (density_nonnegative h a t hp (hh t ht)) (sq_nonneg _)

theorem variance_expansion (h E : ℝ → ℝ) (a : ℝ)
    (hp : P h a ≠ 0) (hh : Continuous h) (hE : Continuous E) :
    variance h E a=I (fun t => density h a t*(X E a t)^2)-(mean h E a)^2 := by
  have hd : Continuous (density h a) := by unfold density weight; fun_prop
  have hx : Continuous (X E a) := by unfold X; fun_prop
  have h1 : IntervalIntegrable (fun t => density h a t*(X E a t)^2) volume 0 (Real.pi/2) := (hd.mul (hx.pow 2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => density h a t*X E a t) volume 0 (Real.pi/2) := (hd.mul hx).intervalIntegrable _ _
  have h3 := hd.intervalIntegrable (μ := volume) 0 (Real.pi/2)
  unfold variance
  have he : (fun t => density h a t*(X E a t-mean h E a)^2)=
    (fun t => (density h a t*(X E a t)^2-2*mean h E a*(density h a t*X E a t))+
      (mean h E a)^2*density h a t) := by funext t; ring
  rw [he]
  unfold I
  rw [intervalIntegral.integral_add (h1.sub (h2.const_mul _)) (h3.const_mul _),
    intervalIntegral.integral_sub h1 (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change I (fun t => density h a t*(X E a t)^2)-2*mean h E a*mean h E a+
      (mean h E a)^2*I (density h a)=I (fun t => density h a t*(X E a t)^2)-(mean h E a)^2
  rw [density_mass_one h a hp]
  ring

theorem angular_mean_derivative (h E E1 : ℝ → ℝ) (a : ℝ)
    (ha : a ≠ 0) (hp : P h a ≠ 0)
    (hh : Continuous h) (hE : Continuous E) (hE1 : Continuous E1)
    (hd : HasDerivAt (mean h E)
      (I (fun t => (density h a t*(X E a t-mean h E a)/a)*X E a t+
          density h a t*(Real.sin t*E1 (a*Real.sin t)))) a) :
    a*deriv (conditioning h E) a =
      I (fun t => density h a t*(a*Real.sin t*E1 (a*Real.sin t)))+variance h E a := by
  have hdens : Continuous (density h a) := by unfold density weight; fun_prop
  have hx : Continuous (X E a) := by unfold X; fun_prop
  have hcont : Continuous (fun t => (density h a t*(X E a t-mean h E a)/a)*X E a t+
          density h a t*(Real.sin t*E1 (a*Real.sin t))) := by fun_prop
  have hd' : HasDerivAt (conditioning h E)
      (I (fun t => (density h a t*(X E a t-mean h E a)/a)*X E a t+
          density h a t*(Real.sin t*E1 (a*Real.sin t)))) a := by
    unfold conditioning
    convert (hasDerivAt_const a (1:ℝ)).add hd using 1 <;> first | rfl | simp
  rw [hd'.deriv]
  have he : (fun t => a*((density h a t*(X E a t-mean h E a)/a)*X E a t+
          density h a t*(Real.sin t*E1 (a*Real.sin t)))) =
    (fun t => (density h a t*(a*Real.sin t*E1 (a*Real.sin t)))+
      (density h a t*(X E a t)^2-mean h E a*(density h a t*X E a t))) := by
    funext t; field_simp [ha]; ring
  have hA : Continuous (fun t => density h a t*(a*Real.sin t*E1 (a*Real.sin t))) := by fun_prop
  have hB : IntervalIntegrable (fun t => density h a t*(X E a t)^2) volume 0 (Real.pi/2) := (hdens.mul (hx.pow 2)).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun t => density h a t*X E a t) volume 0 (Real.pi/2) := (hdens.mul hx).intervalIntegrable _ _
  rw [variance_expansion h E a hp hh hE]
  unfold I
  rw [← intervalIntegral.integral_const_mul,he,
    intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.sub (hC.const_mul _)),
    intervalIntegral.integral_sub hB (hC.const_mul _),intervalIntegral.integral_const_mul]
  change I (fun t => density h a t*(a*Real.sin t*E1 (a*Real.sin t)))+
    (I (fun t => density h a t*(X E a t)^2)-mean h E a*mean h E a)=
    I (fun t => density h a t*(a*Real.sin t*E1 (a*Real.sin t)))+
      (I (fun t => density h a t*(X E a t)^2)-(mean h E a)^2)
  ring

theorem angular_positive_term (h E1 : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (hp : 0 < P h a)
    (hh : Continuous h) (hE : Continuous E1)
    (hw : ∀ t ∈ Icc (0:ℝ) (Real.pi/2), 0 < weight h a t)
    (he : ∀ y, 0 < y → y ≤ a → 0 < E1 y) :
    0 < I (fun t => density h a t*(a*Real.sin t*E1 (a*Real.sin t))) := by
  have hd : Continuous (density h a) := by unfold density weight; fun_prop
  have hc : Continuous (fun t => density h a t*(a*Real.sin t*E1 (a*Real.sin t))) := by fun_prop
  have hval : ∀ t ∈ Ioc (0:ℝ) (Real.pi/2),
      0 < density h a t*(a*Real.sin t*E1 (a*Real.sin t)) := by
    intro t ht
    have htπ : t < Real.pi := by linarith [ht.2,Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 htπ
    have hy := mul_pos ha hs
    have hy' : a*Real.sin t ≤ a := mul_le_of_le_one_right ha.le (Real.sin_le_one t)
    exact mul_pos (div_pos (hw t ⟨ht.1.le,ht.2⟩) hp) (mul_pos hy (he _ hy hy'))
  unfold I
  have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity : 0 < Real.pi/2) continuous_const.continuousOn hc.continuousOn
    (fun t ht => (hval t ht).le)
    ⟨Real.pi/2,⟨by positivity,le_rfl⟩,hval _ ⟨by positivity,le_rfl⟩⟩
  simpa using H

theorem condition_derivative_positive (h E E1 : ℝ → ℝ) (a : ℝ)
    (ha : 0 < a) (hp : 0 < P h a) (hh : Continuous h) (hE : Continuous E) (hE1 : Continuous E1)
    (hw : ∀ t ∈ Icc (0:ℝ) (Real.pi/2), 0 < weight h a t)
    (he : ∀ y, 0 < y → y ≤ a → 0 < E1 y)
    (hd : HasDerivAt (mean h E)
      (I (fun t => (density h a t*(X E a t-mean h E a)/a)*X E a t+
          density h a t*(Real.sin t*E1 (a*Real.sin t)))) a) :
    0 < deriv (conditioning h E) a := by
  have H := angular_mean_derivative h E E1 a ha.ne' hp.ne' hh hE hE1 hd
  have H1 := angular_positive_term h E1 a ha hp hh hE1 hw he
  have H2 := variance_nonnegative h E a hp (fun t ht => (hw t ht).le)
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hn]

theorem modular_bijection (C : ℝ → ℝ)
    (hc : ContinuousOn C (Ioi 0))
    (hd : ∀ a > 0, DifferentiableAt ℝ C a)
    (hp : ∀ a > 0, 0 < deriv C a)
    (hl : ∀ r > 1, ∃ a > 0, C a < r)
    (hu : ∀ r > 1, ∃ a > 0, r < C a)
    (hrange : ∀ a > 0, 1 < C a) :
    Set.BijOn C (Ioi 0) (Ioi 1) := by
  have hs : StrictMonoOn C (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ)) hc
    intro x hx
    exact hp x (interior_subset hx)
  refine ⟨fun x hx => hrange x hx,hs.injOn,?_⟩
  intro r hr
  obtain ⟨a,ha,hal⟩ := hl r hr
  obtain ⟨b,hb,hbu⟩ := hu r hr
  have hab : a ≤ b := by
    by_contra! hn
    linarith [hs.monotoneOn hb ha hn.le]
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hab
    (hc.mono (fun x hx => ha.trans_le hx.1)) (show r ∈ Icc (C a) (C b) from ⟨hal.le,hbu.le⟩)
  exact ⟨x,ha.trans_le hx.1,hx'⟩

theorem unique_j8000_from_orbit_separation (C J : ℝ → ℝ)
    (hC : Set.BijOn C (Ioi 0) (Ioi 1)) (hJ : Set.InjOn J (Ioi 1)) (h8000 : J 2=8000) :
    ∃! a : ℝ, 0 < a ∧ J (C a)=8000 := by
  obtain ⟨a,ha,he⟩ := hC.2.2 (show (2:ℝ) ∈ Ioi 1 by norm_num)
  refine ⟨a,⟨ha,by rw [he,h8000]⟩,?_⟩
  intro b hb
  apply hC.2.1 hb.1 ha
  have hb' : C b ∈ Ioi 1 := hC.1 hb.1
  have he' : C b=2 := hJ hb' (by norm_num) (hb.2.trans h8000.symm)
  exact he'.trans he.symm

/-- Actual differentiation under the normalized angular integral.
The hypotheses give local bounds on the integrand derivative, not
the desired derivative of the integral. -/
theorem differentiate_normalized_mean (h g E E1 : ℝ → ℝ) (a M : ℝ) (S : Set ℝ)
    (hS : S ∈ nhds a) (haS : a ∈ S)
    (hh : Continuous h) (hE : Continuous E) (hE1 : Continuous E1)
    (ha : ∀ b ∈ S, b ≠ 0) (hp : ∀ b ∈ S, P h b ≠ 0)
    (hd : ∀ b ∈ S, ∀ t, HasDerivAt h (g (b*Real.sin t)) (b*Real.sin t))
    (hP : ∀ b ∈ S, HasDerivAt (P h) (P1 g b) b)
    (he : ∀ b ∈ S, ∀ t, weight h b t*X E b t=b*Real.sin t*g (b*Real.sin t))
    (hEder : ∀ b ∈ S, ∀ t, HasDerivAt E (E1 (b*Real.sin t)) (b*Real.sin t))
    (hb : ∀ b ∈ S, ∀ t ∈ Icc (0:ℝ) (Real.pi/2),
      |(density h b t*(X E b t-mean h E b)/b)*X E b t+
          density h b t*(Real.sin t*E1 (b*Real.sin t))| ≤ M) :
    HasDerivAt (mean h E)
      (I (fun t => (density h a t*(X E a t-mean h E a)/a)*X E a t+
          density h a t*(Real.sin t*E1 (a*Real.sin t)))) a := by
  let F := fun b t => density h b t*X E b t
  let D := fun b t => (density h b t*(X E b t-mean h E b)/b)*X E b t+
          density h b t*(Real.sin t*E1 (b*Real.sin t))
  have hcF : ∀ b : ℝ, Continuous (F b) := by
    intro b
    dsimp [F,density,weight,X]
    fun_prop
  have hcD : Continuous (D a) := by
    dsimp [D,density,weight,X]
    fun_prop
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := Real.pi/2) (x₀ := a) (F := F) (F' := D)
    (bound := fun _ => M) hS
    (Eventually.of_forall (fun b => (hcF b).aestronglyMeasurable))
    ((hcF a).intervalIntegrable _ _) hcD.aestronglyMeasurable
    (ae_of_all _ (fun t ht b hbs => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le (by positivity : 0 ≤ Real.pi/2)] at ht
      exact hb b hbs t ⟨ht.1.le,ht.2⟩))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun t _ b hbs => by
      have h1 := normalized_density_derivative h g E b t (ha b hbs) (hp b hbs)
        (hd b hbs t) (hP b hbs) (he b hbs)
      have h2 := (hEder b hbs t).comp b ((hasDerivAt_id b).mul_const (Real.sin t))
      convert h1.mul h2 using 1 <;> first | rfl | (dsimp [D,X,Function.comp_def]; ring)))
  exact H.2

#print axioms density_mass_one
#print axioms mean_integral_quotient
#print axioms density_nonnegative
#print axioms mean_eq_log_derivative
#print axioms normalized_density_derivative
#print axioms variance_nonnegative
#print axioms variance_expansion
#print axioms angular_mean_derivative
#print axioms angular_positive_term
#print axioms condition_derivative_positive
#print axioms modular_bijection
#print axioms unique_j8000_from_orbit_separation
#print axioms differentiate_normalized_mean
end Manuscript17.Thm85AngularVariance
