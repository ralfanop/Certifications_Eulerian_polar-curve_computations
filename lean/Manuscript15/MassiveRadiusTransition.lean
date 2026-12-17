import Mathlib
/-! M15 ew-massive-lapse, ew-massive-ms, ew-massive-ef, ew-massive-Kformula,
ew-massive-Kcoeff and ew-massive-rho/pr. Scalar and coordinate consequences,
not a proof of global Einstein dynamics or the ADM asymptotics. -/
noncomputable section
namespace Manuscript15.MassiveRadiusTransition
def lapse (M R : ℝ) : ℝ := 1-2*M/R
def msMass (M R p : ℝ) : ℝ := R*(1-lapse M R*p^2)/2
def coeff (n e : ℝ) : ℝ := 4*e^2*(n-10)+8*(1-2*e)^2*(n-5)+32*e*(1-2*e)-8*(2-2*e)
def K (F F₁ F₂ R p q : ℝ) : ℝ := F₂^2+8/R^2*((F*q+F₁*p/2)^2+(F₁*p/2)^2)+4*(1-F*p^2)^2/R^4
def rho (F F₁ R p q : ℝ) : ℝ := (1-F*p^2-F₁*R*p-2*F*R*q)/R^2
def pressure (F F₁ R p : ℝ) : ℝ := (F*p^2+F₁*R*p-1)/R^2

theorem zero_mass : ∀ R : ℝ, lapse 0 R=1 := by
  intro R; simp [lapse]

theorem lapse_upper : ∀ M R : ℝ, 0≤M → 0<R → lapse M R≤1 := by
  intro M R hm hr
  unfold lapse
  linarith [div_nonneg (show 0≤2*M by positivity) hr.le]

theorem lapse_lower : ∀ M a R : ℝ, 0≤M → 0<a → a≤R → lapse M a≤lapse M R := by
  intro M a R hm ha h
  have hr : 0<R := lt_of_lt_of_le ha h
  unfold lapse
  have hh : 2*M/R≤2*M/a := (div_le_div_iff₀ hr ha).2 (by nlinarith [mul_nonneg (show 0≤2*M by positivity) (sub_nonneg.mpr h)])
  linarith

theorem lapse_strict_order : ∀ M R S : ℝ, 0<M → 0<R → R<S → lapse M R<lapse M S := by
  intro M R S hm hr h
  have hs : 0<S := lt_trans hr h
  unfold lapse
  have hh : 2*M/S<2*M/R := (div_lt_div_iff₀ hs hr).2 (by nlinarith [mul_pos (show 0<2*M by positivity) (sub_pos.mpr h)])
  linarith

theorem horizon_iff : ∀ M R : ℝ, 0<R → (lapse M R=0 ↔ R=2*M) := by
  intro M R hr
  unfold lapse
  constructor
  · intro h
    have hh : 2*M/R=1 := by linarith
    have he := (div_eq_iff (ne_of_gt hr)).1 hh
    linarith
  · intro h
    rw [← h,div_self (ne_of_gt hr),sub_self]

theorem static_region_iff : ∀ M R : ℝ, 0<R → (0<lapse M R ↔ 2*M<R) := by
  intro M R hr
  unfold lapse
  constructor
  · intro h
    have hh : 2*M/R<1 := by linarith
    have he := (div_lt_iff₀ hr).1 hh
    linarith
  · intro h
    have hh : 2*M/R<1 := (div_lt_iff₀ hr).2 (by linarith)
    linarith

theorem interior_region_iff : ∀ M R : ℝ, 0<R → (lapse M R<0 ↔ R<2*M) := by
  intro M R hr
  unfold lapse
  constructor
  · intro h
    have hh : 1<2*M/R := by linarith
    have he := (lt_div_iff₀ hr).1 hh
    linarith
  · intro h
    have hh : 1<2*M/R := (lt_div_iff₀ hr).2 (by linarith)
    linarith

theorem horizonless_uniform : ∀ M a R : ℝ, 0<a → 0≤M → 2*M<a → a≤R → 0<lapse M a ∧ lapse M a≤lapse M R ∧ lapse M R≤1 := by
  intro M a R ha hm h hR
  exact ⟨(static_region_iff M a ha).2 h,lapse_lower M a R hm ha hR,lapse_upper M R hm (lt_of_lt_of_le ha hR)⟩

theorem lapse_derivative : ∀ M R p : ℝ, R≠0 → HasDerivAt (fun x : ℝ => lapse M (R+p*x)) (2*M*p/R^2) 0 := by
  intro M R p hr
  unfold lapse
  have h := (hasDerivAt_const (0:ℝ) R).add ((hasDerivAt_id (0:ℝ)).const_mul p)
  have hn : R+p*0≠0 := by simpa using hr
  have hh := (hasDerivAt_const (0:ℝ) (2*M)).div h hn
  have hj := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hh
  convert hj using 1 <;> simp <;> ring

theorem surface_gravity : ∀ M p : ℝ, 0<M → |2*M*p/(2*M)^2|/2=|p|/(4*M) := by
  intro M p hm
  rw [abs_div,abs_mul,abs_of_pos (show 0<2*M by positivity),abs_of_pos (show 0<(2*M)^2 by positivity)]
  field_simp [ne_of_gt hm] <;> ring

theorem EF_determinant : ∀ F : ℝ, (-F)*0-1*1= -1 := by
  intro F; ring

theorem EF_inverse : ∀ F a b : ℝ, (-F)*b+(a+F*b)=a ∧ b+0*(a+F*b)=b := by
  intro F a b; constructor <;> ring

theorem EF_coordinate_pullback : ∀ F dt dr : ℝ, F≠0 → -F*(dt+dr/F)^2+2*(dt+dr/F)*dr= -F*dt^2+dr^2/F := by
  intro F dt dr hf
  field_simp [hf] <;> ring

theorem misner_sharp_split : ∀ M R p : ℝ, R≠0 → msMass M R p=M+lapse M R*R*(1-p^2)/2 := by
  intro M R p hr
  unfold msMass lapse
  field_simp [hr] <;> ring

theorem misner_sharp_horizon : ∀ M p : ℝ, 0<M → msMass M (2*M) p=M := by
  intro M p hm
  have hr : 2*M≠0 := by positivity
  rw [misner_sharp_split M (2*M) p hr,(horizon_iff M (2*M) (by positivity)).2 rfl]
  ring

theorem misner_sharp_positive_correction : ∀ M R p : ℝ, 0<R → 2*M≤R → p^2≤1 → M≤msMass M R p := by
  intro M R p hr hm hp
  rw [misner_sharp_split M R p (ne_of_gt hr)]
  have hf : 0≤lapse M R := by
    unfold lapse
    have h := (div_le_iff₀ hr).2 (show 2*M≤1*R by linarith)
    linarith
  have h : 0≤lapse M R*R*(1-p^2)/2 := by positivity
  linarith

theorem curvature_nonnegative : ∀ F F₁ F₂ R p q : ℝ, R≠0 → 0≤K F F₁ F₂ R p q := by
  intro F F₁ F₂ R p q hr
  unfold K
  positivity

theorem curvature_throat : ∀ e : ℝ, K (1-2*e) 0 (2*e) 1 0 1=4*e^2+8*(1-2*e)^2+4 := by
  intro e
  norm_num [K] <;> ring

theorem curvature_massless : ∀ R p q : ℝ, R≠0 → K 1 0 0 R p q=8*q^2/R^2+4*(1-p^2)^2/R^4 := by
  intro R p q hr
  unfold K
  ring

theorem coeff_massless : ∀ n : ℝ, coeff n 0=8*(n-7) := by
  intro n; unfold coeff; ring

theorem coeff_six : ∀ e : ℝ, coeff 6 e= -8*(6*e^2-2*e+1) := by
  intro e; unfold coeff; ring

theorem coeff_seven : ∀ e : ℝ, coeff 7 e= -4*e*(3*e+4) := by
  intro e; unfold coeff; ring

theorem coeff_eight : ∀ e : ℝ, coeff 8 e=8*(3*e^2-6*e+1) := by
  intro e; unfold coeff; ring

theorem coeff_six_strict : ∀ e : ℝ, coeff 6 e<0 := by
  intro e
  rw [coeff_six]
  nlinarith [sq_nonneg (6*e-1)]

theorem coeff_seven_strict : ∀ e : ℝ, 0<e → coeff 7 e<0 := by
  intro e he
  rw [coeff_seven]
  nlinarith [sq_nonneg e]

theorem coeff_eight_strict : ∀ e : ℝ, 0<e → e<1-Real.sqrt (2/3) → 0<coeff 8 e := by
  intro e he hb
  rw [coeff_eight]
  have hs := Real.sq_sqrt (by norm_num : 0≤(2/3:ℝ))
  have hp := mul_pos (show 0<1-e-Real.sqrt (2/3) by linarith) (show 0<1-e+Real.sqrt (2/3) by linarith [Real.sqrt_nonneg (2/3)])
  nlinarith

theorem coeff_increment : ∀ n e : ℝ, coeff (n+1) e-coeff n e=4*e^2+8*(1-2*e)^2 := by
  intro n e; unfold coeff; ring

theorem coeff_strict_order : ∀ n m e : ℝ, n<m → coeff n e<coeff m e := by
  intro n m e h
  have hp : 0<4*e^2+8*(1-2*e)^2 := by nlinarith [sq_nonneg (3*e-1)]
  unfold coeff
  nlinarith [mul_pos hp (sub_pos.mpr h)]

theorem rho_plus_radial_pressure : ∀ F F₁ R p q : ℝ, R≠0 → rho F F₁ R p q+pressure F F₁ R p= -2*F*q/R := by
  intro F F₁ R p q hr
  unfold rho pressure
  field_simp [hr] <;> ring

theorem static_radial_NEC_failure : ∀ F F₁ R p q : ℝ, 0<F → 0<R → 0<q → rho F F₁ R p q+pressure F F₁ R p<0 := by
  intro F F₁ R p q hf hr hq
  rw [rho_plus_radial_pressure F F₁ R p q (ne_of_gt hr)]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hf hq]) hr

end Manuscript15.MassiveRadiusTransition
#print axioms Manuscript15.MassiveRadiusTransition.zero_mass
#print axioms Manuscript15.MassiveRadiusTransition.lapse_upper
#print axioms Manuscript15.MassiveRadiusTransition.lapse_lower
#print axioms Manuscript15.MassiveRadiusTransition.lapse_strict_order
#print axioms Manuscript15.MassiveRadiusTransition.horizon_iff
#print axioms Manuscript15.MassiveRadiusTransition.static_region_iff
#print axioms Manuscript15.MassiveRadiusTransition.interior_region_iff
#print axioms Manuscript15.MassiveRadiusTransition.horizonless_uniform
#print axioms Manuscript15.MassiveRadiusTransition.lapse_derivative
#print axioms Manuscript15.MassiveRadiusTransition.surface_gravity
#print axioms Manuscript15.MassiveRadiusTransition.EF_determinant
#print axioms Manuscript15.MassiveRadiusTransition.EF_inverse
#print axioms Manuscript15.MassiveRadiusTransition.EF_coordinate_pullback
#print axioms Manuscript15.MassiveRadiusTransition.misner_sharp_split
#print axioms Manuscript15.MassiveRadiusTransition.misner_sharp_horizon
#print axioms Manuscript15.MassiveRadiusTransition.misner_sharp_positive_correction
#print axioms Manuscript15.MassiveRadiusTransition.curvature_nonnegative
#print axioms Manuscript15.MassiveRadiusTransition.curvature_throat
#print axioms Manuscript15.MassiveRadiusTransition.curvature_massless
#print axioms Manuscript15.MassiveRadiusTransition.coeff_massless
#print axioms Manuscript15.MassiveRadiusTransition.coeff_six
#print axioms Manuscript15.MassiveRadiusTransition.coeff_seven
#print axioms Manuscript15.MassiveRadiusTransition.coeff_eight
#print axioms Manuscript15.MassiveRadiusTransition.coeff_six_strict
#print axioms Manuscript15.MassiveRadiusTransition.coeff_seven_strict
#print axioms Manuscript15.MassiveRadiusTransition.coeff_eight_strict
#print axioms Manuscript15.MassiveRadiusTransition.coeff_increment
#print axioms Manuscript15.MassiveRadiusTransition.coeff_strict_order
#print axioms Manuscript15.MassiveRadiusTransition.rho_plus_radial_pressure
#print axioms Manuscript15.MassiveRadiusTransition.static_radial_NEC_failure
