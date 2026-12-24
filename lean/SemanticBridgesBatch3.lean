import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.NoncommRing

set_option format.width 500


/- Historical replay: EWGlobalGeometry.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWGlobalGeometry
def weight (u : ℝ) := if u=0 then 1 else 2*Real.sinh (u/2)/u
def h (j : ℕ) (u : ℝ) := 1+u^2/2*(weight u)^(2*j)
theorem throat (j : ℕ) : h j 0=1 := by simp [h]
theorem even_weight (u : ℝ) : weight (-u)=weight u := by
  by_cases hu : u=0
  · simp [hu]
  · simp [weight,hu,neg_div,Real.sinh_neg,div_neg]
theorem even_profile (j : ℕ) (u : ℝ) : h j (-u)=h j u := by
  simp [h,even_weight]
theorem profile_lower (j : ℕ) (u : ℝ) : 1 ≤ h j u := by
  unfold h
  have hn : 0 ≤ (weight u)^(2*j) := by rw [pow_mul]; positivity
  linarith [mul_nonneg (show 0 ≤ u^2/2 by positivity) hn]
theorem first_profile (u : ℝ) : h 1 u=Real.cosh u := by
  by_cases hu : u=0
  · simp [hu,h]
  · have hc := Real.cosh_two_mul (x:=u/2)
    rw [show 2*(u/2)=u by ring] at hc
    have hs := Real.cosh_sq_sub_sinh_sq (u/2)
    simp [h,weight,hu]
    field_simp [hu]
    nlinarith
def properSlope (p : ℝ) := p/Real.sqrt (1+p^2)
theorem slope_square (p : ℝ) : 1-properSlope p^2=1/(1+p^2) := by
  have hp : 0 < 1+p^2 := by positivity
  unfold properSlope
  rw [div_pow,Real.sq_sqrt hp.le]
  field_simp [hp.ne']
  <;> ring
theorem slope_subunit (p : ℝ) : |properSlope p| < 1 := by
  have h := slope_square p
  have hp : 0 < 1/(1+p^2) := by positivity
  have ha := abs_nonneg (properSlope p)
  nlinarith [sq_abs (properSlope p)]
theorem radial_derivative (a p q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    0 < q/(a*(1+p^2)^2) := by positivity
theorem first_member_radius (a u : ℝ) :
    (a*Real.cosh u)^2=a^2+(a*Real.sinh u)^2 := by
  nlinarith [congrArg (fun x : ℝ => a^2*x) (Real.cosh_sq_sub_sinh_sq u)]
theorem mass_aspect (a H p : ℝ) :
    (a*H)/2*(1-properSlope p^2) = a*H/(2*(1+p^2)) := by
  rw [slope_square]
  have hp : 0 < 1+p^2 := by positivity
  field_simp [hp.ne']
  <;> ring
end M15.Semantic502Replay.EWGlobalGeometry


/- Historical replay: EWProfileStrict.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Set
namespace M15.Semantic502Replay.EWProfileStrict
theorem sinh_gt_id (x : ℝ) (hx : 0 < x) : x < Real.sinh x := by
  have hm : StrictMonoOn (fun t : ℝ => Real.sinh t-t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro t ht
    have ht' : 0 < t := by simpa [interior_Ici] using ht
    change 0 < deriv (fun x : ℝ => Real.sinh x - id x) t
    rw [((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv]
    have h := Real.cosh_sq_sub_sinh_sq t
    have hp := Real.sinh_pos_iff.mpr ht'
    have hc := Real.cosh_pos t
    nlinarith
  have h := hm (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simpa using h
theorem sinh_log_numerator (x : ℝ) (hx : 0 < x) :
    0 < x*Real.cosh x-Real.sinh x := by
  have hm : StrictMonoOn (fun t : ℝ => t*Real.cosh t-Real.sinh t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro t ht
    have ht' : 0 < t := by simpa [interior_Ici] using ht
    change 0 < deriv (fun x : ℝ => id x * Real.cosh x - Real.sinh x) t
    rw [(((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).deriv]
    have hp := mul_pos ht' (Real.sinh_pos_iff.mpr ht')
    simpa using hp
  have h := hm (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simpa using h
def w (u : ℝ) := 2*Real.sinh (u/2)/u
theorem w_gt_one (u : ℝ) (hu : 0 < u) : 1 < w u := by
  unfold w
  apply (lt_div_iff₀ hu).2
  linarith [sinh_gt_id (u/2) (by positivity)]
theorem w_deriv (u : ℝ) (hu : u ≠ 0) :
    HasDerivAt w ((u*Real.cosh (u/2)-2*Real.sinh (u/2))/u^2) u := by
  have h := ((Real.hasDerivAt_sinh (u/2)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
  unfold w
  convert h.div (hasDerivAt_id u) hu using 1
  simp [Function.comp_def]
  ring
theorem w_deriv_pos (u : ℝ) (hu : 0 < u) :
    0 < deriv w u := by
  rw [(w_deriv u hu.ne').deriv]
  apply div_pos _ (by positivity)
  linarith [sinh_log_numerator (u/2) (by positivity)]
def y (n : ℕ) (u : ℝ) := Real.sinh (u/2)*w u^n
theorem y_deriv (n : ℕ) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (y n)
      (Real.cosh (u/2)/2*w u^n+Real.sinh (u/2)*(n:ℝ)*w u^(n-1)*deriv w u) u := by
  have hs := (Real.hasDerivAt_sinh (u/2)).comp u ((hasDerivAt_id u).div_const 2)
  have hw := (w_deriv u hu.ne').differentiableAt.hasDerivAt
  unfold y
  convert hs.mul (hw.pow n) using 1
  simp [Function.comp_def]
  ring
theorem y_deriv_lower (n : ℕ) (u : ℝ) (hu : 0 < u) :
    Real.cosh (u/2)/2*w u^n ≤ deriv (y n) u := by
  rw [(y_deriv n u hu).deriv]
  have hw : 0 < w u := lt_trans zero_lt_one (w_gt_one u hu)
  have hs := Real.sinh_pos_iff.mpr (show 0 < u/2 by positivity)
  have hd := w_deriv_pos u hu
  have hn : 0 ≤ Real.sinh (u/2)*(n:ℝ)*w u^(n-1)*deriv w u := by positivity
  linarith
theorem slope_strict (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 < u) :
    4*(deriv (y n) u)^2 > 1+(y n u)^2 := by
  have hw := w_gt_one u hu
  have hp : 1 < w u^n := one_lt_pow₀ hw hn.ne'
  have hc := Real.cosh_pos (u/2)
  have hl := y_deriv_lower n u hu
  have hd : 0 < deriv (y n) u := lt_of_lt_of_le (by positivity) hl
  have hs : (Real.cosh (u/2)*w u^n)^2 ≤ (2*deriv (y n) u)^2 := by
    apply sq_le_sq₀ (by positivity) (by positivity) |>.2
    linarith
  have he := congrArg (fun v : ℝ => v*(w u^n)^2) (Real.cosh_sq_sub_sinh_sq (u/2))
  have hpow : 1 < (w u^n)^2 := by nlinarith [sq_nonneg (w u^n-1)]
  change 4*(deriv (y n) u)^2 > 1+(Real.sinh (u/2)*w u^n)^2
  nlinarith [hpow]
end M15.Semantic502Replay.EWProfileStrict


/- Historical replay: EWIntrinsicJets.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
namespace M15.Semantic502Replay.EWIntrinsicJets
def scalar0 (a : ℝ) := -2/a^2
def box0 (a j : ℝ) := 4*(3-j)/a^4
def radial0 (a : ℝ) := 1/a^2
def radial2 (a j : ℝ) := (j-5)/a^4
theorem scale_recovery (a : ℝ) (ha : 0 < a) : Real.sqrt (-2/scalar0 a)=a := by
  have he : -2/scalar0 a=a^2 := by unfold scalar0; field_simp [ha.ne']
  rw [he,Real.sqrt_sq ha.le]
theorem order_recovery (a j : ℝ) (ha : 0 < a) : 3-box0 a j/(scalar0 a)^2=j := by
  unfold box0 scalar0
  field_simp [ha.ne']
  <;> ring
theorem spectral_order (a j : ℝ) (ha : 0 < a) : 5+radial2 a j/(radial0 a)^2=j := by
  unfold radial2 radial0
  field_simp [ha.ne']
  <;> ring
theorem variance_recovery (a v : ℝ) (ha : 0 < a) :
    (3-box0 a (12*v)/(scalar0 a)^2)/12=v := by
  rw [order_recovery a (12*v) ha]
  ring
theorem moment_four_recovery (v m : ℝ) :
    ((122-612*v+30*m+90*v^2)-122+612*v-90*v^2)/30=m := by ring
theorem convolution_four (j : ℝ) :
    (122-612*(j/12)+30*(j/80+j*(j-1)/48)+90*(j/12)^2)/24 =
    (5*j^2-205*j+488)/96 := by ring
theorem fifth_order_quartic : (5*(5:ℝ)^2-205*5+488)/96 = -103/24 := by norm_num
theorem rank_eigen_separation (V K : ℝ) (hV : 0 < V) (hK : 0 < K) :
    -2*V < K-V ∧ -2*V < 0 := by constructor <;> linarith
theorem angular_sign_jet (j u : ℝ) (hj : 1 < j) (hu : u ≠ 0) :
    -(j-1)/2*u^2-5*j*(j-1)/96*u^4 < 0 := by
  have h1 := mul_pos (sub_pos.mpr hj) (sq_pos_of_ne_zero hu)
  have h2 : 0 ≤ 5*j*(j-1)/96*u^4 := by
    have hj0 : 0 ≤ j := by linarith
    have hj1 : 0 ≤ j-1 := by linarith
    positivity
  nlinarith
theorem intrinsic_pair_unique (a b j k : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h1 : scalar0 a=scalar0 b) (h2 : box0 a j=box0 b k) : a=b ∧ j=k := by
  have hab : a=b := by rw [← scale_recovery a ha,← scale_recovery b hb,h1]
  subst b
  rw [← order_recovery a j ha,← order_recovery a k ha,h2]
  exact ⟨rfl,rfl⟩
end M15.Semantic502Replay.EWIntrinsicJets


/- Historical replay: EWSourceReconstruction.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWSourceReconstruction
def fieldInvariant (q R : ℝ) := q^2/(2*R^4)
def N (M V K : ℝ) := M^2*(K-V)
def kinetic (M V K X : ℝ) := -N M V K/(2*X)
theorem magnetic_pos (q R : ℝ) (hq : q ≠ 0) (hR : 0 < R) :
    0 < fieldInvariant q R := by unfold fieldInvariant; positivity
theorem stress_reconstruction (M V K L X : ℝ) (hX : X ≠ 0) :
    let phisq := 2*M^2*V
    let U := N M V K+L
    let LX := kinetic M V K X
    (-phisq/2+U-L=M^2*(K-2*V)) ∧
    (-phisq/2-U+L= -M^2*K) ∧
    (phisq/2-U+L-2*X*LX=M^2*V) := by
  dsimp [N,kinetic]
  constructor
  · ring
  constructor
  · ring
  · field_simp [hX]
    <;> ring
theorem opposite_kinetic_sign (M V K X : ℝ) (hM : 0 < M) (h : K<V) (hX : 0 < X) :
    0 < kinetic M V K X := by
  unfold kinetic N
  apply div_pos _ (by positivity)
  nlinarith [mul_pos (sq_pos_of_pos hM) (sub_pos.mpr h)]
theorem throat_kinetic (M V X : ℝ) : kinetic M V V X=0 := by simp [kinetic,N]
theorem coefficient_positive (M a j q : ℝ) (hM : 0 < M) (ha : 0 < a) (hj : 1 < j) (hq : q ≠ 0) :
    0 < 16*(2*j-2)*M^2*a^2/(q^2*j^2) := by
  have h : 0 < 2*j-2 := by linarith
  have hj0 : 0 < j := by linarith
  positivity
theorem fixed_scale_unique (a b q r : ℝ) (ha : 0 < a) (hb : 0 < b) (hq : q ≠ 0) (hr : r ≠ 0)
    (h1 : a^2/q^2=b^2/r^2) (h2 : fieldInvariant q a=fieldInvariant r b) :
    a=b ∧ q^2=r^2 := by
  have he : a^2*r^2=b^2*q^2 := by
    field_simp [hq,hr] at h1
    linarith
  have hf : q^2*b^4=r^2*a^4 := by
    unfold fieldInvariant at h2
    field_simp [ha.ne',hb.ne'] at h2
    linarith
  have hc : (b^2*q^2)*(b^2-a^2)=0 := by
    linear_combination hf+a^2*he
  have hh := (mul_eq_zero.mp hc).resolve_left (by positivity : b^2*q^2 ≠ 0)
  have hab : a=b := by nlinarith
  subst b
  have hh' : a^2*(r^2-q^2)=0 := by linear_combination he
  have hz := (mul_eq_zero.mp hh').resolve_left (pow_ne_zero _ ha.ne')
  exact ⟨rfl, (sub_eq_zero.mp hz).symm⟩
theorem dilation_iterate (D : ℝ → ℝ) (lam y : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hy : 0 ≤ y) (h : ∀ x ∈ Set.Icc 0 y, D x=D (lam*x)) (n : ℕ) :
    D y=D (lam^n*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : lam^n*y ∈ Set.Icc 0 y := ⟨by positivity,by
      have hh := pow_le_one₀ hlam hlam1 (n:=n)
      nlinarith [mul_le_mul_of_nonneg_right hh hy]⟩
    rw [ih,h _ hn]
    congr 1
    ring
theorem dilation_obstruction (D : ℝ → ℝ) (lam y : ℝ) (hlam : 0 ≤ lam) (hlam1 : lam < 1)
    (hy : 0 ≤ y) (h : ∀ x ∈ Set.Icc 0 y, D x=D (lam*x))
    (ht : ContinuousAt D 0) : D y=D 0 := by
  have hh : Tendsto (fun n : ℕ => lam^n*y) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam hlam1).mul_const y
  have hlim := ht.tendsto.comp hh
  have hc : (fun n : ℕ => D (lam^n*y)) = fun _ => D y := by
    funext n
    exact (dilation_iterate D lam y hlam hlam1.le hy h n).symm
  change Tendsto (fun n : ℕ => D (lam^n*y)) atTop (𝓝 (D 0)) at hlim
  rw [hc] at hlim
  exact tendsto_nhds_unique (show Tendsto (fun _ : ℕ => D y) atTop (𝓝 (D y)) from tendsto_const_nhds) hlim
theorem maxwell_obstruction (L : ℝ → ℝ) (h : Tendsto L atTop (𝓝 0)) :
    ¬ Tendsto L atTop (𝓝 (-1)) := by
  intro h'
  have hh := tendsto_nhds_unique h h'
  norm_num at hh
end M15.Semantic502Replay.EWSourceReconstruction


/- Historical replay: EWScalarTensor.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter Set
open scoped Topology
namespace M15.Semantic502Replay.EWScalarTensor
def coupling (M I : ℝ) := M^2*Real.exp (-I)
theorem coupling_pos (M I : ℝ) (hM : M ≠ 0) : 0 < coupling M I := by
  unfold coupling
  positivity
theorem coupling_limit (M : ℝ) (I : ℝ → ℝ) (h : Tendsto I atTop (𝓝 0)) :
    Tendsto (fun x => coupling M (I x)) atTop (𝓝 (M^2)) := by
  have hh := (Real.continuous_exp.continuousAt.tendsto.comp h.neg).const_mul (M^2)
  simpa [coupling,Function.comp_def] using hh
theorem coupling_ode (M : ℝ) (I : ℝ → ℝ) (x d : ℝ)
    (h : HasDerivAt I (-d) x) :
    HasDerivAt (fun y => coupling M (I y)) (d*coupling M (I x)) x := by
  have hh := h.neg.exp.const_mul (M^2)
  convert hh using 1 <;> simp [coupling] <;> ring
theorem reconstruction_equations (a F V K r F1 F2 : ℝ) (ha : a ≠ 0)
    (hang : F*(K-V)=r*F1) :
    let kin : ℝ := -a^2*(2*F*V+F2);
    let pot : ℝ := -(F2+2*r*F1)/2;
    (-2*F*V=kin/a^2+F2 ∧
      F*(K-2*V)=kin/(2*a^2)+pot+F2+2*r*F1) := by
  dsimp
  constructor
  · field_simp [ha] <;> ring
  · field_simp [ha]
    nlinarith [congrArg (fun z : ℝ => a^2*z) hang]
theorem reconstruction_unique (a F V K r F1 F2 kin pot : ℝ) (ha : a ≠ 0)
    (hang : F*(K-V)=r*F1)
    (hrad : -2*F*V=kin/a^2+F2)
    (htime : F*(K-2*V)=kin/(2*a^2)+pot+F2+2*r*F1) :
    kin= -a^2*(2*F*V+F2) ∧ pot= -(F2+2*r*F1)/2 := by
  have h := reconstruction_equations a F V K r F1 F2 ha hang
  dsimp at h
  have hk : kin/a^2=(-a^2*(2*F*V+F2))/a^2 := by linarith [h.1]
  have hk' : kin= -a^2*(2*F*V+F2) := by
    field_simp [ha] at hk
    linarith
  constructor
  · exact hk'
  · rw [hk'] at htime
    linarith [h.2]
theorem einstein_kinetic (a F V d dp : ℝ) (hF : F ≠ 0) :
    (-a^2*(2*F*V+(dp+d^2)*F))/F+3/2*(a*d)^2 =
      a^2*(-2*V-dp+d^2/2) := by
  field_simp [hF] <;> ring
theorem throat_threshold (a j : ℝ) (ha : a ≠ 0) :
    a^2*(-2*(1/a^2)- (-(j-1)/(2*a^2))) =
      a^4/2*((j-5)/a^4) := by field_simp [ha] <;> ring
theorem threshold_value (a j : ℝ) (ha : a ≠ 0) :
    a^2*(-2*(1/a^2)- (-(j-1)/(2*a^2)))=(j-5)/2 := by field_simp [ha] <;> ring
theorem critical_quadratic :
    -2*((5:ℝ)-5)/2 - 3*((5-1)*(3*5+104)/96) + ((5-1)/2)^2/2 = -103/8 := by norm_num
theorem critical_negative (x e : ℝ) (hx : x ≠ 0) (he : |e| ≤ x^2) :
    -(103:ℝ)/8*x^2+e < 0 := by
  have h := le_trans (le_abs_self e) he
  nlinarith [sq_pos_of_ne_zero hx]
end M15.Semantic502Replay.EWScalarTensor


/- Historical replay: EWScalarTensorIntegral.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology
namespace M15.Semantic502Replay.EWScalarTensorIntegral

-- Equation ew-st-F: the improper integral in proper distance, not a formal
-- antiderivative or an assumed solution of the reconstruction ODE.
def reconstructed (M : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  M^2 * Real.exp (-(∫ w in Ioi x, D w))

theorem coupling_reconstruction (M : ℝ) (hM : M ≠ 0) (D : ℝ → ℝ)
    (hc : Continuous D) (hi : ∀ x : ℝ, IntegrableOn D (Ioi x)) :
    (∀ x, 0 < reconstructed M D x) ∧
    (∀ x, HasDerivAt (reconstructed M D) (D x*reconstructed M D x) x) ∧
    Tendsto (reconstructed M D) atTop (𝓝 (M^2)) := by
  let P : ℝ → ℝ := fun x => ∫ w in (0:ℝ)..x, D w
  let J : ℝ := ∫ w in Ioi (0:ℝ), D w
  have hP (x : ℝ) : HasDerivAt P (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hlim : Tendsto P atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi 0 (hi 0) tendsto_id
  have htail (x : ℝ) : ∫ w in Ioi x, D w = J-P x :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hP y) (hi x) hlim
  have hrep : reconstructed M D = fun x => M^2*Real.exp (P x-J) := by
    funext x
    unfold reconstructed
    rw [htail]
    congr 2
    ring
  constructor
  · intro x
    unfold reconstructed
    positivity
  constructor
  · intro x
    rw [hrep]
    have hd := ((hP x).sub_const J).exp.const_mul (M^2)
    convert hd using 1 <;> ring
  · rw [hrep]
    have hzero : Tendsto (fun x => P x-J) atTop (𝓝 0) := by
      simpa using hlim.sub_const J
    have hExp := (Real.continuous_exp.continuousAt.tendsto.comp hzero).const_mul (M^2)
    simpa [Function.comp_def] using hExp

theorem coupling_unique (M : ℝ) (hM : M ≠ 0) (D F : ℝ → ℝ)
    (hi : ∀ x : ℝ, IntegrableOn D (Ioi x))
    (hF : ∀ x, 0 < F x)
    (hode : ∀ x, HasDerivAt F (D x*F x) x)
    (hlim : Tendsto F atTop (𝓝 (M^2))) :
    F = reconstructed M D := by
  have hM2 : 0 < M^2 := by positivity
  have hLog (x : ℝ) : HasDerivAt (fun y => Real.log (F y)) (D x) x := by
    have hd := (Real.hasDerivAt_log (hF x).ne').comp x (hode x)
    have he : (F x)⁻¹ * (D x * F x) = D x := by
      field_simp [(hF x).ne']
    simpa only [Function.comp_def, he] using hd
  have hLogLim : Tendsto (fun x => Real.log (F x)) atTop (𝓝 (Real.log (M^2))) :=
    (Real.continuousAt_log hM2.ne').tendsto.comp hlim
  funext x
  have htail : ∫ w in Ioi x, D w = Real.log (M^2)-Real.log (F x) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hLog y) (hi x) hLogLim
  have he : Real.log (F x) = Real.log (M^2)-(∫ w in Ioi x, D w) := by linarith
  calc
    F x = Real.exp (Real.log (F x)) := (Real.exp_log (hF x)).symm
    _ = Real.exp (Real.log (M^2)-(∫ w in Ioi x, D w)) := by rw [he]
    _ = reconstructed M D x := by
      unfold reconstructed
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hM2]

theorem reconstruction_exists_unique (M : ℝ) (hM : M ≠ 0) (D : ℝ → ℝ)
    (hc : Continuous D) (hi : ∀ x : ℝ, IntegrableOn D (Ioi x)) :
    ∃! F : ℝ → ℝ, (∀ x, 0 < F x) ∧
      (∀ x, HasDerivAt F (D x*F x) x) ∧ Tendsto F atTop (𝓝 (M^2)) := by
  refine ⟨reconstructed M D,coupling_reconstruction M hM D hc hi,?_⟩
  intro F hF
  exact coupling_unique M hM D F hi hF.1 hF.2.1 hF.2.2

end M15.Semantic502Replay.EWScalarTensorIntegral


/- Historical replay: EWIntrinsicAxialInverse.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace M15.Semantic502Replay.EWIntrinsicAxialInverse

theorem slope_complement (p : ℝ) :
    Real.sqrt (1-(p/Real.sqrt (1+p^2))^2) =
      1/Real.sqrt (1+p^2) := by
  have hpos : 0 < 1+p^2 := by positivity
  have hs : 0 < Real.sqrt (1+p^2) := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  have he : 1-(p/Real.sqrt (1+p^2))^2 =
      (1/Real.sqrt (1+p^2))^2 := by
    field_simp [hs.ne'] <;> nlinarith
  rw [he,Real.sqrt_sq (by positivity)]

def axial (a : ℝ) (r : ℝ → ℝ) (l : ℝ) : ℝ :=
  (1/a) * ∫ w in (0:ℝ)..l, Real.sqrt (1-(r w)^2)

theorem axial_inverse (a : ℝ) (ha : 0 < a)
    (L p r : ℝ → ℝ) (hr : Continuous r) (hL0 : L 0=0)
    (hL : ∀ u, HasDerivAt L (a*Real.sqrt (1+p u^2)) u)
    (hslope : ∀ u, r (L u)=p u/Real.sqrt (1+p u^2)) :
    ∀ u, axial a r (L u)=u := by
  let w : ℝ → ℝ := fun x => Real.sqrt (1-(r x)^2)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hU (l : ℝ) : HasDerivAt (axial a r) ((1/a)*w l) l :=
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 l)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_mul (1/a)
  have hD (u : ℝ) : HasDerivAt (fun x => axial a r (L x)-x) 0 u := by
    have he : (1/a)*w (L u)*(a*Real.sqrt (1+p u^2))=1 := by
      dsimp [w]
      rw [hslope u,slope_complement]
      have hpos : 0 < Real.sqrt (1+p u^2) := by positivity
      field_simp [ha.ne',hpos.ne']
    have hd := (hU (L u)).comp u (hL u)
    rw [he] at hd
    change HasDerivAt ((fun x : ℝ => axial a r (L x)) - id) 0 u
    simpa only [Function.comp_def, sub_self] using hd.sub (hasDerivAt_id u)
  intro u
  have he := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) u 0
  have hzero : axial a r (L 0)=0 := by simp [hL0,axial]
  change axial a r (L u)-u=axial a r (L 0)-0 at he
  rw [hzero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem recover_generator_from_intrinsic_integral
    (a : ℝ) (ha : 0 < a) (L p r R m : ℝ → ℝ)
    (hr : Continuous r) (hL0 : L 0=0)
    (hL : ∀ u, HasDerivAt L (a*Real.sqrt (1+p u^2)) u)
    (hslope : ∀ u, r (L u)=p u/Real.sqrt (1+p u^2))
    (hprofile : ∀ u, R (L u)=a*(1+u^2/2*(m u)^2))
    (u : ℝ) (hu : u ≠ 0) (hm : 0 ≤ m u) :
    axial a r (L u)=u ∧
      Real.sqrt (2*(R (L u)-a)/(a*(axial a r (L u))^2))=m u := by
  have hU := axial_inverse a ha L p r hr hL0 hL hslope u
  refine ⟨hU,?_⟩
  rw [hU,hprofile]
  have he : 2*(a*(1+u^2/2*(m u)^2)-a)/(a*u^2)=(m u)^2 := by
    field_simp [ha.ne',hu] <;> ring
  rw [he,Real.sqrt_sq hm]

end M15.Semantic502Replay.EWIntrinsicAxialInverse



/- Historical replay: EWMagneticAsymptotic.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWMagneticAsymptotic
theorem exact_shape (M a q H p b db : ℝ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hH : H ≠ 0) (hp : p=H*b) :
    M^2*a^2/q^2 * (H^2*(H^2*db-1)/(1+p^2)^2) =
      -M^2*((1+p^2-H*(H*db+H*b^2))/(a^2*H^2*(1+p^2)^2))/(q^2/(a^4*H^4)) := by
  subst p
  have hp : 0 < 1+(H*b)^2 := by positivity
  field_simp [ha,hq,hH,hp.ne']
  <;> ring
theorem weak_field_decay (X : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => x^n*(X*Real.exp (-x))) atTop (𝓝 0) := by
  simpa [mul_assoc,mul_left_comm,mul_comm] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul X
theorem no_linear_vacuum (D : ℝ → ℝ) (C X L : ℝ) (hC : 0 < C)
    (h : Tendsto (fun x => x^2*D x) atTop (𝓝 C))
    (hbound : ∀ᶠ x in atTop, |D x| ≤ L*(X*Real.exp (-x))) : False := by
  have h0 : Tendsto (fun x : ℝ => L*(x^2*(X*Real.exp (-x)))) atTop (𝓝 0) := by
    simpa using (weak_field_decay X 2).const_mul L
  have h1 : ∀ᶠ x in atTop, |x^2*D x| ≤ L*(x^2*(X*Real.exp (-x))) := by
    filter_upwards [hbound] with x hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  have h2 := le_of_tendsto_of_tendsto h.abs h0 h1
  rw [abs_of_pos hC] at h2
  linarith
theorem order_identification (D : ℝ → ℝ) (C j k : ℝ)
    (h1 : Tendsto (fun x => x/Real.log x*(x^2*D x/C-1)) atTop (𝓝 (-16*(j-1))))
    (h2 : Tendsto (fun x => x/Real.log x*(x^2*D x/C-1)) atTop (𝓝 (-16*(k-1)))) :
    j=k := by
  have h := tendsto_nhds_unique h1 h2
  linarith
theorem coefficient_identification (D : ℝ → ℝ) (C C' : ℝ)
    (h1 : Tendsto (fun x => x^2*D x) atTop (𝓝 C))
    (h2 : Tendsto (fun x => x^2*D x) atTop (𝓝 C')) : C=C' :=
  tendsto_nhds_unique h1 h2
theorem leading_coefficient_scale (M a b q r j : ℝ) (hM : 0 < M) (hj : 1 < j)
    (hq : q ≠ 0) (hr : r ≠ 0)
    (h : 16*(2*j-2)*M^2*a^2/(q^2*j^2)=16*(2*j-2)*M^2*b^2/(r^2*j^2)) :
    a^2/q^2=b^2/r^2 := by
  have hj0 : j ≠ 0 := by linarith
  have hc : 16*(2*j-2)*M^2/j^2 ≠ 0 := by
    have hpos : 0 < 2*j-2 := by linarith
    positivity
  apply (mul_right_inj' hc).mp
  calc
    (16*(2*j-2)*M^2/j^2)*(a^2/q^2) = 16*(2*j-2)*M^2*a^2/(q^2*j^2) := by ring
    _ = 16*(2*j-2)*M^2*b^2/(r^2*j^2) := h
    _ = (16*(2*j-2)*M^2/j^2)*(b^2/r^2) := by ring
end M15.Semantic502Replay.EWMagneticAsymptotic


/- Historical replay: EWGeometricRigidity.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWGeometricRigidity

theorem angular_curvature_rigidity (K : ℝ) (R p Q : ℝ → ℝ)
    (h : ∀ x, R x^2*Q x=K-(p x)^2)
    (hp : Tendsto p atTop (𝓝 1))
    (hQ : Tendsto (fun x => R x^2*Q x) atTop (𝓝 0)) :
    K=1 := by
  have hh : Tendsto (fun x => R x^2*Q x+(p x)^2) atTop (𝓝 1) := by
    simpa using hQ.add (hp.pow 2)
  have he : (fun x => R x^2*Q x+(p x)^2) = fun _ : ℝ => K := by
    funext x
    rw [h]
    ring
  rw [he] at hh
  exact tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K)) hh

theorem coordinate_speed_bound (N Nmax t v : ℝ)
    (hN : 0 < N) (hmax : N ≤ Nmax) (ht : t ≥ 0)
    (hv : 0 ≤ v) (hc : v^2 ≤ N^2*t^2) :
    v ≤ Nmax*t := by
  have hn : 0 ≤ N*t := by positivity
  have h1 : v ≤ N*t := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < v+N*t by linarith)]
  exact h1.trans (mul_le_mul_of_nonneg_right hmax ht)

theorem affine_time_velocity_bound (N Nmin E T : ℝ)
    (hN : 0 < Nmin) (hmin : Nmin ≤ N) (hE : E=N^2*T) :
    |T| ≤ |E|/Nmin^2 := by
  have hn : 0 < N := hN.trans_le hmin
  have hs : Nmin^2 ≤ N^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ N+Nmin by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < Nmin^2)).2
  rw [hE, abs_mul, abs_of_nonneg (sq_nonneg N)]
  simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hs (abs_nonneg T))

theorem affine_spatial_speed_bound (N Nmin E T W k : ℝ)
    (hN : 0 < Nmin) (hmin : Nmin ≤ N)
    (hE : E=N^2*T) (hk : W-N^2*T^2=k) :
    W ≤ k+E^2/Nmin^2 := by
  have hn : 0 < N := hN.trans_le hmin
  have hs : Nmin^2 ≤ N^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ N+Nmin by positivity)]
  have he : N^2*T^2=E^2/N^2 := by
    rw [hE]
    field_simp [hn.ne'] <;> ring
  have hle : E^2/N^2 ≤ E^2/Nmin^2 :=
    div_le_div_of_nonneg_left (sq_nonneg E) (by positivity) hs
  linarith

theorem throat_calibration (a beta q : ℝ) (ha : 0 < a) (hb : 0 < beta)
    (hq : q=1/(a*beta^2)) (hcal : a*q=1) :
    beta=1 := by
  rw [hq] at hcal
  field_simp [ha.ne',hb.ne'] at hcal
  rcases hcal with h|h <;> linarith

end M15.Semantic502Replay.EWGeometricRigidity



/- Historical replay: EWGaussBonnet.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter Set
open scoped Topology
namespace M15.Semantic502Replay.EWGaussBonnet
def invariant (q R : ℝ) := q^2/R^4
def coeff1 (k A q : ℝ) := 4*k*A/q^2
theorem coeff_positive (j a q : ℝ) (hj : 1 < j) (ha : 0 < a) (hq : q ≠ 0) :
    0 < coeff1 (2*j-2) (a^2/j^2) q := by
  have hk : 0 < 2*j-2 := by linarith
  have hj0 : 0 < j := by linarith
  unfold coeff1
  positivity
theorem shape_product (a h p : ℝ) :
    (a*h)^2*(1-(p/Real.sqrt (1+p^2))^2)=a^2*h^2/(1+p^2) := by
  have hp : 0 < 1+p^2 := by positivity
  rw [div_pow,Real.sq_sqrt hp.le]
  field_simp [hp.ne'] <;> ring
theorem order_recovery (j : ℝ) : 1-(-4*(2*j-2))/8=j := by ring
theorem order_unique (j k L : ℝ) (hj : L= -4*(2*j-2)) (hk : L= -4*(2*k-2)) :
    j=k := by linarith
theorem coupling_rhs_neg (R Rpp sig : ℝ) (hR : 0 < R) (hRpp : 0 ≤ Rpp) (hs : sig ≠ 0) :
    -(4*R^3*Rpp+sig^2)/(8*R^2)<0 := by
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hp : 0 ≤ 4*R^3*Rpp := by positivity
  nlinarith [sq_pos_of_ne_zero hs]
theorem shape_derivative (R Rp Rpp : ℝ) (hp : Rp ≠ 0) (hR : R ≠ 0) :
    (Rp*(1-Rp^2)-2*R*Rp*Rpp)/Rp - R*(1-Rp^2)/R = -2*R*Rpp := by
  field_simp [hp,hR] <;> ring
theorem two_end_obstruction (Dplus Dminus I : ℝ) (hI : 0 < I)
    (h : Dplus-Dminus= -I) : Dplus ≠ 0 ∨ Dminus ≠ 0 := by
  by_contra! hn
  linarith [hn.1,hn.2]
theorem derivative_divergence (A D R b : ℝ) (hA : 0 < A) (hD : D ≠ 0)
    (hR : 0 < R) (hb : b=A/R^2) :
    |D/b|=|D|/A*R^2 := by
  rw [hb,abs_div,abs_of_pos (by positivity : 0 < A/R^2)]
  field_simp [hA.ne',hR.ne'] <;> ring
end M15.Semantic502Replay.EWGaussBonnet


/- Historical replay: EWIsraelOrder.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWIsraelOrder

-- Theorem ew-israel: the three stress components as linear combinations of
-- the angular and radial curvature test-function integrals.
theorem shell_stress_limits (K V : ℕ → ℝ) (M a f : ℝ)
    (hK : Tendsto K atTop (𝓝 0))
    (hV : Tendsto V atTop (𝓝 (2/a*f))) :
    Tendsto (fun n => M^2*(K n-2*V n)) atTop (𝓝 (-4*M^2/a*f)) ∧
    Tendsto (fun n => -M^2*K n) atTop (𝓝 0) ∧
    Tendsto (fun n => M^2*V n) atTop (𝓝 (2*M^2/a*f)) := by
  constructor
  · convert (hK.sub (hV.const_mul 2)).const_mul (M^2) using 1 <;> ring
  constructor
  · simpa using hK.const_mul (-M^2)
  · convert hV.const_mul (M^2) using 1 <;> ring

theorem shell_radial_error (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ p*(1-p) ∧ p*(1-p) ≤ 1-p^2 := by
  constructor
  · exact mul_nonneg h0 (sub_nonneg.mpr h1)
  · nlinarith

theorem israel_mixed_components (a M : ℝ) (ha : a ≠ 0) :
    -M^2*(0-4/a)=4*M^2/a ∧ -M^2*(2/a-4/a)=2*M^2/a := by
  constructor <;> field_simp [ha] <;> ring

-- Equation ew-p-order: positivity of the exact implicit differentiation.
theorem order_derivative_positive (u j gamma gp gpp D H : ℝ)
    (hu : 0 < u) (hj : 0 ≤ j) (hg : 0 < gamma) (hgp : 0 < gp)
    (hD : 0 < D) (hH : 1 < H) (hc : gamma*gpp < gp^2) :
    0 < (H-1)*(2/D)*(2*gp/u+2*gamma/u^2+2*j*(gp^2-gamma*gpp)) := by
  have h1 : 0 < 2*gp/u := by positivity
  have h2 : 0 < 2*gamma/u^2 := by positivity
  have h3 : 0 ≤ 2*j*(gp^2-gamma*gpp) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc.le)
  exact mul_pos (mul_pos (sub_pos.mpr hH) (by positivity)) (by linarith)

theorem areal_kernel_order (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    1/(q*Real.sqrt (1+q^2)) < 1/(p*Real.sqrt (1+p^2)) := by
  have hq : 0 < q := hp.trans hpq
  have hps : 0 < Real.sqrt (1+p^2) := by positivity
  have hqs : 0 < Real.sqrt (1+q^2) := by positivity
  have hs : Real.sqrt (1+p^2) ≤ Real.sqrt (1+q^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < q+p by positivity)]
  have hd : p*Real.sqrt (1+p^2) < q*Real.sqrt (1+q^2) :=
    (mul_lt_mul_of_pos_right hpq hps).trans_le (mul_le_mul_of_nonneg_left hs hq.le)
  apply (div_lt_div_iff₀ (by positivity : 0 < q*Real.sqrt (1+q^2))
    (by positivity : 0 < p*Real.sqrt (1+p^2))).2
  simpa using hd

end M15.Semantic502Replay.EWIsraelOrder



/- Historical replay: EWCurvatureObstruction.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWCurvatureObstruction
theorem angular_inequality (F K V R Rp Fp T : ℝ)
    (hF : 0 < F) (hR : 0 < R) (hp : 0 < Rp) (hT : 0 ≤ T)
    (h : F*(K-V)=T+Rp/R*Fp) :
    Fp/F ≤ R*(K-V)/Rp := by
  apply (div_le_div_iff₀ hF hp).2
  have hh : F*(K-V)*R=T*R+Rp*Fp := by
    calc
      _ = (T+Rp/R*Fp)*R := by rw [h]
      _ = _ := by field_simp [hR.ne'] <;> ring
  nlinarith [mul_nonneg hT hR.le]
theorem exact_D (a h p q b : ℝ) (ha : a ≠ 0) (hh : h ≠ 0) (hp : p ≠ 0)
    (hb : h^2*b=h*q-p^2) :
    (1-(p/Real.sqrt (1+p^2))^2-h*q/(1+p^2)^2) /
      (a*h*(p/Real.sqrt (1+p^2))) =
    (1-h^2*b)/(a*h*p*(Real.sqrt (1+p^2))^3) := by
  have hpos : 0 < 1+p^2 := by positivity
  have hs : Real.sqrt (1+p^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq := Real.sq_sqrt hpos.le
  field_simp [ha,hh,hp,hs,hpos.ne']
  rw [hb]
  have h4 : Real.sqrt (1+p^2)^4 = (1+p^2)^2 := by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,hsq]
  linear_combination (a*h*p*((1+p^2)^2-(1+p^2)*(h*q)))*h4
theorem log_rate (a : ℝ) (ha : 0 < a) :
    Tendsto (fun R : ℝ => Real.log (R/a)/R) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop
  have ht := h.tendsto_div_nhds_zero
  have he : Tendsto (fun R : ℝ => R/a) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using
      (tendsto_id.const_mul_atTop (inv_pos.mpr ha))
  have hh := (ht.comp he).div_const a
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with R hR
  simp only [Function.comp_apply, id_eq]
  field_simp [ha.ne',hR] <;> ring
theorem incompatible_rates (f g : ℝ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : Tendsto g atTop (𝓝 0))
    (hl : ∀ᶠ R in atTop, c ≤ f R)
    (hu : ∀ᶠ R in atTop, f R ≤ C*(g R)^2) : False := by
  have hlim : Tendsto (fun R => C*(g R)^2) atTop (𝓝 0) := by
    simpa using (hg.pow 2).const_mul C
  have hs := hl.and hu
  have hb : ∀ᶠ R in atTop, c ≤ C*(g R)^2 := hs.mono fun R h => h.1.trans h.2
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb
  linarith
theorem vacuum_obstruction (F : ℝ → ℝ) (a c C : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : ∀ᶠ R in atTop, c/(R^2*(Real.log (R/a))^2) ≤ F R)
    (hu : ∀ᶠ R in atTop, F R ≤ C/R^4) : False := by
  apply incompatible_rates (fun R => F R*(R^2*(Real.log (R/a))^2))
    (fun R => Real.log (R/a)/R) c C hc hC (log_rate a ha)
  · filter_upwards [hl,eventually_gt_atTop a] with R hR hRa
    have hpos : 0 < R := ha.trans hRa
    have hlog : 0 < Real.log (R/a) := Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hRa))
    exact (div_le_iff₀ (by positivity : 0 < R^2*(Real.log (R/a))^2)).mp hR
  · filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with R hR hRp
    have h := mul_le_mul_of_nonneg_right hR (show 0 ≤ R^2*(Real.log (R/a))^2 by positivity)
    convert h using 1
    field_simp [hRp.ne'] <;> ring
end M15.Semantic502Replay.EWCurvatureObstruction


/- Historical replay: EWThinShellLimit.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWThinShellLimit
theorem growth (u w : ℝ) (hu : u ≠ 0) (hw : 1 < w) :
    Tendsto (fun j : ℕ => 1+u^2/2*w^(2*j)) atTop atTop := by
  have hh : 1 < w^2 := by nlinarith
  have hg := tendsto_pow_atTop_atTop_of_one_lt hh
  have hpos : 0 < u^2/2 := by positivity
  have hg' : Tendsto (fun n : ℕ => u^2/2*(w^2)^n) atTop atTop := hg.const_mul_atTop hpos
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hg' b] with n hn
  rw [pow_mul]
  change b ≤ 1+u^2/2*(w^2)^n
  linarith
theorem inverse_distance_error (a H ℓ e : ℝ) (ha : 0 < a)
    (h : a*(H-1) ≤ ℓ) (h' : ℓ ≤ a*(H-1)+e) :
    |a*H-(a+ℓ)| ≤ e := by
  rw [abs_of_nonpos (by linarith)]
  linarith
theorem tail_bound (a ε deriv mass : ℝ) (ha : 0 < a)
    (hd : deriv ≤ 1) (hm : mass ≤ (2/a)*(1-deriv)) :
    mass ≤ 2/a-2/a*deriv := by linarith
theorem concentration_error (M m tail inner outer : ℝ) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (ht : 0 ≤ tail) (hi : 0 ≤ inner) (ho : 0 ≤ outer) (h : tail ≤ m) :
    inner*(m-tail)+outer*tail+M*|m-M| ≤ inner*m+outer*tail+M*|m-M| := by
  nlinarith [mul_nonneg hi ht]
theorem form_error_limit (m tail : ℕ → ℝ) (M C : ℝ)
    (hm : Tendsto m atTop (𝓝 M)) (ht : Tendsto tail atTop (𝓝 0)) :
    Tendsto (fun n => C*tail n+C*|m n-M|) atTop (𝓝 0) := by
  have h1 := ht.const_mul C
  have hconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
  have h2 := ((hm.sub hconst).abs).const_mul C
  simpa using h1.add h2
theorem resolvent_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B : H →L[ℂ] H) (u v f : H) (c e : ℝ) (hc : 0 < c)
    (hA : A u=f) (hB : B v=f)
    (hco : ∀ x, c*‖x‖ ≤ ‖A x‖)
    (he : ‖A-B‖ ≤ e) :
    ‖u-v‖ ≤ e/c*‖v‖ := by
  have hh := hco (u-v)
  have hEq : A (u-v) = (B-A) v := by simp [hA,hB]
  rw [hEq] at hh
  have hnorm : ‖B-A‖ ≤ e := by rw [norm_sub_rev]; exact he
  have h1 := (B-A).le_opNorm v
  have h2 := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
  have h3 : c*‖u-v‖ ≤ e*‖v‖ := hh.trans (h1.trans h2)
  have h4 := (le_div_iff₀ hc).2 (show ‖u-v‖*c ≤ e*‖v‖ by linarith [mul_comm c ‖u-v‖])
  calc
    ‖u-v‖ ≤ e*‖v‖/c := h4
    _ = e/c*‖v‖ := by ring 
end M15.Semantic502Replay.EWThinShellLimit


/- Historical replay: EWRadialTraceIntegral.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace M15.Semantic502Replay.EWRadialTraceIntegral

-- Proposition ew-spectral-trace, equations ew-v-integral and ew-v-bs.
-- p and q are the first and second proper-distance derivatives of R.
theorem radial_second_mass (p q : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : ∀ x, 0 ≤ q x)
    (h0 : p 0=0) (hLim : Tendsto p atTop (𝓝 1)) :
    IntegrableOn q (Ioi (0:ℝ)) ∧ (∫ x in Ioi (0:ℝ), q x)=1 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg'
    (a := (0:ℝ)) (fun x _ => hp x) (fun x _ => hq x) hLim
  refine ⟨hi,?_⟩
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun x _ => hp x) hi hLim
  simpa [h0] using he

theorem radial_potential_integrable (a : ℝ) (ha : 0 < a) (R q : ℝ → ℝ)
    (hR : ∀ x, a ≤ R x) (hq : ∀ x, 0 ≤ q x)
    (hRc : Continuous R) (hqc : Continuous q)
    (hi : IntegrableOn q (Ioi (0:ℝ))) :
    IntegrableOn (fun x => q x/R x) (Ioi (0:ℝ)) := by
  have hRp : ∀ x, 0 < R x := fun x => ha.trans_le (hR x)
  have hc : Continuous (fun x => q x/R x) :=
    hqc.div hRc (fun x => (hRp x).ne')
  have hia : Integrable (fun x => q x/a) (volume.restrict (Ioi (0:ℝ))) :=
    hi.div_const a
  apply hia.mono' hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hq x) (hRp x).le)]
  exact div_le_div_of_nonneg_left (hq x) ha (hR x)

theorem radial_potential_trace_identity (a : ℝ) (ha : 0 < a)
    (R p q : ℝ → ℝ)
    (hR : ∀ x, a ≤ R x)
    (hRp : ∀ x, HasDerivAt R (p x) x)
    (hpq : ∀ x, HasDerivAt p (q x) x)
    (hqc : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (hp0 : p 0=0) (hpLim : Tendsto p atTop (𝓝 1))
    (hp01 : ∀ x ≥ 0, 0 ≤ p x ∧ p x ≤ 1)
    (hInv : Tendsto (fun x => (R x)⁻¹) atTop (𝓝 0)) :
    IntegrableOn (fun x => (p x/R x)^2) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ), q x/R x) =
      ∫ x in Ioi (0:ℝ), (p x/R x)^2 := by
  have hpos : ∀ x, 0 < R x := fun x => ha.trans_le (hR x)
  have hRc : Continuous R := continuous_iff_continuousAt.mpr
    (fun x => (hRp x).continuousAt)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr
    (fun x => (hpq x).continuousAt)
  have hmass := radial_second_mass p q hpq hq hp0 hpLim
  have hV := radial_potential_integrable a ha R q hR hq hRc hqc hmass.1
  have hder (x : ℝ) : HasDerivAt (fun y => -(R y)⁻¹) (p x/(R x)^2) x := by
    have hd := ((hRp x).inv (hpos x).ne').neg
    convert hd using 1 <;> ring
  have hdom : IntegrableOn (fun x => p x/(R x)^2) (Ioi (0:ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hder x)
      (fun x hx => div_nonneg (hp01 x hx.le).1 (sq_nonneg _))
      (by simpa using hInv.neg)
  have hcont : Continuous (fun x => (p x/R x)^2) :=
    (hpc.div hRc (fun x => (hpos x).ne')).pow 2
  have hsq : IntegrableOn (fun x => (p x/R x)^2) (Ioi (0:ℝ)) := by
    apply hdom.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh := hp01 x (le_of_lt hx)
    have hp2 : (p x)^2 ≤ p x := by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow]
    exact div_le_div_of_nonneg_right hp2 (sq_nonneg _)
  have hlog (x : ℝ) : HasDerivAt (fun y => p y/R y)
      (q x/R x-(p x/R x)^2) x := by
    have hd := (hpq x).div (hRp x) (hpos x).ne'
    convert hd using 1 <;> field_simp [(hpos x).ne'] <;> ring
  have hlim : Tendsto (fun x => p x/R x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hpLim.mul hInv
  have hdint : IntegrableOn (fun x => q x/R x-(p x/R x)^2) (Ioi (0:ℝ)) :=
    hV.sub hsq
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0:ℝ)) (fun x _ => hlog x) hdint hlim
  rw [integral_sub hV hsq] at h
  simp [hp0] at h
  exact ⟨hsq,sub_eq_zero.mp h⟩

end M15.Semantic502Replay.EWRadialTraceIntegral


/- Historical replay: EWRealScattering.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/
noncomputable section
open Filter
open scoped Topology
namespace M15.Semantic502Replay.EWRealScattering

theorem first_moment_tends_zero (M : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hM : ∀ n, 0 ≤ M n)
    (tail : ℝ → ℕ → ℝ)
    (ht : ∀ ε > 0, Tendsto (tail ε) atTop (𝓝 0))
    (hb : ∀ ε > 0, ∀ n, M n ≤ ε/a+tail ε n) :
    Tendsto M atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  have he : 0 < a*δ/2 := by positivity
  have hh := Metric.tendsto_atTop.mp (ht (a*δ/2) he) (δ/2) (by positivity)
  obtain ⟨N,hN⟩ := hh
  refine ⟨N, ?_⟩
  intro n hn
  have htail := hN n hn
  rw [Real.dist_eq, sub_zero] at htail ⊢
  rw [abs_of_nonneg (hM n)]
  have hbound := hb (a*δ/2) he n
  have heq : a*δ/2/a=δ/2 := by field_simp [ha.ne'] <;> ring
  rw [heq] at hbound
  linarith [le_abs_self (tail (a*δ/2) n)]

theorem jost_product_error (m d w : ℂ) (e f B : ℝ)
    (hm : ‖m-1‖ ≤ e) (hd : ‖d-w‖ ≤ f) (hw : ‖w‖ ≤ B) :
    ‖m*d-w‖ ≤ e*(B+f)+f := by
  have h0 : 0 ≤ e := (norm_nonneg _).trans hm
  have h1 : ‖d‖ ≤ B+f := by
    calc
      ‖d‖ = ‖w+(d-w)‖ := by congr 1; ring
      _ ≤ ‖w‖+‖d-w‖ := norm_add_le _ _
      _ ≤ B+f := add_le_add hw hd
  calc
    ‖m*d-w‖ = ‖(m-1)*d+(d-w)‖ := by congr 1; ring
    _ ≤ ‖(m-1)*d‖+‖d-w‖ := norm_add_le _ _
    _ = ‖m-1‖*‖d‖+‖d-w‖ := by rw [norm_mul]
    _ ≤ e*(B+f)+f := add_le_add
      (mul_le_mul hm h1 (norm_nonneg _) h0) hd

theorem stable_denominator (z w : ℂ) (b e : ℝ)
    (hb : 0 < b) (he : e ≤ b/2) (hw : b ≤ ‖w‖)
    (h : ‖w-z‖ ≤ e) : b/2 ≤ ‖z‖ := by
  have hh : ‖w‖ ≤ ‖z‖+‖w-z‖ := by
    calc
      ‖w‖ = ‖z+(w-z)‖ := by congr 1; ring
      _ ≤ ‖z‖+‖w-z‖ := norm_add_le _ _
  linarith

theorem normalized_transmission_error (z w : ℂ) (b e : ℝ)
    (hb : 0 < b) (he : e ≤ b/2) (hw : b ≤ ‖w‖)
    (h : ‖w-z‖ ≤ e) :
    ‖Complex.I/z-Complex.I/w‖ ≤ 2*e/b^2 := by
  have hz := stable_denominator z w b e hb he hw h
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz
    linarith
  have hw0 : w ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hw
    linarith
  have he0 : 0 ≤ e := (norm_nonneg _).trans h
  have hd : b/2*b ≤ ‖z‖*‖w‖ :=
    mul_le_mul hz hw (by positivity) (norm_nonneg _)
  have heq : Complex.I/z-Complex.I/w=Complex.I*(w-z)/(z*w) := by
    field_simp [hz0,hw0] <;> ring
  rw [heq, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul]
  calc
    ‖w-z‖/(‖z‖*‖w‖) ≤ e/(‖z‖*‖w‖) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ ≤ e/(b/2*b) := div_le_div_of_nonneg_left he0 (by positivity) hd
    _ = 2*e/b^2 := by ring

end M15.Semantic502Replay.EWRealScattering



/- Historical replay: FermionicCostReduction.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/

/-! M15 DEDEKIND_COMPLETE, Proposition ph-F-cost, Theorem ph-F-saturation,
Proposition ph-F-response and Corollary ph-F-calibration.
The finite-dimensional spinor and scalar kernel identities are explicit.
The ordered evolution, Fourier inversion and long-time limit are separate
analytic obligations. -/
noncomputable section
set_option maxHeartbeats 0
namespace M15.Semantic502Replay.FermionicCostReduction

def radicand (Δ w : ℝ) : ℝ := Δ^2-w^2/4
def cost (Δ w : ℝ) : ℝ := Δ-Real.sqrt (radicand Δ w)
def multiplier (Δ ξ : ℝ) : ℝ := 4*Δ/(4*Δ^2+ξ^2)
def norm2 (a b : ℂ) : ℝ := Complex.normSq a+Complex.normSq b
def H₁ (Δ w : ℝ) (a b : ℂ) : ℂ := Δ*b+Complex.I*w*a/2
def H₂ (Δ w : ℝ) (a b : ℂ) : ℂ := Δ*a-Complex.I*w*b/2

theorem mismatch_gauge_invariant (η β f : ℝ) :
    (η+2*f)-2*(β+f)=η-2*β := by ring

theorem radicand_positive (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    0 < radicand Δ w := by
  unfold radicand
  have h := abs_lt.mp hw
  have hp := mul_pos (show 0 < 2*Δ-w by linarith) (show 0 < 2*Δ+w by linarith)
  nlinarith

theorem root_at_most_gap (Δ w : ℝ) (hΔ : 0 ≤ Δ) :
    Real.sqrt (radicand Δ w) ≤ Δ := by
  have h : radicand Δ w ≤ Δ^2 := by unfold radicand; nlinarith [sq_nonneg w]
  calc
    _ ≤ Real.sqrt (Δ^2) := Real.sqrt_le_sqrt h
    _ = Δ := by rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hΔ]

theorem cost_nonnegative (Δ w : ℝ) (hΔ : 0 ≤ Δ) :
    0 ≤ cost Δ w := by
  unfold cost
  linarith [root_at_most_gap Δ w hΔ]

theorem cost_zero_iff (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    cost Δ w = 0 ↔ w=0 := by
  constructor
  · intro h
    have hr := Real.sq_sqrt (radicand_positive Δ w hΔ hw).le
    have he : Real.sqrt (radicand Δ w)=Δ := by unfold cost at h; linarith
    rw [he] at hr
    unfold radicand at hr
    nlinarith
  · rintro rfl
    simp [cost,radicand,Real.sqrt_sq_eq_abs,abs_of_pos hΔ]

theorem cost_even (Δ w : ℝ) :
    cost Δ (-w)=cost Δ w := by
  unfold cost radicand
  rw [show (-w)^2=w^2 by ring]

theorem cost_rationalised (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    cost Δ w=w^2/(4*(Δ+Real.sqrt (radicand Δ w))) := by
  have hp := Real.sqrt_nonneg (radicand Δ w)
  have hr := Real.sq_sqrt (radicand_positive Δ w hΔ hw).le
  change (Real.sqrt (radicand Δ w))^2 = Δ^2-w^2/4 at hr
  unfold cost
  apply (eq_div_iff (show 4*(Δ+Real.sqrt (radicand Δ w)) ≠ 0 by linarith)).2
  linear_combination -4 * hr

theorem cost_quadratic_lower (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    w^2/(8*Δ) ≤ cost Δ w := by
  rw [cost_rationalised Δ w hΔ hw]
  have hp := Real.sqrt_nonneg (radicand Δ w)
  have hq := root_at_most_gap Δ w hΔ.le
  apply (div_le_div_iff₀ (by positivity : 0 < 8*Δ)
    (by linarith : 0 < 4*(Δ+Real.sqrt (radicand Δ w)))).2
  nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hq)]

theorem cost_quadratic_upper (Δ w : ℝ) (hΔ : 0 < Δ) (hw : |w| < 2*Δ) :
    cost Δ w ≤ w^2/(4*Δ) := by
  rw [cost_rationalised Δ w hΔ hw]
  have hp := Real.sqrt_nonneg (radicand Δ w)
  apply (div_le_div_iff₀ (by linarith : 0 < 4*(Δ+Real.sqrt (radicand Δ w)))
    (by positivity : 0 < 4*Δ)).2
  nlinarith [mul_nonneg (sq_nonneg w) hp]

theorem cost_strict_in_abs (Δ u w : ℝ) (hΔ : 0 < Δ)
    (hu : |u| < |w|) (hw : |w| < 2*Δ) :
    cost Δ u < cost Δ w := by
  have hru := radicand_positive Δ u hΔ (lt_trans hu hw)
  have hrw := radicand_positive Δ w hΔ hw
  have hs : u^2<w^2 := by
    have hh := mul_pos (sub_pos.mpr hu)
      (show 0 < |w|+|u| by linarith [abs_nonneg u])
    nlinarith [sq_abs u,sq_abs w]
  have hrr : radicand Δ w < radicand Δ u := by unfold radicand; linarith
  have hroot := Real.sqrt_lt_sqrt hrw.le hrr
  unfold cost
  linarith

theorem induced_inertia_gap (Δ : ℝ) (hΔ : 0 < Δ) :
    (1/(4*Δ))*(2*Δ)=1/2 := by
  field_simp [ne_of_gt hΔ] <;> ring <;> simp

theorem inertia_quadratic_term (Δ w : ℝ) (hΔ : 0 < Δ) :
    (1/(4*Δ))*w^2/2=w^2/(8*Δ) := by
  field_simp [ne_of_gt hΔ] <;> ring <;> simp

theorem cost_polynomial_matching (u : ℝ) :
    let p := u/2+u^2/8+u^3/16+5*u^4/128+7*u^5/256
    (1-p)^2-(1-u) =
      u^6*(21/512+3*u/256+81*u^2/16384+35*u^3/16384+49*u^4/65536) := by
  dsimp
  ring

theorem cost_taylor_rescaling (Δ w : ℝ) (hΔ : 0 < Δ) :
    let u := w^2/(4*Δ^2)
    Δ*(u/2+u^2/8+u^3/16+5*u^4/128+7*u^5/256)=
      w^2/(8*Δ)+w^4/(128*Δ^3)+w^6/(1024*Δ^5)+
      5*w^8/(32768*Δ^7)+7*w^10/(262144*Δ^9) := by
  dsimp
  field_simp [ne_of_gt hΔ] <;> ring <;> simp

theorem spinor_generator_square (Δ w : ℝ) (a b : ℂ) :
    H₁ Δ w (H₁ Δ w a b) (H₂ Δ w a b) = (radicand Δ w : ℂ)*a ∧
    H₂ Δ w (H₁ Δ w a b) (H₂ Δ w a b) = (radicand Δ w : ℂ)*b := by
  unfold H₁ H₂ radicand
  push_cast
  constructor
  · linear_combination ((w:ℂ)^2*a/4)*Complex.I_sq
  · linear_combination ((w:ℂ)^2*b/4)*Complex.I_sq

theorem spinor_positive_projection (Δ w : ℝ) (a : ℂ) :
    H₁ Δ w a (-a)+H₂ Δ w a (-a)=Complex.I*w*a := by
  unfold H₁ H₂
  ring

theorem saturation_forces_zero_mismatch (Δ w : ℝ) (a : ℂ) (ha : a ≠ 0)
    (h : H₁ Δ w a (-a)+H₂ Δ w a (-a)=0) :
    w=0 := by
  rw [spinor_positive_projection] at h
  have h' : Complex.I*(w:ℂ)=0 := (mul_eq_zero.mp h).resolve_right ha
  have hw : (w:ℂ)=0 := (mul_eq_zero.mp h').resolve_left Complex.I_ne_zero
  exact_mod_cast hw

theorem norm_balance_real_coordinates (Δ w ar ai br bi : ℝ) :
    2*(ar*(-Δ*br+w*ai/2)+ai*(-Δ*bi-w*ar/2)+
       br*(-Δ*ar-w*bi/2)+bi*(-Δ*ai+w*br/2)) =
      -4*Δ*(ar*br+ai*bi) := by ring

theorem saturation_defect_real_coordinates (Δ ar ai br bi : ℝ) :
    2*Δ*(ar^2+ai^2+br^2+bi^2)+4*Δ*(ar*br+ai*bi)=
    2*Δ*((ar+br)^2+(ai+bi)^2) := by ring

theorem response_multiplier_pos (Δ ξ : ℝ) (hΔ : 0 < Δ) :
    0 < multiplier Δ ξ := by
  unfold multiplier
  have hden : 0 < 4*Δ^2+ξ^2 := by positivity
  exact div_pos (by positivity) hden

theorem response_multiplier_bound (Δ ξ : ℝ) (hΔ : 0 < Δ) :
    multiplier Δ ξ ≤ 1/Δ := by
  unfold multiplier
  have hd : 0 < 4*Δ^2+ξ^2 := by positivity
  apply (div_le_div_iff₀ hd hΔ).2
  nlinarith [sq_nonneg ξ]

theorem response_local_coefficient (Δ : ℝ) (hΔ : 0 < Δ) :
    multiplier Δ 0/8=1/(8*Δ) := by
  unfold multiplier
  field_simp [ne_of_gt hΔ] <;> ring <;> simp

theorem response_decay_bound (Δ ξ : ℝ) (hΔ : 0 < Δ) (hξ : ξ ≠ 0) :
    multiplier Δ ξ ≤ 4*Δ/ξ^2 := by
  unfold multiplier
  have hp : 0 < ξ^2 := by positivity
  have hd : 0 < 4*Δ^2+ξ^2 := by positivity
  apply (div_le_div_iff₀ hd hp).2
  nlinarith [mul_nonneg hΔ.le (sq_nonneg Δ)]

theorem golden_relative_increment :
    (Real.pi*Real.sqrt 5)*(1/(2*Real.sqrt 5))=Real.pi/2 := by
  have h : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h] <;> ring

end M15.Semantic502Replay.FermionicCostReduction


/- Historical replay: JunctionDefectReduction.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/

/-! M15 DEDEKIND_COMPLETE, Proposition ph-wick-shape, Theorem
ph-junction-maxwell, Proposition ph-F-defect, Corollary ph-F-defect-action,
and Proposition ph-F-circular-obstruction.
Explicit coordinate identities and quantitative scalar/fibre bounds;
the integral Green identity and infinite-dimensional functional calculus
are not claimed by this module. -/
noncomputable section
set_option maxHeartbeats 0
namespace M15.Semantic502Replay.JunctionDefectReduction

def metricNorm (a b : ℂ) : ℝ :=
  Complex.normSq (a-b)+Complex.normSq b
def realPair (a b c d : ℂ) : ℝ :=
  (star (a-b)*(c-d)+star b*d).re
def defect (x : ℝ) : ℝ := 1-4*x^2
def spectralCost (x : ℝ) : ℝ := 1/2-|x|
def circleFrequencySq (x : ℝ) : ℝ := 9/20-x^2

theorem marked_inverse_metric_norm (ar ai br bi : ℝ) :
    ar^2+ai^2-2*(ar*br+ai*bi)+2*(br^2+bi^2)=
    (ar-br)^2+(ai-bi)^2+br^2+bi^2 := by ring

theorem marked_inverse_metric_positive (a b : ℂ) :
    0 ≤ metricNorm a b := by
  unfold metricNorm
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem marked_inverse_metric_zero (a b : ℂ) :
    metricNorm a b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    unfold metricNorm at h
    have h1 := Complex.normSq_nonneg (a-b)
    have h2 := Complex.normSq_nonneg b
    have h3 : Complex.normSq (a-b)=0 := by linarith
    have h4 : Complex.normSq b=0 := by linarith
    have hb : b=0 := Complex.normSq_eq_zero.mp h4
    have hab : a-b=0 := Complex.normSq_eq_zero.mp h3
    exact ⟨by simpa [hb] using hab,hb⟩
  · rintro ⟨rfl,rfl⟩
    simp [metricNorm]

theorem lead_cross_terms_cancel (a b c d p q r s : ℝ) :
    ((a+c)*(a-c)+(b+d)*(b-d))
      + ((p+r)*(p-r)+(q+s)*(q-s)) =
    (a^2+b^2+p^2+q^2)-(c^2+d^2+r^2+s^2) := by ring

theorem marked_left_boundary (ω ar ai br bi cr ci dr di : ℝ) :
    -ω*((ar+cr-br-dr)*(ar-cr-br+dr)
      +(ai+ci-bi-di)*(ai-ci-bi+di)
      +(br+dr)*(br-dr)+(bi+di)*(bi-di)) =
    -ω*((ar-br)^2+(ai-bi)^2+br^2+bi^2
      -((cr-dr)^2+(ci-di)^2+dr^2+di^2)) := by ring

theorem lapse_inverse_real_part (u v : ℝ) (h : u^2+v^2=1) :
    u/(u^2+v^2)=u := by rw [h,div_one]

theorem wick_linear_imaginary_obstruction (x : ℝ)
    (h : (Complex.I*(x:ℂ)).im=0) : x=0 := by
  simpa [Complex.mul_im] using h

theorem junction_density_strict (c ω p q : ℝ)
    (hc : 0 < c) (hω : 0 < ω) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < c*(p+ω^2*q) := by
  exact mul_pos hc (add_pos_of_nonneg_of_pos hp (mul_pos (pow_pos hω _) hq))

theorem outgoing_homogeneous_unique_norm (ω R T E : ℝ)
    (hω : 0 < ω) (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (h : ω*(0-R-T)=E) :
    R=0 ∧ T=0 ∧ E=0 := by
  have hh : 0 ≤ ω*(R+T) := mul_nonneg hω.le (add_nonneg hR hT)
  have hs : ω*(R+T)=0 := by nlinarith
  have hs' : R+T=0 := (mul_eq_zero.mp hs).resolve_left (ne_of_gt hω)
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem junction_flux_deficit (ω I R T E : ℝ) (hω : 0 < ω)
    (hE : 0 < E) (h : ω*(I-R-T)=E) :
    R+T<I := by
  have hp : 0 < ω*(I-R-T) := by rw [h]; exact hE
  have hd : 0 < I-R-T := by
    by_contra hn
    have hnp : I-R-T ≤ 0 := by linarith
    have hh := mul_nonpos_of_nonneg_of_nonpos hω.le hnp
    linarith
  linarith

theorem junction_transmitted_strict (ω I R T E : ℝ) (hω : 0 < ω)
    (hR : 0 ≤ R) (hE : 0 < E) (h : ω*(I-R-T)=E) :
    T<I := by linarith [junction_flux_deficit ω I R T E hω hE h]

theorem defect_nonnegative (x : ℝ) (hx : |x| ≤ 1/2) :
    0 ≤ defect x := by
  unfold defect
  have ha := abs_le.mp hx
  nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) (show 0 ≤ 1/2+x by linarith)]

theorem defect_strict_interior (x : ℝ) (hx : |x| < 1/2) :
    0 < defect x := by
  unfold defect
  have ha := abs_lt.mp hx
  nlinarith [mul_pos (show 0 < 1/2-x by linarith) (show 0 < 1/2+x by linarith)]

theorem defect_zero_endpoints (x : ℝ) :
    defect x=0 ↔ x=1/2 ∨ x= -1/2 := by
  unfold defect
  constructor
  · intro h
    have hp : (x-1/2)*(x+1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem curvature_defect_coefficient (A J Y : ℂ) :
    (J-Y)+(-4*A^2*J+Y)=J*(1-4*A^2) := by ring

theorem spectral_cost_from_defect (x : ℝ) :
    (1-Real.sqrt (1-defect x))/2=spectralCost x := by
  unfold defect spectralCost
  rw [show 1-(1-4*x^2)= (2*x)^2 by ring,Real.sqrt_sq_eq_abs,abs_mul]
  norm_num <;> ring

theorem spectral_cost_strict (x : ℝ) (hx : |x|<1/2) :
    0<spectralCost x := by unfold spectralCost; linarith

theorem circle_frequency_gap (x : ℝ) (hx : |x|≤1/2) :
    1/5≤circleFrequencySq x := by
  have hd := defect_nonnegative x hx
  unfold defect at hd
  unfold circleFrequencySq
  linarith

theorem circle_inverse_frequency_bound (x : ℝ) (hx : |x|≤1/2) :
    1/Real.sqrt (circleFrequencySq x) ≤ Real.sqrt 5 := by
  have hgap := circle_frequency_gap x hx
  have hroot : 0 < Real.sqrt (circleFrequencySq x) :=
    Real.sqrt_pos.2 (by linarith)
  apply (div_le_iff₀ hroot).2
  have h : Real.sqrt (1/5) ≤ Real.sqrt (circleFrequencySq x) := Real.sqrt_le_sqrt hgap
  have hp := Real.sqrt_nonneg (1/5:ℝ)
  have h5 := Real.sqrt_pos.2 (by norm_num : 0 < (5:ℝ))
  have hp' : Real.sqrt 5*Real.sqrt (1/5)=1 := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (5:ℝ))]
    norm_num
  calc
    1 = Real.sqrt 5*Real.sqrt (1/5) := hp'.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h h5.le

theorem circle_frequency_orientation (x κ : ℝ) :
    x^2-(-κ)^2/4=x^2-κ^2/4 := by ring

theorem normalised_spectral_evolution_scalar (t x : ℝ) :
    Real.exp (-t*spectralCost x)=Real.exp (-t/2)*Real.exp (t*|x|) := by
  unfold spectralCost
  rw [← Real.exp_add]
  congr 1
  ring

theorem interior_mass_no_concentration (c C M N M' N' : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hN : 0 < N)
    (hN' : 0 < N') (hlo : c*M ≤ M') (hhi : N' ≤ C*N) :
    0<c*M/(C*N) ∧ c*M/(C*N)≤M'/N' := by
  have hd : 0 < C*N := mul_pos hC hN
  have hp : 0 < c*M := mul_pos hc hM
  have hM' : 0 < M' := lt_of_lt_of_le hp hlo
  refine ⟨div_pos hp hd,?_⟩
  apply (div_le_div_iff₀ hd hN').2
  calc
    c*M*N' ≤ M'*N' := mul_le_mul_of_nonneg_right hlo hN'.le
    _ ≤ M'*(C*N) := mul_le_mul_of_nonneg_left hhi hM'.le

end M15.Semantic502Replay.JunctionDefectReduction


/- Historical replay: CircuitActionReduction.lean, archived repository. Original proof bodies retained except necessary v4.19.0 compatibility adaptations. -/

/-!
M15, DEDEKIND_COMPLETE (2026-12-15), 15.tex SHA256
b2390f9924798802953479dedfc27513e24ac4cfe2dcccd045ee94a5d6cfa4dc.
Scalar and finite-dimensional proof obligations from the axion circuit,
action comparison, Maxwell junction and fermionic variational selection.
Geometric PDE/ODE existence, integral identities and analytic continuation
are not asserted by the algebraic reductions.
-/
noncomputable section
set_option maxHeartbeats 0
namespace M15.Semantic502Replay.CircuitActionReduction

def dimFactor (D : ℝ) : ℝ := 2*(D-1)/(D-2)
def radialScale (D a : ℝ) (k : ℕ) : ℝ := (D-2)*a^k
def circuitXi (w m C : ℝ) : ℝ := 2*(w+2*(2*m+1))^2-4*w^2+C^2
def renAction (B Q Ω : ℝ) : ℝ := Real.pi*Ω*Q^2/B
def fixedFluxAction (Q Ω X : ℝ) : ℝ := Real.pi * Ω * |Q| * Real.sqrt X
def radialBoundary (B u Ω D : ℝ) : ℝ := 4*Ω*(D-1)*B*(1-Real.sqrt (1-u))

theorem dim_factor_excess (D : ℝ) (hD : 2 < D) :
    dimFactor D = 2 + 2/(D-2) := by
  unfold dimFactor
  field_simp [show D-2 ≠ 0 by linarith] <;> ring

theorem dim_factor_above_two (D : ℝ) (hD : 2 < D) :
    2 < dimFactor D := by
  rw [dim_factor_excess D hD]
  have h : 0 < 2/(D-2) := div_pos (by norm_num) (by linarith)
  linarith

theorem dim_factor_strict_decrease (D E : ℝ) (hD : 2 < D) (hDE : D < E) :
    dimFactor E < dimFactor D := by
  rw [dim_factor_excess D hD, dim_factor_excess E (by linarith)]
  have h : 2/(E-2) < 2/(D-2) := by
    apply (div_lt_div_iff₀ (by linarith : 0 < E-2) (by linarith : 0 < D-2)).2
    linarith
  linarith

theorem dim_factor_six : dimFactor 6 = 5/2 := by norm_num [dimFactor]

theorem radial_scale_pos (D a : ℝ) (k : ℕ) (hD : 2 < D) (ha : 0 < a) :
    0 < radialScale D a k := by
  unfold radialScale
  exact mul_pos (by linarith) (pow_pos ha _)

theorem throat_constraint_scaled (D a : ℝ) (k : ℕ) (hD : 2 < D) :
    radialScale D a k ^ 2 * dimFactor D =
    2*(D-1)*(D-2)*a^(2*k) := by
  unfold radialScale dimFactor
  rw [show 2*k=k*2 by omega, pow_mul]
  field_simp [show D-2 ≠ 0 by linarith] <;> ring

theorem admissible_radius_iff (w m : ℝ) (hw : 0 < w) :
    1 < 1/2 + (2*m+1)/w ↔ w < 4*m+2 := by
  constructor
  · intro h
    have ht : 1/2 < (2*m+1)/w := by linarith
    have h' := (lt_div_iff₀ hw).1 ht
    linarith
  · intro h
    have ht : 1/2 < (2*m+1)/w := (lt_div_iff₀ hw).2 (by linarith)
    linarith

theorem spin_phase_radius (w m x : ℝ) (hw : 0 < w)
    (h : w*Real.pi*(2*x-1)/2 = (2*m+1)*Real.pi) :
    x = 1/2 + (2*m+1)/w := by
  have hp := Real.pi_pos
  have h' : w*(2*x-1)/2 = 2*m+1 := by
    have he : (w*(2*x-1)/2)*Real.pi = (2*m+1)*Real.pi := by linear_combination h
    exact mul_right_cancel₀ (ne_of_gt hp) he
  have hh : x-1/2=(2*m+1)/w := (eq_div_iff (ne_of_gt hw)).2 (by nlinarith)
  linarith

theorem spin_phase_radius_direct (w m : ℝ) (hw : 0 < w) :
    w*Real.pi*(2*(1/2+(2*m+1)/w)-1)/2 = (2*m+1)*Real.pi := by
  field_simp [ne_of_gt hw] <;> ring

theorem radius_golden_cosh : (1/2:ℝ)+(2*0+1)/1 = 3/2 := by norm_num

theorem golden_sinh_square (u : ℝ) (h : (3/2:ℝ)^2-u^2=1) :
    u^2=5/4 := by nlinarith

theorem golden_speed_charge_squares (B v q : ℝ)
    (hv : v^2=5*B^2) (hq : q^2=144*B^2) :
    v^2+q^2/16=14*B^2 := by linarith

theorem flux_ratio_from_charges (B v q Q I C : ℝ) (hB : 0 < B)
    (hI : 0 < I) (hv : v^2=5*B^2) (hq : q^2=144*B^2)
    (hQ : Q^2=v^2+q^2/I+B^2*C^2) :
    Q^2/v^2=1+144/(5*I)+C^2/5 := by
  have hb : B^2 ≠ 0 := pow_ne_zero _ (ne_of_gt hB)
  rw [hQ,hv,hq]
  field_simp [ne_of_gt hI,hb,ne_of_gt hB] <;> ring

theorem flux_trace_ratio (C : ℝ) :
    (1:ℝ)+144/(5*16)+C^2/5=(14+C^2)/5 := by ring

theorem action_density_trace_reversal (R v q Q A : ℝ) (hA : A ≠ 0)
    (hR : R=(v^2+q^2/16-Q^2)/(2*A)) :
    -R+(v^2+q^2/16+Q^2)/(2*A)=Q^2/A := by
  rw [hR]
  field_simp [hA] <;> ring

theorem fixed_flux_eliminate_scale (B Q Ω X : ℝ) (hB : 0 < B) (hX : 0 ≤ X)
    (hQ : Q^2=B^2*X) :
    renAction B Q Ω = fixedFluxAction Q Ω X := by
  have hroot : |Q|=B*Real.sqrt X := by
    have hs := Real.sq_sqrt hX
    have ha := sq_abs Q
    have hp : 0 ≤ B*Real.sqrt X := mul_nonneg hB.le (Real.sqrt_nonneg _)
    have hab : 0 ≤ |Q| := abs_nonneg _
    have hh : (B*Real.sqrt X)^2=Q^2 := by rw [mul_pow,hs,hQ]
    have hz : (|Q|-B*Real.sqrt X)*(|Q|+B*Real.sqrt X)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz <;> linarith
  unfold renAction fixedFluxAction
  rw [hQ,hroot]
  calc
    Real.pi * Ω * (B^2*X) / B = Real.pi * Ω * B * X := by
      field_simp [ne_of_gt hB] <;> ring
    _ = Real.pi * Ω * B * (Real.sqrt X)^2 := by rw [Real.sq_sqrt hX]
    _ = _ := by ring

theorem fixed_throat_action_increase (B Ω X Y : ℝ) (hB : 0 < B) (hΩ : 0 < Ω)
    (hXY : X < Y) :
    Real.pi*Ω*B*X < Real.pi*Ω*B*Y := by
  exact mul_lt_mul_of_pos_left hXY (mul_pos (mul_pos Real.pi_pos hΩ) hB)

theorem fixed_flux_action_increase (Q Ω X Y : ℝ) (hQ : Q ≠ 0) (hΩ : 0 < Ω)
    (hX : 0 ≤ X) (hXY : X < Y) :
    fixedFluxAction Q Ω X < fixedFluxAction Q Ω Y := by
  unfold fixedFluxAction
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hX hXY)
    (mul_pos (mul_pos Real.pi_pos hΩ) (abs_pos.mpr hQ))

theorem boundary_rationalisation (u : ℝ) (hu : u ≤ 1) :
    1-Real.sqrt (1-u)=u/(1+Real.sqrt (1-u)) := by
  have h := Real.sq_sqrt (show 0 ≤ 1-u by linarith)
  have hn := Real.sqrt_nonneg (1-u)
  apply (eq_div_iff (show 1+Real.sqrt (1-u) ≠ 0 by linarith)).2
  nlinarith

theorem boundary_decay_bound (B u Ω D : ℝ)
    (hB : 0 ≤ B) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hΩ : 0 ≤ Ω) (hD : 1 ≤ D) :
    0 ≤ radialBoundary B u Ω D ∧ radialBoundary B u Ω D ≤ 4*Ω*(D-1)*B*u := by
  unfold radialBoundary
  rw [boundary_rationalisation u hu']
  have hn := Real.sqrt_nonneg (1-u)
  have hden : 0 < 1+Real.sqrt (1-u) := by linarith
  have hl : u/(1+Real.sqrt (1-u)) ≤ u := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hu hn]
  have hp : 0 ≤ 4*Ω*(D-1)*B := by
    have hd : 0 ≤ D-1 := by linarith
    positivity
  exact ⟨mul_nonneg hp (div_nonneg hu hden.le),mul_le_mul_of_nonneg_left hl hp⟩

theorem six_dimensional_flux (a Q : ℝ) (ha : 0 < a)
    (hQ : Q^2=(4*a^4)^2*(14+dimFactor 6)) :
    |Q|=2*Real.sqrt 66*a^4 := by
  rw [dim_factor_six] at hQ
  have hh : (2*Real.sqrt 66*a^4)^2=Q^2 := by
    rw [hQ]
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (66:ℝ))
    calc
      _ = 4*(Real.sqrt 66)^2*a^8 := by ring
      _ = _ := by rw [hs]; ring
  have hn : 0 ≤ 2*Real.sqrt 66*a^4 := by positivity
  have hab := abs_nonneg Q
  have hsq := sq_abs Q
  have hz : (|Q|-2*Real.sqrt 66*a^4)*(|Q|+2*Real.sqrt 66*a^4)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with hz | hz <;> linarith

theorem opposite_lift_length_from_speed (T v q w x u : ℝ)
    (hv : T*v=2*Real.pi*w*u) (hq : T*q=8*Real.pi*w*x)
    (hxu : x^2-u^2=1) :
    T^2*(v^2+q^2/16)=4*Real.pi^2*w^2*(2*x^2-1) := by
  calc
    _ = (T*v)^2+(T*q)^2/16 := by ring
    _ = _ := by rw [hv,hq]; linear_combination (-4*Real.pi^2*w^2)*hxu

theorem vertical_charge_length (T q : ℝ) (hT : 0 ≤ T) :
    Real.sqrt (T^2*(q^2/16))=T*|q|/4 := by
  have h : T^2*(q^2/16)=(T*|q|/4)^2 := by rw [div_pow,mul_pow,sq_abs]; ring
  rw [h,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0 ≤ T*|q|/4)]

theorem radial_flux_distance (B Q C l : ℝ) (hB : B ≠ 0)
    (h : Q^2=B^2*(C^2+l^2/Real.pi^2)) :
    Q^2/B^2=C^2+l^2/Real.pi^2 := by
  rw [h]
  field_simp [hB,Real.pi_ne_zero] <;> ring

theorem wick_speed_nonzero (v a : ℝ) (k : ℕ) (hv : 0 < v) (ha : 0 < a) :
    0 < v/a^k := div_pos hv (pow_pos ha _)

end M15.Semantic502Replay.CircuitActionReduction


/- New algebraic bridge of Thm. 16.23. No finite-dimensional assumption:
   any complex unital star algebra with an anticommuting pair of self-adjoint
   involutions. The Borel functional calculus that supplies this pair is
   outside the present algebraic lemma. -/
noncomputable section
namespace M15.Semantic502Replay.Clifford
variable {A : Type*} [Ring A] [Algebra ℂ A]

def sigma2 (s1 s3 : A) : A := (-Complex.I) • (s3*s1)

theorem reversed_product (s1 s3 : A) (h1 : s1*s1=1) (h3 : s3*s3=1)
    (hc : s1*s3= -(s3*s1)) : (s3*s1)*(s3*s1)= -1 := by
  calc
    (s3*s1)*(s3*s1) = s3*(s1*s3)*s1 := by simp [mul_assoc]
    _ = -((s3*s3)*(s1*s1)) := by rw [hc]; simp [mul_assoc]
    _ = -1 := by rw [h3,h1,one_mul]

theorem sigma2_square (s1 s3 : A) (h1 : s1*s1=1) (h3 : s3*s3=1)
    (hc : s1*s3= -(s3*s1)) : sigma2 s1 s3 * sigma2 s1 s3 = 1 := by
  rw [sigma2,smul_mul_smul_comm,reversed_product s1 s3 h1 h3 hc]
  have hi : (-Complex.I)*(-Complex.I)= -1 := by linear_combination Complex.I_sq
  rw [hi,neg_one_smul,neg_neg]

theorem sigma1_sigma2 (s1 s3 : A) (h1 : s1*s1=1)
    (hc : s1*s3= -(s3*s1)) : s1*sigma2 s1 s3 = Complex.I • s3 := by
  rw [sigma2,mul_smul_comm,← mul_assoc,hc,neg_mul,mul_assoc,h1,mul_one,smul_neg,neg_smul,neg_neg]

theorem sigma2_sigma1 (s1 s3 : A) (h1 : s1*s1=1) :
    sigma2 s1 s3*s1 = (-Complex.I) • s3 := by
  rw [sigma2,smul_mul_assoc,mul_assoc,h1,mul_one]

theorem sigma2_sigma3 (s1 s3 : A) (h3 : s3*s3=1)
    (hc : s1*s3= -(s3*s1)) : sigma2 s1 s3*s3 = Complex.I • s1 := by
  rw [sigma2,smul_mul_assoc,mul_assoc,hc,mul_neg,← mul_assoc,h3,one_mul,smul_neg,neg_smul,neg_neg]

theorem sigma3_sigma2 (s1 s3 : A) (h3 : s3*s3=1) :
    s3*sigma2 s1 s3 = (-Complex.I) • s1 := by
  rw [sigma2,mul_smul_comm,← mul_assoc,h3,one_mul]

theorem clifford_distinct (s1 s3 : A) (h1 : s1*s1=1) (h3 : s3*s3=1)
    (hc : s1*s3= -(s3*s1)) :
    s1*sigma2 s1 s3+sigma2 s1 s3*s1=0 ∧
    sigma2 s1 s3*s3+s3*sigma2 s1 s3=0 ∧
    s3*s1+s1*s3=0 := by
  rw [sigma1_sigma2 s1 s3 h1 hc,sigma2_sigma1 s1 s3 h1,
      sigma2_sigma3 s1 s3 h3 hc,sigma3_sigma2 s1 s3 h3,hc]
  simp [neg_smul]

theorem sigma3_sigma1 (s1 s3 : A) : s3*s1=Complex.I • sigma2 s1 s3 := by
  rw [sigma2,smul_smul]
  have hi : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
  rw [hi,one_smul]

def spin (s : A) := (-Complex.I/2) • s

theorem spin_square (s : A) (hs : s*s=1) :
    spin s*spin s=(-1/4:ℂ) • (1:A) := by
  rw [spin,smul_mul_smul_comm,hs]
  congr 1
  linear_combination Complex.I_sq / 4

theorem casimir (s1 s3 : A) (h1 : s1*s1=1) (h3 : s3*s3=1)
    (hc : s1*s3= -(s3*s1)) :
    -(spin s1*spin s1+spin (sigma2 s1 s3)*spin (sigma2 s1 s3)+spin s3*spin s3)
      = (3/4:ℂ) • (1:A) := by
  rw [spin_square _ h1,spin_square _ (sigma2_square s1 s3 h1 h3 hc),spin_square _ h3,
      ← add_smul,← add_smul,← neg_smul]
  congr 1
  ring

theorem spin_lie_12 (s1 s3 : A) (h1 : s1*s1=1)
    (hc : s1*s3= -(s3*s1)) :
    spin s1*spin (sigma2 s1 s3)-spin (sigma2 s1 s3)*spin s1=spin s3 := by
  simp only [spin,smul_mul_smul_comm,sigma1_sigma2 s1 s3 h1 hc,sigma2_sigma1 s1 s3 h1,smul_smul,
    ← sub_smul]
  congr 1
  linear_combination (Complex.I/2)*Complex.I_sq

theorem spin_lie_23 (s1 s3 : A) (h3 : s3*s3=1)
    (hc : s1*s3= -(s3*s1)) :
    spin (sigma2 s1 s3)*spin s3-spin s3*spin (sigma2 s1 s3)=spin s1 := by
  simp only [spin,smul_mul_smul_comm,sigma2_sigma3 s1 s3 h3 hc,sigma3_sigma2 s1 s3 h3,smul_smul,
    ← sub_smul]
  congr 1
  linear_combination (Complex.I/2)*Complex.I_sq

theorem spin_lie_31 (s1 s3 : A) (hc : s1*s3= -(s3*s1)) :
    spin s3*spin s1-spin s1*spin s3=spin (sigma2 s1 s3) := by
  simp only [spin,smul_mul_smul_comm,hc,smul_neg,sub_neg_eq_add,← add_smul,sigma2,smul_smul]
  congr 1
  ring

section Star
variable [StarRing A] [StarModule ℂ A]
theorem sigma2_self_adjoint (s1 s3 : A)
    (h1 : star s1=s1) (h3 : star s3=s3) (hc : s1*s3= -(s3*s1)) :
    star (sigma2 s1 s3)=sigma2 s1 s3 := by
  rw [sigma2,star_smul,star_mul,h1,h3,hc]
  simp [smul_neg,Complex.star_def,Complex.conj_I]
end Star
end M15.Semantic502Replay.Clifford


/- New semantic bridges for M15 v502 §§10.2, 10.16, 10.24 and 10.28.
   The explicit axial profile is used, not a free variable satisfying desired
   inequalities. This does not assert Lorentzian or proper-distance order. -/
noncomputable section
namespace M15.Semantic502Replay.ProfileBridges
open M15.Semantic502Replay.EWGlobalGeometry M15.Semantic502Replay.EWProfileStrict
open Set
theorem weight_gt_one_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 < weight u := by
  rcases lt_or_gt_of_ne hu with hn|hp
  · rw [← even_weight u]
    simpa [weight,w,neg_ne_zero.mpr hu] using w_gt_one (-u) (by linarith)
  · simpa [weight,w,hu] using w_gt_one u hp

theorem weight_ge_one (u : ℝ) : 1 ≤ weight u := by
  by_cases hu : u=0
  · simp [hu,weight]
  · exact (weight_gt_one_ne_zero hu).le

theorem profile_quadratic_lower (n : ℕ) (u : ℝ) :
    1+u^2/2 ≤ h n u := by
  have hw : 1 ≤ weight u ^ (2*n) := one_le_pow₀ (weight_ge_one u)
  unfold h
  nlinarith [mul_nonneg (show 0 ≤ u^2/2 by positivity) (sub_nonneg.mpr hw)]

theorem profile_unique_throat (n : ℕ) (u : ℝ) : h n u = 1 ↔ u=0 := by
  constructor
  · intro he
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    linarith [profile_quadratic_lower n u]
  · rintro rfl
    exact throat n

theorem profile_strict_axial_order (m n : ℕ) (hmn : m<n) (u : ℝ) (hu : u ≠ 0) :
    h m u < h n u := by
  have hw := weight_gt_one_ne_zero hu
  have hp : weight u ^ (2*m) < weight u ^ (2*n) := pow_lt_pow_right₀ hw (by omega)
  unfold h
  have hh := mul_lt_mul_of_pos_left hp (show 0 < u^2/2 by positivity)
  linarith

theorem normal_radius_sq_lower (n : ℕ) (u : ℝ) :
    1+u^4/4 ≤ h n u ^ 2-u^2 := by
  have hh := profile_quadratic_lower n u
  have hsq := (sq_le_sq₀ (show 0 ≤ 1+u^2/2 by positivity)
    (le_trans (by positivity) hh)).mpr hh
  nlinarith

def normalRadius (a : ℝ) (n : ℕ) (u : ℝ) := a*Real.sqrt (h n u ^ 2-u^2)

theorem normal_radius_at_throat (a : ℝ) (n : ℕ) : normalRadius a n 0 = a := by
  simp [normalRadius,throat]

theorem normal_radius_strict (a : ℝ) (ha : 0 < a) (n : ℕ) (u : ℝ) (hu : u ≠ 0) :
    a < normalRadius a n u := by
  have hp : 0 < u^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul]; exact pow_pos (sq_pos_of_ne_zero hu) _
  have hh : 1 < h n u^2-u^2 := by linarith [normal_radius_sq_lower n u]
  have hs : 1 < Real.sqrt (h n u^2-u^2) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hh
  unfold normalRadius
  simpa using mul_lt_mul_of_pos_left hs ha

theorem normal_radius_minimum (a : ℝ) (ha : 0 < a) (n : ℕ) (u : ℝ) :
    a ≤ normalRadius a n u ∧ (normalRadius a n u=a ↔ u=0) := by
  by_cases hu : u=0
  · simp [hu,normal_radius_at_throat]
  · have hh := normal_radius_strict a ha n u hu
    exact ⟨hh.le, by simp [hu,ne_of_gt hh]⟩

theorem axial_spacelike (a : ℝ) (ha : 0 < a) (n : ℕ) (u : ℝ) :
    (a*u)^2-(a*h n u)^2 < 0 := by
  have hd : 0 < h n u^2-u^2 := by linarith [normal_radius_sq_lower n u,show 0 ≤ u^4/4 by positivity]
  have hmul := mul_pos (sq_pos_of_ne_zero ha.ne') hd
  nlinarith

-- Every aperture ratio is at most 1/sqrt 2, derived globally.
theorem aperture_universal_upper (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u/h n u ≤ 1/Real.sqrt 2 := by
  have hh : 0 < h n u := lt_of_lt_of_le zero_lt_one (profile_lower n u)
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [div_le_div_iff₀ hh hs,one_mul]
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [sq_nonneg (u-Real.sqrt 2),profile_quadratic_lower n u]

theorem aperture_ratio_strict_order (m n : ℕ) (hmn : m<n) (u : ℝ) (hu : 0 < u) :
    u/h n u < u/h m u := by
  apply div_lt_div_of_pos_left hu (lt_of_lt_of_le zero_lt_one (profile_lower m u))
  exact profile_strict_axial_order m n hmn u hu.ne'

end M15.Semantic502Replay.ProfileBridges


/- New proof of a quantitative Taylor remainder from the historical
   polynomial identity. This gives an actual order-12 bound, not merely
   coefficient matching. -/
noncomputable section
namespace M15.Semantic502Replay.CostBridge
open M15.Semantic502Replay.FermionicCostReduction

def P (u : ℝ) := u/2+u^2/8+u^3/16+5*u^4/128+7*u^5/256
def Q (u : ℝ) := 21/512+3*u/256+81*u^2/16384+35*u^3/16384+49*u^4/65536

theorem small_u_polynomial_bounds (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1/4) :
    0 ≤ P u ∧ P u ≤ 1/2 ∧ 0 ≤ Q u ∧ Q u ≤ 1 := by
  have hu : u ≤ 1 := by linarith
  have h2 : u^2 ≤ u := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hu)]
  have h3 : u^3 ≤ u := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  have h4 : u^4 ≤ u := by nlinarith [mul_le_mul_of_nonneg_left h3 h0]
  have h5 : u^5 ≤ u := by nlinarith [mul_le_mul_of_nonneg_left h4 h0]
  unfold P Q
  refine ⟨by positivity,?_,by positivity,?_⟩ <;> linarith

theorem normalized_remainder (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1/4) :
    0 ≤ 1-Real.sqrt (1-u)-P u ∧
      1-Real.sqrt (1-u)-P u ≤ 2*u^6 := by
  obtain ⟨hp0,hp1,hq0,hq1⟩ := small_u_polynomial_bounds u h0 h1
  have hr : 0 ≤ 1-u := by linarith
  have hsq := Real.sq_sqrt hr
  have hmatch : (1-P u)^2-(1-u)=u^6*Q u := cost_polynomial_matching u
  have hs := Real.sqrt_nonneg (1-u)
  have hden : 1/2 ≤ 1-P u+Real.sqrt (1-u) := by linarith
  have hprod : (1-Real.sqrt (1-u)-P u)*(1-P u+Real.sqrt (1-u))=u^6*Q u := by
    nlinarith
  have hpos : 0 < 1-P u+Real.sqrt (1-u) := by linarith
  have hnonneg : 0 ≤ 1-Real.sqrt (1-u)-P u := by
    apply nonneg_of_mul_nonneg_left ?_ hpos
    rw [hprod]
    positivity
  refine ⟨hnonneg,?_⟩
  -- more directly compare the product with the half-denominator lower bound
  have hmul := mul_le_mul_of_nonneg_left hden hnonneg
  rw [hprod] at hmul
  have hq := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ u^6 by positivity)
  linarith

theorem cost_order_twelve (g w : ℝ) (hg : 0 < g) (hw : |w| ≤ g) :
    let p := w^2/(8*g)+w^4/(128*g^3)+w^6/(1024*g^5)+
      5*w^8/(32768*g^7)+7*w^10/(262144*g^9)
    0 ≤ cost g w-p ∧ cost g w-p ≤ w^12/(2048*g^11) := by
  let u := w^2/(4*g^2)
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1/4 := by
    unfold u
    apply (div_le_iff₀ (show 0 < 4*g^2 by positivity)).2
    have hh : w^2 ≤ g^2 := by
      have h := (sq_le_sq₀ (abs_nonneg w) hg.le).2 hw
      simpa only [sq_abs] using h
    linarith
  have hrad : radicand g w = g^2*(1-u) := by
    unfold radicand u
    field_simp [hg.ne']
    ring
  have he : cost g w = g*(1-Real.sqrt (1-u)) := by
    unfold cost
    rw [hrad,Real.sqrt_mul (sq_nonneg g),Real.sqrt_sq hg.le]
    ring
  have hp : g*P u = w^2/(8*g)+w^4/(128*g^3)+w^6/(1024*g^5)+
      5*w^8/(32768*g^7)+7*w^10/(262144*g^9) := cost_taylor_rescaling g w hg
  have h := normalized_remainder u hu0 hu1
  have hupper : g*(2*u^6)=w^12/(2048*g^11) := by
    unfold u
    field_simp [hg.ne']
    ring
  dsimp only
  rw [he,← hp,← hupper]
  constructor
  · nlinarith [mul_nonneg hg.le h.1]
  · nlinarith [mul_le_mul_of_nonneg_left h.2 hg.le]
end M15.Semantic502Replay.CostBridge


/- New proof of the global integer minimization in M15 Theorem 17.9.
   All winding numbers and spin-return indices, not a finite enumeration.
   The reduced action formulas and allowed circular sector are the model. -/
noncomputable section
namespace M15.Semantic502Replay.ActionBridge
open M15.Semantic502Replay.CircuitActionReduction

theorem xi_minimum (w m : ℕ) (hw : 1 ≤ w) (hfit : w < 4*m+2) (C : ℝ) :
    circuitXi 1 0 C ≤ circuitXi w m C ∧
    (circuitXi w m C=circuitXi 1 0 C ↔ w=1 ∧ m=0) := by
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hwm : w ≤ 4*m+1 := by omega
  have hwmr : (w:ℝ) ≤ 4*(m:ℝ)+1 := by exact_mod_cast hwm
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hcoef : 0 < 16*(m:ℝ)+6-2*(w:ℝ) := by linarith
  have he : circuitXi w m C-circuitXi 1 0 C =
      ((w:ℝ)-1)*(16*(m:ℝ)+6-2*(w:ℝ)) + 32*(m:ℝ)^2+48*(m:ℝ) := by
    unfold circuitXi
    ring
  have h0 : 0 ≤ ((w:ℝ)-1)*(16*(m:ℝ)+6-2*(w:ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hw1) hcoef.le
  have hm0 : 0 ≤ 32*(m:ℝ)^2+48*(m:ℝ) := by positivity
  refine ⟨by linarith,?_⟩
  constructor
  · intro hh
    have hm1 : (m:ℝ)=0 := by nlinarith
    have hprod : ((w:ℝ)-1)*(16*(m:ℝ)+6-2*(w:ℝ))=0 := by nlinarith
    have hw' := (mul_eq_zero.mp hprod).resolve_right hcoef.ne'
    exact ⟨by exact_mod_cast (sub_eq_zero.mp hw'), by exact_mod_cast hm1⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem xi_minimum_value (C : ℝ) : circuitXi 1 0 C=14+C^2 := by
  unfold circuitXi
  ring

theorem xi_strict_except_golden (w m : ℕ) (hw : 1 ≤ w) (hfit : w<4*m+2)
    (hne : ¬ (w=1 ∧ m=0)) (C : ℝ) : circuitXi 1 0 C<circuitXi w m C := by
  obtain ⟨h,he⟩ := xi_minimum w m hw hfit C
  exact lt_of_le_of_ne h (fun eq => hne (he.mp eq.symm))

theorem fixed_throat_unique_minimizer (w m : ℕ) (hw : 1 ≤ w) (hfit : w<4*m+2)
    (B Ω C : ℝ) (hB : 0 < B) (hΩ : 0 < Ω) (hne : ¬ (w=1 ∧ m=0)) :
    Real.pi*Ω*B*circuitXi 1 0 C < Real.pi*Ω*B*circuitXi w m C :=
  fixed_throat_action_increase B Ω _ _ hB hΩ (xi_strict_except_golden w m hw hfit hne C)

theorem fixed_flux_unique_minimizer (w m : ℕ) (hw : 1 ≤ w) (hfit : w<4*m+2)
    (Q Ω C : ℝ) (hQ : Q ≠ 0) (hΩ : 0 < Ω) (hne : ¬ (w=1 ∧ m=0)) :
    fixedFluxAction Q Ω (circuitXi 1 0 C)<fixedFluxAction Q Ω (circuitXi w m C) := by
  apply fixed_flux_action_increase Q Ω _ _ hQ hΩ
  · rw [xi_minimum_value]
    positivity
  · exact xi_strict_except_golden w m hw hfit hne C

end M15.Semantic502Replay.ActionBridge

#print axioms M15.Semantic502Replay.EWGlobalGeometry.throat
#print axioms M15.Semantic502Replay.EWGlobalGeometry.even_weight
#print axioms M15.Semantic502Replay.EWGlobalGeometry.even_profile
#print axioms M15.Semantic502Replay.EWGlobalGeometry.profile_lower
#print axioms M15.Semantic502Replay.EWGlobalGeometry.first_profile
#print axioms M15.Semantic502Replay.EWGlobalGeometry.slope_square
#print axioms M15.Semantic502Replay.EWGlobalGeometry.slope_subunit
#print axioms M15.Semantic502Replay.EWGlobalGeometry.radial_derivative
#print axioms M15.Semantic502Replay.EWGlobalGeometry.first_member_radius
#print axioms M15.Semantic502Replay.EWGlobalGeometry.mass_aspect
#print axioms M15.Semantic502Replay.EWProfileStrict.sinh_gt_id
#print axioms M15.Semantic502Replay.EWProfileStrict.sinh_log_numerator
#print axioms M15.Semantic502Replay.EWProfileStrict.w_gt_one
#print axioms M15.Semantic502Replay.EWProfileStrict.w_deriv
#print axioms M15.Semantic502Replay.EWProfileStrict.w_deriv_pos
#print axioms M15.Semantic502Replay.EWProfileStrict.y_deriv
#print axioms M15.Semantic502Replay.EWProfileStrict.y_deriv_lower
#print axioms M15.Semantic502Replay.EWProfileStrict.slope_strict
#print axioms M15.Semantic502Replay.EWIntrinsicJets.scale_recovery
#print axioms M15.Semantic502Replay.EWIntrinsicJets.order_recovery
#print axioms M15.Semantic502Replay.EWIntrinsicJets.spectral_order
#print axioms M15.Semantic502Replay.EWIntrinsicJets.variance_recovery
#print axioms M15.Semantic502Replay.EWIntrinsicJets.moment_four_recovery
#print axioms M15.Semantic502Replay.EWIntrinsicJets.convolution_four
#print axioms M15.Semantic502Replay.EWIntrinsicJets.fifth_order_quartic
#print axioms M15.Semantic502Replay.EWIntrinsicJets.rank_eigen_separation
#print axioms M15.Semantic502Replay.EWIntrinsicJets.angular_sign_jet
#print axioms M15.Semantic502Replay.EWIntrinsicJets.intrinsic_pair_unique
#print axioms M15.Semantic502Replay.EWSourceReconstruction.magnetic_pos
#print axioms M15.Semantic502Replay.EWSourceReconstruction.stress_reconstruction
#print axioms M15.Semantic502Replay.EWSourceReconstruction.opposite_kinetic_sign
#print axioms M15.Semantic502Replay.EWSourceReconstruction.throat_kinetic
#print axioms M15.Semantic502Replay.EWSourceReconstruction.coefficient_positive
#print axioms M15.Semantic502Replay.EWSourceReconstruction.fixed_scale_unique
#print axioms M15.Semantic502Replay.EWSourceReconstruction.dilation_iterate
#print axioms M15.Semantic502Replay.EWSourceReconstruction.dilation_obstruction
#print axioms M15.Semantic502Replay.EWSourceReconstruction.maxwell_obstruction
#print axioms M15.Semantic502Replay.EWScalarTensor.coupling_pos
#print axioms M15.Semantic502Replay.EWScalarTensor.coupling_limit
#print axioms M15.Semantic502Replay.EWScalarTensor.coupling_ode
#print axioms M15.Semantic502Replay.EWScalarTensor.reconstruction_equations
#print axioms M15.Semantic502Replay.EWScalarTensor.reconstruction_unique
#print axioms M15.Semantic502Replay.EWScalarTensor.einstein_kinetic
#print axioms M15.Semantic502Replay.EWScalarTensor.throat_threshold
#print axioms M15.Semantic502Replay.EWScalarTensor.threshold_value
#print axioms M15.Semantic502Replay.EWScalarTensor.critical_quadratic
#print axioms M15.Semantic502Replay.EWScalarTensor.critical_negative
#print axioms M15.Semantic502Replay.EWScalarTensorIntegral.coupling_reconstruction
#print axioms M15.Semantic502Replay.EWScalarTensorIntegral.coupling_unique
#print axioms M15.Semantic502Replay.EWScalarTensorIntegral.reconstruction_exists_unique
#print axioms M15.Semantic502Replay.EWIntrinsicAxialInverse.slope_complement
#print axioms M15.Semantic502Replay.EWIntrinsicAxialInverse.axial_inverse
#print axioms M15.Semantic502Replay.EWIntrinsicAxialInverse.recover_generator_from_intrinsic_integral
#print axioms M15.Semantic502Replay.EWMagneticAsymptotic.exact_shape
#print axioms M15.Semantic502Replay.EWMagneticAsymptotic.weak_field_decay
#print axioms M15.Semantic502Replay.EWMagneticAsymptotic.no_linear_vacuum
#print axioms M15.Semantic502Replay.EWMagneticAsymptotic.order_identification
#print axioms M15.Semantic502Replay.EWMagneticAsymptotic.coefficient_identification
#print axioms M15.Semantic502Replay.EWMagneticAsymptotic.leading_coefficient_scale
#print axioms M15.Semantic502Replay.EWGeometricRigidity.angular_curvature_rigidity
#print axioms M15.Semantic502Replay.EWGeometricRigidity.coordinate_speed_bound
#print axioms M15.Semantic502Replay.EWGeometricRigidity.affine_time_velocity_bound
#print axioms M15.Semantic502Replay.EWGeometricRigidity.affine_spatial_speed_bound
#print axioms M15.Semantic502Replay.EWGeometricRigidity.throat_calibration
#print axioms M15.Semantic502Replay.EWGaussBonnet.coeff_positive
#print axioms M15.Semantic502Replay.EWGaussBonnet.shape_product
#print axioms M15.Semantic502Replay.EWGaussBonnet.order_recovery
#print axioms M15.Semantic502Replay.EWGaussBonnet.order_unique
#print axioms M15.Semantic502Replay.EWGaussBonnet.coupling_rhs_neg
#print axioms M15.Semantic502Replay.EWGaussBonnet.shape_derivative
#print axioms M15.Semantic502Replay.EWGaussBonnet.two_end_obstruction
#print axioms M15.Semantic502Replay.EWGaussBonnet.derivative_divergence
#print axioms M15.Semantic502Replay.EWIsraelOrder.shell_stress_limits
#print axioms M15.Semantic502Replay.EWIsraelOrder.shell_radial_error
#print axioms M15.Semantic502Replay.EWIsraelOrder.israel_mixed_components
#print axioms M15.Semantic502Replay.EWIsraelOrder.order_derivative_positive
#print axioms M15.Semantic502Replay.EWIsraelOrder.areal_kernel_order
#print axioms M15.Semantic502Replay.EWCurvatureObstruction.angular_inequality
#print axioms M15.Semantic502Replay.EWCurvatureObstruction.exact_D
#print axioms M15.Semantic502Replay.EWCurvatureObstruction.log_rate
#print axioms M15.Semantic502Replay.EWCurvatureObstruction.incompatible_rates
#print axioms M15.Semantic502Replay.EWCurvatureObstruction.vacuum_obstruction
#print axioms M15.Semantic502Replay.EWThinShellLimit.growth
#print axioms M15.Semantic502Replay.EWThinShellLimit.inverse_distance_error
#print axioms M15.Semantic502Replay.EWThinShellLimit.tail_bound
#print axioms M15.Semantic502Replay.EWThinShellLimit.concentration_error
#print axioms M15.Semantic502Replay.EWThinShellLimit.form_error_limit
#print axioms M15.Semantic502Replay.EWThinShellLimit.resolvent_error
#print axioms M15.Semantic502Replay.EWRadialTraceIntegral.radial_second_mass
#print axioms M15.Semantic502Replay.EWRadialTraceIntegral.radial_potential_integrable
#print axioms M15.Semantic502Replay.EWRadialTraceIntegral.radial_potential_trace_identity
#print axioms M15.Semantic502Replay.EWRealScattering.first_moment_tends_zero
#print axioms M15.Semantic502Replay.EWRealScattering.jost_product_error
#print axioms M15.Semantic502Replay.EWRealScattering.stable_denominator
#print axioms M15.Semantic502Replay.EWRealScattering.normalized_transmission_error
#print axioms M15.Semantic502Replay.FermionicCostReduction.mismatch_gauge_invariant
#print axioms M15.Semantic502Replay.FermionicCostReduction.radicand_positive
#print axioms M15.Semantic502Replay.FermionicCostReduction.root_at_most_gap
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_nonnegative
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_zero_iff
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_even
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_rationalised
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_quadratic_lower
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_quadratic_upper
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_strict_in_abs
#print axioms M15.Semantic502Replay.FermionicCostReduction.induced_inertia_gap
#print axioms M15.Semantic502Replay.FermionicCostReduction.inertia_quadratic_term
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_polynomial_matching
#print axioms M15.Semantic502Replay.FermionicCostReduction.cost_taylor_rescaling
#print axioms M15.Semantic502Replay.FermionicCostReduction.spinor_generator_square
#print axioms M15.Semantic502Replay.FermionicCostReduction.spinor_positive_projection
#print axioms M15.Semantic502Replay.FermionicCostReduction.saturation_forces_zero_mismatch
#print axioms M15.Semantic502Replay.FermionicCostReduction.norm_balance_real_coordinates
#print axioms M15.Semantic502Replay.FermionicCostReduction.saturation_defect_real_coordinates
#print axioms M15.Semantic502Replay.FermionicCostReduction.response_multiplier_pos
#print axioms M15.Semantic502Replay.FermionicCostReduction.response_multiplier_bound
#print axioms M15.Semantic502Replay.FermionicCostReduction.response_local_coefficient
#print axioms M15.Semantic502Replay.FermionicCostReduction.response_decay_bound
#print axioms M15.Semantic502Replay.FermionicCostReduction.golden_relative_increment
#print axioms M15.Semantic502Replay.JunctionDefectReduction.marked_inverse_metric_norm
#print axioms M15.Semantic502Replay.JunctionDefectReduction.marked_inverse_metric_positive
#print axioms M15.Semantic502Replay.JunctionDefectReduction.marked_inverse_metric_zero
#print axioms M15.Semantic502Replay.JunctionDefectReduction.lead_cross_terms_cancel
#print axioms M15.Semantic502Replay.JunctionDefectReduction.marked_left_boundary
#print axioms M15.Semantic502Replay.JunctionDefectReduction.lapse_inverse_real_part
#print axioms M15.Semantic502Replay.JunctionDefectReduction.wick_linear_imaginary_obstruction
#print axioms M15.Semantic502Replay.JunctionDefectReduction.junction_density_strict
#print axioms M15.Semantic502Replay.JunctionDefectReduction.outgoing_homogeneous_unique_norm
#print axioms M15.Semantic502Replay.JunctionDefectReduction.junction_flux_deficit
#print axioms M15.Semantic502Replay.JunctionDefectReduction.junction_transmitted_strict
#print axioms M15.Semantic502Replay.JunctionDefectReduction.defect_nonnegative
#print axioms M15.Semantic502Replay.JunctionDefectReduction.defect_strict_interior
#print axioms M15.Semantic502Replay.JunctionDefectReduction.defect_zero_endpoints
#print axioms M15.Semantic502Replay.JunctionDefectReduction.curvature_defect_coefficient
#print axioms M15.Semantic502Replay.JunctionDefectReduction.spectral_cost_from_defect
#print axioms M15.Semantic502Replay.JunctionDefectReduction.spectral_cost_strict
#print axioms M15.Semantic502Replay.JunctionDefectReduction.circle_frequency_gap
#print axioms M15.Semantic502Replay.JunctionDefectReduction.circle_inverse_frequency_bound
#print axioms M15.Semantic502Replay.JunctionDefectReduction.circle_frequency_orientation
#print axioms M15.Semantic502Replay.JunctionDefectReduction.normalised_spectral_evolution_scalar
#print axioms M15.Semantic502Replay.JunctionDefectReduction.interior_mass_no_concentration
#print axioms M15.Semantic502Replay.CircuitActionReduction.dim_factor_excess
#print axioms M15.Semantic502Replay.CircuitActionReduction.dim_factor_above_two
#print axioms M15.Semantic502Replay.CircuitActionReduction.dim_factor_strict_decrease
#print axioms M15.Semantic502Replay.CircuitActionReduction.dim_factor_six
#print axioms M15.Semantic502Replay.CircuitActionReduction.radial_scale_pos
#print axioms M15.Semantic502Replay.CircuitActionReduction.throat_constraint_scaled
#print axioms M15.Semantic502Replay.CircuitActionReduction.admissible_radius_iff
#print axioms M15.Semantic502Replay.CircuitActionReduction.spin_phase_radius
#print axioms M15.Semantic502Replay.CircuitActionReduction.spin_phase_radius_direct
#print axioms M15.Semantic502Replay.CircuitActionReduction.radius_golden_cosh
#print axioms M15.Semantic502Replay.CircuitActionReduction.golden_sinh_square
#print axioms M15.Semantic502Replay.CircuitActionReduction.golden_speed_charge_squares
#print axioms M15.Semantic502Replay.CircuitActionReduction.flux_ratio_from_charges
#print axioms M15.Semantic502Replay.CircuitActionReduction.flux_trace_ratio
#print axioms M15.Semantic502Replay.CircuitActionReduction.action_density_trace_reversal
#print axioms M15.Semantic502Replay.CircuitActionReduction.fixed_flux_eliminate_scale
#print axioms M15.Semantic502Replay.CircuitActionReduction.fixed_throat_action_increase
#print axioms M15.Semantic502Replay.CircuitActionReduction.fixed_flux_action_increase
#print axioms M15.Semantic502Replay.CircuitActionReduction.boundary_rationalisation
#print axioms M15.Semantic502Replay.CircuitActionReduction.boundary_decay_bound
#print axioms M15.Semantic502Replay.CircuitActionReduction.six_dimensional_flux
#print axioms M15.Semantic502Replay.CircuitActionReduction.opposite_lift_length_from_speed
#print axioms M15.Semantic502Replay.CircuitActionReduction.vertical_charge_length
#print axioms M15.Semantic502Replay.CircuitActionReduction.radial_flux_distance
#print axioms M15.Semantic502Replay.CircuitActionReduction.wick_speed_nonzero
#print axioms M15.Semantic502Replay.Clifford.reversed_product
#print axioms M15.Semantic502Replay.Clifford.sigma2_square
#print axioms M15.Semantic502Replay.Clifford.sigma1_sigma2
#print axioms M15.Semantic502Replay.Clifford.sigma2_sigma1
#print axioms M15.Semantic502Replay.Clifford.sigma2_sigma3
#print axioms M15.Semantic502Replay.Clifford.sigma3_sigma2
#print axioms M15.Semantic502Replay.Clifford.clifford_distinct
#print axioms M15.Semantic502Replay.Clifford.sigma3_sigma1
#print axioms M15.Semantic502Replay.Clifford.spin_square
#print axioms M15.Semantic502Replay.Clifford.casimir
#print axioms M15.Semantic502Replay.Clifford.spin_lie_12
#print axioms M15.Semantic502Replay.Clifford.spin_lie_23
#print axioms M15.Semantic502Replay.Clifford.spin_lie_31
#print axioms M15.Semantic502Replay.Clifford.sigma2_self_adjoint
#print axioms M15.Semantic502Replay.ProfileBridges.weight_gt_one_ne_zero
#print axioms M15.Semantic502Replay.ProfileBridges.weight_ge_one
#print axioms M15.Semantic502Replay.ProfileBridges.profile_quadratic_lower
#print axioms M15.Semantic502Replay.ProfileBridges.profile_unique_throat
#print axioms M15.Semantic502Replay.ProfileBridges.profile_strict_axial_order
#print axioms M15.Semantic502Replay.ProfileBridges.normal_radius_sq_lower
#print axioms M15.Semantic502Replay.ProfileBridges.normal_radius_at_throat
#print axioms M15.Semantic502Replay.ProfileBridges.normal_radius_strict
#print axioms M15.Semantic502Replay.ProfileBridges.normal_radius_minimum
#print axioms M15.Semantic502Replay.ProfileBridges.axial_spacelike
#print axioms M15.Semantic502Replay.ProfileBridges.aperture_universal_upper
#print axioms M15.Semantic502Replay.ProfileBridges.aperture_ratio_strict_order
#print axioms M15.Semantic502Replay.CostBridge.small_u_polynomial_bounds
#print axioms M15.Semantic502Replay.CostBridge.normalized_remainder
#print axioms M15.Semantic502Replay.CostBridge.cost_order_twelve
#print axioms M15.Semantic502Replay.ActionBridge.xi_minimum
#print axioms M15.Semantic502Replay.ActionBridge.xi_minimum_value
#print axioms M15.Semantic502Replay.ActionBridge.xi_strict_except_golden
#print axioms M15.Semantic502Replay.ActionBridge.fixed_throat_unique_minimizer
#print axioms M15.Semantic502Replay.ActionBridge.fixed_flux_unique_minimizer
