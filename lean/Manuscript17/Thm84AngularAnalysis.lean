import Mathlib
import Manuscript17.Dec16ResidualRotation
import Manuscript17.Dec17AngularEndpoints

noncomputable section
namespace Manuscript17.Thm84AngularAnalysis
open Real Set Filter MeasureTheory intervalIntegral
open Manuscript17.Dec16ResidualRotation
open Manuscript17.Dec17AngularEndpoints
/-! Cyclohedral.tex, thm:m17-res-endpoints. Actual parametric integrals,
strict angular covariance, and integration of the rotated derivative.
The local analytic extension of the inverse Langevin profile is a
separate dependency of Lemma 8.3. No Fourier spectral theorem is reproved. -/

def average (g : ℝ → ℝ) : ℝ := (∫ u in -Real.pi..Real.pi, g u)/(2*Real.pi)
def V (f : ℝ → ℝ) (a r : ℝ) : ℝ :=
  average (fun u => Real.cos (2*u)*f (a*r*Real.cos u))
def U (f : ℝ → ℝ) (a r : ℝ) : ℝ :=
  average (fun u => f (a*r*Real.cos u))

theorem angular_P_hasDerivAt (h g : ℝ → ℝ) (a B M : ℝ)
    (ha : |a| < B) (hc : Continuous h) (hg : Continuous g)
    (hd : ∀ y, |y| < B → HasDerivAt h (g y) y)
    (hb : ∀ y, |y| < B → |g y| ≤ M) :
    HasDerivAt (P h) (P1 g a) a := by
  let S : Set ℝ := {x | |x| < B}
  have hS : S ∈ nhds a := (isOpen_lt continuous_abs continuous_const).mem_nhds ha
  have harg : ∀ x ∈ S, ∀ t : ℝ, |x*Real.sin t| < B := by
    intro x hx t
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one t)).trans_lt hx
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := Real.pi/2) (x₀ := a)
    (F := fun x t => h (x*Real.sin t)) (F' := fun x t => Real.sin t*g (x*Real.sin t))
    (bound := fun _ => M) hS
    (Eventually.of_forall (fun x => (hc.comp (continuous_const.mul Real.continuous_sin)).aestronglyMeasurable))
    (angular_h_integrable h a hc)
    ((Real.continuous_sin.mul (hg.comp (continuous_const.mul Real.continuous_sin))).aestronglyMeasurable)
    (ae_of_all _ (fun t _ x hx => by
      rw [Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ 1*|g (x*Real.sin t)| := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _)
        _ ≤ M := by simpa using hb _ (harg x hx t)))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun t _ x hx => by
      have hh := (hd _ (harg x hx t)).comp x ((hasDerivAt_id x).mul_const (Real.sin t))
      convert hh using 1 <;> simp [Function.comp_def,id_eq,mul_comm]))
  exact H.2

theorem angular_Q_hasDerivAt (h g : ℝ → ℝ) (a B M : ℝ)
    (ha : |a| < B) (hc : Continuous h) (hg : Continuous g)
    (hd : ∀ y, |y| < B → HasDerivAt h (g y) y)
    (hb : ∀ y, |y| < B → |g y| ≤ M) :
    HasDerivAt (Q h) (Q1 g a) a := by
  let S : Set ℝ := {x | |x| < B}
  have hS : S ∈ nhds a := (isOpen_lt continuous_abs continuous_const).mem_nhds ha
  have harg : ∀ x ∈ S, ∀ t : ℝ, |x*Real.sin t| < B := by
    intro x hx t
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one t)).trans_lt hx
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := Real.pi/2) (x₀ := a)
    (F := fun x t => Real.sin t^2*h (x*Real.sin t))
    (F' := fun x t => Real.sin t^3*g (x*Real.sin t))
    (bound := fun _ => M) hS
    (Eventually.of_forall (fun x => ((Real.continuous_sin.pow 2).mul
      (hc.comp (continuous_const.mul Real.continuous_sin))).aestronglyMeasurable))
    (angular_Q_integrable h a hc)
    (((Real.continuous_sin.pow 3).mul
      (hg.comp (continuous_const.mul Real.continuous_sin))).aestronglyMeasurable)
    (ae_of_all _ (fun t _ x hx => by
      rw [Real.norm_eq_abs,abs_mul,abs_pow]
      have hs : |Real.sin t|^3 ≤ 1 := by
        calc
          _ ≤ (1:ℝ)^3 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one t) _
          _ = 1 := by norm_num
      calc
        _ ≤ 1*|g (x*Real.sin t)| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ ≤ M := by simpa using hb _ (harg x hx t)))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun t _ x hx => by
      have hh := ((hd _ (harg x hx t)).comp x ((hasDerivAt_id x).mul_const (Real.sin t))).const_mul (Real.sin t^2)
      convert hh using 1 <;> simp [Function.comp_def,id_eq] <;> ring))
  exact H.2

theorem cos_double_zero_integral : (∫ u in -Real.pi..Real.pi, Real.cos (2*u))=0 := by
  have h : ∀ u : ℝ, HasDerivAt (fun x => Real.sin (2*x)/2) (Real.cos (2*u)) u := by
    intro u
    convert (((Real.hasDerivAt_sin (2*u)).comp u ((hasDerivAt_id u).const_mul 2)).div_const 2) using 1
    <;> simp [Function.comp_def,id_eq] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => h u) ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  rw [show 2*(-Real.pi)= -(2*Real.pi) by ring,Real.sin_neg,Real.sin_two_mul,Real.sin_pi]
  ring

/-- Subtract the value at cos² u=1/2, rather than invoke a new covariance theorem. -/
theorem angular_covariance_strict (H : ℝ → ℝ) (hc : Continuous H)
    (hs : StrictMonoOn H (Icc 0 1)) :
    0 < average (fun u => Real.cos (2*u)*H (Real.cos u^2)) := by
  let g : ℝ → ℝ := fun u => Real.cos (2*u)*(H (Real.cos u^2)-H (1/2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hnon : ∀ u : ℝ, 0 ≤ g u := by
    intro u
    have hmem : Real.cos u^2 ∈ Icc (0:ℝ) 1 :=
      ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq u,sq_nonneg (Real.sin u)]⟩
    have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    have he : Real.cos (2*u)=2*Real.cos u^2-1 := by rw [Real.cos_two_mul]
    by_cases h : Real.cos u^2 ≤ 1/2
    · dsimp [g]
      rw [he]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr (hs.monotoneOn hmem hm h))
    · dsimp [g]
      rw [he]
      exact mul_nonneg (by linarith)
        (sub_nonneg.mpr (hs.monotoneOn hm hmem (le_of_not_ge h)))
  have h0 : 0 < g 0 := by
    have hh := hs (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) (by norm_num)
    simpa [g] using sub_pos.mpr hh
  have hpos : 0 < ∫ u in -Real.pi..Real.pi, g u := by
    have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (show -Real.pi < Real.pi by linarith [Real.pi_pos])
      (show ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc (-Real.pi) Real.pi) from continuous_const.continuousOn)
      hg.continuousOn (fun u _ => hnon u)
      ⟨(0:ℝ),⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩,h0⟩
    simpa using hh
  have hsplit : g=(fun u => Real.cos (2*u)*H (Real.cos u^2)-H (1/2)*Real.cos (2*u)) := by
    funext u; dsimp [g]; ring
  have h1 : IntervalIntegrable (fun u => Real.cos (2*u)*H (Real.cos u^2)) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun u => H (1/2)*Real.cos (2*u)) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [hsplit,intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,cos_double_zero_integral,mul_zero,sub_zero] at hpos
  exact div_pos hpos (by positivity)

theorem rotated_integral_hasDerivAt (U0 V0 U1 V1 : ℝ → ℝ) (p M : ℝ)
    (hp : 0 < p) (hp' : p < 1)
    (hU : Continuous U0) (hV : Continuous V0) (hU1 : Continuous U1) (hV1 : Continuous V1)
    (dU : ∀ r, HasDerivAt U0 (U1 r) r) (dV : ∀ r, HasDerivAt V0 (V1 r) r)
    (hb : ∀ q ∈ Ioo (p/2) 1, ∀ e ∈ Icc (0:ℝ) 1,
      |dr q e*(U1 (radius q e)+gamma q e*V1 (radius q e))+dg q e*V0 (radius q e)| ≤ M) :
    HasDerivAt (fun q => ∫ e in (0:ℝ)..1, U0 (radius q e)+gamma q e*V0 (radius q e))
      (∫ e in (0:ℝ)..1, dr p e*(U1 (radius p e)+gamma p e*V1 (radius p e))+dg p e*V0 (radius p e)) p := by
  -- Apply the scalar dominated differentiation theorem on the compact angular interval.
  let S := Ioo (p/2) 1
  have hS : S ∈ nhds p := Ioo_mem_nhds (by linarith) hp'
  let F := fun q e => U0 (radius q e)+gamma q e*V0 (radius q e)
  let D := fun q e => dr q e*(U1 (radius q e)+gamma q e*V1 (radius q e))+dg q e*V0 (radius q e)
  have hcont : ∀ q ∈ S, Continuous (F q) := by
    intro q hq
    have hpos : 0 < q := by have := hq.1; linarith
    have hle : q ≤ 1 := hq.2.le
    have hR : Continuous (R q) := by unfold R; fun_prop
    have hN : Continuous (N q) := by unfold N; fun_prop
    have hr : Continuous (radius q) := Real.continuous_sqrt.comp hR
    have hg : Continuous (gamma q) := hN.div hR (fun e => (R_positive q e hpos hle).ne')
    exact (hU.comp hr).add (hg.mul (hV.comp hr))
  have hdcont : Continuous (D p) := by
    have hR : Continuous (R p) := by unfold R; fun_prop
    have hN : Continuous (N p) := by unfold N; fun_prop
    have hr : Continuous (radius p) := Real.continuous_sqrt.comp hR
    have hg : Continuous (gamma p) := hN.div hR (fun e => (R_positive p e hp hp'.le).ne')
    have hdn : Continuous (fun e : ℝ => 1-e^2) := by fun_prop
    have hgn : Continuous (fun e : ℝ => 2*e^2) := by fun_prop
    have hdr : Continuous (dr p) := hdn.div (continuous_const.mul hr) (fun e => by
      unfold radius
      exact mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (R_positive p e hp hp'.le)).ne')
    have hdg : Continuous (dg p) := hgn.div (hR.pow 2) (fun e => pow_ne_zero 2 (R_positive p e hp hp'.le).ne')
    exact (hdr.mul ((hU1.comp hr).add (hg.mul (hV1.comp hr)))).add (hdg.mul (hV.comp hr))
  have hpS : p ∈ S := ⟨by linarith,hp'⟩
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := F) (F' := D)
    (bound := fun _ => M) hS
    (Filter.mem_of_superset hS (fun q hq => (hcont q hq).aestronglyMeasurable))
    ((hcont p hpS).intervalIntegrable _ _)
    hdcont.aestronglyMeasurable
    (ae_of_all _ (fun e he q hq => by
      rw [Real.norm_eq_abs]
      exact hb q hq e ⟨by have hh := (uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)) ▸ he; exact hh.1.le,
        by have hh := (uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)) ▸ he; exact hh.2⟩))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun e _ q hq => by
      have hq0 : 0 < q := by have := hq.1; linarith
      have hq1 : q ≤ 1 := hq.2.le
      have hr := radius_derivative q e hq0 hq1
      have hg := gamma_derivative q e hq0 hq1
      have hu := (dU (radius q e)).comp q hr
      have hv := (dV (radius q e)).comp q hr
      convert hu.add (hg.mul hv) using 1 <;> first
      | rfl
      | (dsimp [D, Function.comp_def]; ring)
      | (funext x; rfl)))
  exact h.2

theorem positive_rotated_derivative_integral (p : ℝ) (W T : ℝ → ℝ)
    (hp : 0 < p) (hp' : p ≤ 1)
    (hc : ContinuousOn (fun e => dr p e*W e+dg p e*T e) (Icc 0 1))
    (hW : ∀ e ∈ Icc (0:ℝ) 1, 0 ≤ W e)
    (hT : ∀ e ∈ Icc (0:ℝ) 1, 0 < T e) :
    0 < ∫ e in (0:ℝ)..1, dr p e*W e+dg p e*T e := by
  have hle : ∀ e ∈ Ioc (0:ℝ) 1, 0 ≤ dr p e*W e+dg p e*T e := by
    intro e he
    exact (symbol_derivative_strict p e (W e) (T e) hp hp' he.1 he.2
      (hW e ⟨he.1.le,he.2⟩) (hT e ⟨he.1.le,he.2⟩)).le
  have he : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0:ℝ) < 1) continuous_const.continuousOn hc hle
    ⟨1/2,he,symbol_derivative_strict p (1/2) (W (1/2)) (T (1/2)) hp hp'
      (by norm_num) (by norm_num) (hW _ he) (hT _ he)⟩
  simpa using h

theorem spectral_interval_image (G : ℝ → ℝ) (hc : ContinuousOn G (Icc (-1) 1))
    (hm : StrictMonoOn G (Icc (-1) 1)) :
    G '' Icc (-1) 1 = Icc (G (-1)) (G 1) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact ⟨hm.monotoneOn (by constructor <;> norm_num) hx hx.1,
      hm.monotoneOn hx (by constructor <;> norm_num) hx.2⟩
  · exact intermediate_value_Icc (by norm_num) hc


/-- Derivative of the actual weighted angular average; specializes to
U with weight 1 and V with weight cos(2u). -/
theorem angular_average_derivative (f g w : ℝ → ℝ) (a r B M : ℝ)
    (hr : |r| < B) (hf : Continuous f) (hg : Continuous g) (hw : Continuous w)
    (hd : ∀ x, |x| < |a| *B → HasDerivAt f (g x) x)
    (ha : a ≠ 0)
    (hb : ∀ s, |s| < B → ∀ u : ℝ, |w u*(g (a*s*Real.cos u)*(a*Real.cos u))| ≤ M) :
    HasDerivAt (fun s => average (fun u => w u*f (a*s*Real.cos u)))
      (average (fun u => w u*(g (a*r*Real.cos u)*(a*Real.cos u)))) r := by
  let S : Set ℝ := {s | |s| < B}
  have hS : S ∈ nhds r := (isOpen_lt continuous_abs continuous_const).mem_nhds hr
  have harg : ∀ s ∈ S, ∀ u : ℝ, |a*s*Real.cos u| < |a| *B := by
    intro s hs u
    rw [abs_mul,abs_mul]
    have h1 : |a| *|s| *|Real.cos u| ≤ |a| *|s| :=
      mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.abs_cos_le_one u)
    exact h1.trans_lt (mul_lt_mul_of_pos_left hs (abs_pos.mpr ha))
  let F := fun s u => w u*f (a*s*Real.cos u)
  let D := fun s u => w u*(g (a*s*Real.cos u)*(a*Real.cos u))
  have hcF : ∀ s : ℝ, Continuous (F s) := by intro s; dsimp [F]; fun_prop
  have hcD : Continuous (D r) := by dsimp [D]; fun_prop
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -Real.pi) (b := Real.pi) (x₀ := r) (F := F) (F' := D)
    (bound := fun _ => M) hS
    (Eventually.of_forall (fun s => (hcF s).aestronglyMeasurable))
    ((hcF r).intervalIntegrable _ _) hcD.aestronglyMeasurable
    (ae_of_all _ (fun u _ s hs => by rw [Real.norm_eq_abs]; exact hb s hs u))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun u _ s hs => by
      have h1 := ((hasDerivAt_id s).const_mul a).mul_const (Real.cos u)
      have h2 := ((hd _ (harg s hs u)).comp s h1).const_mul (w u)
      convert h2 using 1 <;> simp [F,D,Function.comp_def,id_eq] <;> ring))
  exact H.2.div_const (2*Real.pi)

theorem actual_V_strict (f : ℝ→ℝ) (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hf : Continuous f) (heven : ∀ y, f (-y)=f y)
    (hmono : StrictMonoOn f (Icc 0 (a*r))) : 0 < V f a r := by
  let H := fun x => f (a*r*Real.sqrt x)
  have hc : Continuous H := by dsimp [H]; fun_prop
  have hm : StrictMonoOn H (Icc 0 1) := by
    intro x hx y hy hxy
    have h1 : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
    have h2 : 0 < a*r := mul_pos ha hr
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, a*r*Real.sqrt t ∈ Icc 0 (a*r) := by
      intro t ht
      refine ⟨by positivity,?_⟩
      have ht' : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
      exact mul_le_of_le_one_right h2.le ht'
    exact hmono (hmem x hx) (hmem y hy) (mul_lt_mul_of_pos_left h1 h2)
  have hp := angular_covariance_strict H hc hm
  have he : (fun u => Real.cos (2*u)*H (Real.cos u^2)) =
      (fun u => Real.cos (2*u)*f (a*r*Real.cos u)) := by
    funext u
    dsimp [H]
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 (Real.cos u) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg,heven]
  rw [he] at hp
  exact hp

theorem strictly_monotone_from_rotated_derivative (G : ℝ→ℝ)
    (hc : ContinuousOn G (Icc (-1) 1))
    (hd : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < deriv G x) :
    StrictMonoOn G (Icc (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro x hx
  rw [interior_Icc] at hx
  exact hd x hx

#print axioms angular_P_hasDerivAt
#print axioms angular_Q_hasDerivAt
#print axioms cos_double_zero_integral
#print axioms angular_covariance_strict
#print axioms rotated_integral_hasDerivAt
#print axioms positive_rotated_derivative_integral
#print axioms spectral_interval_image
#print axioms angular_average_derivative
#print axioms actual_V_strict
#print axioms strictly_monotone_from_rotated_derivative
end Manuscript17.Thm84AngularAnalysis
