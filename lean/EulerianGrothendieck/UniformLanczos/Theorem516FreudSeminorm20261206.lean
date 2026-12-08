import UniformLanczos.Theorem516FreudAssembly20261206
import UniformLanczos.Theorem515Final20261206
import UniformLanczos.ActualFreudAllOrders20261201
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set Finset Metric
open scoped ContDiff
open UniformLanczos.Theorem516FreudAssembly20261206
namespace UniformLanczos.Theorem516FreudSeminorm20261206

theorem finite_freud_smooth (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n : ℕ) (h : ℝ) : ContDiff ℝ ∞ (finiteFreud η χ n h) := by
  induction n with
  | zero =>
    have he : finiteFreud η χ 0 h = extension η χ 0 := by
      funext y
      simp [finiteFreud]
    rw [he]
    exact extension_smooth η χ hη 0
  | succ n ih =>
    have he : finiteFreud η χ (n+1) h =
        fun x => finiteFreud η χ n h x + h^(n+1)*extension η χ (n+1) x := by
      funext x
      simp only [finiteFreud,Finset.sum_range_succ]
      ring
    rw [he]
    exact ih.add (contDiff_const.mul (extension_smooth η χ hη (n+1)))

theorem finite_freud_odd (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n : ℕ) (h x : ℝ) : finiteFreud η χ n h (-x) = -finiteFreud η χ n h x := by
  unfold finiteFreud
  simp_rw [extension_odd η χ hη,mul_neg,Finset.sum_neg_distrib]
  ring

theorem finite_freud_support (η χ : ContDiffBump (0:ℝ)) (n : ℕ) (h x : ℝ)
    (hx : max η.rOut χ.rOut ≤ |x|) : finiteFreud η χ n h x = 0 := by
  unfold finiteFreud
  simp_rw [extension_support η χ _ x hx,mul_zero,Finset.sum_const_zero,add_zero]

/-- Each derivative of the actual finite symbol is the finite sum of
the corresponding derivatives of the extended coefficients. -/
theorem finite_freud_derivative (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n p : ℕ) (h x : ℝ) :
    iteratedDeriv p (finiteFreud η χ n h) x =
      iteratedDeriv p (extension η χ 0) x +
        ∑ k ∈ range n,h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x := by
  induction n with
  | zero =>
    have he : finiteFreud η χ 0 h = extension η χ 0 := by
      funext y
      simp [finiteFreud]
    rw [he]
    simp
  | succ n ih =>
    have he : finiteFreud η χ (n+1) h = finiteFreud η χ n h +
        (fun y => h^(n+1)*extension η χ (n+1) y) := by
      funext y
      simp only [finiteFreud,Finset.sum_range_succ,Pi.add_apply]
      ring
    rw [he]
    have hf := ((contDiff_infty.mp (finite_freud_smooth η χ hη n h)) p).contDiffAt (x:=x)
    have hg := ((contDiff_infty.mp (extension_smooth η χ hη (n+1))) p).contDiffAt (x:=x)
    rw [iteratedDeriv_add hf (contDiffAt_const.mul hg),iteratedDeriv_const_mul hg,ih,Finset.sum_range_succ]
    ring

/-- A uniform bound on each fixed derivative order, on the entire
real line and for all 0≤h≤1. The support is independent of h. -/
theorem finite_freud_global_seminorm (η χ : ContDiffBump (0:ℝ)) (hη : η.rOut<1/2)
    (n p : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ h∈Set.Icc (0:ℝ) 1, ∀ x : ℝ,
      |iteratedDeriv p (finiteFreud η χ n h) x|≤D := by
  let R := max η.rOut χ.rOut
  let K := Metric.closedBall (0:ℝ) R
  let A : ℝ → ℝ := fun x => |iteratedDeriv p (extension η χ 0) x|+
      ∑ k ∈ range n, |iteratedDeriv p (extension η χ (k+1)) x|
  have hc (q : ℕ) : Continuous (iteratedDeriv p (extension η χ q)) :=
    ContDiff.continuous_iteratedDeriv' p ((contDiff_infty.mp (extension_smooth η χ hη q)) p)
  have hA : Continuous A := (hc 0).abs.add (continuous_finset_sum _ (fun k _ => (hc (k+1)).abs))
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℝ) R).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro h hh x
  by_cases hx : x∈K
  · have hb := hD x hx
    have hA0 : 0≤A x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
    rw [Real.norm_eq_abs,abs_of_nonneg hA0] at hb
    rw [finite_freud_derivative η χ hη]
    calc
      _ ≤ |iteratedDeriv p (extension η χ 0) x|+
        |∑ k ∈ range n,h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x| := abs_add_le _ _
      _ ≤ |iteratedDeriv p (extension η χ 0) x|+
        ∑ k ∈ range n, |h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x| := by
        apply add_le_add_left
        simpa only [Real.norm_eq_abs] using norm_sum_le (range n)
          (fun k => h^(k+1)*iteratedDeriv p (extension η χ (k+1)) x)
      _ ≤ A x := by
        unfold A
        apply add_le_add_left
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_pow,abs_of_nonneg hh.1]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (pow_le_one₀ hh.1 hh.2) (abs_nonneg (iteratedDeriv p (extension η χ (k+1)) x))
      _ ≤ |D| := hb.trans (le_abs_self _)
  · have hx' : R < |x| := by
      change x∉Metric.closedBall (0:ℝ) R at hx
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
      exact lt_of_not_ge hx
    let U : Set ℝ := {y | R < |y|}
    have ho : IsOpen U := isOpen_lt continuous_const continuous_abs
    have he : EqOn (finiteFreud η χ n h) (fun _ : ℝ => (0:ℝ)) U := by
      intro y hy
      exact finite_freud_support η χ n h y (le_of_lt hy)
    have hxU : x ∈ U := hx'
    rw [he.iteratedDeriv_of_isOpen ho p hxU]
    have hz : iteratedDeriv p (fun _ : ℝ => (0:ℝ)) x = 0 := by
      simpa only [zero_mul] using (iteratedDeriv_const_mul
        (f:=fun _ : ℝ => (1:ℝ)) (n:=p) (x:=x) contDiffAt_const (0:ℝ))
    rw [hz,abs_zero]
    exact abs_nonneg _

end UniformLanczos.Theorem516FreudSeminorm20261206
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_smooth
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_odd
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_support
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_derivative
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.finite_freud_global_seminorm

namespace UniformLanczos.Theorem516FreudSeminorm20261206
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.Theorem515Final20261206
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualTailAbsorption20261129
open UniformLanczos.Lemma513SupportUniform
open UniformLanczos.Rate514ConcreteBridge

/-- Instantiate the actual integral Freud residual at every order N >= 2
using the certified canonical saddlepoint coefficients and the uniform
finite-symbol seminorm. The only tail premises are the exponential
localization estimates for the two actual orthogonal polynomials,
as in Levin--Lubinsky and the manuscript's weighted endpoint estimate.
No residual, symbol bound, or interior expansion is an assumption. -/
theorem actual_finite_symbol_residual_uniform (η χ : ContDiffBump (0:ℝ))
    (hη : η.rOut<1/2) (hχ : 1<χ.rIn)
    (N : ℕ) (hN : 2≤N) (t c : ℝ) (ht : 0≤t) (hc : 0<c)
    (L : ℕ)
    (hTail : ∀ M : ℕ, ∀ hM : 4≤M, L≤M → ∀ k : ℕ,
      ((k:ℝ)+1)/(M:ℝ)≤t →
        tailMass M (actualPoly M hM (k+1)) η.rIn ≤ Real.exp (-c*(M:ℝ)) ∧
        tailMass M (actualPoly M hM k) η.rIn ≤ Real.exp (-c*(M:ℝ)) ∧
        weightedTail M (actualPoly M hM (k+1)) (actualPoly M hM k) η.rIn ≤
          2*((k:ℝ)+2)^2*Real.exp (-c*(M:ℝ))) :
    ∃ H : ℕ, 4≤H ∧ ∃ C : ℝ, 0≤C ∧
      ∀ M : ℕ, ∀ hM : 4≤M, H≤M → ∀ k : ℕ,
        ((k:ℝ)+1)/(M:ℝ)≤t →
        |(∫ x : ℝ, finiteFreud η χ (N-1) ((M:ℝ)⁻¹) x *
          (actualPoly M hM (k+1) x*actualPoly M hM k x)*gM M x) -
          ((k:ℝ)+1)/((M:ℝ)*actualBond M ((k:ℤ)+1))| ≤ C/(M:ℝ)^N := by
  have hr : η.rIn ∈ Ioo (0:ℝ) (1/2) :=
    ⟨η.rIn_pos,η.rIn_lt_rOut.trans hη⟩
  obtain ⟨H,hH,A,hA,hinner⟩ := (lemma_5_15 N hN hr).2.2.2.2.2.2
  obtain ⟨D,hD,hbound⟩ := finite_freud_global_seminorm η χ hη (N-1) 0
  let T₁ : ℝ := (N.factorial:ℝ)/c^N
  let T₂ : ℝ := 2*(t+1)^2*((N+2).factorial:ℝ)/c^(N+2)
  have hT₁ : 0≤T₁ := by dsimp [T₁]; positivity
  have hT₂ : 0≤T₂ := by dsimp [T₂]; positivity
  refine ⟨max H L,hH.trans (le_max_left _ _),A+D*T₁+T₂,by positivity,?_⟩
  intro M hM hML k hk
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hh : (M:ℝ)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨(inv_pos.mpr hm).le, by simpa only [one_div] using (div_le_one hm).mpr hm1⟩
  obtain ⟨hp,hq,hw⟩ := hTail M hM ((le_max_right H L).trans hML) k hk
  have htp : Real.exp (-c*(M:ℝ))≤T₁/(M:ℝ)^N := by
    simpa only [T₁,neg_mul,mul_pow,div_div] using exp_inverse_power c (M:ℝ) hc hm N
  have hk' : ((k+1:ℕ):ℝ)/(M:ℝ)≤t := by simpa only [Nat.cast_add,Nat.cast_one] using hk
  have htw : 2*((k:ℝ)+2)^2*Real.exp (-c*(M:ℝ))≤T₂/(M:ℝ)^N := by
    simpa only [T₂,neg_mul,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num] using
      uniform_tail_polynomial_factor c t hc ht M (k+1) N (by omega) hk'
  apply actual_freud_residual_order M hM k N
    (finiteFreud η χ (N-1) ((M:ℝ)⁻¹))
    (finite_freud_smooth η χ hη (N-1) _).continuous η.rIn A D T₁ T₂ hA hD
  · intro x hx
    rw [finite_freud_literal η χ hη hχ _ _ _ hx.le,show N-1+1=N by omega,abs_sub_comm]
    have hs := hinner M ((le_max_left H L).trans hML) x (abs_le.mp hx.le)
    simpa only [mul_comm] using hs
  · intro x
    simpa only [iteratedDeriv_zero] using hbound _ hh x
  · exact hp.trans htp
  · exact hq.trans htp
  · exact hw.trans htw

end UniformLanczos.Theorem516FreudSeminorm20261206
#print axioms UniformLanczos.Theorem516FreudSeminorm20261206.actual_finite_symbol_residual_uniform
