import SpecialImaginaryPoint.EulerianLegendreOrigin
import SpecialImaginaryPoint.Section67ScalarCertificate
import SpecialImaginaryPoint.Section89Certificate

/-! Literal infinite binary identities of M14, eq:binary-product,
eq:binary-langevin and eq:binary-variance, with exact finite residuals.
The one-step duplication identities are imported. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.DyadicEulerianDecomposition
open M14.EulerianLegendre Filter
open scoped BigOperators Topology

def scale (n : ℕ) : ℝ := (1/2:ℝ)^n
def argument (x : ℝ) (n : ℕ) : ℝ := x*scale n
def curvature (x : ℝ) : ℝ := deriv langevin x

theorem scale_pos (n : ℕ) : 0<scale n := by unfold scale; positivity
theorem scale_succ (n : ℕ) : scale (n+1)=scale n/2 := by unfold scale; rw [pow_succ]; ring
theorem argument_succ (x : ℝ) (n : ℕ) : 2*argument x (n+1)=argument x n := by
  unfold argument
  rw [scale_succ]
  ring

theorem argument_limit (x : ℝ) : Tendsto (argument x) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  unfold argument scale
  simpa only [mul_zero] using (tendsto_const_nhds.mul h : Tendsto (fun n : ℕ=>x*(1/2:ℝ)^n) atTop (𝓝 (x*0)))

theorem profile_dup (x : ℝ) : profile (2*x)=profile x*Real.cosh x := by
  by_cases hx : x=0
  · simp [hx,profile]
  · simp only [profile,if_neg hx,if_neg (mul_ne_zero two_ne_zero hx)]
    rw [Real.cosh_eq]
    exact Manuscript14Section89.product_split x hx

theorem langevin_dup_global (x : ℝ) :
    2*langevin (2*x)=langevin x+Real.tanh x := by
  by_cases hx : x=0
  · simp [hx,langevin]
  · simp only [langevin,if_neg hx,if_neg (mul_ne_zero two_ne_zero hx)]
    simpa [langevinRaw,Manuscript14Section67.Lval,one_div] using
      Manuscript14Section67.langevin_dup x hx


theorem curvature_value (x : ℝ) (hx : x≠0) : curvature x=curvatureRaw x :=
  (langevin_hasDerivAt_of_ne x hx).deriv

theorem curvature_zero : curvature 0=1/3 := langevin_hasDerivAt_zero.deriv

theorem curvature_continuous : Continuous curvature := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((langevin_analytic x).deriv).continuousAt

theorem curvature_positive (x : ℝ) : 0<curvature x := by
  by_cases hx : x=0
  · rw [hx,curvature_zero]; norm_num
  · rw [curvature_value x hx]
    exact curvature_positive_of_ne x hx

def binaryFactor (x : ℝ) (n : ℕ) : ℝ := Real.cosh (argument x (n+1))
def binaryMean (x : ℝ) (n : ℕ) : ℝ := scale (n+1)*Real.tanh (argument x (n+1))
def binaryVar (x : ℝ) (n : ℕ) : ℝ := scale (n+1)^2/(Real.cosh (argument x (n+1)))^2

theorem curvature_dup_global (x : ℝ) :
    4*curvature (2*x)=curvature x+1/Real.cosh x^2 := by
  by_cases hx : x=0
  · simp [hx,curvature_zero] <;> norm_num
  · rw [curvature_value x hx,curvature_value (2*x) (mul_ne_zero two_ne_zero hx)]
    simpa [curvatureRaw,Manuscript14Section67.Vval,one_div] using
      Manuscript14Section67.var_dup x hx


def productPartial (x : ℝ) (N : ℕ) := ∏ k ∈ Finset.range N,binaryFactor x k
def meanPartial (x : ℝ) (N : ℕ) := ∑ k ∈ Finset.range N,binaryMean x k
def varPartial (x : ℝ) (N : ℕ) := ∑ k ∈ Finset.range N,binaryVar x k

theorem product_partial_pos (x : ℝ) (N : ℕ) : 0<productPartial x N :=
  Finset.prod_pos (fun k _=>Real.cosh_pos _)

theorem product_step (x : ℝ) (N : ℕ) :
    profile (argument x N)=profile (argument x (N+1))*binaryFactor x N := by
  calc
    profile (argument x N)=profile (2*argument x (N+1)) := by rw [argument_succ]
    _ = _ := profile_dup _
  
theorem product_residual (x : ℝ) (N : ℕ) :
    profile x=profile (argument x N)*productPartial x N := by
  induction N with
  | zero => simp [argument,scale,productPartial]
  | succ N ih =>
    conv_lhs => rw [ih,product_step x N]
    unfold productPartial
    rw [Finset.prod_range_succ]
    ring

theorem mean_step (x : ℝ) (N : ℕ) :
    scale N*langevin (argument x N)=
      scale (N+1)*langevin (argument x (N+1))+binaryMean x N := by
  have h := langevin_dup_global (argument x (N+1))
  rw [argument_succ] at h
  unfold binaryMean
  rw [scale_succ]
  linear_combination scale N/2*h

theorem mean_residual (x : ℝ) (N : ℕ) :
    langevin x=meanPartial x N+scale N*langevin (argument x N) := by
  induction N with
  | zero => simp [argument,scale,meanPartial]
  | succ N ih =>
    conv_lhs => rw [ih,mean_step x N]
    unfold meanPartial
    rw [Finset.sum_range_succ]
    ring

theorem var_step (x : ℝ) (N : ℕ) :
    scale N^2*curvature (argument x N)=
      scale (N+1)^2*curvature (argument x (N+1))+binaryVar x N := by
  have h := curvature_dup_global (argument x (N+1))
  rw [argument_succ] at h
  unfold binaryVar
  rw [scale_succ]
  linear_combination scale N^2/4*h

theorem var_residual (x : ℝ) (N : ℕ) :
    curvature x=varPartial x N+scale N^2*curvature (argument x N) := by
  induction N with
  | zero => simp [argument,scale,varPartial]
  | succ N ih =>
    conv_lhs => rw [ih,var_step x N]
    unfold varPartial
    rw [Finset.sum_range_succ]
    ring

theorem product_partial_eq (x : ℝ) (N : ℕ) :
    productPartial x N=profile x/profile (argument x N) := by
  apply (eq_div_iff (profile_positive _).ne').2
  rw [mul_comm,← product_residual x N]

theorem product_limit (x : ℝ) : Tendsto (productPartial x) atTop (𝓝 (profile x)) := by
  have hp := ((profile_analytic 0).continuousAt.tendsto.comp (argument_limit x))
  rw [profile_zero] at hp
  have h : Tendsto (fun n=>profile x/profile (argument x n)) atTop (𝓝 (profile x/1)) := tendsto_const_nhds.div hp one_ne_zero
  simpa only [div_one,← product_partial_eq] using h

theorem scale_limit : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem mean_remainder_limit (x : ℝ) :
    Tendsto (fun N=>scale N*langevin (argument x N)) atTop (𝓝 0) := by
  have hl := (langevin_analytic 0).continuousAt.tendsto.comp (argument_limit x)
  simpa [langevin] using scale_limit.mul hl

theorem var_remainder_limit (x : ℝ) :
    Tendsto (fun N=>scale N^2*curvature (argument x N)) atTop (𝓝 0) := by
  have hv := curvature_continuous.continuousAt.tendsto.comp (argument_limit x)
  simpa using (scale_limit.pow 2).mul hv

theorem mean_limit (x : ℝ) : Tendsto (meanPartial x) atTop (𝓝 (langevin x)) := by
  have he : meanPartial x=fun N=>langevin x-scale N*langevin (argument x N) := by
    funext N
    linarith only [mean_residual x N]
  rw [he]
  simpa using tendsto_const_nhds.sub (mean_remainder_limit x)

theorem var_limit (x : ℝ) : Tendsto (varPartial x) atTop (𝓝 (curvature x)) := by
  have he : varPartial x=fun N=>curvature x-scale N^2*curvature (argument x N) := by
    funext N
    linarith only [var_residual x N]
  rw [he]
  simpa using tendsto_const_nhds.sub (var_remainder_limit x)

theorem binaryVar_nonneg (x : ℝ) (n : ℕ) : 0≤binaryVar x n := by
  unfold binaryVar
  positivity

theorem binaryVar_bound (x : ℝ) (n : ℕ) : binaryVar x n≤ scale (n+1)^2 := by
  unfold binaryVar
  have hc : 1≤Real.cosh (argument x (n+1)) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (argument x (n+1)),Real.cosh_pos (argument x (n+1)),sq_nonneg (Real.sinh (argument x (n+1)))]
  apply div_le_self (sq_nonneg _) 
  nlinarith

theorem binaryMean_bound (x : ℝ) (n : ℕ) : ‖binaryMean x n‖≤ scale (n+1) := by
  have hc := Real.cosh_pos (argument x (n+1))
  have hs : |Real.sinh (argument x (n+1))|≤Real.cosh (argument x (n+1)) := by
    have he := Real.cosh_sq_sub_sinh_sq (argument x (n+1))
    nlinarith [sq_abs (Real.sinh (argument x (n+1))),abs_nonneg (Real.sinh (argument x (n+1)))]
  unfold binaryMean
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (scale_pos _),Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left ((div_le_one hc).mpr hs) (scale_pos _).le).trans_eq (mul_one _)

theorem mean_summable (x : ℝ) : Summable (binaryMean x) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_left (1/2:ℝ)
  apply Summable.of_norm_bounded hs
  intro n
  simpa [scale,pow_succ,mul_comm] using binaryMean_bound x n

theorem var_summable (x : ℝ) : Summable (binaryVar x) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ)) (by norm_num : (1/4:ℝ)<1)).mul_left (1/4:ℝ)
  apply Summable.of_nonneg_of_le (binaryVar_nonneg x) _ hs
  intro n
  have h : scale (n+1)^2=(1/4:ℝ)*(1/4:ℝ)^n := by
    rw [scale_succ]
    unfold scale
    rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num <;> ring
  rw [← h]
  exact binaryVar_bound x n

theorem binary_mean_identity (x : ℝ) : (∑' n,binaryMean x n)=langevin x :=
  tendsto_nhds_unique (mean_summable x).hasSum.tendsto_sum_nat (mean_limit x)

theorem binary_var_identity (x : ℝ) : (∑' n,binaryVar x n)=deriv langevin x :=
  tendsto_nhds_unique (var_summable x).hasSum.tendsto_sum_nat (var_limit x)

theorem variance_truncation_strict (x : ℝ) (N : ℕ) : varPartial x N<curvature x := by
  have h := var_residual x N
  linarith [mul_pos (pow_pos (scale_pos N) 2) (curvature_positive (argument x N))]

end Manuscript14.DyadicEulerianDecomposition

#print axioms Manuscript14.DyadicEulerianDecomposition.scale
#print axioms Manuscript14.DyadicEulerianDecomposition.argument
#print axioms Manuscript14.DyadicEulerianDecomposition.curvature
#print axioms Manuscript14.DyadicEulerianDecomposition.scale_pos
#print axioms Manuscript14.DyadicEulerianDecomposition.scale_succ
#print axioms Manuscript14.DyadicEulerianDecomposition.argument_succ
#print axioms Manuscript14.DyadicEulerianDecomposition.argument_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.profile_dup
#print axioms Manuscript14.DyadicEulerianDecomposition.langevin_dup_global
#print axioms Manuscript14.DyadicEulerianDecomposition.curvature_value
#print axioms Manuscript14.DyadicEulerianDecomposition.curvature_zero
#print axioms Manuscript14.DyadicEulerianDecomposition.curvature_continuous
#print axioms Manuscript14.DyadicEulerianDecomposition.curvature_positive
#print axioms Manuscript14.DyadicEulerianDecomposition.binaryFactor
#print axioms Manuscript14.DyadicEulerianDecomposition.binaryMean
#print axioms Manuscript14.DyadicEulerianDecomposition.binaryVar
#print axioms Manuscript14.DyadicEulerianDecomposition.curvature_dup_global
#print axioms Manuscript14.DyadicEulerianDecomposition.productPartial
#print axioms Manuscript14.DyadicEulerianDecomposition.meanPartial
#print axioms Manuscript14.DyadicEulerianDecomposition.varPartial
#print axioms Manuscript14.DyadicEulerianDecomposition.product_partial_pos
#print axioms Manuscript14.DyadicEulerianDecomposition.product_step
#print axioms Manuscript14.DyadicEulerianDecomposition.product_residual
#print axioms Manuscript14.DyadicEulerianDecomposition.mean_step
#print axioms Manuscript14.DyadicEulerianDecomposition.mean_residual
#print axioms Manuscript14.DyadicEulerianDecomposition.var_step
#print axioms Manuscript14.DyadicEulerianDecomposition.var_residual
#print axioms Manuscript14.DyadicEulerianDecomposition.product_partial_eq
#print axioms Manuscript14.DyadicEulerianDecomposition.product_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.scale_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.mean_remainder_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.var_remainder_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.mean_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.var_limit
#print axioms Manuscript14.DyadicEulerianDecomposition.binaryVar_nonneg
#print axioms Manuscript14.DyadicEulerianDecomposition.binaryVar_bound
#print axioms Manuscript14.DyadicEulerianDecomposition.binaryMean_bound
#print axioms Manuscript14.DyadicEulerianDecomposition.mean_summable
#print axioms Manuscript14.DyadicEulerianDecomposition.var_summable
#print axioms Manuscript14.DyadicEulerianDecomposition.binary_mean_identity
#print axioms Manuscript14.DyadicEulerianDecomposition.binary_var_identity
#print axioms Manuscript14.DyadicEulerianDecomposition.variance_truncation_strict
