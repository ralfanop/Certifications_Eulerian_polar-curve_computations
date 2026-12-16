import UniformLanczos.M12CutoffComplexExponentialPolynomial
import UniformLanczos.M12NormalizedTaylorCore20261215
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Identify the entire right-hand side of FiniteCutoffIdentity with
the actual normalized coefficient of the bounded exponential entry.
All limits use the existing uniform exponential tail and Mathlib's
locally uniform holomorphic derivative theorem. -/
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset Filter Complex
open scoped Topology
open M12BilateralJacobi
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffDiskMajorant
open UniformLanczos.M12CutoffEvenExponentialPolynomial
open UniformLanczos.M12CutoffComplexExponentialPolynomial
namespace UniformLanczos.M12CutoffExponentialTaylorTransfer

def expEntry (b : Profiles) (a t : ℝ) (q R : ℕ) (w : ℂ) : ℂ :=
  entry (NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • cutoffComplexOperator b a q R w)) 0 0

def expPolynomial (b : Profiles) (a t : ℝ) (q R L : ℕ) : Polynomial ℂ :=
  (cutoffEvenExpPolynomial b a t q R L).map Complex.ofRealHom

def scalarTaylor (g : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * iteratedDeriv n g 0

/-- Mathlib's polynomial differentiation and coefficient formula give
the precise normalized scalar coefficient, without a numerical fit. -/
theorem polynomial_taylor_coefficient (p : Polynomial ℂ) (n : ℕ) :
    scalarTaylor (fun w => p.eval w) n = p.coeff n := by
  have he (k : ℕ) (P : Polynomial ℂ) :
      iteratedDeriv k (fun w => P.eval w) =
        (fun w => (Polynomial.derivative^[k] P).eval w) := by
    induction k generalizing P with
    | zero => simp [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ',
        show deriv (fun w => P.eval w) = (fun w => P.derivative.eval w) from
          funext (fun w => P.deriv),
        ih, Function.iterate_succ_apply]
  unfold scalarTaylor
  rw [he]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem exponential_polynomial_taylor (b : Profiles) (a t : ℝ) (q R L : ℕ) :
    scalarTaylor (fun w => (expPolynomial b a t q R L).eval w) q =
      ((∑ l∈range L,cutTerm b a t q R l:ℝ):ℂ) := by
  rw [polynomial_taylor_coefficient,expPolynomial,Polynomial.coeff_map,cutoff_even_exp_coeff]
  rfl

/-- The literal finite even polynomials converge uniformly on the
closed unit disk to the actual exponential entry. -/
theorem cutoff_exp_polynomial_uniform (b : Profiles) (a t : ℝ) (q R : ℕ) :
    TendstoUniformlyOn (fun L w => (expPolynomial b a t q R L).eval w)
      (expEntry b a t q R) atTop (Metric.closedBall (0:ℂ) 1) := by
  let T : ℝ := ‖((2*t:ℝ):ℂ)‖
  let D : ℝ := T*diskBound b a 1 q R
  let K : ℝ := ∑' n : ℕ,D^n/(n.factorial:ℝ)
  have hnat : Tendsto (fun L : ℕ => 2*L) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    exact ⟨n,fun L hL => by omega⟩
  have hzero : Tendsto (fun n : ℕ => D^n/(n.factorial:ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial D).tendsto_atTop_zero
  have htail : Tendsto (fun L : ℕ => (D^(2*L)/((2*L).factorial:ℝ))*K) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (hzero.comp hnat).mul_const K
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ L : ℕ in atTop, (D^(2*L)/((2*L).factorial:ℝ))*K<ε :=
    htail (Iio_mem_nhds hε)
  filter_upwards [hev] with L hL w hw
  have hwn : ‖w‖≤1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  rw [dist_eq_norm,expPolynomial,Polynomial.eval_map]
  exact (complex_even_polynomial_error b a t 1 T q R L w hwn le_rfl).trans_lt hL

/-- Extract exactly the required Taylor coefficient after taking the
exponential limit. This is the walk-series side of the final cutoff
identity, with no remaining assumed coefficient interchange. -/
theorem actual_exponential_taylor_walk_series (b : Profiles) (a t : ℝ) (q R : ℕ) :
    scalarTaylor (expEntry b a t q R) q = ((∑' l,cutTerm b a t q R l:ℝ):ℂ) := by
  let P : ℕ → ℂ → ℂ := fun L w => (expPolynomial b a t q R L).eval w
  let G : ℂ → ℂ := expEntry b a t q R
  have hP : ∀ L, Differentiable ℂ (P L) := fun L =>
    (expPolynomial b a t q R L).differentiable
  have hu : TendstoLocallyUniformlyOn P G atTop (Metric.ball (0:ℂ) 1) :=
    ((cutoff_exp_polynomial_uniform b a t q R).mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hder (n : ℕ) :
      TendstoLocallyUniformlyOn (fun L => iteratedDeriv n (P L))
        (iteratedDeriv n G) atTop (Metric.ball (0:ℂ) 1) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hu
    | succ n ih =>
      have hd : ∀ᶠ L : ℕ in atTop,
          DifferentiableOn ℂ (iteratedDeriv n (P L)) (Metric.ball (0:ℂ) 1) :=
        Eventually.of_forall (fun L =>
          ((show ContDiff ℂ (n+1) (P L) from (hP L).contDiff).differentiable_iteratedDeriv' n).differentiableOn)
      simpa only [iteratedDeriv_succ,Function.comp_def] using
        ih.deriv hd Metric.isOpen_ball
  have hlim := (hder q).tendsto_at (Metric.mem_ball_self (by norm_num : (0:ℝ)<1))
  have hTaylor : Tendsto (fun L => scalarTaylor (P L) q) atTop
      (𝓝 (scalarTaylor G q)) := by
    exact hlim.const_mul (q.factorial:ℂ)⁻¹
  have hWalk : Tendsto (fun L : ℕ => ((∑ l∈range L,cutTerm b a t q R l:ℝ):ℂ))
      atTop (𝓝 ((∑' l,cutTerm b a t q R l:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (cutoff_series_summable b a t q R).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique hTaylor
  apply hWalk.congr'
  filter_upwards [] with L
  exact (exponential_polynomial_taylor b a t q R L).symm

end UniformLanczos.M12CutoffExponentialTaylorTransfer
#print axioms UniformLanczos.M12CutoffExponentialTaylorTransfer.polynomial_taylor_coefficient
#print axioms UniformLanczos.M12CutoffExponentialTaylorTransfer.exponential_polynomial_taylor
#print axioms UniformLanczos.M12CutoffExponentialTaylorTransfer.cutoff_exp_polynomial_uniform
#print axioms UniformLanczos.M12CutoffExponentialTaylorTransfer.actual_exponential_taylor_walk_series
