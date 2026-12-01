import Mathlib

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
noncomputable section
namespace Manuscript14PascalElliptic
set_option maxHeartbeats 3000000

/-- The literal normalized central binomial coefficients of (255–256). -/
def halfCoeff (K : Type*) [Field K] (n : ℕ) : K :=
  (Nat.centralBinom n:K)/(4:K)^n

theorem halfCoeff_zero (K : Type*) [Field K] : halfCoeff K 0=1 := by
  simp [halfCoeff]

theorem halfCoeff_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    halfCoeff K (n+1)=halfCoeff K n*((n:K)+1/2)/((n:K)+1) := by
  have h : ((n:K)+1)*(Nat.centralBinom (n+1):K)=
      2*(2*(n:K)+1)*(Nat.centralBinom n:K) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have h' : (Nat.centralBinom (n+1):K)=
      2*(2*(n:K)+1)*(Nat.centralBinom n:K)/((n:K)+1) :=
    (eq_div_iff hn).2 (by rw [mul_comm]; exact h)
  unfold halfCoeff
  rw [h',pow_succ]
  have h4 : (4:K)^n≠0 := pow_ne_zero _ (by norm_num)
  field_simp [hn,h4]
  ring

theorem halfCoeff_ascPochhammer (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (ascPochhammer K n).eval (1/2:K)=(n.factorial:K)*halfCoeff K n := by
  induction n with
  | zero => simp [halfCoeff_zero]
  | succ n ih =>
    rw [ascPochhammer_succ_eval,ih,halfCoeff_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hn : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn]
    ring

theorem halfCoeff_binomial (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Ring.choose ((1/2:K)+n-1) n=halfCoeff K n := by
  rw [← Ring.multichoose_eq]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/2:K) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval,halfCoeff_ascPochhammer,← Nat.cast_smul_eq_nsmul K,smul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) h

theorem halfCoeff_nonneg (n : ℕ) : 0≤halfCoeff ℝ n := by
  unfold halfCoeff
  positivity

theorem halfCoeff_le_one (n : ℕ) : halfCoeff ℝ n≤1 := by
  unfold halfCoeff
  apply (div_le_one (by positivity)).2
  exact_mod_cast Nat.centralBinom_le_four_pow n

theorem halfCoeff_cast (n : ℕ) : (halfCoeff ℝ n:ℂ)=halfCoeff ℂ n := by
  simp [halfCoeff]

theorem halfCoeff_norm_le_one (n : ℕ) : ‖halfCoeff ℂ n‖≤1 := by
  rw [← halfCoeff_cast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (halfCoeff_nonneg n)]
  exact halfCoeff_le_one n

/-- Every even sine moment on the actual half-period. -/
theorem sine_even_moment (n : ℕ) :
    (∫ t in (0:ℝ)..(Real.pi/2), Real.sin t^(2*n))=(Real.pi/2)*halfCoeff ℝ n := by
  induction n with
  | zero => simp [halfCoeff_zero]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,integral_sin_pow,ih,halfCoeff_succ]
    simp [Real.sin_zero,Real.cos_pi_div_two,zero_pow (show 2*n+1≠0 by omega)]
    have h : (n:ℝ)+1≠0 := by positivity
    field_simp [h] <;> ring

def kernel (z : ℂ) (t : ℝ) : ℂ :=
  1/(1-z*(Real.sin t:ℂ)^2)^(1/2:ℂ)

def kernelTerm (z : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  halfCoeff ℂ n*z^n*(Real.sin t:ℂ)^(2*n)

theorem sine_complex_norm_le (t : ℝ) : ‖(Real.sin t:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_sin_le_one t

theorem kernelTerm_norm_le (z : ℂ) (n : ℕ) (t : ℝ) :
    ‖kernelTerm z n t‖≤‖z‖^n := by
  unfold kernelTerm
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  have hs : ‖(Real.sin t:ℂ)‖^(2*n)≤1 :=
    pow_le_one₀ (norm_nonneg _) (sine_complex_norm_le t)
  calc
    _ ≤ (1*‖z‖^n)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (halfCoeff_norm_le_one n) (by positivity))
      hs (by positivity) (by positivity)
    _ = _ := by ring

theorem kernel_hasSum (z : ℂ) (hz : ‖z‖<1) (t : ℝ) :
    HasSum (fun n : ℕ => kernelTerm z n t) (kernel z t) := by
  let w := z*(Real.sin t:ℂ)^2
  have hw : ‖w‖<1 := by
    unfold w
    rw [norm_mul,norm_pow]
    exact ((mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg _) (sine_complex_norm_le t)) (norm_nonneg z)).trans_eq
      (mul_one _)).trans_lt hz
  have hmem : w∈Metric.eball (0:ℂ) 1 := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hw |>.trans_eq ENNReal.ofReal_one
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1/2:ℂ)).hasSum hmem
  simp only [zero_add,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,halfCoeff_binomial] at h
  change HasSum (fun n : ℕ => halfCoeff ℂ n*w^n) (kernel z t) at h
  convert h using 1
  funext n
  unfold kernelTerm w
  rw [mul_pow,← pow_mul]
  ring

theorem kernelTerm_integral (z : ℂ) (n : ℕ) :
    (∫ t in (0:ℝ)..(Real.pi/2), kernelTerm z n t)=
      ((Real.pi:ℂ)/2)*(halfCoeff ℂ n)^2*z^n := by
  unfold kernelTerm
  rw [intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun t : ℝ => Real.sin t^(2*n)) volume 0 (Real.pi/2) :=
    (Real.continuous_sin.pow _).intervalIntegrable _ _
  have h := Complex.ofRealCLM.intervalIntegral_comp_comm hi
  have h' : (∫ t in (0:ℝ)..(Real.pi/2), (Real.sin t:ℂ)^(2*n)) =
      Complex.ofReal (∫ t in (0:ℝ)..(Real.pi/2), Real.sin t^(2*n)) := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_pow] using h
  rw [h',sine_even_moment]
  push_cast
  rw [halfCoeff_cast]
  ring

/-- Termwise integration is justified by a summable geometric majorant,
not assumed as an identity of integrals. -/
theorem kernel_integral_hasSum (z : ℂ) (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => ((Real.pi:ℂ)/2)*(halfCoeff ℂ n)^2*z^n)
      (∫ t in (0:ℝ)..(Real.pi/2), kernel z t) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) (Real.pi/2))
  have hp : (0:ℝ)≤Real.pi/2 := by positivity
  letI : IsFiniteMeasure μ := by
    unfold μ
    exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]; simp⟩
  have h := hasSum_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n t => kernelTerm z n t) (f:=kernel z)
    (fun n (_ : ℝ) => ‖z‖^n)
    (fun n => (show Continuous (kernelTerm z n) from by unfold kernelTerm; fun_prop).aestronglyMeasurable)
    (fun n => Eventually.of_forall (kernelTerm_norm_le z n))
    (Eventually.of_forall (fun _ => summable_geometric_of_lt_one (norm_nonneg z) hz))
    (integrable_const _)
    (Eventually.of_forall (kernel_hasSum z hz))
  have ht : HasSum (fun n : ℕ => ∫ t in (0:ℝ)..(Real.pi/2), kernelTerm z n t)
      (∫ t in (0:ℝ)..(Real.pi/2), kernel z t) := by
    simpa only [μ,intervalIntegral.integral_of_le hp] using h
  simpa only [kernelTerm_integral] using ht

def gaussSeries (z : ℂ) : ℂ := ∑' n : ℕ, (halfCoeff ℂ n)^2*z^n
def normalizedPeriod (z : ℂ) : ℂ :=
  (2/(Real.pi:ℂ))*(∫ t in (0:ℝ)..(Real.pi/2), kernel z t)

theorem gaussSeries_norm_summable (z : ℂ) (hz : ‖z‖<1) :
    Summable (fun n : ℕ => ‖(halfCoeff ℂ n)^2*z^n‖) := by
  apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
  · intro n; exact norm_nonneg _
  · intro n
    rw [norm_mul,norm_pow,norm_pow]
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (norm_nonneg _) (halfCoeff_norm_le_one n)) (pow_nonneg (norm_nonneg z) n)

/-- Literal analytic identification of the normalized elliptic period
on the complex unit disk, with the branch fixed by the binomial expansion. -/
theorem normalizedPeriod_eq_gaussSeries (z : ℂ) (hz : ‖z‖<1) :
    normalizedPeriod z=gaussSeries z := by
  have h := (kernel_integral_hasSum z hz).tsum_eq
  unfold normalizedPeriod gaussSeries
  rw [← h]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp] <;> ring

def latticeSeries (q : ℂ) : ℂ := ∑' n : ℕ, (Nat.centralBinom n:ℂ)^2*q^(2*n)

theorem gaussSeries_lattice (q : ℂ) : gaussSeries (16*q^2)=latticeSeries q := by
  unfold gaussSeries latticeSeries
  apply tsum_congr
  intro n
  unfold halfCoeff
  rw [mul_pow,← pow_mul]
  have h4 : (4:ℂ)^n≠0 := pow_ne_zero _ (by norm_num)
  have h16 : (16:ℂ)^n=((4:ℂ)^n)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [h16]
  field_simp [h4]

theorem elliptic_period_lattice (q : ℂ) (hq : ‖q‖<1/4) :
    normalizedPeriod (16*q^2)=latticeSeries q := by
  have hz : ‖(16:ℂ)*q^2‖<1 := by
    rw [norm_mul,norm_pow]
    norm_num
    nlinarith [norm_nonneg q,sq_nonneg (‖q‖-1/4)]
  rw [normalizedPeriod_eq_gaussSeries _ hz,gaussSeries_lattice]

end Manuscript14PascalElliptic
#print axioms Manuscript14PascalElliptic.halfCoeff_zero
#print axioms Manuscript14PascalElliptic.halfCoeff_succ
#print axioms Manuscript14PascalElliptic.halfCoeff_ascPochhammer
#print axioms Manuscript14PascalElliptic.halfCoeff_binomial
#print axioms Manuscript14PascalElliptic.halfCoeff_nonneg
#print axioms Manuscript14PascalElliptic.halfCoeff_le_one
#print axioms Manuscript14PascalElliptic.halfCoeff_cast
#print axioms Manuscript14PascalElliptic.halfCoeff_norm_le_one
#print axioms Manuscript14PascalElliptic.sine_even_moment
#print axioms Manuscript14PascalElliptic.sine_complex_norm_le
#print axioms Manuscript14PascalElliptic.kernelTerm_norm_le
#print axioms Manuscript14PascalElliptic.kernel_hasSum
#print axioms Manuscript14PascalElliptic.kernelTerm_integral
#print axioms Manuscript14PascalElliptic.kernel_integral_hasSum
#print axioms Manuscript14PascalElliptic.gaussSeries_norm_summable
#print axioms Manuscript14PascalElliptic.normalizedPeriod_eq_gaussSeries
#print axioms Manuscript14PascalElliptic.gaussSeries_lattice
#print axioms Manuscript14PascalElliptic.elliptic_period_lattice
