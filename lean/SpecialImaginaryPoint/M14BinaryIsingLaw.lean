import SpecialImaginaryPoint.M14DyadicEulerianDecomposition

/-! The binary Ising reading of the Eulerian profile: a concrete finite
law of independent two-state spins with moments 2^(-k). Recursive
partition and raw moments are computed by adding exactly one spin.
This realizes the finite sums as the magnetization and susceptibility
of the specific chain, and identifies their infinite-chain limits. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.BinaryIsingLaw
open Manuscript14.DyadicEulerianDecomposition M14.EulerianLegendre Filter
open scoped BigOperators Topology

def momentSize (n : ℕ) : ℝ := scale (n+1)
def up (x : ℝ) (n : ℕ) : ℝ := Real.exp (x*momentSize n)/2
def down (x : ℝ) (n : ℕ) : ℝ := Real.exp (-(x*momentSize n))/2
def siteMass (x : ℝ) (n : ℕ) : ℝ := up x n+down x n
def siteFirst (x : ℝ) (n : ℕ) : ℝ := momentSize n*(up x n-down x n)
def siteSecond (x : ℝ) (n : ℕ) : ℝ := momentSize n^2*siteMass x n

theorem up_pos (x : ℝ) (n : ℕ) : 0<up x n := by unfold up; positivity
theorem down_pos (x : ℝ) (n : ℕ) : 0<down x n := by unfold down; positivity

theorem siteMass_exact (x : ℝ) (n : ℕ) : siteMass x n=binaryFactor x n := by
  unfold siteMass up down binaryFactor argument momentSize
  rw [Real.cosh_eq]
  ring

theorem siteMass_pos (x : ℝ) (n : ℕ) : 0<siteMass x n :=
  add_pos (up_pos x n) (down_pos x n)

theorem siteFirst_exact (x : ℝ) (n : ℕ) :
    siteFirst x n=momentSize n*Real.sinh (argument x (n+1)) := by
  unfold siteFirst up down argument momentSize
  rw [Real.sinh_eq]
  ring

def pUp (x : ℝ) (n : ℕ) := up x n/siteMass x n
def pDown (x : ℝ) (n : ℕ) := down x n/siteMass x n

theorem pUp_pos (x : ℝ) (n : ℕ) : 0<pUp x n :=
  div_pos (up_pos x n) (siteMass_pos x n)

theorem pDown_pos (x : ℝ) (n : ℕ) : 0<pDown x n :=
  div_pos (down_pos x n) (siteMass_pos x n)

theorem probabilities_sum (x : ℝ) (n : ℕ) : pUp x n+pDown x n=1 := by
  unfold pUp pDown
  rw [← add_div,← siteMass,div_self (siteMass_pos x n).ne']

theorem pUp_lt_one (x : ℝ) (n : ℕ) : pUp x n<1 := by
  linarith [probabilities_sum x n,pDown_pos x n]

theorem pDown_lt_one (x : ℝ) (n : ℕ) : pDown x n<1 := by
  linarith [probabilities_sum x n,pUp_pos x n]

theorem site_expectation (x : ℝ) (n : ℕ) :
    momentSize n*(pUp x n-pDown x n)=binaryMean x n := by
  unfold pUp pDown
  rw [← sub_div,← mul_div_assoc,← siteFirst,siteFirst_exact,siteMass_exact]
  unfold binaryMean binaryFactor momentSize
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

theorem site_normalized_first (x : ℝ) (n : ℕ) :
    siteFirst x n/siteMass x n=binaryMean x n := by
  rw [← site_expectation]
  unfold siteFirst pUp pDown
  ring

theorem site_normalized_second (x : ℝ) (n : ℕ) :
    siteSecond x n/siteMass x n=momentSize n^2 := by
  unfold siteSecond
  exact mul_div_cancel_right₀ _ (siteMass_pos x n).ne'

theorem site_variance (x : ℝ) (n : ℕ) :
    siteSecond x n/siteMass x n-(siteFirst x n/siteMass x n)^2=binaryVar x n := by
  rw [site_normalized_first,site_normalized_second]
  unfold binaryVar binaryMean momentSize
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos (argument x (n+1))).ne'
  field_simp [hc]
  linear_combination scale (n+1)^2*Real.cosh_sq_sub_sinh_sq (argument x (n+1))

/-- Unnormalized first three moments of the actual finite binary law:
each level is shifted by ±2^(-(n+1)), with unnormalized weights
exp(±x*2^(-(n+1)))/2. -/
def raw (x : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1,0,0)
  | n+1 =>
    let p := raw x n
    (p.1*siteMass x n,
     p.2.1*siteMass x n+p.1*siteFirst x n,
     p.2.2*siteMass x n+2*p.2.1*siteFirst x n+p.1*siteSecond x n)

def partition (x : ℝ) (n : ℕ) := (raw x n).1
def rawFirst (x : ℝ) (n : ℕ) := (raw x n).2.1
def rawSecond (x : ℝ) (n : ℕ) := (raw x n).2.2

theorem partition_exact (x : ℝ) (n : ℕ) : partition x n=productPartial x n := by
  induction n with
  | zero => simp [partition,raw,productPartial]
  | succ n ih =>
    change partition x n*siteMass x n=productPartial x (n+1)
    rw [ih,siteMass_exact]
    exact (Finset.prod_range_succ (binaryFactor x) n).symm

theorem partition_pos (x : ℝ) (n : ℕ) : 0<partition x n := by
  rw [partition_exact]
  exact product_partial_pos x n

def chainMean (x : ℝ) (n : ℕ) := rawFirst x n/partition x n
def chainSecond (x : ℝ) (n : ℕ) := rawSecond x n/partition x n
def chainVariance (x : ℝ) (n : ℕ) := chainSecond x n-chainMean x n^2

theorem chainMean_step (x : ℝ) (n : ℕ) :
    chainMean x (n+1)=chainMean x n+binaryMean x n := by
  rw [← site_normalized_first]
  change (rawFirst x n*siteMass x n+partition x n*siteFirst x n)/
    (partition x n*siteMass x n)=rawFirst x n/partition x n+siteFirst x n/siteMass x n
  field_simp [(partition_pos x n).ne',(siteMass_pos x n).ne']
  ring

theorem chainSecond_step (x : ℝ) (n : ℕ) :
    chainSecond x (n+1)=chainSecond x n+2*chainMean x n*binaryMean x n+momentSize n^2 := by
  rw [← site_normalized_first,← site_normalized_second]
  change (rawSecond x n*siteMass x n+2*rawFirst x n*siteFirst x n+partition x n*siteSecond x n)/
    (partition x n*siteMass x n)=rawSecond x n/partition x n+
    2*(rawFirst x n/partition x n)*(siteFirst x n/siteMass x n)+siteSecond x n/siteMass x n
  field_simp [(partition_pos x n).ne',(siteMass_pos x n).ne']
  ring

theorem chainVariance_step (x : ℝ) (n : ℕ) :
    chainVariance x (n+1)=chainVariance x n+binaryVar x n := by
  unfold chainVariance
  rw [chainSecond_step,chainMean_step,← site_variance,site_normalized_second,site_normalized_first]
  ring

theorem chainMean_exact (x : ℝ) (n : ℕ) : chainMean x n=meanPartial x n := by
  induction n with
  | zero => simp [chainMean,rawFirst,partition,raw,meanPartial]
  | succ n ih =>
    rw [chainMean_step,ih]
    exact (Finset.sum_range_succ (binaryMean x) n).symm

theorem chainVariance_exact (x : ℝ) (n : ℕ) : chainVariance x n=varPartial x n := by
  induction n with
  | zero => simp [chainVariance,chainSecond,chainMean,rawFirst,rawSecond,partition,raw,varPartial]
  | succ n ih =>
    rw [chainVariance_step,ih]
    exact (Finset.sum_range_succ (binaryVar x) n).symm

theorem chainVariance_nonneg (x : ℝ) (n : ℕ) : 0≤chainVariance x n := by
  rw [chainVariance_exact]
  exact Finset.sum_nonneg (fun k _=>binaryVar_nonneg x k)

theorem chainVariance_strict_increase (x : ℝ) (n : ℕ) :
    chainVariance x n<chainVariance x (n+1) := by
  rw [chainVariance_step]
  have h : 0<binaryVar x n := by unfold binaryVar; exact div_pos (pow_pos (scale_pos _) _) (pow_pos (Real.cosh_pos _) _)
  linarith

theorem chain_partition_limit (x : ℝ) : Tendsto (partition x) atTop (𝓝 (profile x)) := by
  rw [funext (partition_exact x)]
  exact product_limit x

theorem chain_mean_limit (x : ℝ) : Tendsto (chainMean x) atTop (𝓝 (langevin x)) := by
  rw [funext (chainMean_exact x)]
  exact mean_limit x

theorem chain_variance_limit (x : ℝ) : Tendsto (chainVariance x) atTop (𝓝 (curvature x)) := by
  rw [funext (chainVariance_exact x)]
  exact var_limit x

theorem chain_second_limit (x : ℝ) :
    Tendsto (chainSecond x) atTop (𝓝 (curvature x+langevin x^2)) := by
  have he : chainSecond x=fun n=>chainVariance x n+chainMean x n^2 := by
    funext n
    unfold chainVariance
    ring
  rw [he]
  exact (chain_variance_limit x).add ((chain_mean_limit x).pow 2)

theorem chain_exact_deficit (x : ℝ) (n : ℕ) :
    curvature x-chainVariance x n=scale n^2*curvature (argument x n) := by
  rw [chainVariance_exact]
  linarith only [var_residual x n]

end Manuscript14.BinaryIsingLaw

#print axioms Manuscript14.BinaryIsingLaw.momentSize
#print axioms Manuscript14.BinaryIsingLaw.up
#print axioms Manuscript14.BinaryIsingLaw.down
#print axioms Manuscript14.BinaryIsingLaw.siteMass
#print axioms Manuscript14.BinaryIsingLaw.siteFirst
#print axioms Manuscript14.BinaryIsingLaw.siteSecond
#print axioms Manuscript14.BinaryIsingLaw.up_pos
#print axioms Manuscript14.BinaryIsingLaw.down_pos
#print axioms Manuscript14.BinaryIsingLaw.siteMass_exact
#print axioms Manuscript14.BinaryIsingLaw.siteMass_pos
#print axioms Manuscript14.BinaryIsingLaw.siteFirst_exact
#print axioms Manuscript14.BinaryIsingLaw.pUp
#print axioms Manuscript14.BinaryIsingLaw.pDown
#print axioms Manuscript14.BinaryIsingLaw.pUp_pos
#print axioms Manuscript14.BinaryIsingLaw.pDown_pos
#print axioms Manuscript14.BinaryIsingLaw.probabilities_sum
#print axioms Manuscript14.BinaryIsingLaw.pUp_lt_one
#print axioms Manuscript14.BinaryIsingLaw.pDown_lt_one
#print axioms Manuscript14.BinaryIsingLaw.site_expectation
#print axioms Manuscript14.BinaryIsingLaw.site_normalized_first
#print axioms Manuscript14.BinaryIsingLaw.site_normalized_second
#print axioms Manuscript14.BinaryIsingLaw.site_variance
#print axioms Manuscript14.BinaryIsingLaw.raw
#print axioms Manuscript14.BinaryIsingLaw.partition
#print axioms Manuscript14.BinaryIsingLaw.rawFirst
#print axioms Manuscript14.BinaryIsingLaw.rawSecond
#print axioms Manuscript14.BinaryIsingLaw.partition_exact
#print axioms Manuscript14.BinaryIsingLaw.partition_pos
#print axioms Manuscript14.BinaryIsingLaw.chainMean
#print axioms Manuscript14.BinaryIsingLaw.chainSecond
#print axioms Manuscript14.BinaryIsingLaw.chainVariance
#print axioms Manuscript14.BinaryIsingLaw.chainMean_step
#print axioms Manuscript14.BinaryIsingLaw.chainSecond_step
#print axioms Manuscript14.BinaryIsingLaw.chainVariance_step
#print axioms Manuscript14.BinaryIsingLaw.chainMean_exact
#print axioms Manuscript14.BinaryIsingLaw.chainVariance_exact
#print axioms Manuscript14.BinaryIsingLaw.chainVariance_nonneg
#print axioms Manuscript14.BinaryIsingLaw.chainVariance_strict_increase
#print axioms Manuscript14.BinaryIsingLaw.chain_partition_limit
#print axioms Manuscript14.BinaryIsingLaw.chain_mean_limit
#print axioms Manuscript14.BinaryIsingLaw.chain_variance_limit
#print axioms Manuscript14.BinaryIsingLaw.chain_second_limit
#print axioms Manuscript14.BinaryIsingLaw.chain_exact_deficit
