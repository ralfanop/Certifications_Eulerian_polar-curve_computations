import EulerianGrothendieck.JacobiHigherJetSpatialRemoval20261201
import EulerianGrothendieck.JacobiNormalizedCauchy20261130
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Finset Filter Set MeasureTheory
open scoped Topology ENNReal
namespace M12InfiniteJetContour
open M12BilateralJacobi M12HigherJetSpatialRemoval M12LocalJetCutoff
open M12AnalyticResolvent M12NormalizedCauchy M12RecurrenceAllOrder M12JacobiPropagation

def cap (jet : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  1+2*∑ q ∈ range (N+1), jetGrowth jet q

theorem cap_ge_one (jet : ℕ → ℕ → ℝ) (N : ℕ) : 1≤cap jet N := by
  unfold cap
  have h : 0≤∑ q ∈ range (N+1), jetGrowth jet q :=
    Finset.sum_nonneg (fun q _ => jetGrowth_nonneg jet q)
  linarith

theorem cap_bounds (jet : ℕ → ℕ → ℝ) (N q : ℕ) (hq : q≤N) :
    2*jetGrowth jet q≤cap jet N := by
  have h := Finset.single_le_sum
    (f:=fun j => jetGrowth jet j) (fun j _ => jetGrowth_nonneg jet j)
    (Finset.mem_range.mpr (by omega : q<N+1))
  unfold cap
  linarith

def radius (m : ℤ) (d : ℕ) : ℝ := 1+|(m:ℝ)|+d

theorem radius_ge_one (m : ℤ) (d : ℕ) : 1≤radius m d := by
  unfold radius
  positivity

theorem radius_left (m : ℤ) (d : ℕ) : radius (m-1) d≤radius m (d+1) := by
  unfold radius
  push_cast
  have h := abs_sub (m:ℝ) 1
  rw [abs_one] at h
  linarith

theorem radius_right (m : ℤ) (d : ℕ) : radius (m+1) d≤radius m (d+1) := by
  unfold radius
  push_cast
  have h := abs_add_le (m:ℝ) 1
  rw [abs_one] at h
  linarith

def cutBond (u : Bonds) (jet : ℕ → ℕ → ℝ) (q R : ℕ) (m : ℤ) : ℝ :=
  if q=0 then u.1 m else cutoffJet jet q R m

theorem cutoffStep_row (u : Bonds) (jet : ℕ → ℕ → ℝ) (q R : ℕ) (x : H) (m : ℤ) :
    cutoffStep u jet q R x m =
      (cutBond u jet q R m:ℂ)*x (m-1)+(cutBond u jet q R (m+1):ℂ)*x (m+1) := by
  by_cases h : q=0
  · simp only [cutoffStep,cutBond,if_pos h,J_apply]
  · simp only [cutoffStep,cutBond,if_neg h,jetOperator_apply]

/-- Uniform in R, and with no exponential loss at order zero. -/
theorem cutBond_pair_bound (u : Bonds) (jet : ℕ → ℕ → ℝ) (N q R d : ℕ)
    (hq : q≤N) (m : ℤ) :
    |cutBond u jet q R m|+|cutBond u jet q R (m+1)| ≤
      (cap jet N*radius m (d+1))^q := by
  by_cases hz : q=0
  · subst q
    simp only [cutBond,if_pos rfl,pow_zero,
      abs_of_nonneg (u.2 m).1,abs_of_nonneg (u.2 (m+1)).1]
    linarith [(u.2 m).2,(u.2 (m+1)).2]
  have h1 : 1+|(m:ℝ)|≤radius m (d+1) := by unfold radius; positivity
  have h2 : 1+|((m+1:ℤ):ℝ)|≤radius m (d+1) := by
    unfold radius
    push_cast
    have h := abs_add_le (m:ℝ) 1
    rw [abs_one] at h
    linarith
  have hc : 0≤cap jet N := (zero_le_one.trans (cap_ge_one jet N))
  have hC : cap jet N≤(cap jet N)^q := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (cap_ge_one jet N) (Nat.one_le_iff_ne_zero.mpr hz)
  simp only [cutBond,if_neg hz]
  calc
    _ ≤ jetGrowth jet q*(1+|(m:ℝ)|)^q+
        jetGrowth jet q*(1+|((m+1:ℤ):ℝ)|)^q :=
      add_le_add (cutoffJet_polynomial_growth jet q R m)
        (cutoffJet_polynomial_growth jet q R (m+1))
    _ ≤ jetGrowth jet q*(radius m (d+1))^q+
        jetGrowth jet q*(radius m (d+1))^q := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 q) (jetGrowth_nonneg jet q))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 q) (jetGrowth_nonneg jet q))
    _ = (2*jetGrowth jet q)*(radius m (d+1))^q := by ring
    _ ≤ (cap jet N)^q*(radius m (d+1))^q :=
      mul_le_mul_of_nonneg_right ((cap_bounds jet N q hq).trans hC) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

theorem power_sum_bound (d n : ℕ) :
    (∑ q ∈ range (n+1), (d:ℝ)^(n-q))≤((d:ℝ)+1)^n := by
  rw [add_comm (d:ℝ) 1,add_pow]
  apply Finset.sum_le_sum
  intro q hq
  have hq' : q≤n := by have := Finset.mem_range.mp hq; omega
  have hchoose : (1:ℝ)≤(n.choose q:ℝ) := by
    exact_mod_cast Nat.choose_pos hq'
  simp only [one_pow,one_mul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hchoose (pow_nonneg (by positivity : 0≤(d:ℝ)) (n-q))

/-- At fixed Taylor order n, the coefficient of every power d grows
at most polynomially in d, uniformly in the spatial cutoff. -/
theorem cutoffPowerCoeff_uniform (u : Bonds) (jet : ℕ → ℕ → ℝ) (N R d n : ℕ)
    (hn : n≤N) (x : H) (m : ℤ) :
    ‖cutoffPowerCoeff u jet R d n x m‖ ≤
      (cap jet N*radius m d)^n*(d:ℝ)^n*‖x‖ := by
  induction d generalizing n m with
  | zero =>
    by_cases h : n=0
    · subst n
      simpa [cutoffPowerCoeff] using (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) x m)
    · simp [cutoffPowerCoeff,h,zero_pow h]
  | succ d ih =>
    let A := cap jet N*radius m (d+1)
    have hA : 0≤A := mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (cap_ge_one jet N))
      ((by norm_num : (0:ℝ)≤1).trans (radius_ge_one m (d+1)))
    have hl (q : ℕ) : cap jet N*radius (m-1) d≤A :=
      mul_le_mul_of_nonneg_left (radius_left m d) ((by norm_num : (0:ℝ)≤1).trans (cap_ge_one jet N))
    have hr (q : ℕ) : cap jet N*radius (m+1) d≤A :=
      mul_le_mul_of_nonneg_left (radius_right m d) ((by norm_num : (0:ℝ)≤1).trans (cap_ge_one jet N))
    simp only [cutoffPowerCoeff,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ range (n+1), A^n*(d:ℝ)^(n-q)*‖x‖ := by
        apply Finset.sum_le_sum
        intro q hq
        have hqn : q≤n := by have := Finset.mem_range.mp hq; omega
        let y := cutoffPowerCoeff u jet R d (n-q) x
        let B := A^(n-q)*(d:ℝ)^(n-q)*‖x‖
        have hy1 : ‖y (m-1)‖≤B := by
          refine (ih (n-q) (by omega) (m-1)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by unfold cap radius; positivity) (hl q) _) (by positivity)) (norm_nonneg _)
        have hy2 : ‖y (m+1)‖≤B := by
          refine (ih (n-q) (by omega) (m+1)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by unfold cap radius; positivity) (hr q) _) (by positivity)) (norm_nonneg _)
        change ‖cutoffStep u jet q R y m‖≤_
        rw [cutoffStep_row]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
        calc
          _ ≤ |cutBond u jet q R m|*B+|cutBond u jet q R (m+1)|*B :=
            add_le_add (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hy2 (abs_nonneg _))
          _ = (|cutBond u jet q R m|+|cutBond u jet q R (m+1)|)*B := by ring
          _ ≤ A^q*B := mul_le_mul_of_nonneg_right
            (cutBond_pair_bound u jet N q R d (hqn.trans hn) m) (by unfold B; positivity)
          _ = A^n*(d:ℝ)^(n-q)*‖x‖ := by
            unfold B
            rw [← mul_assoc (A^q),← mul_assoc (A^q),← pow_add,show q+(n-q)=n by omega]
      _ = A^n*(∑ q ∈ range (n+1), (d:ℝ)^(n-q))*‖x‖ := by
        rw [Finset.sum_mul,Finset.mul_sum]
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (power_sum_bound d n) (by positivity)) (norm_nonneg _)

def majorant (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (a : ℝ) (d : ℕ) : ℝ :=
  (cap jet n*(1+|(m:ℝ)|))^n*‖x‖ * ((d+1:ℕ):ℝ)^(2*n) * a^(d+1)

theorem majorant_summable (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (a : ℝ)
    (ha : 0≤a) (ha1 : a<1) : Summable (majorant jet n x m a) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) (2*n)
    (r:=a) (by simpa [Real.norm_eq_abs,abs_of_nonneg ha] using ha1)
  have ht := (summable_nat_add_iff 1).2 hs
  unfold majorant
  convert ht.mul_left ((cap jet n*(1+|(m:ℝ)|))^n*‖x‖) using 1
  funext d
  ring

def cutoffTerm (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (x : H) (m : ℤ) (z : ℂ) (d : ℕ) : ℂ :=
  (z⁻¹)^(d+1)*cutoffPowerCoeff u jet R d n x m

def fullTerm (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (z : ℂ) (d : ℕ) : ℂ :=
  (z⁻¹)^(d+1)*fullPowerCoeff u jet d n (fun i => x i) m

theorem cutoffTerm_bound (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖≤a) (d : ℕ) :
    ‖cutoffTerm u jet R n x m z d‖≤majorant jet n x m a d := by
  have h := cutoffPowerCoeff_uniform u jet n R d n le_rfl x m
  have hcap : 0≤cap jet n := (zero_le_one.trans (cap_ge_one jet n))
  have hrad : radius m d≤(1+|(m:ℝ)|)*((d:ℝ)+1) := by
    unfold radius
    nlinarith [mul_nonneg (abs_nonneg (m:ℝ)) (Nat.cast_nonneg d : (0:ℝ)≤d)]
  have hp : (cap jet n*radius m d)^n ≤ (cap jet n*(1+|(m:ℝ)|)*((d:ℝ)+1))^n :=
    pow_le_pow_left₀ (mul_nonneg hcap ((by norm_num : (0:ℝ)≤1).trans (radius_ge_one m d)))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrad hcap) n
  have hd : (d:ℝ)^n≤((d:ℝ)+1)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
  unfold cutoffTerm majorant
  rw [norm_mul,norm_pow]
  calc
    _ ≤ a^(d+1)*((cap jet n*radius m d)^n*(d:ℝ)^n*‖x‖) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) h (norm_nonneg _) (by positivity)
    _ ≤ a^(d+1)*((cap jet n*(1+|(m:ℝ)|)*((d:ℝ)+1))^n*((d:ℝ)+1)^n*‖x‖) := by
      gcongr
    _ = _ := by push_cast; rw [mul_pow, pow_mul, pow_two]; ring

theorem cutoffTerm_tendsto (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (z : ℂ) (d : ℕ) :
    Tendsto (fun R : ℕ => cutoffTerm u jet R n x m z d) atTop
      (𝓝 (fullTerm u jet n x m z d)) := by
  exact (cutoffPowerCoeff_tendsto u jet d n x m).const_mul _

/-- Removal of the spatial cutoff in the actual infinite Neumann
coefficient series, uniformly dominated on every exterior disk. -/
theorem infinite_neumann_limit (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖≤a) (ha1 : a<1) :
    Tendsto (fun R : ℕ => ∑' d, cutoffTerm u jet R n x m z d) atTop
      (𝓝 (∑' d, fullTerm u jet n x m z d)) := by
  apply tendsto_tsum_of_dominated_convergence
    (majorant_summable jet n x m a ((norm_nonneg _).trans ha) ha1)
    (cutoffTerm_tendsto u jet n x m z)
  exact Eventually.of_forall (fun R d => cutoffTerm_bound u jet R n x m z a ha d)

theorem cutoff_series_summable (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖≤a) (ha1 : a<1) :
    Summable (cutoffTerm u jet R n x m z) :=
  (majorant_summable jet n x m a ((norm_nonneg _).trans ha) ha1).of_norm_bounded
    (cutoffTerm_bound u jet R n x m z a ha)

theorem full_series_bound (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖≤a) (d : ℕ) :
    ‖fullTerm u jet n x m z d‖≤majorant jet n x m a d :=
  le_of_tendsto (cutoffTerm_tendsto u jet n x m z d).norm
    (Eventually.of_forall (fun R => cutoffTerm_bound u jet R n x m z a ha d))

theorem full_series_summable (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖≤a) (ha1 : a<1) :
    Summable (fullTerm u jet n x m z) :=
  (majorant_summable jet n x m a ((norm_nonneg _).trans ha) ha1).of_norm_bounded
    (full_series_bound u jet n x m z a ha)

end M12InfiniteJetContour
#print axioms M12InfiniteJetContour.cap_ge_one
#print axioms M12InfiniteJetContour.cap_bounds
#print axioms M12InfiniteJetContour.radius_ge_one
#print axioms M12InfiniteJetContour.radius_left
#print axioms M12InfiniteJetContour.radius_right
#print axioms M12InfiniteJetContour.cutoffStep_row
#print axioms M12InfiniteJetContour.cutBond_pair_bound
#print axioms M12InfiniteJetContour.power_sum_bound
#print axioms M12InfiniteJetContour.cutoffPowerCoeff_uniform
#print axioms M12InfiniteJetContour.majorant_summable
#print axioms M12InfiniteJetContour.cutoffTerm_bound
#print axioms M12InfiniteJetContour.cutoffTerm_tendsto
#print axioms M12InfiniteJetContour.infinite_neumann_limit
#print axioms M12InfiniteJetContour.cutoff_series_summable
#print axioms M12InfiniteJetContour.full_series_bound
#print axioms M12InfiniteJetContour.full_series_summable
