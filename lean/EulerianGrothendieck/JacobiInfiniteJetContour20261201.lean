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

theorem cap_ge_one (jet : ℕ → ℕ → ℝ) (N : ℕ) : 1 ≤ cap jet N := by
  unfold cap
  have h : 0 ≤ ∑ q ∈ range (N+1), jetGrowth jet q :=
    Finset.sum_nonneg (fun q _ => jetGrowth_nonneg jet q)
  linarith

theorem cap_bounds (jet : ℕ → ℕ → ℝ) (N q : ℕ) (hq : q ≤ N) :
    2*jetGrowth jet q ≤ cap jet N := by
  have h := Finset.single_le_sum
    (f:=fun j => jetGrowth jet j) (fun j _ => jetGrowth_nonneg jet j)
    (Finset.mem_range.mpr (by omega : q<N+1))
  unfold cap
  linarith

def radius (m : ℤ) (d : ℕ) : ℝ := 1+ |(m:ℝ)|+d

theorem radius_ge_one (m : ℤ) (d : ℕ) : 1 ≤ radius m d := by
  unfold radius
  linarith [abs_nonneg (m:ℝ), (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem radius_left (m : ℤ) (d : ℕ) : radius (m-1) d ≤ radius m (d+1) := by
  unfold radius
  push_cast
  have h := abs_sub (m:ℝ) 1
  rw [abs_one] at h
  linarith

theorem radius_right (m : ℤ) (d : ℕ) : radius (m+1) d ≤ radius m (d+1) := by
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
    (hq : q ≤ N) (m : ℤ) :
    |cutBond u jet q R m|+ |cutBond u jet q R (m+1)|  ≤ 
      (cap jet N*radius m (d+1))^q := by
  by_cases hz : q=0
  · subst q
    change |u.1 m| + |u.1 (m+1)| ≤ 1
    rw [abs_of_nonneg (u.2 m).1,abs_of_nonneg (u.2 (m+1)).1]
    linarith [(u.2 m).2,(u.2 (m+1)).2]
  have h1 : 1+ |(m:ℝ)| ≤ radius m (d+1) := by unfold radius; linarith [(Nat.cast_nonneg (d+1) : (0:ℝ) ≤ (d+1:ℕ))]
  have h2 : 1+ |((m+1:ℤ):ℝ)| ≤ radius m (d+1) := by
    unfold radius
    push_cast
    have h := abs_add_le (m:ℝ) 1
    rw [abs_one] at h
    linarith
  have hc : 0 ≤ cap jet N := (zero_le_one.trans (cap_ge_one jet N))
  have hC : cap jet N ≤ (cap jet N)^q := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (cap_ge_one jet N) (Nat.one_le_iff_ne_zero.mpr hz)
  simp only [cutBond,if_neg hz]
  calc
    _  ≤  jetGrowth jet q*(1+ |(m:ℝ)|)^q+
        jetGrowth jet q*(1+ |((m+1:ℤ):ℝ)|)^q :=
      add_le_add (cutoffJet_polynomial_growth jet q R m)
        (cutoffJet_polynomial_growth jet q R (m+1))
    _  ≤  jetGrowth jet q*(radius m (d+1))^q+
        jetGrowth jet q*(radius m (d+1))^q := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 q) (jetGrowth_nonneg jet q))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 q) (jetGrowth_nonneg jet q))
    _ = (2*jetGrowth jet q)*(radius m (d+1))^q := by ring
    _  ≤  (cap jet N)^q*(radius m (d+1))^q :=
      mul_le_mul_of_nonneg_right ((cap_bounds jet N q hq).trans hC) (pow_nonneg (zero_le_one.trans (radius_ge_one m (d+1))) _)
    _ = _ := (mul_pow _ _ _).symm

theorem power_sum_bound (d n : ℕ) :
    (∑ q ∈ range (n+1), (d:ℝ)^(n-q)) ≤ ((d:ℝ)+1)^n := by
  rw [add_comm (d:ℝ) 1,add_pow]
  apply Finset.sum_le_sum
  intro q hq
  have hq' : q ≤ n := by have := Finset.mem_range.mp hq; omega
  have hchoose : (1:ℝ) ≤ (n.choose q:ℝ) := by
    exact_mod_cast Nat.choose_pos hq'
  simp only [one_pow,one_mul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hchoose (pow_nonneg (by positivity : 0 ≤ (d:ℝ)) (n-q))

/-- At fixed Taylor order n, the coefficient of every power d grows
at most polynomially in d, uniformly in the spatial cutoff. -/
theorem cutoffPowerCoeff_uniform (u : Bonds) (jet : ℕ → ℕ → ℝ) (N R d n : ℕ)
    (hn : n ≤ N) (x : H) (m : ℤ) :
    ‖cutoffPowerCoeff u jet R d n x m‖  ≤ 
      (cap jet N*radius m d)^n*(d:ℝ)^n*‖x‖ := by
  induction d generalizing n m with
  | zero =>
    by_cases h : n=0
    · subst n
      simpa [cutoffPowerCoeff] using (lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) x m)
    · simp [cutoffPowerCoeff,h,zero_pow h]
  | succ d ih =>
    let A := cap jet N*radius m (d+1)
    have hA : 0 ≤ A := mul_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (cap_ge_one jet N))
      ((by norm_num : (0:ℝ) ≤ 1).trans (radius_ge_one m (d+1)))
    have hl (q : ℕ) : cap jet N*radius (m-1) d ≤ A :=
      mul_le_mul_of_nonneg_left (radius_left m d) ((by norm_num : (0:ℝ) ≤ 1).trans (cap_ge_one jet N))
    have hr (q : ℕ) : cap jet N*radius (m+1) d ≤ A :=
      mul_le_mul_of_nonneg_left (radius_right m d) ((by norm_num : (0:ℝ) ≤ 1).trans (cap_ge_one jet N))
    simp only [cutoffPowerCoeff,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _  ≤  ∑ q ∈ range (n+1), A^n*(d:ℝ)^(n-q)*‖x‖ := by
        apply Finset.sum_le_sum
        intro q hq
        have hqn : q ≤ n := by have := Finset.mem_range.mp hq; omega
        let y := cutoffPowerCoeff u jet R d (n-q) x
        let B := A^(n-q)*(d:ℝ)^(n-q)*‖x‖
        have hy1 : ‖y (m-1)‖ ≤ B := by
          refine (ih (n-q) (by omega) (m-1)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (cap_ge_one jet N)) (zero_le_one.trans (radius_ge_one (m-1) d))) (hl q) _) (by positivity)) (norm_nonneg _)
        have hy2 : ‖y (m+1)‖ ≤ B := by
          refine (ih (n-q) (by omega) (m+1)).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (cap_ge_one jet N)) (zero_le_one.trans (radius_ge_one (m+1) d))) (hr q) _) (by positivity)) (norm_nonneg _)
        change ‖cutoffStep u jet q R y m‖ ≤ _
        rw [cutoffStep_row]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
        calc
          _  ≤  |cutBond u jet q R m| * B+ |cutBond u jet q R (m+1)| * B :=
            add_le_add (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hy2 (abs_nonneg _))
          _ = (|cutBond u jet q R m|+ |cutBond u jet q R (m+1)|)*B := by ring
          _  ≤  A^q*B := mul_le_mul_of_nonneg_right
            (cutBond_pair_bound u jet N q R d (hqn.trans hn) m) (by unfold B; positivity)
          _ = A^n*(d:ℝ)^(n-q)*‖x‖ := by
            unfold B
            rw [← mul_assoc (A^q),← mul_assoc (A^q),← pow_add,show q+(n-q)=n by omega]
      _ = A^n*(∑ q ∈ range (n+1), (d:ℝ)^(n-q))*‖x‖ := by
        rw [Finset.mul_sum,Finset.sum_mul]
      _  ≤  _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (power_sum_bound d n) (by positivity)) (norm_nonneg _)

def majorant (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (a : ℝ) (d : ℕ) : ℝ :=
  (cap jet n*(1+ |(m:ℝ)|))^n*‖x‖ * ((d+1:ℕ):ℝ)^(2*n) * a^(d+1)

theorem majorant_summable (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (a : ℝ)
    (ha : 0 ≤ a) (ha1 : a<1) : Summable (majorant jet n x m a) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) (2*n)
    (r:=a) (by simpa [Real.norm_eq_abs,abs_of_nonneg ha] using ha1)
  have ht := (summable_nat_add_iff 1).2 hs
  unfold majorant
  convert ht.mul_left ((cap jet n*(1+ |(m:ℝ)|))^n*‖x‖) using 1
  funext d
  ring

def cutoffTerm (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (x : H) (m : ℤ) (z : ℂ) (d : ℕ) : ℂ :=
  (z⁻¹)^(d+1)*cutoffPowerCoeff u jet R d n x m

def fullTerm (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (z : ℂ) (d : ℕ) : ℂ :=
  (z⁻¹)^(d+1)*fullPowerCoeff u jet d n (fun i => x i) m

theorem cutoffTerm_bound (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖ ≤ a) (d : ℕ) :
    ‖cutoffTerm u jet R n x m z d‖ ≤ majorant jet n x m a d := by
  have h := cutoffPowerCoeff_uniform u jet n R d n le_rfl x m
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hcap : 0 ≤ cap jet n := (zero_le_one.trans (cap_ge_one jet n))
  have hrad : radius m d ≤ (1+ |(m:ℝ)|)*((d:ℝ)+1) := by
    unfold radius
    nlinarith [mul_nonneg (abs_nonneg (m:ℝ)) (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hp : (cap jet n*radius m d)^n  ≤  (cap jet n*(1+ |(m:ℝ)|)*((d:ℝ)+1))^n :=
    pow_le_pow_left₀ (mul_nonneg hcap ((by norm_num : (0:ℝ) ≤ 1).trans (radius_ge_one m d)))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrad hcap) n
  have hd : (d:ℝ)^n ≤ ((d:ℝ)+1)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
  unfold cutoffTerm majorant
  rw [norm_mul,norm_pow]
  calc
    _  ≤  a^(d+1)*((cap jet n*radius m d)^n*(d:ℝ)^n*‖x‖) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) h (norm_nonneg _) (by positivity)
    _  ≤  a^(d+1)*((cap jet n*(1+ |(m:ℝ)|)*((d:ℝ)+1))^n*((d:ℝ)+1)^n*‖x‖) := by
      gcongr
    _ = _ := by
      push_cast
      rw [show 2*n=n+n by omega, pow_add, mul_pow]
      ring

theorem cutoffTerm_tendsto (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ) (z : ℂ) (d : ℕ) :
    Tendsto (fun R : ℕ => cutoffTerm u jet R n x m z d) atTop
      (𝓝 (fullTerm u jet n x m z d)) := by
  exact (cutoffPowerCoeff_tendsto u jet d n x m).const_mul _

/-- Removal of the spatial cutoff in the actual infinite Neumann
coefficient series, uniformly dominated on every exterior disk. -/
theorem infinite_neumann_limit (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖ ≤ a) (ha1 : a<1) :
    Tendsto (fun R : ℕ => ∑' d, cutoffTerm u jet R n x m z d) atTop
      (𝓝 (∑' d, fullTerm u jet n x m z d)) := by
  apply tendsto_tsum_of_dominated_convergence
    (majorant_summable jet n x m a ((norm_nonneg _).trans ha) ha1)
    (cutoffTerm_tendsto u jet n x m z)
  exact Eventually.of_forall (fun R d => cutoffTerm_bound u jet R n x m z a ha d)

theorem cutoff_series_summable (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖ ≤ a) (ha1 : a<1) :
    Summable (cutoffTerm u jet R n x m z) :=
  (majorant_summable jet n x m a ((norm_nonneg _).trans ha) ha1).of_norm_bounded
    (cutoffTerm_bound u jet R n x m z a ha)

theorem full_series_bound (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖ ≤ a) (d : ℕ) :
    ‖fullTerm u jet n x m z d‖ ≤ majorant jet n x m a d :=
  le_of_tendsto (cutoffTerm_tendsto u jet n x m z d).norm
    (Eventually.of_forall (fun R => cutoffTerm_bound u jet R n x m z a ha d))

theorem full_series_summable (u : Bonds) (jet : ℕ → ℕ → ℝ) (n : ℕ) (x : H) (m : ℤ)
    (z : ℂ) (a : ℝ) (ha : ‖z⁻¹‖ ≤ a) (ha1 : a<1) :
    Summable (fullTerm u jet n x m z) :=
  (majorant_summable jet n x m a ((norm_nonneg _).trans ha) ha1).of_norm_bounded
    (full_series_bound u jet n x m z a ha)


/-- At fixed cutoff the actual bounded operator coefficients have
a norm majorant. Only the rowwise majorant is uniform in the cutoff. -/
def opCap (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ) : ℝ :=
  1+∑ q ∈ range (N+1), ‖cutoffStep u jet q R‖

theorem opCap_ge_one (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ) :
    1  ≤  opCap u jet R N := by
  unfold opCap
  have h := Finset.sum_nonneg (s:=range (N+1))
    (f:=fun q => ‖cutoffStep u jet q R‖) (fun q _ => norm_nonneg _)
  linarith

theorem cutoffStep_norm_pow (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N q : ℕ) (hq : q ≤ N) :
    ‖cutoffStep u jet q R‖ ≤ (opCap u jet R N)^q := by
  by_cases h : q=0
  · subst q
    simpa [cutoffStep] using J_norm_le u
  · have ht := Finset.single_le_sum (f:=fun q => ‖cutoffStep u jet q R‖)
      (fun q _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : q<N+1))
    have he : ‖cutoffStep u jet q R‖ ≤ opCap u jet R N := by unfold opCap; linarith
    exact he.trans (by simpa only [pow_one] using
      pow_le_pow_right₀ (opCap_ge_one u jet R N) (Nat.one_le_iff_ne_zero.mpr h))

theorem operator_coeff_bound (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N d n : ℕ) (hn : n ≤ N) :
    ‖cutoffPowerCoeff u jet R d n‖ ≤ (opCap u jet R N)^n*(d:ℝ)^n := by
  induction d generalizing n with
  | zero =>
    by_cases h : n=0
    · subst n
      simp only [cutoffPowerCoeff,if_pos rfl,pow_zero,mul_one]
      change ‖(ContinuousLinearMap.id ℂ H : Op)‖ ≤ 1
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (by intro x; simp)
    · simp [cutoffPowerCoeff,h,zero_pow h]
  | succ d ih =>
    let C := opCap u jet R N
    have hc : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1).trans (opCap_ge_one u jet R N)
    simp only [cutoffPowerCoeff]
    refine (norm_sum_le _ _).trans ?_
    calc
      _  ≤  ∑ q ∈ range (n+1), C^n*(d:ℝ)^(n-q) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' : q ≤ n := by have := Finset.mem_range.mp hq; omega
        refine (norm_mul_le _ _).trans ?_
        calc
          _  ≤  C^q*(C^(n-q)*(d:ℝ)^(n-q)) :=
            mul_le_mul (cutoffStep_norm_pow u jet R N q (hq'.trans hn))
              (ih (n-q) (by omega)) (norm_nonneg _) (pow_nonneg hc q)
          _ = _ := by rw [← mul_assoc,← pow_add,show q+(n-q)=n by omega]
      _ = C^n*(∑ q ∈ range (n+1), (d:ℝ)^(n-q)) := by rw [Finset.mul_sum]
      _  ≤  _ := by push_cast; exact mul_le_mul_of_nonneg_left (power_sum_bound d n) (pow_nonneg hc n)

def opTerm (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ) (d : ℕ) : Op :=
  ((z⁻¹)^(d+1)) • cutoffPowerCoeff u jet R d n

theorem opTerm_summable (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) : Summable (opTerm u jet R n z) := by
  let a := ‖z⁻¹‖
  have ha : a<1 := by
    unfold a
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) n
    (r:=a) (by simpa [a,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z⁻¹)] using ha)).mul_left
      ((opCap u jet R n)^n*a)
  apply hs.of_norm_bounded
  intro d
  unfold opTerm
  rw [norm_smul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (operator_coeff_bound u jet R n d n le_rfl) (by positivity)).trans ?_
  change a^(d+1)*((opCap u jet R n)^n*(d:ℝ)^n)  ≤  _
  rw [pow_succ]
  ring_nf
  exact le_rfl

def operatorSeries (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ) : Op :=
  ∑' d, opTerm u jet R n z d

theorem operatorSeries_entry (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) (k l : ℤ) :
    entry (operatorSeries u jet R n z) k l =
      ∑' d, cutoffTerm u jet R n (lp.single 2 l (1:ℂ)) k z d := by
  unfold operatorSeries
  rw [← entryMap_apply, (entryMap k l).map_tsum (opTerm_summable u jet R n z hz)]
  apply tsum_congr
  intro d
  rw [opTerm,map_smul,entryMap_apply]
  rfl

theorem opTerm_zero (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ) :
    opTerm u jet R n z 0 = if n=0 then z⁻¹ • (1:Op) else 0 := by
  by_cases h : n=0
  · simp [opTerm,cutoffPowerCoeff,h]
  · simp only [opTerm,cutoffPowerCoeff,h,if_false,pow_one]
    change ((z⁻¹ : ℂ)^(0+1:ℕ)) • (0 : Op) = 0
    ext x k
    change ((z⁻¹ : ℂ)^(0+1:ℕ)) * (0:ℂ) = 0
    exact mul_zero _

theorem opTerm_succ (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n d : ℕ) (z : ℂ) :
    opTerm u jet R n z (d+1) =
      z⁻¹ • ∑ q ∈ range (n+1), cutoffStep u jet q R*opTerm u jet R (n-q) z d := by
  unfold opTerm
  simp only [cutoffPowerCoeff,Finset.smul_sum,mul_smul_comm,smul_smul]
  apply Finset.sum_congr rfl
  intro q _
  rw [pow_succ']
  
/-- The infinite operator sum satisfies the same triangular inverse
coefficient relation as the Taylor coefficients certified in #832. -/
theorem operatorSeries_equation (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) :
    operatorSeries u jet R n z =
      (if n=0 then z⁻¹ • (1:Op) else 0)+
        z⁻¹ • ∑ q ∈ range (n+1), cutoffStep u jet q R*operatorSeries u jet R (n-q) z := by
  unfold operatorSeries
  have hs := opTerm_summable u jet R n z hz
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,opTerm_zero] at he
  rw [← he]
  congr 1
  simp_rw [opTerm_succ]
  have hsum (q : ℕ) : Summable (fun d : ℕ =>
      cutoffStep u jet q R * opTerm u jet R (n-q) z d) :=
    (opTerm_summable u jet R (n-q) z hz).mul_left _
  have hfinite (F : Finset ℕ) :
      HasSum (fun d : ℕ => ∑ q ∈ F,
        cutoffStep u jet q R * opTerm u jet R (n-q) z d)
      (∑ q ∈ F, cutoffStep u jet q R * ∑' d, opTerm u jet R (n-q) z d) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert q F hq ih =>
      simp only [Finset.sum_insert hq]
      have hqsum := (hsum q).hasSum
      rw [(opTerm_summable u jet R (n-q) z hz).tsum_mul_left] at hqsum
      exact hqsum.add ih
  rw [tsum_const_smul'' z⁻¹]
  congr 1
  exact (hfinite (range (n+1))).tsum_eq

theorem operatorSeries_zero (u : Bonds) (jet : ℕ → ℕ → ℝ) (R : ℕ) (z : ℂ)
    (hz : 1<‖z‖) :
    operatorSeries u jet R 0 z=resolvent (J u) z := by
  let S := operatorSeries u jet R 0 z
  have he := operatorSeries_equation u jet R 0 z hz
  change S = _ at he
  simp [cutoffStep] at he
  change S=z⁻¹ • (1:Op)+z⁻¹ • (J u*S) at he
  have hz0 : z≠0 := by intro h; subst z; norm_num at hz
  have h := congrArg (fun T : Op => z • T) he
  rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hz0,one_smul,one_smul] at h
  have hh : (z • (1:Op)-J u)*S=1 := by
    rw [sub_mul,smul_mul_assoc,one_mul,h]
    abel
  have hinv := (resolvent_inverse_equations _ _ (exterior_resolvent u z hz)).2
  calc
    S = (resolvent (J u) z*(z • (1:Op)-J u))*S := by rw [hinv,one_mul]
    _ = _ := by rw [mul_assoc,hh,mul_one]

theorem operatorSeries_recursion (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) :
    operatorSeries u jet R (n+1) z =
      resolvent (J u) z*∑ k : Fin (n+1), jetOperator jet (k.val+1) R*
        operatorSeries u jet R (n-k.val) z := by
  let S := operatorSeries u jet R (n+1) z
  let V := ∑ k ∈ range (n+1), jetOperator jet (k+1) R*
        operatorSeries u jet R (n-k) z
  have he := operatorSeries_equation u jet R (n+1) z hz
  rw [if_neg (Nat.succ_ne_zero n),zero_add,Finset.sum_range_succ'] at he
  simp only [Nat.sub_zero] at he
  have hsum : (∑ k ∈ range (n+1), cutoffStep u jet (k+1) R *
      operatorSeries u jet R (n+1-(k+1)) z)=V := by
    unfold V
    apply Finset.sum_congr rfl
    intro k _
    rw [show n+1-(k+1)=n-k by omega]
    simp [cutoffStep]
  rw [hsum] at he
  simp only [cutoffStep, if_pos rfl] at he
  rw [add_comm V] at he
  change S=z⁻¹ • (J u*S+V) at he
  have hz0 : z≠0 := by intro h; subst z; norm_num at hz
  have h := congrArg (fun T : Op => z • T) he
  rw [smul_smul,mul_inv_cancel₀ hz0,one_smul] at h
  have hh : (z • (1:Op)-J u)*S=V := by
    rw [sub_mul,smul_mul_assoc,one_mul,h]
    abel
  have hinv := (resolvent_inverse_equations _ _ (exterior_resolvent u z hz)).2
  have hS : S=resolvent (J u) z*V := by
    rw [← hh,← mul_assoc,hinv,one_mul]
  change S=resolvent (J u) z*∑ k : Fin (n+1), jetOperator jet (k.val+1) R*
        operatorSeries u jet R (n-k.val) z
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => jetOperator jet (k+1) R*operatorSeries u jet R (n-k) z)]
  exact hS

theorem operatorSeries_eq_resolventCoeff (u : Bonds) (jet : ℕ → ℕ → ℝ) (R n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) :
    operatorSeries u jet R n z =
      resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [operatorSeries_zero u jet R z hz,resolventCoeff_zero]
    | succ n =>
      rw [operatorSeries_recursion u jet R n z hz,resolventCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (n-k.val) (by omega)]

theorem actual_taylor_entry_eq_series (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) (hn : n ≤ N) (k l : ℤ) :
    entry (taylor (inverseFamily u jet R N z) n) k l =
      ∑' d, cutoffTerm u jet R n (lp.single 2 l (1:ℂ)) k z d := by
  rw [inverse_taylor_eq_resolventCoeff u jet R N n z hz hn,
    ← operatorSeries_eq_resolventCoeff u jet R n z hz,
    operatorSeries_entry u jet R n z hz]

theorem actual_taylor_spatial_limit (u : Bonds) (jet : ℕ → ℕ → ℝ) (N n : ℕ) (z : ℂ)
    (hz : 1<‖z‖) (hn : n ≤ N) (k l : ℤ) :
    Tendsto (fun R : ℕ => entry (taylor (inverseFamily u jet R N z) n) k l) atTop
      (𝓝 (∑' d, fullTerm u jet n (lp.single 2 l (1:ℂ)) k z d)) := by
  simp_rw [actual_taylor_entry_eq_series u jet _ N n z hz hn k l]
  apply infinite_neumann_limit u jet n _ k z ‖z⁻¹‖ le_rfl
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

/-- The genuine parameter-dependent analytic Taylor coefficients
converge through the contour integral, on any exterior parametrization
with a uniform bound on the inverse modulus. -/
theorem contour_spatial_limit (u : Bonds) (jet : ℕ → ℕ → ℝ) (N n : ℕ)
    (hn : n ≤ N) (k l : ℤ) (z w : ℝ → ℂ)
    (hz : ∀ t, 1<‖z t‖) (hzi : Continuous (fun t => (z t)⁻¹))
    (hw : Continuous w) (a W : ℝ) (ha : ∀ t, ‖(z t)⁻¹‖ ≤ a) (ha1 : a<1)
    (hW : ∀ t ∈ Set.Ioc (0:ℝ) 1, ‖w t‖ ≤ W) :
    Tendsto (fun R : ℕ => ∫ t in (0:ℝ)..1,
      w t*entry (taylor (inverseFamily u jet R N (z t)) n) k l) atTop
      (𝓝 (∫ t in (0:ℝ)..1, w t*∑' d, fullTerm u jet n
        (lp.single 2 l (1:ℂ)) k (z t) d)) := by
  let x : H := lp.single 2 l 1
  let b := majorant jet n x k a
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hb : Summable b := majorant_summable jet n x k a ha0 ha1
  have hC (R : ℕ) : Continuous (fun t : ℝ => ∑' d, cutoffTerm u jet R n x k (z t) d) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_tsum_of_dominated_convergence hb
    · intro d
      exact (((hzi.pow (d+1)).mul continuous_const).continuousAt)
    · exact Eventually.of_forall (fun s d => cutoffTerm_bound u jet R n x k (z s) a (ha s) d)
  have hNorm (R : ℕ) (t : ℝ) : ‖∑' d, cutoffTerm u jet R n x k (z t) d‖ ≤ ∑' d,b d := by
    have hs : Summable (fun d => ‖cutoffTerm u jet R n x k (z t) d‖) :=
      Summable.of_nonneg_of_le (fun d => norm_nonneg _) 
        (cutoffTerm_bound u jet R n x k (z t) a (ha t)) hb
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
      (cutoffTerm_bound u jet R n x k (z t) a (ha t)) hb)
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 1 (by simp))
  simp_rw [actual_taylor_entry_eq_series u jet _ N n _ (hz _) hn k l]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ : ℝ => W*(∑' d,b d))
  · intro R
    exact (hw.mul (hC R)).aestronglyMeasurable
  · exact integrable_const _
  · intro R
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [norm_mul]
    exact mul_le_mul (hW t ht) (hNorm R t) (norm_nonneg _) hW0
  · exact Eventually.of_forall (fun t =>
      (infinite_neumann_limit u jet n x k (z t) a (ha t) ha1).const_mul (w t))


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

#print axioms M12InfiniteJetContour.opCap_ge_one
#print axioms M12InfiniteJetContour.cutoffStep_norm_pow
#print axioms M12InfiniteJetContour.operator_coeff_bound
#print axioms M12InfiniteJetContour.opTerm_summable
#print axioms M12InfiniteJetContour.operatorSeries_entry
#print axioms M12InfiniteJetContour.opTerm_zero
#print axioms M12InfiniteJetContour.opTerm_succ
#print axioms M12InfiniteJetContour.operatorSeries_equation
#print axioms M12InfiniteJetContour.operatorSeries_zero
#print axioms M12InfiniteJetContour.operatorSeries_recursion
#print axioms M12InfiniteJetContour.operatorSeries_eq_resolventCoeff
#print axioms M12InfiniteJetContour.actual_taylor_entry_eq_series
#print axioms M12InfiniteJetContour.actual_taylor_spatial_limit
#print axioms M12InfiniteJetContour.contour_spatial_limit
