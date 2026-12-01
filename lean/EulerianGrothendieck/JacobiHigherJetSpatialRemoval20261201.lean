import EulerianGrothendieck.JacobiAnalyticResolvent20261130

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Finset Filter Set
open scoped Topology
namespace M12HigherJetSpatialRemoval
open M12BilateralJacobi M12LocalJetCutoff M12RecurrenceAllOrder M12JacobiPropagation

/-- The literal order-zero frozen bond and all higher polynomial jets.
The higher rows act on arbitrary sequences, without assuming boundedness
as operators on the full Hilbert space. -/
def fullBond (u : Bonds) (jet : ℕ → ℕ → ℝ) (q : ℕ) (m : ℤ) : ℝ :=
  if q=0 then u.1 m else localBond jet q m

def rowAction (u : Bonds) (jet : ℕ → ℕ → ℝ) (q : ℕ) (x : ℤ → ℂ) (m : ℤ) : ℂ :=
  (fullBond u jet q m:ℂ)*x (m-1) + (fullBond u jet q (m+1):ℂ)*x (m+1)

def cutoffStep (u : Bonds) (jet : ℕ → ℕ → ℝ) (q R : ℕ) : Op :=
  if q=0 then J u else jetOperator jet q R

theorem cutoffStep_interior (u : Bonds) (jet : ℕ → ℕ → ℝ) (q R : ℕ)
    (x : H) (m : ℤ) (hl : -(R:ℤ) ≤ m) (hr : m+1 ≤ (R:ℤ)) :
    cutoffStep u jet q R x m = rowAction u jet q (fun i => x i) m := by
  by_cases h : q=0
  · simp only [cutoffStep,fullBond,rowAction,if_pos h]
    exact J_apply u x m
  · have hm : m ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) :=
      Finset.mem_Icc.mpr ⟨hl,by omega⟩
    have hm1 : m+1 ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega,hr⟩
    simp only [cutoffStep,fullBond,rowAction,if_neg h]
    exact jetOperator_interior jet q R x m hm hm1

def wordAction (u : Bonds) (jet : ℕ → ℕ → ℝ) :
    List ℕ → (ℤ → ℂ) → ℤ → ℂ
  | [], x => x
  | q::qs, x => rowAction u jet q (wordAction u jet qs x)

def cutoffWord (u : Bonds) (jet : ℕ → ℕ → ℝ) (R : ℕ) : List ℕ → Op
  | [] => 1
  | q::qs => cutoffStep u jet q R * cutoffWord u jet R qs

/-- Removal of every spatial cutoff for a finite noncommuting word of
arbitrary jet orders. The required radius depends only on word length
and row, not on the numerical size of any higher bond. -/
theorem cutoffWord_interior (u : Bonds) (jet : ℕ → ℕ → ℝ) (R : ℕ)
    (qs : List ℕ) (x : H) (m : ℤ)
    (hl : -(R:ℤ) ≤ m-(qs.length:ℤ)) (hr : m+(qs.length:ℤ) ≤ (R:ℤ)) :
    cutoffWord u jet R qs x m = wordAction u jet qs (fun i => x i) m := by
  induction qs generalizing m with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.length_cons,Nat.cast_succ] at hl hr
    change cutoffStep u jet q R (cutoffWord u jet R qs x) m =
      rowAction u jet q (wordAction u jet qs (fun i => x i)) m
    rw [cutoffStep_interior u jet q R _ m (by omega) (by omega)]
    unfold rowAction
    dsimp only
    rw [ih (m-1) (by omega) (by omega),ih (m+1) (by omega) (by omega)]

theorem cutoffWord_eventually_eq (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (qs : List ℕ) (x : H) (m : ℤ) :
    ∀ᶠ R : ℕ in atTop,
      cutoffWord u jet R qs x m = wordAction u jet qs (fun i => x i) m := by
  filter_upwards [eventually_ge_atTop (m.natAbs+qs.length)] with R hR
  apply cutoffWord_interior
  · have h : -m ≤ ((-m).natAbs:ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    omega
  · have h : m ≤ (m.natAbs:ℤ) := Int.le_natAbs
    omega

theorem cutoffWord_tendsto (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (qs : List ℕ) (x : H) (m : ℤ) :
    Tendsto (fun R : ℕ => cutoffWord u jet R qs x m) atTop
      (𝓝 (wordAction u jet qs (fun i => x i) m)) :=
  by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffWord_eventually_eq u jet qs x m] with R h
    exact h.symm

/-- Cauchy-product coefficients of the literal polynomial jet powers.
This recursive definition uses multiplication in the prescribed order. -/
def cutoffPowerCoeff (u : Bonds) (jet : ℕ → ℕ → ℝ) (R : ℕ) :
    ℕ → ℕ → Op
  | 0,n => if n=0 then 1 else 0
  | d+1,n => ∑ q ∈ range (n+1),
      cutoffStep u jet q R * cutoffPowerCoeff u jet R d (n-q)

def fullPowerCoeff (u : Bonds) (jet : ℕ → ℕ → ℝ) :
    ℕ → ℕ → (ℤ → ℂ) → ℤ → ℂ
  | 0,n,x,m => if n=0 then x m else 0
  | d+1,n,x,m => ∑ q ∈ range (n+1),
      rowAction u jet q (fullPowerCoeff u jet d (n-q) x) m

/-- Exact rowwise stabilization of every finite Taylor coefficient,
at arbitrary power degree and Taylor order. -/
theorem cutoffPowerCoeff_interior (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (R d n : ℕ) (x : H) (m : ℤ)
    (hl : -(R:ℤ) ≤ m-(d:ℤ)) (hr : m+(d:ℤ) ≤ (R:ℤ)) :
    cutoffPowerCoeff u jet R d n x m = fullPowerCoeff u jet d n (fun i => x i) m := by
  induction d generalizing n m with
  | zero =>
    by_cases hn : n=0 <;> simp [cutoffPowerCoeff,fullPowerCoeff,hn]
  | succ d ih =>
    simp only [cutoffPowerCoeff,fullPowerCoeff,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro q hq
    change cutoffStep u jet q R (cutoffPowerCoeff u jet R d (n-q) x) m =
      rowAction u jet q (fullPowerCoeff u jet d (n-q) (fun i => x i)) m
    rw [cutoffStep_interior u jet q R _ m (by omega) (by omega)]
    unfold rowAction
    dsimp only
    rw [ih (n-q) (m-1) (by omega) (by omega),ih (n-q) (m+1) (by omega) (by omega)]

theorem cutoffPowerCoeff_eventually_eq (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (d n : ℕ) (x : H) (m : ℤ) :
    ∀ᶠ R : ℕ in atTop, cutoffPowerCoeff u jet R d n x m =
      fullPowerCoeff u jet d n (fun i => x i) m := by
  filter_upwards [eventually_ge_atTop (m.natAbs+d)] with R hR
  apply cutoffPowerCoeff_interior
  · have h : -m ≤ ((-m).natAbs:ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    omega
  · have h : m ≤ (m.natAbs:ℤ) := Int.le_natAbs
    omega

theorem cutoffPowerCoeff_tendsto (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (d n : ℕ) (x : H) (m : ℤ) :
    Tendsto (fun R : ℕ => cutoffPowerCoeff u jet R d n x m) atTop
      (𝓝 (fullPowerCoeff u jet d n (fun i => x i) m)) :=
  by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoffPowerCoeff_eventually_eq u jet d n x m] with R h
    exact h.symm

/-- Polynomial growth of every literal higher bond; the coefficient
sum is explicit, with no bounded-operator assumption on the jet. -/
def jetGrowth (jet : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ k ∈ range (q+1), |jet k (q-k)|/(Nat.factorial (q-k):ℝ)

theorem jetGrowth_nonneg (jet : ℕ → ℕ → ℝ) (q : ℕ) :
    0 ≤ jetGrowth jet q := by
  unfold jetGrowth
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem localBond_polynomial_growth (jet : ℕ → ℕ → ℝ) (q : ℕ) (m : ℤ) :
    |localBond jet q m| ≤ jetGrowth jet q * (1+|(m:ℝ)|)^q := by
  unfold localBond jetGrowth
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.factorial (q-k):ℝ))]
  have hp : |(m:ℝ)|^(q-k) ≤ (1+|(m:ℝ)|)^q := by
    calc
      _ ≤ (1+|(m:ℝ)|)^(q-k) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg (m:ℝ)]) (Nat.sub_le _ _)
  calc
    _ = (|jet k (q-k)|/(Nat.factorial (q-k):ℝ))*|(m:ℝ)|^(q-k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem cutoffJet_polynomial_growth (jet : ℕ → ℕ → ℝ) (q R : ℕ) (m : ℤ) :
    |cutoffJet jet q R m| ≤ jetGrowth jet q * (1+|(m:ℝ)|)^q := by
  unfold cutoffJet
  split
  · exact localBond_polynomial_growth jet q m
  · rw [abs_zero]
    exact mul_nonneg (jetGrowth_nonneg jet q) (by positivity)

/-- Finite exterior Neumann coefficient sums have an exact cutoff-free
limit, uniformly in the spectral parameter at every fixed power degree. -/
theorem finite_neumann_coeff_eventually_eq (u : Bonds) (jet : ℕ → ℕ → ℝ)
    (D n : ℕ) (x : H) (m : ℤ) :
    ∀ᶠ R : ℕ in atTop, ∀ z : ℂ,
      (∑ d ∈ range D, (z⁻¹)^(d+1)*cutoffPowerCoeff u jet R d n x m) =
      ∑ d ∈ range D, (z⁻¹)^(d+1)*fullPowerCoeff u jet d n (fun i => x i) m := by
  filter_upwards [eventually_ge_atTop (m.natAbs+D)] with R hR
  intro z
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_range.mp hd
  rw [cutoffPowerCoeff_interior u jet R d n x m
    (by
      have h : -m ≤ ((-m).natAbs:ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at h
      omega)
    (by have h : m ≤ (m.natAbs:ℤ) := Int.le_natAbs; omega)]

end M12HigherJetSpatialRemoval
#print axioms M12HigherJetSpatialRemoval.cutoffStep_interior
#print axioms M12HigherJetSpatialRemoval.cutoffWord_interior
#print axioms M12HigherJetSpatialRemoval.cutoffWord_eventually_eq
#print axioms M12HigherJetSpatialRemoval.cutoffWord_tendsto
#print axioms M12HigherJetSpatialRemoval.cutoffPowerCoeff_interior
#print axioms M12HigherJetSpatialRemoval.cutoffPowerCoeff_eventually_eq
#print axioms M12HigherJetSpatialRemoval.cutoffPowerCoeff_tendsto
#print axioms M12HigherJetSpatialRemoval.jetGrowth_nonneg
#print axioms M12HigherJetSpatialRemoval.localBond_polynomial_growth
#print axioms M12HigherJetSpatialRemoval.cutoffJet_polynomial_growth
#print axioms M12HigherJetSpatialRemoval.finite_neumann_coeff_eventually_eq
