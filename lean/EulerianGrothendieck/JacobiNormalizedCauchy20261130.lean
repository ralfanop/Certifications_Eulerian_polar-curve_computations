import EulerianGrothendieck.JacobiAnalyticResolvent20261130

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Filter Finset
open scoped Topology
namespace M12NormalizedCauchy
open M12BilateralJacobi M12AnalyticResolvent M12LocalJetCutoff M12RecurrenceAllOrder

/-- The actual analytic coefficient, not a formal coefficient array. -/
def taylor (f : ℂ → Op) (n : ℕ) : Op :=
  ((n.factorial:ℂ)⁻¹) • iteratedDeriv n f (0:ℂ)

theorem factorial_scalar_identity (n i : ℕ) (hi : i ≤ n) :
    ((n.factorial:ℂ)⁻¹)*(n.choose i:ℂ) =
      ((i.factorial:ℂ)⁻¹)*(((n-i).factorial:ℂ)⁻¹) := by
  have h : (n.choose i:ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ) = (n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi' : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  field_simp
  linear_combination h

theorem taylor_zero (f : ℂ → Op) : taylor f 0 = f 0 := by
  simp [taylor]

theorem taylor_const (A : Op) (n : ℕ) :
    taylor (fun _ : ℂ => A) n = if n=0 then A else 0 := by
  cases n with
  | zero => simp [taylor,iteratedDeriv_const]
  | succ n =>
    simp only [taylor,iteratedDeriv_const,Nat.succ_ne_zero,if_false]
    change ((↑(n+1).factorial : ℂ)⁻¹) • (0:Op) = (0:Op)
    ext x k
    change ((n+1).factorial:ℂ)⁻¹ * (0:ℂ) = 0
    exact mul_zero _

theorem taylor_congr (f g : ℂ → Op) (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    taylor f n = taylor g n := by
  unfold taylor
  rw [h.iteratedDeriv_eq n]

/-- Cauchy product for actual Taylor derivatives in the noncommutative
bounded-operator algebra. The factorial normalization is derived. -/
theorem taylor_product (f g : ℂ → Op) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (fun e => f e*g e) n =
      ∑ i ∈ range (n+1), taylor f i*taylor g (n-i) := by
  unfold taylor
  change ((n.factorial:ℂ)⁻¹) • iteratedDeriv n (f*g) 0 = _
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
  have he : (n.choose i:Op) = (n.choose i:ℂ) • (1:Op) := by
    calc
      (n.choose i:Op) = algebraMap ℂ Op (n.choose i:ℂ) := (map_natCast (algebraMap ℂ Op) _).symm
      _ = _ := Algebra.algebraMap_eq_smul_one _
  rw [he,smul_mul_assoc,one_mul,smul_mul_assoc,smul_smul,
      mul_smul_comm,smul_mul_assoc,smul_smul]
  congr 1
  rw [factorial_scalar_identity n i hi',mul_comm]

def inverseFactor (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ) (z : ℂ) (e : ℂ) : Op :=
  z • (1:Op)-jetFamily (J u) jet R N e

def inverseFamily (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ) (z : ℂ) (e : ℂ) : Op :=
  resolvent (jetFamily (J u) jet R N e) z

theorem factor_taylor_zero (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ) (z : ℂ) :
    taylor (inverseFactor u jet R N z) 0 = z • (1:Op)-J u := by
  rw [taylor_zero]
  unfold inverseFactor
  rw [jetFamily_zero]

theorem inverse_taylor_zero (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ) (z : ℂ) :
    taylor (inverseFamily u jet R N z) 0 = resolvent (J u) z := by
  rw [taylor_zero]
  unfold inverseFamily
  rw [jetFamily_zero]

theorem factor_taylor_succ (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hn : n < N) :
    taylor (inverseFactor u jet R N z) (n+1) = -jetOperator jet (n+1) R := by
  unfold taylor inverseFactor
  rw [iteratedDeriv_const_sub (by omega : 0 < n+1),iteratedDeriv_neg,
      jetFamily_derivative_succ,if_pos hn,smul_neg,smul_smul]
  have h : ((n+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  rw [inv_mul_cancel₀ h,one_smul]

/-- Every coefficient of the product of the actual analytic inverse
and its defining factor is identified, including the constant term. -/
theorem inverse_product_coeff (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hz : 1 < ‖z‖) :
    (∑ i ∈ range (n+1), taylor (inverseFactor u jet R N z) i *
       taylor (inverseFamily u jet R N z) (n-i)) =
       if n=0 then 1 else 0 := by
  have hf : AnalyticAt ℂ (inverseFactor u jet R N z) 0 :=
    analyticAt_const.sub (jetFamily_analytic (J u) jet R N 0)
  have hg : AnalyticAt ℂ (inverseFamily u jet R N z) 0 :=
    cutoff_jet_resolvent_analytic u jet R N z hz
  rw [← taylor_product _ _ n hf hg]
  have he : (fun e => inverseFactor u jet R N z e * inverseFamily u jet R N z e) =ᶠ[𝓝 (0:ℂ)] (fun _ => (1:Op)) :=
    jetFamily_inverse_near_zero u jet R N z hz
  rw [taylor_congr _ _ he,taylor_const]

theorem inverse_taylor_recursion (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hz : 1 < ‖z‖) (hn : n < N) :
    taylor (inverseFamily u jet R N z) (n+1) =
      resolvent (J u) z * ∑ k : Fin (n+1),
        jetOperator jet (k.val+1) R * taylor (inverseFamily u jet R N z) (n-k.val) := by
  let F := inverseFactor u jet R N z
  let G := inverseFamily u jet R N z
  have h := inverse_product_coeff u jet R N (n+1) z hz
  change (∑ i ∈ range (n+1+1), taylor F i * taylor G (n+1-i)) = _ at h
  rw [if_neg (Nat.succ_ne_zero n),Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero] at h
  have hsum : (∑ i ∈ range (n+1), taylor F (i+1)*taylor G (n+1-(i+1))) =
      -(∑ i ∈ range (n+1), jetOperator jet (i+1) R*taylor G (n-i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < N := by have := Finset.mem_range.mp hi; omega
    rw [show taylor F (i+1) = -jetOperator jet (i+1) R from factor_taylor_succ u jet R N i z hil,
        show n+1-(i+1)=n-i by omega]
    exact neg_mul (jetOperator jet (i+1) R) (taylor G (n-i))
  rw [hsum,show taylor F 0 = z • (1:Op)-J u from factor_taylor_zero u jet R N z] at h
  have he : (z • (1:Op)-J u)*taylor G (n+1) =
      ∑ i ∈ range (n+1), jetOperator jet (i+1) R*taylor G (n-i) := by
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at h ⊢; exact h)
  have hinv := (resolvent_inverse_equations (J u) z (exterior_resolvent u z hz)).2
  have hh := congrArg (fun T : Op => resolvent (J u) z * T) he
  rw [← mul_assoc,hinv,one_mul] at hh
  change taylor G (n+1) = resolvent (J u) z * ∑ k : Fin (n+1), jetOperator jet (k.val+1) R * taylor G (n-k.val)
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => jetOperator jet (i+1) R * taylor G (n-i))]
  exact hh

/-- Identification with the manuscript's existing coefficient recursion
at every order not exceeding the polynomial jet truncation. -/
theorem inverse_taylor_eq_resolventCoeff (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N n : ℕ)
    (z : ℂ) (hz : 1 < ‖z‖) (hn : n ≤ N) :
    taylor (inverseFamily u jet R N z) n =
      resolventCoeff (resolvent (J u) z) (fun q => jetOperator jet q R) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [inverse_taylor_zero,resolventCoeff_zero]
    | succ n =>
      rw [inverse_taylor_recursion u jet R N n z hz (by omega),resolventCoeff_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [ih (n-k.val) (by omega) (by omega)]

end M12NormalizedCauchy
#print axioms M12NormalizedCauchy.factorial_scalar_identity
#print axioms M12NormalizedCauchy.taylor_zero
#print axioms M12NormalizedCauchy.taylor_const
#print axioms M12NormalizedCauchy.taylor_congr
#print axioms M12NormalizedCauchy.taylor_product
#print axioms M12NormalizedCauchy.factor_taylor_zero
#print axioms M12NormalizedCauchy.inverse_taylor_zero
#print axioms M12NormalizedCauchy.factor_taylor_succ
#print axioms M12NormalizedCauchy.inverse_product_coeff
#print axioms M12NormalizedCauchy.inverse_taylor_recursion
#print axioms M12NormalizedCauchy.inverse_taylor_eq_resolventCoeff
