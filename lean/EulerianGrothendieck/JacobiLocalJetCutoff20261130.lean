import EulerianGrothendieck.JacobiCauchyResolventCoefficients20261129

noncomputable section
open Finset MeasureTheory
namespace M12LocalJetCutoff
open M12BilateralJacobi M12JacobiPropagation M12RecurrenceAllOrder
open M12CauchyResolventCoefficients Manuscript16.V166L2SpectralInverse

/-- Literal position-dependent Taylor jets, restricted to the finite
bond window. The cutoff is at the bond index, not the vertex index. -/
def cutoffJet (jet : ℕ → ℕ → ℝ) (q R : ℕ) (m : ℤ) : ℝ :=
  if m ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) then localBond jet q m else 0

def jetBound (jet : ℕ → ℕ → ℝ) (q R : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (-(R:ℤ)) (R:ℤ), |localBond jet q m|

theorem jetBound_nonneg (jet : ℕ → ℕ → ℝ) (q R : ℕ) :
    0 ≤ jetBound jet q R := by
  unfold jetBound
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cutoffJet_bound (jet : ℕ → ℕ → ℝ) (q R : ℕ) (m : ℤ) :
    ‖(cutoffJet jet q R m : ℂ)‖ ≤ jetBound jet q R := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold cutoffJet
  split
  next hm =>
    unfold jetBound
    exact Finset.single_le_sum (fun i _ => abs_nonneg (localBond jet q i)) hm
  next _ =>
    rw [abs_zero]
    exact jetBound_nonneg jet q R

def jetWeight (jet : ℕ → ℕ → ℝ) (q R : ℕ) : Op :=
  diagonal (fun m => (cutoffJet jet q R m : ℂ)) (jetBound jet q R)
    (jetBound_nonneg jet q R) (cutoffJet_bound jet q R)

def jetOperator (jet : ℕ → ℕ → ℝ) (q R : ℕ) : Op :=
  jetWeight jet q R * shift (-1) + shift 1 * jetWeight jet q R

theorem jetOperator_apply (jet : ℕ → ℕ → ℝ) (q R : ℕ) (x : H) (m : ℤ) :
    jetOperator jet q R x m =
      (cutoffJet jet q R m : ℂ)*x (m-1) +
      (cutoffJet jet q R (m+1) : ℂ)*x (m+1) := by
  change jetWeight jet q R (shift (-1) x) m +
    shift 1 (jetWeight jet q R x) m = _
  simp [jetWeight,sub_eq_add_neg]

/-- On every interior row the bounded operator is the literal
untruncated Taylor jet of equation (197). -/
theorem jetOperator_interior (jet : ℕ → ℕ → ℝ) (q R : ℕ) (x : H) (m : ℤ)
    (hm : m ∈ Finset.Icc (-(R:ℤ)) (R:ℤ))
    (hm1 : m+1 ∈ Finset.Icc (-(R:ℤ)) (R:ℤ)) :
    jetOperator jet q R x m =
      (localBond jet q m : ℂ)*x (m-1) +
      (localBond jet q (m+1) : ℂ)*x (m+1) := by
  rw [jetOperator_apply]
  simp [cutoffJet,hm,hm1]

theorem jetOperator_norm (jet : ℕ → ℕ → ℝ) (q R : ℕ) :
    ‖jetOperator jet q R‖ ≤ 2*jetBound jet q R := by
  have hb : ‖jetWeight jet q R‖ ≤ jetBound jet q R :=
    diagonal_norm_le _ _ _ _
  unfold jetOperator
  calc
    _ ≤ ‖jetWeight jet q R * shift (-1)‖ +
        ‖shift 1 * jetWeight jet q R‖ := norm_add_le _ _
    _ ≤ ‖jetWeight jet q R‖*‖shift (-1)‖ +
        ‖shift 1‖*‖jetWeight jet q R‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ jetBound jet q R*1 + 1*jetBound jet q R :=
      add_le_add (mul_le_mul hb (shift_norm_le (-1)) (norm_nonneg _) (jetBound_nonneg _ _ _))
        (mul_le_mul (shift_norm_le 1) hb (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The full finite Taylor perturbation is e times this literal
operator polynomial; all position dependence is retained. -/
def jetPerturbation (jet : ℕ → ℕ → ℝ) (R N : ℕ) (e : ℂ) : Op :=
  ∑ q ∈ range N, e^q • jetOperator jet (q+1) R

def perturbationBound (jet : ℕ → ℕ → ℝ) (R N : ℕ) : ℝ :=
  ∑ q ∈ range N, 2*jetBound jet (q+1) R

theorem jetPerturbation_norm (jet : ℕ → ℕ → ℝ) (R N : ℕ) (e : ℂ)
    (he : ‖e‖ ≤ 1) :
    ‖jetPerturbation jet R N e‖ ≤ perturbationBound jet R N := by
  unfold jetPerturbation perturbationBound
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro q _
  rw [norm_smul,norm_pow]
  calc
    _ ≤ 1*(2*jetBound jet (q+1) R) :=
      mul_le_mul (pow_le_one₀ (norm_nonneg e) he) (jetOperator_norm jet (q+1) R)
        (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Exact identification of the bounded cutoff Taylor perturbation
with the sum starting at order one. -/
theorem jetPerturbation_scaled (jet : ℕ → ℕ → ℝ) (R N : ℕ) (e : ℂ) :
    e • jetPerturbation jet R N e =
      ∑ q ∈ range N, e^(q+1) • jetOperator jet (q+1) R := by
  unfold jetPerturbation
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [smul_smul,pow_succ']

/-- The exact entry expansion now acts on the actual bounded jet
polynomial rather than on an arbitrary abstract perturbation. -/
theorem cutoff_resolvent_expansion (jet : ℕ → ℕ → ℝ) (R N K : ℕ)
    (J R0 R1 : Op) (z e : ℂ) (k l : ℤ)
    (h0 : R0*(z • (1:Op)-J)=1)
    (h1 : (z • (1:Op)-(J+∑ q ∈ range N, e^(q+1) • jetOperator jet (q+1) R))*R1=1) :
    entry R1 k l =
      (∑ n ∈ range K, e^n*entry ((R0*jetPerturbation jet R N e)^n*R0) k l) +
        e^K*entry ((R0*jetPerturbation jet R N e)^K*R1) k l := by
  apply resolvent_entry_expansion J (jetPerturbation jet R N e) R0 R1 z e h0
  rwa [jetPerturbation_scaled]

/-- Uniform in e on the unit disk and on any contour with the indicated
resolvent norm bounds. The constant is explicit at the chosen cutoff. -/
theorem cutoff_resolvent_remainder_bound (jet : ℕ → ℕ → ℝ) (R N K : ℕ)
    (R0 R1 : Op) (e : ℂ) (k l : ℤ) (A C : ℝ)
    (hA : ‖R0‖ ≤ A) (hC : ‖R1‖ ≤ C) (he : ‖e‖ ≤ 1) :
    ‖e^K*entry ((R0*jetPerturbation jet R N e)^K*R1) k l‖ ≤
      ‖e‖^K*((A*perturbationBound jet R N)^K*C) := by
  let V := jetPerturbation jet R N e
  let D := perturbationBound jet R N
  have hv : ‖V‖ ≤ D := jetPerturbation_norm jet R N e he
  have ha : 0 ≤ A := (norm_nonneg R0).trans hA
  have hc : 0 ≤ C := (norm_nonneg R1).trans hC
  have hprod : ‖R0*V‖ ≤ A*D :=
    (norm_mul_le _ _).trans (mul_le_mul hA hv (norm_nonneg V) ha)
  have hp : ‖(R0*V)^K‖ ≤ (A*D)^K := by
    by_cases hk : K=0
    · subst K
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hk)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hprod K)
  change ‖e^K*entry ((R0*V)^K*R1) k l‖ ≤ ‖e‖^K*((A*D)^K*C)
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (entry_norm_le _ _ _).trans ((norm_mul_le _ _).trans
    (mul_le_mul hp hC (norm_nonneg R1) (pow_nonneg ((norm_nonneg _).trans hprod) K)))

end M12LocalJetCutoff
#print axioms M12LocalJetCutoff.jetBound_nonneg
#print axioms M12LocalJetCutoff.cutoffJet_bound
#print axioms M12LocalJetCutoff.jetOperator_apply
#print axioms M12LocalJetCutoff.jetOperator_interior
#print axioms M12LocalJetCutoff.jetOperator_norm
#print axioms M12LocalJetCutoff.jetPerturbation_norm
#print axioms M12LocalJetCutoff.jetPerturbation_scaled
#print axioms M12LocalJetCutoff.cutoff_resolvent_expansion
#print axioms M12LocalJetCutoff.cutoff_resolvent_remainder_bound
