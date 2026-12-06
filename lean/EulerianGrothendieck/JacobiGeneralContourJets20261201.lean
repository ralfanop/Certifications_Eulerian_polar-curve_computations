import EulerianGrothendieck.JacobiHigherJetSpatialRemoval20261201
import EulerianGrothendieck.JacobiResolventWeights20261127
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open scoped Topology ENNReal
open Filter Finset Set
namespace M12GeneralContourJets
open M12BilateralJacobi M12HigherJetSpatialRemoval M12LocalJetCutoff
open M12RecurrenceAllOrder M12JacobiPropagation M12JacobiResolventWeights

/-- A strictly positive rate depending only on a uniform resolvent norm bound. -/
theorem uniform_decay_rate (C : ℝ) (hC : 0 ≤ C) :
    ∃ γ : ℝ, 0 < γ ∧ C*(Real.exp γ-1) ≤ 1/2 := by
  let a := 1+1/(2*(C+1))
  have hpos : 0 < 2*(C+1) := by positivity
  have ha : 1 < a := by dsimp [a]; linarith [one_div_pos.mpr hpos]
  refine ⟨Real.log a, Real.log_pos ha, ?_⟩
  rw [Real.exp_log (zero_lt_one.trans ha)]
  dsimp [a]
  have he : 1+1/(2*(C+1))-1=1/(2*(C+1)) := by ring
  rw [he]
  have h : C ≤ C+1 := by linarith
  calc
    _ ≤ (C+1)*(1/(2*(C+1))) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1/2 := by field_simp

/-- This estimate requires no condition on the modulus of z. -/
theorem uniform_resolvent_entry_decay (C : ℝ) (hC : 0 ≤ C) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (u : Bonds) (R : Op) (z : ℂ),
      ‖R‖ ≤ C →
      (z • (1:Op)-J u)*R=1 → R*(z • (1:Op)-J u)=1 →
      ∀ k l : ℤ, ‖entry R k l‖ ≤ 2*C*Real.exp (-γ*|(k:ℝ)-l|) := by
  obtain ⟨γ,hγ,h⟩ := uniform_decay_rate C hC
  refine ⟨γ,hγ,?_⟩
  intro u R z hR h₁ h₂ k l
  have hex : 0 ≤ Real.exp γ-1 := sub_nonneg.mpr (exp_one_le hγ.le)
  have hs := (mul_le_mul_of_nonneg_right hR hex).trans h
  exact (resolvent_entry_decay u R z γ hγ.le h₁ h₂ hs k l).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (Real.exp_nonneg _))

/-- Absolute summability of the exponential envelope on the full integer lattice. -/
theorem lattice_exp_summable (γ : ℝ) (hγ : 0 < γ) :
    Summable (fun m : ℤ => Real.exp (-γ*|(m:ℝ)|)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-γ*(n:ℝ))) := by
    simpa [mul_comm] using
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hγ) :
        Summable (fun n : ℕ => Real.exp ((n:ℝ)*(-γ))))
  apply Summable.of_nat_of_neg
  · simpa [abs_of_nonneg] using hn
  · simpa [Int.cast_neg,abs_neg,abs_of_nonneg] using hn

/-- The polynomial factors in all higher jets can be absorbed into
a strictly weaker exponential, with an explicit factorial constant. -/
theorem polynomial_exp_bound (γ : ℝ) (hγ : 0 < γ) (q : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^q * Real.exp (-γ*x) ≤
      ((q.factorial:ℝ)/(γ/2)^q * Real.exp (γ/2))*Real.exp (-(γ/2)*x) := by
  let a := γ/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hf : 0 < (q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hp := Real.pow_div_factorial_le_exp (a*(1+x)) (by positivity) q
  have h := (div_le_iff₀ hf).mp hp
  rw [mul_pow] at h
  have h' : (1+x)^q ≤ (q.factorial:ℝ)*Real.exp (a*(1+x))/a^q := by
    apply (le_div_iff₀ (pow_pos ha q)).mpr
    linarith [h]
  have hh := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (-γ*x))
  calc
    _ ≤ _ := hh
    _ = _ := by
      rw [show a*(1+x)=a+a*x by ring, Real.exp_add]
      have he : Real.exp (a*x)*Real.exp (-γ*x)=Real.exp (-a*x) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [a]
        ring
      rw [show (q.factorial:ℝ)*(Real.exp a*Real.exp (a*x))/a^q*Real.exp (-γ*x)
        = ((q.factorial:ℝ)/a^q*Real.exp a)*(Real.exp (a*x)*Real.exp (-γ*x)) by ring,he]

theorem lattice_polynomial_exp_summable (γ : ℝ) (hγ : 0 < γ) (q : ℕ) :
    Summable (fun m : ℤ => (1+|(m:ℝ)|)^q*Real.exp (-γ*|(m:ℝ)|)) := by
  let C := (q.factorial:ℝ)/(γ/2)^q*Real.exp (γ/2)
  have hs := (lattice_exp_summable (γ/2) (by positivity)).mul_left C
  apply Summable.of_nonneg_of_le (fun m => by positivity) _ hs
  intro m
  exact polynomial_exp_bound γ hγ q _ (abs_nonneg _)

/-- Literal cutoff bond coefficients converge with the same polynomial envelope,
also when the spectral parameter is not in the exterior disk. -/
theorem cutoff_bond_limit (jet : ℕ → ℕ → ℝ) (q : ℕ) (m : ℤ) :
    Tendsto (fun R : ℕ => cutoffJet jet q R m) atTop (𝓝 (localBond jet q m)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m.natAbs] with R hR
  have hl : -m ≤ ((-m).natAbs:ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hl
  have hr : m ≤ (m.natAbs:ℤ) := Int.le_natAbs
  have hm : m ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simp [cutoffJet,hm]

/-- A scalar insertion of an arbitrary-order jet between exponentially
localized factors admits an absolutely convergent cutoff-free sum.
The hypothesis on the factors is an entrywise product bound. -/
theorem exponential_insertion_limit (jet : ℕ → ℕ → ℝ) (q : ℕ)
    (f : ℤ → ℂ) (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hf : ∀ m, ‖f m‖ ≤ C*Real.exp (-γ*|(m:ℝ)|)) :
    Summable (fun m : ℤ => (localBond jet q m:ℂ)*f m) ∧
    Tendsto (fun R : ℕ => ∑' m : ℤ, (cutoffJet jet q R m:ℂ)*f m) atTop
      (𝓝 (∑' m : ℤ, (localBond jet q m:ℂ)*f m)) := by
  let b := fun m : ℤ => (jetGrowth jet q*C)*((1+|(m:ℝ)|)^q*Real.exp (-γ*|(m:ℝ)|))
  have hb : Summable b := (lattice_polynomial_exp_summable γ hγ q).mul_left _
  have hbound (g : ℤ → ℝ)
      (hg : ∀ m, |g m| ≤ jetGrowth jet q*(1+|(m:ℝ)|)^q) (m : ℤ) :
      ‖(g m:ℂ)*f m‖ ≤ b m := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (jetGrowth jet q*(1+|(m:ℝ)|)^q)*(C*Real.exp (-γ*|(m:ℝ)|)) :=
        mul_le_mul (hg m) (hf m) (norm_nonneg _) (mul_nonneg (jetGrowth_nonneg _ _) (by positivity))
      _ = b m := by unfold b; ring
  constructor
  · exact hb.of_norm_bounded (hbound _ (localBond_polynomial_growth jet q))
  · apply tendsto_tsum_of_dominated_convergence hb
    · intro m
      exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (cutoff_bond_limit jet q m)).mul_const (f m))
    · exact Eventually.of_forall (fun R m => hbound _ (cutoffJet_polynomial_growth jet q R) m)

end M12GeneralContourJets
#print axioms M12GeneralContourJets.uniform_decay_rate
#print axioms M12GeneralContourJets.uniform_resolvent_entry_decay
#print axioms M12GeneralContourJets.lattice_exp_summable
#print axioms M12GeneralContourJets.polynomial_exp_bound
#print axioms M12GeneralContourJets.lattice_polynomial_exp_summable
#print axioms M12GeneralContourJets.cutoff_bond_limit
#print axioms M12GeneralContourJets.exponential_insertion_limit
