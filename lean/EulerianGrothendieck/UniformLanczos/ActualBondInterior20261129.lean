import UniformLanczos.ActualProfileWindow20261129

noncomputable section
open Set UniformLanczos.Theorem59
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.ActualBondInterior20261129

/-- The squared actual recurrence coefficient is uniformly positive and
strictly below 1/4 in the proportional regime. The sole analytic premise
is the explicit Levin–Lubinsky input already used in Theorem 5.9. -/
theorem actual_beta_interior (hLL : LL_13_4) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ M j : ℕ, N ≤ M →
      (j:ℝ)/(M:ℝ) ∈ Icc t₁ t₂ →
      UniformLanczos.Profile.F t₁/2 ≤ betaM M j/(M:ℝ)^2 ∧
      betaM M j/(M:ℝ)^2 ≤ 1/4 := by
  let F := UniformLanczos.Profile.F
  have hf : 0 < F t₁ := (UniformLanczos.Profile.F_bounds ht₁).1
  obtain ⟨L,hL⟩ := theorem_5_9_interval hLL ht₁
    (show t₁ < t₂+1 by linarith) (F t₁/2) (by positivity)
  obtain ⟨P,hP⟩ := exists_nat_gt ((L:ℝ)/t₁)
  refine ⟨max P 1,le_max_right _ _,?_⟩
  intro M j hM hj
  have hM1 : 1 ≤ M := (le_max_right P 1).trans hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hPM : (P:ℝ) ≤ M := by exact_mod_cast ((le_max_left P 1).trans hM)
  have hLlt : (L:ℝ) < (M:ℝ)*t₁ :=
    (div_lt_iff₀ ht₁).mp (hP.trans_le hPM)
  have hjl : t₁*(M:ℝ) ≤ (j:ℝ) := (le_div_iff₀ hm).mp hj.1
  have hLj : L ≤ j := by
    have h : (L:ℝ) ≤ (j:ℝ) := by linarith
    exact_mod_cast h
  have he := hL j M hLj ⟨hM1,hj.1,by linarith [hj.2]⟩
  have hmono : F t₁ ≤ F ((j:ℝ)/(M:ℝ)) :=
    UniformLanczos.Profile.F_strictMonoOn.monotoneOn ht₁ (ht₁.trans_le hj.1) hj.1
  have hupper := (UniformLanczos.Profile.F_bounds (ht₁.trans_le hj.1)).2
  have htupper := (UniformLanczos.Profile.F_bounds ht₁).2
  change |betaM M j/(M:ℝ)^2-F ((j:ℝ)/(M:ℝ))| < F t₁/2 at he
  rcases abs_lt.mp he with ⟨hl,hu⟩
  exact ⟨by linarith,by linarith⟩

/-- Positivity and the global Jacobi admissibility upper bound hold on
each positive compact proportional interval, without a separate local
actual-bond positivity hypothesis. -/
theorem actual_bond_interior (hLL : LL_13_4) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ M : ℕ, N ≤ M → ∀ k : ℤ,
      (k:ℝ)/(M:ℝ) ∈ Icc t₁ t₂ →
      0 < actualBond M k ∧ actualBond M k ≤ 1/2 := by
  obtain ⟨N,hN1,hN⟩ := actual_beta_interior hLL ht₁ ht₂
  refine ⟨N,hN1,?_⟩
  intro M hM k hk
  have hM1 := hN1.trans hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hkr : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity : 0 < t₁*(M:ℝ))
    ((le_div_iff₀ hm).mp hk.1)
  have hki : 0 < k := by exact_mod_cast hkr
  have he : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hki.le
  have he' : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast he
  obtain ⟨hl,hu⟩ := hN M k.toNat hM (by rw [he']; exact hk)
  have hF := (UniformLanczos.Profile.F_bounds ht₁).1
  have hβp : 0 < betaM M k.toNat := by
    have h : 0 < betaM M k.toNat/(M:ℝ)^2 :=
      lt_of_lt_of_le (show 0 < UniformLanczos.Profile.F t₁/2 by positivity) hl
    have hh := (lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp h
    simpa only [zero_mul] using hh
  have hβu : betaM M k.toNat ≤ (M:ℝ)^2/4 := by
    have h := (div_le_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp hu
    linarith
  have hs := Real.sq_sqrt hβp.le
  have hn := Real.sqrt_nonneg (betaM M k.toNat)
  have hsu : Real.sqrt (betaM M k.toNat) ≤ (M:ℝ)/2 := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (betaM M k.toNat)+(M:ℝ)/2 by positivity)
    nlinarith
  simp only [actualBond,if_pos hki]
  exact ⟨div_pos (Real.sqrt_pos.2 hβp) hm,(div_le_iff₀ hm).2 (by linarith)⟩

end UniformLanczos.ActualBondInterior20261129
#print axioms UniformLanczos.ActualBondInterior20261129.actual_beta_interior
#print axioms UniformLanczos.ActualBondInterior20261129.actual_bond_interior
