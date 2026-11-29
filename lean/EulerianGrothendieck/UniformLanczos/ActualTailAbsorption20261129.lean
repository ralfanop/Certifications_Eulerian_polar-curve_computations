import UniformLanczos.Lemma513SupportUniform

noncomputable section
open Set MeasureTheory
open EulerianBridge.Saddle UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualTailAbsorption20261129

theorem exp_inverse_power (c x : ℝ) (hc : 0 < c) (hx : 0 < x) (n : ℕ) :
    Real.exp (-(c*x)) ≤ (n.factorial:ℝ)/(c*x)^n := by
  have h := Real.pow_div_factorial_le_exp (c*x) (by positivity) n
  have hp : 0 < (c*x)^n := by positivity
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hp]
  simpa only [one_mul,mul_comm (n.factorial:ℝ)] using (div_le_iff₀ hf).mp h

theorem uniform_tail_polynomial_factor (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (M k n : ℕ) (hM : 1 ≤ M) (hk : (k:ℝ)/(M:ℝ) ≤ t) :
    2*((k:ℝ)+1)^2*Real.exp (-(c*(M:ℝ))) ≤
      (2*(t+1)^2*((n+2).factorial:ℝ)/c^(n+2))/(M:ℝ)^n := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hkt : (k:ℝ) ≤ t*(M:ℝ) := (div_le_iff₀ hm).mp hk
  have hb : (k:ℝ)+1 ≤ (t+1)*(M:ℝ) := by linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity) hb 2
  calc
    _ ≤ 2*((t+1)*(M:ℝ))^2*((((n+2).factorial:ℝ)/(c*(M:ℝ))^(n+2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
        (exp_inverse_power c (M:ℝ) hc hm (n+2)) (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow,pow_add]; field_simp; ring

/-- Literal two-tail statement, upgraded to every algebraic order. -/
theorem uniform_two_tails_all_orders {t₁ t₂ s c : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hs : 0 < s) (hsb : s < 1/2)
    (hc : 0 < c) (L : ℕ) (p : ℕ → ℕ → ℝ → ℝ)
    (hp : ∀ M k, Continuous (p M k))
    (hFirst : ∀ M k : ℕ, L ≤ M → (k:ℝ)/(M:ℝ) ∈ Icc (t₁/2) t₂ →
      tailMass M (p M k) s ≤ Real.exp (-c*(M:ℝ)))
    (hLeg : ∀ M k : ℕ, ∀ x : ℝ, s < x →
      (p M k x)^2 ≤ ((k:ℝ)+1)^2/(x-s) * ∫ y in s..x, (p M k y)^2)
    (hLegNeg : ∀ M k : ℕ, ∀ x : ℝ, s < x →
      (p M k (-x))^2 ≤ ((k:ℝ)+1)^2/(x-s) * ∫ y in s..x, (p M k (-y))^2) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∃ N : ℕ, ∀ M k : ℕ, N ≤ M →
      (k:ℝ)/(M:ℝ) ∈ Icc t₁ t₂ → ∀ n : ℕ,
        tailMass M (p M k) r ≤ ((n.factorial:ℝ)/c^n)/(M:ℝ)^n ∧
        weightedTail M (p M k) (p M (k-1)) r ≤
          (2*(t₂+1)^2*((n+2).factorial:ℝ)/c^(n+2))/(M:ℝ)^n := by
  obtain ⟨r,hr,hrb,N,hN⟩ := uniform_actual_two_tails ht₁ hs hsb hc L p hp hFirst hLeg hLegNeg
  refine ⟨r,hr,hrb,max N 1,?_⟩
  intro M k hM hk n
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨h1,h2⟩ := hN M k (le_trans (le_max_left _ _) hM) hk
  constructor
  · apply h1.trans
    simpa only [neg_mul,mul_pow,div_div] using exp_inverse_power c (M:ℝ) hc hm n
  · apply h2.trans
    simpa only [neg_mul] using uniform_tail_polynomial_factor c t₂ hc (by linarith) M k n hM1 hk.2

end UniformLanczos.ActualTailAbsorption20261129
#print axioms UniformLanczos.ActualTailAbsorption20261129.exp_inverse_power
#print axioms UniformLanczos.ActualTailAbsorption20261129.uniform_tail_polynomial_factor
#print axioms UniformLanczos.ActualTailAbsorption20261129.uniform_two_tails_all_orders
