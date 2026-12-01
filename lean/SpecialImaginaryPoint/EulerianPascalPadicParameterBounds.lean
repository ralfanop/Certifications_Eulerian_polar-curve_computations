import SpecialImaginaryPoint.EulerianPascalPadicTail

/-! M14.130 (269–270), actual p-power denominator bounds.
Independent of the pending coefficient product identity PR #850.
The norm bound uses the same floor-log exponent as the manuscript. -/
open scoped BigOperators
namespace Manuscript14PascalPadic
variable {p : ℕ} [Fact p.Prime]
noncomputable section

theorem pow_parameter_ne_zero (n : ℕ) :
    (p : ℚ_[p])^n ≠ 0 := by
  have hp : p.Prime := Fact.out
  exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)

theorem denominator_ne_parameter (n a : ℕ) (ha : 0 < a) (h : a < p^n) :
    (a:ℚ_[p]) - (p:ℚ_[p])^n ≠ 0 := by
  intro he
  have hc := sub_eq_zero.mp he
  have hn : a = p^n := by exact_mod_cast hc
  omega

theorem parameter_ratio_valuation (n a : ℕ) (ha : 0 < a) :
    (((p:ℚ_[p])^n)/(a:ℚ_[p])).valuation =
      (n:ℤ) - (padicValNat p a : ℤ) := by
  have hn : (a:ℚ_[p]) ≠ 0 := by exact_mod_cast ha.ne'
  have hP := pow_parameter_ne_zero (p:=p) n
  have hR := div_ne_zero hP hn
  have he : (p:ℚ_[p])^n/a * a = (p:ℚ_[p])^n := div_mul_cancel₀ _ hn
  have hv := congrArg Padic.valuation he
  rw [Padic.valuation_mul hR hn, Padic.valuation_natCast,
      Padic.valuation_pow, Padic.valuation_p, mul_one] at hv
  omega

theorem parameter_ratio_norm_le (n a s : ℕ) (ha : 0 < a)
    (hs : padicValNat p a ≤ s) :
    ‖(p:ℚ_[p])^n/(a:ℚ_[p])‖ ≤ (p:ℝ)^((s:ℤ)-(n:ℤ)) := by
  have hn : (a:ℚ_[p]) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Padic.norm_eq_zpow_neg_valuation (div_ne_zero (pow_parameter_ne_zero n) hn),
      parameter_ratio_valuation n a ha]
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  apply (zpow_le_zpow_iff_right₀ hp1).2
  omega

theorem parameter_bound_lt_one (n s : ℕ) (hs : s < n) :
    (p:ℝ)^((s:ℤ)-(n:ℤ)) < 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← zpow_zero (p:ℝ)]
  exact (zpow_lt_zpow_iff_right₀ hp1).2 (by omega)

theorem half_cutoff_ge_n (hpodd : 2 < p) (n : ℕ) :
    n ≤ (p^n-1)/2 := by
  have h : 2*n+1 ≤ p^n := odd_index_le_prime_pow hpodd n
  omega

theorem index_below_parameter (n k j : ℕ)
    (hk : k ≤ (p^n-1)/2) (hj : j < k) :
    2*j+1 < p^n ∧ j+1 < p^n := by
  omega

theorem actual_pfaff_factor_bounds (n k j s : ℕ)
    (hk : k ≤ (p^n-1)/2) (hj : j < k) (hs : s < n)
    (hodd : padicValNat p (2*j+1) ≤ s)
    (hcon : padicValNat p (j+1) ≤ s) :
    let u : ℚ_[p] := (p:ℚ_[p])^n/(2*(j:ℚ_[p])+1)
    let v : ℚ_[p] := (p:ℚ_[p])^n/((j:ℚ_[p])+1)
    ‖(1-u^2)/(1-v)-1‖ ≤ (p:ℝ)^((s:ℤ)-(n:ℤ)) ∧
    ‖(1-u)*(1-3*u)/(1-v)-1‖ ≤ (p:ℝ)^((s:ℤ)-(n:ℤ)) := by
  dsimp only
  let δ : ℝ := (p:ℝ)^((s:ℤ)-(n:ℤ))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := parameter_bound_lt_one n s hs
  have hu : ‖(p:ℚ_[p])^n/(2*(j:ℚ_[p])+1)‖ ≤ δ := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      parameter_ratio_norm_le n (2*j+1) s (by omega) hodd
  have hv : ‖(p:ℚ_[p])^n/((j:ℚ_[p])+1)‖ ≤ δ := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      parameter_ratio_norm_le n (j+1) s (by omega) hcon
  exact ⟨pfaff_ratio_a_bound _ _ hδ hδ1 hu hv, pfaff_ratio_b_bound _ _ hδ hδ1 hu hv⟩

end
end Manuscript14PascalPadic

#print axioms Manuscript14PascalPadic.pow_parameter_ne_zero
#print axioms Manuscript14PascalPadic.denominator_ne_parameter
#print axioms Manuscript14PascalPadic.parameter_ratio_valuation
#print axioms Manuscript14PascalPadic.parameter_ratio_norm_le
#print axioms Manuscript14PascalPadic.parameter_bound_lt_one
#print axioms Manuscript14PascalPadic.half_cutoff_ge_n
#print axioms Manuscript14PascalPadic.index_below_parameter
#print axioms Manuscript14PascalPadic.actual_pfaff_factor_bounds
