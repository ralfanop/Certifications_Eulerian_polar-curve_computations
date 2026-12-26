import M15_V607F_ActualRadialMixed

/-! Convert a little-o inverse-generator expansion at every order to
explicit uniform higher-order tail bounds for each finite truncation. -/
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.VolterraCoefficients

def inverseTruncation (a : ℕ → ℂ) (L : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (L+1), a j*(u:ℂ)⁻¹^j

theorem inverseTruncation_succ (a : ℕ → ℂ) (L : ℕ) (u : ℝ) :
    inverseTruncation a (L+1) u = inverseTruncation a L u+a (L+1)*(u:ℂ)⁻¹^(L+1) := by
  unfold inverseTruncation
  rw [Finset.sum_range_succ]

theorem inverseTail_bound (f : ℝ → ℂ) (a : ℕ → ℂ)
    (h : ∀ L : ℕ, Tendsto (fun u : ℝ => (u:ℂ)^L*(f u-inverseTruncation a L u)) atTop (𝓝 0))
    (L : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ u ≥ R, ‖f u-inverseTruncation a L u‖ ≤ (1+‖a (L+1)‖)/u^(L+1) := by
  have hlim := (h (L+1)).norm
  simp only [norm_zero] at hlim
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  refine ⟨max T 1,le_max_right _ _,fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hp : 0 < u^(L+1) := by positivity
  have hN := (hT u ((le_max_left _ _).trans hu)).le
  change ‖(u:ℂ)^(L+1)*(f u-inverseTruncation a (L+1) u)‖ ≤ 1 at hN
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu0.le] at hN
  have hsmall : ‖f u-inverseTruncation a (L+1) u‖ ≤ 1/u^(L+1) := by
    apply (le_div_iff₀ hp).mpr
    linarith [hN]
  have hterm : ‖a (L+1)*(u:ℂ)⁻¹^(L+1)‖ = ‖a (L+1)‖/u^(L+1) := by
    rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu0.le,inv_pow,div_eq_mul_inv]
  have he : f u-inverseTruncation a L u = (f u-inverseTruncation a (L+1) u)+a (L+1)*(u:ℂ)⁻¹^(L+1) := by
    rw [inverseTruncation_succ]
    ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hsmall hterm.le).trans_eq (by ring))

theorem inverseTail_bound_moving (f : ℝ → ℂ) (a : ℕ → ℂ)
    (h : ∀ L : ℕ, Tendsto (fun u : ℝ => (u:ℂ)^L*(f u-inverseTruncation a L u)) atTop (𝓝 0))
    (L : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ≥ R, ∀ u ≥ x,
      ‖f u-inverseTruncation a L u‖ ≤ (1+‖a (L+1)‖)/x^(L+1) := by
  obtain ⟨R,hR,hb⟩ := inverseTail_bound f a h L
  refine ⟨R,hR,fun x hx u hu => (hb u (hx.trans hu)).trans ?_⟩
  have hx0 := zero_lt_one.trans_le (hR.trans hx)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hx0.le hu _)

end M15.VolterraCoefficients
