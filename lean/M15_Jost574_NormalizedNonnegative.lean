import M15_Jost540_NormalizedHamiltonian

/-! A uniform sufficient nonnegativity region, independently of order.
This does not identify the sharp critical coupling for arbitrary order. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace M15.ClosedForm
variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

theorem multiplierC_nonnegative_of_pointwise (hv : ∀ x, 0 ≤ V x) (u : HC) :
    0 ≤ (⟪u,multiplierC V C hV hC u⟫_ℂ).re := by
  rw [inner_re_split,multiplierC,reL_extendComplex,imL_extendComplex]
  exact add_nonneg (multiplier_inner_nonneg V C hV hC hv (reL u))
    (multiplier_inner_nonneg V C hV hC hv (imL u))

theorem schrodingerC_nonnegative_of_pointwise (hv : ∀ x, 0 ≤ V x)
    (u : (schrodingerC V C hV hC).domain) :
    0 ≤ (⟪schrodingerC V C hV hC u,u.val⟫_ℂ).re := by
  obtain ⟨df,ddf,h1,h2⟩ : u.val ∈ SobolevH2C := by
    rw [← schrodingerC_domain_H2 V C hV hC]
    exact u.property
  have hh : (⟪schrodingerC V C hV hC u,u.val⟫_ℂ).re = (⟪u.val,schrodingerC V C hV hC u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (schrodingerC V C hV hC u) u.val
  rw [hh,schrodingerC_form_identity V C hV hC u df ddf h1 h2]
  exact add_nonneg (sq_nonneg _) (multiplierC_nonnegative_of_pointwise V C hV hC hv _)

end M15.ClosedForm

namespace M15.Normalized.Generator
open M15.ClosedForm
variable (g : Generator)

theorem potential_nonnegative (c : ℝ) (hc : c ≤ 1/4) (x : ℝ) : 0 ≤ g.potential c x := by
  have hw := g.W_pos x
  have h := mul_le_mul_of_nonneg_right hc hw.le
  unfold potential
  linarith [g.W_le x]

theorem potential_quarter (x : ℝ) : g.potential (1/4) x = g.kappa x/2 := by unfold potential W; ring

theorem potential_strict_positive (c : ℝ) (hc : c ≤ 1/4) (x : ℝ) : 0 < g.potential c x := by
  have hw := g.W_pos x
  have h := mul_le_mul_of_nonneg_right hc hw.le
  have hq := g.potential_quarter x
  unfold potential at hq ⊢
  linarith [g.kappa_pos x]

theorem Hamiltonian_nonnegative (c : ℝ) (hc : c ≤ 1/4) (u : (g.Hamiltonian c).domain) :
    0 ≤ (⟪g.Hamiltonian c u,u.val⟫_ℂ).re :=
  schrodingerC_nonnegative_of_pointwise _ _ _ _ (g.potential_nonnegative c hc) u

theorem Hamiltonian_negative_coupling_nonnegative (c : ℝ) (hc : 0 ≤ c) (u : (g.Hamiltonian (-c)).domain) :
    0 ≤ (⟪g.Hamiltonian (-c) u,u.val⟫_ℂ).re :=
  g.Hamiltonian_nonnegative (-c) (by linarith) u

theorem angularPotential_nonnegative (c : ℝ) (hc : c ≤ 1/4) (l : ℕ) (m x : ℝ) :
    0 ≤ g.angularPotential c l m x := by
  unfold angularPotential
  exact add_nonneg (add_nonneg (g.potential_nonnegative c hc x) (by positivity)) (sq_nonneg _)

theorem angularHamiltonian_nonnegative (c : ℝ) (hc : c ≤ 1/4) (l : ℕ) (m : ℝ)
    (u : (g.angularHamiltonian c l m).domain) :
    0 ≤ (⟪g.angularHamiltonian c l m u,u.val⟫_ℂ).re :=
  schrodingerC_nonnegative_of_pointwise _ _ _ _ (g.angularPotential_nonnegative c hc l m) u

theorem angularHamiltonian_no_negative_eigenvalue (c : ℝ) (hc : c ≤ 1/4) (l : ℕ) (m e : ℝ)
    (u : (g.angularHamiltonian c l m).domain) (hu : u.val ≠ 0)
    (he : g.angularHamiltonian c l m u = (e:ℂ) • u.val) : 0 ≤ e := by
  have hh := g.angularHamiltonian_nonnegative c hc l m u
  rw [he,inner_smul_left] at hh
  rw [show (⟪u.val,u.val⟫_ℂ) = (‖u.val‖^2:ℝ) from by simpa using (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u.val)] at hh
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hh
  exact nonneg_of_mul_nonneg_left hh (sq_pos_of_pos (norm_pos_iff.mpr hu))

end M15.Normalized.Generator
