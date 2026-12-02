import UniformLanczos.ResolventChainLocalization20261129
import Mathlib.Analysis.Normed.Group.InfiniteSum
noncomputable section
open UniformLanczos.Rate514
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ComplexResolventChain20261202

/-- Ordered, possibly distinct complex kernels at each factor. -/
def orderedChain (K : ℕ → ℤ → ℤ → ℂ) : ℕ → ℤ → ℤ → ℂ
  | 0,i,k => if i=k then 1 else 0
  | n+1,i,k => ∑' j : ℤ, K n i j * orderedChain K n j k

theorem ordered_chain_bound (K : ℕ → ℤ → ℤ → ℂ) (c A : ℝ)
    (hc : 0<c) (hA : 0≤A) (p : ℕ)
    (hK : ∀ n i j, ‖K n i j‖ ≤ A*(1+d i j)^p*Real.exp (-c*d i j)) :
    ∀ n i k, ‖orderedChain K n i k‖ ≤
      (A*C (c/2) p*Z2)^n*Real.exp (-(c/2)*d i k) := by
  let H : ℝ := A*C (c/2) p*Z2
  have hC : 0≤C (c/2) p := by unfold C; positivity
  have hH : 0≤H := mul_nonneg (mul_nonneg hA hC) Z2_nonneg
  intro n
  induction n with
  | zero =>
    intro i k
    by_cases h : i=k
    · subst k; simp [orderedChain,d]
    · simp [orderedChain,h,Real.exp_nonneg]
  | succ n ih =>
    intro i k
    let F : ℤ → ℂ := fun j => K n i j*orderedChain K n j k
    let Q : ℝ := A*C (c/2) p*H^n*Real.exp (-(c/2)*d i k)
    have hb : ∀ j, ‖F j‖≤Q*((1+d i j)^2)⁻¹ := by
      intro j
      dsimp [F]
      rw [norm_mul]
      calc
        _ ≤ (A*(1+d i j)^p*Real.exp (-c*d i j))*
            (H^n*Real.exp (-(c/2)*d j k)) :=
          mul_le_mul (hK n i j) (ih j k) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hA (pow_nonneg (by linarith [d_nonneg i j]) _)) (Real.exp_nonneg _))
        _ = (A*H^n)*((1+d i j)^p*Real.exp (-c*d i j)*Real.exp (-(c/2)*d j k)) := by ring
        _ ≤ (A*H^n)*(C (c/2) p*((1+d i j)^2)⁻¹*Real.exp (-(c/2)*d i k)) :=
          mul_le_mul_of_nonneg_left (exp_split_bound c hc p i j k) (by positivity)
        _ = _ := by dsimp [Q]; ring
    have hg : Summable (fun j : ℤ => Q*((1+d i j)^2)⁻¹) :=
      (shifted_envelope_summable i).mul_left Q
    have hs : HasSum (fun j : ℤ => Q*((1+d i j)^2)⁻¹) (Q*Z2) := by
      have hh := hg.hasSum
      rw [tsum_mul_left,shifted_envelope_sum] at hh
      exact hh
    change ‖∑' j, F j‖ ≤ H^(n+1)*Real.exp (-(c/2)*d i k)
    calc
      _ ≤ Q*Z2 := tsum_of_norm_bounded hs hb
      _ = _ := by dsimp [Q,H]; rw [pow_succ]; ring

theorem ordered_chain_summable (K : ℕ → ℤ → ℤ → ℂ) (c A : ℝ)
    (hc : 0<c) (hA : 0≤A) (p : ℕ)
    (hK : ∀ n i j, ‖K n i j‖ ≤ A*(1+d i j)^p*Real.exp (-c*d i j))
    (n : ℕ) (i k : ℤ) :
    Summable (fun j : ℤ => ‖K n i j*orderedChain K n j k‖) := by
  let H : ℝ := A*C (c/2) p*Z2
  have hC : 0≤C (c/2) p := by unfold C; positivity
  have hH : 0≤H := mul_nonneg (mul_nonneg hA hC) Z2_nonneg
  let Q : ℝ := A*C (c/2) p*H^n*Real.exp (-(c/2)*d i k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((shifted_envelope_summable i).mul_left Q)
  intro j
  rw [norm_mul]
  calc
    _ ≤ (A*(1+d i j)^p*Real.exp (-c*d i j))*
        (H^n*Real.exp (-(c/2)*d j k)) :=
      mul_le_mul (hK n i j) (ordered_chain_bound K c A hc hA p hK n j k)
        (norm_nonneg _) (mul_nonneg (mul_nonneg hA (pow_nonneg (by linarith [d_nonneg i j]) _)) (Real.exp_nonneg _))
    _ = (A*H^n)*((1+d i j)^p*Real.exp (-c*d i j)*Real.exp (-(c/2)*d j k)) := by ring
    _ ≤ (A*H^n)*(C (c/2) p*((1+d i j)^2)⁻¹*Real.exp (-(c/2)*d i k)) :=
      mul_le_mul_of_nonneg_left (exp_split_bound c hc p i j k) (by positivity)
    _ = _ := by dsimp [Q]; ring

end UniformLanczos.ComplexResolventChain20261202
#print axioms UniformLanczos.ComplexResolventChain20261202.ordered_chain_bound
#print axioms UniformLanczos.ComplexResolventChain20261202.ordered_chain_summable
