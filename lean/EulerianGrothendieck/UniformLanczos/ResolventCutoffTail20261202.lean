import UniformLanczos.ComplexResolventChain20261202

noncomputable section
open Set
open UniformLanczos.Rate514
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ResolventCutoffTail20261202

/-- Explicit exponential smallness of the part of a polynomially
weighted resolvent envelope beyond a distance R. -/
theorem outside_envelope (c R : ℝ) (hc : 0<c) (p : ℕ) (i j : ℤ)
    (hR : R≤d i j) :
    (1+d i j)^p*Real.exp (-c*d i j) ≤
      C (c/2) p*Real.exp (-(c/2)*R)*((1+d i j)^2)⁻¹ := by
  have h := weighted_exp_bound (c/2) (d i j) (by positivity) (d_nonneg i j) p
  have he : Real.exp (-(c/2)*d i j)≤Real.exp (-(c/2)*R) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hR (by linarith)
  calc
    _ = ((1+d i j)^p*Real.exp (-(c/2)*d i j))*Real.exp (-(c/2)*d i j) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ (C (c/2) p*((1+d i j)^2)⁻¹)*Real.exp (-(c/2)*R) :=
      mul_le_mul h he (Real.exp_nonneg _) (by unfold C; positivity)
    _ = _ := by ring

/-- Absolute summability and an explicit cutoff bound for a genuine
complex kernel with a known uniform decay envelope. -/
theorem complex_cutoff_tail (K : ℤ → ℤ → ℂ) (c A R : ℝ)
    (hc : 0<c) (hA : 0≤A) (p : ℕ) (i : ℤ)
    (hK : ∀ j, ‖K i j‖≤A*(1+d i j)^p*Real.exp (-c*d i j)) :
    Summable (fun j : ℤ => if R≤d i j then ‖K i j‖ else 0) ∧
      ‖∑' j : ℤ, if R≤d i j then K i j else 0‖≤
        A*C (c/2) p*Real.exp (-(c/2)*R)*Z2 := by
  let Q := A*C (c/2) p*Real.exp (-(c/2)*R)
  have hQ : 0≤Q := by dsimp [Q,C]; positivity
  have hb : ∀ j : ℤ, (if R≤d i j then ‖K i j‖ else 0)≤Q*((1+d i j)^2)⁻¹ := by
    intro j
    split_ifs with hj
    · calc
        _ ≤ A*((1+d i j)^p*Real.exp (-c*d i j)) := by simpa only [mul_assoc] using hK j
        _ ≤ A*(C (c/2) p*Real.exp (-(c/2)*R)*((1+d i j)^2)⁻¹) :=
          mul_le_mul_of_nonneg_left (outside_envelope c R hc p i j hj) hA
        _ = _ := by dsimp [Q]; ring
    · positivity
  have hg := (shifted_envelope_summable i).mul_left Q
  have hs : HasSum (fun j : ℤ => Q*((1+d i j)^2)⁻¹) (Q*Z2) := by
    have hh := hg.hasSum
    rw [tsum_mul_left,shifted_envelope_sum] at hh
    exact hh
  refine ⟨Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) hb hg,?_⟩
  exact tsum_of_norm_bounded hs (fun j => by
    by_cases hj : R≤d i j <;> simpa [hj] using hb j)

end UniformLanczos.ResolventCutoffTail20261202
#print axioms UniformLanczos.ResolventCutoffTail20261202.outside_envelope
#print axioms UniformLanczos.ResolventCutoffTail20261202.complex_cutoff_tail
