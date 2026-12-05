import UniformLanczos.ActualContourAffine20261205

noncomputable section
open Complex Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualAffineResponse20261205
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ActualLocalizedAffine20261205

def bondMajorant (b : Profiles) (α : ℝ) (q : ℕ) : ℝ :=
  ∑ k ∈ range (q+1), |iteratedDeriv (q-k) (b k) α| / ((q-k).factorial:ℝ)

theorem bond_majorant_nonneg (b : Profiles) (α : ℝ) (q : ℕ) :
    0 ≤ bondMajorant b α q := by
  unfold bondMajorant
  positivity

/-- Apply the existing polynomial/exponential estimates to the
actual manuscript Taylor coefficients, not a translation-invariant array. -/
theorem actual_bond_polynomial_bound (b : Profiles) (α : ℝ) (q : ℕ) (m : ℤ) :
    |bondJet b α q m| ≤ bondMajorant b α q * (1+|(m:ℝ)|)^q := by
  unfold bondJet bondMajorant
  calc
    _ ≤ ∑ k ∈ range (q+1),
      |(m:ℝ)^(q-k)/((q-k).factorial:ℝ)*iteratedDeriv (q-k) (b k) α| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (range (q+1)) (fun k =>
            (m:ℝ)^(q-k)/((q-k).factorial:ℝ)*iteratedDeriv (q-k) (b k) α))
    _ ≤ ∑ k ∈ range (q+1),
      (|iteratedDeriv (q-k) (b k) α|/((q-k).factorial:ℝ))*(1+|(m:ℝ)|)^q := by
        apply Finset.sum_le_sum
        intro k hk
        have hf : 0 ≤ ((q-k).factorial:ℝ) := by positivity
        have hh : |(m:ℝ)|^(q-k) ≤ (1+|(m:ℝ)|)^q :=
          (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg (m:ℝ)]) (Nat.sub_le _ _))
        rw [abs_mul, abs_div, abs_pow, abs_of_nonneg hf]
        calc
          _ = (|iteratedDeriv (q-k) (b k) α|/((q-k).factorial:ℝ))*|(m:ℝ)|^(q-k) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [Finset.sum_mul]

theorem actual_shifted_bond_bound (b : Profiles) (α : ℝ) (q : ℕ) (m : ℤ) :
    |bondJet b α q (m+1)| ≤
      (bondMajorant b α q * 2^q) * (1+|(m:ℝ)|)^q := by
  have h : 1+|((m+1:ℤ):ℝ)| ≤ 2*(1+|(m:ℝ)|) := by
    push_cast
    have he := abs_add_le (m:ℝ) (1:ℝ)
    rw [abs_one] at he
    linarith [he, abs_nonneg (m:ℝ)]
  calc
    _ ≤ bondMajorant b α q * (1+|((m+1:ℤ):ℝ)|)^q :=
      actual_bond_polynomial_bound b α q (m+1)
    _ ≤ bondMajorant b α q * (2*(1+|(m:ℝ)|))^q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (bond_majorant_nonneg b α q)
    _ = _ := by rw [mul_pow]; ring

/-- In particular, the summability premises of the affine contour
transport follow from exponential localization of the literal frozen
kernel. No uniform smallness of the unbounded bond jet is required. -/
theorem actual_top_term_summable (b : Profiles) (α : ℝ) (z : ℂ)
    (q : ℕ) (j : ℤ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hK : ∀ i k : ℤ, ‖frozenKernel (b 0 α) z i k‖ ≤
      A*Real.exp (-c*d i k)) :
    Summable (topTerm b α z q 0 j) := by
  let B := bondMajorant b α q
  have hB : 0 ≤ B := bond_majorant_nonneg b α q
  let D : ℝ := A^2*B*(1+2^q)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU (i k : ℤ) : ‖frozenKernel (b 0 α) z i k‖ ≤ A := by
    have he : Real.exp (-c*d i k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (d_nonneg i k)])
    exact (hK i k).trans (by simpa using mul_le_mul_of_nonneg_left he hA)
  have hbound (m : ℤ) : ‖topTerm b α z q 0 j m‖ ≤
      D*((1+|(m:ℝ)|)^q*Real.exp (-c*|(m:ℝ)|)) := by
    have h0 : ‖frozenKernel (b 0 α) z 0 m‖ ≤ A*Real.exp (-c*|(m:ℝ)|) := by
      simpa only [d,Int.cast_zero,zero_sub,abs_neg] using hK 0 m
    have h1 : ‖(bondJet b α q m:ℂ)‖ ≤ B*(1+|(m:ℝ)|)^q := by
      simpa [B] using actual_bond_polynomial_bound b α q m
    have h2 : ‖(bondJet b α q (m+1):ℂ)‖ ≤ (B*2^q)*(1+|(m:ℝ)|)^q := by
      simpa [B] using actual_shifted_bond_bound b α q m
    unfold topTerm
    rw [norm_mul]
    calc
      _ ≤ ‖frozenKernel (b 0 α) z 0 m‖ *
        (‖(bondJet b α q m:ℂ)*frozenKernel (b 0 α) z (m-1) j‖ +
         ‖(bondJet b α q (m+1):ℂ)*frozenKernel (b 0 α) z (m+1) j‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (A*Real.exp (-c*|(m:ℝ)|)) *
        (B*(1+|(m:ℝ)|)^q*A+(B*2^q)*(1+|(m:ℝ)|)^q*A) := by
        simp only [norm_mul]
        apply mul_le_mul h0 _ (by positivity) (by positivity)
        exact add_le_add (mul_le_mul h1 (hU (m-1) j) (norm_nonneg _) (by positivity))
          (mul_le_mul h2 (hU (m+1) j) (norm_nonneg _) (by positivity))
      _ = _ := by dsimp [D]; ring
  have hs : Summable (fun m : ℤ => D*C c q*((1+d 0 m)^2)⁻¹) :=
    (shifted_envelope_summable 0).mul_left _
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro m
  calc
    _ ≤ D*((1+|(m:ℝ)|)^q*Real.exp (-c*|(m:ℝ)|)) := hbound m
    _ ≤ D*(C c q*((1+|(m:ℝ)|)^2)⁻¹) :=
      mul_le_mul_of_nonneg_left (weighted_exp_bound c _ hc (abs_nonneg _) q) hD
    _ = _ := by simp only [d,Int.cast_zero,zero_sub,abs_neg]; ring

end UniformLanczos.ActualLocalizedAffine20261205
#print axioms UniformLanczos.ActualLocalizedAffine20261205.bond_majorant_nonneg
#print axioms UniformLanczos.ActualLocalizedAffine20261205.actual_bond_polynomial_bound
#print axioms UniformLanczos.ActualLocalizedAffine20261205.actual_shifted_bond_bound
#print axioms UniformLanczos.ActualLocalizedAffine20261205.actual_top_term_summable
