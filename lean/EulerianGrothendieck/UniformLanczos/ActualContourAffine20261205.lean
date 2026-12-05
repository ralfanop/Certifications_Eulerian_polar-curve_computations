import UniformLanczos.ActualAffineResponse20261205

noncomputable section
open Complex Finset Set MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualAffineResponse20261205
namespace UniformLanczos.ActualContourAffine20261205

def contourIntegrand (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (b : Profiles) (α : ℝ) (q : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ range (q+1), f k (γ α t) *
    resolventJet b α (γ α t) (q-k) 0 (-1)) * deriv (γ α) t

def responseContour (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (a α : ℝ) : ℂ :=
  (2*(Real.pi:ℂ)*I)⁻¹ * ∫ t in (0:ℝ)..1,
    f 0 (γ α t) * shiftResponse a (γ α t) 0 (-1) * deriv (γ α) t

/-- Only the zero-index potential coefficient contributes to the
variation of the top-order contour coefficient. -/
theorem contour_integrand_top_difference (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (b c : Profiles) (α : ℝ) (n : ℕ) (t : ℝ)
    (h : ∀ k < n+1, b k = c k)
    (hb : Summable (topTerm b α (γ α t) (n+1) 0 (-1)))
    (hc : Summable (topTerm c α (γ α t) (n+1) 0 (-1))) :
    contourIntegrand f γ b α (n+1) t -
      contourIntegrand f γ c α (n+1) t =
      ((b (n+1) α-c (n+1) α : ℝ):ℂ) *
        (f 0 (γ α t) * shiftResponse (b 0 α) (γ α t) 0 (-1) *
          deriv (γ α) t) := by
  unfold contourIntegrand
  rw [← sub_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, ← mul_sub, resolvent_top_affine b c α (γ α t) n 0 (-1) h hb hc]
    ring
  · intro k hk hk0
    have hlt : n+1-k < n+1 := by omega
    rw [resolvent_prefix b c α (γ α t) (n+1-k)
      (fun l hl => h l (hl.trans_lt hlt)), sub_self]
  · intro hh
    exact (hh (mem_range.mpr (by omega))).elim

/-- Transport the certified top-order jet identity through the
literal parametrized contour. All analytic integrability hypotheses
are explicit, to be supplied by contour localization. -/
theorem contour_top_difference (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (b c : Profiles) (α : ℝ) (n : ℕ)
    (h : ∀ k < n+1, b k = c k)
    (hb : ∀ t ∈ uIcc (0:ℝ) 1, Summable (topTerm b α (γ α t) (n+1) 0 (-1)))
    (hc : ∀ t ∈ uIcc (0:ℝ) 1, Summable (topTerm c α (γ α t) (n+1) 0 (-1)))
    (hi : IntervalIntegrable (contourIntegrand f γ b α (n+1)) volume 0 1)
    (hj : IntervalIntegrable (contourIntegrand f γ c α (n+1)) volume 0 1) :
    contourG f γ b α (n+1) - contourG f γ c α (n+1) =
      ((b (n+1) α-c (n+1) α : ℝ):ℂ) * responseContour f γ (b 0 α) α := by
  change (2*(Real.pi:ℂ)*I)⁻¹ * (∫ t in (0:ℝ)..1, contourIntegrand f γ b α (n+1) t) -
    (2*(Real.pi:ℂ)*I)⁻¹ * (∫ t in (0:ℝ)..1, contourIntegrand f γ c α (n+1) t) = _
  rw [← mul_sub, ← intervalIntegral.integral_sub hi hj]
  have he : (∫ t in (0:ℝ)..1, contourIntegrand f γ b α (n+1) t -
        contourIntegrand f γ c α (n+1) t) =
      ∫ t in (0:ℝ)..1, ((b (n+1) α-c (n+1) α : ℝ):ℂ) *
        (f 0 (γ α t) * shiftResponse (b 0 α) (γ α t) 0 (-1) * deriv (γ α) t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact contour_integrand_top_difference f γ b c α n t h (hb t ht) (hc t ht)
  rw [he, intervalIntegral.integral_const_mul]
  unfold responseContour
  ring

theorem actualG_top_difference (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (b c : Profiles) (α : ℝ) (n : ℕ)
    (h : ∀ k < n+1, b k = c k)
    (hb : ∀ t ∈ uIcc (0:ℝ) 1, Summable (topTerm b α (γ α t) (n+1) 0 (-1)))
    (hc : ∀ t ∈ uIcc (0:ℝ) 1, Summable (topTerm c α (γ α t) (n+1) 0 (-1)))
    (hi : IntervalIntegrable (contourIntegrand f γ b α (n+1)) volume 0 1)
    (hj : IntervalIntegrable (contourIntegrand f γ c α (n+1)) volume 0 1) :
    actualG f γ b α (n+1) - actualG f γ c α (n+1) =
      (b (n+1) α-c (n+1) α) * (responseContour f γ (b 0 α) α).re := by
  have he := congrArg Complex.re (contour_top_difference f γ b c α n h hb hc hi hj)
  simpa only [actualG, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using he

/-- The analytic contour identifications, once supplied, remove the
abstract affine-response hypothesis in the existing cancellation lemma. -/
theorem actual_profile_cancellation (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (α : ℝ) (n : ℕ) (hα : 0 < α)
    (hb : ∀ t ∈ uIcc (0:ℝ) 1,
      Summable (topTerm (actualProfile f γ) α (γ α t) (n+1) 0 (-1)))
    (hc : ∀ t ∈ uIcc (0:ℝ) 1,
      Summable (topTerm (withoutTop (actualProfile f γ) (n+1)) α (γ α t) (n+1) 0 (-1)))
    (hi : IntervalIntegrable (contourIntegrand f γ (actualProfile f γ) α (n+1)) volume 0 1)
    (hj : IntervalIntegrable
      (contourIntegrand f γ (withoutTop (actualProfile f γ) (n+1)) α (n+1)) volume 0 1)
    (h0 : actualG f γ (actualProfile f γ) α 0 = quarterResponse (actualProfile f γ 0 α))
    (h1 : (responseContour f γ (actualProfile f γ 0 α) α).re =
      deriv quarterResponse (actualProfile f γ 0 α)) :
    actualProfile f γ 0 α * actualG f γ (actualProfile f γ) α (n+1) +
      (∑ k ∈ range n, actualProfile f γ (k+1) α *
        actualG f γ (actualProfile f γ) α (n-k)) +
      actualProfile f γ (n+1) α * actualG f γ (actualProfile f γ) α 0 = 0 := by
  let b := actualProfile f γ
  have hl : b 0 α = leading α := by
    change profile (actualG f γ) 0 α = _
    rw [profile_zero]
  have hpos : 0 < b 0 α := by rw [hl]; exact leading_positive hα
  have hlt : 2*b 0 α < 1/2 := by
    rw [hl]
    unfold leading
    linarith [(UniformLanczos.Profile.ξ_spec hα).1.2]
  have hd : deriv UniformLanczos.Profile.H (2*b 0 α) ≠ 0 :=
    (UniformLanczos.ActualProfilePhiDerivative20261204.phi_derivative_positive
      (by linarith : 0 < 2*b 0 α) hlt).ne'
  have hp : ∀ k < n+1, b k = withoutTop b (n+1) k := by
    intro k hk
    simp [withoutTop, ne_of_lt hk]
  have ht := actualG_top_difference f γ b (withoutTop b (n+1)) α n hp hb hc hi hj
  have hz : withoutTop b (n+1) (n+1) α = 0 := by simp [withoutTop]
  rw [hz, sub_zero, h1] at ht
  apply coefficient_cancellation (actualG f γ)
    (fun p q a j h => congrArg Complex.re (contour_prefix f γ p q a j h)) n α hd
  change b 0 α * (actualG f γ b α (n+1) - actualG f γ (withoutTop b (n+1)) α (n+1)) +
    b (n+1) α * actualG f γ b α 0 = _
  rw [ht, h0]
  have hs := quarter_response_slope hpos hlt
  calc
    _ = (quarterResponse (b 0 α) + b 0 α * deriv quarterResponse (b 0 α)) * b (n+1) α := by ring
    _ = _ := by rw [hs]; rfl

end UniformLanczos.ActualContourAffine20261205
#print axioms UniformLanczos.ActualContourAffine20261205.contour_integrand_top_difference
#print axioms UniformLanczos.ActualContourAffine20261205.contour_top_difference
#print axioms UniformLanczos.ActualContourAffine20261205.actualG_top_difference
#print axioms UniformLanczos.ActualContourAffine20261205.actual_profile_cancellation
