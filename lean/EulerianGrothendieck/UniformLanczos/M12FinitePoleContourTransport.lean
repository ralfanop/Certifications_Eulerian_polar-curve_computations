import UniformLanczos.M12CanonicalMultiplierPath
import UniformLanczos.M12SecondJetAllCanonicalOrders

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12CanonicalMultiplierPath
open UniformLanczos.M12SecondJetAllCanonicalOrders
namespace UniformLanczos.M12FinitePoleContourTransport


/-- A finite rational Fourier representation of a kernel suffices for
path transport; no equality of global holomorphic extensions is assumed. -/
theorem finite_pole_contour_transport (b : Profiles) (f g : ℕ → ℂ → ℂ)
    (γ η : ℝ → ℝ → ℂ) (N k : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hk : k<N) (hγ : AdmissibleAt f γ b N a) (hη : AdmissibleAt g η b N a)
    (hreal : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (hreal' : ∀ k<N, ∀ x∈Set.Ioo (-(1/2):ℝ) (1/2), g k (x:ℂ)=(canonicalF k x:ℂ))
    (L : ℕ) (p : ℕ → ℕ) (w : ℕ → ℝ → ℂ)
    (hw : ∀ n, Continuous (w n)) (H : ℂ → ℂ)
    (hf : ∀ v∈uIcc (0:ℝ) 1, H (γ a v) =
      ∑ n∈range L, multiplierEntry (b 0 a) (p n+1) (w n) (γ a v))
    (hg : ∀ v∈uIcc (0:ℝ) 1, H (η a v) =
      ∑ n∈range L, multiplierEntry (b 0 a) (p n+1) (w n) (η a v)) :
    contourApply (f k) (γ a) H = contourApply (g k) (η a) H := by
  have hx (F : ℕ → ℂ → ℂ) (δ : ℝ → ℝ → ℂ) (hδ : AdmissibleAt F δ b N a)
      (hH : ∀ v∈uIcc (0:ℝ) 1, H (δ a v) =
        ∑ n∈range L, multiplierEntry (b 0 a) (p n+1) (w n) (δ a v)) :
      contourApply (F k) (δ a) H =
        ∑ n∈range L, contourApply (F k) (δ a) (multiplierEntry (b 0 a) (p n+1) (w n)) := by
    let G : ℕ → ℝ → ℂ := fun n v => contourNorm*
      (F k (δ a v)*multiplierEntry (b 0 a) (p n+1) (w n) (δ a v)*deriv (δ a) v)
    have hi (n : ℕ) (hn : n∈range L) : IntervalIntegrable (G n) volume 0 1 :=
      canonical_outer_integrable b F δ N a hb hδ k hk (p n+1) (w n) (hw n)
    have he : contourApply (F k) (δ a) H = ∫ v in (0:ℝ)..1, ∑ n∈range L, G n v := by
      unfold contourApply
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only [G]
      rw [hH v hv]
      simp only [Finset.mul_sum,Finset.sum_mul]
    rw [he,intervalIntegral.integral_finset_sum hi]
    apply Finset.sum_congr rfl
    intro n hn
    unfold G contourApply
    rw [intervalIntegral.integral_const_mul]
  rw [hx f γ hγ hf,hx g η hη hg]
  apply Finset.sum_congr rfl
  intro n hn
  exact canonical_multiplier_path b f g γ η N k a hb hk hγ hη hreal hreal' (p n) (w n) (hw n)

end UniformLanczos.M12FinitePoleContourTransport
#print axioms UniformLanczos.M12FinitePoleContourTransport.finite_pole_contour_transport
