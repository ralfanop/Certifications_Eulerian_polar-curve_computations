import UniformLanczos.Theorem516ExplicitWalksContract
import UniformLanczos.Theorem516CommonContour20261206

set_option maxHeartbeats 6000000
noncomputable section
open Set Finset MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualFourierCauchy20261205 UniformLanczos.Theorem516ExplicitWalksContract
open UniformLanczos.Theorem516CommonContour20261206 UniformLanczos.ActualFrozenHolomorphicDomain20261208
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
namespace UniformLanczos.M12CanonicalScalarAllOrders

theorem canonical_scalar_remainder (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ)
    (hγ : AdmissibleAt f γ b N a) (hb : 0 ≤ b 0 a) (hb' : b 0 a < 1/4)
    (hreal : ∀ k<N, ∀ x∈Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (k : ℕ) (hk : k < N) (θ : ℝ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ 1 =
      (canonicalF k (2*b 0 a*Real.cos θ):ℂ) +
        contourNorm * (∫ t in (0:ℝ)..1,
          dslope (f k) (symbol (b 0 a) θ) (γ a t)*deriv (γ a) t) := by
  have hy : 2*b 0 a*Real.cos θ ∈ Icc (-2*b 0 a) (2*b 0 a) := by
    simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) θ hb le_rfl
  have hy' : 2*b 0 a*Real.cos θ ∈ Ioo (-(1/2):ℝ) (1/2) := by
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hγ
  let y : ℝ := 2*b 0 a*Real.cos θ
  let w : ℂ := (y:ℂ)
  have hw : w ∈ U := hband y hy
  have hd := walks_cauchy_regular_part U hU (f k) (hf k hk) w hw
  have hcanonical : f k w = (canonicalF k y:ℂ) :=
    hreal k hk y hy'
  have hidx := hindex y hy
  have hmap : MapsTo (γ a) (Set.Icc (0:ℝ) 1) U :=
    fun t ht => (hpath t ht).1
  have hreg : ContinuousOn (fun t => dslope (f k) w (γ a t) *
      deriv (γ a) t) (Set.Icc (0:ℝ) 1) :=
    (hd.continuousOn.comp hcont hmap).mul
      (hcd.continuous_deriv (by norm_num)).continuousOn
  have hi : IntervalIntegrable (fun t => dslope (f k) w (γ a t) *
      deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hreg
  have hj : IntervalIntegrable (fun t => f k w *
      ((γ a t-w)⁻¹*deriv (γ a) t)) volume 0 1 :=
    hidx.1.const_mul _
  have he : (∫ t in (0:ℝ)..1, (f k (γ a t)/(γ a t-w))*deriv (γ a) t) =
      ∫ t in (0:ℝ)..1, f k w*((γ a t-w)⁻¹*deriv (γ a) t) +
        dslope (f k) w (γ a t)*deriv (γ a) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hn : γ a t ≠ w := (hpath t ht').2 y hy
    change (f k (γ a t)/(γ a t-w))*deriv (γ a) t =
      f k w*((γ a t-w)⁻¹*deriv (γ a) t) +
        dslope (f k) w (γ a t)*deriv (γ a) t
    rw [dslope_of_ne (f k) hn]
    simp only [slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv]
    ring
  unfold scalarCauchy
  simp only [pow_one]
  change contourNorm * (∫ t in (0:ℝ)..1,
    (f k (γ a t)/(γ a t-w))*deriv (γ a) t) =
      (canonicalF k y:ℂ) + contourNorm * (∫ t in (0:ℝ)..1,
        dslope (f k) w (γ a t)*deriv (γ a) t)
  rw [he, intervalIntegral.integral_add hj hi, intervalIntegral.integral_const_mul]
  have hnorm : contourNorm * (∫ t in (0:ℝ)..1,
      (γ a t-w)⁻¹*deriv (γ a) t) = 1 := hidx.2
  rw [mul_add, mul_left_comm contourNorm (f k w), hnorm, mul_one, hcanonical]

theorem canonical_scalar_one (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ)
    (hγ : AdmissibleAt f γ b N a) (hb : 0 ≤ b 0 a) (hb' : b 0 a < 1/4)
    (hreal : ∀ k<N, ∀ x∈Ioo (-(1/2):ℝ) (1/2), f k (x:ℂ)=(canonicalF k x:ℂ))
    (k : ℕ) (hk : k<N) (θ : ℝ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ 1 =
      (canonicalF k (2*b 0 a*Real.cos θ):ℂ) := by
  rw [canonical_scalar_remainder b f γ N a hγ hb hb' hreal k hk θ]
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ := hγ
  have hy : 2*b 0 a*Real.cos θ ∈ Icc (-2*b 0 a) (2*b 0 a) := by
    simpa only [neg_mul] using symbol_in_band (b 0 a) (2*b 0 a) θ hb le_rfl
  have hw : symbol (b 0 a) θ ∈ U := hband _ hy
  have hd := walks_cauchy_regular_part U hU (f k) (hf k hk) _ hw
  have hzero := walks_closed_regular_integral U hU hconv _ hd (γ a)
    hcd hclose (fun t ht => (hpath t ht).1)
  rw [hzero,mul_zero,add_zero]

end UniformLanczos.M12CanonicalScalarAllOrders
#print axioms UniformLanczos.M12CanonicalScalarAllOrders.canonical_scalar_remainder
#print axioms UniformLanczos.M12CanonicalScalarAllOrders.canonical_scalar_one
