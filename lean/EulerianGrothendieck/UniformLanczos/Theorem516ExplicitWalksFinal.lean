import UniformLanczos.Theorem516ExplicitWalksContract

set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516ExplicitWalksContract
open UniformLanczos.ActualFourierCauchy20261205
namespace UniformLanczos.Theorem516ExplicitWalksFinal

/-- Real projection of the exact reduced complex moment mass.
The coefficients are real, so the projection commutes with each
of its four moments. -/
theorem euler_mass_real (x c p v : ℝ) (hx : x ≠ 0)
    (M : ℕ → ℕ → ℂ) :
    (walksSecondEulerMass (x:ℂ) (c:ℂ) (p:ℂ) (v:ℂ) M).re =
      c^2*( (M 1 2).re/2+x*(M 2 3).re/4)+
      v*(x^2*(M 2 3).re+x*(M 1 2).re-(M 0 1).re)/12+
      p^2*(x^2*(M 3 4).re+2*x*(M 2 3).re-(M 1 2).re+(M 0 1).re/x)/48 := by
  have hc : walksSecondEulerMass (x:ℂ) (c:ℂ) (p:ℂ) (v:ℂ) M =
      ((c^2/2+v*x/12-p^2/48:ℝ):ℂ)*M 1 2+
      ((c^2*x/4+v*x^2/12+p^2*2*x/48:ℝ):ℂ)*M 2 3+
      ((p^2*x^2/48:ℝ):ℂ)*M 3 4+
      ((-v/12+p^2/(48*x):ℝ):ℂ)*M 0 1 := by
    unfold walksSecondEulerMass
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx]
    <;> ring
  rw [hc]
  simp only [Complex.add_re,Complex.re_ofReal_mul]
  ring

/-- The first canonical correction contributes exactly the derivative
of Phi_1 with the normalization in the revised manuscript. -/
theorem first_correction_mass (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    b 0 a*(contourApply (f 1) (γ a)
      (fun z => resolventJet b a z 1 0 (-1))).re+
      b 1 a*(contourApply (f 1) (γ a)
        (fun z => frozenKernel (b 0 a) z 0 (-1))).re =
      2*deriv (phi 1) (2*b 0 a)*b 1 a := by
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hx := walks_scale_actual b f γ hp a ha U hband
  have hcan := hp.2.2.1 1 (by omega)
  have hd := (walks_phi_derivative_moments U hU hconv (f 1)
    (hf 1 (by omega)).differentiableOn 1 hcan (b 0 a) hx).1
  have h0 : (contourApply (f 1) (γ a)
      (fun z => frozenKernel (b 0 a) z 0 (-1))).re =
      walksRealMoment (f 1) 0 1 (b 0 a)/2 := by
    rw [walks_frozen_canonical b f γ hp a ha 1 (by omega),
      walks_canonical_fourier_real b f γ hp a ha 1 (by omega)]
    exact (walks_real_response_canonical U hU hconv (f 1)
      (hf 1 (by omega)).differentiableOn 1 hcan (b 0 a) hx).symm
  have h1 := walks_first_contour_moment b f γ hp a ha 1 (by omega)
  have he : (contourApply (f 1) (γ a)
      (fun z => resolventJet b a z 1 0 (-1))).re =
      b 1 a*walksRealMoment (f 1) 1 2 (b 0 a)/2 := by
    rw [h1]
    have hr : (b 1 a:ℂ)*walksMoment (b 0 a) (f 1) 1 2/2 =
        ((b 1 a/2:ℝ):ℂ)*walksMoment (b 0 a) (f 1) 1 2 := by
      push_cast
      ring
    rw [hr,Complex.re_ofReal_mul]
    unfold walksRealMoment
    ring
  rw [h0,he,hd]
  ring

/-- Actual leading holomorphic response and the exterior affine
factor reduce to the manuscript's H'' term and its two spatial
Euler differential operators. -/
theorem leading_correction_mass (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    b 0 a*(contourApply (f 0) (γ a)
      (fun z => resolventJet (withoutTop b 2) a z 2 0 (-1))).re+
      b 1 a*(contourApply (f 0) (γ a)
        (fun z => resolventJet b a z 1 0 (-1))).re =
      2*iteratedDeriv 2 UniformLanczos.Profile.H (2*b 0 a)*(b 1 a)^2+
        spatialSecond b a := by
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hx := walks_scale_actual b f γ hp a ha U hband
  have hb := (walks_actual_band b f γ hp a ha).1.ne'
  have hcan := hp.2.2.1 0 (by omega)
  have hg := (hf 0 (by omega)).differentiableOn
  obtain ⟨h0,h1,h2,h3⟩ := walks_euler_response_moments U hU hconv (f 0)
    hg hcan (b 0 a) hx
  have hH := (walks_phi_derivative_moments U hU hconv (f 0)
    hg 0 hcan (b 0 a) hx).2
  rw [walks_phi_zero_H] at hH
  have hm := congrArg Complex.re (walks_second_contour_moment_mass b f γ hp a ha)
  simp only [Complex.add_re,Complex.re_ofReal_mul] at hm
  rw [hm,euler_mass_real _ _ _ _ hb]
  unfold spatialSecond
  dsimp only
  rw [hH,h3,h2,h1,h0]
  unfold walksRealMoment
  field_simp [hb]
  <;> ring

/-- Both literal contour coefficients of the actual recursive
profile are identified with the displayed numerators. -/
theorem contour_identification (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) :
    ContourIdentification b f γ := by
  intro a ha
  refine ⟨walks_first_identification b f γ hp a ha,?_⟩
  rw [walks_second_frozen_removed b f γ hp a ha]
  have h0 := leading_correction_mass b f γ hp a ha
  have h1 := first_correction_mass b f γ hp a ha
  unfold numeratorTwo
  linarith only [h0,h1]

/-- Exact acceptance theorem; the existing ProfileConditions are
the sole hypothesis. The actual contour identification is part of
the conclusion, not assumed. -/
theorem explicit_walk_coefficients :
    UniformLanczos.Theorem516ExplicitWalksContract.FinalStatement := by
  intro b f γ hp
  have hc := contour_identification b f γ hp
  exact ⟨hc,recursion_to_explicit b f γ hp hc⟩

end UniformLanczos.Theorem516ExplicitWalksFinal
#print axioms UniformLanczos.Theorem516ExplicitWalksFinal.euler_mass_real
#print axioms UniformLanczos.Theorem516ExplicitWalksFinal.first_correction_mass
#print axioms UniformLanczos.Theorem516ExplicitWalksFinal.leading_correction_mass
#print axioms UniformLanczos.Theorem516ExplicitWalksFinal.contour_identification
#print axioms UniformLanczos.Theorem516ExplicitWalksFinal.explicit_walk_coefficients
