import UniformLanczos.ActualTailAbsorption20261129
import UniformLanczos.Rate514ActualIntegralResidual

noncomputable section
open Set MeasureTheory
open EulerianBridge.Saddle
open UniformLanczos.Lemma513SupportUniform
open UniformLanczos.ActualTailAbsorption20261129
open UniformLanczos.Rate514ActualIntegralResidual
namespace UniformLanczos.ActualUniformResidual20261129

/-- Actual integral residual, uniformly in the proportional index.
The orthogonal normalization, first exponential tail and Legendre
endpoint estimates are explicit inputs; the interior error, second tail,
and inverse-power residual estimate are conclusions. -/
theorem uniform_actual_integral_residual {t₁ t₂ s c Cf : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : t₁ ≤ t₂) (hs : 0 < s) (hsb : s < 1/2)
    (hc : 0 < c) (hCf : 0 ≤ Cf) (L : ℕ)
    (p : ℕ → ℕ → ℝ → ℝ) (hp : ∀ M k, Continuous (p M k))
    (hnorm : ∀ M k : ℕ, 4 ≤ M → ∫ x, (p M k x)^2*gM M x = 1)
    (hFirst : ∀ M k : ℕ, L ≤ M → (k:ℝ)/(M:ℝ) ∈ Icc (t₁/4) t₂ →
      tailMass M (p M k) s ≤ Real.exp (-c*(M:ℝ)))
    (hLeg : ∀ M k : ℕ, ∀ x : ℝ, s < x →
      (p M k x)^2 ≤ ((k:ℝ)+1)^2/(x-s) * ∫ y in s..x, (p M k y)^2)
    (hLegNeg : ∀ M k : ℕ, ∀ x : ℝ, s < x →
      (p M k (-x))^2 ≤ ((k:ℝ)+1)^2/(x-s) * ∫ y in s..x, (p M k (-y))^2)
    (f : ℝ → ℝ) (hf : Continuous f) (hfb : ∀ x, |f x| ≤ Cf)
    (hIp : ∀ x ∈ Icc (-((s+1/2)/2)) ((s+1/2)/2), f x = UL.Ip x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ M k : ℕ, N ≤ M →
      (k:ℝ)/(M:ℝ) ∈ Icc t₁ t₂ →
      |actualResidual M f (p M k) (p M (k-1))| ≤ C/(M:ℝ) := by
  let r : ℝ := (s+1/2)/2
  have hsr : s < r := by dsimp [r]; linarith
  have hr : 0 < r := hs.trans hsr
  have hrb : r < 1/2 := by dsimp [r]; linarith
  -- Reuse the actual uniform-scale theorem, keeping the explicit radius
  -- of the preceding two-tail construction.
  obtain ⟨N,hNL,hN4,hN⟩ := uniform_scale_previous (t₂ := t₂)
    (show 0 < t₁/2 by positivity) hsr L
  obtain ⟨N',hN'L,hN'4,hN'⟩ := uniform_scale_previous (t₂ := t₂)
    ht₁ hsr N
  obtain ⟨A,hA,N'',hA'⟩ := actual_interior_uniform f hr hrb hIp
  let T : ℝ := 1/c
  let V : ℝ := 2*(t₂+1)^2*(Nat.factorial 3:ℝ)/c^3
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨A+Cf*T+V,by positivity,max N' N'',?_⟩
  intro M k hM hk
  have hM' : N' ≤ M := le_trans (le_max_left _ _) hM
  have hM4 : 4 ≤ M := hN'4.trans hM'
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMN : N ≤ M := hN'L.trans hM'
  obtain ⟨_,hk',hprev⟩ := hN' M k hM' hk
  obtain ⟨hscale,hk'',hkprev⟩ := hN M k hMN hk'
  obtain ⟨_,hprev',_⟩ := hN M (k-1) hMN hprev
  have hF := hFirst M k (hNL.trans hMN) (by
    exact ⟨by linarith [hk''.1], hk''.2⟩)
  have hFp := hFirst M (k-1) (hNL.trans hMN) (by
    exact ⟨by linarith [hkprev.1], hkprev.2⟩)
  have hprevF := hFirst M (k-1) (hNL.trans hMN) (by
    exact ⟨by linarith [hprev'.1], hprev'.2⟩)
  have hco : (((k-1:ℕ):ℝ)+1)^2 ≤ ((k:ℝ)+1)^2 := by
    have hle : ((k-1:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k 1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hlegp : ∀ x ∈ Icc r (1/2), (p M (k-1) x)^2 ≤
      ((k:ℝ)+1)^2/(x-s)*∫ y in s..x, (p M (k-1) y)^2 := by
    intro x hx
    have hh := hsr.trans_le hx.1
    exact (hLeg M (k-1) x hh).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hco (sub_nonneg.mpr hh.le))
      (intervalIntegral.integral_nonneg hh.le (fun y _ => sq_nonneg _)))
  have hlegn : ∀ x ∈ Icc r (1/2), (p M (k-1) (-x))^2 ≤
      ((k:ℝ)+1)^2/(x-s)*∫ y in s..x, (p M (k-1) (-y))^2 := by
    intro x hx
    have hh := hsr.trans_le hx.1
    exact (hLegNeg M (k-1) x hh).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hco (sub_nonneg.mpr hh.le))
      (intervalIntegral.integral_nonneg hh.le (fun y _ => sq_nonneg _)))
  have htail := global_weighted_tail M k hM4 (p M k) (p M (k-1))
    hs hsr hrb hscale (hp M k) (hp M (k-1))
    (fun x hx => hLeg M k x (hsr.trans_le hx.1)) hlegp
    (fun x hx => hLegNeg M k x (hsr.trans_le hx.1)) hlegn hF hFp
  have hExp : Real.exp (-c*(M:ℝ)) ≤ T/(M:ℝ) := by
    dsimp [T]
    simpa only [neg_mul,pow_one,Nat.factorial_one,Nat.cast_one,div_div] using
      exp_inverse_power c (M:ℝ) hc hm 1
  have h1 := (tailMass_mono M hM4 (p M k) (hp M k) hsr.le).trans (hF.trans hExp)
  have h2 := (tailMass_mono M hM4 (p M (k-1)) (hp M (k-1)) hsr.le).trans (hprevF.trans hExp)
  have h3 : weightedTail M (p M k) (p M (k-1)) r ≤ V/(M:ℝ) := by
    apply htail.trans
    have hh := uniform_tail_polynomial_factor c t₂ hc (by linarith) M k 1 (by omega) hk.2
    simpa only [V,neg_mul,pow_one] using hh
  have hR := actual_integral_residual_bound M hM4 f (p M k) (p M (k-1))
    hf (hp M k) (hp M (k-1)) hA hCf (hnorm M k hM4) (hnorm M (k-1) hM4)
    (hA' M (le_trans (le_max_right _ _) hM)) hfb h1 h2 h3
  calc
    _ ≤ A/(M:ℝ)+Cf*(T/(M:ℝ))+V/(M:ℝ) := hR
    _ = (A+Cf*T+V)/(M:ℝ) := by ring

end UniformLanczos.ActualUniformResidual20261129
#print axioms UniformLanczos.ActualUniformResidual20261129.uniform_actual_integral_residual
