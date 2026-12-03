import UniformLanczos.ActualFullFourierJet20261203
import UniformLanczos.ActualLogDerivativeJet20261203

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualFullFourierJet20261203
open EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
open EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
namespace EulerianBridge.Saddle.ActualNormalizedFourierJet20261203

theorem normalizer_positive (s : ℝ) : 0<normalizer s :=
  Real.sqrt_pos.mpr (div_pos (by positivity) (κ_two_pos s))

theorem normalizer_inverse_bound {σ : ℝ} (hσ : 0≤σ) :
    ∃ A : ℝ, 0≤A ∧ ∀ s : ℝ, |s|≤σ → (normalizer s)⁻¹≤A := by
  have hn : Continuous normalizer := by
    unfold normalizer
    exact (continuous_const.div (continuous_κ 2) (fun s => (κ_two_pos s).ne')).sqrt
  have hi : Continuous (fun s => (normalizer s)⁻¹) :=
    hn.inv₀ (fun s => (normalizer_positive s).ne')
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=-σ) (b:=σ)).exists_bound_of_continuousOn hi.continuousOn
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro s hs
  have h := hA s (abs_le.mp hs)
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (normalizer_positive s).le)] at h
  exact h.trans (le_abs_self _)

theorem denominator_eval_even_jet (s : ℝ) (N : ℕ) (e : ℂ) :
    normalizedJet s (2*N+1) (2*N+2) 0 (2*N+2) e =
      (denominatorJet s N).eval (e^2) := by
  have h := even_jet s (2*N+1) (2*N+2) (N+1) e
  rw [show 2*(N+1)=2*N+2 by omega] at h
  rw [h]
  simp [denominatorJet,Polynomial.eval_finset_sum]

theorem numerator_eval_odd_jet (s : ℝ) (N : ℕ) (e : ℂ) :
    normalizedJet s (2*N+1) (2*N+2) 1 (2*N+2) e =
      e*(numeratorJet s N).eval (e^2) := by
  have h := odd_jet s (2*N+1) (2*N+2) (N+1) e
  rw [show 2*(N+1)=2*N+2 by omega] at h
  rw [h]
  simp [numeratorJet,Polynomial.eval_finset_sum]

/-- The normalized even and odd Fourier moments both have a uniform
error of order h^N, with h=epsilon^2, and no remainder premise. -/
theorem normalized_fourier_jet_uniform {σ : ℝ} (hσ : 0≤σ) (N : ℕ) :
    ∃ C₀ C₁ : ℝ, 0≤C₀ ∧ 0≤C₁ ∧ ∀ (s e : ℝ) (M : ℕ),
      |s|≤σ → 4≤M → 0<e → (M:ℝ)*e^2=1 →
      ‖evenMoment s M e-(denominatorJet s N).eval ((e:ℂ)^2)‖≤C₀*(e^2)^N ∧
      ‖oddMoment s M e-(numeratorJet s N).eval ((e:ℂ)^2)‖≤C₁*(e^2)^N := by
  obtain ⟨A,hA,hAi⟩ := normalizer_inverse_bound hσ
  obtain ⟨D₀,hD₀,h0⟩ := uniform_full_fourier_jet hσ N 0 (by omega)
  obtain ⟨D₁,hD₁,h1⟩ := uniform_full_fourier_jet hσ N 1 (by omega)
  refine ⟨D₀*A,D₁*A,by positivity,by positivity,?_⟩
  intro s e M hs hM he hMe
  have hn := normalizer_positive s
  have hnc : (normalizer s:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hec : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  have hm1 : 1≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have he1 : e≤1 := by
    by_contra! h
    have hh : 1<e^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg e)]
  have hnorm : ‖(normalizer s:ℂ)‖=normalizer s := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  have hnorme : ‖(e:ℂ)‖=e := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  let q := (denominatorJet s N).eval ((e:ℂ)^2)
  let p := (numeratorJet s N).eval ((e:ℂ)^2)
  have hq : ‖Ir s M e 0-(normalizer s:ℂ)*q‖≤D₀*e^(2*N+2) := by
    have h := h0 s e M hs hM he hMe
    rw [denominator_eval_even_jet] at h
    exact h
  have hp : ‖Ir s M e 1-((e:ℂ)*(normalizer s:ℂ))*p‖≤D₁*e^(2*N+2) := by
    have h := h1 s e M hs hM he hMe
    rw [numerator_eval_odd_jet] at h
    change ‖Ir s M e 1-(normalizer s:ℂ)*((e:ℂ)*p)‖≤_ at h
    convert h using 1 <;> ring
  have hpow : e^(2*N+2)=(e^2)^N*e^2 := by rw [pow_add,pow_mul e 2 N]
  have he2 : e^2≤1 := by nlinarith
  constructor
  · change ‖Ir s M e 0/(normalizer s:ℂ)-q‖≤_
    rw [show Ir s M e 0/(normalizer s:ℂ)-q=
      (Ir s M e 0-(normalizer s:ℂ)*q)/(normalizer s:ℂ) by field_simp [hnc] <;> ring,
      norm_div,hnorm]
    calc
      _ ≤ (D₀*e^(2*N+2))/normalizer s := div_le_div_of_nonneg_right hq hn.le
      _ = D₀*(e^2)^N*e^2*(normalizer s)⁻¹ := by rw [hpow,div_eq_mul_inv]; ring
      _ ≤ D₀*(e^2)^N*1*A := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left he2 (by positivity)) (hAi s hs)
          (inv_nonneg.mpr hn.le) (by positivity)
      _ = _ := by ring
  · change ‖Ir s M e 1/((e:ℂ)*(normalizer s:ℂ))-p‖≤_
    rw [show Ir s M e 1/((e:ℂ)*(normalizer s:ℂ))-p=
      (Ir s M e 1-((e:ℂ)*(normalizer s:ℂ))*p)/((e:ℂ)*(normalizer s:ℂ)) by
        field_simp [hnc,hec] <;> ring,
      norm_div,norm_mul,hnorme,hnorm]
    calc
      _ ≤ (D₁*e^(2*N+2))/(e*normalizer s) :=
        div_le_div_of_nonneg_right hp (by positivity)
      _ = D₁*(e^2)^N*e*(normalizer s)⁻¹ := by
        rw [hpow]
        field_simp [he.ne',hn.ne']
        <;> ring
      _ ≤ D₁*(e^2)^N*1*A :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) (hAi s hs)
          (inv_nonneg.mpr hn.le) (by positivity)
      _ = _ := by ring

end EulerianBridge.Saddle.ActualNormalizedFourierJet20261203
#print axioms EulerianBridge.Saddle.ActualNormalizedFourierJet20261203.normalizer_positive
#print axioms EulerianBridge.Saddle.ActualNormalizedFourierJet20261203.normalizer_inverse_bound
#print axioms EulerianBridge.Saddle.ActualNormalizedFourierJet20261203.denominator_eval_even_jet
#print axioms EulerianBridge.Saddle.ActualNormalizedFourierJet20261203.numerator_eval_odd_jet
#print axioms EulerianBridge.Saddle.ActualNormalizedFourierJet20261203.normalized_fourier_jet_uniform
