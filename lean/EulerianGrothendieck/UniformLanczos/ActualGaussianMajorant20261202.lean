import UniformLanczos.SaddlepointCenteredPhaseAllOrders
import Bridge.Saddle.IrExp

noncomputable section
open Complex Set
open EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders
namespace EulerianBridge.Saddle.ActualGaussianMajorant20261202

theorem centered_quadratic (s u : ℝ) :
    centeredTaylor s u 1 = -((κ 2 s*u^2/2:ℝ):ℂ) := by
  simp [centeredTaylor, ac_two, mul_pow, Complex.I_sq]
  <;> push_cast <;> ring

/-- Uniform quadratic decay for the actual centered phase, derived from
the certified Cauchy remainder at degree two. -/
theorem actual_phase_decay {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ Rσ σ/2 ∧
      ∀ s u : ℝ, |s| ≤ σ → |u| ≤ δ →
        (Ψ s u).re ≤ -c*u^2 := by
  obtain ⟨c0,hc0,hκ⟩ := exists_κ_two_lower σ
  have hB := Bσ_pos hσ
  have hR := Rσ_pos σ
  let D : ℝ := 2*Bσ σ/(Rσ σ)^3
  have hD : 0 < D := by dsimp [D]; positivity
  let δ := min (Rσ σ/2) (c0/(4*D))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ ≤ Rσ σ/2 := min_le_left _ _
  have hδD : D*δ ≤ c0/4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (Rσ σ/2) (c0/(4*D))) hD.le
    dsimp [δ]
    calc
      _ ≤ D*(c0/(4*D)) := h
      _ = _ := by field_simp
  refine ⟨c0/4,δ,by positivity,hδ,hδR,?_⟩
  intro s u hs hu
  have ht := centered_phase_remainder hσ hs (hu.trans hδR) 1
  rw [centered_quadratic] at ht
  have hnorm : ‖Ψ s u - -((κ 2 s*u^2/2:ℝ):ℂ)‖ ≤ D*|u|^3 := by
    refine ht.trans (le_of_eq ?_)
    dsimp [D]
    norm_num [div_pow]
    ring
  have hre := (Complex.re_le_norm (Ψ s u - -((κ 2 s*u^2/2:ℝ):ℂ))).trans hnorm
  rw [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hre
  have h3 : D*|u|^3 ≤ c0/4*u^2 := by
    calc
      _ = (D*|u|)*u^2 := by rw [pow_succ',sq_abs]; ring
      _ ≤ (D*δ)*u^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hD.le) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hδD (sq_nonneg _)
  have hk := mul_le_mul_of_nonneg_right (hκ s hs) (sq_nonneg u)
  linarith

theorem actual_inner_gaussian {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (s e z : ℝ) (M : ℕ), |s| ≤ σ → 0 < e →
        (M:ℝ)*e^2 = 1 → |e*z| ≤ δ →
        ‖χ s (e*z)^M‖ ≤ Real.exp (-c*z^2) := by
  obtain ⟨c,δ,hc,hδ,hδR,hphase⟩ := actual_phase_decay hσ
  refine ⟨c,δ,hc,hδ,?_⟩
  intro s e z M hs he hMe hz
  have hu : |e*z| ≤ Rσ σ := hz.trans (hδR.trans (by linarith [Rσ_pos σ]))
  rw [actual_characteristic_power hσ hs hu M, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hphase s (e*z) hs hz) (Nat.cast_nonneg M)
  have hh : ((M:ℂ)*Ψ s (e*z)).re = (M:ℝ)*(Ψ s (e*z)).re := by
    simp [Complex.mul_re]
  rw [hh]
  calc
    _ ≤ (M:ℝ)*(-c*(e*z)^2) := h
    _ = ((M:ℝ)*e^2)*(-c*z^2) := by ring
    _ = _ := by rw [hMe,one_mul]

end EulerianBridge.Saddle.ActualGaussianMajorant20261202
#print axioms EulerianBridge.Saddle.ActualGaussianMajorant20261202.centered_quadratic
#print axioms EulerianBridge.Saddle.ActualGaussianMajorant20261202.actual_phase_decay
#print axioms EulerianBridge.Saddle.ActualGaussianMajorant20261202.actual_inner_gaussian
