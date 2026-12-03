import UniformLanczos.ActualGaussianMajorant20261202
import UniformLanczos.SaddlepointCenteredPhaseAllOrders
import Bridge.Saddle.IrExp

noncomputable section
open Complex Set MeasureTheory Filter
open EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders
open EulerianBridge.Saddle.ActualGaussianMajorant20261202
namespace EulerianBridge.Saddle.ActualSaddlepointExponential20261202

/-- Exponentiation of a complex phase perturbation with a bound on its
real part, without replacing the exact phase by an abstract Taylor model. -/
theorem exp_phase_difference (A P : ℂ) :
    ‖Complex.exp A-Complex.exp P‖ ≤
      ‖A-P‖*Real.exp (A.re+‖A-P‖) := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (P-A) 1
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at h
  have he : Complex.exp A-Complex.exp P =
      -(Complex.exp A*(Complex.exp (P-A)-1)) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    rw [show A+(P-A)=P by ring]
    ring
  rw [he,norm_neg,norm_mul,Complex.norm_exp]
  rw [norm_sub_rev P A] at h
  calc
    _ ≤ Real.exp A.re*(‖A-P‖*Real.exp ‖A-P‖) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

/-- The actual rescaled characteristic function differs from the
exponential of its literal centered Taylor phase by a Gaussian times
an arbitrary-order power. The radius is uniform in the compact tilt. -/
theorem inner_exponentiated_remainder {σ : ℝ} (hσ : 0 ≤ σ)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ c δ D : ℝ, 0 < c ∧ 0 < δ ∧ 0 < D ∧ δ ≤ Rσ σ/2 ∧
      ∀ (s e z : ℝ) (M : ℕ), |s| ≤ σ → 0 < e →
        (M:ℝ)*e^2=1 → |e*z|≤δ →
        ‖χ s (e*z)^M-Complex.exp ((M:ℂ)*centeredTaylor s (e*z) N)‖ ≤
          D*e^N*|z|^(N+2)*Real.exp (-c*z^2) := by
  obtain ⟨c0,δ0,hc0,hδ0,hδR,hdec⟩ := actual_phase_decay hσ
  have hB := Bσ_pos hσ
  have hR := Rσ_pos σ
  let D : ℝ := 2*Bσ σ/(Rσ σ)^(N+2)
  have hD : 0<D := by dsimp [D]; positivity
  let δ := min δ0 (min 1 (c0/(2*D)))
  have hδ : 0<δ := lt_min hδ0 (lt_min one_pos (by positivity))
  have hδa : δ≤δ0 := min_le_left _ _
  have hδb : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ≤c0/(2*D) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c0/2,δ,D,by positivity,hδ,hD,hδa.trans hδR,?_⟩
  intro s e z M hs he hMe hz
  let A : ℂ := (M:ℂ)*Ψ s (e*z)
  let P : ℂ := (M:ℂ)*centeredTaylor s (e*z) N
  have hu := hz.trans (hδa.trans hδR)
  have hU : |e*z|≤Rσ σ := hu.trans (by linarith)
  have hQ : ‖A-P‖ ≤ D*e^N*|z|^(N+2) := by
    have h := scaled_centered_phase_remainder hσ hs he hMe hu N
    change ‖A-P‖ ≤ _ at h
    refine h.trans (le_of_eq ?_)
    dsimp [D]
    rw [div_pow]
    ring
  have hsmall : D*e^N*|z|^(N+2) ≤ c0/2*z^2 := by
    have hpow : |e*z|^N ≤ |e*z| := by
      calc
        _ ≤ |e*z|^1 := pow_le_pow_of_le_one (abs_nonneg _) (hz.trans hδb) hN
        _ = _ := pow_one _
    have hd : D*δ ≤ c0/2 := by
      calc
        _ ≤ D*(c0/(2*D)) := mul_le_mul_of_nonneg_left hδc hD.le
        _ = _ := by field_simp
    calc
      _ = (D*|e*z|^N)*z^2 := by
        rw [abs_mul,abs_of_pos he,mul_pow,pow_add,sq_abs]
        ring
      _ ≤ (D*δ)*z^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpow.trans hz) hD.le) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hA : A.re ≤ -c0*z^2 := by
    have h := mul_le_mul_of_nonneg_left (hdec s (e*z) hs (hz.trans hδa)) (Nat.cast_nonneg M)
    have hre : A.re=(M:ℝ)*(Ψ s (e*z)).re := by simp [A,Complex.mul_re]
    rw [hre]
    calc
      _ ≤ (M:ℝ)*(-c0*(e*z)^2) := h
      _ = ((M:ℝ)*e^2)*(-c0*z^2) := by ring
      _ = _ := by rw [hMe,one_mul]
  have hex : Real.exp (A.re+‖A-P‖) ≤ Real.exp (-(c0/2)*z^2) := by
    apply Real.exp_le_exp.mpr
    linarith [hQ.trans hsmall]
  rw [actual_characteristic_power hσ hs hU M]
  change ‖Complex.exp A-Complex.exp P‖ ≤ _
  exact (exp_phase_difference A P).trans
    (mul_le_mul hQ hex (Real.exp_pos _).le (by positivity))

/-- Any finite exponential Taylor truncation has an explicit analytic
remainder; this is used after the phase polynomial has been constructed. -/
theorem exponential_truncation (P : ℂ) (N : ℕ) :
    ‖Complex.exp P-∑ j ∈ Finset.range N,P^j/(j.factorial:ℂ)‖ ≤
      ‖P‖^N*Real.exp ‖P‖ :=
  Complex.norm_exp_sub_sum_le_norm_mul_exp P N

end EulerianBridge.Saddle.ActualSaddlepointExponential20261202
#print axioms EulerianBridge.Saddle.ActualSaddlepointExponential20261202.exp_phase_difference
#print axioms EulerianBridge.Saddle.ActualSaddlepointExponential20261202.inner_exponentiated_remainder
#print axioms EulerianBridge.Saddle.ActualSaddlepointExponential20261202.exponential_truncation
