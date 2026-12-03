import UniformLanczos.ActualPerturbationGaussian20261203
import UniformLanczos.ActualIntegratedPhase20261202

noncomputable section
open Complex Polynomial MeasureTheory Set Filter
open EulerianBridge.Saddle.ActualSaddlepointCoefficients20261202
open EulerianBridge.Saddle.ActualPerturbationGaussian20261203
open EulerianBridge.Saddle.ActualSaddlepointExponential20261202
open EulerianBridge.Saddle.ActualIntegratedPhase20261202
open EulerianBridge.Saddle.SaddlepointCenteredPhaseAllOrders
open EulerianBridge.Saddle.AllOrder20261127
namespace EulerianBridge.Saddle.ActualGaussianJetAssembly20261203

theorem gaussian_phase_decomposition (s z e : ℝ) (M N : ℕ)
    (hMe : (M:ℝ)*e^2=1) :
    Complex.exp ((M:ℂ)*centeredTaylor s (e*z) (N+1)) =
      Complex.exp (-((κ 2 s*z^2/2:ℝ):ℂ)) *
        Complex.exp ((phasePerturbation s z (N+1)).eval (e:ℂ)) := by
  rw [← literal_scaled_phase s z e M (N+1) hMe,← Complex.exp_add]
  congr 1
  rw [phasePerturbation,Polynomial.eval_sub,Polynomial.eval_C,phase_constant s z (N+1) (by omega)]
  ring

/-- Literal characteristic function versus the finite exponential
polynomial on the inner region. Both errors are uniform in the tilt. -/
theorem inner_actual_polynomial_error {σ : ℝ} (hσ : 0≤σ) (N : ℕ) :
    ∃ c δ D : ℝ, 0<c ∧ 0<δ ∧ 0≤D ∧ δ≤1 ∧
      ∀ (s e z : ℝ) (M : ℕ), |s|≤σ → 0<e → (M:ℝ)*e^2=1 →
        |e*z|≤δ →
        ‖χ s (e*z)^M - Complex.exp (-((κ 2 s*z^2/2:ℝ):ℂ)) *
          (exponentialPolynomial s z (N+1) (N+1)).eval (e:ℂ)‖ ≤
          D*e^(N+1)*gaussianMajorant c (3*(N+1)+(N+3)) z := by
  obtain ⟨c₁,δ₁,D₁,hc₁,hδ₁,hD₁,_,hphase⟩ :=
    inner_exponentiated_remainder hσ (N+1) (by omega)
  obtain ⟨c₂,δ₂,D₂,hc₂,hδ₂,hD₂,hδ₂1,hpoly⟩ :=
    gaussian_exponential_remainder hσ N (N+1)
  let c := min c₁ c₂
  let δ := min δ₁ δ₂
  refine ⟨c,δ,D₁+D₂,lt_min hc₁ hc₂,lt_min hδ₁ hδ₂,
    by linarith,(min_le_right _ _).trans hδ₂1,?_⟩
  intro s e z M hs he hMe hz
  let A := χ s (e*z)^M
  let B := Complex.exp ((M:ℂ)*centeredTaylor s (e*z) (N+1))
  let G := Complex.exp (-((κ 2 s*z^2/2:ℝ):ℂ))
  let P := (exponentialPolynomial s z (N+1) (N+1)).eval (e:ℂ)
  have h₁ : ‖A-B‖≤D₁*e^(N+1)*|z|^(N+3)*Real.exp (-c₁*z^2) := by
    simpa only [Nat.add_assoc] using hphase s e z M hs he hMe (hz.trans (min_le_left _ _))
  have h₂ : ‖B-G*P‖≤D₂*e^(N+1)*|z|^(3*(N+1))*Real.exp (-c₂*z^2) := by
    dsimp [B,G,P]
    rw [gaussian_phase_decomposition s z e M N hMe,← mul_sub]
    exact hpoly s e z hs he.le (hz.trans (min_le_right _ _))
  let d := 3*(N+1)+(N+3)
  have hmon (j : ℕ) (hj : j≤d) : |z|^j≤1+z^(2*d) := by
    by_cases h : |z|≤1
    · have hp := pow_le_one₀ (abs_nonneg z) h (n:=j)
      have hn : 0≤z^(2*d) := by rw [pow_mul]; positivity
      linarith
    · have hp := pow_le_pow_right₀ (le_of_not_ge h) (show j≤2*d by omega)
      rw [show |z|^(2*d)=z^(2*d) by rw [pow_mul,pow_mul,sq_abs]] at hp
      linarith
  have hgauss (b : ℝ) (hb : c≤b) (j : ℕ) (hj : j≤d) :
      |z|^j*Real.exp (-b*z^2)≤gaussianMajorant c d z := by
    unfold gaussianMajorant
    apply mul_le_mul (hmon j hj) _ (Real.exp_nonneg _) (by
      have h : 0≤z^(2*d) := by rw [pow_mul]; positivity
      linarith)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg z)]
  have h₁' := mul_le_mul_of_nonneg_left (hgauss c₁ (min_le_left _ _) (N+3) (by dsimp [d]; omega))
    (show 0≤D₁*e^(N+1) by positivity)
  have h₂' := mul_le_mul_of_nonneg_left (hgauss c₂ (min_le_right _ _) (3*(N+1)) (by dsimp [d]; omega))
    (show 0≤D₂*e^(N+1) by positivity)
  change ‖A-G*P‖≤_
  have ht := norm_sub_le_norm_sub_add_norm_sub A B (G*P)
  calc
    _ ≤ ‖A-B‖+‖B-G*P‖ := ht
    _ ≤ D₁*e^(N+1)*gaussianMajorant c d z+
        D₂*e^(N+1)*gaussianMajorant c d z := by
      apply add_le_add
      · exact h₁.trans (by simpa only [mul_assoc] using h₁')
      · exact h₂.trans (by simpa only [mul_assoc] using h₂')
    _ = _ := by ring

end EulerianBridge.Saddle.ActualGaussianJetAssembly20261203
#print axioms EulerianBridge.Saddle.ActualGaussianJetAssembly20261203.gaussian_phase_decomposition
#print axioms EulerianBridge.Saddle.ActualGaussianJetAssembly20261203.inner_actual_polynomial_error
