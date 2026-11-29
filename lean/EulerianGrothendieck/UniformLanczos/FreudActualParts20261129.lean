import UniformLanczos.Rate514ActualIntegralResidual

noncomputable section
open MeasureTheory Set intervalIntegral
open EulerianBridge.Saddle UniformLanczos.Lemma56
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
open UniformLanczos.Rate514ActualIntegralResidual
namespace UniformLanczos.FreudActualParts20261129

theorem weight_pos {M : ℕ} (hM : 4 ≤ M) {x : ℝ}
    (hx : x ∈ Ioo (-(1/2:ℝ)) (1/2)) : 0 < gM M x := by
  unfold gM
  exact mul_pos (by exact_mod_cast (show 0 < M by omega))
    (w_scaled_pos (by omega : 2 ≤ M) hx)

theorem weight_derivative {M : ℕ} (hM : 4 ≤ M) (x : ℝ) :
    deriv (gM M) x = -(M:ℝ) * (deriv (φM M) x * gM M x) := by
  rw [signed_log_deriv_global hM x]
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  field_simp [hm]

/-- The literal B-spline boundary term vanishes; no integration-by-parts
identity for the weight is an input. -/
theorem actual_parts (M : ℕ) (hM : 4 ≤ M)
    (p q p' q' : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (p' x) x)
    (hq : ∀ x, HasDerivAt q (q' x) x)
    (hp' : Continuous p') (hq' : Continuous q') :
    (∫ x in (-(1/2:ℝ))..(1/2), (p' x*q x+p x*q' x)*gM M x) =
      (M:ℝ) * ∫ x in (-(1/2:ℝ))..(1/2), p x*q x*(deriv (φM M) x*gM M x) := by
  have cp : Continuous p := continuous_iff_continuousAt.2 fun x => (hp x).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun x => (hq x).continuousAt
  let A : ℝ → ℝ := fun x => (p' x*q x+p x*q' x)*gM M x
  let E : ℝ → ℝ := fun x => p x*q x*deriv (gM M) x
  have cA : Continuous A := ((hp'.mul cq).add (cp.mul hq')).mul
    (actual_gM_continuous (by omega : 3 ≤ M))
  have cE : Continuous E := (cp.mul cq).mul (actual_gM_deriv_continuous hM)
  have hD : ∀ x ∈ uIcc (-(1/2:ℝ)) (1/2),
      HasDerivAt (fun y => p y*q y*gM M y) (A x+E x) x := by
    intro x _
    have hg : HasDerivAt (gM M) (deriv (gM M) x) x :=
      by
        convert (hasDerivAt_gM (by omega : 3 ≤ M) x) using 1
        exact (hasDerivAt_gM (by omega : 3 ≤ M) x).deriv
    convert ((hp x).mul (hq x)).mul hg using 1 <;> dsimp [A,E] <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((cA.add cE).intervalIntegrable (-(1/2:ℝ)) (1/2))
  have hl : gM M (-(1/2:ℝ)) = 0 :=
    actual_gM_zero_closed_outside (by omega : 3 ≤ M) (by norm_num)
  have hr : gM M (1/2:ℝ) = 0 :=
    actual_gM_zero_closed_outside (by omega : 3 ≤ M) (by norm_num)
  rw [intervalIntegral.integral_add (cA.intervalIntegrable _ _) (cE.intervalIntegrable _ _),
    hl,hr] at hFTC
  simp only [mul_zero,sub_self] at hFTC
  have he : E = fun x => -(M:ℝ)*(p x*q x*(deriv (φM M) x*gM M x)) := by
    funext x
    dsimp [E]
    rw [weight_derivative hM x]
    ring
  rw [he,intervalIntegral.integral_const_mul] at hFTC
  dsimp [A] at hFTC
  linarith

end UniformLanczos.FreudActualParts20261129
#print axioms UniformLanczos.FreudActualParts20261129.weight_pos
#print axioms UniformLanczos.FreudActualParts20261129.weight_derivative
#print axioms UniformLanczos.FreudActualParts20261129.actual_parts
