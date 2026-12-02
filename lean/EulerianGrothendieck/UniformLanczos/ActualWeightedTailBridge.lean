import UniformLanczos.ActualFreudAllOrders20261201
import UniformLanczos.ActualWeightedHilbert20261130
import UniformLanczos.Lemma513Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal
open EulerianBridge.Saddle
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualParityMultiplication20261130
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
open UniformLanczos.Theorem59 UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.ActualWeightedTailBridge

def actualMeasure (M : ℕ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (gM M x))

theorem actual_density_measurable (M : ℕ) (hM : 4 ≤ M) :
    Measurable (fun x => ENNReal.ofReal (gM M x)) :=
  ENNReal.measurable_ofReal.comp
    (actual_gM_continuous (by omega : 3 ≤ M)).measurable

theorem actual_integral_measure (M : ℕ) (hM : 4 ≤ M) (f : ℝ → ℝ) :
    (∫ x, f x ∂actualMeasure M) = ∫ x, f x*gM M x := by
  unfold actualMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (actual_density_measurable M hM)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (actual_gM_nonneg M _), smul_eq_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_comm _ _

theorem actual_poly_pairing (M : ℕ) (hM : 4 ≤ M) (i j : ℕ) :
    momentFunctional M hM (normalized M hM i*normalized M hM j) =
      if i=j then 1 else 0 := by
  by_cases hij : i=j
  · subst j
    simpa using normalized_norm M hM i
  · rw [if_neg hij]
    unfold normalized P
    simp only [smul_mul_assoc,mul_smul_comm,map_smul]
    have ho : momentFunctional M hM
        (family (momentFunctional M hM) i*family (momentFunctional M hM) j) = 0 := by
      rcases lt_or_gt_of_ne hij with hij|hji
      · rw [mul_comm]
        exact family_orthogonal _ (moment_square_pos M hM) j i hij
      · exact family_orthogonal _ (moment_square_pos M hM) i j hji
    rw [ho]
    simp

theorem actual_poly_orthonormal (M : ℕ) (hM : 4 ≤ M) (i j : ℕ) :
    (∫ x, actualPoly M hM i x*actualPoly M hM j x ∂actualMeasure M) =
      if i=j then 1 else 0 := by
  rw [actual_integral_measure M hM]
  have h := actual_poly_pairing M hM i j
  change (∫ x : ℝ, (normalized M hM i*normalized M hM j).eval x*gM M x) = _ at h
  simpa only [actualPoly,Polynomial.eval_mul] using h

theorem actual_poly_pair_integrable (M : ℕ) (hM : 4 ≤ M) (i j : ℕ) :
    Integrable (fun x => actualPoly M hM i x*actualPoly M hM j x)
      (actualMeasure M) := by
  unfold actualMeasure
  rw [integrable_withDensity_iff (actual_density_measurable M hM)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (actual_gM_nonneg M _)]
  simpa only [actualPoly,Polynomial.eval_mul] using
    eval_weight_integrable M hM (normalized M hM i*normalized M hM j)

theorem actual_tail_measure (M : ℕ) (hM : 4 ≤ M) (n : ℕ) (s : ℝ) :
    (∫ x in {x : ℝ | s ≤ |x|}, (actualPoly M hM n x)^2 ∂actualMeasure M) =
      tailMass M (actualPoly M hM n) s := by
  let S : Set ℝ := {x | s ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  change (∫ x in S, (actualPoly M hM n x)^2 ∂actualMeasure M) =
    ∫ x in S, (actualPoly M hM n x)^2*gM M x
  unfold actualMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (actual_density_measurable M hM)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hS]
  simp only [ENNReal.toReal_ofReal (actual_gM_nonneg M _),smul_eq_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_comm _ _

/-- Exact first-tail estimate for the actual normalized polynomials under
the Jacobi recurrence and the local bond window. The measure, orthogonality
and integrability are constructed, not assumed. -/
theorem actual_tail_from_jacobi_window (M : ℕ) (hM : 4 ≤ M) (k q : ℕ)
    {r₀ s : ℝ} (hs : 0 < s)
    (hrec : ∀ l x, x*actualPoly M hM l x =
      (Real.sqrt (betaM M (l+1))/(M:ℝ))*actualPoly M hM (l+1) x +
      (if l=0 then 0 else (Real.sqrt (betaM M l)/(M:ℝ))*actualPoly M hM (l-1) x))
    (hbond : ∀ m, k ≤ m+q+1 → m ≤ k+q+1 →
      |Real.sqrt (betaM M m)/(M:ℝ)| ≤ r₀/2) :
    tailMass M (actualPoly M hM k) s ≤ (r₀/s)^(2*q) := by
  rw [← actual_tail_measure M hM k s]
  exact UniformLanczos.Lemma513Tails.tail_bound
    (actualMeasure M) (actualPoly M hM) (fun m => Real.sqrt (betaM M m)/(M:ℝ))
    (actual_poly_orthonormal M hM) (actual_poly_pair_integrable M hM)
    hrec k q hs hbond

end UniformLanczos.ActualWeightedTailBridge
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_density_measurable
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_integral_measure
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_poly_pairing
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_poly_orthonormal
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_poly_pair_integrable
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_tail_measure
#print axioms UniformLanczos.ActualWeightedTailBridge.actual_tail_from_jacobi_window
