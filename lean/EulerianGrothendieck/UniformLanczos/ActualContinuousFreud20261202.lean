import UniformLanczos.ActualContinuousCalculus20261202
import UniformLanczos.ActualFreudAllOrders20261201

noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal
open EulerianBridge.Saddle
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualContinuousCalculus20261202
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualContinuousFreud20261202

def restrictFunction (f : ℝ → ℝ) (hf : Continuous f) : C(supportInterval,ℝ) :=
  ⟨fun x => f x,hf.comp continuous_subtype_val⟩

/-- The full real-line B-spline integral of the actual continuous
functional calculus, with no polynomial restriction on f. -/
theorem actual_continuous_integral (M : ℕ) [h : Fact (4 ≤ M)]
    (f : ℝ → ℝ) (hf : Continuous f) (i j : ℕ) :
    continuousJacobi M (restrictFunction f hf) (lp.single 2 j (1:ℝ)) i =
      ∫ x : ℝ, f x*(actualPoly M h.out i x*actualPoly M h.out j x)*gM M x := by
  rw [continuous_entry]
  unfold weightedMeasure
  have hm : Measurable (fun x : supportInterval => ENNReal.ofReal (gM M x)) :=
    ENNReal.measurable_ofReal.comp ((actual_gM_continuous
      (by have := h.out; omega : 3 ≤ M)).comp continuous_subtype_val).measurable
  have ht : ∀ᵐ (x : supportInterval) ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume),
      ENNReal.ofReal (gM M x) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (actual_gM_nonneg M _),smul_eq_mul]
  change (∫ x : supportInterval, gM M x *
    (f x*(actualPoly M h.out i x)*(actualPoly M h.out j x))
      ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume)) = _
  rw [integral_subtype_comap (show MeasurableSet supportInterval from measurableSet_Icc)
    (f := fun x : ℝ => gM M x * (f x * actualPoly M h.out i x * actualPoly M h.out j x))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hx' : (1/2:ℝ) ≤ |x| := by
      by_contra! hlt
      exact hx ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩
    rw [actual_gM_zero_closed_outside (by have := h.out; omega : 3 ≤ M) hx',zero_mul])]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by ring)

theorem actual_continuous_freud_residual (M : ℕ) [h : Fact (4 ≤ M)] (n N : ℕ)
    (f : ℝ → ℝ) (hf : Continuous f) (r A Cf T₁ T₂ : ℝ)
    (hA : 0 ≤ A) (hCf : 0 ≤ Cf)
    (hinner : ∀ x, |x| < r → |f x-deriv (φM M) x| ≤ A/(M:ℝ)^N)
    (hfb : ∀ x, |f x| ≤ Cf)
    (hTp : tailMass M (actualPoly M h.out (n+1)) r ≤ T₁/(M:ℝ)^N)
    (hTq : tailMass M (actualPoly M h.out n) r ≤ T₁/(M:ℝ)^N)
    (hTw : weightedTail M (actualPoly M h.out (n+1)) (actualPoly M h.out n) r ≤ T₂/(M:ℝ)^N) :
    |continuousJacobi M (restrictFunction f hf) (lp.single 2 n (1:ℝ)) (n+1) -
      ((n:ℝ)+1)/((M:ℝ)*actualBond M ((n:ℤ)+1))| ≤
      (A+Cf*T₁+T₂)/(M:ℝ)^N := by
  rw [actual_continuous_integral]
  exact actual_freud_residual_order M h.out n N f hf r A Cf T₁ T₂
    hA hCf hinner hfb hTp hTq hTw

end UniformLanczos.ActualContinuousFreud20261202
#print axioms UniformLanczos.ActualContinuousFreud20261202.actual_continuous_integral
#print axioms UniformLanczos.ActualContinuousFreud20261202.actual_continuous_freud_residual
