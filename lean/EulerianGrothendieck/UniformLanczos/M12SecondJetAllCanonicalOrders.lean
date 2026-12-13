import UniformLanczos.M12CanonicalAllPoleEvaluation
import UniformLanczos.M12CanonicalDerivativeTransport
import UniformLanczos.M12CanonicalFubiniAllOrders
import UniformLanczos.M12CanonicalScalarAllOrders
import UniformLanczos.M12FirstJetPathIndependence
import UniformLanczos.M12SecondJetPathIndependence

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Complex ComplexConjugate
open UniformLanczos.ActualFormalJacobiJets20261204 UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205 UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516ExplicitWalksContract UniformLanczos.Theorem516CommonContour20261206
open UniformLanczos.ActualFrozenHolomorphicDomain20261208 UniformLanczos.ActualAffineResponse20261205
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.M12CanonicalAllPoleEvaluation UniformLanczos.M12CanonicalDerivativeTransport
open UniformLanczos.M12CanonicalFubiniAllOrders UniformLanczos.M12CanonicalScalarAllOrders
open UniformLanczos.M12FirstJetPathIndependence UniformLanczos.M12SecondJetPathIndependence
namespace UniformLanczos.M12SecondJetAllCanonicalOrders

theorem canonical_outer_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a) (hγ : AdmissibleAt f γ b N a) (k : ℕ) (hk : k<N) (p : ℕ)
    (w : ℝ → ℂ) (hw : Continuous w) :
    IntervalIntegrable (fun t => contourNorm*
      (f k (γ a t)*multiplierEntry (b 0 a) p w (γ a t)*deriv (γ a) t))
      volume 0 1 := by
  let F : ℝ → ℝ → ℂ := fun t θ =>
    (contourNorm*f k (γ a t)*deriv (γ a) t)*
      (fourierNorm*(w θ/(γ a t-symbol (b 0 a) θ)^p))
  have ht : (0:ℝ) ≤ 1 := by norm_num
  have hθ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpF : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    simpa only [F,uIoc_of_le ht,uIoc_of_le hθ] using
      canonical_product_integrable b f γ N a hγ hb k hk p w hw
  have hrow (t : ℝ) :
      (∫ θ, F t θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi))) =
        contourNorm*(f k (γ a t)*multiplierEntry (b 0 a) p w (γ a t)*deriv (γ a) t) := by
    rw [← intervalIntegral.integral_of_le hθ]
    unfold F multiplierEntry
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  have hi := hpF.integral_prod_left
  simp_rw [Function.uncurry,hrow] at hi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi

private theorem canonical_multiplier_all_poles (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a)
    (hγ : AdmissibleAt f γ b N a) (k : ℕ) (hk : k<N)
    (n : ℕ) (w : ℝ → ℂ) (hw : Continuous w) :
    contourApply (f k) (γ a) (multiplierEntry (b 0 a) (n+1) w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        w θ*(iteratedDeriv n (f k) (symbol (b 0 a) θ)/(n.factorial:ℂ)) := by
  apply literal_cauchy_evaluation
  · exact canonical_product_integrable b f γ N a hγ hb k hk (n+1) w hw
  · intro θ hθ
    exact canonical_scalar_all_poles b f γ N a hb hγ k hk θ n

theorem second_jet_all_canonical_orders (b B : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (N : ℕ) (a : ℝ) (hb : 0 ≤ b 0 a) (hb' : b 0 a ≤ 1/2)
    (hγ : AdmissibleAt f γ b N a) (hbase : B 0 a = b 0 a) (k : ℕ) (hk : k<N) :
    contourApply (f k) (γ a) (fun z => resolventJet B a z 2 0 (-1)) =
      walksAngularResponse b B f a k 0+walksAngularResponse b B f a k 1+
      walksAngularResponse b B f a k 2+walksAngularResponse b B f a k 3 := by
  have hcopy := hγ
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ := hcopy
  let M : ℕ → ℂ → ℂ := fun n => multiplierEntry (b 0 a) (n+2)
    (walksSecondWeight B a n)
  let G : ℕ → ℝ → ℂ := fun n t =>
    contourNorm*(f k (γ a t)*M n (γ a t)*deriv (γ a) t)
  have hi (n : ℕ) : IntervalIntegrable (G n) volume 0 1 :=
    canonical_outer_integrable b f γ N a hb hγ k hk (n+2)
      (walksSecondWeight B a n) (walks_second_weight_continuous B a n)
  have he (n : ℕ) : (∫ t in (0:ℝ)..1, G n t) =
      walksAngularResponse b B f a k n := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    change contourApply (f k) (γ a) (M n) = _
    unfold M walksAngularResponse
    exact canonical_multiplier_all_poles b f γ N a hb hγ k hk (n+1)
      (walksSecondWeight B a n) (walks_second_weight_continuous B a n)
  have hjet (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      resolventJet B a (γ a t) 2 0 (-1) =
        M 0 (γ a t)+M 1 (γ a t)+M 2 (γ a t)+M 3 (γ a t) := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hz : γ a t ∈ frozenDomain (B 0 a) := by
      rw [hbase]
      intro hz
      obtain ⟨y,hy,he⟩ := hz
      exact (hpath t ht').2 y hy he.symm
    have h := walks_second_multiplier B a (by rw [hbase]; exact hb)
      (by rw [hbase]; linarith) (γ a t) hz
    rw [hbase] at h
    exact h
  calc
    _ = ∫ t in (0:ℝ)..1, G 0 t+G 1 t+G 2 t+G 3 t := by
      unfold contourApply
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      change contourNorm*(f k (γ a t)*resolventJet B a (γ a t) 2 0 (-1)*
        deriv (γ a) t) = _
      rw [hjet t ht]
      dsimp only [G]
      ring
    _ = (∫ t in (0:ℝ)..1, G 0 t)+(∫ t in (0:ℝ)..1, G 1 t)+
        (∫ t in (0:ℝ)..1, G 2 t)+(∫ t in (0:ℝ)..1, G 3 t) := by
      rw [intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
        intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
        intervalIntegral.integral_add (hi 0) (hi 1)]
    _ = _ := by rw [he 0,he 1,he 2,he 3]

end UniformLanczos.M12SecondJetAllCanonicalOrders
#print axioms UniformLanczos.M12SecondJetAllCanonicalOrders.canonical_outer_integrable
#print axioms UniformLanczos.M12SecondJetAllCanonicalOrders.second_jet_all_canonical_orders
