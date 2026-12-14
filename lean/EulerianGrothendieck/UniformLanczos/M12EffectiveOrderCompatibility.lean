import UniformLanczos.M12EffectiveRateUniqueness

noncomputable section
open Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.M12FiniteRateDescent UniformLanczos.M12EffectiveRateUniqueness
namespace UniformLanczos.M12EffectiveOrderCompatibility

/-- Finite rates at a higher order restrict to every lower order. -/
theorem finite_rate_restrict (b : Profiles) (N : ℕ)
    (hr : FiniteRate b N)
    (hb : ∀ q<N, ContinuousOn (b q) (Set.Ioi (0:ℝ))) :
    ∀ K≤N, FiniteRate b K := by
  induction N with
  | zero =>
    intro K hK
    have h : K=0 := by omega
    simpa [h] using hr
  | succ N ih =>
    intro K hK
    by_cases he : K=N+1
    · simpa [he] using hr
    have hN := finite_rate_drop_one b N hr (hb N (by omega))
    exact ih hN (fun q hq => hb q (by omega)) K (by omega)

/-- The revised uniqueness identifies the prefixes of independently
constructed finite-order canonical profiles, even if the contours differ. -/
theorem effective_order_compatibility (b c : Profiles) (N K : ℕ) (hKN : K≤N)
    (hb : ∀ q<N, ContinuousOn (b q) (Set.Ioi (0:ℝ)))
    (hc : ∀ q<K, ContinuousOn (c q) (Set.Ioi (0:ℝ)))
    (hrb : FiniteRate b N) (hrc : FiniteRate c K) :
    ∀ q<K, EqOn (b q) (c q) (Set.Ioi (0:ℝ)) :=
  effective_rate_unique K b c (fun q hq => hb q (lt_of_lt_of_le hq hKN)) hc
    (finite_rate_restrict b N hrb hb K hKN) hrc

end UniformLanczos.M12EffectiveOrderCompatibility
#print axioms UniformLanczos.M12EffectiveOrderCompatibility.finite_rate_restrict
#print axioms UniformLanczos.M12EffectiveOrderCompatibility.effective_order_compatibility
