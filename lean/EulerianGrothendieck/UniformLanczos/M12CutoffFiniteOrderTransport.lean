import UniformLanczos.M12SpatialCutoff20

set_option maxHeartbeats 12000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
namespace UniformLanczos.M12CutoffFiniteOrderTransport

theorem cutoff_finite_order_inverse_rate (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (N P : ℕ)
    (hb : ∀ k<N, AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T : ℝ) (hT : 0≤T) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R n M : ℕ,
      0<M → 2*(n+P)≤R →
      (∑ q∈range N, |(∑' l,cutTerm b a t q R l) -
        (∑' l,walkTerm b a t q l)|/(M:ℝ)^q)≤C/((n:ℝ)+1)^P := by
  induction N with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro a ha t ht R n M hM hR
    simp only [range_zero,sum_empty]
    positivity
  | succ N ih =>
    obtain ⟨C,hC,h⟩ := ih (fun k hk => hb k (by omega))
    obtain ⟨D,hD,g⟩ := cutoff_compact_inverse_rate b S hS hpos N P
      (fun k hk => hb k (by omega)) T hT
    refine ⟨C+D,by positivity,?_⟩
    intro a ha t ht R n M hM hR
    rw [Finset.sum_range_succ,add_div]
    apply add_le_add (h a ha t ht R n M hM hR)
    have hm : (1:ℝ)≤(M:ℝ) := by exact_mod_cast (show 1≤M by omega)
    have hp : 1≤(M:ℝ)^N := by
      simpa using pow_le_pow_right₀ hm (Nat.zero_le N)
    exact (div_le_self (abs_nonneg _) hp).trans (g a ha t ht R n hR)

end UniformLanczos.M12CutoffFiniteOrderTransport
#print axioms UniformLanczos.M12CutoffFiniteOrderTransport.cutoff_finite_order_inverse_rate
