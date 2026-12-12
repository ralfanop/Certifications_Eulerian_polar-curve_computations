import UniformLanczos.M12SpatialCutoff20

set_option maxHeartbeats 12000000
noncomputable section
open Set Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.KreinMetric521Contract
open UniformLanczos.M12MetricSpatialCutoff
namespace UniformLanczos.M12CutoffProportionalTransfer

theorem cutoff_proportional_transfer (b : Profiles) (S : Set ℝ)
    (hS : IsCompact S) (hpos : S ⊆ Ioi 0) (q P : ℕ)
    (hb : ∀ k≤q, AnalyticOnNhd ℝ (b k) (Ioi 0))
    (T δ : ℝ) (hT : 0≤T) (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ a∈S, ∀ t : ℝ, |t|≤T → ∀ R n M : ℕ,
      0<M → 2*(n+P)≤R → δ*(M:ℝ)≤(n:ℝ)+1 →
      |(∑' l,cutTerm b a t q R l)-(∑' l,walkTerm b a t q l)|≤C/(M:ℝ)^P := by
  obtain ⟨D,hD,h⟩ := cutoff_compact_inverse_rate b S hS hpos q P hb T hT
  refine ⟨D/δ^P,by positivity,?_⟩
  intro a ha t ht R n M hM hR hn
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hpow := pow_le_pow_left₀ (mul_nonneg hδ.le hM'.le) hn P
  calc
    _ ≤ D/((n:ℝ)+1)^P := h a ha t ht R n hR
    _ ≤ D/(δ*(M:ℝ))^P :=
      div_le_div_of_nonneg_left hD.le (pow_pos (mul_pos hδ hM') _) hpow
    _ = _ := by rw [mul_pow]; ring

end UniformLanczos.M12CutoffProportionalTransfer
#print axioms UniformLanczos.M12CutoffProportionalTransfer.cutoff_proportional_transfer
