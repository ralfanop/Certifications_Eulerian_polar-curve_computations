import Mathlib

/-!
# Maxwell wave-packet recovery on the Ellis--Bronnikov reference geometry
Uses the two-ended threshold remainder and flux-normalised scattering
of Manuscript 15, 4 Dec 2026 (labels prop:eb-em-jost-remainder and
prop:eb-em-multipole-threshold). The scattering spectral representation
and the pointwise relative remainder are explicit hypotheses, not new
axioms. Integration can use the product of frequency measure and
counting measure on the finite parity/multipole/magnetic channel set.
-/

namespace Manuscript15.MaxwellBandPacketRecovery
open MeasureTheory
open scoped ENNReal

/-- Transfer of a relative threshold remainder to the actual modal
energy, with the exact Eulerian threshold coefficient retained. -/
theorem modal_relative_energy (C x eta r P : ℝ) (l : ℕ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hP : 0 ≤ P)
    (hr : |r| ≤ eta) :
    (1-eta) * (C*x^(4*l+2)*P) ≤
      C*x^(4*l+2)*(1+r)*P ∧
    C*x^(4*l+2)*(1+r)*P ≤ (1+eta)*(C*x^(4*l+2)*P) := by
  have h := abs_le.mp hr
  have hn : 0 ≤ C*x^(4*l+2)*P :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hx _)) hP
  constructor
  · calc
      (1-eta)*(C*x^(4*l+2)*P) ≤ (1+r)*(C*x^(4*l+2)*P) :=
        mul_le_mul_of_nonneg_right (by linarith) hn
      _ = _ := by ring
  · calc
      C*x^(4*l+2)*(1+r)*P = (1+r)*(C*x^(4*l+2)*P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hn

/-- Integrated energy equivalence with the natural threshold-weighted
incident energy. The integration measure is the flux spectral measure. -/
theorem packet_weighted_energy {X : Type*} [MeasurableSpace X]
    (nu : Measure X) (eta : ℝ) (w p : X → ℝ)
    (hw : Integrable w nu) (hp : Integrable p nu)
    (hlo : ∀ᵐ x ∂nu, (1-eta)*w x ≤ p x)
    (hhi : ∀ᵐ x ∂nu, p x ≤ (1+eta)*w x) :
    (1-eta)*(∫ x, w x ∂nu) ≤ (∫ x, p x ∂nu) ∧
      (∫ x, p x ∂nu) ≤ (1+eta)*(∫ x, w x ∂nu) := by
  constructor
  · rw [← integral_const_mul (1-eta) w]
    exact integral_mono_ae (hw.const_mul _) hp hlo
  · rw [← integral_const_mul (1+eta) w]
    exact integral_mono_ae hp (hw.const_mul _) hhi

/-- The integrated transmitted power of a nonzero packet cannot vanish
when the incident energy is positive and there is a uniform positive
lower transmission fraction on the band. -/
theorem packet_band_lower {X : Type*} [MeasurableSpace X]
    (nu : Measure X) (c : ℝ) (incident transmitted : X → ℝ)
    (hi : Integrable incident nu) (ht : Integrable transmitted nu)
    (hc : 0 < c) (hI : 0 < ∫ x, incident x ∂nu)
    (h : ∀ᵐ x ∂nu, c*incident x ≤ transmitted x) :
    c*(∫ x, incident x ∂nu) ≤ (∫ x, transmitted x ∂nu) ∧
      0 < ∫ x, transmitted x ∂nu := by
  have hb : c*(∫ x, incident x ∂nu) ≤ (∫ x, transmitted x ∂nu) := by
    rw [← integral_const_mul c incident]
    exact integral_mono_ae (hi.const_mul c) ht h
  exact ⟨hb, lt_of_lt_of_le (mul_pos hc hI) hb⟩

/-- Quantitative recovery in squared energy, without assuming the
incident and transmitted fields have finite frequency support at a
single frequency. Apply to the difference of any two incident packets. -/
theorem packet_recovery_energy {X : Type*} [MeasurableSpace X]
    (nu : Measure X) (c : ℝ) (incident transmitted : X → ℝ)
    (hi : Integrable incident nu) (ht : Integrable transmitted nu)
    (hc : 0 < c)
    (h : ∀ᵐ x ∂nu, c*incident x ≤ transmitted x) :
    (∫ x, incident x ∂nu) ≤ (∫ x, transmitted x ∂nu) / c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm, ← integral_const_mul c incident]
  exact integral_mono_ae (hi.const_mul c) ht h

end Manuscript15.MaxwellBandPacketRecovery

#print axioms Manuscript15.MaxwellBandPacketRecovery.modal_relative_energy
#print axioms Manuscript15.MaxwellBandPacketRecovery.packet_weighted_energy
#print axioms Manuscript15.MaxwellBandPacketRecovery.packet_band_lower
#print axioms Manuscript15.MaxwellBandPacketRecovery.packet_recovery_energy
