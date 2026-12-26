import M15_V574G_SecondMinor
import M15_V574G_UncoupledObstruction

/-! Instantiate both the valid lower physical branch and the obstruction
to the unmodified outgoing operator at every normalized order. -/
noncomputable section
open MeasureTheory Set
namespace M15.Normalized
open M15.Fredholm
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
open M15.Jost522.Fredholm.Parametric (couplingWeight)
local notation "G" n => normalizedGenerator n
local notation "P" n => Generator.scatteringProfile (normalizedGenerator n)
local notation "ν" n => Profile.measure (Generator.scatteringProfile (normalizedGenerator n))

theorem normalized_density_polynomial_lower (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → c/(1+x)^4 ≤ Profile.density (P n) x :=
  (G n).density_poly_lower

theorem normalized_no_positive_exp_moment (n : ℕ) (b : ℝ) (hb : 0 < b) :
    ¬ Integrable (fun x : ℝ => Real.exp (b*|x|)) (ν n) :=
  (G n).no_absolute_exponential_moment b hb

theorem normalized_no_strip_moment (n : ℕ) (b : ℝ) (hb : 0 < b) :
    ¬ Integrable (expWeight b) (ν n) :=
  (G n).no_absolute_exponential_moment (4*b) (by positivity)

theorem normalized_outgoing_row_diverges (n : ℕ) (q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    ¬ Integrable (outgoingRaw q x) (ν n) :=
  (G n).outgoingRaw_row_not_integrable q hq x

theorem normalized_outgoing_second_minor_diverges (n : ℕ) (q : ℂ) (hq : q ∈ lowerHalf) :
    ¬ Integrable (allPhysicalMinor q (fun _ => 1) (n:=2)) (productMeasure 2 (ν n)) :=
  (G n).secondMinor_not_integrable q hq

theorem normalized_uncoupled_outgoing_operator_impossible (n : ℕ) (q : ℂ) (hq : q ∈ lowerHalf) (σ : ℝ) :
    ¬ ∃ A : Ltwo (ν n) →L[ℂ] Ltwo (ν n), ∀ f : Ltwo (ν n),
        (fun x => A f x) =ᵐ[ν n] fun x => ∫ y, outgoingRaw q x y*couplingWeight (P n) σ 0 y*f y ∂ν n :=
  (G n).no_uncoupled_weighted_outgoing_operator q hq σ

theorem normalized_incoming_holomorphic (n : ℕ) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (incomingWronskian (P n) σ z) lowerHalf :=
  incomingWronskian_holomorphic (P n) σ z

theorem normalized_incoming_nuclear (n : ℕ) (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) :
    Nuclear (incomingOp (P n) σ z q hq) :=
  incomingOp_nuclear (P n) σ z q hq

theorem normalized_incoming_inverse (n : ℕ) (σ : ℝ) (z q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    IsUnit (1+incomingOp (P n) σ z q hq) ↔ incomingWronskian (P n) σ z q ≠ 0 :=
  incomingOp_unit_iff_wronskian (P n) σ z q hq x

theorem normalized_cutoff_outgoing_holomorphic (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (σ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (cutoffDet (ν n) R (couplingWeight (P n) σ z)) {q | q ≠ 0} :=
  physical_cutoff_holomorphic (P n) R hR σ z

end M15.Normalized
