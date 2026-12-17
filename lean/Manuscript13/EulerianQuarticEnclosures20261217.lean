import Manuscript13.EulerianSymmetricQuartic20261216
import Manuscript13.EulerianAGMEnclosures20261216
/-! Transfer the certified finite AGM enclosures to the dimensionless
self-reciprocal quartic integral. Bounds are for the actual integral. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace Manuscript13.EulerianQuarticEnclosures20261217
noncomputable section
open Manuscript13.CrossThroatAGM20261129
open Manuscript13.EulerianSymmetricQuartic20261216
open Manuscript13.EulerianAGMEnclosures20261216

theorem quartic_mass_identity (c : ℝ≥0) (hc : 0<c) :
    throatMass c=Real.sqrt (c:ℝ)*quarticPeriod c := by
  have hr : 0<(c:ℝ) := by exact_mod_cast hc
  rw [quarticPeriod_scaled c hr,throatMass,← mul_assoc,← pow_two,Real.sq_sqrt hr.le]

theorem quartic_mass_quotient (c : ℝ≥0) (hc : 0<c) :
    quarticPeriod c=throatMass c/Real.sqrt (c:ℝ) := by
  have hp : 0<Real.sqrt (c:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hc)
  apply (eq_div_iff hp.ne').2
  rw [quartic_mass_identity c hc]
  ring

def quarticLower (c : ℝ≥0) (n : ℕ) : ℝ := lowerMass c n/Real.sqrt (c:ℝ)
def quarticUpper (c : ℝ≥0) (n : ℕ) : ℝ := upperMass c n/Real.sqrt (c:ℝ)

theorem quarticLower_positive (c : ℝ≥0) (hc : 0<c) (n : ℕ) :
    0<quarticLower c n :=
  div_pos (lowerMass_positive c hc n) (Real.sqrt_pos.2 (by exact_mod_cast hc))

theorem quarticLower_le (c : ℝ≥0) (hc : 0<c) (n : ℕ) :
    quarticLower c n≤quarticPeriod c := by
  rw [quartic_mass_quotient c hc]
  exact div_le_div_of_nonneg_right (lowerMass_le c hc n) (Real.sqrt_nonneg _)

theorem quarticUpper_ge (c : ℝ≥0) (hc : 0<c) (n : ℕ) :
    quarticPeriod c≤quarticUpper c n := by
  rw [quartic_mass_quotient c hc]
  exact div_le_div_of_nonneg_right (upperMass_ge c hc n) (Real.sqrt_nonneg _)

theorem quarticLower_mono (c : ℝ≥0) (hc : 0<c) : Monotone (quarticLower c) := by
  intro n m h
  exact div_le_div_of_nonneg_right (lowerMass_mono c hc h) (Real.sqrt_nonneg _)

theorem quarticUpper_antitone (c : ℝ≥0) (hc : 0<c) : Antitone (quarticUpper c) := by
  intro n m h
  exact div_le_div_of_nonneg_right (upperMass_antitone c hc h) (Real.sqrt_nonneg _)

theorem quartic_interval_contains (c : ℝ≥0) (hc : 0<c) (n : ℕ) :
    quarticPeriod c∈Icc (quarticLower c n) (quarticUpper c n) :=
  ⟨quarticLower_le c hc n,quarticUpper_ge c hc n⟩

theorem quartic_interval_nested (c : ℝ≥0) (hc : 0<c) (n m : ℕ) (h : n ≤ m) :
    Set.Icc (quarticLower c m) (quarticUpper c m) ⊆ Set.Icc (quarticLower c n) (quarticUpper c n) := by
  intro x hx
  exact ⟨(quarticLower_mono c hc h).trans hx.1,hx.2.trans (quarticUpper_antitone c hc h)⟩

theorem quarticLower_limit (c : ℝ≥0) (hc : 0<c) :
    Tendsto (quarticLower c) atTop (𝓝 (quarticPeriod c)) := by
  rw [quartic_mass_quotient c hc]
  exact (lowerMass_limit c hc).div_const _

theorem quarticUpper_limit (c : ℝ≥0) (hc : 0<c) :
    Tendsto (quarticUpper c) atTop (𝓝 (quarticPeriod c)) := by
  rw [quartic_mass_quotient c hc]
  exact (upperMass_limit c hc).div_const _

def quarticWidth (c : ℝ≥0) (n : ℕ) : ℝ := quarticUpper c n-quarticLower c n

theorem quarticWidth_eq (c : ℝ≥0) (n : ℕ) :
    quarticWidth c n=enclosureWidth c n/Real.sqrt (c:ℝ) := by
  unfold quarticWidth quarticUpper quarticLower enclosureWidth
  rw [sub_div]

theorem quarticWidth_nonneg (c : ℝ≥0) (hc : 0<c) (n : ℕ) : 0≤quarticWidth c n :=
  sub_nonneg.mpr ((quarticLower_le c hc n).trans (quarticUpper_ge c hc n))

theorem quarticWidth_antitone (c : ℝ≥0) (hc : 0<c) : Antitone (quarticWidth c) := by
  intro n m h
  rw [quarticWidth_eq,quarticWidth_eq]
  exact div_le_div_of_nonneg_right (enclosureWidth_antitone c hc h) (Real.sqrt_nonneg _)

theorem quarticWidth_limit (c : ℝ≥0) (hc : 0<c) :
    Tendsto (quarticWidth c) atTop (𝓝 0) := by
  change Tendsto (fun n => quarticWidth c n) atTop (𝓝 0)
  simp_rw [quarticWidth_eq]
  simpa only [zero_div] using (enclosureWidth_limit c hc).div_const (Real.sqrt (c:ℝ))

def quarticMidpoint (c : ℝ≥0) (n : ℕ) : ℝ := massMidpoint c n/Real.sqrt (c:ℝ)

theorem quarticMidpoint_error (c : ℝ≥0) (hc : 0<c) (n : ℕ) :
    |quarticMidpoint c n-quarticPeriod c|≤quarticWidth c n/2 := by
  rw [quarticMidpoint,quartic_mass_quotient c hc,← sub_div,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),quarticWidth_eq]
  have h := div_le_div_of_nonneg_right (massMidpoint_error c hc n) (Real.sqrt_nonneg (c:ℝ))
  convert h using 1 <;> ring

theorem quarticMidpoint_limit (c : ℝ≥0) (hc : 0<c) :
    Tendsto (quarticMidpoint c) atTop (𝓝 (quarticPeriod c)) := by
  rw [quartic_mass_quotient c hc]
  exact (massMidpoint_limit c hc).div_const _

theorem quartic_relative_error (c : ℝ≥0) (hc : 0<c) (n : ℕ) :
    |quarticMidpoint c n-quarticPeriod c|/quarticPeriod c≤
      quarticWidth c n/(2*quarticLower c n) := by
  have hp := quarticPeriod_positive c hc
  have hl := quarticLower_positive c hc n
  calc
    _ ≤ (quarticWidth c n/2)/quarticPeriod c :=
      div_le_div_of_nonneg_right (quarticMidpoint_error c hc n) hp.le
    _ ≤ (quarticWidth c n/2)/quarticLower c n :=
      div_le_div_of_nonneg_left (by have := quarticWidth_nonneg c hc n; positivity) hl (quarticLower_le c hc n)
    _ = _ := by ring

theorem quartic_absolute_tolerance (c : ℝ≥0) (hc : 0<c) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, |quarticMidpoint c n-quarticPeriod c|≤ε := by
  have h := (quarticWidth_limit c hc).eventually (gt_mem_nhds (show (0:ℝ)<2*ε by linarith))
  filter_upwards [h] with n hn
  linarith [quarticMidpoint_error c hc n]

theorem quartic_first_lower (c : ℝ≥0) (hc : 0<c) :
    Real.pi*Real.sqrt (c:ℝ)/(1+(c:ℝ))≤quarticPeriod c := by
  have hr : 0<(c:ℝ) := by exact_mod_cast hc
  have hs := Real.sqrt_pos.2 hr
  have h := (mass_first_bracket c hc).1
  rw [quartic_mass_quotient c hc]
  apply (le_div_iff₀ hs).2
  have he : Real.pi*Real.sqrt (c:ℝ)/(1+(c:ℝ))*Real.sqrt (c:ℝ) =
      (c:ℝ)*Real.pi/(1+(c:ℝ)) := by
    field_simp [show 1+(c:ℝ) ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt hr.le]
  rw [he]
  exact h

theorem quartic_bracket_first (c : ℝ≥0) (hc : 0<c) :
    Real.pi*Real.sqrt (c:ℝ)/(1+(c:ℝ))≤quarticPeriod c ∧ quarticPeriod c≤Real.pi/2 :=
  ⟨quartic_first_lower c hc,quarticPeriod_upper c (by exact_mod_cast hc)⟩

end
end Manuscript13.EulerianQuarticEnclosures20261217
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_mass_identity
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_mass_quotient
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticLower
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticUpper
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticLower_positive
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticLower_le
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticUpper_ge
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticLower_mono
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticUpper_antitone
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_interval_contains
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_interval_nested
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticLower_limit
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticUpper_limit
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticWidth
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticWidth_eq
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticWidth_nonneg
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticWidth_antitone
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticWidth_limit
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticMidpoint
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticMidpoint_error
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quarticMidpoint_limit
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_relative_error
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_absolute_tolerance
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_first_lower
#print axioms Manuscript13.EulerianQuarticEnclosures20261217.quartic_bracket_first
