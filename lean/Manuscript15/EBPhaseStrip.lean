import Mathlib
noncomputable section
namespace Manuscript15.EBPhaseStrip
def psi (x : ℝ) := Real.pi-2*Real.arctan x
theorem psi_pos (x : ℝ) : 0 < psi x := by
  unfold psi
  linarith [Real.arctan_lt_pi_div_two x]
theorem psi_lt (x : ℝ) : psi x < 2*Real.pi := by
  unfold psi
  linarith [Real.neg_pi_div_two_lt_arctan x]
theorem psi_surj (y : ℝ) (h0 : 0 < y) (h1 : y < 2*Real.pi) :
    ∃ x : ℝ, psi x=y := by
  refine ⟨Real.tan ((Real.pi-y)/2),?_⟩
  unfold psi
  rw [Real.arctan_tan (by linarith) (by linarith)]
  ring
theorem phase_uniform_iff (a : ℝ) (ha : 0 ≤ a) :
    (∃ e : ℝ, 0 < e ∧ ∀ x, a*psi x ≤ Real.pi-e) ↔ a < 1/2 := by
  constructor
  · rintro ⟨e,he,h⟩
    by_contra! hn
    have hpi := Real.pi_pos
    let t := min Real.pi (e/(a+1))
    have ht : 0 < t := lt_min hpi (div_pos he (by linarith))
    have ht' : t ≤ Real.pi := min_le_left _ _
    have hb : t ≤ e/(a+1) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < a+1 by linarith)).mp hb
    obtain ⟨x,hx⟩ := psi_surj (2*Real.pi-t) (by linarith) (by linarith)
    have hh := h x
    rw [hx] at hh
    have hpos := mul_nonneg (sub_nonneg.mpr hn) hpi.le
    nlinarith
  · intro h
    refine ⟨Real.pi-2*a*Real.pi, ?_,fun x => ?_⟩
    · nlinarith [mul_pos (sub_pos.mpr h) Real.pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_left (psi_lt x).le ha]
theorem ks_strip (eta : ℝ) :
    (∃ e : ℝ, 0 < e ∧ ∀ x, 4*|eta| * psi x ≤ Real.pi-e) ↔ |eta| < 1/8 := by
  rw [phase_uniform_iff (4*|eta|) (by positivity)]
  constructor <;> intro h <;> linarith
theorem maxwell_strip (eta : ℝ) :
    (∃ e : ℝ, 0 < e ∧ ∀ x, 2*|eta| * psi x ≤ Real.pi-e) ↔ |eta| < 1/4 := by
  rw [phase_uniform_iff (2*|eta|) (by positivity)]
  constructor <;> intro h <;> linarith
theorem endpoint_strict (x : ℝ) : (1/2:ℝ)*psi x < Real.pi := by
  linarith [psi_lt x]
end Manuscript15.EBPhaseStrip
#print axioms Manuscript15.EBPhaseStrip.psi_pos
#print axioms Manuscript15.EBPhaseStrip.psi_lt
#print axioms Manuscript15.EBPhaseStrip.psi_surj
#print axioms Manuscript15.EBPhaseStrip.phase_uniform_iff
#print axioms Manuscript15.EBPhaseStrip.ks_strip
#print axioms Manuscript15.EBPhaseStrip.maxwell_strip
#print axioms Manuscript15.EBPhaseStrip.endpoint_strict
