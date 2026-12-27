import M15_V607O_EntireResummation

/-! An a posteriori stopping test for simultaneous reciprocal ratios.
The test uses only the computed homogeneous pair and its common error
bound, never an assumed lower bound on the unknown exact pair. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

def computedDenominator (a b : ℂ) : ℝ := min 1 (min ‖a‖ ‖b‖)
def computedMagnitude (a b : ℂ) : ℝ := 1+‖a‖+‖b‖

def quotientCertificate (a b : ℂ) (E ε : ℝ) : Prop :=
  let d := computedDenominator a b
  let M := computedMagnitude a b
  0<d ∧ E≤d/2 ∧ 2*E*(d+M)≤ε*d^2

theorem computedDenominator_pos {a b : ℂ} (ha : a≠0) (hb : b≠0) :
    0<computedDenominator a b :=
  lt_min zero_lt_one (lt_min (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))

theorem computedDenominator_le_left (a b : ℂ) : computedDenominator a b≤‖a‖ :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem computedDenominator_le_right (a b : ℂ) : computedDenominator a b≤‖b‖ :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem computedMagnitude_ge_left (a b : ℂ) : ‖a‖≤computedMagnitude a b := by
  unfold computedMagnitude; linarith [norm_nonneg b]

theorem computedMagnitude_ge_right (a b : ℂ) : ‖b‖≤computedMagnitude a b := by
  unfold computedMagnitude; linarith [norm_nonneg a]

theorem quotientCertificate_sound {a b A B : ℂ} {E ε : ℝ}
    (h : quotientCertificate a b E ε) (hA : ‖A-a‖≤E) (hB : ‖B-b‖≤E) :
    a≠0 ∧ b≠0 ∧ A≠0 ∧ B≠0 ∧
      ‖B/A-b/a‖≤ε ∧ ‖A/B-a/b‖≤ε := by
  let d := computedDenominator a b
  let M := computedMagnitude a b
  obtain ⟨hd,hsmall,hcert⟩ := h
  change 0<d at hd
  change E≤d/2 at hsmall
  change 2*E*(d+M)≤ε*d^2 at hcert
  have ha := norm_pos_iff.mp (hd.trans_le (computedDenominator_le_left a b))
  have hb := norm_pos_iff.mp (hd.trans_le (computedDenominator_le_right a b))
  obtain ⟨hAn,hI⟩ := quotient_perturbation_bound hd (computedDenominator_le_left a b)
    (hA.trans hsmall) hA hB (computedMagnitude_ge_right a b)
  obtain ⟨hBn,hH⟩ := quotient_perturbation_bound hd (computedDenominator_le_right a b)
    (hB.trans hsmall) hB hA (computedMagnitude_ge_left a b)
  have he : 2*E/d+2*M*E/d^2≤ε := by
    -- use the same positive denominator in the two terms
    have heq : 2*E/d+2*M*E/d^2=2*E*(d+M)/d^2 := by field_simp [hd.ne']; ring
    rw [heq]
    exact (div_le_iff₀ (by positivity : 0<d^2)).mpr hcert
  exact ⟨ha,hb,hAn,hBn,hI.trans he,hH.trans he⟩

/-- Existence is proved from convergence, but testing the certificate
does not require the exact limiting values. -/
theorem quotientCertificate_eventually {a b : ℕ→ℂ} {A B : ℂ} {E : ℕ→ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hE : Tendsto E atTop (𝓝 0)) (hA : A≠0) (hB : B≠0) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, quotientCertificate (a N) (b N) (E N) ε := by
  let d := fun N => computedDenominator (a N) (b N)
  let M := fun N => computedMagnitude (a N) (b N)
  let D := computedDenominator A B
  let C := computedMagnitude A B
  have hd : Tendsto d atTop (𝓝 D) := tendsto_const_nhds.min (ha.norm.min hb.norm)
  have hm : Tendsto M atTop (𝓝 C) := (tendsto_const_nhds.add ha.norm).add hb.norm
  have hD : 0<D := computedDenominator_pos hA hB
  have h1 := tendsto_const_nhds.eventually_lt hd hD
  have h2 := hE.eventually_lt (hd.div_const 2) (show 0<D/2 by positivity)
  have h3 : Tendsto (fun N => 2*E N*(d N+M N)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hE.const_mul 2).mul (hd.add hm)
  have h4 := h3.eventually_lt ((hd.pow 2).const_mul ε) (show 0<ε*D^2 by positivity)
  filter_upwards [h1,h2,h4] with N hn1 hn2 hn3
  exact ⟨hn1,hn2.le,hn3.le⟩

end M15.Threshold
