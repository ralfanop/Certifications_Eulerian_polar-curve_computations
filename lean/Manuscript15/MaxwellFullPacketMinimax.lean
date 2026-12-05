import Mathlib

/-!
# Deterministic minimax recovery on the full flux spectral packet space
The Maxwell scattering multiplier on a finite multipole band bounded
away from zero is represented by a real-linear equivalence (restriction
of complex scalars is sufficient). Its lower gain is the infimum over
all unit packets; no minimising eigenvector is assumed. The physical
identification of this infimum with the essential infimum of modal
transmission moduli uses the flux spectral representation and remains
separate from this theorem.
-/
namespace Manuscript15.MaxwellFullPacketMinimax

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def unitGains (T : E ≃ₗ[ℝ] F) : Set ℝ :=
  Set.range (fun u : {u : E // ‖u‖ = 1} => ‖T u.val‖)

noncomputable def minimumGain (T : E ≃ₗ[ℝ] F) : ℝ :=
  sInf (unitGains T)

private theorem unitGains_bddBelow (T : E ≃ₗ[ℝ] F) :
    BddBelow (unitGains T) := by
  refine ⟨0, ?_⟩
  rintro y ⟨u, rfl⟩
  exact norm_nonneg _

/-- The actual infimum of unit gains bounds every packet, including
arbitrary superpositions of frequencies and polarisation sectors. -/
theorem minimumGain_mul_norm_le (T : E ≃ₗ[ℝ] F) (f : E) :
    minimumGain T * ‖f‖ ≤ ‖T f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let u : E := ‖f‖⁻¹ • f
  have hu : ‖u‖ = 1 := by
    change ‖‖f‖⁻¹ • f‖ = 1
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hmem : ‖T u‖ ∈ unitGains T := ⟨⟨u,hu⟩,rfl⟩
  have h := csInf_le (unitGains_bddBelow T) hmem
  change minimumGain T ≤ ‖T u‖ at h
  have huT : ‖T u‖ = ‖T f‖ / ‖f‖ := by
    change ‖T (‖f‖⁻¹ • f)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le)]
    rw [div_eq_mul_inv, mul_comm]
  rw [huT] at h
  exact (le_div_iff₀ hn).mp h

/-- Exact inverse is bounded by the reciprocal minimum gain, without
any assumption that an extremal unit packet exists. -/
theorem inverse_packet_noise (T : E ≃ₗ[ℝ] F)
    (hs : 0 < minimumGain T) (f : E) (n : F) :
    ‖T.symm (T f+n)-f‖ ≤ ‖n‖ / minimumGain T := by
  have hb := minimumGain_mul_norm_le T (T.symm n)
  rw [LinearEquiv.apply_symm_apply] at hb
  have h : T.symm (T f+n)-f = T.symm n := by
    rw [map_add, LinearEquiv.symm_apply_apply]
    abel
  rw [h]
  apply (le_div_iff₀ hs).2
  simpa only [mul_comm] using hb

/-- Sharp lower bound for arbitrary estimators, based on an
approximately least-transmitted unit packet, not an eigenvector. -/
theorem packet_minimax_lower (T : E ≃ₗ[ℝ] F)
    (hne : (unitGains T).Nonempty) (hs : 0 < minimumGain T)
    (M eps r : ℝ) (hM : 0 ≤ M) (heps : 0 ≤ eps) (D : F → E)
    (hD : ∀ f n, ‖f‖ ≤ M → ‖n‖ ≤ eps → ‖D (T f+n)-f‖ ≤ r) :
    min M (eps/minimumGain T) ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans
    (hD 0 0 (by simpa using hM) (by simpa using heps))
  by_contra! hr
  let d := (r + min M (eps/minimumGain T))/2
  have hrd : r < d := by dsimp [d]; linarith
  have hd : 0 < d := hr0.trans_lt hrd
  have hdmin : d < min M (eps/minimumGain T) := by dsimp [d]; linarith
  have hdM : d < M := hdmin.trans_le (min_le_left _ _)
  have hde : d < eps/minimumGain T := hdmin.trans_le (min_le_right _ _)
  have hq : minimumGain T < eps/d := by
    apply (lt_div_iff₀ hd).2
    have hh := (lt_div_iff₀ hs).mp hde
    simpa only [mul_comm] using hh
  have hq' : sInf (unitGains T) < eps/d := hq
  obtain ⟨z,hz,hzq⟩ := exists_lt_of_csInf_lt hne hq'
  obtain ⟨u,rfl⟩ := hz
  let v : E := d • u.val
  have hv : ‖v‖ = d := by
    change ‖d • u.val‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, u.property, mul_one]
  have hvM : ‖v‖ ≤ M := by rw [hv]; exact hdM.le
  have hnv : ‖T v‖ ≤ eps := by
    change ‖T (d • u.val)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_comm]
    exact ((lt_div_iff₀ hd).mp hzq).le
  have h₁ := hD v (-(T v)) hvM (by simpa only [norm_neg] using hnv)
  have h₂ := hD (-v) (T v) (by simpa only [norm_neg] using hvM) hnv
  rw [add_neg_cancel] at h₁
  rw [map_neg, neg_add_cancel, sub_neg_eq_add] at h₂
  have heq : (2 : ℝ) • v = (D 0+v)-(D 0-v) := by
    rw [two_smul]
    abel
  have htri := norm_sub_le (D 0+v) (D 0-v)
  rw [← heq, norm_smul, hv, Real.norm_eq_abs] at htri
  norm_num at htri
  linarith

/-- Attainment of the sharp minimax radius on the entire packet space. -/
theorem packet_minimax_attained (T : E ≃ₗ[ℝ] F)
    (hs : 0 < minimumGain T) (M eps : ℝ) (hM : 0 ≤ M) (heps : 0 ≤ eps) :
    ∃ D : F → E, ∀ f n, ‖f‖ ≤ M → ‖n‖ ≤ eps →
      ‖D (T f+n)-f‖ ≤ min M (eps/minimumGain T) := by
  by_cases h : M ≤ eps/minimumGain T
  · refine ⟨fun _ => 0, ?_⟩
    intro f n hf hn
    simpa only [zero_sub, norm_neg, min_eq_left h] using hf
  · refine ⟨fun y => T.symm y, ?_⟩
    intro f n hf hn
    rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    exact (inverse_packet_noise T hs f n).trans
      (div_le_div_of_nonneg_right hn hs.le)

end Manuscript15.MaxwellFullPacketMinimax

#print axioms Manuscript15.MaxwellFullPacketMinimax.minimumGain_mul_norm_le
#print axioms Manuscript15.MaxwellFullPacketMinimax.inverse_packet_noise
#print axioms Manuscript15.MaxwellFullPacketMinimax.packet_minimax_lower
#print axioms Manuscript15.MaxwellFullPacketMinimax.packet_minimax_attained
