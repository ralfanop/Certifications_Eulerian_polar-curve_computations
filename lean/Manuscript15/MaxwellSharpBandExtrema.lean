import Mathlib

/-!
# Sharp band extrema of Maxwell transmission (M15)
The relative Jost remainder of prop:eb-em-jost-remainder is used
with its finite-multipole uniform constant. The pointwise extrema
below concern the flux transmission fractions, not the existence of
the scattering representation. For continuous fractions and a
full-support band measure they agree with the essential extrema.
The two endpoint dominance hypotheses are eventual consequences
of the distinct threshold powers and positive coefficients.
-/
namespace Manuscript15.MaxwellSharpBandExtrema

def bandPowers (T : ℕ → ℝ → ℝ) (L : ℕ) (d : ℝ) : Set ℝ :=
  {y | ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ ∃ x : ℝ,
    x ∈ Set.Icc d (2*d) ∧ y = T l x}

/-- The maximum multipole controls the lower band endpoint
to the same relative accuracy as the Jost estimate. -/
theorem band_min_sandwich (T : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (L : ℕ) (d e : ℝ) (hL : 1 ≤ L) (hd : 0 < d)
    (he : 0 ≤ e) (he1 : e < 1)
    (hC : ∀ l, 1 ≤ l → l ≤ L → 0 < C l)
    (hdom : ∀ l, 1 ≤ l → l ≤ L →
      C L*d^(4*L+2) ≤ C l*d^(4*l+2))
    (hJ : ∀ l, 1 ≤ l → l ≤ L → ∀ x ∈ Set.Icc d (2*d),
      (1-e)*(C l*x^(4*l+2)) ≤ T l x ∧
      T l x ≤ (1+e)*(C l*x^(4*l+2))) :
    (1-e)*(C L*d^(4*L+2)) ≤ sInf (bandPowers T L d) ∧
    sInf (bandPowers T L d) ≤ (1+e)*(C L*d^(4*L+2)) := by
  have hx : d ∈ Set.Icc d (2*d) := ⟨le_rfl, by linarith⟩
  have hm : T L d ∈ bandPowers T L d := ⟨L,hL,le_rfl,d,hx,rfl⟩
  have hne : (bandPowers T L d).Nonempty := ⟨_,hm⟩
  have hlo : ∀ y ∈ bandPowers T L d, (1-e)*(C L*d^(4*L+2)) ≤ y := by
    intro y hy
    obtain ⟨l,hl,hlL,x,hx',rfl⟩ := hy
    have hpow : d^(4*l+2) ≤ x^(4*l+2) :=
      pow_le_pow_left₀ hd.le hx'.1 _
    have hcx := mul_le_mul_of_nonneg_left hpow (hC l hl hlL).le
    calc
      (1-e)*(C L*d^(4*L+2)) ≤ (1-e)*(C l*d^(4*l+2)) :=
        mul_le_mul_of_nonneg_left (hdom l hl hlL) (by linarith)
      _ ≤ (1-e)*(C l*x^(4*l+2)) :=
        mul_le_mul_of_nonneg_left hcx (by linarith)
      _ ≤ T l x := (hJ l hl hlL x hx').1
  have hb : BddBelow (bandPowers T L d) := ⟨_,hlo⟩
  exact ⟨le_csInf hne hlo, (csInf_le hb hm).trans (hJ L hL le_rfl d hx).2⟩

/-- The dipole controls the upper band endpoint, including the factor
2 in the width of the band. -/
theorem band_max_sandwich (T : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (L : ℕ) (d e : ℝ) (hL : 1 ≤ L) (hd : 0 < d)
    (he : 0 ≤ e) (he1 : e < 1)
    (hC : ∀ l, 1 ≤ l → l ≤ L → 0 < C l)
    (hdom : ∀ l, 1 ≤ l → l ≤ L →
      C l*(2*d)^(4*l+2) ≤ C 1*(2*d)^6)
    (hJ : ∀ l, 1 ≤ l → l ≤ L → ∀ x ∈ Set.Icc d (2*d),
      (1-e)*(C l*x^(4*l+2)) ≤ T l x ∧
      T l x ≤ (1+e)*(C l*x^(4*l+2))) :
    (1-e)*(C 1*(2*d)^6) ≤ sSup (bandPowers T L d) ∧
    sSup (bandPowers T L d) ≤ (1+e)*(C 1*(2*d)^6) := by
  have hx : 2*d ∈ Set.Icc d (2*d) := ⟨by linarith,le_rfl⟩
  have hm : T 1 (2*d) ∈ bandPowers T L d := ⟨1,le_rfl,hL,2*d,hx,rfl⟩
  have hne : (bandPowers T L d).Nonempty := ⟨_,hm⟩
  have hhi : ∀ y ∈ bandPowers T L d, y ≤ (1+e)*(C 1*(2*d)^6) := by
    intro y hy
    obtain ⟨l,hl,hlL,x,hx',rfl⟩ := hy
    have hpow : x^(4*l+2) ≤ (2*d)^(4*l+2) :=
      pow_le_pow_left₀ (hd.le.trans hx'.1) hx'.2 _
    have hcx := mul_le_mul_of_nonneg_left hpow (hC l hl hlL).le
    calc
      T l x ≤ (1+e)*(C l*x^(4*l+2)) := (hJ l hl hlL x hx').2
      _ ≤ (1+e)*(C l*(2*d)^(4*l+2)) :=
        mul_le_mul_of_nonneg_left hcx (by linarith)
      _ ≤ (1+e)*(C 1*(2*d)^6) :=
        mul_le_mul_of_nonneg_left (hdom l hl hlL) (by linarith)
  have hb : BddAbove (bandPowers T L d) := ⟨_,hhi⟩
  have hlo := (hJ 1 le_rfl hL (2*d) hx).1
  exact ⟨(by norm_num at hlo; exact hlo.trans (le_csSup hb hm)),
    csSup_le hne hhi⟩

/-- Relative error after division by the nonzero threshold-weighted
incident energy. Applies to every nonzero packet. -/
theorem packet_normalized_defect (P W e : ℝ) (hW : 0 < W)
    (hlo : (1-e)*W ≤ P) (hhi : P ≤ (1+e)*W) :
    |P/W-1| ≤ e := by
  have h1 : 1-e ≤ P/W := (le_div_iff₀ hW).2 hlo
  have h2 : P/W ≤ 1+e := (div_le_iff₀ hW).2 hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Manuscript15.MaxwellSharpBandExtrema

#print axioms Manuscript15.MaxwellSharpBandExtrema.band_min_sandwich
#print axioms Manuscript15.MaxwellSharpBandExtrema.band_max_sandwich
#print axioms Manuscript15.MaxwellSharpBandExtrema.packet_normalized_defect
