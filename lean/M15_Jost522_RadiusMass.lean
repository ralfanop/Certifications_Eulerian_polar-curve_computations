import M15_Jost522_WeightedApex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A strict mass bound for the even proper-distance radius. The proof
uses FTC on the half-line, not a numerical approximation. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace M15.Jost522.Fredholm

def radialV (r q : ℝ → ℝ) (x : ℝ) := q x/r x

def radialCorrection (r p : ℝ → ℝ) (x : ℝ) := p x*(1-p x)/r x^2

def radialFlux (r p : ℝ → ℝ) (x : ℝ) := (p x-1)/r x

theorem radialFlux_deriv (r p q : ℝ → ℝ) (x : ℝ)
    (hr : HasDerivAt r (p x) x) (hp : HasDerivAt p (q x) x) (hpos : 0 < r x) :
    HasDerivAt (radialFlux r p) (radialV r q x+radialCorrection r p x) x := by
  have h := (hp.sub_const 1).div hr hpos.ne'
  convert h using 1
  unfold radialV radialCorrection
  field_simp [hpos.ne']
  ring

theorem radius_half_mass_lt_one (r p q : ℝ → ℝ)
    (hr : ∀ x ≥ 0, HasDerivAt r (p x) x)
    (hp : ∀ x ≥ 0, HasDerivAt p (q x) x)
    (hpos : ∀ x ≥ 0, 0 < r x)
    (hq : ∀ x ≥ 0, 0 ≤ q x)
    (hp0 : p 0 = 0) (hr0 : r 0 = 1)
    (hpRange : ∀ x > 0, 0 < p x ∧ p x < 1)
    (hlimit : Tendsto (radialFlux r p) atTop (𝓝 0))
    (hv : IntegrableOn (radialV r q) (Ioi 0)) :
    (∫ x in Ioi 0, radialV r q x) < 1 := by
  let c := radialCorrection r p
  have hcpos (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : 0 < c x := by
    have hp' := hpRange x hx
    unfold c radialCorrection
    exact div_pos (mul_pos hp'.1 (sub_pos.mpr hp'.2)) (pow_pos (hpos x (le_of_lt hx)) _)
  have hder (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      HasDerivAt (radialFlux r p) (radialV r q x+c x) x :=
    radialFlux_deriv r p q x (hr x hx) (hp x hx) (hpos x hx)
  have hnonneg (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ radialV r q x+c x :=
    add_nonneg (div_nonneg (hq x (le_of_lt hx)) (hpos x (le_of_lt hx)).le) (hcpos x hx).le
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hnonneg hlimit
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hder hnonneg hlimit
  have hc : IntegrableOn c (Ioi 0) := by
    have hfun : (fun x => radialV r q x+c x) - radialV r q = c := by
      funext x
      simp [Pi.sub_apply]
    rw [← hfun]
    exact hi.sub hv
  have hcp : 0 < ∫ x in Ioi 0, c x := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hc).2
    ·
      calc
        0 < (volume : Measure ℝ).restrict (Ioi 0) (Ioo 1 2) := by
          rw [Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr]
          · simp [Real.volume_Ioo]
          · intro x hx; exact zero_lt_one.trans hx.1
        _ ≤ _ := measure_mono (fun x hx => (hcpos x (zero_lt_one.trans hx.1)).ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hcpos x hx).le
  change (∫ x in Ioi 0, radialV r q x+c x) = _ at hI
  rw [integral_add hv hc] at hI
  rw [radialFlux,hp0,hr0] at hI
  norm_num at hI
  linarith

theorem even_radius_mass_lt_two (r p q : ℝ → ℝ)
    (hr : ∀ x ≥ 0, HasDerivAt r (p x) x)
    (hp : ∀ x ≥ 0, HasDerivAt p (q x) x)
    (hpos : ∀ x ≥ 0, 0 < r x)
    (hq : ∀ x ≥ 0, 0 ≤ q x)
    (hp0 : p 0 = 0) (hr0 : r 0 = 1)
    (hpRange : ∀ x > 0, 0 < p x ∧ p x < 1)
    (hlimit : Tendsto (radialFlux r p) atTop (𝓝 0))
    (hv : IntegrableOn (radialV r q) (Ioi 0))
    (heven : ∀ x, radialV r q |x| = radialV r q x) :
    (∫ x, radialV r q x) < 2 := by
  have h := radius_half_mass_lt_one r p q hr hp hpos hq hp0 hr0 hpRange hlimit hv
  have he : (∫ x, radialV r q x) = 2*∫ x in Ioi 0, radialV r q x := by
    simpa only [heven] using (integral_comp_abs (f := radialV r q))
  rw [he]
  linarith

end M15.Jost522.Fredholm
