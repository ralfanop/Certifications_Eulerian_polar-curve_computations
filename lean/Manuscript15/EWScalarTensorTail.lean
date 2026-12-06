import Mathlib
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace Manuscript15.EWScalarTensorTail

def tail (D : ℝ → ℝ) (x : ℝ) : ℝ := ∫ w in Ioi x, D w

theorem odd_tail_even (D : ℝ → ℝ) (hc : Continuous D)
    (hi : ∀ x : ℝ, IntegrableOn D (Ioi x))
    (hodd : ∀ x, D (-x) = -D x) : ∀ x, tail D (-x)=tail D x := by
  let P : ℝ → ℝ := fun x => ∫ w in 0..x, D w
  let J : ℝ := ∫ w in Ioi (0:ℝ), D w
  have hP (x : ℝ) : HasDerivAt P (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hlim : Tendsto P atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi 0 (hi 0) tendsto_id
  have htail (x : ℝ) : tail D x=J-P x :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hP y) (hi x) hlim
  have hD (x : ℝ) : HasDerivAt (fun y => P (-y)-P y) 0 x := by
    have hd := (hP (-x)).comp x (hasDerivAt_id x).neg
    have he : D (-x)*(-1)=D x := by rw [hodd]; ring
    rw [he] at hd
    change HasDerivAt ((fun y : ℝ => P (-y)) - P) 0 x
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, sub_self] using hd.sub (hP x)
  intro x
  have he := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt)
    (fun y => (hD y).deriv) x 0
  change P (-x)-P x=P (-(0:ℝ))-P 0 at he
  simp only [neg_zero,sub_self] at he
  rw [htail,htail,sub_eq_zero.mp he]

theorem negative_end_normalization (D : ℝ → ℝ) (hc : Continuous D)
    (hi : ∀ x : ℝ, IntegrableOn D (Ioi x))
    (hodd : ∀ x, D (-x) = -D x) (M : ℝ) :
    Tendsto (fun x => M^2*Real.exp (-tail D x)) atBot (𝓝 (M^2)) := by
  have ht : Tendsto (tail D) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  have hneg : Tendsto (tail D) atBot (𝓝 0) := by
    have he := ht.comp tendsto_neg_atBot_atTop
    exact he.congr (fun x => odd_tail_even D hc hi hodd x)
  have he := (Real.continuous_exp.continuousAt.tendsto.comp hneg.neg).const_mul (M^2)
  simpa [Function.comp_def] using he

theorem integrated_curvature_inequality (D F g : ℝ → ℝ) (b L : ℝ)
    (hL : 0 < L) (hDc : Continuous D)
    (hDi : IntegrableOn D (Ioi b))
    (hF : ∀ x ≥ b, 0 < F x)
    (hder : ∀ x ≥ b, HasDerivAt F (g x) x)
    (hlim : Tendsto F atTop (𝓝 L))
    (hle : ∀ x ≥ b, g x/F x ≤ D x) :
    Real.log (F b/L) ≥ -tail D b := by
  let P : ℝ → ℝ := fun x => ∫ w in b..x, D w
  let H : ℝ → ℝ := fun x => Real.log (F x)-P x
  let J : ℝ := ∫ w in Ioi b, D w
  have hP (x : ℝ) : HasDerivAt P (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (hDc.intervalIntegrable b x)
      hDc.stronglyMeasurable.stronglyMeasurableAtFilter hDc.continuousAt
  have hH (x : ℝ) (hx : x ∈ Ici b) :
      HasDerivAt H (g x/F x-D x) x := by
    have hh := ((Real.hasDerivAt_log (hF x hx).ne').comp x (hder x hx)).sub (hP x)
    change HasDerivAt ((fun y : ℝ => Real.log (F y)) - P) (g x/F x-D x) x
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using hh
  have hPlim : Tendsto P atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral_Ioi b hDi tendsto_id
  have hLog : Tendsto (fun x => Real.log (F x)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hlim
  have hHlim : Tendsto H atTop (𝓝 (Real.log L-J)) := hLog.sub hPlim
  have hn (x : ℝ) (hx : x ∈ Ici b) : g x/F x-D x ≤ 0 :=
    sub_nonpos.mpr (hle x hx)
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hH (fun x hx => hn x (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)))) hHlim
  have hnonpos : (∫ x in Ioi b, g x/F x-D x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn x (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)))
  have hb : H b=Real.log (F b) := by simp [H,P]
  rw [he,hb] at hnonpos
  rw [Real.log_div (hF b le_rfl).ne' hL.ne']
  change -J ≤ Real.log (F b)-Real.log L
  linarith

end Manuscript15.EWScalarTensorTail

#print axioms Manuscript15.EWScalarTensorTail.odd_tail_even
#print axioms Manuscript15.EWScalarTensorTail.negative_end_normalization
#print axioms Manuscript15.EWScalarTensorTail.integrated_curvature_inequality
