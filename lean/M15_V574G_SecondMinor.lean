import M15_V574G_StripScattering

/-! Failure of absolute integrability already at the second outgoing
Fredholm minor on the original Eulerian measure. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology Matrix
namespace M15.Jost522.Fredholm.ComplexWave

theorem outgoingRaw_symm (q : ℂ) (x y : ℝ) :
    outgoingRaw q x y = outgoingRaw q y x := by
  rw [outgoingRaw,outgoingRaw,abs_sub_comm]

theorem secondMinor_exact (q : ℂ) (x : TupleSpace 2) :
    allPhysicalMinor q (fun _ => 1) x =
      (Complex.I/(2*q))^2*(1-Complex.exp (2*Complex.I*q*((|x 0-x 1|:ℝ):ℂ))) := by
  unfold allPhysicalMinor
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply,mul_one,outgoingRaw_diag]
  rw [outgoingRaw_symm q (x 1) (x 0), outgoingRaw]
  have he : Complex.exp (Complex.I*q*((|x 0-x 1|:ℝ):ℂ))*Complex.exp (Complex.I*q*((|x 0-x 1|:ℝ):ℂ)) =
      Complex.exp (2*Complex.I*q*((|x 0-x 1|:ℝ):ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← he]
  ring

end M15.Jost522.Fredholm.ComplexWave

namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
variable (g : Generator)
local notation "ν" => g.scatteringProfile.measure

theorem secondMinor_row_not_integrable (q : ℂ) (hq : q ∈ lowerHalf) (x : ℝ) :
    ¬ Integrable (fun y : ℝ => allPhysicalMinor q (fun _ => 1) ![x,y]) ν := by
  intro hi
  let c := (Complex.I/(2*q))^2
  have hc : c ≠ 0 := pow_ne_zero _ (div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (lowerHalf_nonzero hq)))
  have hi' : Integrable (fun y : ℝ => c*(1-Complex.exp (2*Complex.I*q*((|x-y|:ℝ):ℂ)))) ν := by
    simpa only [secondMinor_exact,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one] using hi
  have h2 := ((integrable_const (1:ℂ)).sub (hi'.const_mul c⁻¹)).const_mul (Complex.I/(2*(2*q)))
  have he : (fun y : ℝ => (Complex.I/(2*(2*q)))*(1-c⁻¹*(c*(1-Complex.exp (2*Complex.I*q*((|x-y|:ℝ):ℂ)))))) =
      outgoingRaw (2*q) x := by
    funext y
    rw [← mul_assoc c⁻¹ c,inv_mul_cancel₀ hc,one_mul,sub_sub_cancel]
    unfold outgoingRaw
    congr 2
    ring
  change Integrable (fun y : ℝ => (Complex.I/(2*(2*q)))*(1-c⁻¹*(c*(1-Complex.exp (2*Complex.I*q*((|x-y|:ℝ):ℂ)))))) ν at h2
  rw [he] at h2
  exact g.outgoingRaw_row_not_integrable (2*q) (by
    change (2*q).im < 0
    norm_num [Complex.mul_im]
    have h : q.im < 0 := hq
    linarith) x h2

theorem secondMinor_not_integrable (q : ℂ) (hq : q ∈ lowerHalf) :
    ¬ Integrable (allPhysicalMinor q (fun _ => 1) (n:=2)) (productMeasure 2 ν) := by
  intro hi
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hp : MeasurePreserving e (productMeasure 2 ν) (g.scatteringProfile.measure.prod ν) :=
    measurePreserving_piFinTwo (fun _ => ν)
  have hh := ( (MeasurePreserving.symm e hp).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  have hprod := hh.prod_right_ae
  have hfalse : ∀ᵐ _ : ℝ ∂ν, False := by
    filter_upwards [hprod] with x hx
    apply g.secondMinor_row_not_integrable q hq x
    convert hx using 1
  exact g.scatteringProfile.measure_univ_ne_zero (by simpa [ae_iff] using hfalse)

end M15.Normalized.Generator
