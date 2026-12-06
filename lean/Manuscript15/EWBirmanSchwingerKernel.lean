import Mathlib
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Manuscript15.EWBirmanSchwingerKernel

def factor (η : ℝ) (V : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y < x then Real.exp (-η*(x-y))*Real.sqrt (V y) else 0

theorem exponential_tail_integral (c : ℝ) (hc : 0 < c) (y : ℝ) :
    (∫ x in Ioi y, Real.exp (-c*(x-y)))=1/c := by
  let g : ℝ → ℝ := fun x => -Real.exp (-c*(x-y))/c
  have hg (x : ℝ) : HasDerivAt g (Real.exp (-c*(x-y))) x := by
    have hd := ((((hasDerivAt_id x).sub_const y).const_mul (-c)).exp.neg).div_const c
    have he : -(Real.exp (-c*(x-y))*(-c*1))/c=Real.exp (-c*(x-y)) := by
      field_simp [hc.ne'] <;> ring
    simpa only [g,Function.comp_def,Pi.neg_apply,id_eq,he] using hd
  have harg : Tendsto (fun x : ℝ => c*(x-y)) atTop atTop := by
    have hshift : Tendsto (fun x : ℝ => x-y) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+y)] with x hx
      dsimp
      linarith
    exact hshift.const_mul_atTop hc
  have hexp : Tendsto (fun x => Real.exp (-c*(x-y))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  have hlim : Tendsto g atTop (𝓝 0) := by simpa [g] using hexp.neg.div_const c
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (a := y)
    (fun x _ => hg x) (fun x _ => (Real.exp_pos _).le) hlim
  simpa [g, neg_div] using hi

theorem factor_square_integral (η : ℝ) (hη : 0 < η) (V : ℝ → ℝ)
    (hV : ∀ x, 0 ≤ V x) (y : ℝ) :
    (∫ x, (factor η V x y)^2)=V y/(2*η) := by
  have he : (fun x => (factor η V x y)^2) =
      (Ioi y).indicator (fun x => V y*Real.exp (-(2*η)*(x-y))) := by
    funext x
    by_cases hx : y < x
    · simp only [factor,if_pos hx,Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        mul_pow,Real.sq_sqrt (hV y),← Real.exp_nat_mul]
      rw [mul_comm (Real.exp _) (V y)]
      congr 2
      ring
    · simp [factor,hx,Set.indicator_of_notMem (show x ∉ Ioi y from hx)]
  rw [he,integral_indicator measurableSet_Ioi,integral_const_mul,
    exponential_tail_integral (2*η) (by positivity) y]
  ring

theorem factor_iterated_square_integral (η : ℝ) (hη : 0 < η) (V : ℝ → ℝ)
    (hV : ∀ x, 0 ≤ V x) :
    (∫ y, ∫ x, (factor η V x y)^2)=(∫ y,V y)/(2*η) := by
  simp_rw [factor_square_integral η hη V hV]
  simp only [div_eq_mul_inv, integral_mul_const]

end Manuscript15.EWBirmanSchwingerKernel

#print axioms Manuscript15.EWBirmanSchwingerKernel.exponential_tail_integral
#print axioms Manuscript15.EWBirmanSchwingerKernel.factor_square_integral
#print axioms Manuscript15.EWBirmanSchwingerKernel.factor_iterated_square_integral
