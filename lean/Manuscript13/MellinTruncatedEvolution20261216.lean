import Manuscript13.MellinDilationGenerator20261129

/-! Quantitative short-time expansion of the actual Mellin evolution
on an arbitrary angular-frequency interval. The exponential remainder
estimates are imported from Mathlib. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Manuscript13.MellinTruncatedEvolution20261216
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124 (H mellinFourier mulOperator mulOperator_ae mulOperator_norm_le)
open Manuscript13.MellinDilationGenerator20261129

def angularCutoff (R : ℝ) (x : ℝ) : ℂ :=
  if |2*Real.pi*x| ≤ R then 1 else 0

theorem angularCutoff_measurable (R : ℝ) : Measurable (angularCutoff R) := by
  unfold angularCutoff
  exact measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const

theorem angularCutoff_bound (R x : ℝ) : ‖angularCutoff R x‖ ≤ 1 := by
  by_cases h : |2*Real.pi*x| ≤ R <;> simp only [angularCutoff,h,if_true,if_false,norm_one,norm_zero,mul_one,mul_zero,le_rfl,zero_le_one]

theorem angularCutoff_idempotent (R x : ℝ) : angularCutoff R x*angularCutoff R x = angularCutoff R x := by
  by_cases h : |2*Real.pi*x| ≤ R <;> simp [angularCutoff,h]

theorem angularCutoff_nested (R S x : ℝ) (h : R ≤ S) :
    angularCutoff R x*angularCutoff S x = angularCutoff R x := by
  by_cases hx : |2*Real.pi*x| ≤ R
  · simp only [angularCutoff,hx,hx.trans h,if_true,mul_one]
  · simp only [angularCutoff,hx,if_false,zero_mul]

def truncSymbol (R x : ℝ) : ℂ := generatorSymbol x*angularCutoff R x

theorem generator_norm (x : ℝ) : ‖generatorSymbol x‖ = |2*Real.pi*x| := by
  unfold generatorSymbol
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem truncSymbol_measurable (R : ℝ) : Measurable (truncSymbol R) := by
  unfold truncSymbol
  exact (by unfold generatorSymbol; fun_prop : Measurable generatorSymbol).mul (angularCutoff_measurable R)

theorem truncSymbol_bound (R x : ℝ) (hR : 0 ≤ R) : ‖truncSymbol R x‖ ≤ R := by
  by_cases hx : |2*Real.pi*x| ≤ R
  · simpa only [truncSymbol,angularCutoff,hx,if_true,mul_one,generator_norm] using hx
  · simp only [truncSymbol,angularCutoff,hx,if_false,mul_zero,norm_zero,hR]

def truncProject (R : ℝ) : H expMeasure →L[ℂ] H expMeasure :=
  mellinFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulOperator (angularCutoff R) (angularCutoff_measurable R) 1 zero_le_one
      (Eventually.of_forall (angularCutoff_bound R))).comp mellinFourier.toContinuousLinearEquiv.toContinuousLinearMap)

def truncGenerator (R : ℝ) (hR : 0 ≤ R) : H expMeasure →L[ℂ] H expMeasure :=
  mellinFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulOperator (truncSymbol R) (truncSymbol_measurable R) R hR
      (Eventually.of_forall (fun x => truncSymbol_bound R x hR))).comp mellinFourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem truncProject_ae (R : ℝ) (f : H expMeasure) :
    (fun x => mellinFourier (truncProject R f) x) =ᵐ[volume]
      (fun x => angularCutoff R x*mellinFourier f x) := by
  unfold truncProject
  simp only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.apply_symm_apply]
  exact mulOperator_ae _ _ _ _ _ _

theorem truncGenerator_ae (R : ℝ) (hR : 0 ≤ R) (f : H expMeasure) :
    (fun x => mellinFourier (truncGenerator R hR f) x) =ᵐ[volume]
      (fun x => truncSymbol R x*mellinFourier f x) := by
  unfold truncGenerator
  simp only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.apply_symm_apply]
  exact mulOperator_ae _ _ _ _ _ _

theorem truncProject_nested (R S : ℝ) (h : R ≤ S) (f : H expMeasure) :
    truncProject R (truncProject S f) = truncProject R f := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [truncProject_ae R (truncProject S f),truncProject_ae S f,truncProject_ae R f] with x h1 h2 h3
  rw [h1,h2,h3,← mul_assoc,angularCutoff_nested R S x h]

theorem truncProject_idempotent (R : ℝ) (f : H expMeasure) :
    truncProject R (truncProject R f) = truncProject R f :=
  truncProject_nested R R le_rfl f

theorem truncGenerator_graph (R : ℝ) (hR : 0 ≤ R) (f : H expMeasure) :
    generatorGraph (truncProject R f) (truncGenerator R hR f) := by
  unfold generatorGraph
  filter_upwards [truncProject_ae R f,truncGenerator_ae R hR f] with x h1 h2
  rw [h1,h2,truncSymbol,mul_assoc]

theorem truncGenerator_identify (R : ℝ) (hR : 0 ≤ R) (f g : H expMeasure) (h : generatorGraph f g) :
    truncGenerator R hR f = truncProject R g := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [h,truncGenerator_ae R hR f,truncProject_ae R g] with x h1 h2 h3
  rw [h2,h3,← h1,truncSymbol]
  ring

theorem truncProject_evolution (R t : ℝ) (f : H expMeasure) :
    truncProject R (dilationGroup t f) = dilationGroup t (truncProject R f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [truncProject_ae R (dilationGroup t f),dilationGroup_ae t f,
    dilationGroup_ae t (truncProject R f),truncProject_ae R f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem evolution_symbol_unit (t x : ℝ) :
    ‖Complex.exp ((t : ℂ)*generatorSymbol x)‖ = 1 := by
  simp [generatorSymbol,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem evolution_symbol_increment (t x : ℝ) :
    ‖Complex.exp ((t : ℂ)*generatorSymbol x)-1‖ ≤ 2*|t| *‖generatorSymbol x‖ := by
  by_cases h : ‖(t : ℂ)*generatorSymbol x‖ ≤ 1
  · have hh := Complex.norm_exp_sub_one_le h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
    simpa only [mul_assoc] using hh
  · have hb : 2 ≤ 2*(|t| *‖generatorSymbol x‖) := by
      have he : 1 < |t| *‖generatorSymbol x‖ := by
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using lt_of_not_ge h
      linarith
    calc
      _ ≤ ‖Complex.exp ((t : ℂ)*generatorSymbol x)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [evolution_symbol_unit,norm_one]; norm_num
      _ ≤ _ := by simpa only [mul_assoc] using hb

theorem evolution_symbol_remainder (t x : ℝ) (h : |t| *‖generatorSymbol x‖ ≤ 1) :
    ‖Complex.exp ((t : ℂ)*generatorSymbol x)-1-(t : ℂ)*generatorSymbol x‖ ≤
      (|t| *‖generatorSymbol x‖)^2 := by
  have hh : ‖(t : ℂ)*generatorSymbol x‖ ≤ 1 := by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using h
  simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using Complex.norm_exp_sub_one_sub_id_le hh

theorem truncated_increment_bound (R t x : ℝ) (hR : 0 ≤ R) :
    ‖(Complex.exp ((t : ℂ)*generatorSymbol x)-1)*angularCutoff R x‖ ≤ 2*|t| *R := by
  by_cases hx : |2*Real.pi*x| ≤ R
  · simp only [angularCutoff,hx,if_true,mul_one]
    exact (evolution_symbol_increment t x).trans (by rw [generator_norm]; exact mul_le_mul_of_nonneg_left hx (by positivity))
  · simp only [angularCutoff,hx,if_false,mul_zero,norm_zero]
    positivity

theorem truncated_remainder_bound (R t x : ℝ) (hR : 0 ≤ R) (ht : |t| *R ≤ 1) :
    ‖(Complex.exp ((t : ℂ)*generatorSymbol x)-1-(t : ℂ)*generatorSymbol x)*angularCutoff R x‖ ≤
      (|t| *R)^2 := by
  by_cases hx : |2*Real.pi*x| ≤ R
  · have h := mul_le_mul_of_nonneg_left hx (abs_nonneg t)
    have h' : |t| *‖generatorSymbol x‖ ≤ |t| *R := by simpa [generator_norm] using h
    simp only [angularCutoff,hx,if_true,mul_one]
    exact (evolution_symbol_remainder t x (h'.trans ht)).trans (pow_le_pow_left₀ (by positivity) h' 2)
  · simp only [angularCutoff,hx,if_false,mul_zero,norm_zero]
    positivity

theorem truncated_strong_increment (R t : ℝ) (hR : 0 ≤ R) (f : H expMeasure) :
    ‖dilationGroup t (truncProject R f)-truncProject R f‖ ≤ 2*|t| *R*‖f‖ := by
  rw [← mellinFourier.norm_map, map_sub, ← mellinFourier.norm_map f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mellinFourier (dilationGroup t (truncProject R f))) (mellinFourier (truncProject R f)),
    dilationGroup_ae t (truncProject R f),truncProject_ae R f] with x h1 h2 h3
  rw [h1]
  change ‖mellinFourier (dilationGroup t (truncProject R f)) x-mellinFourier (truncProject R f) x‖ ≤ _
  rw [h2,h3]
  have he : Complex.exp ((t : ℂ)*generatorSymbol x)*(angularCutoff R x*mellinFourier f x) - angularCutoff R x*mellinFourier f x = ((Complex.exp ((t : ℂ)*generatorSymbol x)-1)*angularCutoff R x)*mellinFourier f x := by ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (truncated_increment_bound R t x hR) (norm_nonneg _)

theorem truncated_strong_remainder (R t : ℝ) (hR : 0 ≤ R) (ht : |t| *R ≤ 1) (f : H expMeasure) :
    ‖dilationGroup t (truncProject R f)-truncProject R f-(t : ℂ) • truncGenerator R hR f‖ ≤
      (|t| *R)^2*‖f‖ := by
  rw [← mellinFourier.norm_map, map_sub,map_sub,map_smul,← mellinFourier.norm_map f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mellinFourier (dilationGroup t (truncProject R f)) - mellinFourier (truncProject R f))
      ((t : ℂ) • mellinFourier (truncGenerator R hR f)),
    Lp.coeFn_sub (mellinFourier (dilationGroup t (truncProject R f))) (mellinFourier (truncProject R f)),
    Lp.coeFn_smul (t : ℂ) (mellinFourier (truncGenerator R hR f)),
    dilationGroup_ae t (truncProject R f),truncProject_ae R f,truncGenerator_ae R hR f] with x h1 h2 h3 h4 h5 h6
  rw [h1]
  change ‖(mellinFourier (dilationGroup t (truncProject R f))-mellinFourier (truncProject R f)) x -
    ((t : ℂ) • mellinFourier (truncGenerator R hR f)) x‖ ≤ _
  rw [h2,h3]
  change ‖mellinFourier (dilationGroup t (truncProject R f)) x - mellinFourier (truncProject R f) x -
    (t : ℂ)*mellinFourier (truncGenerator R hR f) x‖ ≤ _
  rw [h4,h5,h6,truncSymbol]
  have he : Complex.exp ((t : ℂ)*generatorSymbol x)*(angularCutoff R x*mellinFourier f x) -
      angularCutoff R x*mellinFourier f x-(t : ℂ)*(generatorSymbol x*angularCutoff R x*mellinFourier f x) =
      ((Complex.exp ((t : ℂ)*generatorSymbol x)-1-(t : ℂ)*generatorSymbol x)*angularCutoff R x)*mellinFourier f x := by ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (truncated_remainder_bound R t x hR ht) (norm_nonneg _)

end
end Manuscript13.MellinTruncatedEvolution20261216
#print axioms Manuscript13.MellinTruncatedEvolution20261216.angularCutoff
#print axioms Manuscript13.MellinTruncatedEvolution20261216.angularCutoff_measurable
#print axioms Manuscript13.MellinTruncatedEvolution20261216.angularCutoff_bound
#print axioms Manuscript13.MellinTruncatedEvolution20261216.angularCutoff_idempotent
#print axioms Manuscript13.MellinTruncatedEvolution20261216.angularCutoff_nested
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncSymbol
#print axioms Manuscript13.MellinTruncatedEvolution20261216.generator_norm
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncSymbol_measurable
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncSymbol_bound
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncProject
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncGenerator
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncProject_ae
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncGenerator_ae
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncProject_nested
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncProject_idempotent
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncGenerator_graph
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncGenerator_identify
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncProject_evolution
#print axioms Manuscript13.MellinTruncatedEvolution20261216.evolution_symbol_unit
#print axioms Manuscript13.MellinTruncatedEvolution20261216.evolution_symbol_increment
#print axioms Manuscript13.MellinTruncatedEvolution20261216.evolution_symbol_remainder
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncated_increment_bound
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncated_remainder_bound
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncated_strong_increment
#print axioms Manuscript13.MellinTruncatedEvolution20261216.truncated_strong_remainder
