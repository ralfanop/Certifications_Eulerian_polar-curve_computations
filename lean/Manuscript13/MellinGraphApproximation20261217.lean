import Manuscript13.MellinWeakGenerator20261216
import Manuscript13.MellinTruncatedEvolution20261216
/-! Graph-domain approximation, high-frequency estimates and strong differentiation
on the second generator domain of the concrete Mellin evolution. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.MellinGraphApproximation20261217
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.MellinDilationGenerator20261129
open Manuscript13.MellinWeakGenerator20261216
open Manuscript13.MellinTruncatedEvolution20261216

theorem graph_trunc (R : ℝ) (hR : 0≤R) (f g : H expMeasure) (h : generatorGraph f g) :
    generatorGraph (truncProject R f) (truncProject R g) := by
  rw [← truncGenerator_identify R hR f g h]
  exact truncGenerator_graph R hR f

theorem trunc_project_contraction (R : ℝ) (f : H expMeasure) :
    ‖truncProject R f‖ ≤ ‖f‖ := by
  rw [← mellinFourier.norm_map,← mellinFourier.norm_map f]
  have h : ‖mellinFourier (truncProject R f)‖ ≤ 1*‖mellinFourier f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [truncProject_ae R f] with x hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (angularCutoff_bound R x) (norm_nonneg _)
  simpa using h

theorem trunc_domain (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    truncProject R f ∈ maximalDomain := ⟨_,truncGenerator_graph R hR f⟩

def domainTrunc (R : ℝ) (hR : 0≤R) (f : H expMeasure) : domainSubmodule :=
  ⟨truncProject R f,trunc_domain R hR f⟩

theorem domainTrunc_value (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    maximalGenerator (domainTrunc R hR f) = truncGenerator R hR f :=
  generatorValue_unique _ _ (truncGenerator_graph R hR f)

theorem domainTrunc_graph_value (R : ℝ) (hR : 0≤R) (f : domainSubmodule) :
    maximalGenerator (domainTrunc R hR f.1)=truncProject R (maximalGenerator f) := by
  rw [domainTrunc_value]
  exact truncGenerator_identify R hR _ _ (generatorValue_graph f)

theorem graph_evolution_increment (t : ℝ) (f g : H expMeasure) (h : generatorGraph f g) :
    ‖dilationGroup t f-f‖ ≤ (2*|t|)*‖g‖ := by
  rw [← mellinFourier.norm_map,map_sub,← mellinFourier.norm_map g]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,dilationGroup_ae t f,Lp.coeFn_sub (mellinFourier (dilationGroup t f)) (mellinFourier f)] with x hx hy hz
  rw [hz]
  change ‖mellinFourier (dilationGroup t f) x-mellinFourier f x‖≤_
  rw [hy,show Complex.exp ((t:ℂ)*generatorSymbol x)*mellinFourier f x-mellinFourier f x=(Complex.exp ((t:ℂ)*generatorSymbol x)-1)*mellinFourier f x by ring,norm_mul,← hx,norm_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (evolution_symbol_increment t x) (norm_nonneg (mellinFourier f x))

theorem symbol_remainder_global (t x : ℝ) :
    ‖Complex.exp ((t:ℂ)*generatorSymbol x)-1-(t:ℂ)*generatorSymbol x‖ ≤ 3*(|t| *‖generatorSymbol x‖)^2 := by
  let y := |t| *‖generatorSymbol x‖
  have hy : 0≤y := by dsimp [y]; positivity
  by_cases h : y≤1
  · exact (evolution_symbol_remainder t x h).trans (by change y^2≤3*y^2; nlinarith [sq_nonneg y])
  · have h1 : 1<y := lt_of_not_ge h
    calc
      _ ≤ ‖Complex.exp ((t:ℂ)*generatorSymbol x)-1‖+‖(t:ℂ)*generatorSymbol x‖ := norm_sub_le _ _
      _ ≤ 2*y+y := by
        apply add_le_add (by simpa only [y,mul_assoc] using evolution_symbol_increment t x)
        simp [y,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := by change 2*y+y≤3*y^2; nlinarith [mul_nonneg hy (sub_nonneg.mpr h1.le)]

theorem graph_second_remainder (t : ℝ) (f g v : H expMeasure) (h : generatorGraph f g) (h2 : generatorGraph g v) :
    ‖dilationGroup t f-f-(t:ℂ) • g‖≤(3*t^2)*‖v‖ := by
  rw [← mellinFourier.norm_map,map_sub,map_sub,map_smul,← mellinFourier.norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,h2,dilationGroup_ae t f,
    Lp.coeFn_sub (mellinFourier (dilationGroup t f)-mellinFourier f) ((t:ℂ) • mellinFourier g),
    Lp.coeFn_sub (mellinFourier (dilationGroup t f)) (mellinFourier f),
    Lp.coeFn_smul (t:ℂ) (mellinFourier g)] with x hx hy hd h1 h2' h3
  rw [h1]
  change ‖(mellinFourier (dilationGroup t f)-mellinFourier f) x-((t:ℂ) • mellinFourier g) x‖≤_
  rw [h2',h3]
  change ‖mellinFourier (dilationGroup t f) x-mellinFourier f x-(t:ℂ)*mellinFourier g x‖≤_
  rw [hd,← hy,← hx]
  have he : Complex.exp ((t:ℂ)*generatorSymbol x)*mellinFourier f x-mellinFourier f x-(t:ℂ)*(generatorSymbol x*mellinFourier f x)=
      (Complex.exp ((t:ℂ)*generatorSymbol x)-1-(t:ℂ)*generatorSymbol x)*mellinFourier f x := by ring
  rw [he,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ (3*(|t| *‖generatorSymbol x‖)^2)*‖mellinFourier f x‖ :=
      mul_le_mul_of_nonneg_right (symbol_remainder_global t x) (norm_nonneg _)
    _ = _ := by rw [mul_pow,sq_abs]; ring

theorem graph_evolution_lipschitz (t u : ℝ) (f g : H expMeasure) (h : generatorGraph f g) :
    ‖dilationGroup t f-dilationGroup u f‖≤2*|t-u| *‖g‖ := by
  have he : dilationGroup t f=dilationGroup u (dilationGroup (t-u) f) := by
    rw [← dilationGroup_add,show u+(t-u)=t by ring]
  rw [he,← map_sub,(dilationGroup u).norm_map]
  exact graph_evolution_increment (t-u) f g h

theorem graph_remainder_at (t u : ℝ) (f g v : H expMeasure) (h : generatorGraph f g) (h2 : generatorGraph g v) :
    ‖dilationGroup (u+t) f-dilationGroup u f-(t:ℂ) • dilationGroup u g‖≤3*t^2*‖v‖ := by
  rw [dilationGroup_add,← map_sub,← map_smul,← map_sub,(dilationGroup u).norm_map]
  exact graph_second_remainder t f g v h h2

theorem trunc_generator_range (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    truncProject R (truncGenerator R hR f)=truncGenerator R hR f := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [truncProject_ae R (truncGenerator R hR f),truncGenerator_ae R hR f] with x h1 h2
  rw [h1,h2,truncSymbol]
  by_cases hx : |2*Real.pi*x|≤R <;> simp only [angularCutoff,hx,if_true,if_false,mul_one,one_mul,mul_zero,zero_mul]

theorem graph_second_domain_trunc (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    generatorGraph (truncGenerator R hR f) (truncGenerator R hR (truncGenerator R hR f)) := by
  have h := truncGenerator_graph R hR (truncGenerator R hR f)
  rwa [trunc_generator_range R hR f] at h

theorem trunc_generator_contraction (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    ‖truncGenerator R hR f‖≤R*‖f‖ := by
  rw [← mellinFourier.norm_map,← mellinFourier.norm_map f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [truncGenerator_ae R hR f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (truncSymbol_bound R x hR) (norm_nonneg _)

theorem trunc_second_bound (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    ‖truncGenerator R hR (truncGenerator R hR f)‖≤R^2*‖f‖ := by
  calc
    _ ≤ R*‖truncGenerator R hR f‖ := trunc_generator_contraction R hR _
    _ ≤ R*(R*‖f‖) := mul_le_mul_of_nonneg_left (trunc_generator_contraction R hR f) hR
    _ = _ := by ring

theorem trunc_evolution_global_remainder (R t : ℝ) (hR : 0≤R) (f : H expMeasure) :
    ‖dilationGroup t (truncProject R f)-truncProject R f-(t:ℂ) • truncGenerator R hR f‖≤3*t^2*R^2*‖f‖ := by
  calc
    _ ≤ (3*t^2)*‖truncGenerator R hR (truncGenerator R hR f)‖ :=
      graph_second_remainder t _ _ _ (truncGenerator_graph R hR f) (graph_second_domain_trunc R hR f)
    _ ≤ (3*t^2)*(R^2*‖f‖) := mul_le_mul_of_nonneg_left (trunc_second_bound R hR f) (by positivity)
    _ = _ := by ring

theorem graph_high_frequency (R : ℝ) (hR : 0<R) (f g : H expMeasure) (h : generatorGraph f g) :
    ‖f-truncProject R f‖≤(1/R)*‖g‖ := by
  rw [← mellinFourier.norm_map,map_sub,← mellinFourier.norm_map g]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h,truncProject_ae R f,Lp.coeFn_sub (mellinFourier f) (mellinFourier (truncProject R f))] with x hx hy hz
  rw [hz]
  change ‖mellinFourier f x-mellinFourier (truncProject R f) x‖≤_
  rw [hy,← hx,norm_mul]
  by_cases hb : |2*Real.pi*x|≤R
  · simp only [angularCutoff,hb,if_true,one_mul,sub_self,norm_zero]
    positivity
  · simp only [angularCutoff,hb,if_false,zero_mul,sub_zero]
    rw [generator_norm]
    have hh : 1≤(1/R)*|2*Real.pi*x| := by
      rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (le_div_iff₀ hR).2 (by simpa using (lt_of_not_ge hb).le)
    simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg (mellinFourier f x))

theorem graph_second_high_frequency (R : ℝ) (hR : 0<R) (f g v : H expMeasure)
    (h : generatorGraph f g) (h2 : generatorGraph g v) :
    ‖g-truncGenerator R hR.le f‖≤(1/R)*‖v‖ := by
  rw [truncGenerator_identify R hR.le f g h]
  exact graph_high_frequency R hR g v h2

theorem graph_trunc_error (R : ℝ) (hR : 0<R) (f g v : H expMeasure)
    (h : generatorGraph f g) (h2 : generatorGraph g v) :
    ‖f-truncProject R f‖+‖g-truncGenerator R hR.le f‖≤(‖g‖+‖v‖)/R := by
  have h3 := add_le_add (graph_high_frequency R hR f g h) (graph_second_high_frequency R hR f g v h h2)
  convert h3 using 1 <;> ring

theorem graph_trunc_residual (R : ℝ) (hR : 0≤R) (f g : H expMeasure) (h : generatorGraph f g) :
    generatorGraph (f-truncProject R f) (g-truncGenerator R hR f) :=
  generatorGraph_sub f _ g _ h (truncGenerator_graph R hR f)

theorem graph_trunc_residual_increment (R t : ℝ) (hR : 0≤R) (f g : H expMeasure) (h : generatorGraph f g) :
    ‖dilationGroup t (f-truncProject R f)-(f-truncProject R f)‖≤2*|t| *‖g-truncGenerator R hR f‖ :=
  graph_evolution_increment t _ _ (graph_trunc_residual R hR f g h)

theorem graph_second_residual_increment (R t : ℝ) (hR : 0<R) (f g v : H expMeasure)
    (h : generatorGraph f g) (h2 : generatorGraph g v) :
    ‖dilationGroup t (f-truncProject R f)-(f-truncProject R f)‖≤(2*|t|/R)*‖v‖ := by
  apply (graph_trunc_residual_increment R t hR.le f g h).trans
  calc
    _ ≤ 2*|t| *((1/R)*‖v‖) := mul_le_mul_of_nonneg_left (graph_second_high_frequency R hR f g v h h2) (by positivity)
    _ = _ := by ring

theorem trunc_domain_norm (R : ℝ) (hR : 0≤R) (f : H expMeasure) :
    ‖(domainTrunc R hR f).1‖+‖maximalGenerator (domainTrunc R hR f)‖≤(1+R)*‖f‖ := by
  rw [domainTrunc_value]
  change ‖truncProject R f‖+‖truncGenerator R hR f‖≤_
  linarith [trunc_project_contraction R f,trunc_generator_contraction R hR f]

theorem graph_evolution_continuous (f g : H expMeasure) (h : generatorGraph f g) :
    Continuous (fun t : ℝ => dilationGroup t f) := by
  apply Metric.continuous_iff.mpr
  intro u ε hε
  refine ⟨ε/(2*‖g‖+1),by positivity,?_⟩
  intro t ht
  rw [Real.dist_eq] at ht
  rw [dist_eq_norm]
  have hb := graph_evolution_lipschitz t u f g h
  have ht' := (lt_div_iff₀ (show 0<2*‖g‖+1 by positivity)).mp ht
  nlinarith [abs_nonneg (t-u)]

theorem graph_second_derivative (f g v : H expMeasure) (h : generatorGraph f g) (h2 : generatorGraph g v) :
    HasDerivAt (fun t : ℝ => dilationGroup t f) g 0 := by
  apply hasDerivAt_iff_isLittleO.mpr
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have he : ∀ᶠ t : ℝ in 𝓝 0, |t| < c/(3*‖v‖+1) := by
    have hball := Metric.ball_mem_nhds (0:ℝ) (show 0<c/(3*‖v‖+1) by positivity)
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  filter_upwards [he] with t ht
  have hh := graph_second_remainder t f g v h h2
  have ht' := (lt_div_iff₀ (show 0<3*‖v‖+1 by positivity)).mp ht
  have hh' : 3*t^2*‖v‖≤c*‖t‖ := by
    rw [Real.norm_eq_abs,← sq_abs t]
    nlinarith [mul_nonneg (abs_nonneg t) (show 0≤c-3*‖v‖*|t| by nlinarith [abs_nonneg t])]
  have h0 : dilationGroup 0 f=f := by
    apply mellinFourier.injective
    apply Lp.ext
    filter_upwards [dilationGroup_ae 0 f] with x hx
    simpa using hx
  rw [h0,sub_zero]
  change ‖dilationGroup t f-f-(t:ℂ) • g‖≤c*‖t‖
  exact hh.trans hh'
end
end Manuscript13.MellinGraphApproximation20261217
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_trunc
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_project_contraction
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_domain
#print axioms Manuscript13.MellinGraphApproximation20261217.domainTrunc
#print axioms Manuscript13.MellinGraphApproximation20261217.domainTrunc_value
#print axioms Manuscript13.MellinGraphApproximation20261217.domainTrunc_graph_value
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_evolution_increment
#print axioms Manuscript13.MellinGraphApproximation20261217.symbol_remainder_global
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_second_remainder
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_evolution_lipschitz
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_remainder_at
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_generator_range
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_second_domain_trunc
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_generator_contraction
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_second_bound
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_evolution_global_remainder
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_high_frequency
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_second_high_frequency
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_trunc_error
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_trunc_residual
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_trunc_residual_increment
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_second_residual_increment
#print axioms Manuscript13.MellinGraphApproximation20261217.trunc_domain_norm
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_evolution_continuous
#print axioms Manuscript13.MellinGraphApproximation20261217.graph_second_derivative
