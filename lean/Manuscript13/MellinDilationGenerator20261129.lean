import Manuscript13.MagneticPathGauge20261129

/-! The closed, unbounded Mellin spectral generator of logarithmic
translations. A bounded resolvent characterizes the entire graph
without any pointwise convergence assumptions. The multiplier
group is unitary; strong differentiability on the maximal domain
and identification with the geometric dilation group remain further
obligations. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.MellinDilationGenerator20261129
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124 (H mellinFourier mulOperator mulOperator_ae)
open Manuscript13.MagneticPathGauge20261129 (gauge gauge_ae gauge_add gauge_zero gaugeUnitary phase)

def generatorSymbol (x : ℝ) : ℂ := Complex.I * ((2*Real.pi*x : ℝ) : ℂ)

def generatorGraph (f g : H expMeasure) : Prop :=
  (fun x => generatorSymbol x * mellinFourier f x) =ᵐ[volume]
    (fun x => mellinFourier g x)

def inverseSymbol (x : ℝ) : ℂ := (1-generatorSymbol x)⁻¹

theorem denominator_re (x : ℝ) : (1-generatorSymbol x).re = 1 := by
  simp [generatorSymbol,Complex.mul_re]

theorem denominator_ne (x : ℝ) : 1-generatorSymbol x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [denominator_re] at hr
  norm_num at hr

theorem inverse_bound (x : ℝ) : ‖inverseSymbol x‖ ≤ 1 := by
  have h : (1:ℝ) ≤ ‖1-generatorSymbol x‖ := by
    have h' := Complex.abs_re_le_norm (1-generatorSymbol x)
    rw [denominator_re,abs_one] at h'
    exact h'
  unfold inverseSymbol
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h

def spectralInverse : H volume →L[ℂ] H volume :=
  mulOperator inverseSymbol (by unfold inverseSymbol generatorSymbol; fun_prop) 1 zero_le_one
    (Eventually.of_forall inverse_bound)

def generatorInverse : H expMeasure →L[ℂ] H expMeasure :=
  mellinFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (spectralInverse.comp mellinFourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem generatorInverse_ae (f : H expMeasure) :
    (fun x => mellinFourier (generatorInverse f) x) =ᵐ[volume]
      (fun x => inverseSymbol x * mellinFourier f x) := by
  have he : generatorInverse f = mellinFourier.symm (spectralInverse (mellinFourier f)) := rfl
  rw [he,LinearIsometryEquiv.apply_symm_apply]
  exact mulOperator_ae _ _ _ _ _ _

theorem graph_iff_inverse (f g : H expMeasure) :
    generatorGraph f g ↔ f = generatorInverse (f-g) := by
  constructor
  · intro h
    apply mellinFourier.injective
    apply Lp.ext
    filter_upwards [h,generatorInverse_ae (f-g),
      Lp.coeFn_sub (mellinFourier f) (mellinFourier g)] with x hx hi hs
    have hs' : mellinFourier (f-g) x = mellinFourier f x - mellinFourier g x := by
      rw [map_sub]
      exact hs
    rw [hi,hs',← hx]
    rw [show mellinFourier f x - generatorSymbol x * mellinFourier f x = (1-generatorSymbol x) * mellinFourier f x by ring]
    unfold inverseSymbol
    field_simp [denominator_ne x]
  · intro h
    have he := congrArg mellinFourier h
    filter_upwards [generatorInverse_ae (f-g),
      Lp.coeFn_sub (mellinFourier f) (mellinFourier g)] with x hi hs
    have hh := congrArg (fun z : H volume => z x) he
    have hs' : mellinFourier (f-g) x = mellinFourier f x - mellinFourier g x := by
      rw [map_sub]
      exact hs
    rw [hi,hs'] at hh
    unfold inverseSymbol at hh
    field_simp [denominator_ne x] at hh
    linear_combination -hh

theorem generatorGraph_closed :
    IsClosed {z : H expMeasure × H expMeasure | generatorGraph z.1 z.2} := by
  have he : {z : H expMeasure × H expMeasure | generatorGraph z.1 z.2} =
      {z | z.1 = generatorInverse (z.1-z.2)} := by
    ext z
    exact graph_iff_inverse z.1 z.2
  rw [he]
  exact isClosed_eq continuous_fst (generatorInverse.continuous.comp
    (continuous_fst.sub continuous_snd))

theorem generatorGraph_singlevalued (f g h : H expMeasure)
    (hg : generatorGraph f g) (hh : generatorGraph f h) : g = h := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [hg,hh] with x hx hy
  exact hx.symm.trans hy

theorem generator_resolvent_graph (f : H expMeasure) :
    generatorGraph (generatorInverse f) (generatorInverse f-f) := by
  apply (graph_iff_inverse _ _).2
  congr 1
  abel

def spectralGroup (t : ℝ) : H volume ≃ₗᵢ[ℂ] H volume :=
  gaugeUnitary (fun x : ℝ => 2*Real.pi*x) (by fun_prop) t

def dilationGroup (t : ℝ) : H expMeasure ≃ₗᵢ[ℂ] H expMeasure :=
  (mellinFourier.trans (spectralGroup t)).trans mellinFourier.symm

theorem dilationGroup_norm (t : ℝ) (f : H expMeasure) : ‖dilationGroup t f‖ = ‖f‖ :=
  (dilationGroup t).norm_map f

theorem dilationGroup_ae (t : ℝ) (f : H expMeasure) :
    (fun x => mellinFourier (dilationGroup t f) x) =ᵐ[volume]
      (fun x => Complex.exp ((t : ℂ)*generatorSymbol x) * mellinFourier f x) := by
  have he : mellinFourier (dilationGroup t f) = spectralGroup t (mellinFourier f) := by
    simp [dilationGroup]
  rw [he]
  filter_upwards [gauge_ae (fun x : ℝ => 2*Real.pi*x) (by fun_prop) t (mellinFourier f)] with x hx
  change gauge (fun x : ℝ => 2*Real.pi*x) (by fun_prop) t (mellinFourier f) x = _
  rw [hx]
  unfold phase generatorSymbol
  congr 2
  push_cast
  ring

theorem dilationGroup_add (s t : ℝ) (f : H expMeasure) :
    dilationGroup (s+t) f = dilationGroup s (dilationGroup t f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [dilationGroup_ae (s+t) f,dilationGroup_ae s (dilationGroup t f),
    dilationGroup_ae t f] with x h1 h2 h3
  rw [h1,h2,h3,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem pointwise_generator_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ)*generatorSymbol x))
      (generatorSymbol x) 0 := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0:ℝ))).mul_const
    (generatorSymbol x)).cexp
  simpa [Complex.ofRealCLM_apply,smul_eq_mul] using h

end
end Manuscript13.MellinDilationGenerator20261129
#print axioms Manuscript13.MellinDilationGenerator20261129.generatorSymbol
#print axioms Manuscript13.MellinDilationGenerator20261129.generatorGraph
#print axioms Manuscript13.MellinDilationGenerator20261129.inverseSymbol
#print axioms Manuscript13.MellinDilationGenerator20261129.denominator_re
#print axioms Manuscript13.MellinDilationGenerator20261129.denominator_ne
#print axioms Manuscript13.MellinDilationGenerator20261129.inverse_bound
#print axioms Manuscript13.MellinDilationGenerator20261129.spectralInverse
#print axioms Manuscript13.MellinDilationGenerator20261129.generatorInverse
#print axioms Manuscript13.MellinDilationGenerator20261129.generatorInverse_ae
#print axioms Manuscript13.MellinDilationGenerator20261129.graph_iff_inverse
#print axioms Manuscript13.MellinDilationGenerator20261129.generatorGraph_closed
#print axioms Manuscript13.MellinDilationGenerator20261129.generatorGraph_singlevalued
#print axioms Manuscript13.MellinDilationGenerator20261129.generator_resolvent_graph
#print axioms Manuscript13.MellinDilationGenerator20261129.spectralGroup
#print axioms Manuscript13.MellinDilationGenerator20261129.dilationGroup
#print axioms Manuscript13.MellinDilationGenerator20261129.dilationGroup_norm
#print axioms Manuscript13.MellinDilationGenerator20261129.dilationGroup_ae
#print axioms Manuscript13.MellinDilationGenerator20261129.dilationGroup_add
#print axioms Manuscript13.MellinDilationGenerator20261129.pointwise_generator_derivative
