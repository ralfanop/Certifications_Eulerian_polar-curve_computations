import Manuscript13.MellinDilationGenerator20261129

/-! Actual angular-band generator, bounded cutoff and its compatibility
with the closed maximal Mellin graph and spectral dilation group.
No reproof of the abstract Stone theorem. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Manuscript13.EulerianMellinApplications20261216
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.MellinDilationGenerator20261129

theorem symbol_norm (x : ℝ) : ‖generatorSymbol x‖ = |2*Real.pi*x| := by
  unfold generatorSymbol
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem band_symbol_bound (x : ℝ) (hx : x ∈ cyclesBand) :
    ‖generatorSymbol x‖ ≤ 1/2 := by
  rw [symbol_norm]
  have h := (cyclesBand_angular x).mp hx
  change -(1/2:ℝ) ≤ 2*Real.pi*x ∧ 2*Real.pi*x ≤ 1/2 at h
  exact abs_le.mpr h

def bandSymbol (x : ℝ) : ℂ := generatorSymbol x * cutoff x

theorem bandSymbol_measurable : Measurable bandSymbol := by
  unfold bandSymbol
  exact (by unfold generatorSymbol; fun_prop : Measurable generatorSymbol).mul cutoff_measurable

theorem bandSymbol_bound (x : ℝ) : ‖bandSymbol x‖ ≤ 1/2 := by
  by_cases hx : x ∈ cyclesBand
  · simpa [bandSymbol,cutoff,hx] using band_symbol_bound x hx
  · simp [bandSymbol,cutoff,hx]

def bandGeneratorSpectral : H volume →L[ℂ] H volume :=
  mulOperator bandSymbol bandSymbol_measurable (1/2) (by norm_num)
    (Eventually.of_forall bandSymbol_bound)

def bandGenerator : H expMeasure →L[ℂ] H expMeasure :=
  mellinFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (bandGeneratorSpectral.comp mellinFourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem bandGenerator_ae (f : H expMeasure) :
    (fun x => mellinFourier (bandGenerator f) x) =ᵐ[volume]
      (fun x => bandSymbol x * mellinFourier f x) := by
  have he : bandGenerator f = mellinFourier.symm (bandGeneratorSpectral (mellinFourier f)) := rfl
  rw [he,LinearIsometryEquiv.apply_symm_apply]
  exact mulOperator_ae _ _ _ _ _ _

theorem mellinProject_ae (f : H expMeasure) :
    (fun x => mellinFourier (mellinProject f) x) =ᵐ[volume]
      (fun x => cutoff x * mellinFourier f x) := by
  rw [mellinProject_apply,LinearIsometryEquiv.apply_symm_apply]
  exact spectralProject_ae _

theorem bandGenerator_graph (f : H expMeasure) :
    generatorGraph (mellinProject f) (bandGenerator f) := by
  unfold generatorGraph
  filter_upwards [mellinProject_ae f,bandGenerator_ae f] with x hp hg
  rw [hp,hg,bandSymbol,mul_assoc]

theorem bandGenerator_norm_le : ‖bandGenerator‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have h := mulOperator_norm_le bandSymbol bandSymbol_measurable (1/2) (by norm_num)
    (Eventually.of_forall bandSymbol_bound : ∀ᵐ x ∂(volume : Measure ℝ), ‖bandSymbol x‖ ≤ 1/2)
  have he : bandGenerator f = mellinFourier.symm (bandGeneratorSpectral (mellinFourier f)) := rfl
  rw [he,mellinFourier.symm.norm_map]
  calc
    _ ≤ ‖bandGeneratorSpectral‖ * ‖mellinFourier f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by rw [mellinFourier.norm_map]; exact mul_le_mul_of_nonneg_right h (norm_nonneg f)

theorem bandGenerator_range (f : H expMeasure) :
    mellinProject (bandGenerator f) = bandGenerator f := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [mellinProject_ae (bandGenerator f),bandGenerator_ae f] with x hp hg
  rw [hp,hg]
  by_cases hx : x ∈ cyclesBand <;> simp [bandSymbol,cutoff,hx]

theorem bandGenerator_project (f : H expMeasure) :
    bandGenerator (mellinProject f) = bandGenerator f := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [bandGenerator_ae (mellinProject f),mellinProject_ae f,bandGenerator_ae f] with x h1 h2 h3
  rw [h1,h2,h3]
  by_cases hx : x ∈ cyclesBand <;> simp [bandSymbol,cutoff,hx]

theorem graph_band_restriction (f g : H expMeasure) (hf : generatorGraph f g) :
    generatorGraph (mellinProject f) (mellinProject g) := by
  unfold generatorGraph at *
  filter_upwards [hf,mellinProject_ae f,mellinProject_ae g] with x h hp hq
  rw [hp,hq,← h]
  ring

theorem graph_band_identification (f g : H expMeasure) (hf : generatorGraph f g)
    (hband : mellinProject f = f) : g = bandGenerator f := by
  have h := bandGenerator_graph f
  rw [hband] at h
  exact generatorGraph_singlevalued f g _ hf h

theorem dilation_band_commutes (t : ℝ) (f : H expMeasure) :
    dilationGroup t (mellinProject f) = mellinProject (dilationGroup t f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [dilationGroup_ae t (mellinProject f),mellinProject_ae f,
    mellinProject_ae (dilationGroup t f),dilationGroup_ae t f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem dilation_graph_invariant (t : ℝ) (f g : H expMeasure) (hf : generatorGraph f g) :
    generatorGraph (dilationGroup t f) (dilationGroup t g) := by
  unfold generatorGraph at *
  filter_upwards [hf,dilationGroup_ae t f,dilationGroup_ae t g] with x h h1 h2
  rw [h1,h2,← h]
  ring

theorem dilation_bandGenerator_commutes (t : ℝ) (f : H expMeasure) :
    dilationGroup t (bandGenerator f) = bandGenerator (dilationGroup t f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [dilationGroup_ae t (bandGenerator f),bandGenerator_ae f,
    bandGenerator_ae (dilationGroup t f),dilationGroup_ae t f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem inverse_band_commutes (f : H expMeasure) :
    generatorInverse (mellinProject f) = mellinProject (generatorInverse f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [generatorInverse_ae (mellinProject f),mellinProject_ae f,
    mellinProject_ae (generatorInverse f),generatorInverse_ae f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem bandGraph_resolvent (f : H expMeasure) :
    generatorGraph (generatorInverse (mellinProject f))
      (generatorInverse (mellinProject f)-mellinProject f) :=
  generator_resolvent_graph (mellinProject f)

end
end Manuscript13.EulerianMellinApplications20261216
#print axioms Manuscript13.EulerianMellinApplications20261216.symbol_norm
#print axioms Manuscript13.EulerianMellinApplications20261216.band_symbol_bound
#print axioms Manuscript13.EulerianMellinApplications20261216.bandSymbol
#print axioms Manuscript13.EulerianMellinApplications20261216.bandSymbol_measurable
#print axioms Manuscript13.EulerianMellinApplications20261216.bandSymbol_bound
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGeneratorSpectral
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGenerator
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGenerator_ae
#print axioms Manuscript13.EulerianMellinApplications20261216.mellinProject_ae
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGenerator_graph
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGenerator_norm_le
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGenerator_range
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGenerator_project
#print axioms Manuscript13.EulerianMellinApplications20261216.graph_band_restriction
#print axioms Manuscript13.EulerianMellinApplications20261216.graph_band_identification
#print axioms Manuscript13.EulerianMellinApplications20261216.dilation_band_commutes
#print axioms Manuscript13.EulerianMellinApplications20261216.dilation_graph_invariant
#print axioms Manuscript13.EulerianMellinApplications20261216.dilation_bandGenerator_commutes
#print axioms Manuscript13.EulerianMellinApplications20261216.inverse_band_commutes
#print axioms Manuscript13.EulerianMellinApplications20261216.bandGraph_resolvent
