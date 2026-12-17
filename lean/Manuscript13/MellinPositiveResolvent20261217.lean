import Manuscript13.EulerianMellinApplications20261216
/-! The positive-real resolvent family of the actual logarithmic Mellin
generator, with its exact graph, parameter stability and spectral band.
Only the concrete multipliers are calculated. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Manuscript13.MellinPositiveResolvent20261217
noncomputable section
open Manuscript13.MellinL2LogJacobian20261124 (expMeasure)
open Manuscript13.MellinPlancherelMultiplier20261124
open Manuscript13.MellinDilationGenerator20261129
open Manuscript13.EulerianMellinApplications20261216

def shiftDen (h x : ℝ) : ℂ := (h:ℂ)-generatorSymbol x

def shiftSymbol (h x : ℝ) : ℂ := (shiftDen h x)⁻¹

theorem shiftDen_re (h x : ℝ) : (shiftDen h x).re=h := by
  simp [shiftDen,generatorSymbol,Complex.mul_re]

theorem shiftDen_nonzero (h x : ℝ) (hh : 0<h) : shiftDen h x ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re hz
  rw [shiftDen_re,Complex.zero_re] at hr
  exact hh.ne' hr

theorem shiftDen_norm_lower (h x : ℝ) (hh : 0<h) : h≤‖shiftDen h x‖ := by
  have he := Complex.abs_re_le_norm (shiftDen h x)
  rwa [shiftDen_re,abs_of_pos hh] at he

theorem shiftSymbol_bound (h x : ℝ) (hh : 0<h) : ‖shiftSymbol h x‖≤1/h := by
  rw [shiftSymbol,norm_inv,one_div]
  exact by simpa only [one_div] using one_div_le_one_div_of_le hh (shiftDen_norm_lower h x hh)

theorem shiftSymbol_measurable (h : ℝ) : Measurable (shiftSymbol h) := by
  unfold shiftSymbol shiftDen generatorSymbol
  fun_prop

theorem shiftSymbol_one (x : ℝ) : shiftSymbol 1 x=inverseSymbol x := by
  simp [shiftSymbol,shiftDen,inverseSymbol]

theorem shiftSymbol_identity (h k x : ℝ) (hh : 0<h) (hk : 0<k) :
    shiftSymbol h x-shiftSymbol k x=((k-h:ℝ):ℂ)*shiftSymbol h x*shiftSymbol k x := by
  unfold shiftSymbol
  field_simp [shiftDen_nonzero h x hh,shiftDen_nonzero k x hk]
  unfold shiftDen
  push_cast
  ring

theorem shiftSymbol_difference_bound (h k x : ℝ) (hh : 0<h) (hk : 0<k) :
    ‖shiftSymbol h x-shiftSymbol k x‖≤|k-h|/(h*k) := by
  rw [shiftSymbol_identity h k x hh hk,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |k-h| *(1/h)*(1/k) := mul_le_mul
      (mul_le_mul_of_nonneg_left (shiftSymbol_bound h x hh) (abs_nonneg _))
      (shiftSymbol_bound k x hk) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def shiftedSpectral (h : ℝ) (hh : 0<h) : H volume →L[ℂ] H volume :=
  mulOperator (shiftSymbol h) (shiftSymbol_measurable h) (1/h) (by positivity)
    (Eventually.of_forall (fun x => shiftSymbol_bound h x hh))

def shiftedInverse (h : ℝ) (hh : 0<h) : H expMeasure →L[ℂ] H expMeasure :=
  mellinFourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((shiftedSpectral h hh).comp mellinFourier.toContinuousLinearEquiv.toContinuousLinearMap)

theorem shiftedInverse_ae (h : ℝ) (hh : 0<h) (f : H expMeasure) :
    (fun x => mellinFourier (shiftedInverse h hh f) x) =ᵐ[volume]
      (fun x => shiftSymbol h x*mellinFourier f x) := by
  have he : shiftedInverse h hh f=mellinFourier.symm (shiftedSpectral h hh (mellinFourier f)) := rfl
  rw [he,LinearIsometryEquiv.apply_symm_apply]
  exact mulOperator_ae _ _ _ _ _ _

theorem shiftedInverse_norm (h : ℝ) (hh : 0<h) : ‖shiftedInverse h hh‖≤1/h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have he : shiftedInverse h hh f=mellinFourier.symm (shiftedSpectral h hh (mellinFourier f)) := rfl
  rw [he,mellinFourier.symm.norm_map]
  calc
    _ ≤ ‖shiftedSpectral h hh‖*‖mellinFourier f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      rw [mellinFourier.norm_map]
      exact mul_le_mul_of_nonneg_right (mulOperator_norm_le _ _ _ _ _) (norm_nonneg _)

theorem shiftedInverse_one : shiftedInverse 1 (by norm_num)=generatorInverse := by
  apply ContinuousLinearMap.ext
  intro f
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [shiftedInverse_ae 1 (by norm_num) f,generatorInverse_ae f] with x h1 h2
  rw [h1,h2,shiftSymbol_one]

theorem shiftedInverse_commutes (h k : ℝ) (hh : 0<h) (hk : 0<k) (f : H expMeasure) :
    shiftedInverse h hh (shiftedInverse k hk f)=shiftedInverse k hk (shiftedInverse h hh f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [shiftedInverse_ae h hh (shiftedInverse k hk f),shiftedInverse_ae k hk f,
    shiftedInverse_ae k hk (shiftedInverse h hh f),shiftedInverse_ae h hh f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem shiftedInverse_resolvent (h k : ℝ) (hh : 0<h) (hk : 0<k) (f : H expMeasure) :
    shiftedInverse h hh f-shiftedInverse k hk f=
      ((k-h:ℝ):ℂ) • shiftedInverse h hh (shiftedInverse k hk f) := by
  apply mellinFourier.injective
  rw [map_sub,map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (mellinFourier (shiftedInverse h hh f)) (mellinFourier (shiftedInverse k hk f)),
    Lp.coeFn_smul ((k-h:ℝ):ℂ) (mellinFourier (shiftedInverse h hh (shiftedInverse k hk f))),
    shiftedInverse_ae h hh f,shiftedInverse_ae k hk f,shiftedInverse_ae h hh (shiftedInverse k hk f)] with x hs hm h1 h2 h3
  rw [hs,hm]
  change mellinFourier (shiftedInverse h hh f) x-mellinFourier (shiftedInverse k hk f) x=
    ((k-h:ℝ):ℂ)*mellinFourier (shiftedInverse h hh (shiftedInverse k hk f)) x
  rw [h1,h2,h3,h2,← sub_mul,shiftSymbol_identity h k x hh hk]
  ring

theorem shiftedInverse_difference (h k : ℝ) (hh : 0<h) (hk : 0<k) (f : H expMeasure) :
    ‖shiftedInverse h hh f-shiftedInverse k hk f‖≤(|k-h|/(h*k))*‖f‖ := by
  rw [shiftedInverse_resolvent h k hh hk f,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hb (a : ℝ) (ha : 0<a) (u : H expMeasure) :
      ‖shiftedInverse a ha u‖≤(1/a)*‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (shiftedInverse_norm a ha) (norm_nonneg _))
  calc
    _ ≤ |k-h| *((1/h)*‖shiftedInverse k hk f‖) := mul_le_mul_of_nonneg_left (hb h hh _) (abs_nonneg _)
    _ ≤ |k-h| *((1/h)*((1/k)*‖f‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb k hk f) (by positivity)) (abs_nonneg _)
    _ = _ := by ring

theorem shiftedInverse_graph (h : ℝ) (hh : 0<h) (f : H expMeasure) :
    generatorGraph (shiftedInverse h hh f) ((h:ℂ) • shiftedInverse h hh f-f) := by
  unfold generatorGraph
  rw [map_sub,map_smul]
  filter_upwards [shiftedInverse_ae h hh f,
    Lp.coeFn_sub ((h:ℂ) • mellinFourier (shiftedInverse h hh f)) (mellinFourier f),
    Lp.coeFn_smul (h:ℂ) (mellinFourier (shiftedInverse h hh f))] with x ha hs hm
  rw [hs]
  change generatorSymbol x*mellinFourier (shiftedInverse h hh f) x =
    ((h:ℂ) • mellinFourier (shiftedInverse h hh f)) x-mellinFourier f x
  rw [hm]
  change generatorSymbol x*mellinFourier (shiftedInverse h hh f) x =
    (h:ℂ)*mellinFourier (shiftedInverse h hh f) x-mellinFourier f x
  rw [ha]
  unfold shiftSymbol
  field_simp [shiftDen_nonzero h x hh]
  unfold shiftDen
  ring

theorem shiftedInverse_reconstruct (h : ℝ) (hh : 0<h) (f g : H expMeasure)
    (hg : generatorGraph f g) : shiftedInverse h hh ((h:ℂ) • f-g)=f := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [shiftedInverse_ae h hh ((h:ℂ) • f-g),hg,
    Lp.coeFn_sub ((h:ℂ) • mellinFourier f) (mellinFourier g),
    Lp.coeFn_smul (h:ℂ) (mellinFourier f)] with x hi hx hs hm
  rw [hi,map_sub,map_smul,hs]
  change shiftSymbol h x*(((h:ℂ) • mellinFourier f) x-mellinFourier g x)=_
  rw [hm,← hx]
  change shiftSymbol h x*((h:ℂ)*mellinFourier f x-generatorSymbol x*mellinFourier f x)=_
  unfold shiftSymbol
  field_simp [shiftDen_nonzero h x hh]
  unfold shiftDen
  ring

theorem graph_iff_shiftedInverse (h : ℝ) (hh : 0<h) (f g : H expMeasure) :
    generatorGraph f g ↔ f=shiftedInverse h hh ((h:ℂ) • f-g) := by
  constructor
  · intro hg
    exact (shiftedInverse_reconstruct h hh f g hg).symm
  · intro he
    have hg := shiftedInverse_graph h hh ((h:ℂ) • f-g)
    rw [← he] at hg
    have he' : (h:ℂ) • f-((h:ℂ) • f-g)=g := by abel
    rwa [he'] at hg

theorem shiftedInverse_injective (h : ℝ) (hh : 0<h) :
    Function.Injective (shiftedInverse h hh) := by
  intro f g he
  have hf := shiftedInverse_graph h hh f
  have hg := shiftedInverse_graph h hh g
  rw [he] at hf
  have h := generatorGraph_singlevalued _ _ _ hf hg
  exact sub_right_inj.mp h

theorem shiftedInverse_project (h : ℝ) (hh : 0<h) (f : H expMeasure) :
    shiftedInverse h hh (mellinProject f)=mellinProject (shiftedInverse h hh f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [shiftedInverse_ae h hh (mellinProject f),mellinProject_ae f,
    mellinProject_ae (shiftedInverse h hh f),shiftedInverse_ae h hh f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem shiftedInverse_evolution (h : ℝ) (hh : 0<h) (t : ℝ) (f : H expMeasure) :
    shiftedInverse h hh (dilationGroup t f)=dilationGroup t (shiftedInverse h hh f) := by
  apply mellinFourier.injective
  apply Lp.ext
  filter_upwards [shiftedInverse_ae h hh (dilationGroup t f),dilationGroup_ae t f,
    dilationGroup_ae t (shiftedInverse h hh f),shiftedInverse_ae h hh f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  ring

theorem shiftedInverse_range (h k : ℝ) (hh : 0<h) (hk : 0<k) :
    Set.range (shiftedInverse h hh)=Set.range (shiftedInverse k hk) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,shiftedInverse_reconstruct k hk _ _ (shiftedInverse_graph h hh g)⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,shiftedInverse_reconstruct h hh _ _ (shiftedInverse_graph k hk g)⟩

end
end Manuscript13.MellinPositiveResolvent20261217
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftDen
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftSymbol
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftDen_re
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftDen_nonzero
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftDen_norm_lower
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftSymbol_bound
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftSymbol_measurable
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftSymbol_one
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftSymbol_identity
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftSymbol_difference_bound
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedSpectral
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_ae
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_norm
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_one
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_commutes
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_resolvent
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_difference
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_graph
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_reconstruct
#print axioms Manuscript13.MellinPositiveResolvent20261217.graph_iff_shiftedInverse
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_injective
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_project
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_evolution
#print axioms Manuscript13.MellinPositiveResolvent20261217.shiftedInverse_range
