import Mathlib
import Manuscript17.CassiniGlobalVolumeArea20261128

noncomputable section
namespace Manuscript17.CassiniBorelVolume
open Set MeasureTheory
open Manuscript17.CassiniGlobalGraph Manuscript17.CassiniGlobalVolumeArea

def polarDomain : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi

def polarVolume : Measure (ℝ × ℝ) :=
  ((volume : Measure (ℝ × ℝ)).restrict polarDomain).withDensity
    (fun p => ENNReal.ofReal (radialDensity p.1))

theorem polarPoint_measurable : Measurable polarPoint := by
  unfold polarPoint
  fun_prop

/-- Change of variables on every measurable set, including those crossing
the polar seam or containing the pole. Mathlib's polar formula already
accounts for the Lebesgue-null omitted ray. -/
theorem disk_borel (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    diskVolume s = polarVolume (polarPoint ⁻¹' s) := by
  classical
  let f : ℝ × ℝ → ENNReal := (s ∩ disk).indicator
    (fun p => ENNReal.ofReal (density p))
  have hf := lintegral_comp_polarCoord_symm f
  have hd : (∫⁻ p, f p) = diskVolume s := by
    unfold f diskVolume
    rw [lintegral_indicator (hs.inter disk_measurable), withDensity_apply _ hs,
      Measure.restrict_restrict hs]
  rw [hd] at hf
  rw [← hf]
  unfold polarVolume
  rw [withDensity_apply _ (polarPoint_measurable hs),
      Measure.restrict_restrict (polarPoint_measurable hs)]
  have hDom : MeasurableSet polarDomain := measurableSet_Ioo.prod measurableSet_Ioo
  rw [← lintegral_indicator ((polarPoint_measurable hs).inter hDom)]
  rw [← lintegral_indicator polarCoord.open_target.measurableSet]
  apply lintegral_congr
  intro p
  have ht : p ∈ polarCoord.target ↔ 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi := by rfl
  by_cases hp : p ∈ polarCoord.target
  · rw [Set.indicator_of_mem hp]
    have h := ht.mp hp
    change ENNReal.ofReal p.1 * f (polarPoint p) = _
    by_cases hr : p.1 < 1
    · have hpD : p ∈ polarDomain := ⟨⟨h.1,hr⟩,h.2⟩
      have hd' : polarPoint p ∈ disk := (polar_disk p h.1).2 hr
      by_cases hS : polarPoint p ∈ s
      · rw [Set.indicator_of_mem (show p ∈ polarPoint ⁻¹' s ∩ polarDomain from ⟨hS,hpD⟩)]
        dsimp [f]
        rw [Set.indicator_of_mem (show polarPoint p ∈ s ∩ disk from ⟨hS,hd'⟩), ← ENNReal.ofReal_mul h.1.le, polar_density p ⟨h.1,hr⟩]
      · rw [Set.indicator_of_notMem (show p ∉ polarPoint ⁻¹' s ∩ polarDomain from fun h' => hS h'.1)]
        dsimp [f]
        rw [Set.indicator_of_notMem (show polarPoint p ∉ s ∩ disk from fun h' => hS h'.1), mul_zero]
    · rw [Set.indicator_of_notMem (show p ∉ polarPoint ⁻¹' s ∩ polarDomain from fun h' => hr h'.2.1.2)]
      dsimp [f]
      rw [Set.indicator_of_notMem (show polarPoint p ∉ s ∩ disk from fun h' => hr ((polar_disk p h.1).1 h'.2)), mul_zero]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem]
    exact fun h => hp (ht.mpr ⟨h.2.1.1,h.2.2⟩)

/-- Equality of measures, rather than equality only on the whole disk. -/
theorem disk_measure_eq : Measure.map polarPoint polarVolume = diskVolume := by
  ext s hs
  rw [Measure.map_apply polarPoint_measurable hs, disk_borel s hs]

theorem hemisphere_measure_eq :
    Measure.map (graph ∘ polarPoint) polarVolume = hemisphereVolume := by
  rw [hemisphereVolume, ← disk_measure_eq,
    Measure.map_map graph_continuous.measurable polarPoint_measurable]

theorem hemisphere_borel (s : Set (Fin 3 → ℝ)) (hs : MeasurableSet s) :
    hemisphereVolume s = polarVolume ((graph ∘ polarPoint) ⁻¹' s) := by
  rw [← hemisphere_measure_eq,
    Measure.map_apply (graph_continuous.measurable.comp polarPoint_measurable) hs]

#print axioms polarPoint_measurable
#print axioms disk_borel
#print axioms disk_measure_eq
#print axioms hemisphere_measure_eq
#print axioms hemisphere_borel
end Manuscript17.CassiniBorelVolume
