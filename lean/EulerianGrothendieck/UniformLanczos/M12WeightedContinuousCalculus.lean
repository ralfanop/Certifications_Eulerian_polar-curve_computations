import UniformLanczos.M12WeightedMultiplier

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open UniformLanczos.ActualWeightedHilbert20261130 (supportInterval weightedMeasure)
open UniformLanczos.ActualComplexWeightedHilbert20261201 (ComplexH complexCoordinate complex_coordinate_ae)
open UniformLanczos.M12WeightedMultiplier
namespace UniformLanczos.M12WeightedContinuousCalculus

local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

abbrev WOp (M : ℕ) := ComplexH M →L[ℂ] ComplexH M

def mult (M : ℕ) (f : C(supportInterval,ℂ)) : WOp M :=
  multiplier M f f.continuous ‖f‖ f.norm_coe_le_norm

theorem mult_ae (M : ℕ) (f : C(supportInterval,ℂ)) (v : ComplexH M) :
    mult M f v =ᵐ[weightedMeasure M] (fun x => f x*v x) :=
  multiplier_ae M f f.continuous ‖f‖ f.norm_coe_le_norm v

/-- The continuous functional representation is an actual unital
algebra homomorphism on the weighted Hilbert space. -/
def multHom (M : ℕ) : C(supportInterval,ℂ) →ₐ[ℂ] WOp M where
  toFun := mult M
  map_zero' := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [mult_ae M 0 v,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=weightedMeasure M)] with x hx hz
    change mult M 0 v x = (0:ComplexH M) x
    rw [hx,hz]
    simp
  map_one' := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [mult_ae M 1 v] with x hx
    change mult M 1 v x = v x
    simpa using hx
  map_add' f g := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [mult_ae M (f+g) v,mult_ae M f v,mult_ae M g v,
      Lp.coeFn_add (mult M f v) (mult M g v)] with x h1 h2 h3 h4
    change mult M (f+g) v x = (mult M f v+mult M g v) x
    simp only [Pi.add_apply] at h4
    rw [h1,h4,h2,h3]
    change (f x+g x)*v x=f x*v x+g x*v x
    ring
  map_mul' f g := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [mult_ae M (f*g) v,mult_ae M f (mult M g v),mult_ae M g v] with x h1 h2 h3
    change mult M (f*g) v x = mult M f (mult M g v) x
    rw [h1,h2,h3]
    change (f x*g x)*v x=f x*(g x*v x)
    ring
  commutes' c := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [mult_ae M (algebraMap ℂ C(supportInterval,ℂ) c) v,Lp.coeFn_smul c v] with x hx hy
    change mult M (algebraMap ℂ C(supportInterval,ℂ) c) v x = (c • v) x
    rw [hx,hy]
    rfl

theorem multHom_continuous (M : ℕ) : Continuous (multHom M) := by
  let L := (multHom M).toLinearMap.mkContinuous 1 (fun f => by
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact multiplier_norm M f f.continuous ‖f‖ f.norm_coe_le_norm)
  exact L.continuous

def coord : C(supportInterval,ℂ) :=
  ⟨fun x => ((x:ℝ):ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩

theorem multHom_coord (M : ℕ) : multHom M coord=complexCoordinate M := by
  apply ContinuousLinearMap.ext; intro v; apply Lp.ext
  filter_upwards [mult_ae M coord v,complex_coordinate_ae M v] with x hx hy
  change mult M coord v x=complexCoordinate M v x
  exact hx.trans hy.symm

end UniformLanczos.M12WeightedContinuousCalculus
#print axioms UniformLanczos.M12WeightedContinuousCalculus.mult_ae
#print axioms UniformLanczos.M12WeightedContinuousCalculus.multHom_continuous
#print axioms UniformLanczos.M12WeightedContinuousCalculus.multHom_coord
