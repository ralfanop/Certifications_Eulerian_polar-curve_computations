import M15_V590Q_CoreKernels

noncomputable section
set_option maxHeartbeats 950000
open Set Complex Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def coreWeight (R : ℝ) := g.coreExponent c R+1

theorem coreWeight_pos (R : ℝ) : 0 < g.coreWeight c R := by
  unfold coreWeight
  linarith [g.coreExponent_ge c R]

abbrev CoreOp (R : ℝ) := WeightedL2 (g.coreWeight c R) →L[ℂ] WeightedL2 (-g.coreWeight c R)

def coreTransfer (R : ℝ) :
    (WeightedL2 (-1) →L[ℂ] WeightedL2 (-1)) ≃L[ℂ] g.CoreOp c R :=
  (weightUnitary (-1) (g.coreWeight c R)).toContinuousLinearEquiv.arrowCongr
    (weightUnitary (-1) (-g.coreWeight c R)).toContinuousLinearEquiv

def coreLift (R : ℝ) : BKernel →L[ℂ] g.CoreOp c R :=
  (g.coreTransfer c R).toContinuousLinearMap.comp (BKernel.opCLM (weightMeasure (-1)))

theorem coreTransfer_apply (R : ℝ) (T : WeightedL2 (-1) →L[ℂ] WeightedL2 (-1))
    (f : WeightedL2 (g.coreWeight c R)) :
    g.coreTransfer c R T f = weightUnitary (-1) (-g.coreWeight c R) (T (weightUnitary (g.coreWeight c R) (-1) f)) := by
  change weightUnitary (-1) (-g.coreWeight c R) (T ((weightUnitary (-1) (g.coreWeight c R)).symm f)) = _
  congr 2
  apply (weightUnitary (-1) (g.coreWeight c R)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (weightTransfer_inverse (g.coreWeight c R) (-1) f).symm

theorem coreLift_ae (R : ℝ) (K : BKernel) (h : ℝ → ℝ → ℂ)
    (hh : ∀ x y, K (x,y) = damping (g.coreExponent c R) x*damping (g.coreExponent c R) y*h x y)
    (f : WeightedL2 (g.coreWeight c R)) :
    (fun x => g.coreLift c R K f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
      fun x => ∫ y, h x y*f y := by
  let s := g.coreWeight c R
  let L := g.coreExponent c R
  let f₀ := weightUnitary s (-1) f
  let T := BKernel.opCLM (weightMeasure (-1)) K
  have hg := (ae_weightMeasure (-1)).mp (weightUnitary_ae s (-1) f)
  have hout := weightUnitary_ae (-1) (-s) (T f₀)
  have hk := BKernel.op_ae (weightMeasure (-1)) K f₀
  have hk' := (ae_weightMeasure (-s)).mpr ((ae_weightMeasure (-1)).mp hk)
  filter_upwards [hout,hk'] with x hx hkx
  change g.coreTransfer c R T f x = _
  rw [g.coreTransfer_apply]
  change weightUnitary (-1) (-s) (T f₀) x = _
  rw [hx,show T = BKernel.op (weightMeasure (-1)) K from rfl,hkx,← integral_const_mul]
  unfold weightMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((weight_cont _).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  rw [ENNReal.toReal_ofReal (weight_pos _ _).le,hh]
  change (weight (2*(-1)) y:ℂ)*((weight (-1 - -s) x:ℂ)*
    (damping L x*damping L y*h x y*f₀ y)) = h x y*f y
  rw [show f₀ y = (weight (s- -1) y:ℂ)*f y from hy]
  unfold damping
  have hxw : (weight (-1 - -s) x:ℂ)*(Real.exp (-L*|x|):ℂ)=1 := by
    rw [← Complex.ofReal_mul,weight,← Real.exp_add]
    rw [show (-1 - -s)*|x| + -L*|x|=0 by dsimp [s,L,coreWeight]; ring,Real.exp_zero,Complex.ofReal_one]
  have hyw : (weight (2*(-1)) y:ℂ)*(Real.exp (-L*|y|):ℂ)*(weight (s- -1) y:ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    unfold weight
    rw [← Real.exp_add,← Real.exp_add]
    rw [show 2*(-1)*|y| + -L*|y| + (s- -1)*|y|=0 by dsimp [s,L,coreWeight]; ring,Real.exp_zero,Complex.ofReal_one]
  calc
    _ = ((weight (-1 - -s) x:ℂ)*(Real.exp (-L*|x|):ℂ))*
      ((weight (2*(-1)) y:ℂ)*(Real.exp (-L*|y|):ℂ)*(weight (s- -1) y:ℂ))*
      (h x y*f y) := by ring
    _ = _ := by rw [hxw,hyw,one_mul,one_mul]

def crossOp (R : ℝ) (e : ℂ) : g.CoreOp c R := g.coreLift c R (g.coreCrossBCF c R e)
def evenOp (R : ℝ) (e : ℂ) : g.CoreOp c R := g.coreLift c R (g.coreEvenBCF c R e)
def oddOp (R : ℝ) (e : ℂ) : g.CoreOp c R := g.coreLift c R (g.coreOddBCF c R e)

theorem crossOp_analytic (R : ℝ) : AnalyticOnNhd ℂ (g.crossOp c R) (ball 0 R) :=
  fun e he => ((g.coreLift c R).analyticAt _).comp (g.coreCrossBCF_analytic c R e he)

theorem evenOp_analytic (R : ℝ) : AnalyticOnNhd ℂ (g.evenOp c R) (ball 0 R) :=
  fun e he => ((g.coreLift c R).analyticAt _).comp (g.coreEvenBCF_analytic c R e he)

theorem oddOp_analytic (R : ℝ) : AnalyticOnNhd ℂ (g.oddOp c R) (ball 0 R) :=
  fun e he => ((g.coreLift c R).analyticAt _).comp (g.coreOddBCF_analytic c R e he)

theorem crossOp_ae (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (f : WeightedL2 (g.coreWeight c R)) :
    (fun x => g.crossOp c R e f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
      fun x => ∫ y, g.crossCore c e x y*f y :=
  g.coreLift_ae c R _ _ (g.coreCrossBCF_apply c R he) f

theorem evenOp_ae (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (f : WeightedL2 (g.coreWeight c R)) :
    (fun x => g.evenOp c R e f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
      fun x => ∫ y, g.evenCore c e x y*f y :=
  g.coreLift_ae c R _ _ (g.coreEvenBCF_apply c R he) f

theorem oddOp_ae (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (f : WeightedL2 (g.coreWeight c R)) :
    (fun x => g.oddOp c R e f x) =ᵐ[weightMeasure (-g.coreWeight c R)]
      fun x => ∫ y, g.oddCore c e x y*f y :=
  g.coreLift_ae c R _ _ (g.coreOddBCF_apply c R he) f

end M15.Normalized.ComplexGeometry.LogGeometry
