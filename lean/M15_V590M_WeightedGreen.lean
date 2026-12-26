import M15_V590M_WeightedNumerator
import M15_V590M_HilbertWeights

noncomputable section
set_option maxHeartbeats 800000
open Set Complex Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable {d : CentralData k n c a b B D}

namespace GrowthRegion
variable (e : d.GrowthRegion)

def exponent : ℝ := e.L+1

theorem exponent_pos : 0 < e.exponent := by unfold exponent; linarith [e.Lpos]

def transferOp :
    (WeightedL2 (-1) →L[ℂ] WeightedL2 (-1)) ≃L[ℂ]
      (WeightedL2 e.exponent →L[ℂ] WeightedL2 (-e.exponent)) :=
  (weightUnitary (-1) e.exponent).toContinuousLinearEquiv.arrowCongr
    (weightUnitary (-1) (-e.exponent)).toContinuousLinearEquiv

def numeratorOp (q : ℂ) : WeightedL2 e.exponent →L[ℂ] WeightedL2 (-e.exponent) :=
  e.transferOp (BKernel.opCLM (weightMeasure (-1)) (e.numeratorBCF q))

theorem numeratorOp_analytic : AnalyticOnNhd ℂ e.numeratorOp e.U := by
  intro q hq
  have h := BKernel.opCLM_analytic (weightMeasure (-1)) e.numeratorBCF_analytic q hq
  exact (e.transferOp.toContinuousLinearMap.analyticAt _).comp h

def weightedResolvent (q : ℂ) : WeightedL2 e.exponent →L[ℂ] WeightedL2 (-e.exponent) :=
  (d.W q)⁻¹ • e.numeratorOp q

theorem weightedResolvent_meromorphic : MeromorphicOn e.weightedResolvent e.U :=
  (d.W_analytic.mono e.subD).meromorphicOn.inv.smul e.numeratorOp_analytic.meromorphicOn

theorem weightedResolvent_regular {q : ℂ} (hq : q ∈ e.U) (hn : d.W q ≠ 0) :
    AnalyticAt ℂ e.weightedResolvent q :=
  ((d.W_analytic q (e.subD hq)).inv hn).smul (e.numeratorOp_analytic q hq)

theorem transferOp_apply (T : WeightedL2 (-1) →L[ℂ] WeightedL2 (-1)) (f : WeightedL2 e.exponent) :
    e.transferOp T f = weightUnitary (-1) (-e.exponent) (T (weightUnitary e.exponent (-1) f)) := by
  change weightUnitary (-1) (-e.exponent) (T ((weightUnitary (-1) e.exponent).symm f)) = _
  congr 2
  apply (weightUnitary (-1) e.exponent).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (weightTransfer_inverse e.exponent (-1) f).symm

theorem numeratorOp_ae {q : ℂ} (hq : q ∈ e.U) (f : WeightedL2 e.exponent) :
    (fun x => e.numeratorOp q f x) =ᵐ[weightMeasure (-e.exponent)]
      fun x => ∫ y, d.numerator x y q * f y := by
  let g := weightUnitary e.exponent (-1) f
  let T := BKernel.opCLM (weightMeasure (-1)) (e.numeratorBCF q)
  have hg := (ae_weightMeasure (-1)).mp (weightUnitary_ae e.exponent (-1) f)
  have hout := weightUnitary_ae (-1) (-e.exponent) (T g)
  have hk := BKernel.op_ae (weightMeasure (-1)) (e.numeratorBCF q) g
  have hk' := (ae_weightMeasure (-e.exponent)).mpr ((ae_weightMeasure (-1)).mp hk)
  filter_upwards [hout,hk'] with x hx hkx
  rw [numeratorOp,e.transferOp_apply]
  change weightUnitary (-1) (-e.exponent) (T g) x = _
  rw [hx]
  rw [show T = BKernel.op (weightMeasure (-1)) (e.numeratorBCF q) from rfl,hkx,← integral_const_mul]
  unfold weightMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((weight_cont _).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  rw [ENNReal.toReal_ofReal (weight_pos _ _).le,e.numeratorBCF_apply hq]
  change (weight (2*(-1)) y:ℂ) * ((weight (-1 - -e.exponent) x:ℂ) *
    (d.weightedNumeratorRaw e.L q (x,y)*g y)) = d.numerator x y q*f y
  rw [show g y = (weight (e.exponent- -1) y:ℂ)*f y from hy]
  unfold weightedNumeratorRaw damping
  have hxw : (weight (-1 - -e.exponent) x:ℂ)*(Real.exp (-e.L*|x|):ℂ)=1 := by
    rw [← Complex.ofReal_mul,weight,← Real.exp_add]
    rw [show (-1 - -e.exponent)*|x| + -e.L*|x|=0 by dsimp [exponent]; ring,Real.exp_zero,Complex.ofReal_one]
  have hyw : (weight (2*(-1)) y:ℂ)*(Real.exp (-e.L*|y|):ℂ)*(weight (e.exponent - -1) y:ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    unfold weight
    rw [← Real.exp_add,← Real.exp_add]
    rw [show 2*(-1)*|y| + -e.L*|y| + (e.exponent- -1)*|y|=0 by dsimp [exponent]; ring,Real.exp_zero,Complex.ofReal_one]
  calc
    _ = ((weight (-1 - -e.exponent) x:ℂ)*(Real.exp (-e.L*|x|):ℂ)) *
      ((weight (2*(-1)) y:ℂ)*(Real.exp (-e.L*|y|):ℂ)*(weight (e.exponent- -1) y:ℂ)) *
      (d.numerator x y q*f y) := by ring
    _ = _ := by rw [hxw,hyw,one_mul,one_mul]

theorem weightedResolvent_ae {q : ℂ} (hq : q ∈ e.U) (f : WeightedL2 e.exponent) :
    (fun x => e.weightedResolvent q f x) =ᵐ[weightMeasure (-e.exponent)]
      fun x => ∫ y, d.green x y q * f y := by
  filter_upwards [e.numeratorOp_ae hq f,Lp.coeFn_smul (d.W q)⁻¹ (e.numeratorOp q f)] with x hx hs
  change ((d.W q)⁻¹ • e.numeratorOp q f) x = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hx,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by unfold green; ring

end GrowthRegion
end M15.Normalized.ComplexGeometry.CentralData
