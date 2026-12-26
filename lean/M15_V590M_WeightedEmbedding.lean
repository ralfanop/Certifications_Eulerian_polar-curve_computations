import M15_V590M_HilbertWeights
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace M15.Jost522.Fredholm

instance weightMeasure_locallyFinite (s : ℝ) : IsLocallyFiniteMeasure (weightMeasure s) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (weight_cont _)

theorem weightMeasure_mono {s t : ℝ} (h : s ≤ t) : weightMeasure s ≤ weightMeasure t := by
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)))

def measureInclusionLinear {μ ν : Measure ℝ} (h : ν ≤ μ) : Ltwo μ →ₗ[ℂ] Ltwo ν where
  toFun f := ((Lp.memLp f).mono_measure h).toLp f
  map_add' f g := by
    apply Lp.ext
    have ha := (Measure.absolutelyContinuous_of_le h).ae_le (Lp.coeFn_add f g)
    filter_upwards [((Lp.memLp (f+g)).mono_measure h).coeFn_toLp,
      ((Lp.memLp f).mono_measure h).coeFn_toLp,((Lp.memLp g).mono_measure h).coeFn_toLp,ha,
      Lp.coeFn_add (((Lp.memLp f).mono_measure h).toLp f) (((Lp.memLp g).mono_measure h).toLp g)] with x hfg hf hg hab hadd
    rw [hfg,hadd,Pi.add_apply,hf,hg]
    exact hab
  map_smul' z f := by
    apply Lp.ext
    have ha := (Measure.absolutelyContinuous_of_le h).ae_le (Lp.coeFn_smul z f)
    filter_upwards [((Lp.memLp (z • f)).mono_measure h).coeFn_toLp,((Lp.memLp f).mono_measure h).coeFn_toLp,ha,
      Lp.coeFn_smul z (((Lp.memLp f).mono_measure h).toLp f)] with x hz hf hab hsm
    simp only [RingHom.id_apply]
    rw [hz,hsm,Pi.smul_apply,hf]
    exact hab

theorem measureInclusion_bound {μ ν : Measure ℝ} (h : ν ≤ μ) (f : Ltwo μ) :
    ‖measureInclusionLinear h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_mono_measure _ h)

def measureInclusion {μ ν : Measure ℝ} (h : ν ≤ μ) : Ltwo μ →L[ℂ] Ltwo ν :=
  (measureInclusionLinear h).mkContinuous 1 (by intro f; simpa using measureInclusion_bound h f)

theorem measureInclusion_ae {μ ν : Measure ℝ} (h : ν ≤ μ) (f : Ltwo μ) :
    (fun x => measureInclusion h f x)=ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

def physicalInput {s : ℝ} (hs : 0 ≤ s) : WeightedL2 s →L[ℂ] Ltwo (volume : Measure ℝ) :=
  measureInclusion (weightMeasure_zero ▸ weightMeasure_mono hs)

def physicalOutput {s : ℝ} (hs : 0 ≤ s) : Ltwo (volume : Measure ℝ) →L[ℂ] WeightedL2 (-s) :=
  measureInclusion (weightMeasure_zero ▸ weightMeasure_mono (neg_nonpos.mpr hs))

theorem physicalInput_ae {s : ℝ} (hs : 0 ≤ s) (f : WeightedL2 s) :
    (fun x => physicalInput hs f x)=ᵐ[volume] f := measureInclusion_ae _ f

theorem physicalOutput_ae {s : ℝ} (hs : 0 ≤ s) (f : Ltwo (volume : Measure ℝ)) :
    (fun x => physicalOutput hs f x)=ᵐ[weightMeasure (-s)] f := measureInclusion_ae _ f

theorem dense_compact_representatives (s : ℝ) : Dense {f : WeightedL2 s |
    ∃ g : ℝ → ℂ, Continuous g ∧ HasCompactSupport g ∧ (fun x => f x)=ᵐ[weightMeasure s] g} := by
  apply Metric.dense_iff.mpr
  intro f ε hε
  obtain ⟨g,hgs,hsub,hgc,hgm⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.coe_ne_top
      (show ENNReal.ofReal (ε/2) ≠ 0 from ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  let v : WeightedL2 s := hgm.toLp g
  refine ⟨v,?_,⟨g,hgc,hgs,hgm.coeFn_toLp⟩⟩
  have he : eLpNorm (fun x => f x-v x) 2 (weightMeasure s) = eLpNorm (fun x => f x-g x) 2 (weightMeasure s) :=
    eLpNorm_congr_ae (hgm.coeFn_toLp.mono fun x hx => by change v x = g x at hx; dsimp only; rw [hx])
  have hnorm : ‖f-v‖ ≤ ε/2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub f v)]
    change (eLpNorm (fun x => f x-v x) 2 (weightMeasure s)).toReal ≤ ε/2
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [Metric.mem_ball,dist_eq_norm]
  rw [norm_sub_rev v f]
  exact hnorm.trans_lt (by linarith)

end M15.Jost522.Fredholm
