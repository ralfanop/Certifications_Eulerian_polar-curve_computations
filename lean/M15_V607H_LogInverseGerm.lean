import M15_V607G_ExplicitGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! An analytic two-variable inverse germ for the logarithmic
coordinate. The variables are 1/ell and log(ell)/ell, not ell and
log(ell) treated as independent unbounded quantities. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Filter Set Topology Asymptotics
open scoped NNReal
namespace M15.Normalized.ComplexGeometry

def logInverseMap (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1,p.2-b*p.1*Real.log (1+p.2))

theorem logInverseMap_zero (b : ℝ) : logInverseMap b 0=0 := by
  simp [logInverseMap]

theorem logInverseMap_analytic (b : ℝ) : AnalyticAt ℝ (logInverseMap b) 0 := by
  have hf : AnalyticAt ℝ (fun p : ℝ×ℝ => p.1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hg : AnalyticAt ℝ (fun p : ℝ×ℝ => p.2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  let g₁ : ℝ×ℝ → ℝ := fun p => 1+p.2
  have hplus : AnalyticAt ℝ g₁ 0 := analyticAt_const.add hg
  have hlog : AnalyticAt ℝ Real.log (g₁ 0) := analyticAt_log (by simp [g₁])
  have hl : AnalyticAt ℝ (fun p : ℝ×ℝ => Real.log (1+p.2)) 0 := hlog.comp hplus
  exact hf.prod (hg.sub ((analyticAt_const.mul hf).mul hl))

theorem logInverseMap_deriv (b : ℝ) :
    HasFDerivAt (logInverseMap b) (ContinuousLinearMap.id ℝ (ℝ×ℝ)) 0 := by
  have hf : HasFDerivAt (fun p : ℝ×ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have hg : HasFDerivAt (fun p : ℝ×ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have hl := (HasFDerivAt.const_add (1:ℝ) hg).log (by norm_num)
  have hp := (hf.const_mul b).mul hl
  have hp' : HasFDerivAt (fun p : ℝ×ℝ => b*p.1*Real.log (1+p.2)) (0 : (ℝ×ℝ) →L[ℝ] ℝ) 0 := by
    convert hp using 1 <;> simp
  have h := hf.prodMk (hg.sub hp')
  convert h using 1
  ext <;> simp

theorem logInverseMap_strict (b : ℝ) :
    HasStrictFDerivAt (logInverseMap b) (ContinuousLinearMap.id ℝ (ℝ×ℝ)) 0 := by
  rw [← (logInverseMap_deriv b).fderiv]
  exact (logInverseMap_analytic b).hasStrictFDerivAt

def logInverseHomeomorph (b : ℝ) : PartialHomeomorph (ℝ×ℝ) (ℝ×ℝ) :=
  (show HasStrictFDerivAt (logInverseMap b)
      (ContinuousLinearEquiv.refl ℝ (ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) 0 from
        logInverseMap_strict b).toPartialHomeomorph (logInverseMap b)

def logInverseGerm (b : ℝ) (p : ℝ×ℝ) : ℝ×ℝ :=
  (logInverseHomeomorph b).symm p

theorem logInverseHomeomorph_source (b : ℝ) : (0:ℝ×ℝ) ∈ (logInverseHomeomorph b).source := by
  unfold logInverseHomeomorph
  exact (logInverseMap_strict b).mem_toPartialHomeomorph_source

theorem logInverseHomeomorph_apply (b : ℝ) :
    (logInverseHomeomorph b : (ℝ×ℝ) → (ℝ×ℝ))=logInverseMap b := rfl

theorem logInverseGerm_zero (b : ℝ) : logInverseGerm b 0=0 := by
  have h := (logInverseHomeomorph b).left_inv (logInverseHomeomorph_source b)
  rw [logInverseHomeomorph_apply,logInverseMap_zero] at h
  exact h

theorem logInverseGerm_analytic (b : ℝ) : AnalyticAt ℝ (logInverseGerm b) 0 := by
  have h := (logInverseHomeomorph b).analyticAt_symm' (i:=ContinuousLinearEquiv.refl ℝ (ℝ×ℝ))
    (logInverseHomeomorph_source b) (by rw [logInverseHomeomorph_apply]; exact logInverseMap_analytic b)
    (by rw [logInverseHomeomorph_apply,(logInverseMap_deriv b).fderiv]; rfl)
  rw [logInverseHomeomorph_apply,logInverseMap_zero] at h
  exact h

theorem logInverseGerm_left (b : ℝ) :
    ∀ᶠ p in 𝓝 (0:ℝ×ℝ), logInverseGerm b (logInverseMap b p)=p := by
  filter_upwards [(logInverseHomeomorph b).open_source.mem_nhds (logInverseHomeomorph_source b)] with p hp
  exact (logInverseHomeomorph b).left_inv hp

theorem logInverseGerm_right (b : ℝ) :
    ∀ᶠ p in 𝓝 (0:ℝ×ℝ), logInverseMap b (logInverseGerm b p)=p := by
  have h := (logInverseHomeomorph b).map_source (logInverseHomeomorph_source b)
  rw [logInverseHomeomorph_apply,logInverseMap_zero] at h
  filter_upwards [(logInverseHomeomorph b).open_target.mem_nhds h] with p hp
  exact (logInverseHomeomorph b).right_inv hp

theorem logInverseGerm_lipschitz (b : ℝ) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 (0:ℝ×ℝ), LipschitzOnWith K (logInverseGerm b) s :=
  (logInverseGerm_analytic b).hasStrictFDerivAt.exists_lipschitzOnWith

/-- A single analytic germ for the inverse generator. The second input
is the bounded iterated-log scale. -/
def inverseGeneratorGerm (a b d : ℝ) (p : ℝ×ℝ) : ℝ :=
  a*p.1/(1+(logInverseGerm b (p.1,b*p.2-(b*Real.log a+d)*p.1)).2)

theorem inverseGeneratorGerm_zero (a b d : ℝ) : inverseGeneratorGerm a b d 0=0 := by
  simp [inverseGeneratorGerm]

theorem inverseGeneratorGerm_analytic (a b d : ℝ) : AnalyticAt ℝ (inverseGeneratorGerm a b d) 0 := by
  have hf : AnalyticAt ℝ (fun p : ℝ×ℝ => p.1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have hg : AnalyticAt ℝ (fun p : ℝ×ℝ => p.2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  let arg : ℝ×ℝ → ℝ×ℝ := fun p => (p.1,b*p.2-(b*Real.log a+d)*p.1)
  have harg : AnalyticAt ℝ arg 0 := hf.prod ((analyticAt_const.mul hg).sub (analyticAt_const.mul hf))
  have harg0 : arg 0=0 := by simp [arg]
  have hG : AnalyticAt ℝ (logInverseGerm b) (arg 0) := harg0.symm ▸ logInverseGerm_analytic b
  have hG' := hG.comp harg
  have hs : AnalyticAt ℝ (fun p : ℝ×ℝ => (logInverseGerm b (arg p)).2) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hG'
  refine (analyticAt_const.mul hf).div (analyticAt_const.add hs) ?_
  simp [arg,Function.comp_def,logInverseGerm_zero]

/-- Every analytic germ on the two logarithmic scales admits a single
coherent homogeneous Taylor sequence and an all-order norm remainder. -/
theorem two_scale_analytic_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ×ℝ → E} (hf : AnalyticAt ℝ f 0) :
    ∃ p : FormalMultilinearSeries ℝ (ℝ×ℝ) E,
      (∀ᶠ z in 𝓝 (0:ℝ×ℝ), HasSum (fun n => p n (fun _ => z)) (f z)) ∧
      ∀ N : ℕ, ∃ C : ℝ, 0<C ∧ ∀ᶠ z in 𝓝 (0:ℝ×ℝ),
        ‖f z-p.partialSum N z‖ ≤ C*‖z‖^N := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p,?_,fun N => ?_⟩
  · simpa only [zero_add] using hp.eventually_hasSum
  · obtain ⟨C,hC,hb⟩ := (hp.isBigO_sub_partialSum_pow N).exists_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [hb.bound] with z hz
    simpa only [zero_add,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hz

end M15.Normalized.ComplexGeometry
