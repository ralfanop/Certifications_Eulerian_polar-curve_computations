import M15_V590L_GreenResponse

/-! A bounded integral operator on the continuous functions of a compact
coordinate set. Its dependence on the continuous kernel is linear and
bounded in the operator norm. -/
noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory Topology
namespace M15.CentralODE
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K]
variable (μ : Measure K) [IsFiniteMeasure μ]

theorem continuousMap_integrable (f : C(K,ℂ)) : Integrable f μ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm f x)

def integrationCLM : C(K,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (continuousMap_integrable μ f) (continuousMap_integrable μ g)
      map_smul' := fun r f => integral_smul r (fun x => f x) }
    (μ.real univ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm f x))

def kernelAction (g : C(K×K,ℂ)) (f : C(K,ℂ)) : C(K,ℂ) :=
  ⟨fun x => integrationCLM μ (g.curry x * f),
   (integrationCLM μ).continuous.comp (g.curry.continuous.mul continuous_const)⟩

theorem kernelAction_apply (g : C(K×K,ℂ)) (f : C(K,ℂ)) (x : K) :
    kernelAction μ g f x = ∫ y, g (x,y)*f y ∂μ := rfl

theorem kernelAction_bound (g : C(K×K,ℂ)) (f : C(K,ℂ)) :
    ‖kernelAction μ g f‖ ≤ (μ.real univ*‖g‖)*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [kernelAction_apply]
  calc
    _ ≤ (‖g‖*‖f‖)*μ.real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [] with y
      rw [norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm g (x,y))
        (ContinuousMap.norm_coe_le_norm f y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

def kernelOp (g : C(K×K,ℂ)) : C(K,ℂ) →L[ℂ] C(K,ℂ) :=
  LinearMap.mkContinuous
    { toFun := kernelAction μ g
      map_add' := by
        intro f h
        ext x
        rw [kernelAction_apply,ContinuousMap.add_apply,kernelAction_apply,kernelAction_apply]
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add (continuousMap_integrable μ (g.curry x*f)) (continuousMap_integrable μ (g.curry x*h))
      map_smul' := by
        intro r f
        ext x
        rw [kernelAction_apply,ContinuousMap.smul_apply,kernelAction_apply]
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [mul_left_comm (g (_, _)) r]
        exact integral_const_mul _ _ }
    (μ.real univ*‖g‖) (kernelAction_bound μ g)

theorem kernelOp_apply (g : C(K×K,ℂ)) (f : C(K,ℂ)) (x : K) :
    kernelOp μ g f x = ∫ y, g (x,y)*f y ∂μ := rfl

theorem kernelOp_bound (g : C(K×K,ℂ)) : ‖kernelOp μ g‖ ≤ μ.real univ*‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (kernelAction_bound μ g)

def kernelOperatorCLM : C(K×K,ℂ) →L[ℂ] (C(K,ℂ) →L[ℂ] C(K,ℂ)) :=
  LinearMap.mkContinuous
    { toFun := kernelOp μ
      map_add' := by
        intro g h
        ext f x
        simp only [ContinuousLinearMap.add_apply,ContinuousMap.add_apply,kernelOp_apply,add_mul]
        exact integral_add (continuousMap_integrable μ (g.curry x*f)) (continuousMap_integrable μ (h.curry x*f))
      map_smul' := by
        intro r g
        ext f x
        simp only [ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,kernelOp_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
        exact integral_const_mul _ _ }
    (μ.real univ) (kernelOp_bound μ)

theorem kernelOperatorCLM_apply (g : C(K×K,ℂ)) (f : C(K,ℂ)) (x : K) :
    kernelOperatorCLM μ g f x = ∫ y, g (x,y)*f y ∂μ := rfl

theorem kernelOperator_analytic (F : ℂ → C(K×K,ℂ)) {D : Set ℂ} (h : AnalyticOnNhd ℂ F D) :
    AnalyticOnNhd ℂ (fun q => kernelOperatorCLM μ (F q)) D := by
  intro q hq
  have hl := @ContinuousLinearMap.analyticAt ℂ _ C(K×K,ℂ) _ _ (C(K,ℂ) →L[ℂ] C(K,ℂ)) _ _ (kernelOperatorCLM μ) (F q)
  exact hl.comp (h q hq)

end M15.CentralODE
