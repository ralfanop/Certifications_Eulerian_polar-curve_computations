import SpecialImaginaryPoint.M14MagneticFormClosure

/-! M14.130 (190–199): actual magnetic form-domain graph and weak
operator. Use the established covariant graph and its closability,
rather than postulating a self-adjoint operator. The smooth-core
identification is an integration-by-parts consequence of the existing
formal adjoint theorem. Self-adjointness, compact resolvent and the
heat semigroup comparison require further work. -/
noncomputable section
namespace Manuscript14.MagneticWeakOperator
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

theorem mag_sub (h : ℝ) (v : Plane) (a : Plane → ℝ)
    (f g : Field) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    mag h v a (f-g) = mag h v a f-mag h v a g := by
  funext x
  unfold mag momentum directional
  rw [fderiv_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply]
  ring

theorem joint_core_sub (h : ℝ) (a1 a2 : Plane → ℝ) (p q : H × H × H)
    (hp : p ∈ jointGraph h a1 a2) (hq : q ∈ jointGraph h a1 a2) :
    p-q ∈ jointGraph h a1 a2 := by
  obtain ⟨f,hf,hfc,hp0,hp1,hp2⟩ := hp
  obtain ⟨g,hg,hgc,hq0,hq1,hq2⟩ := hq
  refine ⟨f-g,hf.sub hg,hfc.sub hgc,?_,?_,?_⟩
  · change ((p.1-q.1 : H) : Plane → ℂ) =ᵐ[volume] f-g
    filter_upwards [Lp.coeFn_sub p.1 q.1,hp0,hq0] with x hx hxf hxg
    simpa only [Pi.sub_apply,hxf,hxg] using hx
  · change ((p.2.1-q.2.1 : H) : Plane → ℂ) =ᵐ[volume] mag h e1 a1 (f-g)
    rw [mag_sub h e1 a1 f g (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
    filter_upwards [Lp.coeFn_sub p.2.1 q.2.1,hp1,hq1] with x hx hxf hxg
    simpa only [Pi.sub_apply,hxf,hxg] using hx
  · change ((p.2.2-q.2.2 : H) : Plane → ℂ) =ᵐ[volume] mag h e2 a2 (f-g)
    rw [mag_sub h e2 a2 f g (hf.of_le (by norm_num)) (hg.of_le (by norm_num))]
    filter_upwards [Lp.coeFn_sub p.2.2 q.2.2,hp2,hq2] with x hx hxf hxg
    simpa only [Pi.sub_apply,hxf,hxg] using hx

def closedJoint (h : ℝ) (a1 a2 : Plane → ℝ) : Set (H × H × H) :=
  closure (jointGraph h a1 a2)

theorem closed_joint_sub (h : ℝ) (a1 a2 : Plane → ℝ) (p q : H × H × H)
    (hp : p ∈ closedJoint h a1 a2) (hq : q ∈ closedJoint h a1 a2) :
    p-q ∈ closedJoint h a1 a2 := by
  obtain ⟨f,hf,htf⟩ := mem_closure_iff_seq_limit.mp hp
  obtain ⟨g,hg,htg⟩ := mem_closure_iff_seq_limit.mp hq
  exact mem_closure_iff_seq_limit.mpr
    ⟨fun n => f n-g n,fun n => joint_core_sub h a1 a2 _ _ (hf n) (hg n),htf.sub htg⟩

theorem closed_joint_unique (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u d1 d2 e1' e2' : H)
    (hd : (u,d1,d2) ∈ closedJoint h a1 a2)
    (he : (u,e1',e2') ∈ closedJoint h a1 a2) : d1=e1' ∧ d2=e2' := by
  have hs := closed_joint_sub h a1 a2 (u,d1,d2) (u,e1',e2') hd he
  have hs' : (0,d1-e1',d2-e2') ∈ closure (jointGraph h a1 a2) := by
    simpa only [closedJoint,Prod.sub_def,sub_self] using hs
  have hh := jointGraph_closable h a1 a2 ha1 ha2 _ _ hs'
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩

def formDomain (h : ℝ) (a1 a2 : Plane → ℝ) : Set H :=
  {u | ∃ d1 d2, (u,d1,d2) ∈ closedJoint h a1 a2}

theorem actual_form_domain_dense (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) : Dense (formDomain h a1 a2) := by
  apply smoothSet_dense.mono
  intro u hu
  obtain ⟨f,huf,hfc,hf⟩ := hu
  let d1 := mag_memLp h e1 a1 ha1 f hf hfc
  let d2 := mag_memLp h e2 a2 ha2 f hf hfc
  refine ⟨d1.toLp _,d2.toLp _,subset_closure ?_⟩
  exact ⟨f,hf,hfc,huf,d1.coeFn_toLp,d2.coeFn_toLp⟩

/-- The form realization tested against every vector of the actual
closed covariant graph. No abstract operator or semigroup is assumed. -/
def weakOperatorGraph (h : ℝ) (a1 a2 : Plane → ℝ) : Set (H × H) :=
  {p | ∃ d1 d2, (p.1,d1,d2) ∈ closedJoint h a1 a2 ∧
    ∀ q ∈ closedJoint h a1 a2,
      ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪p.2,q.1⟫_ℂ}

theorem weak_operator_unique (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u w w' : H)
    (hw : (u,w) ∈ weakOperatorGraph h a1 a2)
    (hw' : (u,w') ∈ weakOperatorGraph h a1 a2) : w=w' := by
  obtain ⟨d1,d2,hd,hw⟩ := hw
  obtain ⟨e1',e2',he,hw'⟩ := hw'
  obtain ⟨rfl,rfl⟩ := closed_joint_unique h a1 a2 ha1 ha2 u d1 d2 e1' e2' hd he
  have hs : formDomain h a1 a2 ⊆ {v : H | ⟪w-w',v⟫_ℂ=0} := by
    rintro v ⟨v1,v2,hv⟩
    have h1 := hw (v,v1,v2) hv
    have h2 := hw' (v,v1,v2) hv
    change ⟪w-w',v⟫_ℂ=0
    rw [inner_sub_left,← h1,← h2,sub_self]
  have hc : IsClosed {v : H | ⟪w-w',v⟫_ℂ=0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hmem : w-w' ∈ closure (formDomain h a1 a2) :=
    actual_form_domain_dense h a1 a2 ha1 ha2 _
  have hzero := closure_minimal hs hc hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

theorem weak_operator_energy (h : ℝ) (a1 a2 : Plane → ℝ) (u w : H)
    (hw : (u,w) ∈ weakOperatorGraph h a1 a2) :
    ∃ d1 d2, (u,d1,d2) ∈ closedJoint h a1 a2 ∧
      (⟪w,u⟫_ℂ).re = ‖d1‖^2+‖d2‖^2 := by
  obtain ⟨d1,d2,hd,he⟩ := hw
  refine ⟨d1,d2,hd,?_⟩
  have hh := congrArg Complex.re (he (u,d1,d2) hd)
  have h1 : (⟪d1,d1⟫_ℂ).re = ‖d1‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) d1
  have h2 : (⟪d2,d2⟫_ℂ).re = ‖d2‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) d2
  rw [Complex.add_re,h1,h2] at hh
  exact hh.symm

/-- Identification with the actual second covariant derivative on
smooth compactly supported representatives. -/
theorem second_core_pairing (h : ℝ) (v : Plane) (hv : v=e1 ∨ v=e2)
    (a : Plane → ℝ) (ha : ContDiff ℝ 1 a) (f g : Field)
    (hf : Smooth f) (hg : Smooth g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (df dg wf ug : H)
    (hdf : (df : Plane → ℂ) =ᵐ[volume] mag h v a f)
    (hdg : (dg : Plane → ℂ) =ᵐ[volume] mag h v a g)
    (hwf : (wf : Plane → ℂ) =ᵐ[volume] mag h v a (mag h v a f))
    (hug : (ug : Plane → ℂ) =ᵐ[volume] g) :
    ⟪df,dg⟫_ℂ=⟪wf,ug⟫_ℂ := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hm : ContDiff ℝ 1 (mag h v a f) := by
    unfold mag momentum
    exact (contDiff_const.mul (partial_contDiff v f hf2)).sub
      ((Complex.ofRealCLM.contDiff.comp ha).mul (hf2.of_le (by norm_num)))
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ x, star (mag h v a f x)*mag h v a g x := by
      apply integral_congr_ae
      filter_upwards [hdf,hdg] with x h1 h2
      simp [h1,h2,RCLike.inner_apply,mul_comm]
    _ = ∫ x, star (mag h v a (mag h v a f) x)*g x :=
      (magnetic_formal_adjoint h v hv a ha.continuous (mag h v a f) g hm
        (hg.of_le (by norm_num)) (mag_support h v a f hfc) hgc).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hwf,hug] with x h1 h2
      simp [h1,h2,RCLike.inner_apply,mul_comm]

theorem actual_second_core_in_weak_graph (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2)
    (f : Field) (hf : Smooth f) (hfc : HasCompactSupport f)
    (u d1 d2 w1 w2 : H)
    (hu : (u : Plane → ℂ) =ᵐ[volume] f)
    (hd1 : (d1 : Plane → ℂ) =ᵐ[volume] mag h e1 a1 f)
    (hd2 : (d2 : Plane → ℂ) =ᵐ[volume] mag h e2 a2 f)
    (hw1 : (w1 : Plane → ℂ) =ᵐ[volume] mag h e1 a1 (mag h e1 a1 f))
    (hw2 : (w2 : Plane → ℂ) =ᵐ[volume] mag h e2 a2 (mag h e2 a2 f)) :
    (u,w1+w2) ∈ weakOperatorGraph h a1 a2 := by
  refine ⟨d1,d2,subset_closure ⟨f,hf,hfc,hu,hd1,hd2⟩,?_⟩
  let S : Set (H × H × H) :=
    {q | ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪w1+w2,q.1⟫_ℂ}
  have hc : IsClosed S := isClosed_eq
    ((continuous_const.inner (continuous_fst.comp continuous_snd)).add
      (continuous_const.inner (continuous_snd.comp continuous_snd)))
    (continuous_const.inner continuous_fst)
  have hs : jointGraph h a1 a2 ⊆ S := by
    intro q hq
    obtain ⟨g,hg,hgc,hq0,hq1,hq2⟩ := hq
    change ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪w1+w2,q.1⟫_ℂ
    rw [second_core_pairing h e1 (Or.inl rfl) a1 ha1 f g hf hg hfc hgc
      d1 q.2.1 w1 q.1 hd1 hq1 hw1 hq0,
      second_core_pairing h e2 (Or.inr rfl) a2 ha2 f g hf hg hfc hgc
      d2 q.2.2 w2 q.1 hd2 hq2 hw2 hq0,inner_add_left]
  intro q hq
  exact closure_minimal hs hc hq

#print axioms Manuscript14.MagneticWeakOperator.mag_sub
#print axioms Manuscript14.MagneticWeakOperator.joint_core_sub
#print axioms Manuscript14.MagneticWeakOperator.closed_joint_sub
#print axioms Manuscript14.MagneticWeakOperator.closed_joint_unique
#print axioms Manuscript14.MagneticWeakOperator.actual_form_domain_dense
#print axioms Manuscript14.MagneticWeakOperator.weak_operator_unique
#print axioms Manuscript14.MagneticWeakOperator.weak_operator_energy
#print axioms Manuscript14.MagneticWeakOperator.second_core_pairing
#print axioms Manuscript14.MagneticWeakOperator.actual_second_core_in_weak_graph
end Manuscript14.MagneticWeakOperator
