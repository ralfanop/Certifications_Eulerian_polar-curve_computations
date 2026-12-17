import SpecialImaginaryPoint.M14MagneticWeakOperator

/-! M14 Dec 14, Theorem 7.5: closedness, dense domain, symmetry and
shifted resolvent bounds of the actual weak graph from #1125.
No abstract self-adjointness premise. Surjectivity of the resolvent
and Friedrichs identification require a further form Riesz argument. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.MagneticClosedRealization
open Manuscript14.MagneticCovariantPDE Manuscript14.MagneticFormClosure
open Manuscript14.MagneticWeakOperator MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

theorem joint_core_zero (h : ℝ) (a1 a2 : Plane → ℝ) :
    (0 : H × H × H) ∈ jointGraph h a1 a2 := by
  have hz (v : Plane) (a : Plane → ℝ) : mag h v a (0 : Field)=0 := by
    funext x
    simp [mag,momentum,directional]
  refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_,?_⟩
  · exact Lp.coeFn_zero ℂ 2 volume
  · rw [hz]
    exact Lp.coeFn_zero ℂ 2 volume
  · rw [hz]
    exact Lp.coeFn_zero ℂ 2 volume

theorem closed_joint_zero (h : ℝ) (a1 a2 : Plane → ℝ) :
    (0 : H × H × H) ∈ closedJoint h a1 a2 :=
  subset_closure (joint_core_zero h a1 a2)

theorem weak_zero (h : ℝ) (a1 a2 : Plane → ℝ) :
    (0 : H × H) ∈ weakOperatorGraph h a1 a2 := by
  refine ⟨0,0,closed_joint_zero h a1 a2,?_⟩
  intro q hq
  simp

theorem weak_sub (h : ℝ) (a1 a2 : Plane → ℝ) (p q : H × H)
    (hp : p ∈ weakOperatorGraph h a1 a2) (hq : q ∈ weakOperatorGraph h a1 a2) :
    p-q ∈ weakOperatorGraph h a1 a2 := by
  obtain ⟨d1,d2,hd,hp⟩ := hp
  obtain ⟨e1',e2',he,hq⟩ := hq
  refine ⟨d1-e1',d2-e2',closed_joint_sub h a1 a2 _ _ hd he,?_⟩
  intro v hv
  have ha := hp v hv
  have hb := hq v hv
  change ⟪d1-e1',v.2.1⟫_ℂ+⟪d2-e2',v.2.2⟫_ℂ=⟪p.2-q.2,v.1⟫_ℂ
  rw [inner_sub_left,inner_sub_left,inner_sub_left]
  linear_combination ha-hb

theorem weak_add (h : ℝ) (a1 a2 : Plane → ℝ) (p q : H × H)
    (hp : p ∈ weakOperatorGraph h a1 a2) (hq : q ∈ weakOperatorGraph h a1 a2) :
    p+q ∈ weakOperatorGraph h a1 a2 := by
  have he := weak_sub h a1 a2 _ _ hp (weak_sub h a1 a2 _ _ (weak_zero h a1 a2) hq)
  simpa only [zero_sub,sub_neg_eq_add] using he

theorem weak_positive (h : ℝ) (a1 a2 : Plane → ℝ) (u w : H)
    (hp : (u,w) ∈ weakOperatorGraph h a1 a2) : 0≤(⟪w,u⟫_ℂ).re := by
  obtain ⟨d1,d2,_,he⟩ := weak_operator_energy h a1 a2 u w hp
  rw [he]
  positivity

theorem weak_symmetric (h : ℝ) (a1 a2 : Plane → ℝ) (u w v y : H)
    (hp : (u,w) ∈ weakOperatorGraph h a1 a2)
    (hq : (v,y) ∈ weakOperatorGraph h a1 a2) : ⟪w,v⟫_ℂ=⟪u,y⟫_ℂ := by
  obtain ⟨d1,d2,hd,hp⟩ := hp
  obtain ⟨e1',e2',he,hq⟩ := hq
  have ha := hp (v,e1',e2') he
  have hb := hq (u,d1,d2) hd
  have hc := congrArg (starRingEnd ℂ) hb
  simp only [map_add,inner_conj_symm] at hc
  exact ha.symm.trans hc

theorem second_mag_memLp (h : ℝ) (v : Plane) (a : Plane → ℝ)
    (ha : ContDiff ℝ 1 a) (f : Field) (hf : Smooth f) (hc : HasCompactSupport f) :
    MemLp (mag h v a (mag h v a f)) 2 (volume : Measure Plane) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hm : ContDiff ℝ 1 (mag h v a f) := by
    unfold mag momentum
    exact (contDiff_const.mul (partial_contDiff v f hf2)).sub
      ((Complex.ofRealCLM.contDiff.comp ha).mul (hf2.of_le (by norm_num)))
  exact (mag_cont h v a (mag h v a f) ha.continuous hm).memLp_of_hasCompactSupport
    (mag_support h v a (mag h v a f) (mag_support h v a f hc))

def operatorDomain (h : ℝ) (a1 a2 : Plane → ℝ) : Set H :=
  {u | ∃ w,(u,w) ∈ weakOperatorGraph h a1 a2}

theorem smooth_core_in_domain (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2) :
    smoothSet ⊆ operatorDomain h a1 a2 := by
  intro u hu
  obtain ⟨f,huf,hfc,hf⟩ := hu
  let hd1 := mag_memLp h e1 a1 ha1.continuous f hf hfc
  let hd2 := mag_memLp h e2 a2 ha2.continuous f hf hfc
  let hw1 := second_mag_memLp h e1 a1 ha1 f hf hfc
  let hw2 := second_mag_memLp h e2 a2 ha2 f hf hfc
  refine ⟨hw1.toLp _+hw2.toLp _,?_⟩
  exact actual_second_core_in_weak_graph h a1 a2 ha1 ha2 f hf hfc u
    (hd1.toLp _) (hd2.toLp _) (hw1.toLp _) (hw2.toLp _) huf
    hd1.coeFn_toLp hd2.coeFn_toLp hw1.coeFn_toLp hw2.coeFn_toLp

theorem operator_domain_dense (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : ContDiff ℝ 1 a1) (ha2 : ContDiff ℝ 1 a2) :
    Dense (operatorDomain h a1 a2) :=
  smoothSet_dense.mono (smooth_core_in_domain h a1 a2 ha1 ha2)

theorem derivative_difference_energy (h : ℝ) (a1 a2 : Plane → ℝ)
    (u w v y d1 d2 e1' e2' : H)
    (hd : (u,d1,d2) ∈ closedJoint h a1 a2)
    (he : (v,e1',e2') ∈ closedJoint h a1 a2)
    (hp : ∀ q ∈ closedJoint h a1 a2,
      ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪w,q.1⟫_ℂ)
    (hq : ∀ q ∈ closedJoint h a1 a2,
      ⟪e1',q.2.1⟫_ℂ+⟪e2',q.2.2⟫_ℂ=⟪y,q.1⟫_ℂ) :
    ‖d1-e1'‖^2+‖d2-e2'‖^2=(⟪w-y,u-v⟫_ℂ).re := by
  let q : H × H × H := (u-v,d1-e1',d2-e2')
  have hq' : q ∈ closedJoint h a1 a2 := closed_joint_sub h a1 a2 _ _ hd he
  have ha := hp q hq'
  have hb := hq q hq'
  have hc : ⟪d1-e1',d1-e1'⟫_ℂ+⟪d2-e2',d2-e2'⟫_ℂ=⟪w-y,u-v⟫_ℂ := by
    change ⟪d1,d1-e1'⟫_ℂ+⟪d2,d2-e2'⟫_ℂ=⟪w,u-v⟫_ℂ at ha
    change ⟪e1',d1-e1'⟫_ℂ+⟪e2',d2-e2'⟫_ℂ=⟪y,u-v⟫_ℂ at hb
    rw [inner_sub_left,inner_sub_left,inner_sub_left]
    linear_combination ha-hb
  have hr := congrArg Complex.re hc
  have h1 : (⟪d1-e1',d1-e1'⟫_ℂ).re=‖d1-e1'‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h2 : (⟪d2-e2',d2-e2'⟫_ℂ).re=‖d2-e2'‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [Complex.add_re,h1,h2] at hr
  exact hr

theorem derivative_difference_bound (h : ℝ) (a1 a2 : Plane → ℝ)
    (u w v y d1 d2 e1' e2' : H)
    (hd : (u,d1,d2) ∈ closedJoint h a1 a2)
    (he : (v,e1',e2') ∈ closedJoint h a1 a2)
    (hp : ∀ q ∈ closedJoint h a1 a2,
      ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪w,q.1⟫_ℂ)
    (hq : ∀ q ∈ closedJoint h a1 a2,
      ⟪e1',q.2.1⟫_ℂ+⟪e2',q.2.2⟫_ℂ=⟪y,q.1⟫_ℂ) :
    ‖d1-e1'‖^2+‖d2-e2'‖^2≤‖w-y‖*‖u-v‖ := by
  rw [derivative_difference_energy h a1 a2 u w v y d1 d2 e1' e2' hd he hp hq]
  exact re_inner_le_norm (𝕜:=ℂ) _ _

theorem derivative_difference_first (h : ℝ) (a1 a2 : Plane → ℝ)
    (u w v y d1 d2 e1' e2' : H)
    (hd : (u,d1,d2) ∈ closedJoint h a1 a2)
    (he : (v,e1',e2') ∈ closedJoint h a1 a2)
    (hp : ∀ q ∈ closedJoint h a1 a2,
      ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪w,q.1⟫_ℂ)
    (hq : ∀ q ∈ closedJoint h a1 a2,
      ⟪e1',q.2.1⟫_ℂ+⟪e2',q.2.2⟫_ℂ=⟪y,q.1⟫_ℂ) :
    ‖d1-e1'‖≤(‖w-y‖+‖u-v‖)/2 := by
  have hb := derivative_difference_bound h a1 a2 u w v y d1 d2 e1' e2' hd he hp hq
  have hs : ‖d1-e1'‖^2≤((‖w-y‖+‖u-v‖)/2)^2 := by
    nlinarith [sq_nonneg ‖d2-e2'‖,sq_nonneg (‖w-y‖-‖u-v‖)]
  nlinarith [norm_nonneg (d1-e1'),norm_nonneg (w-y),norm_nonneg (u-v)]

theorem derivative_difference_second (h : ℝ) (a1 a2 : Plane → ℝ)
    (u w v y d1 d2 e1' e2' : H)
    (hd : (u,d1,d2) ∈ closedJoint h a1 a2)
    (he : (v,e1',e2') ∈ closedJoint h a1 a2)
    (hp : ∀ q ∈ closedJoint h a1 a2,
      ⟪d1,q.2.1⟫_ℂ+⟪d2,q.2.2⟫_ℂ=⟪w,q.1⟫_ℂ)
    (hq : ∀ q ∈ closedJoint h a1 a2,
      ⟪e1',q.2.1⟫_ℂ+⟪e2',q.2.2⟫_ℂ=⟪y,q.1⟫_ℂ) :
    ‖d2-e2'‖≤(‖w-y‖+‖u-v‖)/2 := by
  have hb := derivative_difference_bound h a1 a2 u w v y d1 d2 e1' e2' hd he hp hq
  have hs : ‖d2-e2'‖^2≤((‖w-y‖+‖u-v‖)/2)^2 := by
    nlinarith [sq_nonneg ‖d1-e1'‖,sq_nonneg (‖w-y‖-‖u-v‖)]
  nlinarith [norm_nonneg (d2-e2'),norm_nonneg (w-y),norm_nonneg (u-v)]

theorem weak_graph_closed (h : ℝ) (a1 a2 : Plane → ℝ) :
    IsClosed (weakOperatorGraph h a1 a2) := by
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp ht
  choose d1 d2 hd he using hp
  have hu : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := continuous_fst.continuousAt.tendsto.comp ht
  have hw : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := continuous_snd.continuousAt.tendsto.comp ht
  have hc1 := Metric.cauchySeq_iff.mp (hu.cauchySeq)
  have hc2 := Metric.cauchySeq_iff.mp (hw.cauchySeq)
  have hD1 : CauchySeq d1 := by
    apply Metric.cauchySeq_iff.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := hc1 eps heps
    obtain ⟨M,hM⟩ := hc2 eps heps
    refine ⟨max N M,?_⟩
    intro m hm n hn
    have h1 := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have h2 := hM m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have hb := derivative_difference_first h a1 a2 (p m).1 (p m).2 (p n).1 (p n).2
      (d1 m) (d2 m) (d1 n) (d2 n) (hd m) (hd n) (he m) (he n)
    rw [dist_eq_norm] at h1 h2 ⊢
    linarith
  have hD2 : CauchySeq d2 := by
    apply Metric.cauchySeq_iff.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := hc1 eps heps
    obtain ⟨M,hM⟩ := hc2 eps heps
    refine ⟨max N M,?_⟩
    intro m hm n hn
    have h1 := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have h2 := hM m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have hb := derivative_difference_second h a1 a2 (p m).1 (p m).2 (p n).1 (p n).2
      (d1 m) (d2 m) (d1 n) (d2 n) (hd m) (hd n) (he m) (he n)
    rw [dist_eq_norm] at h1 h2 ⊢
    linarith
  obtain ⟨z1,hz1⟩ := cauchySeq_tendsto_of_complete hD1
  obtain ⟨z2,hz2⟩ := cauchySeq_tendsto_of_complete hD2
  have hmem : (q.1,z1,z2) ∈ closedJoint h a1 a2 :=
    isClosed_closure.mem_of_tendsto (hu.prodMk_nhds (hz1.prodMk_nhds hz2))
      (Eventually.of_forall hd)
  refine ⟨z1,z2,hmem,?_⟩
  intro v hv
  have hL : Tendsto (fun n=>⟪d1 n,v.2.1⟫_ℂ+⟪d2 n,v.2.2⟫_ℂ)
      atTop (𝓝 (⟪z1,v.2.1⟫_ℂ+⟪z2,v.2.2⟫_ℂ)) :=
    (hz1.inner tendsto_const_nhds).add (hz2.inner tendsto_const_nhds)
  have hR : Tendsto (fun n=>⟪(p n).2,v.1⟫_ℂ) atTop (𝓝 ⟪q.2,v.1⟫_ℂ) :=
    hw.inner tendsto_const_nhds
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall (fun n=>he n v hv))) hR

def shiftGraph (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) : Set (H × H) :=
  {p | (p.1,p.2-(c:ℂ) • p.1) ∈ weakOperatorGraph h a1 a2}

theorem shift_graph_closed (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) :
    IsClosed (shiftGraph h a1 a2 c) := by
  have hc : Continuous (fun p : H × H => (p.1,p.2-(c:ℂ) • p.1)) :=
    continuous_fst.prodMk (continuous_snd.sub ((continuous_const : Continuous (fun _ : H × H => (c:ℂ))).smul continuous_fst))
  exact (weak_graph_closed h a1 a2).preimage hc

theorem shift_lower_bound (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) (hc : 0<c)
    (u w : H) (hp : (u,w) ∈ shiftGraph h a1 a2 c) :
    c*‖u‖≤‖w‖ := by
  have hh := weak_positive h a1 a2 u (w-(c:ℂ) • u) hp
  rw [inner_sub_left,inner_smul_left] at hh
  have he : (⟪u,u⟫_ℂ).re=‖u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  simp only [Complex.sub_re,Complex.mul_re,Complex.conj_ofReal,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,he] at hh
  have hb : (⟪w,u⟫_ℂ).re≤‖w‖*‖u‖ := re_inner_le_norm (𝕜:=ℂ) _ _
  by_cases hu : u=0
  · simp [hu]
  · apply le_of_not_gt
    intro hgt
    have hn := mul_pos (sub_pos.mpr hgt) (norm_pos_iff.mpr hu)
    nlinarith

theorem shift_graph_sub (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) (p q : H × H)
    (hp : p ∈ shiftGraph h a1 a2 c) (hq : q ∈ shiftGraph h a1 a2 c) :
    p-q ∈ shiftGraph h a1 a2 c := by
  have hsub := weak_sub h a1 a2 _ _ hp hq
  change (p.1-q.1,(p.2-q.2)-(c:ℂ) • (p.1-q.1)) ∈ weakOperatorGraph h a1 a2
  have he : (p.2-q.2)-(c:ℂ) • (p.1-q.1) =
      (p.2-(c:ℂ) • p.1)-(q.2-(c:ℂ) • q.1) := by
    rw [smul_sub]
    abel
  rw [he]
  exact hsub

theorem shift_inverse_lipschitz (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) (hc : 0<c)
    (u w v y : H) (hp : (u,w) ∈ shiftGraph h a1 a2 c)
    (hq : (v,y) ∈ shiftGraph h a1 a2 c) : c*‖u-v‖≤‖w-y‖ :=
  shift_lower_bound h a1 a2 c hc _ _ (shift_graph_sub h a1 a2 c _ _ hp hq)

theorem shift_inverse_unique (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) (hc : 0<c)
    (u v w : H) (hp : (u,w) ∈ shiftGraph h a1 a2 c)
    (hq : (v,w) ∈ shiftGraph h a1 a2 c) : u=v := by
  have hb := shift_inverse_lipschitz h a1 a2 c hc u w v w hp hq
  rw [sub_self,norm_zero] at hb
  have he : ‖u-v‖=0 := by
    nlinarith [norm_nonneg (u-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

def shiftRange (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) : Set H :=
  {w | ∃ u,(u,w) ∈ shiftGraph h a1 a2 c}

theorem shift_range_closed (h : ℝ) (a1 a2 : Plane → ℝ) (c : ℝ) (hc : 0<c) :
    IsClosed (shiftRange h a1 a2 c) := by
  apply isSeqClosed_iff_isClosed.mp
  intro w y hw ht
  choose u hu using hw
  have hC := Metric.cauchySeq_iff.mp ht.cauchySeq
  have hU : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro eps heps
    obtain ⟨N,hN⟩ := hC (c*eps) (mul_pos hc heps)
    refine ⟨N,?_⟩
    intro m hm n hn
    have hh := hN m hm n hn
    have hb := shift_inverse_lipschitz h a1 a2 c hc (u m) (w m) (u n) (w n) (hu m) (hu n)
    rw [dist_eq_norm] at hh ⊢
    exact lt_of_not_ge (fun hle => (not_lt_of_ge (mul_le_mul_of_nonneg_left hle hc.le)) (hb.trans_lt hh))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hU
  exact ⟨v,(shift_graph_closed h a1 a2 c).mem_of_tendsto (hv.prodMk_nhds ht)
    (Eventually.of_forall hu)⟩

end Manuscript14.MagneticClosedRealization

#print axioms Manuscript14.MagneticClosedRealization.joint_core_zero
#print axioms Manuscript14.MagneticClosedRealization.closed_joint_zero
#print axioms Manuscript14.MagneticClosedRealization.weak_zero
#print axioms Manuscript14.MagneticClosedRealization.weak_sub
#print axioms Manuscript14.MagneticClosedRealization.weak_add
#print axioms Manuscript14.MagneticClosedRealization.weak_positive
#print axioms Manuscript14.MagneticClosedRealization.weak_symmetric
#print axioms Manuscript14.MagneticClosedRealization.second_mag_memLp
#print axioms Manuscript14.MagneticClosedRealization.smooth_core_in_domain
#print axioms Manuscript14.MagneticClosedRealization.operator_domain_dense
#print axioms Manuscript14.MagneticClosedRealization.derivative_difference_energy
#print axioms Manuscript14.MagneticClosedRealization.derivative_difference_bound
#print axioms Manuscript14.MagneticClosedRealization.derivative_difference_first
#print axioms Manuscript14.MagneticClosedRealization.derivative_difference_second
#print axioms Manuscript14.MagneticClosedRealization.weak_graph_closed
#print axioms Manuscript14.MagneticClosedRealization.shift_graph_closed
#print axioms Manuscript14.MagneticClosedRealization.shift_lower_bound
#print axioms Manuscript14.MagneticClosedRealization.shift_graph_sub
#print axioms Manuscript14.MagneticClosedRealization.shift_inverse_lipschitz
#print axioms Manuscript14.MagneticClosedRealization.shift_inverse_unique
#print axioms Manuscript14.MagneticClosedRealization.shift_range_closed
