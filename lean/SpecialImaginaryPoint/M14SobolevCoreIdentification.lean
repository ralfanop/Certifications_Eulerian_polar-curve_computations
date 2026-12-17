import SpecialImaginaryPoint.M14WeakSobolev

/-! Definition 6.1, actual smooth core and endpoint trace
characterization inside the closed weak derivative graphs.
The general W²,² representation and spectral completeness are not
assumed. Reuse the integrated boundary identity. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.SobolevCoreIdentification
open Manuscript14.WeakSobolev MeasureTheory Set
open scoped ENNReal InnerProductSpace

theorem interval_mass (L : ℝ) : intervalMeasure L univ=ENNReal.ofReal L := by
  rw [intervalMeasure,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
  simp

instance interval_finite (L : ℝ) : IsFiniteMeasure (intervalMeasure L) :=
  ⟨by rw [interval_mass]; exact ENNReal.ofReal_lt_top⟩

theorem interval_ae (L : ℝ) : ∀ᵐ x ∂intervalMeasure L, x ∈ Ioc 0 L :=
  ae_restrict_mem measurableSet_Ioc

theorem continuous_memLp (L : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (intervalMeasure L) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hf.norm.continuousOn).isBounded.bddAbove
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [interval_ae L] with x hx
  exact hM ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩

def repr (L : ℝ) (f : ℝ → ℂ) (hf : Continuous f) : H L :=
  (continuous_memLp L f hf).toLp f

theorem repr_ae (L : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    (repr L f hf : ℝ → ℂ)=ᵐ[intervalMeasure L] f :=
  (continuous_memLp L f hf).coeFn_toLp

theorem repr_add (L : ℝ) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    repr L (f+g) (hf.add hg)=repr L f hf+repr L g hg := by
  apply Lp.ext
  filter_upwards [repr_ae L (f+g) (hf.add hg),
    Lp.coeFn_add (repr L f hf) (repr L g hg),repr_ae L f hf,repr_ae L g hg] with x h1 h2 h3 h4
  rw [h1,h2]
  simp only [Pi.add_apply,h3,h4]

theorem repr_smul (L : ℝ) (c : ℂ) (f : ℝ → ℂ) (hf : Continuous f) :
    repr L (c • f) (continuous_const.smul hf)=c • repr L f hf := by
  apply Lp.ext
  filter_upwards [repr_ae L (c • f) (continuous_const.smul hf),
    Lp.coeFn_smul c (repr L f hf),repr_ae L f hf] with x h1 h2 h3
  rw [h1,h2]
  simp only [Pi.smul_apply,h3]

private theorem continuous_deriv (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  have h := (show ContDiff ℝ (0+1) f from hf).deriv'
  simpa using h.continuous

def smoothTest (L : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) : Test L where
  f := f
  smooth := hf
  fLp := continuous_memLp L _ (Complex.continuous_ofReal.comp hf.continuous)
  dLp := continuous_memLp L _ (Complex.continuous_ofReal.comp (by
    have h := (show ContDiff ℝ (0+1) f from hf).deriv'
    simpa using h.continuous))

def leftTest (L : ℝ) : Test L := smoothTest L (fun x=>L-x) (by fun_prop)
def rightTest (L : ℝ) : Test L := smoothTest L id contDiff_id

theorem leftTest_endpoints (L : ℝ) :
    (leftTest L).f 0=L ∧ (leftTest L).f L=0 := by
  simp [leftTest,smoothTest]

theorem rightTest_endpoints (L : ℝ) :
    (rightTest L).f 0=0 ∧ (rightTest L).f L=L := by
  simp [rightTest,smoothTest]

theorem smooth_pairing (L : ℝ) (hL : 0≤L) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (t : Test L) :
    ⟪derivative t,repr L f hf.continuous⟫_ℂ+
      ⟪value t,repr L (deriv f) (continuous_deriv f hf)⟫_ℂ =
      (t.f L:ℂ)*f L-(t.f 0:ℂ)*f 0 := by
  rw [derivative_pairing,value_pairing]
  have h1 : (∫ x,((deriv t.f x:ℝ):ℂ)*repr L f hf.continuous x ∂intervalMeasure L)=
      ∫ x,((deriv t.f x:ℝ):ℂ)*f x ∂intervalMeasure L := by
    apply integral_congr_ae
    filter_upwards [repr_ae L f hf.continuous] with x hx
    rw [hx]
  have h2 : (∫ x,(t.f x:ℂ)*repr L (deriv f) (continuous_deriv f hf) x ∂intervalMeasure L)=
      ∫ x,(t.f x:ℂ)*deriv f x ∂intervalMeasure L := by
    apply integral_congr_ae
    filter_upwards [repr_ae L (deriv f) (continuous_deriv f hf)] with x hx
    rw [hx]
  rw [h1,h2,intervalMeasure,← intervalIntegral.integral_of_le hL,← intervalIntegral.integral_of_le hL]
  exact classical_boundary_formula L f hf t

theorem smooth_graph_iff (L : ℝ) (hL : 0≤L) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (e : EndpointTest) :
    (repr L f hf.continuous,repr L (deriv f) (continuous_deriv f hf)) ∈ weakGraph L e ↔
      ∀ t : Test L,allowed e t → (t.f L:ℂ)*f L-(t.f 0:ℂ)*f 0=0 := by
  rw [mem_weakGraph]
  simp only [smooth_pairing L hL f hf]

theorem smooth_all_iff (L : ℝ) (hL : 0<L) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    (repr L f hf.continuous,repr L (deriv f) (continuous_deriv f hf)) ∈ weakGraph L .all ↔
      f 0=0 ∧ f L=0 := by
  rw [smooth_graph_iff L hL.le f hf]
  constructor
  · intro h
    have h1 := h (leftTest L) (by trivial)
    have h2 := h (rightTest L) (by trivial)
    rw [(leftTest_endpoints L).1,(leftTest_endpoints L).2] at h1
    rw [(rightTest_endpoints L).1,(rightTest_endpoints L).2] at h2
    have hn : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hL.ne'
    constructor
    · apply (mul_eq_zero.mp _).resolve_left hn
      simpa using h1
    · apply (mul_eq_zero.mp _).resolve_left hn
      simpa using h2
  · rintro ⟨h0,h1⟩ t ht
    simp [h0,h1]

theorem smooth_rightZero_iff (L : ℝ) (hL : 0<L) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    (repr L f hf.continuous,repr L (deriv f) (continuous_deriv f hf)) ∈ weakGraph L .rightZero ↔
      f 0=0 := by
  rw [smooth_graph_iff L hL.le f hf]
  constructor
  · intro h
    have he := h (leftTest L) (leftTest_endpoints L).2
    rw [(leftTest_endpoints L).1,(leftTest_endpoints L).2] at he
    exact (mul_eq_zero.mp (by simpa using he)).resolve_left (Complex.ofReal_ne_zero.mpr hL.ne')
  · intro h t ht
    change t.f L=0 at ht
    simp [h,ht]

theorem smooth_leftZero_iff (L : ℝ) (hL : 0<L) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    (repr L f hf.continuous,repr L (deriv f) (continuous_deriv f hf)) ∈ weakGraph L .leftZero ↔
      f L=0 := by
  rw [smooth_graph_iff L hL.le f hf]
  constructor
  · intro h
    have he := h (rightTest L) (rightTest_endpoints L).1
    rw [(rightTest_endpoints L).1,(rightTest_endpoints L).2] at he
    exact (mul_eq_zero.mp (by simpa using he)).resolve_left (Complex.ofReal_ne_zero.mpr hL.ne')
  · intro h t ht
    change t.f 0=0 at ht
    simp [h,ht]

theorem smooth_bothZero (L : ℝ) (hL : 0≤L) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    (repr L f hf.continuous,repr L (deriv f) (continuous_deriv f hf)) ∈ weakGraph L .bothZero := by
  rw [smooth_graph_iff L hL f hf]
  intro t ht
  change t.f 0=0 ∧ t.f L=0 at ht
  simp [ht.1,ht.2]

private theorem second_smooth (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ (1+1) f := by norm_num; exact hf
  exact h.deriv'

def smoothJet (L : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) : H L × H L × H L :=
  (repr L f hf.continuous,
    repr L (deriv f) (second_smooth f hf).continuous,
    repr L (deriv (deriv f)) (continuous_deriv _ (second_smooth f hf)))

theorem smooth_dirichlet_iff (L : ℝ) (hL : 0<L) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    smoothJet L f hf ∈ dirichletGraph L ↔ f 0=0 ∧ f L=0 := by
  change ((repr L f hf.continuous,repr L (deriv f) (second_smooth f hf).continuous) ∈ weakGraph L .all ∧
    (repr L (deriv f) (second_smooth f hf).continuous,repr L (deriv (deriv f)) (continuous_deriv _ (second_smooth f hf))) ∈ weakGraph L .bothZero) ↔ _
  rw [smooth_all_iff L hL f (hf.of_le (by norm_num))]
  exact and_iff_left (smooth_bothZero L hL.le (deriv f) (second_smooth f hf))

theorem smooth_mixed_iff (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    smoothJet 1 f hf ∈ mixedGraph ↔ f 0=0 ∧ deriv f 1=0 := by
  change ((repr 1 f hf.continuous,repr 1 (deriv f) (second_smooth f hf).continuous) ∈ weakGraph 1 .rightZero ∧
    (repr 1 (deriv f) (second_smooth f hf).continuous,repr 1 (deriv (deriv f)) (continuous_deriv _ (second_smooth f hf))) ∈ weakGraph 1 .leftZero) ↔ _
  rw [smooth_rightZero_iff 1 (by norm_num) f (hf.of_le (by norm_num)),
    smooth_leftZero_iff 1 (by norm_num) (deriv f) (second_smooth f hf)]

theorem weak_graph_add (L : ℝ) (e : EndpointTest) (p q : H L × H L)
    (hp : p ∈ weakGraph L e) (hq : q ∈ weakGraph L e) :
    p+q ∈ weakGraph L e := by
  rcases p with ⟨u,v⟩
  rcases q with ⟨w,y⟩
  rw [mem_weakGraph] at hp hq
  change (u+w,v+y) ∈ weakGraph L e
  rw [mem_weakGraph]
  intro t ht
  rw [inner_add_right,inner_add_right]
  linear_combination hp t ht + hq t ht

theorem weak_graph_smul (L : ℝ) (e : EndpointTest) (c : ℂ) (p : H L × H L)
    (hp : p ∈ weakGraph L e) : c • p ∈ weakGraph L e := by
  rcases p with ⟨u,v⟩
  rw [mem_weakGraph] at hp
  change (c • u,c • v) ∈ weakGraph L e
  rw [mem_weakGraph]
  intro t ht
  rw [inner_smul_right,inner_smul_right,← mul_add,hp t ht,mul_zero]

def weakSubmodule (L : ℝ) (e : EndpointTest) : Submodule ℂ (H L × H L) where
  carrier := weakGraph L e
  zero_mem' := by
    change (0,0) ∈ weakGraph L e
    rw [mem_weakGraph]
    simp
  add_mem' := weak_graph_add L e _ _
  smul_mem' := fun c p hp=>weak_graph_smul L e c p hp

def secondSubmodule (L : ℝ) (e₁ e₂ : EndpointTest) : Submodule ℂ (H L × H L × H L) :=
  (weakSubmodule L e₁).comap ((LinearMap.fst ℂ (H L) (H L × H L)).prod
    ((LinearMap.fst ℂ (H L) (H L)).comp (LinearMap.snd ℂ (H L) (H L × H L)))) ⊓
  (weakSubmodule L e₂).comap (LinearMap.snd ℂ (H L) (H L × H L))

theorem second_submodule_exact (L : ℝ) (e₁ e₂ : EndpointTest) :
    (secondSubmodule L e₁ e₂ : Set (H L × H L × H L))=secondGraph L e₁ e₂ := rfl

theorem second_submodule_closed (L : ℝ) (e₁ e₂ : EndpointTest) :
    IsClosed (secondSubmodule L e₁ e₂ : Set (H L × H L × H L)) := by
  rw [second_submodule_exact]
  exact secondGraph_closed L e₁ e₂

end Manuscript14.SobolevCoreIdentification

#print axioms Manuscript14.SobolevCoreIdentification.interval_mass
#print axioms Manuscript14.SobolevCoreIdentification.interval_finite
#print axioms Manuscript14.SobolevCoreIdentification.interval_ae
#print axioms Manuscript14.SobolevCoreIdentification.continuous_memLp
#print axioms Manuscript14.SobolevCoreIdentification.repr
#print axioms Manuscript14.SobolevCoreIdentification.repr_ae
#print axioms Manuscript14.SobolevCoreIdentification.repr_add
#print axioms Manuscript14.SobolevCoreIdentification.repr_smul
#print axioms Manuscript14.SobolevCoreIdentification.smoothTest
#print axioms Manuscript14.SobolevCoreIdentification.leftTest
#print axioms Manuscript14.SobolevCoreIdentification.rightTest
#print axioms Manuscript14.SobolevCoreIdentification.leftTest_endpoints
#print axioms Manuscript14.SobolevCoreIdentification.rightTest_endpoints
#print axioms Manuscript14.SobolevCoreIdentification.smooth_pairing
#print axioms Manuscript14.SobolevCoreIdentification.smooth_graph_iff
#print axioms Manuscript14.SobolevCoreIdentification.smooth_all_iff
#print axioms Manuscript14.SobolevCoreIdentification.smooth_rightZero_iff
#print axioms Manuscript14.SobolevCoreIdentification.smooth_leftZero_iff
#print axioms Manuscript14.SobolevCoreIdentification.smooth_bothZero
#print axioms Manuscript14.SobolevCoreIdentification.smoothJet
#print axioms Manuscript14.SobolevCoreIdentification.smooth_dirichlet_iff
#print axioms Manuscript14.SobolevCoreIdentification.smooth_mixed_iff
#print axioms Manuscript14.SobolevCoreIdentification.weak_graph_add
#print axioms Manuscript14.SobolevCoreIdentification.weak_graph_smul
#print axioms Manuscript14.SobolevCoreIdentification.weakSubmodule
#print axioms Manuscript14.SobolevCoreIdentification.secondSubmodule
#print axioms Manuscript14.SobolevCoreIdentification.second_submodule_exact
#print axioms Manuscript14.SobolevCoreIdentification.second_submodule_closed
