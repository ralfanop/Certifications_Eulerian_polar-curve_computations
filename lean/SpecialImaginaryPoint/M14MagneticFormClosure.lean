import Mathlib
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import SpecialImaginaryPoint.M14MagneticCovariantPDE

/-! M14 Theorem 7.5. The actual compactly supported smooth magnetic
core in L²(R²). Integration by parts follows by Fubini and the
one-dimensional fundamental theorem on the whole line. The closure
of the joint graph has no nonzero vertical vector, using density of
compactly supported smooth functions in Mathlib. This establishes
the closability step, not the Rellich or semigroup comparison. -/
noncomputable section
namespace Manuscript14.MagneticFormClosure
open Manuscript14.MagneticCovariantPDE
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

abbrev H := Lp ℂ 2 (volume : Measure Plane)
abbrev Smooth (f : Field) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

theorem directional_cont (v : Plane) (f : Field) (hf : ContDiff ℝ 1 f) :
    Continuous (directional v f) := by
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem directional_support (v : Plane) (f : Field) (hf : HasCompactSupport f) :
    HasCompactSupport (directional v f) := by
  exact (hf.fderiv ℝ).comp_left (g := fun T : Plane →L[ℝ] ℂ => T v) (by simp)

theorem integral_directional_e1 (f : Field) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    (∫ x, directional e1 f x)=0 := by
  have hI : Integrable f (volume : Measure Plane) := hf.continuous.integrable_of_hasCompactSupport hc
  have hD : Integrable (directional e1 f) (volume : Measure Plane) := (directional_cont e1 f hf).integrable_of_hasCompactSupport
    (directional_support e1 f hc)
  rw [Measure.volume_eq_prod] at hI hD ⊢
  rw [integral_prod_symm _ hD]
  have hz : (fun y : ℝ => ∫ x : ℝ, directional e1 f (x,y)) =ᵐ[volume] fun _ => (0:ℂ) := by
    filter_upwards [hI.prod_left_ae,hD.prod_left_ae] with y hy hd
    apply integral_eq_zero_of_hasDerivAt_of_integrable (f:=fun x => f (x,y)) _ hd hy
    intro x
    have ha : HasDerivAt (fun t : ℝ => (t,y)) e1 x := by
      simpa [e1] using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hf.differentiable one_ne_zero (x,y)).hasFDerivAt.comp_hasDerivAt x ha)
  rw [integral_congr_ae hz,integral_zero]

theorem integral_directional_e2 (f : Field) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    (∫ x, directional e2 f x)=0 := by
  have hI : Integrable f (volume : Measure Plane) := hf.continuous.integrable_of_hasCompactSupport hc
  have hD : Integrable (directional e2 f) (volume : Measure Plane) := (directional_cont e2 f hf).integrable_of_hasCompactSupport
    (directional_support e2 f hc)
  rw [Measure.volume_eq_prod] at hI hD ⊢
  rw [integral_prod _ hD]
  have hz : (fun x : ℝ => ∫ y : ℝ, directional e2 f (x,y)) =ᵐ[volume] fun _ => (0:ℂ) := by
    filter_upwards [hI.prod_right_ae,hD.prod_right_ae] with x hx hd
    apply integral_eq_zero_of_hasDerivAt_of_integrable (f:=fun y => f (x,y)) _ hd hx
    intro y
    have ha : HasDerivAt (fun t : ℝ => (x,t)) e2 y := by
      simpa [e2] using (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hf.differentiable one_ne_zero (x,y)).hasFDerivAt.comp_hasDerivAt y ha)
  rw [integral_congr_ae hz,integral_zero]

theorem directional_star (v : Plane) (f : Field) (x : Plane)
    (hf : DifferentiableAt ℝ f x) :
    directional v (fun y => star (f y)) x=star (directional v f x) := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f) x v=_
  rw [h.fderiv]
  rfl

def mag (h : ℝ) (v : Plane) (a : Plane → ℝ) (f : Field) : Field :=
  momentum h v (fun x => (a x:ℂ)) f

theorem mag_cont (h : ℝ) (v : Plane) (a : Plane → ℝ) (f : Field)
    (ha : Continuous a) (hf : ContDiff ℝ 1 f) :
    Continuous (mag h v a f) := by
  unfold mag momentum
  exact ((directional_cont v f hf).const_mul _).sub
    ((Complex.continuous_ofReal.comp ha).mul hf.continuous)

theorem mag_support (h : ℝ) (v : Plane) (a : Plane → ℝ) (f : Field)
    (hf : HasCompactSupport f) : HasCompactSupport (mag h v a f) := by
  unfold mag momentum
  exact ((directional_support v f hf).mul_left).sub hf.mul_left

theorem magnetic_pair_difference (h : ℝ) (v : Plane) (a : Plane → ℝ)
    (f g : Field) (x : Plane) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    star (mag h v a f x)*g x-star (f x)*mag h v a g x =
      (h:ℂ)*Complex.I*directional v (fun y => star (f y)*g y) x := by
  have hc : DifferentiableAt ℝ (fun y => star (f y)) x :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x hf)
  rw [partial_product v (fun y => star (f y)) g x hc hg,directional_star v f x hf]
  unfold mag momentum
  simp [star_sub,star_mul,star_neg,Complex.conj_I]
  ring

theorem magnetic_formal_adjoint (h : ℝ) (v : Plane) (hv : v=e1 ∨ v=e2)
    (a : Plane → ℝ) (ha : Continuous a) (f g : Field)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ x, star (mag h v a f x)*g x)=
      ∫ x, star (f x)*mag h v a g x := by
  have hcs : ContDiff ℝ 1 (fun x => star (f x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf
  have hP : ContDiff ℝ 1 (fun x => star (f x)*g x) := hcs.mul hg
  have hPc : HasCompactSupport (fun x => star (f x)*g x) :=
    (hfc.comp_left (g := star) (by simp)).mul_right
  have hzero : (∫ x, directional v (fun y => star (f y)*g y) x)=0 := by
    rcases hv with rfl | rfl
    · exact integral_directional_e1 _ hP hPc
    · exact integral_directional_e2 _ hP hPc
  have hi : Integrable (fun x => star (mag h v a f x)*g x) volume :=
    ((continuous_star.comp (mag_cont h v a f ha hf)).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hj : Integrable (fun x => star (f x)*mag h v a g x) volume :=
    ((continuous_star.comp hf.continuous).mul (mag_cont h v a g ha hg)).integrable_of_hasCompactSupport
      ((mag_support h v a g hgc).mul_left)
  have he : (fun x => star (mag h v a f x)*g x-star (f x)*mag h v a g x)=
      fun x => ((h:ℂ)*Complex.I)*directional v (fun y => star (f y)*g y) x := by
    funext x
    exact magnetic_pair_difference h v a f g x
      (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
  have hh := congrArg (fun k : Field => ∫ x,k x) he
  rw [integral_sub hi hj,integral_const_mul,hzero,mul_zero] at hh
  exact sub_eq_zero.mp hh

theorem smooth_memLp (f : Field) (hf : Smooth f) (hc : HasCompactSupport f) :
    MemLp f 2 (volume : Measure Plane) :=
  hf.continuous.memLp_of_hasCompactSupport hc

theorem mag_memLp (h : ℝ) (v : Plane) (a : Plane → ℝ) (ha : Continuous a)
    (f : Field) (hf : Smooth f) (hc : HasCompactSupport f) :
    MemLp (mag h v a f) 2 (volume : Measure Plane) :=
  (mag_cont h v a f ha (hf.of_le (by norm_num))).memLp_of_hasCompactSupport
    (mag_support h v a f hc)

def coreGraph (h : ℝ) (v : Plane) (a : Plane → ℝ) : Set (H × H) :=
  {p | ∃ f : Field, Smooth f ∧ HasCompactSupport f ∧
      (p.1 : Plane → ℂ) =ᵐ[volume] f ∧
      (p.2 : Plane → ℂ) =ᵐ[volume] mag h v a f}

def smoothSet : Set H :=
  {u | ∃ f : Field, (u : Plane → ℂ) =ᵐ[volume] f ∧ HasCompactSupport f ∧ Smooth f}

theorem smoothSet_dense : Dense smoothSet := by
  exact Lp.dense_hasCompactSupport_contDiff (by norm_num)

theorem coreGraph_pairing (h : ℝ) (v : Plane) (hv : v=e1 ∨ v=e2)
    (a : Plane → ℝ) (ha : Continuous a) (p q : H × H)
    (hp : p ∈ coreGraph h v a) (hq : q ∈ coreGraph h v a) :
    ⟪p.2,q.1⟫_ℂ=⟪p.1,q.2⟫_ℂ := by
  obtain ⟨f,hf,hfc,hp1,hp2⟩ := hp
  obtain ⟨g,hg,hgc,hq1,hq2⟩ := hq
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ x, star (mag h v a f x)*g x := by
      apply integral_congr_ae
      filter_upwards [hp2,hq1] with x h1 h2
      simp [h1,h2,RCLike.inner_apply,mul_comm]
    _ = ∫ x, star (f x)*mag h v a g x :=
      magnetic_formal_adjoint h v hv a ha f g (hf.of_le (by norm_num))
        (hg.of_le (by norm_num)) hfc hgc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hp1,hq2] with x h1 h2
      simp [h1,h2,RCLike.inner_apply,mul_comm]

theorem closure_coreGraph_pairing (h : ℝ) (v : Plane) (hv : v=e1 ∨ v=e2)
    (a : Plane → ℝ) (ha : Continuous a) (p q : H × H)
    (hp : p ∈ closure (coreGraph h v a)) (hq : q ∈ coreGraph h v a) :
    ⟪p.2,q.1⟫_ℂ=⟪p.1,q.2⟫_ℂ := by
  let S : Set (H × H) := {w | ⟪w.2,q.1⟫_ℂ=⟪w.1,q.2⟫_ℂ}
  have hs : IsClosed S := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)
  exact closure_minimal (fun w hw => coreGraph_pairing h v hv a ha w q hw hq) hs hp

theorem coreGraph_closable (h : ℝ) (v : Plane) (hv : v=e1 ∨ v=e2)
    (a : Plane → ℝ) (ha : Continuous a) (w : H)
    (hw : (0,w) ∈ closure (coreGraph h v a)) : w=0 := by
  have hp : ∀ u ∈ smoothSet, ⟪w,u⟫_ℂ=0 := by
    intro u hu
    obtain ⟨f,huf,hfc,hf⟩ := hu
    let z : H := (mag_memLp h v a ha f hf hfc).toLp _
    have hz : (u,z) ∈ coreGraph h v a :=
      ⟨f,hf,hfc,huf,(mag_memLp h v a ha f hf hfc).coeFn_toLp⟩
    have he := closure_coreGraph_pairing h v hv a ha (0,w) (u,z) hw hz
    simpa using he
  have hc : IsClosed {u : H | ⟪w,u⟫_ℂ=0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : closure smoothSet ⊆ {u : H | ⟪w,u⟫_ℂ=0} :=
    closure_minimal hp hc
  have hm : w ∈ closure smoothSet := smoothSet_dense w
  exact inner_self_eq_zero.mp (hsub hm)

/-- The simultaneous covariant derivative graph, whose Hilbert graph norm
is the form norm. The vertical uniqueness is proved for the actual
joint closure, not merely for the two abstract component operators. -/
def jointGraph (h : ℝ) (a1 a2 : Plane → ℝ) : Set (H × H × H) :=
  {p | ∃ f : Field, Smooth f ∧ HasCompactSupport f ∧
    (p.1 : Plane → ℂ) =ᵐ[volume] f ∧
    (p.2.1 : Plane → ℂ) =ᵐ[volume] mag h e1 a1 f ∧
    (p.2.2 : Plane → ℂ) =ᵐ[volume] mag h e2 a2 f}

theorem jointGraph_closable (h : ℝ) (a1 a2 : Plane → ℝ)
    (ha1 : Continuous a1) (ha2 : Continuous a2) (u v : H)
    (hw : (0,u,v) ∈ closure (jointGraph h a1 a2)) : u=0 ∧ v=0 := by
  let p1 : H × H × H → H × H := fun w => (w.1,w.2.1)
  let p2 : H × H × H → H × H := fun w => (w.1,w.2.2)
  have hc1 : Continuous p1 := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc2 : Continuous p2 := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hs1 : jointGraph h a1 a2 ⊆ p1 ⁻¹' closure (coreGraph h e1 a1) := by
    rintro p ⟨f,hf,hfc,h0,h1,h2⟩
    exact subset_closure ⟨f,hf,hfc,h0,h1⟩
  have hs2 : jointGraph h a1 a2 ⊆ p2 ⁻¹' closure (coreGraph h e2 a2) := by
    rintro p ⟨f,hf,hfc,h0,h1,h2⟩
    exact subset_closure ⟨f,hf,hfc,h0,h2⟩
  have h1 : (0,u) ∈ closure (coreGraph h e1 a1) :=
    closure_minimal hs1 (isClosed_closure.preimage hc1) hw
  have h2 : (0,v) ∈ closure (coreGraph h e2 a2) :=
    closure_minimal hs2 (isClosed_closure.preimage hc2) hw
  exact ⟨coreGraph_closable h e1 (Or.inl rfl) a1 ha1 u h1,
    coreGraph_closable h e2 (Or.inr rfl) a2 ha2 v h2⟩

#print axioms directional_cont
#print axioms directional_support
#print axioms integral_directional_e1
#print axioms integral_directional_e2
#print axioms directional_star
#print axioms mag_cont
#print axioms mag_support
#print axioms magnetic_pair_difference
#print axioms magnetic_formal_adjoint
#print axioms smooth_memLp
#print axioms mag_memLp
#print axioms smoothSet_dense
#print axioms coreGraph_pairing
#print axioms closure_coreGraph_pairing
#print axioms coreGraph_closable
#print axioms jointGraph_closable
end Manuscript14.MagneticFormClosure
