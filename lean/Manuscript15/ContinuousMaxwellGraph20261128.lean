import Manuscript15.MaxwellRadiativeKernel20261127
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! M15 Proposition 10.13: infinite-dimensional weak-curl and PEC
graph spaces over an actual restricted Lebesgue measure. The
variational realization is a bounded graph-space Riesz operator.
Physical trace identification, the closed-form unbounded
curl-curl realization and exact radiation conditions are still
separate analytic obligations. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Manuscript15.ContinuousMaxwellGraph20261128
open Manuscript15.MaxwellRadiativeKernel20261127

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Vec := EuclideanSpace ℂ (Fin 3)

def curl (f : Point → Vec) (x : Point) : Vec :=
  WithLp.toLp 2 ![
    (fderiv ℝ f x (PiLp.single 2 (1:Fin 3) (1:ℝ))) 2 -
      (fderiv ℝ f x (PiLp.single 2 (2:Fin 3) (1:ℝ))) 1,
    (fderiv ℝ f x (PiLp.single 2 (2:Fin 3) (1:ℝ))) 0 -
      (fderiv ℝ f x (PiLp.single 2 (0:Fin 3) (1:ℝ))) 2,
    (fderiv ℝ f x (PiLp.single 2 (0:Fin 3) (1:ℝ))) 1 -
      (fderiv ℝ f x (PiLp.single 2 (1:Fin 3) (1:ℝ))) 0]

abbrev FieldL2 (Ω : Set Point) :=
  Lp Vec 2 ((volume : Measure Point).restrict Ω)

abbrev GraphAmbient (Ω : Set Point) :=
  PiLp 2 (fun _ : Fin 2 => FieldL2 Ω)

def graphField (Ω : Set Point) : GraphAmbient Ω →L[ℂ] FieldL2 Ω :=
  PiLp.proj 2 (fun _ : Fin 2 => FieldL2 Ω) 0

def graphCurl (Ω : Set Point) : GraphAmbient Ω →L[ℂ] FieldL2 Ω :=
  PiLp.proj 2 (fun _ : Fin 2 => FieldL2 Ω) 1

structure CurlTest (Ω : Set Point) where
  f : Point → Vec
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support_inside : tsupport f ⊆ Ω
  field_mem : MemLp f 2 ((volume : Measure Point).restrict Ω)
  curl_mem : MemLp (curl f) 2 ((volume : Measure Point).restrict Ω)

def testField {Ω : Set Point} (φ : CurlTest Ω) : FieldL2 Ω :=
  φ.field_mem.toLp φ.f

def testCurl {Ω : Set Point} (φ : CurlTest Ω) : FieldL2 Ω :=
  φ.curl_mem.toLp (curl φ.f)

def testPair {Ω : Set Point} (φ : CurlTest Ω) : GraphAmbient Ω :=
  WithLp.toLp 2 ![testField φ,testCurl φ]

def weakResidual (Ω : Set Point) (φ : CurlTest Ω) :
    GraphAmbient Ω →L[ℂ] ℂ :=
  (innerSL ℂ (testCurl φ)).comp (graphField Ω) -
  (innerSL ℂ (testField φ)).comp (graphCurl Ω)

def weakCurlGraph (Ω : Set Point) : Submodule ℂ (GraphAmbient Ω) :=
  ⨅ φ : CurlTest Ω, (weakResidual Ω φ).ker

theorem mem_weakCurlGraph_iff (Ω : Set Point) (u : GraphAmbient Ω) :
    u ∈ weakCurlGraph Ω ↔ ∀ φ : CurlTest Ω,
      inner ℂ (testCurl φ) (graphField Ω u) =
        inner ℂ (testField φ) (graphCurl Ω u) := by
  simp [weakCurlGraph,weakResidual,sub_eq_zero]

theorem weakCurlGraph_closed (Ω : Set Point) :
    IsClosed (weakCurlGraph Ω : Set (GraphAmbient Ω)) := by
  have he : (weakCurlGraph Ω : Set (GraphAmbient Ω)) =
      ⋂ φ : CurlTest Ω, {u | weakResidual Ω φ u = 0} := by
    ext u
    simp [weakCurlGraph]
  rw [he]
  exact isClosed_iInter fun φ => isClosed_eq (weakResidual Ω φ).continuous continuous_const

instance weakCurlGraph_complete (Ω : Set Point) :
    CompleteSpace (weakCurlGraph Ω) :=
  (weakCurlGraph_closed Ω).completeSpace_coe

def pecSmoothSpan (Ω : Set Point) : Submodule ℂ (GraphAmbient Ω) :=
  Submodule.span ℂ (Set.range (testPair (Ω := Ω)))

/-- Graph-norm closure of smooth compactly supported vector fields.
This is the minimal PEC graph construction. Equality with the
tangential-trace characterization on the manuscript domain remains
to be established. -/
def pecGraph (Ω : Set Point) : Submodule ℂ (GraphAmbient Ω) :=
  (pecSmoothSpan Ω).topologicalClosure

theorem pecGraph_closed (Ω : Set Point) :
    IsClosed (pecGraph Ω : Set (GraphAmbient Ω)) := by
  exact (pecSmoothSpan Ω).isClosed_topologicalClosure

instance pecGraph_complete (Ω : Set Point) : CompleteSpace (pecGraph Ω) :=
  (pecGraph_closed Ω).completeSpace_coe

theorem testPair_mem_pec (Ω : Set Point) (φ : CurlTest Ω) :
    testPair φ ∈ pecGraph Ω := by
  apply (pecSmoothSpan Ω).le_topologicalClosure
  exact Submodule.subset_span ⟨φ,rfl⟩


theorem curl_continuous (f : Point → Vec) (hf : ContDiff ℝ ∞ f) :
    Continuous (curl f) := by
  have hD := hf.continuous_fderiv (by simp)
  unfold curl
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem curl_support_subset (f : Point → Vec) :
    tsupport (curl f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have hD : fderiv ℝ f x=0 := by
    by_contra hn
    exact h ((support_fderiv_subset ℝ) hn)
  exact hx (by simp [curl,hD])

def mkCurlTest (Ω : Set Point) (f : Point → Vec)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ω) : CurlTest Ω := by
  have hcurl : HasCompactSupport (curl f) :=
    HasCompactSupport.of_support_subset_isCompact hc
      (subset_tsupport.trans (curl_support_subset f))
  exact ⟨f,hf,hc,hs,hf.continuous.memLp_of_hasCompactSupport hc,
    (curl_continuous f hf).memLp_of_hasCompactSupport hcurl⟩

theorem testPair_projections (Ω : Set Point) (φ : CurlTest Ω) :
    graphField Ω (testPair φ)=testField φ ∧
    graphCurl Ω (testPair φ)=testCurl φ := by
  simp [graphField,graphCurl,testPair]

/-- This reduces the integration-by-parts obligation for the PEC
closure to the actual smooth compactly supported test pairs. -/
theorem pec_le_weak_of_green (Ω : Set Point)
    (hGreen : ∀ φ ψ : CurlTest Ω,
      inner ℂ (testCurl ψ) (testField φ)=
      inner ℂ (testField ψ) (testCurl φ)) :
    pecGraph Ω ≤ weakCurlGraph Ω := by
  apply Submodule.topologicalClosure_minimal _ _ (weakCurlGraph_closed Ω)
  apply Submodule.span_le.mpr
  rintro u ⟨φ,rfl⟩
  apply (mem_weakCurlGraph_iff Ω _).2
  intro ψ
  rw [(testPair_projections Ω φ).1,(testPair_projections Ω φ).2]
  exact hGreen φ ψ

theorem weak_graph_curl_unique (Ω : Set Point)
    (hTotal : ∀ v : FieldL2 Ω, (∀ φ : CurlTest Ω,
      inner ℂ (testField φ) v=0) → v=0)
    (u v : weakCurlGraph Ω)
    (h : graphField Ω u=graphField Ω v) :
    graphCurl Ω u=graphCurl Ω v := by
  apply sub_eq_zero.mp
  apply hTotal
  intro φ
  rw [inner_sub_right]
  have hu := (mem_weakCurlGraph_iff Ω u).1 u.property φ
  have hv := (mem_weakCurlGraph_iff Ω v).1 v.property φ
  rw [← hu,← hv,h,sub_self]

/-- Weak solenoidality as the common kernel of scalar-gradient
test functionals after a bounded material weight. -/
def weakGradient (f : Point → ℂ) (x : Point) : Vec :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    fderiv ℝ f x (PiLp.single 2 i (1:ℝ)))

structure ScalarTest (Ω : Set Point) where
  f : Point → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support_inside : tsupport f ⊆ Ω
  grad_mem : MemLp (weakGradient f) 2 ((volume : Measure Point).restrict Ω)

def gradientL2 {Ω : Set Point} (φ : ScalarTest Ω) : FieldL2 Ω :=
  φ.grad_mem.toLp (weakGradient φ.f)

def divResidual (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω)
    (φ : ScalarTest Ω) : GraphAmbient Ω →L[ℂ] ℂ :=
  (innerSL ℂ (gradientL2 φ)).comp (W.comp (graphField Ω))

def solenoidalGraph (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω) :
    Submodule ℂ (GraphAmbient Ω) :=
  pecGraph Ω ⊓ ⨅ φ : ScalarTest Ω, (divResidual Ω W φ).ker

theorem solenoidalGraph_closed (Ω : Set Point)
    (W : FieldL2 Ω →L[ℂ] FieldL2 Ω) :
    IsClosed (solenoidalGraph Ω W : Set (GraphAmbient Ω)) := by
  have he : (solenoidalGraph Ω W : Set (GraphAmbient Ω)) =
      (pecGraph Ω : Set (GraphAmbient Ω)) ∩
      ⋂ φ : ScalarTest Ω, {u | divResidual Ω W φ u=0} := by
    ext u
    simp [solenoidalGraph]
  rw [he]
  exact (pecGraph_closed Ω).inter
    (isClosed_iInter fun φ => isClosed_eq (divResidual Ω W φ).continuous continuous_const)

instance solenoidalGraph_complete (Ω : Set Point)
    (W : FieldL2 Ω →L[ℂ] FieldL2 Ω) :
    CompleteSpace (solenoidalGraph Ω W) :=
  (solenoidalGraph_closed Ω W).completeSpace_coe

def fieldOnSolenoidal (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω) :
    solenoidalGraph Ω W →L[ℂ] FieldL2 Ω :=
  (graphField Ω).comp (solenoidalGraph Ω W).subtypeL

def curlOnSolenoidal (Ω : Set Point) (W : FieldL2 Ω →L[ℂ] FieldL2 Ω) :
    solenoidalGraph Ω W →L[ℂ] FieldL2 Ω :=
  (graphCurl Ω).comp (solenoidalGraph Ω W).subtypeL


/-- Distributional totality of the smooth vector test fields on an
open domain: no assumed density of a finite modal system. -/
theorem testFields_total (Ω : Set Point) (hΩ : IsOpen Ω) (u : FieldL2 Ω)
    (h : ∀ φ : CurlTest Ω, inner ℂ (testField φ) u=0) : u=0 := by
  let μ : Measure Point := (volume : Measure Point).restrict Ω
  have hlu : LocallyIntegrable (fun x : Point => u x) μ :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ x ∂μ, x ∈ Ω → u x=0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hlu.locallyIntegrableOn Ω)
    intro g hg hc hs
    have hgi : Integrable (fun x : Point => g x • u x) μ :=
      hlu.integrable_smul_left_of_hasCompactSupport hg.continuous hc
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℂ _ hgi
    intro v
    let ff : Point → Vec := fun x => g x • v
    have hff : ContDiff ℝ ∞ ff := hg.smul contDiff_const
    have hfs : Function.support ff ⊆ Function.support g := by
      intro x hx
      by_contra hnot
      have hg0 : g x=0 := by simpa [Function.support] using hnot
      exact hx (by simp [ff,hg0])
    have hfc : HasCompactSupport ff :=
      HasCompactSupport.of_support_subset_isCompact hc (hfs.trans subset_tsupport)
    have hft : tsupport ff ⊆ Ω := (closure_mono hfs).trans hs
    let φ := mkCurlTest Ω ff hff hfc hft
    have hh := h φ
    rw [MeasureTheory.L2.inner_def] at hh
    calc
      (∫ x, inner ℂ v (g x • u x) ∂μ) =
          ∫ x, inner ℂ (testField φ x) (u x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [φ.field_mem.coeFn_toLp] with x hx
        change testField φ x = ff x at hx
        rw [hx]
        dsimp [ff]
        change inner ℂ v ((↑(g x):ℂ) • u x) =
          inner ℂ ((↑(g x):ℂ) • v) (u x)
        rw [inner_smul_right,inner_smul_real_left]
        simp [Algebra.smul_def]
      _ = 0 := hh
  apply Lp.ext
  filter_upwards [hzero, ae_restrict_mem (μ := (volume : Measure Point)) hΩ.measurableSet,
    Lp.coeFn_zero Vec 2 μ] with x hx hxΩ hz
  exact (hx hxΩ).trans hz.symm

theorem weak_graph_curl_unique_on_open (Ω : Set Point) (hΩ : IsOpen Ω)
    (u v : weakCurlGraph Ω) (h : graphField Ω u=graphField Ω v) :
    graphCurl Ω u=graphCurl Ω v :=
  weak_graph_curl_unique Ω (testFields_total Ω hΩ) u v h

/- Continuous variational operators on arbitrary closed graph
subspaces. The injections and trace maps are genuine continuous
linear maps, not matrix truncations. -/
section Riesz
variable {H E F G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def gram (A : H →L[ℂ] E) : H →L[ℂ] H := A.adjoint.comp A

theorem gram_adjoint (A : H →L[ℂ] E) : (gram A).adjoint=gram A := by
  simp [gram,ContinuousLinearMap.adjoint_comp]

theorem gram_form (A : H →L[ℂ] E) (u v : H) :
    inner ℂ u (gram A v)=inner ℂ (A u) (A v) := by
  exact ContinuousLinearMap.adjoint_inner_right A u (A v)

def hermitianPart (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (freq : ℝ) : H →L[ℂ] H :=
  gram K - (↑(freq^2):ℂ) • gram M + gram T

theorem hermitianPart_adjoint (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (freq : ℝ) :
    (hermitianPart K M T freq).adjoint=hermitianPart K M T freq := by
  simp [hermitianPart,gram_adjoint,map_smulₛₗ]

theorem hermitianPart_form (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (freq : ℝ) (u v : H) :
    inner ℂ u (hermitianPart K M T freq v) =
      inner ℂ (K u) (K v)-(↑(freq^2):ℂ)*inner ℂ (M u) (M v)+
        inner ℂ (T u) (T v) := by
  simp [hermitianPart,inner_add_right,inner_sub_right,inner_smul_right,gram_form]

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]

def continuousRadiative (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (freq : ℝ) : H →L[ℂ] H :=
  hermitianPart K M T freq - Complex.I • gram C

theorem continuousRadiative_kernel (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (freq : ℝ) :
    (continuousRadiative K M T C freq).ker =
      (hermitianPart K M T freq).ker ⊓ C.ker := by
  exact radiative_kernel_intersection _ C (hermitianPart_adjoint K M T freq)

theorem continuousRadiative_form (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (freq : ℝ) (u v : H) :
    inner ℂ u (continuousRadiative K M T C freq v) =
      inner ℂ (K u) (K v)-(↑(freq^2):ℂ)*inner ℂ (M u) (M v)+
      inner ℂ (T u) (T v)-Complex.I*inner ℂ (C u) (C v) := by
  simp [continuousRadiative,hermitianPart_form,inner_sub_right,inner_smul_right,gram_form]

theorem continuousRadiative_exclusion (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (C : H →L[ℂ] P) (freq δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ u : H, δ*‖u‖^2 ≤ ‖hermitianPart K M T freq u‖^2+‖C u‖^2)
    (u : H) (hu : continuousRadiative K M T C freq u=0) : u=0 := by
  exact radiative_coercive_exclusion _ C (hermitianPart_adjoint K M T freq) δ hδ hbound u hu


/-- A Hermitian evanescent term need not be nonnegative. Keep its
self-adjoint weight separate from the propagating Gram term. -/
def weightedHermitianPart (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (J : G →L[ℂ] G) (freq : ℝ) : H →L[ℂ] H :=
  gram K - (↑(freq^2):ℂ) • gram M + T.adjoint.comp (J.comp T)

theorem weightedHermitianPart_adjoint (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (J : G →L[ℂ] G) (hJ : J.adjoint=J) (freq : ℝ) :
    (weightedHermitianPart K M T J freq).adjoint=weightedHermitianPart K M T J freq := by
  have hT : (T.adjoint.comp (J.comp T)).adjoint=T.adjoint.comp (J.comp T) := by
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hJ]
    ext v
    rfl
  simp [weightedHermitianPart,gram_adjoint,map_smulₛₗ,hT]

theorem weightedHermitianPart_form (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (J : G →L[ℂ] G) (freq : ℝ) (u v : H) :
    inner ℂ u (weightedHermitianPart K M T J freq v) =
      inner ℂ (K u) (K v)-(↑(freq^2):ℂ)*inner ℂ (M u) (M v)+
        inner ℂ (T u) (J (T v)) := by
  simp [weightedHermitianPart,inner_add_right,inner_sub_right,inner_smul_right,
    gram_form,ContinuousLinearMap.adjoint_inner_right]

def weightedRadiative (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (J : G →L[ℂ] G)
    (C : H →L[ℂ] P) (freq : ℝ) : H →L[ℂ] H :=
  weightedHermitianPart K M T J freq - Complex.I • gram C

theorem weightedRadiative_kernel (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (J : G →L[ℂ] G) (hJ : J.adjoint=J)
    (C : H →L[ℂ] P) (freq : ℝ) :
    (weightedRadiative K M T J C freq).ker =
      (weightedHermitianPart K M T J freq).ker ⊓ C.ker :=
  radiative_kernel_intersection _ C (weightedHermitianPart_adjoint K M T J hJ freq)

theorem weightedRadiative_exclusion (K : H →L[ℂ] E) (M : H →L[ℂ] F)
    (T : H →L[ℂ] G) (J : G →L[ℂ] G) (hJ : J.adjoint=J)
    (C : H →L[ℂ] P) (freq δ : ℝ) (hδ : 0 < δ)
    (hbound : ∀ u : H, δ*‖u‖^2 ≤ ‖weightedHermitianPart K M T J freq u‖^2+‖C u‖^2)
    (u : H) (hu : weightedRadiative K M T J C freq u=0) : u=0 :=
  radiative_coercive_exclusion _ C (weightedHermitianPart_adjoint K M T J hJ freq)
    δ hδ hbound u hu

end Riesz


section PhysicalGraph
variable {G P : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]

/-- Bounded Riesz realization on the concrete solenoidal PEC graph.
K0 and M0 are bounded square-root material weights; T and C are
supplied bounded trace maps. Their physical identification is an
explicit remaining obligation. -/
def graphRadiative (Ω : Set Point) (W K0 M0 : FieldL2 Ω →L[ℂ] FieldL2 Ω)
    (T : solenoidalGraph Ω W →L[ℂ] G) (J : G →L[ℂ] G)
    (C : solenoidalGraph Ω W →L[ℂ] P) (freq : ℝ) :
    solenoidalGraph Ω W →L[ℂ] solenoidalGraph Ω W :=
  weightedRadiative (K0.comp (curlOnSolenoidal Ω W))
    (M0.comp (fieldOnSolenoidal Ω W)) T J C freq

theorem graphRadiative_kernel (Ω : Set Point) (W K0 M0 : FieldL2 Ω →L[ℂ] FieldL2 Ω)
    (T : solenoidalGraph Ω W →L[ℂ] G) (J : G →L[ℂ] G) (hJ : J.adjoint=J)
    (C : solenoidalGraph Ω W →L[ℂ] P) (freq : ℝ) :
    (graphRadiative Ω W K0 M0 T J C freq).ker =
      (weightedHermitianPart (K0.comp (curlOnSolenoidal Ω W))
        (M0.comp (fieldOnSolenoidal Ω W)) T J freq).ker ⊓ C.ker :=
  weightedRadiative_kernel _ _ T J hJ C freq

end PhysicalGraph

end Manuscript15.ContinuousMaxwellGraph20261128

#print axioms Manuscript15.ContinuousMaxwellGraph20261128.curl
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weakCurlGraph
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.mem_weakCurlGraph_iff
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weakCurlGraph_closed
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weakCurlGraph_complete
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pecGraph
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pecGraph_closed
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pecGraph_complete
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.testPair_mem_pec
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.gram_adjoint
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.gram_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.hermitianPart_adjoint
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.hermitianPart_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.continuousRadiative_kernel
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.continuousRadiative_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.continuousRadiative_exclusion
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.curl_continuous
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.curl_support_subset
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.mkCurlTest
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.testPair_projections
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.pec_le_weak_of_green
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weak_graph_curl_unique
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.solenoidalGraph
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.solenoidalGraph_closed
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.solenoidalGraph_complete
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.fieldOnSolenoidal
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.curlOnSolenoidal
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.testFields_total
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weak_graph_curl_unique_on_open
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weightedHermitianPart_adjoint
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weightedHermitianPart_form
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weightedRadiative_kernel
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.weightedRadiative_exclusion
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.graphRadiative
#print axioms Manuscript15.ContinuousMaxwellGraph20261128.graphRadiative_kernel
