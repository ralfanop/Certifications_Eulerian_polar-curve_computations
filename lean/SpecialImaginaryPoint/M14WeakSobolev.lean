import Mathlib

/-! M14 Definition 6.1, actual complex L² interval weak derivative graphs.
Boundary traces are encoded through the allowed endpoint values of real
smooth test functions. For Dirichlet the first derivative is tested
against all tests; for DN the first is tested against tests vanishing
at the right endpoint and the second against tests vanishing at the
left endpoint. These are closed subsets of actual L² products.
This file does not yet identify their projection with W²,², prove
density of the test classes, or identify the closed graph with the
spectral realization. -/
noncomputable section
namespace Manuscript14.WeakSobolev
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

def intervalMeasure (L : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc 0 L)

abbrev H (L : ℝ) := Lp ℂ 2 (intervalMeasure L)

structure Test (L : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ 1 f
  fLp : MemLp (fun x => (f x : ℂ)) 2 (intervalMeasure L)
  dLp : MemLp (fun x => ((deriv f x : ℝ) : ℂ)) 2 (intervalMeasure L)

def value {L : ℝ} (t : Test L) : H L := t.fLp.toLp _
def derivative {L : ℝ} (t : Test L) : H L := t.dLp.toLp _

inductive EndpointTest
  | all
  | leftZero
  | rightZero
  | bothZero

def allowed {L : ℝ} (e : EndpointTest) (t : Test L) : Prop :=
  match e with
  | .all => True
  | .leftZero => t.f 0 = 0
  | .rightZero => t.f L = 0
  | .bothZero => t.f 0 = 0 ∧ t.f L = 0

def weakGraph (L : ℝ) (e : EndpointTest) : Set (H L × H L) :=
  ⋂ t : {t : Test L // allowed e t},
    {p | ⟪derivative t.val,p.1⟫_ℂ + ⟪value t.val,p.2⟫_ℂ = 0}

theorem mem_weakGraph (L : ℝ) (e : EndpointTest) (u v : H L) :
    (u,v) ∈ weakGraph L e ↔
      ∀ t : Test L, allowed e t →
        ⟪derivative t,u⟫_ℂ + ⟪value t,v⟫_ℂ = 0 := by
  unfold weakGraph
  simp only [mem_iInter,mem_setOf_eq,Subtype.forall]

theorem weakGraph_closed (L : ℝ) (e : EndpointTest) :
    IsClosed (weakGraph L e) := by
  unfold weakGraph
  apply isClosed_iInter
  intro t
  exact isClosed_eq ((continuous_const.inner continuous_fst).add
    (continuous_const.inner continuous_snd)) continuous_const

/-- The actual complex pairing agrees with the distributional integral,
not merely with an unspecified functional on an abstract Hilbert space. -/
theorem value_pairing {L : ℝ} (t : Test L) (u : H L) :
    ⟪value t,u⟫_ℂ =
      ∫ x, (t.f x : ℂ)*u x ∂intervalMeasure L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [t.fLp.coeFn_toLp] with x hx
  change inner ℂ ((value t) x) (u x) = _
  change (value t) x = (t.f x : ℂ) at hx
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

theorem derivative_pairing {L : ℝ} (t : Test L) (u : H L) :
    ⟪derivative t,u⟫_ℂ =
      ∫ x, ((deriv t.f x : ℝ) : ℂ)*u x ∂intervalMeasure L := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [t.dLp.coeFn_toLp] with x hx
  change inner ℂ ((derivative t) x) (u x) = _
  change (derivative t) x = ((deriv t.f x : ℝ) : ℂ) at hx
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

theorem weakGraph_integral_iff (L : ℝ) (e : EndpointTest) (u v : H L) :
    (u,v) ∈ weakGraph L e ↔
      ∀ t : Test L, allowed e t →
        (∫ x, ((deriv t.f x : ℝ) : ℂ)*u x ∂intervalMeasure L) +
        (∫ x, (t.f x : ℂ)*v x ∂intervalMeasure L)=0 := by
  rw [mem_weakGraph]
  simp only [value_pairing,derivative_pairing]

/-- The second-order graph retains all three actual L² representatives. -/
def secondGraph (L : ℝ) (e₁ e₂ : EndpointTest) : Set (H L × H L × H L) :=
  (fun p : H L × H L × H L => (p.1,p.2.1)) ⁻¹' weakGraph L e₁ ∩
  (fun p : H L × H L × H L => (p.2.1,p.2.2)) ⁻¹' weakGraph L e₂

def dirichletGraph (L : ℝ) : Set (H L × H L × H L) :=
  secondGraph L .all .bothZero

def mixedGraph : Set (H 1 × H 1 × H 1) :=
  secondGraph 1 .rightZero .leftZero

theorem secondGraph_closed (L : ℝ) (e₁ e₂ : EndpointTest) :
    IsClosed (secondGraph L e₁ e₂) := by
  unfold secondGraph
  exact ((weakGraph_closed L e₁).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
    ((weakGraph_closed L e₂).preimage
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))

theorem dirichletGraph_closed (L : ℝ) : IsClosed (dirichletGraph L) :=
  secondGraph_closed L _ _

theorem mixedGraph_closed : IsClosed mixedGraph := secondGraph_closed 1 _ _

/-- Integration by parts for actual smooth complex functions and actual
real tests. It exhibits exactly the endpoint term encoded in the graph. -/
theorem classical_boundary_formula (L : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (t : Test L) :
    (∫ x in (0:ℝ)..L, ((deriv t.f x : ℝ) : ℂ)*u x) +
    (∫ x in (0:ℝ)..L, (t.f x : ℂ)*deriv u x) =
      (t.f L : ℂ)*u L-(t.f 0 : ℂ)*u 0 := by
  have htd : Continuous (deriv t.f) := by
    have h := (show ContDiff ℝ (0 + 1) t.f from t.smooth).deriv'
    simpa using h.continuous
  have hud : Continuous (deriv u) := by
    have h := (show ContDiff ℝ (0 + 1) u from hu).deriv'
    simpa using h.continuous
  have h1 : Continuous (fun x => ((deriv t.f x : ℝ) : ℂ)*u x) :=
    (Complex.continuous_ofReal.comp htd).mul hu.continuous
  have h2 : Continuous (fun x => (t.f x : ℂ)*deriv u x) :=
    (Complex.continuous_ofReal.comp t.smooth.continuous).mul hud
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=L) (f:=fun x => (t.f x : ℂ)*u x)
    (f':=fun x => ((deriv t.f x : ℝ) : ℂ)*u x+(t.f x : ℂ)*deriv u x)
    (fun x _ => by
      have hd := ((t.smooth.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).mul
        (hu.differentiable one_ne_zero x).hasDerivAt
      change HasDerivAt ((fun y => (t.f y : ℂ)) * u)
        (((deriv t.f x : ℝ) : ℂ)*u x+(t.f x : ℂ)*deriv u x) x
      convert hd using 1 <;> ring)
    ((h1.add h2).intervalIntegrable 0 L)
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable 0 L)
    (h2.intervalIntegrable 0 L)]
  exact h

/-- The endpoint form vanishes for each of the two first-order graph
conditions needed by the printed second-order domains. -/
theorem dirichlet_boundary_formula (L : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (h0 : u 0=0) (hL : u L=0) (t : Test L) :
    (∫ x in (0:ℝ)..L, ((deriv t.f x : ℝ) : ℂ)*u x) +
    (∫ x in (0:ℝ)..L, (t.f x : ℂ)*deriv u x)=0 := by
  rw [classical_boundary_formula L u hu t,h0,hL]
  simp

theorem mixed_left_boundary_formula (L : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (h0 : u 0=0) (t : Test L) (ht : t.f L=0) :
    (∫ x in (0:ℝ)..L, ((deriv t.f x : ℝ) : ℂ)*u x) +
    (∫ x in (0:ℝ)..L, (t.f x : ℂ)*deriv u x)=0 := by
  rw [classical_boundary_formula L u hu t,h0,ht]
  simp

theorem mixed_right_boundary_formula (L : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (hL : u L=0) (t : Test L) (ht : t.f 0=0) :
    (∫ x in (0:ℝ)..L, ((deriv t.f x : ℝ) : ℂ)*u x) +
    (∫ x in (0:ℝ)..L, (t.f x : ℂ)*deriv u x)=0 := by
  rw [classical_boundary_formula L u hu t,hL,ht]
  simp

#print axioms mem_weakGraph
#print axioms weakGraph_closed
#print axioms value_pairing
#print axioms derivative_pairing
#print axioms weakGraph_integral_iff
#print axioms secondGraph_closed
#print axioms dirichletGraph_closed
#print axioms mixedGraph_closed
#print axioms classical_boundary_formula
#print axioms dirichlet_boundary_formula
#print axioms mixed_left_boundary_formula
#print axioms mixed_right_boundary_formula
end Manuscript14.WeakSobolev
