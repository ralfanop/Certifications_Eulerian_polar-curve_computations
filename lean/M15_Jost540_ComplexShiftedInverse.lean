import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Abstract self-adjointness of the shifted inverse of a bounded, injective,
symmetric operator with dense range. The inverse is a genuinely partially defined
linear operator, not a bounded-matrix stand-in. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace M15.ComplexShiftedInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (R : E →L[ℂ] E) (hi : Function.Injective R) (m : ℝ)

def inverseOnRange : (LinearMap.range R.toLinearMap) →ₗ[ℂ] E :=
  (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap

def operator : E →ₗ.[ℂ] E where
  domain := LinearMap.range R.toLinearMap
  toFun := inverseOnRange R hi-(m : ℂ) • (LinearMap.range R.toLinearMap).subtype

def onRange (x : E) : (operator R hi m).domain :=
  ⟨R x,⟨x,rfl⟩⟩

theorem onRange_val (x : E) : (onRange R hi m x : E) = R x := rfl

theorem operator_onRange (x : E) : operator R hi m (onRange R hi m x) = x-(m : ℂ) • R x := by
  change (LinearEquiv.ofInjective R.toLinearMap hi).symm
    (LinearEquiv.ofInjective R.toLinearMap hi x)-(m : ℂ) • R x = _
  rw [LinearEquiv.symm_apply_apply]

theorem operator_shift_inverse (x : (operator R hi m).domain) :
    R (operator R hi m x + (m : ℂ) • (x:E)) = (x:E) := by
  change R ((inverseOnRange R hi x - (m : ℂ) • (x:E)) + (m : ℂ) • (x:E)) = (x:E)
  rw [sub_add_cancel]
  exact LinearEquiv.ofInjective_symm_apply R.toLinearMap x

theorem operator_shift_onRange (x : E) :
    operator R hi m (onRange R hi m x) + (m : ℂ) • R x = x := by
  rw [operator_onRange,sub_add_cancel]

theorem operator_dense (hd : DenseRange R) : Dense ((operator R hi m).domain : Set E) := hd

variable (hs : ∀ x y : E, ⟪x,R y⟫_ℂ = ⟪R x,y⟫_ℂ)

include hs in
theorem operator_symmetric : (operator R hi m).IsFormalAdjoint (operator R hi m) := by
  intro x y
  obtain ⟨f,hf⟩ := x.property
  obtain ⟨g,hg⟩ := y.property
  have hfx : onRange R hi m f = x := Subtype.ext hf
  have hgy : onRange R hi m g = y := Subtype.ext hg
  rw [← hfx,← hgy,operator_onRange,operator_onRange,onRange_val,onRange_val,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,hs]
  simp

variable [CompleteSpace E]

include hs in
theorem adjoint_domain_subset (hd : DenseRange R) (y : (operator R hi m).adjoint.domain) :
    (y:E) ∈ (operator R hi m).domain := by
  have hz : R ((operator R hi m).adjoint y + (m : ℂ) • (y:E)) = (y:E) := by
    apply ext_inner_right ℂ
    intro f
    rw [← hs,inner_add_left,inner_smul_left]
    simp only [Complex.star_def,Complex.conj_ofReal]
    have hh := LinearPMap.adjoint_isFormalAdjoint (operator_dense R hi m hd)
      y (onRange R hi m f)
    rw [onRange_val,operator_onRange,inner_sub_right,inner_smul_right] at hh
    linear_combination hh
  exact ⟨(operator R hi m).adjoint y + (m : ℂ) • (y:E),hz⟩

include hs in
theorem operator_selfadjoint (hd : DenseRange R) :
    IsSelfAdjoint (operator R hi m) := by
  have hle : operator R hi m ≤ (operator R hi m).adjoint :=
    (operator_symmetric R hi m hs).le_adjoint (operator_dense R hi m hd)
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ hle
  constructor
  · intro y hy
    exact adjoint_domain_subset R hi m hs hd ⟨y,hy⟩
  · intro x y hxy
    exact (hle.2 hxy.symm).symm

omit [CompleteSpace E] in
theorem operator_graph_closed :
    IsClosed ((operator R hi m).graph : Set (E × E)) := by
  have he : ((operator R hi m).graph : Set (E × E)) =
      {z : E × E | R (z.2+(m : ℂ) • z.1) = z.1} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff (operator R hi m)).mp hz
      change R (z.2+(m : ℂ) • z.1) = z.1
      rw [← hx,← hy]
      exact operator_shift_inverse R hi m x
    · intro hz
      change R (z.2+(m : ℂ) • z.1) = z.1 at hz
      apply (LinearPMap.mem_graph_iff (operator R hi m)).mpr
      refine ⟨onRange R hi m (z.2+(m : ℂ) • z.1),hz,?_⟩
      rw [operator_onRange,hz,add_sub_cancel_right]
  rw [he]
  exact isClosed_eq (R.continuous.comp (continuous_snd.add (continuous_fst.const_smul m))) continuous_fst

end M15.ComplexShiftedInverse
