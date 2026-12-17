import Mathlib
noncomputable section
namespace Manuscript17.Dec17CompositeExtension
/-! M17 prop:cheb-composite-decomposition. The actual double block
acting on V × V and its length-two chains. Classical cyclic
similarity classification and the characteristic factorization
are inputs; the nonsplit conclusion is at the level of the extension
and of its individual primary blocks. -/
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def E (A : V →ₗ[ℂ] V) (x : V × V) : V × V := (A x.1+x.2,A x.2)
def D (A : V →ₗ[ℂ] V) (x : V × V) : V × V := (A x.1,A x.2)
def shift (A : V →ₗ[ℂ] V) (c : ℂ) (x : V) := A x-c • x
def N (A : V →ₗ[ℂ] V) (c : ℂ) (x : V × V) := E A x-c • x
theorem extension_add (A : V →ₗ[ℂ] V) (x y : V × V) : E A (x+y)=E A x+E A y := by
  ext <;> simp [E] <;> abel
theorem extension_smul (A : V →ₗ[ℂ] V) (c : ℂ) (x : V × V) : E A (c • x)=c • E A x := by
  ext <;> simp [E,smul_add]
theorem extension_zero (A : V →ₗ[ℂ] V) : E A (0:V × V)=0 := by simp [E]
theorem extension_projection (A : V →ₗ[ℂ] V) (x : V × V) : (E A x).2=A x.2 := rfl
theorem extension_inclusion (A : V →ₗ[ℂ] V) (x : V) : E A (x,0)=(A x,0) := by simp [E]
theorem shifted_coordinates (A : V →ₗ[ℂ] V) (c : ℂ) (x y : V) :
    N A c (x,y)=(shift A c x+y,shift A c y) := by
  ext <;> simp [N,E,shift] <;> abel
theorem shifted_add (A : V →ₗ[ℂ] V) (c : ℂ) (x y : V) :
    shift A c (x+y)=shift A c x+shift A c y := by
  simp [shift,smul_add]; abel
theorem shifted_smul (A : V →ₗ[ℂ] V) (c d : ℂ) (x : V) :
    shift A c (d • x)=d • shift A c x := by
  simp [shift,smul_sub,smul_smul,mul_comm]
theorem eigen_shift (A : V →ₗ[ℂ] V) (c : ℂ) (x : V) : shift A c x=0 ↔ A x=c • x := by
  exact sub_eq_zero
theorem chain_bottom (A : V →ₗ[ℂ] V) (c : ℂ) (v : V) (h : A v=c • v) :
    N A c (v,0)=0 := by rw [shifted_coordinates]; simp [shift,h]
theorem chain_top (A : V →ₗ[ℂ] V) (c : ℂ) (v : V) (h : A v=c • v) :
    N A c (0,v)=(v,0) := by rw [shifted_coordinates]; simp [shift,h]
theorem chain_square (A : V →ₗ[ℂ] V) (c : ℂ) (v : V) (h : A v=c • v) :
    N A c (N A c (0,v))=0 := by rw [chain_top A c v h,chain_bottom A c v h]
theorem chain_not_eigen (A : V →ₗ[ℂ] V) (c : ℂ) (v : V) (h : A v=c • v) (hv : v ≠ 0) :
    N A c (0,v)≠0 := by
  rw [chain_top A c v h]
  intro he
  exact hv (congrArg Prod.fst he)
theorem chain_independent (v : V) (hv : v ≠ 0) (a b : ℂ)
    (h : a • (v,(0:V))+b • ((0:V),v)=0) : a=0 ∧ b=0 := by
  have h1 : a • v=0 := by simpa using congrArg Prod.fst h
  have h2 : b • v=0 := by simpa using congrArg Prod.snd h
  exact ⟨(smul_eq_zero.mp h1).resolve_right hv,(smul_eq_zero.mp h2).resolve_right hv⟩
theorem chain_action (A : V →ₗ[ℂ] V) (c a b : ℂ) (v : V) (h : A v=c • v) :
    E A (a • v,b • v)=((c*a+b) • v,(c*b) • v) := by
  ext <;> simp [E,h,smul_smul,add_smul,mul_comm]
theorem diagonal_action (A : V →ₗ[ℂ] V) (c a b : ℂ) (v : V) (h : A v=c • v) :
    D A (a • v,b • v)=((c*a) • v,(c*b) • v) := by
  ext <;> simp [D,h,smul_smul,mul_comm]
theorem shifted_square (A : V →ₗ[ℂ] V) (c : ℂ) (x y : V) :
    N A c (N A c (x,y))=(shift A c (shift A c x)+2 • shift A c y,shift A c (shift A c y)) := by
  rw [shifted_coordinates,shifted_coordinates,shifted_add]
  congr 1
  abel
theorem eigen_equations (A : V →ₗ[ℂ] V) (c : ℂ) (x y : V) :
    E A (x,y)=c • (x,y) ↔ shift A c x= -y ∧ shift A c y=0 := by
  constructor
  · intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change A x+y=c • x at h1
    change A y=c • y at h2
    refine ⟨?_,sub_eq_zero.mpr h2⟩
    unfold shift; rw [← h1]; abel
  · rintro ⟨h1,h2⟩
    ext
    · change A x+y=c • x
      unfold shift at h1
      calc
        _ = (A x-c • x)+y+c • x := by abel
        _ = _ := by rw [h1,neg_add_cancel,zero_add]
    · exact sub_eq_zero.mp h2
theorem eigen_second_zero (A : V →ₗ[ℂ] V) (c : ℂ) (x y : V)
    (h : ∀ a b : V, shift A c a= -b → shift A c b=0 → b=0)
    (he : E A (x,y)=c • (x,y)) : y=0 := by
  have hh := (eigen_equations A c x y).mp he
  exact h x y hh.1 hh.2
theorem eigen_first_after_projection (A : V →ₗ[ℂ] V) (c : ℂ) (x : V) :
    E A (x,0)=c • (x,0) ↔ A x=c • x := by simp [extension_inclusion]
theorem chain_nontrivial_at_scalar (c : ℂ) (v : V) (hv : v ≠ 0) :
    N (c • (LinearMap.id : V →ₗ[ℂ] V)) c (0,v)≠0 := by
  apply chain_not_eigen
  · simp
  · exact hv
theorem scalar_shift_zero (c : ℂ) (x : V) :
    shift (c • (LinearMap.id : V →ₗ[ℂ] V)) c x=0 := by simp [shift]
theorem scalar_extension_square (c : ℂ) (x y : V) :
    N (c • (LinearMap.id : V →ₗ[ℂ] V)) c
      (N (c • (LinearMap.id : V →ₗ[ℂ] V)) c (x,y))=0 := by
  rw [shifted_square]; simp [scalar_shift_zero]
theorem scalar_diagonal (c : ℂ) (x : V × V) :
    D (c • (LinearMap.id : V →ₗ[ℂ] V)) x=c • x := by
  ext <;> simp [D]
theorem scalar_extension_not_similar (c : ℂ) (v : V) (hv : v ≠ 0)
    (T : (V × V) ≃ₗ[ℂ] (V × V)) :
    ¬ ∀ x, T (E (c • (LinearMap.id : V →ₗ[ℂ] V)) x)=D (c • (LinearMap.id : V →ₗ[ℂ] V)) (T x) := by
  intro h
  have he := h (0,v)
  rw [scalar_diagonal,← map_smul] at he
  have hh := T.injective he
  apply chain_nontrivial_at_scalar c v hv
  exact sub_eq_zero.mpr hh
#print axioms extension_add
#print axioms extension_smul
#print axioms extension_zero
#print axioms extension_projection
#print axioms extension_inclusion
#print axioms shifted_coordinates
#print axioms shifted_add
#print axioms shifted_smul
#print axioms eigen_shift
#print axioms chain_bottom
#print axioms chain_top
#print axioms chain_square
#print axioms chain_not_eigen
#print axioms chain_independent
#print axioms chain_action
#print axioms diagonal_action
#print axioms shifted_square
#print axioms eigen_equations
#print axioms eigen_second_zero
#print axioms eigen_first_after_projection
#print axioms chain_nontrivial_at_scalar
#print axioms scalar_shift_zero
#print axioms scalar_extension_square
#print axioms scalar_diagonal
#print axioms scalar_extension_not_similar
end Manuscript17.Dec17CompositeExtension
