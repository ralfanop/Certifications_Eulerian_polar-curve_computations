import Mathlib
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! M14 Theorem 7.5: actual covariant differential expressions on the plane.
Mixed derivatives are proved equal by the Fréchet second derivative theorem.
No formal commutator or magnetic field identity is assumed. This is a core
PDE calculation; form closability, integration by parts and compactness
of the Friedrichs domain are separate obligations. -/
noncomputable section
namespace Manuscript14.MagneticCovariantPDE
abbrev Plane := ℝ × ℝ
abbrev Field := Plane → ℂ
def e1 : Plane := (1,0)
def e2 : Plane := (0,1)

def directional (v : Plane) (f : Field) : Field := fun x => fderiv ℝ f x v

def momentum (h : ℝ) (v : Plane) (A f : Field) : Field :=
  fun x => -(h:ℂ)*Complex.I*directional v f x-A x*f x

theorem partial_contDiff (v : Plane) (f : Field) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (directional v f) := by
  have hh : ContDiff ℝ (1+1) f := by norm_num; exact hf
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hh.fderiv_right (by norm_num)
  change ContDiff ℝ 1 (fun x => fderiv ℝ f x v)
  exact hd.clm_apply contDiff_const

theorem partial_partial (v w : Plane) (f : Field) (hf : ContDiff ℝ 2 f) (x : Plane) :
    directional v (directional w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hh : ContDiff ℝ (1+1) f := by norm_num; exact hf
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hh.fderiv_right (by norm_num)
  have H := (hd.differentiable one_ne_zero x).hasFDerivAt
  have H' := H.clm_apply (hasFDerivAt_const w x)
  unfold directional
  rw [H'.fderiv]
  simp

theorem partial_commute (v w : Plane) (f : Field) (hf : ContDiff ℝ 2 f) (x : Plane) :
    directional v (directional w f) x = directional w (directional v f) x := by
  rw [partial_partial v w f hf,partial_partial w v f hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])) v w

theorem partial_product (v : Plane) (A f : Field) (x : Plane)
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) :
    directional v (fun y => A y*f y) x =
      directional v A x*f x+A x*directional v f x := by
  change fderiv ℝ (A * f) x v = fderiv ℝ A x v * f x + A x * fderiv ℝ f x v
  rw [(hA.hasFDerivAt.mul hf.hasFDerivAt).fderiv]
  simp [mul_comm,add_comm]

theorem partial_momentum (h : ℝ) (v w : Plane) (A f : Field)
    (hA : ContDiff ℝ 1 A) (hf : ContDiff ℝ 2 f) (x : Plane) :
    directional v (momentum h w A f) x =
      -(h:ℂ)*Complex.I*directional v (directional w f) x-
        (directional v A x*f x+A x*directional v f x) := by
  have hd := (partial_contDiff w f hf).differentiable one_ne_zero x
  have ha := hA.differentiable one_ne_zero x
  have hff := hf.differentiable (by norm_num) x
  have h₁ := hd.hasFDerivAt.const_mul (-(h:ℂ)*Complex.I)
  have h₂ := ha.hasFDerivAt.mul hff.hasFDerivAt
  change fderiv ℝ ((fun y => -(h:ℂ)*Complex.I*directional w f y) - A * f) x v = _
  rw [(h₁.sub h₂).fderiv]
  simp [directional, mul_comm, add_comm]

/-- The actual differential commutator, with no hypothesis on its value. -/
theorem momentum_commutator (h : ℝ) (A1 A2 f : Field)
    (h1 : ContDiff ℝ 1 A1) (h2 : ContDiff ℝ 1 A2) (hf : ContDiff ℝ 2 f) (x : Plane) :
    momentum h e1 A1 (momentum h e2 A2 f) x -
      momentum h e2 A2 (momentum h e1 A1 f) x =
        Complex.I*(h:ℂ)*(directional e1 A2 x-directional e2 A1 x)*f x := by
  change -(h:ℂ)*Complex.I*directional e1 (momentum h e2 A2 f) x-
      A1 x*momentum h e2 A2 f x-
    (-(h:ℂ)*Complex.I*directional e2 (momentum h e1 A1 f) x-
      A2 x*momentum h e1 A1 f x) = _
  rw [partial_momentum h e1 e2 A2 f h2 hf,
      partial_momentum h e2 e1 A1 f h1 hf,partial_commute e1 e2 f hf]
  unfold momentum
  ring

/-- Real vector potentials, as in the printed theorem. -/
theorem real_momentum_commutator (h : ℝ) (a1 a2 : Plane → ℝ) (f : Field)
    (h1 : ContDiff ℝ 1 a1) (h2 : ContDiff ℝ 1 a2) (hf : ContDiff ℝ 2 f) (x : Plane) :
    let A1 : Field := fun y => (a1 y:ℂ)
    let A2 : Field := fun y => (a2 y:ℂ)
    momentum h e1 A1 (momentum h e2 A2 f) x -
      momentum h e2 A2 (momentum h e1 A1 f) x =
        Complex.I*(h:ℂ)*(directional e1 A2 x-directional e2 A1 x)*f x := by
  dsimp
  apply momentum_commutator h _ _ f
  · exact Complex.ofRealCLM.contDiff.comp h1
  · exact Complex.ofRealCLM.contDiff.comp h2
  · exact hf

#print axioms partial_contDiff
#print axioms partial_partial
#print axioms partial_commute
#print axioms partial_product
#print axioms partial_momentum
#print axioms momentum_commutator
#print axioms real_momentum_commutator
end Manuscript14.MagneticCovariantPDE
