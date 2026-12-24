import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

set_option format.width 500

/- Historical source: Fermat432Abelian20261129.lean; manually checked semantic scope recorded in ledger. -/

/-! M15 subsection 12.1: Fermat 432.
Explicit rational projective point equivalence, algebraic degree-three map
on its affine domain, differential factors and exact scale identities.
The analytic period evaluations and the scheme-level isogeny are separate. -/

noncomputable section
namespace M15.Semantic504Batch8.Fermat432Abelian20261129

structure H where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq

def zeroH : H := ⟨0,0,0⟩

def scale (c : ℚ) (p : H) : H := ⟨c*p.x,c*p.y,c*p.z⟩

def F (p : H) : ℚ := p.x^3+p.y^3-p.z^3

def W (p : H) : ℚ := p.y^2*p.z-p.x^3+432*p.z^3

def forward (p : H) : H := ⟨12*p.z,36*(p.y-p.x),p.x+p.y⟩

def backward (p : H) : H := ⟨36*p.z-p.y,36*p.z+p.y,6*p.x⟩

theorem forward_polynomial (p : H) : W (forward p) = 1728*F p := by
  simp [W, forward, F]
  ring

theorem backward_polynomial (p : H) : F (backward p) = 216*W p := by
  simp [F, backward, W]
  ring

theorem backward_forward (p : H) : backward (forward p) = scale 72 p := by
  cases p
  simp only [backward, forward, scale]
  congr 1 <;> ring

theorem forward_backward (p : H) : forward (backward p) = scale 72 p := by
  cases p
  simp only [backward, forward, scale]
  congr 1 <;> ring

theorem forward_scale (c : ℚ) (p : H) :
    forward (scale c p) = scale c (forward p) := by
  cases p
  simp only [forward, scale]
  congr 1 <;> ring

theorem backward_scale (c : ℚ) (p : H) :
    backward (scale c p) = scale c (backward p) := by
  cases p
  simp only [backward, scale]
  congr 1 <;> ring

theorem scale_one (p : H) : scale 1 p = p := by
  cases p
  simp [scale]

theorem scale_mul (a b : ℚ) (p : H) :
    scale a (scale b p) = scale (a*b) p := by
  cases p
  simp only [scale]
  congr 1 <;> ring

theorem scale_zeroH (c : ℚ) : scale c zeroH = zeroH := by
  simp [scale,zeroH]

theorem scale_ne_zeroH {c : ℚ} (hc : c ≠ 0) {p : H} (hp : p ≠ zeroH) :
    scale c p ≠ zeroH := by
  intro h
  apply hp
  have hh := congrArg (scale (1/c)) h
  rw [scale_mul, show (1/c)*c = 1 by field_simp, scale_one, scale_zeroH] at hh
  exact hh

theorem forward_ne_zero {p : H} (hp : p ≠ zeroH) : forward p ≠ zeroH := by
  intro h
  have hh := congrArg backward h
  rw [backward_forward] at hh
  have hz : backward zeroH = zeroH := by
    simp [backward, zeroH]
  exact scale_ne_zeroH (by norm_num : (72:ℚ) ≠ 0) hp (hh.trans hz)

theorem backward_ne_zero {p : H} (hp : p ≠ zeroH) : backward p ≠ zeroH := by
  intro h
  have hh := congrArg forward h
  rw [forward_backward] at hh
  have hz : forward zeroH = zeroH := by
    simp [forward, zeroH]
  exact scale_ne_zeroH (by norm_num : (72:ℚ) ≠ 0) hp (hh.trans hz)

def Rep (P : H → ℚ) := {p : H // p ≠ zeroH ∧ P p = 0}

def projSetoid (P : H → ℚ) : Setoid (Rep P) where
  r p q := ∃ c : ℚ, c ≠ 0 ∧ q.val = scale c p.val
  iseqv := by
    constructor
    · intro p
      exact ⟨1, one_ne_zero, (scale_one p.val).symm⟩
    · intro p q h
      obtain ⟨c,hc,he⟩ := h
      refine ⟨1/c, div_ne_zero one_ne_zero hc, ?_⟩
      rw [he, scale_mul, show (1/c)*c = 1 by field_simp, scale_one]
    · intro p q t h1 h2
      obtain ⟨a,ha,he⟩ := h1
      obtain ⟨b,hb,hf⟩ := h2
      exact ⟨b*a,mul_ne_zero hb ha, by rw [hf,he,scale_mul]⟩

def forwardRep (p : Rep F) : Rep W :=
  ⟨forward p.val, forward_ne_zero p.property.1,
    by rw [forward_polynomial,p.property.2,mul_zero]⟩

def backwardRep (p : Rep W) : Rep F :=
  ⟨backward p.val, backward_ne_zero p.property.1,
    by rw [backward_polynomial,p.property.2,mul_zero]⟩

def FermatProjective := Quotient (projSetoid F)

def WeierstrassProjective := Quotient (projSetoid W)

def projectiveForward : FermatProjective → WeierstrassProjective :=
  Quotient.lift (fun p => Quotient.mk (projSetoid W) (forwardRep p)) (by
    intro p q h
    obtain ⟨c,hc,he⟩ := h
    apply Quotient.sound
    exact ⟨c,hc,by change forward q.val = scale c (forward p.val)
                   rw [he,forward_scale]⟩)

def projectiveBackward : WeierstrassProjective → FermatProjective :=
  Quotient.lift (fun p => Quotient.mk (projSetoid F) (backwardRep p)) (by
    intro p q h
    obtain ⟨c,hc,he⟩ := h
    apply Quotient.sound
    exact ⟨c,hc,by change backward q.val = scale c (backward p.val)
                   rw [he,backward_scale]⟩)

theorem projective_left_inverse (p : FermatProjective) :
    projectiveBackward (projectiveForward p) = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    exact ⟨1/72, by norm_num, by
      change p.val = scale (1/72) (backward (forward p.val))
      rw [backward_forward,scale_mul,show (1/72:ℚ)*72=1 by norm_num,scale_one]⟩

theorem projective_right_inverse (p : WeierstrassProjective) :
    projectiveForward (projectiveBackward p) = p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    exact ⟨1/72, by norm_num, by
      change p.val = scale (1/72) (forward (backward p.val))
      rw [forward_backward,scale_mul,show (1/72:ℚ)*72=1 by norm_num,scale_one]⟩

def projectiveEquiv : FermatProjective ≃ WeierstrassProjective where
  toFun := projectiveForward
  invFun := projectiveBackward
  left_inv := projective_left_inverse
  right_inv := projective_right_inverse

theorem infinity_image : forward ⟨1,-1,0⟩ = scale (-72) ⟨0,1,0⟩ := by
  norm_num [forward, scale]

theorem positive_arc_start : forward ⟨0,1,1⟩ = ⟨12,36,1⟩ := by
  norm_num [forward]

theorem positive_arc_end : forward ⟨1,0,1⟩ = ⟨12,-36,1⟩ := by
  norm_num [forward]

theorem tangent_triple (x : ℚ) :
    x^3-432-(6*(x-12)+36)^2 = (x-12)^3 := by ring

theorem torsion_point_on_curve : (36:ℚ)^2 = 12^3-432 := by norm_num

theorem differential_fermat (x y : ℚ) (hy : y ≠ 0) (hs : x+y ≠ 0)
    (hd : y-x ≠ 0) :
    (-12*(1-x^2/y^2)/(x+y)^2)/(2*(36*(y-x)/(x+y))) =
      -1/(6*y^2) := by
  field_simp [hy,hs,hd] <;> ring

theorem minimal_model (x y : ℚ) (h : y^2+y=x^3-7) :
    (8*y+4)^2 = (4*x)^3-432 := by
  linear_combination 64*h

theorem minimal_differential (y : ℚ) (hy : 2*y+1 ≠ 0) :
    (4:ℚ)/(2*(8*y+4)) = (1/2)*(1/(2*y+1)) := by
  rw [show 2*(8*y+4) = 8*(2*y+1) by ring]
  field_simp [hy] <;> ring

def isoX (x : ℚ) : ℚ := (x^3-4*432)/(9*x^2)
def isoY (x y : ℚ) : ℚ := y*(x^3+8*432)/(27*x^3)

theorem isogeny_polynomial (x y : ℚ) :
    (y*(x^3+8*432))^2-(x^3-4*432)^3-16*729*x^6 =
      (y^2-x^3+432)*(x^3+8*432)^2 := by ring

theorem isogeny_affine (x y : ℚ) (hx : x ≠ 0) (h : y^2=x^3-432) :
    (isoY x y)^2 = (isoX x)^3+16 := by
  unfold isoX isoY
  rw [div_pow,mul_pow,h]
  field_simp [hx] <;> ring

theorem isogeny_differential_factor (x y : ℚ) (hx : x ≠ 0) :
    ((1+8*432/x^3)/9)*y = 3*isoY x y := by
  unfold isoY
  field_simp [hx] <;> ring

theorem variance432 : (432:ℚ)=1/(4*(1/12)^3) := by norm_num

theorem g3_scale : (4*432:ℚ)=1/(1/12)^3 := by norm_num

theorem discriminant432 : -(27:ℚ)*(4*432)^2 = -(432:ℚ)^3 := by norm_num

theorem odd_scale : (432:ℝ)/(2*Real.pi) = 1/(8*Real.pi*(1/12)^3) := by
  field_simp [Real.pi_ne_zero] <;> ring

theorem even_scale : (432:ℝ)*(2/Real.pi) = (2/Real.pi)/(4*(1/12)^3) := by
  field_simp [Real.pi_ne_zero] <;> ring

theorem square_even_scale :
    (Real.sqrt (432*(2/Real.pi)))^2 = (4*432/4)*(2/Real.pi) := by
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem period_compensation (o : ℝ) :
    Real.sqrt (432*(2/Real.pi))*(Real.sqrt (1/12)*o)^3 =
      o^3/2*Real.sqrt (2/Real.pi) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 432)]
  have h : Real.sqrt (432:ℝ) = 72*Real.sqrt (1/12) := by
    rw [show (432:ℝ) = 72^2*(1/12) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 72)]
  rw [h]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/12)
  calc
    _ = 72*(Real.sqrt (1/12))^2*(Real.sqrt (1/12))^2*o^3*Real.sqrt (2/Real.pi) := by ring
    _ = _ := by rw [hs]; ring

end M15.Semantic504Batch8.Fermat432Abelian20261129


#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.forward_polynomial
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.backward_polynomial
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.backward_forward
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.forward_backward
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.forward_scale
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.backward_scale
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.scale_one
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.scale_mul
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.scale_zeroH
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.scale_ne_zeroH
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.forward_ne_zero
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.backward_ne_zero
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.projective_left_inverse
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.projective_right_inverse
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.infinity_image
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.positive_arc_start
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.positive_arc_end
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.tangent_triple
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.torsion_point_on_curve
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.differential_fermat
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.minimal_model
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.minimal_differential
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.isogeny_polynomial
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.isogeny_affine
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.isogeny_differential_factor
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.variance432
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.g3_scale
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.discriminant432
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.odd_scale
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.even_scale
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.square_even_scale
#print axioms M15.Semantic504Batch8.Fermat432Abelian20261129.period_compensation
