import M16SU2SymmetricAction
import M16IntrinsicBridge
import M16SymmetricPowerGenerators
import Mathlib.Analysis.Complex.RealDeriv

/-! Differentiate the actual global polynomial substitutions along
the one-parameter unit quaternion arcs, on every binary monomial.
This computes the infinitesimal actions evaluated at arbitrary complex
coordinates, including the zero-exponent boundary. -/
noncomputable section
open M16S3Geometry M16IntrinsicBridge M16SU2Harmonic M16SU2SymmetricAction
open scoped BigOperators Matrix

namespace M16SU2Differential

def Ccos (t : ℝ) : ℂ := (Real.cos t : ℂ)
def Csin (t : ℝ) : ℂ := (Real.sin t : ℂ)

theorem Ccos_deriv : HasDerivAt Ccos 0 0 := by
  change HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0
  simpa only [Real.sin_zero,neg_zero,Complex.ofReal_zero] using (Real.hasDerivAt_cos 0).ofReal_comp

theorem Csin_deriv : HasDerivAt Csin 1 0 := by
  change HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0
  simpa only [Real.cos_zero,Complex.ofReal_one] using (Real.hasDerivAt_sin 0).ofReal_comp

def evalAt (z w : ℂ) : Poly →+* ℂ :=
  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w)

def binaryMonomial (r s : ℕ) : Poly :=
  MvPolynomial.X (0 : Fin 2) ^ r * MvPolynomial.X (1 : Fin 2) ^ s

def firstVariable (a b c : ℝ) (z w : ℂ) (t : ℝ) : ℂ :=
  Ccos t*z + Csin t*((a:ℂ)*Complex.I*z + (-(b:ℂ)+(c:ℂ)*Complex.I)*w)

def secondVariable (a b c : ℝ) (z w : ℂ) (t : ℝ) : ℂ :=
  Ccos t*w + Csin t*(((b:ℂ)+(c:ℂ)*Complex.I)*z - (a:ℂ)*Complex.I*w)

theorem firstVariable_zero (a b c : ℝ) (z w : ℂ) :
    firstVariable a b c z w 0 = z := by
  simp [firstVariable,Ccos,Csin]

theorem secondVariable_zero (a b c : ℝ) (z w : ℂ) :
    secondVariable a b c z w 0 = w := by
  simp [secondVariable,Ccos,Csin]

theorem firstVariable_deriv (a b c : ℝ) (z w : ℂ) :
    HasDerivAt (firstVariable a b c z w)
      ((a:ℂ)*Complex.I*z + (-(b:ℂ)+(c:ℂ)*Complex.I)*w) 0 := by
  change HasDerivAt ((fun t => Ccos t*z) +
    (fun t => Csin t*((a:ℂ)*Complex.I*z + (-(b:ℂ)+(c:ℂ)*Complex.I)*w))) _ 0
  simpa only [zero_mul,one_mul,zero_add] using
    (Ccos_deriv.mul_const z).add
      (Csin_deriv.mul_const ((a:ℂ)*Complex.I*z + (-(b:ℂ)+(c:ℂ)*Complex.I)*w))

theorem secondVariable_deriv (a b c : ℝ) (z w : ℂ) :
    HasDerivAt (secondVariable a b c z w)
      (((b:ℂ)+(c:ℂ)*Complex.I)*z - (a:ℂ)*Complex.I*w) 0 := by
  change HasDerivAt ((fun t => Ccos t*w) +
    (fun t => Csin t*(((b:ℂ)+(c:ℂ)*Complex.I)*z - (a:ℂ)*Complex.I*w))) _ 0
  simpa only [zero_mul,one_mul,zero_add] using
    (Ccos_deriv.mul_const w).add
      (Csin_deriv.mul_const (((b:ℂ)+(c:ℂ)*Complex.I)*z - (a:ℂ)*Complex.I*w))

theorem eval_first (a b c t : ℝ) (z w : ℂ) :
    evalAt z w (linearVariable (rep (unitArc a b c t)) 0) =
      firstVariable a b c z w t := by
  apply Complex.ext <;>
    simp [evalAt,linearVariable,Fin.sum_univ_two,rep,unitArc,firstVariable,
      Ccos,Csin,-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.mul_re,Complex.mul_im] <;> ring

theorem eval_second (a b c t : ℝ) (z w : ℂ) :
    evalAt z w (linearVariable (rep (unitArc a b c t)) 1) =
      secondVariable a b c z w t := by
  apply Complex.ext <;>
    simp [evalAt,linearVariable,Fin.sum_univ_two,rep,unitArc,secondVariable,
      Ccos,Csin,-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.mul_re,Complex.mul_im] <;> ring

theorem evaluate_global_action (a b c t : ℝ) (z w : ℂ) (r s : ℕ) :
    evalAt z w (substitution (rep (unitArc a b c t)) (binaryMonomial r s)) =
      firstVariable a b c z w t ^ r * secondVariable a b c z w t ^ s := by
  simp only [binaryMonomial,map_mul,map_pow,substitution_X,eval_first,eval_second]

/-- The actual group curve in any degree has the stated derivative
at the identity, not only the same formal Casimir. -/
theorem monomial_arc_deriv (a b c : ℝ) (z w : ℂ) (r s : ℕ) :
    HasDerivAt
      (fun t => evalAt z w (substitution (rep (unitArc a b c t)) (binaryMonomial r s)))
      ((r:ℂ)*z^(r-1)*
        ((a:ℂ)*Complex.I*z + (-(b:ℂ)+(c:ℂ)*Complex.I)*w)*w^s +
        z^r*((s:ℂ)*w^(s-1)*(((b:ℂ)+(c:ℂ)*Complex.I)*z-(a:ℂ)*Complex.I*w))) 0 := by
  have h := ((firstVariable_deriv a b c z w).pow r).mul
    ((secondVariable_deriv a b c z w).pow s)
  simp only [Pi.pow_apply,firstVariable_zero,secondVariable_zero] at h
  have he : (fun t => evalAt z w (substitution (rep (unitArc a b c t)) (binaryMonomial r s))) =
      firstVariable a b c z w ^ r * secondVariable a b c z w ^ s := by
    funext t
    exact evaluate_global_action a b c t z w r s
  rw [he]
  exact h

/-- The three real SU(2) directions are the combinations iH, E-F,
i(E+F) of the Chevalley generators on binary monomials. The
coefficients are written in boundary-safe form. -/
def eValue (z w : ℂ) (r s : ℕ) : ℂ :=
  (s:ℂ)*z^(r+1)*w^(s-1)
def fValue (z w : ℂ) (r s : ℕ) : ℂ :=
  (r:ℂ)*z^(r-1)*w^(s+1)
def hValue (z w : ℂ) (r s : ℕ) : ℂ :=
  ((r:ℂ)-(s:ℂ))*z^r*w^s

theorem pow_pred_mul (z : ℂ) (r : ℕ) :
    (r:ℂ)*z^(r-1)*z = (r:ℂ)*z^r := by
  cases r with
  | zero => simp
  | succ r => simp [pow_succ,mul_assoc]

theorem arc_i_deriv (z w : ℂ) (r s : ℕ) :
    HasDerivAt
      (fun t => evalAt z w (substitution (rep (unitArc 1 0 0 t)) (binaryMonomial r s)))
      (Complex.I*hValue z w r s) 0 := by
  have h := monomial_arc_deriv 1 0 0 z w r s
  have he : (r:ℂ)*z^(r-1)*
        (((1:ℝ):ℂ) * Complex.I*z + (-((0:ℝ):ℂ)+((0:ℝ):ℂ)*Complex.I)*w)*w^s +
        z^r*((s:ℂ)*w^(s-1)*((((0:ℝ):ℂ)+((0:ℝ):ℂ)*Complex.I)*z-((1:ℝ):ℂ)*Complex.I*w)) =
      Complex.I*hValue z w r s := by
    simp only [Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,
      neg_zero,zero_add,add_zero,zero_sub,sub_zero]
    calc
      _ = Complex.I*((r:ℂ)*z^(r-1)*z*w^s -
            z^r*((s:ℂ)*w^(s-1)*w)) := by ring
      _ = _ := by rw [pow_pred_mul,pow_pred_mul]; unfold hValue; ring
  exact he ▸ h

theorem arc_j_deriv (z w : ℂ) (r s : ℕ) :
    HasDerivAt
      (fun t => evalAt z w (substitution (rep (unitArc 0 1 0 t)) (binaryMonomial r s)))
      (eValue z w r s-fValue z w r s) 0 := by
  convert monomial_arc_deriv 0 1 0 z w r s using 1
  simp [eValue,fValue,pow_succ] <;> ring

theorem arc_k_deriv (z w : ℂ) (r s : ℕ) :
    HasDerivAt
      (fun t => evalAt z w (substitution (rep (unitArc 0 0 1 t)) (binaryMonomial r s)))
      (Complex.I*(eValue z w r s+fValue z w r s)) 0 := by
  convert monomial_arc_deriv 0 0 1 z w r s using 1
  simp [eValue,fValue,pow_succ] <;> ring

#print axioms Ccos_deriv
#print axioms Csin_deriv
#print axioms firstVariable_zero
#print axioms secondVariable_zero
#print axioms firstVariable_deriv
#print axioms secondVariable_deriv
#print axioms eval_first
#print axioms eval_second
#print axioms evaluate_global_action
#print axioms monomial_arc_deriv
#print axioms pow_pred_mul
#print axioms arc_i_deriv
#print axioms arc_j_deriv
#print axioms arc_k_deriv
end M16SU2Differential
